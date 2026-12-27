import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1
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
private def s2478315 : Store4 := (node (node (node (node (node (node (lf 286739) (lf 3375473) (lf 286739) (lf 286739)) (lf 99517413531813) (lf 99135754527523827993837576) (lf 139104396091597)) (node (node (lf 9961593105864873607174) (lf 13087473688) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 3020251173) (lf 51132995510293) (lf 8523800679)) (node (node (lf 7822230218758660702340) (lf 12080242740) (lf 7822230218758660702340) (lf 7822230218758660702340)) (lf 3959840787) (lf 139103053766813) (lf 3211529)) (node (node (lf 12819095703) (lf 16107823216) (lf 12819095703) (lf 12819095703)) (lf 69823216705583) (lf 1062975421309026468) (lf 3506497))) (node (node (node (lf 4630585349) (lf 3416479) (lf 4630585349) (lf 4630585349)) (lf 25841275035683) (lf 1925315) (lf 69826438324271)) (node (node (lf 5436219409) (lf 10469531676) (lf 5436219409) (lf 5436219409)) (lf 3288719399) (lf 990909030104334484) (lf 16980599005)) (node (node (lf 31338296188937) (lf 123157785346106) (lf 31338296188937) (lf 31338296188937)) (lf 12148162724) (lf 69825498701915) (lf 3473689)) (node (node (lf 106113677910173) (lf 126459138850916) (lf 106113677910173) (lf 106113677910173)) (lf 1581121) (lf 1071984270166769830) (lf 3244363))) (node (node (node (lf 319495) (lf 12080021511) (lf 319495) (lf 319495)) (lf 57727649128487) (lf 13758931085) (lf 13577312605488510795824)) (node (node (lf 14161240211) (lf 11274838056) (lf 14161240211) (lf 14161240211)) (lf 1450033) (lf 1777877) (lf 17114587327)) (node (node (lf 102814874558611) (lf 16913006656) (lf 102814874558611) (lf 102814874558611)) (lf 31339638497305) (lf 15101321437) (lf 3506473)) (node (lf 2885984291) (lf 680003) (lf 16175145189) (lf 3490139))) (node (node (node (lf 84122371432581) (lf 15301640199) (lf 84122371432581) (lf 84122371432581)) (lf 1044931881915957412) (lf 123709085556881) (lf 1007699)) (node (node (lf 99516339626131) (lf 13087637548) (lf 99516339626131) (lf 99516339626131)) (lf 106114751783085) (lf 16846151899) (lf 1144052859925168320)) (node (node (lf 990878240020267148) (lf 1695816) (lf 990878240020267148) (lf 990878240020267148)) (lf 4362559541) (lf 59930162520101) (lf 3506485)) (node (lf 55528894275619) (lf 117111747289221) (lf 1941613) (lf 3539301)))) (node (node (node (node (lf 1106053) (lf 3482023) (lf 1106053) (lf 1106053)) (lf 125906229469349) (lf 630851) (lf 139104127590573)) (node (node (lf 1695889) (lf 116558433779736) (lf 1695889) (lf 1695889)) (lf 97318390292621) (lf 102762974726248130400632852) (lf 8523833451)) (node (node (lf 17044108140563) (lf 125356405981236) (lf 17044108140563) (lf 17044108140563)) (lf 12148170899) (lf 123709890863261) (lf 3211535)) (node (node (lf 35736342749209) (lf 17047347326) (lf 35736342749209) (lf 35736342749209)) (lf 106115691405487) (lf 108203214782563847118798918) (lf 3227973))) (node (node (node (lf 11074084997) (lf 3441023) (lf 11074084997) (lf 11074084997)) (lf 11342766243) (lf 5436448837) (lf 132507192058031)) (node (node (lf 11879456905) (lf 13892812828) (lf 11879456905) (lf 11879456905)) (lf 4228243495) (lf 14161600663) (lf 69827243663455)) (node (node (lf 84628054252200188107210760) (lf 16912957498) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (lf 12148048020) (lf 9371954918371161129118) (lf 3277083)) (node (node (lf 106113677893785) (lf 131956831289446) (lf 106113677893785) (lf 106113677893785)) (lf 35738356228145) (lf 57731273498697) (lf 3178833))) (node (node (node (lf 1368199) (lf 12885426183) (lf 1368199) (lf 1368199)) (lf 57727649128457) (lf 663631) (lf 16175194289)) (node (node (lf 46730922074131) (lf 13892911144) (lf 46730922074131) (lf 46730922074131)) (lf 62126769446959) (lf 15101272277) (lf 17114833121)) (node (node (lf 981886983952621714) (lf 14227767363) (lf 981886983952621714) (lf 981886983952621714)) (lf 4228341787) (lf 7181475939) (lf 3260715)) (node (lf 11476967587) (lf 1728707) (lf 1925227) (lf 3375457))) (node (node (node (lf 684626317392527492) (lf 16107233392) (lf 684626317392527492) (lf 684626317392527492)) (lf 1400875) (lf 5704933395) (lf 679987)) (node (node (lf 99516339658901) (lf 116559775957036) (lf 99516339658901) (lf 99516339658901)) (lf 97318390276241) (lf 1810525) (lf 3227907)) (node (node (lf 4228128799) (lf 15435874376) (lf 4228128799) (lf 4228128799)) (lf 3959857181) (lf 59930162274341) (lf 3506491)) (node (lf 55528894308389) (lf 1026932878448541828) (lf 62129722662989) (lf 3457383)))) (node (node (node (node (lf 1204359) (lf 3391859) (lf 1204359) (lf 1204359)) (lf 125905692565637) (lf 12175328519692063703106) (lf 8855504637150434525356)) (node (node (lf 1695903) (lf 131951596797976) (lf 1695903) (lf 1695903)) (lf 130304007577765) (lf 121510330785941) (lf 16980599019)) (node (node (lf 10671562903) (lf 139650057355316) (lf 10671562903) (lf 10671562903)) (lf 12550824099) (lf 139103053717661) (lf 3326223)) (node (node (lf 35736342732825) (lf 131955623329876) (lf 35736342732825) (lf 35736342732825)) (lf 12819325103) (lf 128108608643271) (lf 3375433))) (node (node (node (lf 13221601413) (lf 10200743943) (lf 13221601413) (lf 13221601413)) (lf 15503532199) (lf 7315497029) (lf 9372022478413690945710)) (node (node (lf 1204243) (lf 126454307012636) (lf 1204243) (lf 1204243)) (lf 12819243183) (lf 122060287819926) (lf 69826438225983)) (node (node (lf 972861642219094152) (lf 12885491776) (lf 972861642219094152) (lf 972861642219094152)) (lf 104465551376534) (lf 53332690018385) (lf 3227941)) (node (node (lf 106113677861009) (lf 139654083887216) (lf 106113677861009) (lf 106113677861009)) (lf 35737953509409) (lf 62129454227529) (lf 3375445))) (node (node (node (lf 40133852209157) (lf 1597575) (lf 40133852209157) (lf 40133852209157)) (lf 89464347826474012186542088) (lf 1695943) (lf 958563)) (node (node (lf 29138736029701) (lf 126455112319016) (lf 29138736029701) (lf 29138736029701)) (lf 62125695672337) (lf 6376104027) (lf 2089153)) (node (node (lf 88521223397525) (lf 15302418532) (lf 88521223397525) (lf 88521223397525)) (lf 138001528610971) (lf 15772459235) (lf 3178801)) (node (lf 15235080355) (lf 55530505183301) (lf 109412288176133265261609002) (lf 3490145))) (node (node (node (lf 95117487743109) (lf 17046757502) (lf 95117487743109) (lf 95117487743109)) (lf 102816082665643) (lf 1794259) (lf 2056371)) (node (node (lf 117110136316053) (lf 131952938975276) (lf 117110136316053) (lf 117110136316053)) (lf 106114751733905) (lf 53332555767837) (lf 3326211)) (node (node (lf 6375858207) (lf 14227767375) (lf 6375858207) (lf 6375858207)) (lf 4362444829) (lf 107598678076771388835266596) (lf 3309885)) (node (lf 88253503491431971867082756) (lf 12027736546106338197510) (lf 132507057873125) (lf 3391851)))) (node (node (node (node (lf 1597603) (lf 3252619) (lf 1597603) (lf 1597603)) (lf 8412490009117514285188) (lf 1925325) (lf 69826572574823)) (node (node (lf 2214731785) (lf 94568469331996) (lf 2214731785) (lf 2214731785)) (lf 1062946280693907596) (lf 119311307415701) (lf 16846250171)) (node (node (lf 1237139) (lf 12482838586) (lf 1237139) (lf 1237139)) (lf 3825639445) (lf 9298167940976811344028) (lf 3326231)) (node (node (lf 53330676293657) (lf 126458870415456) (lf 53330676293657) (lf 53330676293657)) (lf 140200551866527) (lf 127008828350631) (lf 3490121))) (node (node (node (lf 7231862348606289805445) (lf 11274616839) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 1384489) (lf 14832771277) (lf 62129856716849)) (node (node (lf 14161191059) (lf 94569274638376) (lf 14161191059) (lf 14161191059)) (lf 16040452267) (lf 53332287332377) (lf 14093884496544365527102)) (node (node (lf 10404224882845128286226) (lf 123158187999296) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 12752044182) (lf 12986944728738600517712) (lf 3375401)) (node (lf 8265006124671624741008) (lf 106115624206496) (lf 15638257893) (lf 3490133))) (node (node (node (lf 40134926016521) (lf 14227767303) (lf 40134926016521) (lf 40134926016521)) (lf 128104447402149) (lf 62128917192781) (lf 974947)) (node (node (lf 46732801122309) (lf 98967589650476) (lf 46732801122309) (lf 46732801122309)) (lf 62126769446929) (lf 14832853203) (lf 16980385985)) (node (node (lf 88521223348365) (lf 2064451) (lf 88521223348365) (lf 88521223348365)) (lf 1126004372998078618) (lf 15772442787) (lf 3375413)) (node (lf 29139809902627) (lf 55531042021381) (lf 16846282987) (lf 3391845))) (node (node (node (lf 112711552966797) (lf 98966247473176) (lf 112711552966797) (lf 112711552966797)) (lf 129205167022243) (lf 51132995625029) (lf 137454121795762)) (node (node (lf 117110136283269) (lf 105565196386356) (lf 117110136283269) (lf 117110136283269)) (lf 3959857203) (lf 123709890978005) (lf 3482023)) (node (node (lf 14966595743) (lf 15302516836) (lf 14966595743) (lf 14966595743)) (lf 1564735) (lf 130307497435301) (lf 3375425)) (node (lf 125905424130211) (lf 48933703852103) (lf 139104127639725) (lf 3211631))))) (node (node (node (node (node (lf 548883) (lf 3408241) (lf 548883) (lf 548883)) (lf 95119098552453) (lf 99135754527527676485877768) (lf 139104396091565)) (node (node (lf 1187975) (lf 10201137176) (lf 1187975) (lf 1187975)) (lf 3288703013) (lf 64327672045589) (lf 1908953)) (node (node (lf 7822230220957683957892) (lf 13893009460) (lf 7822230220957683957892) (lf 7822230220957683957892)) (lf 1482931) (lf 123709890928845) (lf 3227913)) (node (node (lf 14966579351) (lf 2064463) (lf 14966579351) (lf 14966579351)) (lf 69823216705567) (lf 1062977070777794724) (lf 3522881))) (node (node (node (lf 4630814725) (lf 3359103) (lf 4630814725) (lf 4630814725)) (lf 56628003282983) (lf 1925339) (lf 69826438291503)) (node (node (lf 10805715085) (lf 13087506460) (lf 10805715085) (lf 10805715085)) (lf 7449485359) (lf 990910679573102740) (lf 16980484317)) (node (node (lf 84628054144109948558278664) (lf 125356808634426) (lf 84628054144109948558278664) (lf 84628054144109948558278664)) (lf 12148162708) (lf 69825498701855) (lf 3490073)) (node (node (lf 123705863954589) (lf 131956697071716) (lf 123705863954589) (lf 123705863954589)) (lf 4362592313) (lf 1071983720075411622) (lf 3260747))) (node (node (node (lf 581639) (lf 12080701492) (lf 581639) (lf 581639)) (lf 57727112241161) (lf 15906611405) (lf 13577312605488242360368)) (node (node (lf 7748434236364146507923) (lf 13087604776) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 62125695688749) (lf 14564368537) (lf 140204578824383)) (node (node (lf 120409073885339) (lf 139650862661696) (lf 120409073885339) (lf 120409073885339)) (lf 35737953443865) (lf 15101321377) (lf 3522857)) (node (lf 3422871587) (lf 811075) (lf 15638241449) (lf 3178845))) (node (node (node (lf 92918464454789) (lf 15301927012) (lf 92918464454789) (lf 92918464454789)) (lf 1044928033423917192) (lf 132505178579089) (lf 1007667)) (node (node (lf 117108525670547) (lf 11543314476) (lf 117108525670547) (lf 117108525670547)) (lf 132503030849709) (lf 14967070875) (lf 3162371)) (node (node (lf 990879889489035404) (lf 14227767368) (lf 990879889489035404) (lf 990879889489035404)) (lf 4362559533) (lf 55531981545509) (lf 3522869)) (node (lf 29140078370853) (lf 125907840311429) (lf 62129722712165) (lf 3359079)))) (node (node (node (node (lf 1204357) (lf 3506545) (lf 1204357) (lf 1204357)) (lf 125905424130181) (lf 876621) (lf 130307497500845)) (node (node (lf 1302663) (lf 123155503644696) (lf 1302663) (lf 1302663)) (lf 130304007577771) (lf 102762974708232082422267924) (lf 8523833435)) (node (node (lf 1252017190627065862) (lf 126455917625396) (lf 1252017190627065862) (lf 1252017190627065862)) (lf 1532083) (lf 139103322218653) (lf 3244303)) (node (node (lf 53328528793625) (lf 123159530176596) (lf 53328528793625) (lf 53328528793625)) (lf 106115691405471) (lf 108203214782563847118798886) (lf 3211591))) (node (node (node (lf 13221568645) (lf 3473791) (lf 13221568645) (lf 13221568645)) (lf 127004935774371) (lf 6241787981) (lf 140203773452463)) (node (node (lf 11879587985) (lf 116558702215196) (lf 11879587985) (lf 11879587985)) (lf 7449600047) (lf 122060287918278) (lf 69827243532351)) (node (node (lf 84628054252200188107194376) (lf 139650460008506) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (lf 12819259559) (lf 1843297) (lf 3178785)) (node (node (lf 123705863938201) (lf 16913317990) (lf 123705863938201) (lf 123705863938201)) (lf 35738356162593) (lf 57731273498665) (lf 3211601))) (node (node (node (lf 1630343) (lf 12886007872) (lf 1630343) (lf 1630343)) (lf 89462576903014139050622984) (lf 647239) (lf 8892402629997261095088)) (node (node (lf 46732801122323) (lf 116559507521576) (lf 46732801122323) (lf 46732801122323)) (lf 35737416605737) (lf 14564368537) (lf 17114833089)) (node (node (lf 1286173) (lf 14228676692) (lf 1286173) (lf 1286173)) (lf 94905178124557991190806554) (lf 6778806307) (lf 3309867)) (node (lf 12013838499) (lf 1859779) (lf 7449976939) (lf 3408225))) (node (node (node (lf 756683911430455428) (lf 2064391) (lf 756683911430455428) (lf 756683911430455428)) (lf 10994520702001000833058) (lf 1745107) (lf 111830139851395718072385586)) (node (node (lf 117108525703317) (lf 123156845821996) (lf 117108525703317) (lf 117108525703317)) (lf 132503030833321) (lf 53332555817045) (lf 3252619)) (node (node (lf 2080595991) (lf 16107044936) (lf 2080595991) (lf 2080595991)) (lf 3959791645) (lf 107598678076773038304280644) (lf 3195197)) (node (lf 55528088969221) (lf 1026937276495052932) (lf 62129722662957) (lf 3506535)))) (node (node (node (node (lf 1335431) (lf 3424627) (lf 1335431) (lf 1335431)) (lf 125906229436549) (lf 1695949) (lf 1957999)) (node (node (lf 1695919) (lf 16912678936) (lf 1695919) (lf 1695919)) (lf 130304007577741) (lf 117112149942421) (lf 16980599003)) (node (node (lf 10671562903) (lf 105565599039546) (lf 10671562903) (lf 10671562903)) (lf 12550824083) (lf 139103053652125) (lf 3211543)) (node (node (lf 53328528777241) (lf 16913170516) (lf 53328528777241) (lf 53328528777241)) (lf 12819325087) (lf 131407277777095) (lf 3408201))) (node (node (node (lf 11074183301) (lf 10201653272) (lf 11074183301) (lf 11074183301)) (lf 15503515811) (lf 7315628109) (lf 1974385)) (node (node (lf 10134659219) (lf 131951865233436) (lf 10134659219) (lf 10134659219)) (lf 16040468655) (lf 122059885166742) (lf 14093884496544902529118)) (node (node (lf 972865490711134344) (lf 12885549120) (lf 972865490711134344) (lf 972865490711134344)) (lf 12752142502) (lf 53332690018337) (lf 3309861)) (node (node (lf 123705863905425) (lf 17047715966) (lf 123705863905425) (lf 123705863905425)) (lf 11806208975238511067168) (lf 62129454227497) (lf 3391829))) (node (node (node (lf 40134925950981) (lf 589831) (lf 40134925950981) (lf 40134925950981)) (lf 89464347826477860678582280) (lf 1827023) (lf 958547)) (node (node (lf 46730922074117) (lf 131952670539816) (lf 46730922074117) (lf 46730922074117)) (lf 35737416572945) (lf 6241869907) (lf 2072817)) (node (node (lf 88521223397517) (lf 15436636262) (lf 88521223397517) (lf 88521223397517)) (lf 138001260044443) (lf 15369789603) (lf 3244337)) (node (lf 15235113123) (lf 55531042054213) (lf 16040960235) (lf 3514795))) (node (node (node (lf 95118293082253) (lf 85772107743256) (lf 95118293082253) (lf 95118293082253)) (lf 102815948431523) (lf 1728659) (lf 1859795)) (node (node (lf 99516339626117) (lf 16912842796) (lf 99516339626117) (lf 99516339626117)) (lf 8855301943827497320592) (lf 53332555702301) (lf 3350935)) (node (node (lf 10805829787) (lf 14228774996) (lf 10805829787) (lf 10805829787)) (lf 3557138461) (lf 107598678076773038304034852) (lf 3326269)) (node (lf 88255274414894044227608580) (lf 1035941177349128326) (lf 132507057873069) (lf 3457387)))) (node (node (node (node (lf 873787397950718084) (lf 3449251) (lf 873787397950718084) (lf 873787397950718084)) (lf 8412526037914533249156) (lf 1794255) (lf 62129856897071)) (node (node (lf 3288473609) (lf 98966515908636) (lf 3288473609) (lf 3288473609)) (lf 1062944631225090188) (lf 990910679573217476) (lf 16846119099)) (node (node (lf 1302679) (lf 12482895930) (lf 1302679) (lf 1302679)) (lf 31339638464533) (lf 9298167940976811278492) (lf 3375385)) (node (node (lf 53330676293649) (lf 131956428636256) (lf 53330676293649) (lf 53330676293649)) (lf 17114325167) (lf 1071984270166999238) (lf 3539273))) (node (node (node (lf 1105927) (lf 11275395112) (lf 1105927) (lf 1105927)) (lf 26940786663461) (lf 15906513101) (lf 62129454063665)) (node (node (lf 10403111059) (lf 98967321215016) (lf 10403111059) (lf 10403111059)) (lf 12819226791) (lf 48933972287513) (lf 14093884494345342271550)) (node (node (lf 10404368998033204142098) (lf 125357211287616) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 104465551376534) (lf 12986944728738600517664) (lf 3408169)) (node (lf 8265006124671490523280) (lf 1597507) (lf 128108608659625) (lf 3539285))) (node (node (node (lf 40134926082057) (lf 14228185172) (lf 40134926082057) (lf 40134926082057)) (lf 97318121824393) (lf 62128917192777) (lf 974931)) (node (node (lf 86321931657363) (lf 102266124582956) (lf 86321931657363) (lf 86321931657363)) (lf 91880723694654925561987088) (lf 16846135515) (lf 1974497)) (node (node (lf 720662262378037388) (lf 2064579) (lf 720662262378037388) (lf 720662262378037388)) (lf 1126004372998013082) (lf 8634112179769926238370) (lf 3391797)) (node (lf 55528088969251) (lf 97926090784102505085681668) (lf 16040943787) (lf 3424613))) (node (node (node (lf 918820095555379332) (lf 102264782405656) (lf 918820095555379332) (lf 918820095555379332)) (lf 1053937981860438178) (lf 51132995624981) (lf 7852564565)) (node (node (lf 6641530511650192507012) (lf 12080144436) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 3557187619) (lf 123709890977949) (lf 3514795)) (node (node (lf 10671579287) (lf 15435874383) (lf 10671579287) (lf 10671579287)) (lf 69823350956091) (lf 1062977070778040516) (lf 3408193)) (node (lf 99517413499043) (lf 44535120437257) (lf 139104396091621) (lf 3244399))))) (node (node (node (node (node (lf 548899) (lf 3441009) (lf 548899) (lf 548899)) (lf 125905692598437) (lf 99135754527527676485861384) (lf 132507057627309)) (node (node (lf 1302673) (lf 10201194520) (lf 1302673) (lf 1302673)) (lf 90673421184014633310388236) (lf 102762974726248130400632900) (lf 1900760)) (node (node (lf 7822230220957885309060) (lf 116560312827956) (lf 7822230220957885309060) (lf 7822230220957885309060)) (lf 12550840499) (lf 139103322218709) (lf 3260685)) (node (node (lf 14966841503) (lf 2064591) (lf 14966841503) (lf 14966841503)) (lf 11732417495893935505438) (lf 1892455) (lf 3547567))) (node (node (node (lf 9463472261) (lf 3383707) (lf 9463472261) (lf 9463472261)) (lf 10846892702916925472774) (lf 1053962173398220994) (lf 110620845065368920025317422)) (node (node (lf 11879456909) (lf 10469572636) (lf 11879456909) (lf 11879456909)) (lf 4228243499) (lf 14564352199) (lf 139105000063196)) (node (node (lf 84628054252200188107210772) (lf 126456320278586) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (lf 99517749035156) (lf 15101321435) (lf 3522841)) (node (node (lf 106113677910169) (lf 16913301604) (lf 106113677910169) (lf 106113677910169)) (lf 4362592305) (lf 1908841) (lf 3342667))) (node (node (node (lf 1122439) (lf 12482723847) (lf 1122439) (lf 1122439)) (lf 26940786647049) (lf 15906480269) (lf 13577312604388730732592)) (node (node (lf 1220629) (lf 11274879016) (lf 1220629) (lf 1220629)) (lf 35737416622121) (lf 1843417) (lf 1148555359906676926)) (node (node (lf 120409073868947) (lf 1597512) (lf 120409073868947) (lf 120409073868947)) (lf 1531963) (lf 1859683) (lf 3195179)) (node (lf 87650737709102135901454371) (lf 1614019) (lf 16175145129) (lf 3277149))) (node (node (node (lf 92919001325701) (lf 15436144742) (lf 92919001325701) (lf 92919001325701)) (lf 1044931881915957384) (lf 1728595) (lf 811091)) (node (node (lf 117110136283283) (lf 11543371820) (lf 117110136283283) (lf 117110136283283)) (lf 106114751783081) (lf 14698569883) (lf 3187075)) (node (node (lf 1302559) (lf 15033172040) (lf 1302559) (lf 1302559)) (lf 4362559517) (lf 57731139018789) (lf 3359035)) (node (lf 55528357437477) (lf 125908377182341) (lf 62129722712109) (lf 3408231)))) (node (node (node (node (lf 1335429) (lf 3539313) (lf 1335429) (lf 1335429)) (lf 99517413499013) (lf 745539) (lf 139104127393965)) (node (node (lf 1433735) (lf 125354526933016) (lf 1433735) (lf 1433735)) (lf 130303739125925) (lf 102762974726246480931749908) (lf 8523833403)) (node (node (lf 10268893331) (lf 131953475846196) (lf 10268893331) (lf 10268893331)) (lf 1466531) (lf 139103053717709) (lf 3260687)) (node (node (lf 53330676293663) (lf 125358553464916) (lf 53330676293663) (lf 53330676293663)) (lf 12953575599) (lf 108203214755541699262988326) (lf 3227975))) (node (node (node (lf 10000375941) (lf 3506559) (lf 10000375941) (lf 10000375941)) (lf 11745435815) (lf 7315529805) (lf 9372026984762365821102)) (node (node (lf 14027071633) (lf 123155772080156) (lf 14027071633) (lf 14027071633)) (lf 91277957943850287122169894) (lf 122060287918230) (lf 69826975227967)) (node (node (lf 88520954929289) (lf 12885450816) (lf 88520954929289) (lf 88520954929289)) (lf 12013854871) (lf 53332690051153) (lf 3391779)) (node (node (lf 106113677893777) (lf 139653412798566) (lf 106113677893777) (lf 106113677893777)) (lf 4362543153) (lf 62129454243913) (lf 3244369))) (node (node (node (lf 1122313) (lf 1597447) (lf 1122313) (lf 1122313)) (lf 89464347826477860678582308) (lf 778319) (lf 974965)) (node (node (lf 29139004497941) (lf 123156577386536) (lf 29139004497941) (lf 29139004497941)) (lf 62125695672361) (lf 15101272217) (lf 2089201)) (node (node (lf 2214830101) (lf 15033172035) (lf 2214830101) (lf 2214830101)) (lf 105015911211163) (lf 7181492323) (lf 3391789)) (node (lf 15235063971) (lf 1613893) (lf 7315742763) (lf 3440993))) (node (node (node (lf 1155085) (lf 2064519) (lf 1155085) (lf 1155085)) (lf 10994736874783114616866) (lf 14698586323) (lf 2056419)) (node (node (lf 99516071190661) (lf 125355869110316) (lf 99516071190661) (lf 99516071190661)) (lf 106114751766673) (lf 53332555816989) (lf 3285391)) (node (node (lf 4228112407) (lf 2064456) (lf 4228112407) (lf 4228112407)) (lf 4362510381) (lf 107598678076773038304280612) (lf 3244349)) (node (lf 55528894341157) (lf 1630279) (lf 62129722466349) (lf 3539303)))) (node (node (node (node (lf 1335443) (lf 3473779) (lf 1335443) (lf 1335443)) (lf 6641602578041397330052) (lf 1679555) (lf 69826572574827)) (node (node (lf 927837191354318982) (lf 139648178307096) (lf 927837191354318982) (lf 927837191354318982)) (lf 792728653582860428) (lf 121510599237829) (lf 16980598971)) (node (node (lf 1253527) (lf 12482797626) (lf 1253527) (lf 1253527)) (lf 1482805) (lf 9298167940976811344076) (lf 3227927)) (node (node (lf 53330676293661) (lf 139652204838996) (lf 53330676293661) (lf 53330676293661)) (lf 17114325179) (lf 128108608413863) (lf 3424585))) (node (node (node (lf 13221666949) (lf 10469212167) (lf 13221666949) (lf 13221666949)) (lf 15503581351) (lf 100344827939109294114897932) (lf 62129856946225)) (node (node (lf 10403094675) (lf 16912711708) (lf 10403094675) (lf 10403094675)) (lf 11745452199) (lf 1777753) (lf 14093884496544902529086)) (node (node (lf 972865490711117960) (lf 13893107776) (lf 972865490711117960) (lf 972865490711117960)) (lf 12752142486) (lf 53332689952801) (lf 3211559)) (node (lf 8265006124671624773784) (lf 12953575601) (lf 57731139051561) (lf 3424597))) (node (node (node (lf 22541666230281) (lf 1105992) (lf 22541666230281) (lf 22541666230281)) (lf 89464347826477860678565896) (lf 1958095) (lf 958515)) (node (node (lf 46732801155093) (lf 16912810024) (lf 46732801155093) (lf 46732801155093)) (lf 62126769446953) (lf 104576584825608357357961242) (lf 2072801)) (node (node (lf 121506840682651) (lf 16107044931) (lf 121506840682651) (lf 121506840682651)) (lf 855786745484361882) (lf 15772475619) (lf 3309873)) (node (lf 8338730055520019054755) (lf 46734143692805) (lf 15906726115) (lf 3539297))) (node (node (node (lf 112711552868493) (lf 92369177608216) (lf 112711552868493) (lf 112711552868493)) (lf 129205167038635) (lf 14698569875) (lf 1859763)) (node (node (lf 117108525670533) (lf 139649520484396) (lf 117108525670533) (lf 117108525670533)) (lf 8855301943827497287824) (lf 12839366271999406604316) (lf 3416479)) (node (node (lf 10805829783) (lf 15033172047) (lf 10805829783) (lf 10805829783)) (lf 1423172670513840156) (lf 128108474425541) (lf 3277119)) (node (lf 95119098552483) (lf 44535120453701) (lf 139104127639781) (lf 3178861)))) (node (node (node (node (lf 1089541) (lf 3187075) (lf 1089541) (lf 1089541)) (lf 8412526040113757855876) (lf 1925327) (lf 69826572574767)) (node (node (lf 5435957257) (lf 102265050841116) (lf 5435957257) (lf 5435957257)) (lf 1062946280693858444) (lf 990910679573217428) (lf 9372081034554964132026)) (node (node (lf 1253401) (lf 13893058618) (lf 1253401) (lf 1253401)) (lf 3557072917) (lf 9298167940976408625308) (lf 3408153)) (node (node (lf 87045020344130017658339344) (lf 16913268832) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (lf 17114325151) (lf 1071984270166999206) (lf 3162443))) (node (node (node (lf 73735) (lf 11543085063) (lf 73735) (lf 73735)) (lf 22542605918217) (lf 14832738501) (lf 13577312605488510992464)) (node (node (lf 14161207443) (lf 102265856147496) (lf 14161207443) (lf 14161207443)) (lf 16040452263) (lf 53332287234073) (lf 17114816735)) (node (node (lf 102815008792731) (lf 126456722931776) (lf 102815008792731) (lf 102815008792731)) (lf 35737953542185) (lf 12986944728738332016672) (lf 3424553)) (node (lf 1335331) (lf 565315) (lf 16175145191) (lf 3359067))) (node (node (node (lf 79791760533807327459983364) (lf 15033171975) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (lf 128104447402121) (lf 62128917192721) (lf 974899)) (node (node (lf 99516071190675) (lf 105564659515436) (lf 99516071190675) (lf 99516071190675)) (lf 91882494582086001678942224) (lf 14832853147) (lf 1974465)) (node (node (lf 990879889489084564) (lf 17046683715) (lf 990879889489084564) (lf 990879889489084564)) (lf 1126002723126591642) (lf 1876069) (lf 3424565)) (node (lf 29140078338083) (lf 97926681079912863791333380) (lf 15772442795) (lf 3457381))) (node (node (node (lf 253969) (lf 105563317338136) (lf 253969) (lf 253969)) (lf 1053944579064422562) (lf 46734814781461) (lf 7852564533)) (node (node (lf 7822122132367603810436) (lf 13087703092) (lf 7822122132367603810436) (lf 7822122132367603810436)) (lf 3557187603) (lf 139103053766869) (lf 3547567)) (node (node (lf 12819095707) (lf 15436734566) (lf 12819095707) (lf 12819095707)) (lf 69823350956079) (lf 1062977070778040484) (lf 3440961)) (node (lf 125905692565667) (lf 99135754527527676485877828) (lf 132507057823949) (lf 3285391))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 3457393) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 99517145063557) (lf 647245) (lf 139104127590605)) (node (node (lf 1433745) (lf 13892780056) (lf 1433745) (lf 1433745)) (lf 97318390292645) (lf 102762089264516544363790356) (lf 2056315)) (node (node (lf 1237015) (lf 123157382692916) (lf 1237015) (lf 1237015)) (lf 12148170915) (lf 123709890928797) (lf 3162383)) (node (node (lf 1318945) (lf 17046683727) (lf 1318945) (lf 1318945)) (lf 12953575611) (lf 61029808136231) (lf 3178821))) (node (node (node (lf 10000343173) (lf 3408255) (lf 10000343173) (lf 10000343173)) (lf 10847144907794593103878) (lf 1679437) (lf 132507192090855)) (node (node (lf 10805715081) (lf 10469629980) (lf 10805715081) (lf 10805715081)) (lf 7449468971) (lf 14564253847) (lf 2089087)) (node (node (lf 84628054252196339615170568) (lf 131953878499386) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (lf 99517749035156) (lf 17114587355) (lf 3195163)) (node (node (lf 88521223381137) (lf 139653278580836) (lf 88521223381137) (lf 88521223381137)) (lf 4362592289) (lf 62129454243941) (lf 3457357))) (node (node (node (lf 1237127) (lf 12483354682) (lf 1237127) (lf 1237127)) (lf 57727112224777) (lf 8707854109071898083468) (lf 16175194349)) (node (node (lf 29138736029715) (lf 11274936360) (lf 29138736029715) (lf 29138736029715)) (lf 62125695688745) (lf 1777817) (lf 2089213)) (node (node (lf 981871590655615122) (lf 1695939) (lf 981871590655615122) (lf 981871590655615122)) (lf 4228341803) (lf 6913040483) (lf 3244331)) (node (lf 11208532131) (lf 1630403) (lf 1080992019110461608) (lf 3318163))) (node (node (node (lf 92919001391241) (lf 16107044871) (lf 92919001391241) (lf 92919001391241)) (lf 1044931881915941000) (lf 6107603027) (lf 811059)) (node (node (lf 86321931657349) (lf 13892943916) (lf 86321931657349) (lf 86321931657349)) (lf 106114751766697) (lf 9224371956933029675162) (lf 3195139)) (node (node (lf 2214846487) (lf 15301640264) (lf 2214846487) (lf 2214846487)) (lf 3959857197) (lf 64328745918501) (lf 3391803)) (node (lf 29139809902597) (lf 954875284410613892) (lf 59930565189677) (lf 3424615)))) (node (node (node (node (lf 1597573) (lf 3359091) (lf 1597573) (lf 1597573)) (lf 125906229502117) (lf 876635) (lf 9298240007368016167116)) (node (node (lf 1433759) (lf 126454038577176) (lf 1433759) (lf 1433759)) (lf 130303739125901) (lf 102762974726248130400518164) (lf 17114833147)) (node (node (lf 10268893331) (lf 16912908340) (lf 10268893331) (lf 10268893331)) (lf 1466515) (lf 121510330736797) (lf 3293455)) (node (node (lf 18143888220177) (lf 126458065109076) (lf 18143888220177) (lf 18143888220177)) (lf 12953575583) (lf 108203214782563847118569510) (lf 3342663))) (node (node (node (lf 11074117765) (lf 3539327) (lf 11074117765) (lf 11074117765)) (lf 127005338443943) (lf 6241755205) (lf 9372026984762097385646)) (node (node (lf 7674638256168252833928) (lf 125354795368476) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 11879702699) (lf 118761350283414) (lf 69826975096895)) (node (node (lf 972865490711134356) (lf 13087801408) (lf 972865490711134356) (lf 972865490711134356)) (lf 12819161239) (lf 53332690051105) (lf 3522851)) (node (node (lf 123705863938193) (lf 16913399920) (lf 123705863938193) (lf 123705863938193)) (lf 4362477601) (lf 62129454243881) (lf 3260753))) (node (node (node (lf 22541666164741) (lf 1105987) (lf 22541666164741) (lf 22541666164741)) (lf 89464347790445215167578120) (lf 909391) (lf 1007733)) (node (node (lf 46731190542357) (lf 125355600674856) (lf 46731190542357) (lf 46731190542357)) (lf 62126769446957) (lf 1794139) (lf 2089185)) (node (node (lf 6241361941) (lf 15033983072) (lf 6241361941) (lf 6241361941)) (lf 138001528610987) (lf 15504023779) (lf 3457327)) (node (lf 11476983971) (lf 46734412161093) (lf 7449960491) (lf 3473761))) (node (node (node (lf 9887652997286160605188) (lf 17046683655) (lf 9887652997286160605188) (lf 9887652997286160605188)) (lf 10994736881380318609451) (lf 14295916691) (lf 2056403)) (node (node (lf 117108257235077) (lf 126455380754476) (lf 117108257235077) (lf 117108257235077)) (lf 132503030833297) (lf 53332555767885) (lf 3293443)) (node (node (lf 6375596055) (lf 17046683720) (lf 6375596055) (lf 6375596055)) (lf 4362510365) (lf 107598678058756990325784612) (lf 3277117)) (node (lf 55528894275589) (lf 12027628456416746422278) (lf 13429720636300764741676) (lf 3359083)))) (node (node (node (node (lf 1597587) (lf 3506547) (lf 1597587) (lf 1597587)) (lf 8412526040113757855906) (lf 1794253) (lf 62129856929839)) (node (node (lf 1187857) (lf 92369446043676) (lf 1187857) (lf 1187857)) (lf 1062946280693907620) (lf 121510599237781) (lf 17114816699)) (node (node (lf 10671546515) (lf 13087752250) (lf 10671546515) (lf 10671546515)) (lf 3557187621) (lf 8265136760400524181660) (lf 3277079)) (node (node (lf 53328528744465) (lf 125359358771296) (lf 53328528744465) (lf 53328528744465)) (lf 140200551866543) (lf 131407143526599) (lf 3457353))) (node (node (node (lf 13221798021) (lf 10470088732) (lf 13221798021) (lf 13221798021)) (lf 8486285992611741450374) (lf 14027432133) (lf 62129856913457)) (node (node (lf 12013707411) (lf 139648446742556) (lf 12013707411) (lf 12013707411)) (lf 12819226795) (lf 53332287332425) (lf 14093884496544902398014)) (node (node (lf 1269787) (lf 116561118134336) (lf 1269787) (lf 1269787)) (lf 11946737814) (lf 53332287299617) (lf 3227943)) (node (lf 8265006124671624773776) (lf 12953575585) (lf 62129453998121) (lf 3473749))) (node (node (node (lf 40133852274697) (lf 1695879) (lf 40133852274697) (lf 40133852274697)) (lf 92919941079177) (lf 53331750395977) (lf 1007735)) (node (node (lf 46732801187861) (lf 139649252048936) (lf 46732801187861) (lf 46732801187861)) (lf 62125695639569) (lf 14967087323) (lf 2072769)) (node (node (lf 121506572230805) (lf 16107724912) (lf 121506572230805) (lf 121506572230805)) (lf 1126004372998078634) (lf 15504007331) (lf 3326257)) (node (lf 1351717) (lf 55531042086981) (lf 15906726059) (lf 3375461))) (node (node (node (lf 95118293049477) (lf 94568200896536) (lf 95118293049477) (lf 95118293049477)) (lf 102816082649251) (lf 1744981) (lf 1728691)) (node (node (lf 117110136348821) (lf 102266661453876) (lf 117110136348821) (lf 117110136348821)) (lf 1466419) (lf 12839352759550854397980) (lf 3449251)) (node (node (lf 12819112095) (lf 15034081376) (lf 12819112095) (lf 12819112095)) (lf 1423169371576303644) (lf 128108474179749) (lf 3350935)) (node (lf 99517145063587) (lf 40136939708425) (lf 130307900350637) (lf 3162479)))) (node (node (node (node (lf 2483101701) (lf 3219847) (lf 2483101701) (lf 2483101701)) (lf 1368103) (lf 1794243) (lf 69826438324327)) (node (node (lf 3288604689) (lf 105563585773596) (lf 3288604689) (lf 3288604689)) (lf 1433647) (lf 972894631594852500) (lf 16980599021)) (node (node (lf 31337759285257) (lf 116560715481146) (lf 31337759285257) (lf 31337759285257)) (lf 93091568007182266614972436) (lf 1826911) (lf 3424537)) (node (node (lf 88521357631641) (lf 139653010145376) (lf 88521357631641) (lf 88521357631641)) (lf 9371810785588751483038) (lf 1044962122311188646) (lf 3195211))) (node (node (node (lf 188423) (lf 11543830572) (lf 188423) (lf 188423)) (lf 26940786663433) (lf 15906480325) (lf 13577312605488510992432)) (node (node (lf 12013756563) (lf 105564391079976) (lf 12013756563) (lf 12013756563)) (lf 16040583343) (lf 15101272277) (lf 17114718399)) (node (node (lf 120407194837147) (lf 131954281152576) (lf 120407194837147) (lf 120407194837147)) (lf 35737953542169) (lf 12986944727638820388896) (lf 3457321)) (node (lf 2617548835) (lf 581699) (lf 15638257833) (lf 3391835))) (node (node (node (lf 79791760605864921497911300) (lf 15033491552) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (lf 792726454291169416) (lf 101553901283135817486237712) (lf 1007715)) (node (node (lf 117108257235091) (lf 11543273516) (lf 117108257235091) (lf 117108257235091)) (lf 97318524526761) (lf 14967070931) (lf 1843393)) (node (node (lf 990879889489084556) (lf 17047249022) (lf 990879889489084556) (lf 990879889489084556)) (lf 9224227823600260169882) (lf 57731139264549) (lf 3473717)) (node (lf 55528357404707) (lf 125908377247941) (lf 9224444023324234498218) (lf 3506533))) (node (node (node (lf 385055) (lf 10201096216) (lf 385055) (lf 385055)) (lf 1417261) (lf 48933972254741) (lf 7852433461)) (node (node (lf 7822230220957885309074) (lf 12080185396) (lf 7822230220957885309074) (lf 7822230220957885309074)) (lf 3959840803) (lf 121510733455517) (lf 3178761)) (node (node (lf 14966579355) (lf 16107044943) (lf 14966579355) (lf 14966579355)) (lf 69823350956063) (lf 1044961022799544484) (lf 3473729)) (node (lf 125906229436579) (lf 99135164195684672269221896) (lf 132507057823917) (lf 3309935))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x26d622c84f30a7d 0x121e2438653091d 0xc8c10380dd0035 0x108400d448f8642) (w 0x247c1e984848843 0x6a329c9191246 0x2524dbc1f7040e 0xa620d1c1af0346)) (q (w 0x80419041af869a 0x1c1c40e87509373 0x26f6410875a9377 0x1d724dfc14306b9) (w 0x20643d046f78dee 0x1d7600384110dd2 0x31419349c187ae 0x271641087b29387))) (q (q (w 0x271e27e850d0849 0x1f723c1c6fd0f05 0x1bac37449c99012 0x207c38446e9800e) (w 0x1bae00380810dce 0x156a4e5c81b0ef9 0x46419b49cd839a 0x27460598336939f)) (q (w 0x9f23f1c8250fc5 0x274e14e82990392 0xc8a37dc6fb0f71 0xf3424547b9818a) (w 0x275e039809493ab 0x1bce04086f30e21 0x1cc14e47118f1e 0x276e07b832693b3)))) (q (q (q (w 0x17c383881d0dfd 0x75c2be49dd8102 0x203e407866a93bf 0x1c724f0c6fb0ec1) (w 0x1d6e3ad89e39042 0x1d8a4f2c46b0955 0x20943bc47638dfa 0x27a6236867893cf)) (q (w 0x1a124f5c3df0af5 0x27ac21249ed8982 0xafc31649eb8d3e 0xccc2cf85a10aaa) (w 0x1a924f7c3030462 0x1a4c4f549f18a22 0x19e24f5c66d0d22 0x84c00d49f388d6))) (q (q (w 0x186431f49f583fe 0x27e634a867893ef 0x26da4fdc3030669 0xc0c190832301ca) (w 0xca24fec855128a 0xd0c1d949ff806e 0x280e41288229403 0x12ba502c5c30af9)) (q (w 0x206c3f34a07822a 0x282608a83348fcf 0xc82411c9e71045 0x39419149e78cea) (w 0x1b5c4984a0b8612 0x283e5018800941b 0x12ba508c4990d09 0x20843e54a1388d6))))) (q (q (q (q (w 0x285e2658684942b 0x28663418577093d 0x1e043e8c7d30fa1 0x2876260849e9437) (w 0x127250fc4c10939 0xf3424f4a218a0e 0x1c2440f879e9447 0xc82512c0810822)) (q (w 0x280c3e44a278606 0x243a515c6b31453 0x1d22516c8f90dae 0x1b2449c47498ffa) (w 0x245c423801a8d93 0x1f6e40d87da922f 0x28be42d89730129 0x1d124a5c94b0035))) (q (q (w 0x26f43bd4745903e 0x14fc50a87b29463 0x28ce06e8322942b 0x20843a64a358612) (w 0x1c9e40f87268e9b 0x27d251bc5471279 0x27d6190832301ba 0x123c51cc1f70641)) (q (w 0x28ee41087d8891f 0x19142b98a3d9006 0x29061728094947f 0x992521c6f90ebd) (w 0x252522c2e5045a 0x29261588a4782ee 0x8b4525c38d0671 0x1f7440487b6949b)))) (q (q (q (w 0x29461c58094949f 0xcda529c763063d 0x263252ac229061a 0x99a52bc67d0cfe) (w 0x7ec1904a5985d6 0x2976304857c94b7 0x25252fc54f0af5 0x19ec4844a61856e)) (q (w 0x23ca531ca57120a 0x19fc4c94a6586da 0x27864f0848a94cf 0x99a534c3870669) (w 0x236a535c265038e 0x26da536c36d06c2 0x29be191832101c2 0x252538c3950669))) (q (q (w 0x5dc5304a7385be 0x5cc530c35906ba 0xe261c48a5094eb 0x294618583930669) (w 0x29de34a86971365 0x29e6288846b0939 0x25253dc27306b9 0x24a21ccc3970732)) (q (w 0xe441ab4a7d86c6 0x2a063cf841094ff 0x1a92541ca3d0c89 0x186431e4a858cda) (w 0x29fe1388a7e950f 0x2a2609e839306b1 0x1ed2545ca7f012a 0xacc13247b59036)))))) (q (q (q (q (q (w 0x198c35b4a8d857a 0x195c35c4a8f8cba 0x1a042c546b98d76 0x2741fe46bb8a8e) (w 0x138c2944a918802 0x2641d94a9382fe 0x2140dd4a958136 0xae41ab41b5836a)) (q (w 0x6ee2e9862d057e 0xb6415cc45d0c89 0x2a6640f86e6952f 0x1b96372879d0821) (w 0x15f22ecc5d90cf1 0x44404a479d83f2 0x149423884aa9537 0x82c1f2857e8a4b))) (q (q (w 0x1a4c1ef8424953b 0x128254fc49b0d22 0x19bc54f4aa188da 0x2a8e0558094953f) (w 0x2a962e1820b04c5 0x1dd638687fd0ee9 0x51a553c3050641 0x2aae05a8aa989ba)) (q (w 0x85e10b800d0439 0x876185838706b1 0x51a550c4fd1541 0xd5c1aa869b02f6) (w 0x2abe08a8336955b 0x2ac62db845b0805 0x15fc21f802b07cd 0xcda559c2630afa)))) (q (q (q (w 0x82c5594ab58606 0x16ec3ce4a9d953a 0x9d414d479d8a9e 0x2ade4e5871e9567) (w 0x522391c7d30e45 0x1e414e4ab982f6 0x104437687a29577 0x1e8e1ef85808ddb)) (q (w 0x269a55ec2290665 0x4b412f4abf8af6 0x2b0606a848a825b 0x19b41e683d3157d) (w 0x2b0e15e862c957f 0xff41f6859f0b36 0x2624348866d157e 0x75c18f4abf8d1e))) (q (q (w 0x2b1e02d812a958b 0x64c5634ac98976 0x2b2e1bc8332958f 0x2b361b086d71285) (w 0x2b3e25b83d3090d 0x2b462b786650915 0x1a12569c4f1159d 0x2ec55c4ad5898e)) (q (w 0x12e40cc81249573 0x2b66026825495af 0x15ca56dc21f0499 0x2b0a56ec3d30b62) (w 0x19b42cd859f0da6 0x2442561c6910d1e 0x1a3c34a892b159a 0x2b7e2a3856a959b))))) (q (q (q (q (w 0x1eca570c1d70641 0x202439049e393c6 0x2b960958ae38e7e 0xb541a1805b04aa) (w 0x26dc12c89d095cf 0x966438895f0ce2 0x2b3a4dbc19915cd 0x65427889d1942a)) (q (w 0x26dc44a80e9116e 0x116c25b825911ae 0x26c44cf80c503ae 0x1b4c36a83230642) (w 0x1a3c33886d71286 0x2b4212cc5a5159a 0x1ece33d87b30fb2 0x22da3d0c7a10821))) (q (q (w 0x121c46b84f114de 0x1be444a87b70686 0x151c2b787dd098e 0x1bd43c98abf135a) (w 0x267c0eb845b0f66 0x1b5419089431362 0x1a1434f86d70da6 0x2b34438895f0ce2)) (q (w 0x1a3c12c83d30cf6 0x1f7622d853e8fb3 0x26c44cf819109e2 0x1b5445b88951286) (w 0x29bc24786d70da6 0x1a3c438895f0ce2 0x161c4d6448f959a 0x9343218abf07fa)))) (q (q (q (w 0x26c44cf82d508b6 0x1b5c36986d51286 0x1a3c12c83d30d3e 0x1f64347848f11ae) (w 0x200c3e587930e76 0x9661e987b30dea 0xecc247c9cb0f29 0x161e22d8199080a)) (q (w 0x2b343388ae104b1 0x1bd6338832284b3 0xecc3d9c9cb0e79 0x31437a47d984aa) (w 0x1b544cf49cb959a 0x272c12c84b714df 0x1b4c4d842598d1e 0x96634782590b62))) (q (q (w 0x27d24e5ca1b0a7d 0x33c56349f58ce2 0x2b862208580957f 0x2252574c2090641) (w 0xc8c4fa80c5136e 0x16dc438895f0ce2 0x1cf640d873c93eb 0xc824fac1d713e9)) (q (w 0x27d446b4aeb8ce2 0x267c25b8aeb0412 0x1b4c36a89431362 0x9644d38acd0dae) (w 0x966347896f0d1e 0x1cfa4fac2310665 0x19c456546f98df2 0x2bae03c829a9597))))))) (q (q (q (q (q (q (w 0x16220bfc17f0291 0x26f43c94aed8a8e 0x2bc6260849a95df 0x202579c1070669) (w 0xcfc4a147098e12 0x1bf637e872495eb 0x271c4f58683153d 0x1a444af8259132a)) (q (w 0x1c7a392c68f1312 0xd944a1471f9036 0x265407b88b70dae 0x1a5412c8acd1256) (w 0x27ae25e8ac6938f 0x14fa54fc4bd0fb9 0x26ec0404ac78326 0x25216dc2db1377))) (q (q (w 0xee4566c2ed05c2 0x2be610f825295ef 0x122239fca430e7d 0x1012521c31f0cd2) (w 0x2b7a57dc05b08b6 0x19842444adf87a6 0x2bfe527856a95fb 0x2c0602681d704bd)) (q (w 0x127a581c7cd0a7d 0x872582c3250cee 0xaec523421d8d32 0x2b02523c337066a) (w 0x17843524ac18cfe 0x7a42d98254960f 0x1e963d284109613 0x14a2585c4c50959)))) (q (q (q (w 0x2c3625784b108e2 0x1e22381c8190e05 0x1b8c00347899032 0x69c0b146e3903a) (w 0x9cc0ea4b0f80e6 0x7d413982949623 0x2c56105857c9627 0x2c5e083851f0959)) (q (w 0x146258cc8470129 0x166a28cc51d082e 0x18ac2ce451d8a9e 0x116c322422f845e) (w 0x2c6e18583588c57 0xe6e1cd839d0129 0x2521cec2f11481 0xce21c7c38f071a))) (q (q (w 0x135c2554a41820e 0x8b419944d989b2 0x115422885a0963b 0x199423e856e963f) (w 0x1dc101829a88fb 0xc7c39f824c9643 0x2c96039815a9647 0x136e26d84dd06b1)) (q (w 0xd561ad867106a9 0x2021adc7fd0e19 0x8142c1470d8eea 0x1c1c40e872a8eeb) (w 0x12120cec081033a 0x17fc2c1447d88fa 0x2c9e0f489a28e57 0x2ca643a81e91119))))) (q (q (q (q (w 0x2cae34c827506ad 0x247458c4b2d8616 0x11c02483309633 0x2c6404a830b0663) (w 0xc7456c8134965f 0x4542584ad9818a 0x40e00681029663 0x12aa599c11b0669)) (q (w 0x2cde3598b358a3e 0x18943cf881f0ff1 0x1a641ab44118822 0x2ce613983568f3f) (w 0xb8e17782e30129 0xc7a177c825101d 0x2cee2b6880f8cce 0x2cf60af80b502c5))) (q (q (w 0x1d92524c0ab1491 0x18c12f4765904a 0x1b9e3738006967f 0xb5c1c2c70d0709) (w 0xb1c359863f02e2 0x1b12386c6b50c7e 0x2a6438946c58d2e 0xd6c0404a99800e)) (q (w 0x248a5a0c71706b7 0x151c2c54b43840a 0x114c5494b458c32 0x2aae0ab8aaa9527) (w 0xfca4e3c68f138d 0x115431843f3878e 0x156e1e5855a8c63 0x18ba4e6c3cb1399)))) (q (q (q (w 0x1154316462f88aa 0xfae1e283ea8c5b 0x14a21f4c3c507d1 0x12411b452988a6) (w 0x1a60228068846f 0xf9a035c04500d5 0xc1c52d43e7878a 0x1b161ca86c494b7)) (q (w 0xfba085c03f0215 0x10c1f843ef8086 0x17601e805c87e3 0xf6a02fc03d00bd) (w 0x113c31243db877a 0xf761de83dc8c4b 0x89222fc44908bd 0x10411342258082))) (q (q (w 0x29fe1858a7e844f 0xcd2559c5f91565 0x19ec56e4b478616 0x277601e89dc95bb) (w 0x6ea53ac09114e9 0x12dc55f41bb88aa 0x10462278410957f 0x2b42545c30b1515)) (q (w 0x3c54e4ad18cf6 0x2b9e2db8ae6953b 0x2b624dbc5b7136d 0x191c3164ad98632) (w 0x1a323c6bf0ba6 0x1bbc00346f18de2 0x1bbe3858080800f 0x202383c7070101)))))) (q (q (q (q (q (w 0x1cb40e240818e1e 0x71639781c48e17 0x10d2156c74f0559 0x1efc26a44358f4e) (w 0x1cb63e084d48e1f 0x174226ac7bd09a9 0x1fcc2e8472f8fe2 0x17463f785d08e9f)) (q (w 0x19aa3d3c8110cd5 0x205c33547bd9026 0x19ae40a866a8f7f 0x174226ac82509a9) (w 0x20243cb45d1904a 0x1f0640487e88f2f 0xab23f4c809100d 0x202421a42ad9012))) (q (q (w 0x1d3e404874e886b 0x1cb23ccc7d30f31 0x20843b3472d8fa6 0x1c2e410870a8ecf) (w 0x1cba387c8210e1d 0x20843d3472f9042 0x1e5640d87948f4f 0x1d0a3dec81b0f79)) (q (w 0x1e140e247438f0a 0x1e1640e87f6838b 0x1daa383c81d0e0d 0x207c373476b903e) (w 0x1f4e40f8a808dcf 0x1c523c6c8190f19 0x206439847159032 0x1cde40c87368e63)))) (q (q (q (w 0x1eba382c7fd0e09 0x1f1c00347af8ffa 0x2063e38080800f 0x1d5a38cc7770e31) (w 0x1ddc3b947578eee 0x1bc63bb86f08ee7 0x6a1e5c3cb0035 0x105400d43c5878a)) (q (w 0xf261e4801a882b 0x6a1ddc3bb0035 0x107c00d43c7878e 0x1dde426801a883f) (w 0x6a3e3c9470035 0x238400d47ef928a 0x1fce461801a8fe3 0x6a3fbc95f0035))) (q (q (w 0x228c00d47fd92a2 0x20264a9801a900f 0x6a408c8fd0035 0x220400d4813925e) (w 0x205e4ad801a902b 0x6a40cc94f0035 0x5c212401b92ae 0x3e0078424802f)) (q (w 0x109200cc0190849 0xefc1f7442590a2 0xfc61df83f087df 0xfc21f7c44b07dd) (w 0x215c3e343f18896 0xfce22883f28f8f 0xeea323c2bf0c8d 0x12c1e343bb909e))))) (q (q (q (q (w 0xee01d8776878f 0x1fba212c8570849 0x20fc3f8477790aa 0x1fc641d87f28fdf) (w 0x1ff23f9c8710fed 0x20dc40347f790c6 0x201e43288088ffb 0x2042404c85b1295)) (q (w 0x212c40948119086 0x205641988149027 0x206240bc86d102d 0x21a400d481990be) (w 0x206e0458a748037 0x204a40ec4bd136d 0x24d41398275002e 0x207e49a8275001e))) (q (q (w 0x17fc00c800f0435 0x208614c82950be6 0x252412c03100f5 0x20de13882730f8e) (w 0x202241fc3c50941 0x9d4007884d802e 0x107a427c97304e6 0xc4c1ae4851828a)) (q (w 0x225c0f488ae90b7 0x21a6337849e90cb 0xd52440c31106b9 0x228e1c48095027a) (w 0x2ba170c2e105da 0x1a5c1ab48c380c6 0xd52470c30b072a 0xd6247ec13d0726)))) (q (q (q (w 0x1ba2428c69b10a2 0x107a497c2fb05fa 0x19e24a2c3130622 0x1a6c27349478aa2) (w 0xc4c59580169297 0x9cc3cf8018929f 0x2b340888b4692a3 0x2cba4a9c3870772)) (q (w 0x1baa4abc2e905be 0x256e4a6897510ba 0xa524afc66f0939 0x79412a497580e6) (w 0x15f421f83e6936f 0x2a062a78a758afe 0x1912597c5e10ad9 0x1c441f84b49859e))) (q (q (w 0x1cf44024b4b8896 0xb343224b4d8c8a 0x2c0e38f8b02969f 0x64c4f58b5188b6) (w 0x24c449c893f09e2 0x33c36b86d50da6 0x1b5c36a893896a7 0x213600c884c96ab)) (q (w 0x2d5e02d84bd1561 0x2d6600c80170ff9 0x245a5adc05b1561 0x2afa5aec019002e) (w 0x64c27884b916a2 0x2d7e50186b496a3 0xeca4e1c1d71385 0x23ac478819905aa)))))))) (q (q (q (q (q (q (q (w 0x17843224b6186c6 0x1206240853e96c7 0x116c5648b65880a 0x2d9e25c805b0b6e) (w 0x2da600b80190fdd 0x2d9a5b5c19916cd 0x28925b3c7950fa2 0x3841914b6d88b2)) (q (w 0x2dc640c8b6f8612 0x6a5b9c90714b6 0x2dd64868a5b16de 0x205a5bbc7970e41) (w 0x57419180bf060e 0x2043ff862496f3 0x1ad41a582a70b9e 0x16dc2c342a78d1a))) (q (q (w 0x2b722e7c05b05aa 0x13bc29f47ff8bd6 0x2df63a1879a96f7 0x6400b800f1025) (w 0x5c007881096ff 0x1b1c4a14b818032 0x10125c2c6d71707 0x1222577c31f15de)) (q (w 0x5c3fb4b8788d2 0x2da60078b689713 0x9525c5c6d31335 0x4aa5c6c05b0b6e) (w 0x28925c7c055032e 0xd2a5c8c5210a46 0x1d2c394826d0276 0x2d72136c08106b6)))) (q (q (q (w 0xbc1944b5d801e 0x33c45a8b7902c6 0xf4c5684b79818a 0x1e544024b938b6a) (w 0x21cc0708814972b 0xc840fd820d0646 0x2e5e1b1887706ca 0x2e6634086190d69)) (q (w 0x1b5c43e8303172d 0xf341f683fc972f 0x184c2bd859b1737 0x2e7632286430bc2) (w 0x2e7e2a787970fd2 0x15ea5cec54f1739 0xff433c83cd0d3e 0x15f25d0c3ed094a))) (q (q (w 0x11cc1e485d30426 0x19e411982350c5a 0xc0c561859f0b36 0x16e42a786d30d8e) (w 0x2e8e30a87d29587 0x14fa5cbcb9710f5 0x21e25d2c80b0fa2 0xd8443e4b97972e)) (q (w 0x13bc3d24ba78dae 0xf4c2b74ba989d6 0x17ac22d8a3e9757 0x3643ae4a3f859a) (w 0x2e9c5cb4bad8196 0xaf43164b9790f6 0xc8215ec59b0b3e 0xdec5b08ba7841e))))) (q (q (q (q (w 0x116c483899f0606 0x1e643bf8805173a 0x9543a086f90e7a 0x1b5402d84bb0b6e) (w 0xd0c16a86d30d8e 0x3844524b9d8b72 0xf34243877709e2 0x27142bd80c5006a)) (q (w 0x1dec119869f0dea 0x12941d983370cf2 0x12e41bd8685094e 0x25bc1818ac30332) (w 0x258442a88ff12ca 0x16e42a786c70daa 0x24441bd85ce8deb 0x15fc1e68a27120e))) (q (q (w 0x1bd425d8b9d03ae 0x1b1c36a854f0b72 0x168237ac34305aa 0x46c253839f057e) (w 0x93410f83370666 0x1a141d9877d0e7a 0xc0c0cc837b0b66 0x23fc4b2896f12ce)) (q (w 0xc8a42ac34305aa 0x22b41818b7301e6 0xecc1b28199120e 0xd0c36986d516c2) (w 0xdec5b5899e96e7 0x1e643e8877f16e6 0x9543a086f90e46 0x1b1c36a805b0b6e)))) (q (q (q (w 0x2b5a5cec34305aa 0xcdc0838323018a 0x1c7c39e824d043e 0x6641bd83b30efa) (w 0x23fc4b2896f0606 0x1b5c5ce88550b4a 0xd0c16a86c70daa 0x289c47f46f58dea)) (q (w 0xd0c5b5485583ae 0x1f443be87950e3e 0x289c4834b6b8f02 0x289c4884baf83ae) (w 0x2ec63638b7306f6 0x2ebc5d88b6b10a9 0xb5436a86f503ae 0x1ad44118b728deb))) (q (q (w 0x1a0430c868d06f6 0x1b1c4b4896f1047 0x208c485485585aa 0x208e16a86c71222) (w 0x289a5b9c68d1731 0x208c5ce8baf83ae 0x15f237ac6f510aa 0x8da411c54f0b72)) (q (w 0xcd419b88558576 0x1bd637a8b96973b 0x93c10782cd11b9 0x1e6c10f8743144e) (w 0x1a142538ba1066e 0x24d42a785b91586 0x116c2db83031096 0x2b0e5aa86d71262)))))) (q (q (q (q (q (w 0x28ec19180c515a1 0xf4c2028793138a 0x16dc1818ac31276 0x2d5436b893108b6) (w 0x2e8602d89309587 0x2d5425c86d71586 0x13c42444ac3975e 0x204a5d8c4b9019e)) (q (w 0x4645ce4bb381c2 0xc0c0ff82131026 0x2ed63e8880a973b 0x289a5d2cba50c85) (w 0x12aa5dbc6d7173a 0x24c25dcc11b0a52 0x28ec5ddcad107a6 0x2ef636b8827138a))) (q (q (w 0xccc08c81c71025 0x2ef45b9837913f6 0xc8c0eb80c50066 0x2e1418186d7144e) (w 0x2efe51e863e977b 0x12e45db8bbd1275 0x1b5c49e85af16aa 0x2e5c37a8a2d1586)) (q (w 0x8cc01989168deb 0xccc51383230232 0x2dac1d9837913f6 0xc0c1a182d51232) (w 0x2b0e48989210332 0x201440586fd16cd 0x2d9e22d8643101a 0x24942d786191232)))) (q (q (q (w 0xb54363892b1586 0x1b5449081990686 0x932561c6d71226 0x23da3d9c3b30f66) (w 0x1bd65cb86f51586 0xd945b08b751165 0xcc56487230f02 0xd0c5138323018a)) (q (w 0x266c0cc890d0606 0x24fc4d8837b12d6 0x1b1c36986f5124e 0x1bd65cb86d70daa) (w 0xb540cc8b6b0765 0xd8c46c4ac38686 0x6640c888ac96c3 0x296c070877696d7))) (q (q (w 0x49a5bac8e3114a 0xc9419b80c5020e 0x95412981d7043e 0x7942b64bb78606) (w 0x2e064818b80977b 0x2e025e0c5e90c89 0x2eda5e1c6070bea 0x2b3a5e2c7430dfa)) (q (w 0x1e4a5e3c71d138a 0x2f1c55f4bc99476 0x1ea255fc0cf09e2 0x15b25e3c45f0dca) (w 0x24625e5c5470b56 0x15f40eb8bcd903a 0x2f3e30486a50cda 0x2b961a08ae51611))))) (q (q (q (q (w 0x3545e6c1e91799 0xdf41bf86ee97a3 0x2f56291810a97a7 0x29b45e88bcf1245) (w 0x18645b34bcf81aa 0x16942dc8919124a 0x2f445e6892297a3 0xb5406a8341179e)) (q (w 0xd84490892b0332 0x2cf25e6c6c70daa 0x7f4409801700f2 0x1a4c2bd857d006e) (w 0x1824352866d0d22 0x14d43594b3d926a 0x16bc30c86810c86 0x1d7c3f487591406))) (q (q (w 0x2cf45a9889e979f 0xd045aa84b90dae 0x2cf41b388dc967b 0x2e845844b538dae) (w 0x7a418f875f0df2 0xd045a98bd19276 0xbe436b80d50cfe 0xde410f8a4096a7)) (q (w 0x1bf45cc8253024e 0x20044068a030e86 0x16c22d86190c86 0x16942dc8931127a) (w 0x19fc1a08b5317a2 0x2d5425c86d701aa 0x290617c8b850d1a 0x272456883d31419)))) (q (q (q (w 0xc7c3b0875f0df6 0x2cf449d81e90b66 0x12e406a867f0682 0xb3446e82f916aa) (w 0x12ba506c6d71482 0x19bc3498b3d9772 0x16e430483f30d4a 0x1b5c42586c70daa)) (q (w 0x27245dd4b538d06 0xc7c3b0875f0df6 0x16945a9893b03d2 0x290416688dd141a) (w 0x2d5448984b905f2 0x35433f8341179a 0xd8449f4a0d8dae 0x1b5c3698a0d124e))) (q (q (w 0xfc01e8126941b 0x2d4e0078b589483 0x24e25acc4bb1725 0x2b744984bb9898a) (w 0x2dfe49a8b7e9777 0xcda5e6c1070675 0x62c0924bd1894e 0xc7c3348ac097af)) (q (w 0x1f843ef87630df6 0x283437a4bd98ade 0x12f45db4a0d972e 0x1cf44b1805b0b6e) (w 0xb541d9877d0e3e 0x26441a1819906f6 0x1b4c49b898b132a 0x247c36b86d50d8e))))))) (q (q (q (q (q (q (w 0xd8449b4b979112 0x3c4264bb78dae 0x2e5c5db8904909b 0x1a92506ca0d123e) (w 0xbd25cbc6910bea 0x1d02047c08f010a 0xe0c35b4bb78fa2 0x190c29a86b897b7)) (q (w 0x1bcc154861d17bb 0x13ac2444bdf8316 0x15242b64be188ce 0x18e435c4be38bc6) (w 0x1a043594be58a7a 0x1cdc1134be78c32 0x1e842a3854b0c3a 0x2f8c2b6863f07ae))) (q (q (w 0x27243f48be115a2 0x2c8c3b0875f0df6 0x19fc0f485b3063e 0x25b42db862a97d3) (w 0x402315c75f0fd2 0x57c05a813f001e 0x4fe1498acd02c6 0x9f405a800d0201)) (q (w 0xa540b1815f0527 0xee41c6838f00e6 0x22d430585f7027e 0xc7c1b488f303ae) (w 0x2fa44d2862b06ce 0x26144c189590bc2 0x35433f834110da 0x12e4494890f05f2)))) (q (q (q (w 0x25b209fc9931126 0xc7c3af86f9171a 0x35433f834103d2 0x1e3c1f8462b85f2) (w 0x2ac41298bcf17be 0x25b402d85b71592 0x1e6437c87e9171e 0x1d843af8a030e46)) (q (w 0xd044c1886b0eb2 0x2f3e25c868d01aa 0x46c1f986770965 0x2f7e436851f1666) (w 0x1fa4321845b12d9 0x2f7c57b4be99056 0x2fa45b986b306f2 0x26ac2d786190d02))) (q (q (w 0xc7c47981d71046 0x18ac4d28bcf06ce 0xd044368985027e 0x224c4c980d50cfe) (w 0x24a4346890f05f2 0x25b209fc6df133a 0x1d7c37d89c916b2 0xd040f4831f0ec2)) (q (w 0x18ae17c80d50cfe 0x2d2c5cc83790771 0x16c5648ab10316 0x280c391879912da) (w 0xd0443587590ec2 0x2bde25c868d01aa 0x58c0af85f70525 0xe3c039829d052a))))) (q (q (q (q (w 0x75c1dc88b5071a 0x269457b831f06d2 0xb1c16b88f30c56 0x267409f82c1059a) (w 0xd0443689850dbe 0x224c4c980d50cfe 0x4fe494890f05f2 0x4fc149c3611281)) (q (w 0xa4a09fc90f1252 0x24a409f89b30da2 0x38440b413f921e 0xc8c10981ff0c57) (w 0x18aa57bc303144e 0x2f3e19181c70066 0x1e4c4e28a3b16b1 0x16c1e9845b080a))) (q (q (w 0x12e42d98baf12da 0x2d6644986df133a 0x18644d585b9173d 0x14fc3e787e90c86) (w 0x13c44b685b708b6 0x269457b88b50326 0x1b7c4ce84b916b2 0x18aa57bc89316f2)) (q (w 0x22d4315c20d03f6 0xd94513832311e6 0x2f7e1818b5986c6 0x2bde57b8be99282) (w 0x25b44e8c45b13a1 0x22d40c984f117d7 0x12e44d2881701c2 0x2674107820d03f6)))) (q (q (q (w 0x2de436f8a270646 0xb3416a88f31282 0x2bde181889315ee 0x2bdc4d986d117d1) (w 0x2de6262899c95ef 0x2e925f6cbb50c85 0x2e960c984f108b6 0x24a409f8af71325)) (q (w 0x26bc36e8292827f 0x243c36e8be895ef 0x24a409f89af15ee 0xdec5b9413f941a) (w 0x1b5c1b088be941b 0x6400b87f095ef 0x17a43d04be9801e 0x38452d87f097df))) (q (q (w 0xc8c45c88970066 0xc0c1b18365144e 0x22f436b88bf17e3 0x2bde45e8af71176) (w 0x3cc5f9c20d0651 0x1ef63de882897eb 0x23525f4c8c917d1 0x160209fc13f15ee)) (q (w 0xf5c3e94a85950a 0x1ad257bcbe30ae6 0x2fde34683810c3a 0x191431f84591745) (w 0x1a342918bda9747 0x113c22686b297b7 0x122c21783dc97f3 0x1e1c37384690912)))))) (q (q (q (q (q (w 0x42a5fdc7070e12 0x135254cc4691532 0x135623384eb0a42 0x2ff623384d10911) (w 0x269c5ffc6090d49 0xef42454c0191ea 0x38400d4c038782 0x1bb43e284f4980b)) (q (w 0x1224217848a89eb 0x11642778538885f 0x1124226853c980f 0x1dc600387709813) (w 0xaac12685690c7d 0x19e2154c2c70552 0x14f2605c3c90796 0xf72606c45f0fa2))) (q (q (w 0x303e3d6856d0f12 0x121a608c6091345 0x190a609c42b0852 0x250a60ac449089e) (w 0x1b644cf46c98d92 0x117c29f46cb8d96 0x305e18183228db3 0x306601f803d0251)) (q (w 0x265a60dc4eb0a75 0x1e8260ec8eb041e 0x1b9c37487090c2e 0x3840798814983f) (w 0x122421784f49843 0x117438444f597fa 0x245a5d1c6451746 0x15b2611c0e101e6)))) (q (q (q (w 0xb5446e41db83b6 0x17e45c04c25859a 0x23c42fd88ec984f 0x30463018c109853) (w 0x180400c800f1711 0x6a300c9a312f2 0x260400c800f002e 0x30ae2fd86071713)) (q (w 0x2e26301860d1711 0x63e02a818f0255 0x2dfa300cc2b0c01 0x2132615c6910d26) (w 0x147c35b484d92e6 0x3c00b8816985b 0x122a617c9850032 0x1e9437884690192))) (q (q (w 0x30c62f485e30ad2 0x2f8c57b85e90fa5 0x185e30b863e95ef 0x6fe12a81bf04a5) (w 0x7ae02781eb04a9 0xcca619c0570255 0x300c5124c35838e 0x152c0ed4a419482)) (q (w 0xf041de848483b7 0x1fbc0708898986f 0xc84109820f03fe 0x206261cc303182e) (w 0x30ee45680e101e6 0x30f61dc8b331599 0x205261fc6210d69 0x1e341f74c418612))))) (q (q (q (q (w 0x22845124c438f42 0x152c3744c45906a 0xb1c30b4c478f42 0x31262a4856a8c2f) (w 0x49a625c2a30821 0x11a43d34c4d82ce 0x152c3d343018602 0x3844044c4f85fe)) (q (w 0x5bc29d4c5181e6 0x15245de416782ce 0x314e234848a82df 0x201e45880e1100d) (w 0xc8c10681fb1809 0x2eca602c303144e 0x289c191803303f6 0x1e5c3db4bb38606))) (q (q (w 0x315e181832498ab 0x201a62cc0e1064d 0x1fba403c8b101e6 0x7fc62dc89916de) (w 0x14e262ec20f0426 0x283c3214a2b9456 0xc8c0fd8c3a98bf 0x318618188eb144e)) (q (w 0x2892631c9e3024d 0x12dc2438be1079e 0x319e1078a2698cb 0x18f2634c71f0f99) (w 0x245a635c6b3141e 0xc3c1e24c6d806a 0x4545094c6f861a 0x5be2f3816e98e3)))) (q (q (q (w 0xccc19a82351535 0x10f44af45e7871e 0xd41f4486990d2 0x25b254dc49b093a) (w 0x269422d8a15159e 0x1c441f74c7392da 0x25b45a888d48e23 0x17042e189af18eb)) (q (w 0x2c5c29d4c77933a 0x1d8439187d1024a 0x2afc4b64c79863e 0x31ee63b89a5133a) (w 0x23542e28beb135d 0x33c63b89a518f6 0x267427881930972 0x1624111871098ef))) (q (q (w 0x33c5f547118b16 0x2fae27881930972 0xb345d24c7b933a 0x2e9c4d988f30c32) (w 0x243c4a083030da2 0x25b446a83410686 0x169463d89a50b86 0x31ee63b899d0972)) (q (w 0x31ec4d585b918e5 0x13c40c984b9019e 0x1b744a04c73933a 0x26bc2e288d50686) (w 0x2f62639cc7718e6 0x31ca5ecc67b03d2 0x16142e34c778db6 0x27864f0831e98f7))))))))) (q (q (q (q (q (q (q (q (w 0x7a45ec86670cca 0x29a25ecc67b0682 0x289c4874a698616 0x2b9c0eb836f18fb) (w 0x31fe0c880cf0976 0x3f2640c3030665 0x31fc4b64c838066 0x26bc63986df1282)) (q (w 0x8045134c7798ee 0x243c1b888f318ff 0x8045534c8586de 0x1b7c6428940990f) (w 0x31ce63b88d518e6 0xd6263bc1cf04f5 0x2ce2642c3130282 0x321440b8b398622))) (q (q (w 0x7c01089e09913 0x19f40f7831e93c3 0xc7c0118ac09917 0x4ac38e89bd138a) (w 0x31da4f0c0d113c2 0x293c2b94c77856a 0x19ec1e985b5159e 0x32363c583ee949f)) (q (w 0x2372647c4c113c9 0xd844874bb39766 0x1fa43bf4bdf97be 0x324e1f283c49923) (w 0x2d7264ac213122d 0x19dc24e4c978a1a 0x11bc50c89ec9933 0x326e10981ff122e)))) (q (q (q (w 0x324a64ec54f0b3d 0xc945828309060e 0x324e64d8c56960b 0x24742fa860716b9) (w 0x7f410884209937 0x32862358a1c993f 0x24a43428495172d 0x15dc48e83df16ba)) (q (w 0x1a0c24e44959942 0x328e36b89128aef 0x15dc288889d06de 0x24a464d84950afa) (w 0x2d742a88c9311ee 0x11ac48e8ca107be 0x11b427e8a1e892b 0xfa224ac929092a))) (q (q (w 0x130424e843d13fe 0x1254491867d11ee 0xd0c16a8b8c892b 0x27fe3cb87ce8aef) (w 0x28722e7c4bd0b9d 0x2ed43224495892a 0x245a650c53f1927 0x1252652c20703ee)) (q (w 0x2b8c094449588d6 0x75c62b4ca784aa 0xc1c64a832898af 0x19ec49183230612) (w 0x125448f867f11ee 0x1864363892a892b 0xb541a1819916ce 0x31b42bf4c958b5e))))) (q (q (q (q (w 0x125433a80b7060e 0x160a636c2090642 0x8145364ca99422 0x2bc450884949957) (w 0x32a43518c9b08da 0x247c36b89131956 0x31b447b867f1252 0x64c0924a11892a)) (q (w 0x247427e8c9695e3 0xf2c05984ae98db 0x211c24d83f3006a 0x12542a785530ce6) (w 0x1a264bc55118da 0x32a613082630152 0x130448f41d183a2 0x2844491867b1957))) (q (q (w 0x11ac59b4a118d0a 0x116c31e88011406 0x1b5449589210c32 0x1304327864d0d8e) (w 0x245c52d88db0bd6 0x23dc48f80e501f2 0xfcc33e867b1252 0x249449189271232)) (q (w 0x16942df85c30b8a 0x284624a88471422 0x1a4464d87a316b9 0x1a123d1c91d0d26) (w 0x1b4c4944b37896a 0x22f41a18ca2995b 0x1ac429e4ca39422 0x1df43e686430766)))) (q (q (q (w 0x4ac390871f0fd2 0xb5402d845b0b6e 0x24ac48c8caf8332 0x244c36a86c71242) (w 0x12540628ca30dae 0x249c59b8a11117a 0x29d259bc929195a 0x23dc491855303fe)) (q (w 0x3448f867f0cf6 0x29d659b887b142e 0x116c25b81951941 0x7fc1904b3789e2) (w 0x23dc4918ca1860e 0xcca651c67f0cf6 0x1ad410f8379061a 0x20043f18a030b16))) (q (q (w 0x193c32686190c86 0xb5453a85a50ca2 0x32ba658ca11117a 0x21ec657c4bd0686) (w 0x248c33e88f701e2 0x116c65889250b72 0x284445e8495018a 0x2484369892714ea)) (q (w 0x24ac36b89130daa 0x2464651891f0d8e 0x328e28f8c8e94eb 0x245a53aca751251) (w 0x29d424a80e501f2 0xf9401985829963 0x160c24c8c969967 0x248c49484950afa)))))) (q (q (q (q (q (w 0x126665888f70cfa 0x125407680dd122d 0x37c48b4cb594ea 0x23dc33f891f01de) (w 0x37e53a8495196a 0xf7c349869116b9 0x24a448e857b0cf2 0x32cc48b80b70172)) (q (w 0x19fc48f867d1246 0x244a5aec49514ea 0x248448c881d903a 0x2d7464b84c90dae) (w 0x1254062849903ae 0x37c43d8a11117a 0x247c4948cad124e 0x23dc33e89230cfe))) (q (q (w 0x24a42608c968933 0x19f4491867f123e 0xf94019857e96bb 0x2d7433c80b7122e) (w 0x126464d846d0d26 0x247c4948a75092a 0x23dc33e89230cfe 0x1b5c40e89208933)) (q (w 0x22f424a80c50daa 0x249c06f887b1422 0x207648c8929195a 0x124c48b80b70cf1) (w 0x236c3048581006a 0x20740eb81e30f46 0x29d450888bd092a 0x248c33f891f1252)))) (q (q (q (w 0x126a249c8f70cfa 0x15442ba8c6d0d06 0x248c24c84930ce6 0x19fc33e8929123e) (w 0x1bd445e449391ee 0x247c49483151422 0x37e06f84931962 0x2e32249c0d517b1)) (q (w 0x132c43d4495859a 0x1dc41ba4499923e 0x1dc631a856c8deb 0x3fe07f800b0209) (w 0x23da082c1991401 0x1e8e0eb81e9144e 0x18fa40ec9c50911 0x16dc3214a018bd6))) (q (q (w 0x286c1d94a1188b6 0x29d6263887a9437 0x2eb25aec03707cd 0x2f2a5d6c4eb09de) (w 0x3344f54bcb83d2 0x31b6332857097b3 0x2db264bc2c10c85 0x165419c4b6d88ba)) (q (w 0x21ec48f811518e2 0x12d448c84bd096e 0x21ec638891e995b 0x12d425e84b718e3) (w 0x1aca659c9191963 0xfcc6594cb58d16 0x13f424e4cb3908e 0x6141e3852901de))))) (q (q (q (q (w 0xcdc256830f061a 0x247c2ca811508d6 0x12f425b8cb110f6 0x24846598cad1232) (w 0x1b5436384b50d0a 0x127c0158130995b 0x155433c40ef81de 0x134160825e9963)) (q (w 0x101432181d71967 0x28ec3cc87e90ade 0x32de413882d1056 0x1643c683f11561) (w 0x1dac1bb4cb98f42 0x24bc18f4cbb8e12 0x7a45848ad900a6 0x116c32285eb06ee))) (q (q (w 0x1bbc384876b1232 0x211448a891b0c3a 0x2462029c5a501be 0x6540cd80531422) (w 0xecc43d8187031a 0x1d8c3a187e9020a 0xb54417882b0f06 0xfb4026840280a7)) (q (w 0x61c08a84b10266 0x1e5408283b310f6 0x284440688050f06 0x1ae428f891908b6) (w 0xb542d2892b1242 0x2d2c1e883fc95b3 0x3ac09a4cbd9722 0x100c1e9804d123e)))) (q (q (q (w 0x1e541f88cbf87fa 0x1b4c493845b100a 0x22740cc887b030e 0x66c377878d032a) (w 0x24840c688451236 0x330636b89130daa 0x330e3cd80c514a5 0x2d2c08a8cbf025e)) (q (w 0xddc5c881e9151e 0x330432285eb0bd2 0xb542d280df122a 0x186448c845b0c2a) (w 0x22740cc887b030e 0x66c384876b032a 0x14c56c861d108a 0x1b4c4938cad0d0a))) (q (q (w 0x24840c686c71256 0x246c36b89130daa 0x32fe3458a248ed7 0x13442918cb91979) (w 0x191429f853d0bd2 0x1e043ca87e90fa2 0x1dac1d9877d0efe 0x187430a891908b6)) (q (w 0x246c0298ad90c32 0x24ac4908845122a 0x1b5434285a5195a 0x1b4c49382d50d8e) (w 0x21ea029c6d71226 0x1ae4082851f1662 0x20044068a030f06 0xfcc48c86191422))))))) (q (q (q (q (q (q (w 0x14c49185b9124a 0x249c490884705aa 0x244c36986851256 0x14e36386d50dae) (w 0x147c2978c8f0ca5 0x2e6435c83b30cc2 0x200c5018783138a 0x37c3218801101a)) (q (w 0x134648c845b0c32 0xf445438a3d0ad5 0x194e22d85470bd2 0x2e6435c86891721) (w 0x11ac24d476b8c32 0x14e448f84e915b3 0x32dc5c883cd07a6 0x162c31e821f0bc6))) (q (q (w 0x20ac3e887c10fd2 0xb24329876b105a 0x151c22d84d105b2 0x246449186190d02) (w 0x16fc2e1892507e6 0x245448d8053117a 0x248406f8847108a 0x1694656892b124e)) (q (w 0x1b5c48986d30d0a 0x190a029c6c70daa 0x1f443f4853d0756 0x14f21d5c82d1056) (w 0x13460cd82d917da 0x14f4603819918e1 0xb54508880b0fa2 0x194c49185c3117a)))) (q (q (q (w 0x1a2434584d1144a 0x245448d83ab0d66 0xdfc2d280df108a 0x1a0430c845b06fa) (w 0xeae423858507e6 0x178c3f28a3b1891 0xf4c04b8b910b16 0x248c04a86530a8e)) (q (w 0x87c45e85c3045a 0x19dc43d8333192a 0x12ac48f81150236 0xeac28f8c8f0962) (w 0x161430c868107e6 0x211c42289151236 0x249c49080df123a 0x1b4c34285a5195a))) (q (q (w 0x14c1be83790daa 0x1b1c49586d71226 0x17440ed826a8757 0x1d142a4816f0bc6) (w 0x5be22d8709197a 0x2c2412a8baf11ed 0x28ec3ca816f00b2 0x203440188050e86)) (q (w 0x1aac3588a111002 0x37c42289151236 0x5be16a837d06fe 0x1b5c48983a700a5) (w 0x87c08a833889a3 0x1e8c5c6824d10f6 0x134429e87d50e86 0x5bc16a845b06f2))))) (q (q (q (q (w 0x16e449185bf117a 0x1a142d283ab124a 0x24843698927195a 0x1b1c49580530daa) (w 0x2fba029c6d71226 0x24620b7c78d0bc6 0x2d94095405380a6 0x202c37e87950fa2)) (q (w 0x248a1d5c80d100a 0x161c3bf83d3173e 0x186435889250766 0xb6402b83ab0c86) (w 0xff2268c45b0332 0x13bc1e7853f13fe 0x187430a8b4b1722 0x161e22d85230c32))) (q (q (w 0xff432182c91695 0xeca2e8c7970fd2 0x208a355c37d0592 0x236c49187a3840a) (w 0xb3c2f085e3117a 0x2014321863d05aa 0x2d2c5c883fd0f2a 0x1f3c29f84ef0d56)) (q (w 0x148c49285d10efe 0x2454422858708b6 0x1f8c3c845d19236 0x236a5b2c3fd0b12) (w 0x178c1308b439686 0x18f410f82c1059e 0x1f8c402858b0c86 0x2fb62a687910f2a)))) (q (q (q (w 0x41c335847b0249 0x87c11283390386 0x2d0c13341c38e42 0x18f416082cf0bc6) (w 0x162c3f188010c86 0x2fb4202804d0386 0x1dac344854d06f2 0x1c2427787370fa6)) (q (w 0x20ac355853f0dde 0x245448d877f0f9e 0x116c0cc80df108a 0x248a0e1c8bd0d02) (w 0x1c240eb820515ee 0xb3c164826711b6 0x1014321804d0582 0x70c3cb89c90fd2))) (q (q (w 0x37c2e88c95117a 0x161c22d85210a46 0x21ec0cc868309a2 0x247c36b8913098e) (w 0x32b402989190982 0x1b4c49386c71256 0x245442286d51242 0x1dd446d41c39236)) (q (w 0x190c31e82cf0bc2 0x16242a68b90844b 0x1f8c3c183f70d56 0x894400880d0756) (w 0x116c3408c95117a 0x244c0cc84d10b0e 0x249c363892b0dae 0x211436a89210da6)))))) (q (q (q (q (q (w 0xf3c1e6891b122a 0x245a2e8c3d31246 0x2fc0e588bd0416 0x139c1d5867900b6) (w 0x1a8c34f863d08e2 0x15ec2bf85e11936 0x248c2e889250a9e 0x161c0e183cd07a6)) (q (w 0x247c0cc845b09a2 0x131c260887b1232 0x211448a891b0a3e 0x1b1c49589271242) (w 0x1b5436b89130da6 0x2fe0298683195a 0xf341e982251245 0x70e32182d5117a))) (q (q (w 0x81449286bb1245 0x994133821f0462 0x10140e18caa844b 0x236c112804d1232) (w 0xb0416a82cf117a 0x1e543e487e30c86 0x14f43e787e90f9a 0x13041e9891e8387)) (q (w 0xfb4491891907fa 0x8962ce85a10a9e 0x208c47b81e91245 0x19140eb85e1144e) (w 0x8c445e82d5049a 0x18644928225043e 0x1e543f481c30c26 0x1f543e687cf0e86)))) (q (q (q (w 0x1a2465f41c38a7a 0xeae22d8918844b 0x317c35c41c38386 0x13461be861d0592) (w 0x2fc0e1819914e9 0x1b1c49589271242 0x1b5436b89130da6 0x2fe0298683195a)) (q (w 0x208c1b6820911ed 0x1fa432085e10bde 0xb2435c882b0387 0x161e491837d0c3a) (w 0x167c1bc84a70671 0x1f543c182310766 0x1c240cd82d90a7a 0x153c422891b0b0e))) (q (q (w 0x129c2cf45879246 0xde411883390ba3 0x4ac24083fe8cd7 0x1e0438f87950fa2) (w 0xb6402b83b30efa 0x1dfa240c19908b6 0x187416486ab0386 0x66433584811722)) (q (w 0x13041f8887b123e 0x1e343fa8587098e 0x246c3d086e50fa6 0x116c4958845122a) (w 0x2494491854f1242 0x208c10288da8387 0x1902240c5e10bca 0x1e8a2c3c3b31922))))) (q (q (q (q (w 0x6642c346bb8c12 0xb3c263866b10f6 0x185424086bb11b6 0x249445e854f0386) (w 0x16c42d685b71246 0x24ac493892108b6 0x1b5c48986d30d8e 0x14c3418cad0daa)) (q (w 0x12620e1c919017e 0x14f429c819909d6 0x326c1e6857a8903 0x248c49284850a9e) (w 0x16c42d684eb08ce 0x27142608919123e 0x14841d584810f96 0x249c49080df099e))) (q (q (w 0x244c36986c71256 0x1a0c65686d50dae 0xeca240c0bf00a6 0x19ac46d8783059e) (w 0x14fc2a786bb0faa 0x13bc4918925117a 0x6642d885ad0b6e 0x130443d8919123e)) (q (w 0x249c4908459098e 0x1b5436b89130da6 0x2fc0298683195a 0x1ae431b83b280a7) (w 0x1f243ea8a030f06 0x12641d5853c8933 0x70c1bf8523031a 0x32b405f848100a6)))) (q (q (q (w 0x1b5c48986d51242 0x1b1c49586d3124e 0xd420b83e880a7 0x296c5198916817f) (w 0x305a0e1c321041a 0xf4c48f83ab81e2 0x70c46d81e5147e 0xcf443d88f70606)) (q (w 0x16fc49188bd0686 0x37c34285a50b72 0x1b5c48986d51242 0x37e02986d3124e) (w 0x208c0e1cb5d0af5 0x153c20c85f50903 0x23dc1188ab48c6f 0x21ec1a1833f117a))) (q (q (w 0x22f2335c4a7098e 0x23dc48e834313de 0x1a0c3358a75067e 0x1b4c36b891301be) (w 0x37e48c80530d8e 0x236a335cc230645 0x247c5d282cf1372 0x227426384c110f6)) (q (w 0x1b5449082290cd6 0x24ac30c86d71226 0x249c2d684b50d8e 0x29d2335c3030da6) (w 0x244c33588bd0686 0x982335c0530dae 0x21ec1a188bd194a 0xe7c26381190562)))))))) (q (q (q (q (q (q (q (w 0x19ac19983370302 0x246402989130606 0x249436386d70d0a 0xcfc53a42b181be) (w 0x244c34282b111ee 0x2cca158c0530dae 0x12bc5868677030a 0x147c29e466b8962)) (q (w 0x23dc6528a268f47 0x21ec1a1833f117a 0x247433581150232 0xac442383f30d06) (w 0x244c363805301be 0x952029c6d50dae 0x1cf438f812b063a 0x2db434486b481bf))) (q (q (w 0x14d432142b18c72 0x211606f87cc8c73 0xf9a423c45b0a79 0x154c2bf857d0c0e) (w 0x1a94336857c91b7 0xf9c303843d122b 0x246e2d38b449233 0x169c340861915d9)) (q (w 0x248e2de8684923f 0x12c433b86c10669 0x1a12492c115140e 0x20743e54927898a) (w 0x14e0298928903b 0x28ce35f82bf073d 0x2a1a2d0c5bf0b41 0x289253ac45b0b5a)))) (q (q (q (w 0x932576c61d0c2a 0x124a5a1c5b303d2 0x2c0c0954b4587a6 0x2d760628c569607) (w 0x1a125f6c107066d 0x27142424bef8b72 0x31262e186849847 0x10125e4cbc907f9)) (q (w 0x1b9a5cac645172a 0x288262bc0c901a6 0x28a429d4c5f81ee 0x75c2bf4a298d6e) (w 0x19143f4872098e3 0x32560cb82d70252 0x994130802900d1 0x287e2358a1e9937))) (q (q (w 0x1a2652c2c104c9 0x2772655c325004e 0x68404a4cad88b6 0x32f61758aba9973) (w 0x162a65cc1ad1971 0x4ca65fc2a30542 0x203c2b74cc18222 0x126c24e83cd018a)) (q (w 0x5340a7853e901f 0x4542618a12829b 0x2540888338829f 0x130e17882e5071e) (w 0x14ea623c549188d 0x122a276c4ed0a42 0x33162b48c3108ce 0x331e24586650ad5))))) (q (q (q (q (w 0x7a417e80c7063d 0x11162228ae09993 0x2b8615b82bb03a9 0x332e34a869b185d) (w 0x11943308c2d09cd 0x16c25e812a999b 0x5ce0b98aa2999f 0x2d4a551c5bf0d09)) (q (w 0x18c04a4b539152 0xccc6058181057e 0x19b433a8557066e 0x16fc58f85a10b3e) (w 0xa6a668c0450462 0x192431682f30bb6 0x18c0128261071e 0x191c35f82bf0052))) (q (q (w 0x19d4186859d078e 0x334425383370672 0x1a141188b1f008a 0x28ec56845db8b7e) (w 0x190c4018647938a 0x167a669c3d30b62 0x82c0fc8cd5878e 0x19d419b4cd78a9e)) (q (w 0x16fc2d0859d094e 0x1afc31645a18462 0x336633a85550666 0x28cc101808505e5) (w 0xc3418583b5078e 0x167c25383370672 0x2a34324823119b2 0x8c42ed826304ca)))) (q (q (q (w 0x176e2df86850b42 0x176c4e7c30f139d 0x176431645db8462 0x1afc19b80bd19b2) (w 0x2f61878333057e 0x9922ecc36f1281 0x165c66c8cd10c92 0x98a324c2310b7e)) (q (w 0x86a054c2610152 0x2d1266dc00b002a 0x265c5a2c4bb0b6a 0x2594445898b119a) (w 0x337e18683c699bb 0x338619e834110f9 0x338445f833f10e9 0x33962ca83f299c7))) (q (q (w 0x9e09780270265 0xcda035c06b0265 0x333a673c30d0466 0x1232674c1990686) (w 0xcd2246c3c1077a 0x169c2c54ceb822e 0x33ac04a4ced8a8e 0x204419f881299d7)) (q (w 0x240c19f893499df 0xc3c1c78cea99e3 0x2614114822d102e 0xcfc4a04ceb8092) (w 0x33d636e899099e7 0x33de36886dd1361 0x243257acaf51221 0x246a67cc93f067e)))))) (q (q (q (q (q (w 0x18242c14cfb8d02 0x207640e853a99fb 0x33fe2a385a70ad9 0x24da680c5230d6d) (w 0x1241324d03867e 0xadc13d4045808a 0x341e5aa899c9a0b 0x127424d80e50789)) (q (w 0x342e36b89929a13 0x2fb40914d0d926e 0x1b6c36f893e9a1f 0x250c366893e9a23) (w 0x1b4c4a04cf799ee 0x1b5c4d74d13927e 0x344c68bc6dd1a2b 0x32e665c83b89a27))) (q (q (w 0x346649d82cf11d9 0x346e49e82cf11dd 0x347649b82cf11d1 0x347e47986c711e9) (w 0x34864c986d31321 0x348e4d786c71361 0x2672692c04d04cd 0x81c1944d279716)) (q (w 0x1a5418283589a53 0x1fdc07088ae9a57 0x34a60798d289a5b 0x1fca51cc3071471) (w 0x2502697c1f7040e 0x34ce4a18d318d8e 0xc8c0fb82071881 0x13c440e4c418652)))) (q (q (q (w 0x1784320481d832a 0x34de304827a9a6b 0x1a041be86230d69 0x242419f893a9a73) (w 0x34f610f8cec9a77 0x228c0bd821d04f5 0x32e417382f1012a 0xcd4199822d0452)) (q (w 0x28ca10ec30b070e 0xccc19b88a38302 0x24f2519c2310b3a 0x241265cc90b067e) (w 0xed41324d039a06 0x8c419b4d3f8656 0x350e4e28ac09a83 0x9ec4df4d45879a))) (q (q (w 0x241c19f89389a8f 0x2af61868abc9a93 0xba4031820304cd 0x1b1c19f890e9a97) (w 0x34c63688d309a9b 0x353e130802904c9 0x23fa698cd4d1a61 0x15ba6a6c931067e)) (q (w 0x2a41794d519386 0x1b0425942f384c2 0x205c08c847313f6 0x1b1c024823107e6) (w 0x205a6a9c20703ee 0x81c6a983370232 0x1b1c1818a2703ee 0x31661848c589aa7))))) (q (q (q (q (w 0xcda698cd531a61 0x33ba6a9c0470092 0x355600880090026 0xfa2679ccf3121d) (w 0x355e24f849d087a 0x356628784ff001d 0x356e0fb82070791 0x11bc6ad86770649)) (q (w 0x1b1c69888929ab7 0x2b7e33d8ade9a63 0x1f6c663831b15b9 0xc6e2d883d30f6a) (w 0x357602380490671 0x29aa6afcd290f8d 0x33c44434a6b80d2 0x20ce6aa883299e3))) (q (q (w 0x60619b81810665 0x15ba131ccab04c5 0x2222655c3d30cf6 0x5040b04d558982) (w 0x358e36988929ac3 0x12ca6b2c5a10d09 0x98a6b3c4730232 0xc0c0fb82290152)) (q (w 0x98e1038a2683ef 0x28a432786611039 0x31407088b509e2 0x1a0428f8a930186) (w 0xde41f989ab1ace 0x46419b83350462 0x664131881708e6 0x21b425e81f70606)))) (q (q (q (w 0x349c4b68cf31282 0x17143198d311366 0x358c36d86d30dba 0x171431989ed1a42) (w 0x227c19f889a83ef 0x349e28f8a2a84c7 0xfc46638be102dd 0xff408f83bf0896)) (q (w 0x1e543da87db080a 0xf4c33d845b0b62 0x28540678ad2823f 0x34f20b7c19309e2) (w 0x151c4158cb70f82 0x105c26b8a9a996f 0xfcc69ecc8f167a 0x11ac26085c30b7e))) (q (q (w 0x18c1334d6393da 0xed419c42f185e2 0x7b42f58cfe9ad3 0x1b5c4b64d6b8cfa) (w 0x12aa6a6cd4d1adb 0x28b26b7c3330cee 0xf2a6b8c3410686 0x126c24e80350166)) (q (w 0x35d618580529ae7 0x1fa45cc83a90c85 0x18643e487cf1406 0x35e610289149aef) (w 0x200450183a31731 0x35e446c82cf0c86 0x18646bb853f09d2 0x243c6a6845b097a))))))) (q (q (q (q (q (q (w 0x22ec2e18a2d0332 0x33526bcc5e11ae2 0x153c3ce8a9d017a 0x32e42d0c2310b42) (w 0x312431985e11af2 0x22ec2e18a2d0742 0x170c2d0479d9ae2 0x1a5435245a19892)) (q (w 0x13a4506805319ab 0x35dc400853f1406 0x18cc2d08cb9150e 0xe846a6845b097a) (w 0xd8c0294d778332 0x147c27381431af3 0x98c40587d10a7a 0x23641678b370c8a))) (q (q (w 0x1a7c5e1860908e2 0x6643ce8d770d46 0x12f4516890f0742 0x27b44828d4d08b6) (w 0x1a7e6b888bb0b86 0x50c3e887a309cd 0x2cdc32282631016 0x182423888d9059e)) (q (w 0x12f42f086a31786 0x98e0cc83a108b6 0x1f4429f84e90d49 0x99a3cec80b09cf) (w 0x160c48c87a38056 0xb0416788d9040a 0x32e430c879d0c86 0xe840cc82630b42)))) (q (q (q (w 0x1a34516890f00a6 0x27b4482869f0d0e 0x353422d84bd0c66 0x98e6b888bb0b86) (w 0x178c2f48b9117c9 0xb241d482d90762 0x20a4321863d145a 0x241408f87cd100a)) (q (w 0x16fc6b289ed0c26 0x240422d84bd1216 0x35c445d884111f6 0xea613189091a9a) (w 0xc2c11683910665 0x23e41648b908763 0x15c09086d7108e 0x358c48283d3080a))) (q (q (w 0x190c2f185e9121e 0x1e643e88801150e 0x14ac35387eb0fc6 0x23ec480845b097a) (w 0x35c445d88431082 0x186413189091a9a 0x178456f41218752 0x190c401879d1476)) (q (w 0x25c3448b910592 0xde404a8b990d72 0x1a541d883330302 0x66450680530616) (w 0x243c65b86d711f2 0x241453183d30ca6 0x12f429586a71ac6 0x210447d890108b6))))) (q (q (q (q (w 0x35c445d89031086 0x4842c5821f1a9a 0xea42a386810c32 0x2a02090c2631212) (w 0x359454e80bd19ae 0x242411882638a9e 0x16b42d889ed1216 0x18cc45d81210b4a)) (q (w 0x98a090cd711a9a 0x1b5c4d5426393da 0x98c2d0ccb90753 0xe3c599809484c7) (w 0x98c11885a08d3f 0x21c0348a4484c7 0x1694319826280d3 0x12023cecd4d0b5a))) (q (q (w 0x166c15e84190ba6 0x1b5c46a44818a9e 0x1e742e9cce30b37 0x1e760908d71023a) (w 0x1e7446785db1341 0x35c46a685ad0b62 0x35ac51e8a868f3b 0x325c64d4a818bd6)) (q (w 0xe7c08f8085100a 0x12f408e8d3b126e 0xe3a08fc9ed08b6 0xf1c08f8d3f00c6) (w 0xce4186830b057e 0x184c02584a7066e 0x33445468cd8823f 0x1a1405e811f0b3e)))) (q (q (q (w 0x8c458f8d6504c6 0x18cc35385850b7e 0x1e74090833f1a9a 0xa413040bd8b42) (w 0x291411682e500d2 0x18c33a869e80d3 0xed4130411f953a 0x2a92131cabd03f2)) (q (w 0x273c1318817023e 0x31aa08fc5c30dae 0x15f425985e10a3e 0x1a7c33a8677065a) (w 0x162a172c20b05e2 0x20ac33c87c10a8a 0x147c29486b309c2 0x2141878d6708e6))) (q (q (w 0x1a9c1728ceb102e 0x1a043ce845b0a56 0x87c36b80bd0c32 0x170c034811f0452) (w 0x22d2172cd4d023a 0x1f9410e89c51762 0x1984346858b00a6 0x47c10f82e50cbe)) (q (w 0x2f430c86810f3a 0x27b409086d714ce 0x47e08e85c300d2 0x144172c1e11989) (w 0x2b7c2028ad100a3 0x28ec3cc80d507a6 0x1f943f58937138a 0x1a0430c8ced1ac6)))))) (q (w 0x24b442489331972 0x116c25e852b0d4e 0x8c4024821f067e 0x48433e8d4d0b62) (w 0x10c225805085e3 0x300c5b2840515a2 0x19f42d880d507a6 0x518a8e))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(3,14942159955973048942596),(7,1053962173398220933),(11,1053962173398220947),(12,1053962173398220963),(13,1080952980809744496),(19,972865490711134341),(29,89070240825351),(34,127555161366663),(40,2182528098360151760958419138302530259529603900432930218009),(41,1523770),(46,9740205143287027277828),(47,9740205152083120300036),(52,1044941228167471256),(53,65288193085858804929790084),(64,14942214005766452543494),(71,1080969475564830879),(84,1044928033423917201),(94,445709495944597574608038076441),(95,125359024021653),(111,69952732866674351416559537389540941832),(119,7969952822022146015365),(127,954862087519273109),(129,7822230224806444441746),(130,96717644530288697490612249),(133,152834129715218),(143,20920039430589702549007584399940450819660963061785),(144,54406347864613123120332825),(150,53198971810228306418278551),(159,8117522257819062239384),(166,12986944725439259844629),(167,14295810201),(179,12986944727638819987479),(183,250093207633782277213681590297),(185,7600855791170697257094),(191,1004422576154566802),(192,11946737823),(199,693273020434064475570141560849),(206,1582186419313723367543556622385158),(209,8301962670360853979270),(215,71333670855769177309012108),(218,1008911880453062808),(221,76776013998561125484421298),(223,89464347826477860678557704),(225,71335183677961896250146981),(226,130869835760325128897200163),(232,70126073120656464188473476),(237,107598678076773038303813667),(245,732891939054749633958316810245),(251,132502493790265),(267,1026919682631073957),(270,7600927855912097652870),(274,2576170576490284032236265043787782),(275,1324114368627269666),(279,9408884439714182324393),(283,1035923583082487970),(300,139105066270805),(305,8560320680630114631843),(310,15768827496442123310264593983873584913044992463107832351424518),(329,138551350485045),(339,285875019621617887318861433984877724999413681929453574),(340,61150491679154695724379621547013693481),(342,128452426897000134244384806),(344,285857938220871420857732831932730469282040426294132742),(348,111225344855152483302244369),(350,76775645036654204836135110),(365,1582186420220897410657437207363590),(368,510089633756252594936701231238),(369,8892258482369632387206),(370,2084280747405924046104991157159471222464530571961500221444),(375,124826092412252981700476978),(376,31905123151040848867777080647873929241),(377,594281343638853625652685619364),(384,1032478869355459468289701797907),(397,69952976317502315007596227934003077173),(408,12752142471),(426,104466155389082),(429,14794640053176776130566),(450,193137991266184144307630505990),(452,7600927858112328761478),(455,927847638929375366),(460,9408767324131020636294),(461,1148531167496110214),(462,7600927850414539522182),(468,15436619878),(469,14295670937),(472,12550791337),(477,89070240825411),(482,887298196832829572),(483,109412279795844),(484,950348591616016516),(485,1022406185653944452),(493,11953868503918762827780),(494,11953940561512800755716),(499,116561924366468),(500,125358017388676),(501,125358554259588),(503,21878079559),(504,21878325319),(505,15436669062),(520,277332120402588647808542720046),(522,923326993851793540),(527,986377388634980484),(528,1058434982672908420),(530,128657491853447),(535,102762974708232082422341652),(538,128452353245149422426816524),(546,1031448573240443021),(559,12396716465226405969936),(574,484618585038254266976980523600410250084373),(576,76775645027646455691247814),(579,12544200349672429617172),(582,12544308438262509756436),(583,2695489),(585,257522056795314166893839196185),(586,732894658104826097096957657113),(588,7160005061015046789986060534743072),(609,62266800950595908302741638),(616,38387564205351178317865007),(618,124826276897697671475273754),(620,121510733480134),(621,995415926924337330),(627,1062229027489381840857804177440),(630,106390158035981287140098077),(634,3791284592382675540215411957073816939433000980),(652,1135030266232471708),(654,1071984270167023814),(658,123709756735686),(660,1144037465621479582),(685,1053968771944571042),(699,89464679944441726964629529),(707,2292184664665230442981362846007328),(717,12953387048),(743,2292152467645665379608441160802329),(744,8560329705974532456599),(745,756688304107593768),(748,138551350435869),(749,1892521),(755,69823067010595798060761222),(768,9335119983066211024996),(779,111225344855154133039439913),(786,13503521126143666995246),(789,9297974259800998125717),(790,1144046262788374702),(791,1144046262788341934),(792,1144045712696983726),(795,9335110974768318030036),(796,911158025127196119509978447905),(803,1032473428561955796014757871636),(804,8818584123553336336530),(809,2576153255908868142871976748884041),(821,9371954914522065059990),(847,7600927850964630765702),(853,96718751551107551981854752),(860,1720444884026638398),(861,1139537714687090857),(866,140203706269883),(868,1139516267297505344),(869,139101173956704),(876,58492846981491014014678061379697770512),(881,14351864145614343290884),(882,14352044320389790793794),(883,14499438098204019703812),(884,14647012050793696116740),(885,1582191371073917402547305542893572),(886,14794766178158820032578),(887,14610172612439680614406),(888,15089733908562725355524),(889,15089787958356128956422),(890,1338797507697086627684096847953924),(891,3449141),(892,3481897),(893,3514709),(894,3547417),(897,3252489),(898,3285261),(899,14351918195407746891782),(900,14462598659850004201478),(901,126034132481866612198375459),(902,285879952189649324631225289022997451023834590292025350),(903,126035018123768025208995866),(904,3991994022093162792976290963155454355017170950),(906,3252503),(908,3350807),(911,3449113),(913,3514649),(914,139105067114622),(915,3219739),(917,8892375604548789969060),(918,129661795582611912733114394),(919,126035018195834416413818922),(920,3252517),(923,3252519),(926,3449129),(927,2531625),(929,3547433),(930,3219755),(932,3285291),(934,3416365),(935,128452869835063674763231274),(939,3350833),(941,2531609),(942,2150158270771006118228631549427716),(945,3547445),(946,3383611),(947,3416379),(949,4259615215139179625607818890244983145778774022),(952,7220825055145358928876528921354276),(953,3350845),(954,8707908163811694452905),(955,89070240825416),(961,3547457),(962,3187055),(964,3252549),(966,3252551),(970,3449161),(971,3481929),(972,3514697),(975,1058450378587521194),(976,14610298737421724516418),(977,8560176556096189923461),(978,15053020595190753755202),(979,126035018231867610875183154),(983,3285329),(985,2109531549725297279084583350206496),(986,3449173),(988,12148162581),(990,115759148765143262890180658),(991,129359564235807841105625138),(992,3481959),(995,113810326306948),(1000,3514721),(1001,14499618272979467206722),(1004,2109531549725297279084583215955976),(1005,3449189),(1006,106389641527147773028802592),(1009,3383655),(1011,3449191),(1012,3481969),(1015,774708206148550700),(1016,756693807639068712),(1017,1144003375592931454),(1019,1026909785281298532),(1022,729668911339962396),(1023,107598567364772951415431204),(1027,8486317514509389709340),(1028,954852191243370580),(1031,3969951909772648927365849616928851180145516580),(1032,810737003167514676),(1033,864780198695960640),(1034,729666712316706840),(1035,138549337931908),(1036,1008895386771816544),(1037,9224214307852434792592),(1038,2352999702804218903703022731501588),(1039,65893984305373307922112576),(1040,40047415448407144779377222727096402060),(1041,129757876101284),(1042,918842636349079693),(1049,864790094703288377),(1051,463041867043928677747883294852),(1055,544758000333823975430472908932),(1058,58654294902502566496877177377158012936),(1059,106389641527148872540430368),(1062,1053962173800874068),(1063,65894279507321682803384404),(1064,66195699228919954670665860),(1066,1035932928931324066),(1069,1126002722589589651),(1074,8412471988114417819676),(1076,1130522268021661844),(1088,1126002722589663386),(1105,1076465876877131927),(1121,62870636635070970534658181),(1133,76473118411316370439692420),(1136,17114292394),(1150,102815747006621),(1162,9335115478367811109028),(1163,837758600931737658),(1164,76473118411316372654293124),(1165,108203546859990918712041510),(1167,13208440776058035019846),(1169,16175128792),(1170,140202229678233),(1171,1900769),(1175,14647012061241271173124),(1186,986391134744920196),(1187,1126029114828538034),(1189,8191345281055680061594),(1191,65894058146394448495747219),(1192,539804124335263322077496975523),(1193,62266800995634103197048966),(1195,62266690270133665270054970),(1197,554626153516774707917492453380),(1199,1130524467246309524),(1210,6494033130150792765585),(1242,106389641527145573267013661),(1243,732891939054749633958585376776),(1244,99517749108905),(1245,11252865191024542220294),(1246,3416373),(1247,9224358427989453914269),(1248,144296506903552030783294527340900364894212),(1249,99517747994645),(1250,3416405),(1251,139105066459262),(1252,3481957),(1253,11843246595068828188704),(1254,1053968771944571045),(1255,1360019),(1256,2292162378420420127649390414528532),(1257,71335257271255916770336908),(1258,102765963206874462404886548),(1259,62266099956300660912267398),(1260,8707655931444088512657),(1261,959366238378950813),(1262,193140408490553001469529890820),(1263,1062977070778040357),(1264,19275591001400993228193310888769560581),(1265,2793753),(1266,122060287942854),(1267,15235195044),(1268,1126024166355148978),(1269,693275741144415467583658205204),(1270,1900757),(1271,628946084066479752377378709673),(1272,1139548160517644445),(1273,137454121820338),(1274,127006345150633),(1275,111225861386506744800010288),(1276,1139534964633067698),(1277,12752167062),(1278,117110136447048),(1279,2892105),(1280,111225344864159682825420845),(1281,3383679),(1282,1062975421308805284),(1283,118761350283417),(1284,12752142489),(1285,14295670931),(1286,14093884491596093202491),(1287,3137905),(1288,111225344864155832655675433),(1289,118761551610006),(1290,12581116358017210253344),(1291,15571001497),(1292,8597214179775401468052),(1293,13023694084103341473824),(1294,117112082825364),(1295,14765695124),(1296,8302007727800892760212),(1297,972894631594459205),(1298,2150158270771006118235229424582662),(1299,1482916),(1300,2576168112700238546999185020272672),(1301,2576168112700718175857000131002448),(1302,12080119860),(1303,954858789118541908),(1304,2629941),(1305,70126220951329627331510441),(1306,12147957907),(1307,1035933474190286912),(1308,12148088995),(1309,3416421),(1310,3023205),(1311,19276098108688549923164625438006124580),(1312,2084403467049405538270549240874693975910806444111651045392),(1313,56498437090246746967971529794016018452),(1315,7600860287622760759430),(1316,927846538478362758),(1317,106114617491606),(1318,106114617516182),(1319,2190750330402161762012256058769428),(1320,12550660246),(1321,130870499870139428324540436),(1322,11342733462),(1323,125358553604149),(1324,8892375573760652378248),(1325,12148121763),(1326,9335097462319832473764),(1327,1062977070912282820),(1328,619032286222284303674125713542),(1329,125358554120309),(1330,138550008356917),(1331,138552693137461),(1332,12953542806),(1333,70124191552760395320131716),(1334,102266124640309),(1335,139654956302432),(1336,140200283357334),(1337,62266210636771150550663302),(1338,111225861386506744732852297),(1339,16845856894),(1340,1139529467276009620),(1341,9224214307853240131738),(1342,138550947881005),(1343,137451504263341),(1344,314470925970277396722475245613),(1345,13171484234767120597040),(1346,9335115476717939490980),(1347,111225861386506744800010320),(1348,1126002723126501533),(1349,75565464626740940365758598),(1351,1720444882952634419),(1352,99135754527523827993837585),(1353,139653010940059),(1354,11806208975238510813193),(1355,111225344855152483302383633),(1356,210474894324395006899435651076),(1357,8412706208291128754380),(1358,8560320698772056490117),(1359,106389641527147772021833753),(1360,1139531116543770772),(1361,15503917225),(1363,12550840484),(1364,995382389537726610),(1365,121506639339669),(1366,57430876315712655801376914),(1367,11946737817),(1368,812122821504678280811744927752),(1369,9335110950025413558412),(1370,12148064406),(1371,2629913),(1372,119859250946199),(1373,8707786537483153735837),(1374,12752068771),(1375,250093207523047756379608817689),(1376,102761941677051505598177305),(1377,279803768465896887926399508505),(1378,93093376058319117262143508),(1379,106389051208817216625811481),(1380,693272114366956623696335413268),(1381,16845684799),(1382,7600927850414807957638),(1383,102762421346446116274118676),(1384,7221379649562506678158901750562836),(1385,102762421346442267177754644),(1386,1900697),(1387,693275741587177865995402526740),(1388,120960776315076),(1389,89466672332408328712167460),(1390,107598567396306945705582628),(1391,107598382910852910686052425),(1392,8338788606713825362083),(1393,2433305),(1394,18777394181725372475888011872353550344),(1395,2292130184724847454198364400459796),(1396,125906229543081),(1397,8707786535833684967581),(1398,21103786620220644551435978661649580038),(1399,1293584793602545979772038700099113383278837768),(1400,693275741697817783197606526996),(1401,12752142359),(1402,9371810779537410039833),(1403,534983033798567013229039325070879269339172),(1404,89466672332408328712167432),(1405,6652910155882276769684387766018073),(1406,102763233088753752615854100),(1407,103065206253218178899132484),(1408,792726454290128905),(1409,1967621539120760303886273182072840),(1410,69218973125743600217522310),(1411,139104999932013),(1412,732894659137843769623208861704),(1413,123709958013078),(1414,76775054659764756971503766),(1415,8117346601489669456017),(1416,68311208692245968312369315),(1417,6899875012220888047756),(1418,8707908163813707686021),(1419,118761349439511),(1420,837765198806908986),(1421,137451705688218),(1422,104465551450281),(1423,127558852665510),(1424,8707642418996274503813),(1425,19275915448145364442792380209073258516),(1426,6383294111765882896529),(1427,8855464037671833509925),(1428,8412471985915394564120),(1429,1058450378587521197),(1430,129205368479917),(1431,107603142224867673034735652),(1432,122060287819929),(1433,12752142495),(1434,118761350283359),(1436,1126004372998037667),(1437,59156893081821415007425470384019111956),(1438,9371954915622247874758),(1439,6494015113553259929733),(1440,10293634499191645536262),(1441,732894659137843769623208861734),(1442,3726625148993387438105),(1443,12752216214),(1444,111225344855152482161532973),(1445,3763455571901072670726),(1446,10957874945921974403120),(1447,111225344855152482161369129),(1448,279803768465896882977187799065),(1449,1053962173263609884),(1450,16979329088),(1451,99136086609449551411879961),(1452,1135006623845589051),(1453,812122821504678280811744927769),(1454,12147007509),(1455,15237582629114894729278),(1456,810742495289237556),(1457,13577871053491303743536),(1458,19608344260406572436250161416688418884),(1459,153825908842817012918459981443684370743321),(1460,8634058124478226202668),(1461,1008892082800304153),(1462,18777495616067495222860172620810403846),(1463,12147990675),(1464,8264956585625412206688),(1465,14093884491596093177915),(1466,6678392463599935520796),(1467,2695449),(1468,16913211488),(1469,106389051190801168849281056),(1470,2695465),(1471,1053962173263904832),(1472,1053962173263806516),(1473,139101106847808),(1474,16979574848),(1475,102762974726248130400124947),(1476,9335119983066211524720),(1477,139103254216800),(1478,732894658104826098746225098777),(1479,693275741697817789794676277265),(1480,21103644608692609047026881621257224198),(1481,7221379648655332684584615657373716),(1482,2292179711696442697310855957446664),(1483,139103993372892),(1484,14093884496544566927422),(1485,99139259899807235830317129),(1486,69521684101417582053335104),(1487,70619943367099216258004313766825107504),(1488,864726315578892297),(1489,33615953909756450349072306871418365109981552033798),(1490,18777576763039186258007463937209245721),(1491,125906229543085),(1492,123314344747336099095494722),(1493,881448370657337264749968695332),(1494,17614238568164229386743450646725435398),(1495,1482789),(1496,102762974748764479068282905),(1497,864790644794064940),(1498,3023201),(1499,2892073),(1500,119309897302080),(1501,881471340579982862877719003172),(1502,881448370804924729788666847273),(1503,13171484235866900856880),(1504,111225344837136434384707632),(1505,9335119980317432512564),(1506,8782731524110712790393974876741640),(1507,2271892346101135253292025345753104),(1508,107900466719733738002497604),(1509,107598678076772488548098089),(1510,104465551376407),(1511,9297974262549911478429),(1512,119310367735974),(1513,119688341966159519812812806),(1514,10256961715467876229138),(1515,693275741697817784297118154772),(1516,693275741144415474181533311001),(1517,14093884494344469569567),(1518,63478101039934802937515626723245686817),(1519,16911966267),(1520,102762974748767778006278164),(1521,107598678099292685909925924),(1522,63477776521381144031128456706700746784),(1523,14093884496544566927454),(1524,1053962173263708200),(1525,76166496054799190748012569),(1526,11946737687),(1527,15504023768),(1528,815243895893352488),(1529,99517413359749),(1530,99517413433477),(1531,14093884494345543311407),(1532,1720444884832141391),(1533,2084280746218219786169314682940156910598912662431604981764),(1534,102762974739760578751537172),(1535,1139548160047939757),(1536,76776124724051111205175340),(1537,12544308436063486500884),(1538,1080963427982352496),(1539,106389641527148872540528717),(1540,1585320401054588960),(1541,9224173766658688598148),(1542,71286666440920829365164180629734293520),(1543,484618086577765752060758139304475946680324),(1544,1139541009463378020),(1545,12544182333624384331796),(1546,1657386792259280944),(1547,1482900),(1548,10330573028833030774791),(1549,106389051217826065685323808),(1550,8264956587270854148140),(1551,1260143204043290272890768723106387507726565380),(1552,6678451024144356253720),(1553,126034796753829742013726788),(1554,864785694038827049),(1555,76473302829213114661445684),(1556,9335119948974236925996),(1557,1139548708125802560),(1558,14094316844858177667134),(1559,138554170360012),(1560,2084280747405924046105323525022981050194837314169022234628),(1561,693273021061321329719944314897),(1562,104465551368355),(1563,12544308438262711230531),(1564,125906228445212),(1565,8264956585624875040796),(1566,62266801009147651730702470),(1567,115457101795695841316945967),(1568,815244451488366616),(1569,32039854985043498058178626),(1570,3164318368661698062457567396986896),(1571,2048768509300306193827614299308036),(1572,15369699497),(1573,277332120402588647808542720049),(1574,693273020434028447872634224648),(1575,1032478869355459469938767912995),(1576,7822234727856383107156),(1577,102762974708232081482350611),(1578,2793801),(1579,118780098020886115820675078),(1580,99516809453715),(1581,6678496062888065990684),(1582,1031423831543480348),(1583,8302007727800892956829),(1584,1008905828776116252),(1585,103064173001319434529439752),(1586,254428802095505769415388932503058989196150311296827398),(1587,15369412781),(1588,2892057),(1589,2576168112700828914875934930878544),(1590,107598678076771387828633636),(1591,108313908920452),(1592,1044961022799544357),(1593,1135035204906491929),(1594,623972558853656529529712386073),(1595,128654404575399),(1596,19732613840120172118143523553838185960185314615316),(1597,1080992018975752295),(1598,16912777268),(1599,12148121769),(1600,12752167078),(1601,7822162666963474751634),(1602,1126004372997906579),(1603,102816485318825),(1604,76171550863545237931008132),(1605,93091014604860055328292869),(1606,26307264583),(1607,14899912902),(1608,3023169),(1609,13023910282177444184112),(1610,1260139122981421609750072316854876167278305288),(1612,990910679572963476),(1613,8560081976655523020944),(1614,1044962122512515238),(1615,8671001134076987064454),(1616,15369412771),(1617,14295810143),(1618,1044928033423687729),(1619,17281748935912820717339926705188552712),(1620,8560050449808729768068),(1621,107598235323386772274618404),(1622,18777313034763353031792102672521306116),(1623,314470925711887851907893633044),(1624,1126029114962755762),(1625,761199607496974345),(1626,14093884494345342271579),(1627,34986580017210317726962664943363319217735959388228),(1629,1582171565847120350799612606545926),(1630,72846488418317241393905821),(1631,108203214755541699262816303),(1632,972865491113812104),(1633,99439646315485561723699236),(1634,2084280747405924046104991157159471221874221250803912458244),(1635,59157542118928731860879054290394054676),(1636,762606126775057607192198979603),(1637,138004414431419),(1638,7748499505113581238418358468763710),(1639,693275741144415467583859531796),(1641,18777576755608825828498066931777306644),(1642,139104060407995),(1643,70126220964827780487618706),(1644,8855513642700354470054),(1645,1026919682362613907),(1646,68917036814234375017988149),(1647,109413420646532),(1648,864774695164485673),(1649,864783497632882741),(1650,128106460668038),(1651,15503483030),(1652,84628386370172851560062996),(1654,108203214796077944535818278),(1655,58035080899032148666163225),(1656,932350688062799929),(1657,1135012671293693977),(1658,116561185472596),(1659,8456634432),(1660,8855301945472603070489),(1661,13208440776058035019814),(1662,9335097462317819207844),(1663,107598678099293235598630948),(1664,115457101795695840645857311),(1665,7822284277342989131801),(1666,1053947327709274274),(1667,15033172032),(1668,544758907139085341769740632196),(1669,14228660308),(1670,14227767360),(1671,693300225323501171774427660296),(1672,15100411968),(1673,917568),(1674,16107708528),(1675,1581168),(1676,8412580083305594781745),(1677,8486367059600433004593),(1678,7822284272946888998961),(1679,11543756844),(1680,14227996756),(1681,16107159664),(1682,1044931881915940873),(1683,4523291815260892416426938196492368),(1684,99517144998021),(1685,1139515171880214682),(1686,68915450169053607925415964),(1687,9371761233896812986494),(1688,140199075184697),(1689,12885934144),(1690,13577871053491706396720),(1691,76473302901284452192051362),(1692,14093884496543895527471),(1693,8412580087702768525337),(1694,76775202269751642232078534),(1696,127005539770518),(1697,126033763704633117211271193),(1698,126037785108353634982600729),(1699,5071181823046891671876383026725021),(1700,8265006135112823676953),(1701,1044930232648343685),(1702,98960878805017),(1703,1044931881915957381),(1704,7220986006995695064490726992150549),(1705,1458311),(1706,119307212849176),(1707,8412688192243149996164),(1708,8634071639125533106309),(1709,7859263334438789087366),(1710,1556615),(1711,7637767290967913898130),(1712,8117409651884117090444),(1713,1144037464949989510),(1714,130857454854313),(1715,14899789971),(1716,106114751709334),(1717,13134590743870720876589),(1718,1581128),(1719,999917877821161638),(1720,98959872040985),(1721,562091276725594271431561240710),(1722,1466426),(1724,12482781229)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2478315,get4 s2478315 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2478315 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2a1c0288d631a15 0x271451d87991002 0x33b43f287eb0fc6 0x14ac35386810c32) (w 0x16862d8845b097a 0x12410f812105e2 0x2692178c0bd1a9a 0x291649d879d8dae)) (q (w 0xbc6090833f05e2 0xfcc36b8985023d 0x1246b18d0d0462 0xcfc17886a70a56) (w 0x27542bd411f8242 0x2a1c2a286650bc2 0x1f3c3f187e90b16 0x2a3630c86810f92))) (q (q (w 0x151433289d50afd 0xb043d1858293ab 0x200454386430bc2 0x82c4ea858b0fc6) (w 0x9ea3d1c6190d02 0x3fc1ae815f00e6 0x108c34984d7030e 0x14f40618095073e)) (q (w 0x147c54981850a52 0x4646b38473066a 0x2a343d18cef061e 0x8b410f845b097a) (w 0x16b411883f30452 0x19fc06a85c3017a 0x35340248d631a1a 0x33c417886a70a56)))) (q (q (q (w 0xcfc08f8941023a 0x359c67740ff8242 0x17843598b150a3e 0x162c54385450cbe) (w 0x1edc3f18a030fd2 0x170c08f80ff0f62 0x1a0430c85ad05e2 0x8c411483f3017a)) (q (w 0x353422d821f0092 0x2a741e2857a81ff 0x1a0c6a7411f8b86 0x11c255811f0fee) (w 0xccc19c8677061e 0x1ad428f8379157a 0x197c2f082c10d66 0x2a1c32183ed0a8a))) (q (q (w 0x1fa4676858f0b16 0x1ec43db87e31406 0x186434080ff08b6 0x12aa08fcd4d0b5a) (w 0x14456f42f18d06 0x358c51d8799126e 0x168467687e50fd6 0x116c25e852b0d4e)) (q (w 0x16b430c8681067e 0x20a45b945a1948a 0x33b41bc80530fce 0x212c431833914d2) (w 0x168430c8681008e 0x2a7440b45a1867e 0xed46a747e78b86 0x19d41e583330fd7))))) (q (q (q (q (w 0x170c36b82630fce 0x33bc0fc88da84c7 0x24dc06a867f0f46 0x14ac31986a70dc2) (w 0x16b419f845b097a 0x16844e785c313da 0x3fc6a68121023e 0x1166b480448797)) (q (w 0x273c1e58263008e 0x48408f85a10b86 0x212a08fcd4d01fe 0x343a022c047008a) (w 0x122c18583f70a5e 0x198402985890912 0x1ad435c8b730cbe 0x1f8c50186fd138a))) (q (q (w 0x12f4400880d1006 0xf2e2d686190d02 0x9846a781f919dd 0x33bc33a8a9c87ef) (w 0xf2c1bc8abd0666 0x19fc1fb82c10c86 0x114131893701aa 0x116c2e189ed139e)) (q (w 0x186407f8121067e 0xc6a131cd4d0b5a 0x7bc0f089c5198a 0x190c6698803100a) (w 0xc6a1e5c0d50cfa 0x271451d879500a2 0x14633e8803100a 0x19843528acb1731)))) (q (q (q (w 0xf4c567848b09d2 0x1014580856e87ef 0x1edc3cb89c90b43 0x14454385e107ee) (w 0xf4c65b83cb0582 0x25046b1893701aa 0x24cc69d867d0a8e 0x1a9c08e8833125a)) (q (w 0xcfc22d84bd0a56 0x186434080ff0242 0x47c0208d4d0b5a 0xf4c2d043cb84c6) (w 0x190c160879d0a8e 0x1edc3cb89c90fd2 0x16b430c845b097a 0x10145bb812287ef))) (q (q (w 0x14bc38c80570216 0x1acc5d48b910a46 0x11a422585e30542 0x2d9454386430cc2) (w 0x1445678cb70916 0x1e742a3865307a6 0x12f406a83f71806 0x16b430c868108b6)) (q (w 0xcfc52b8d0d0082 0x12c0458b0c80a3 0x13046b1804710ae 0x47c13183cb00a2) (w 0x4846a6852b0d4e 0x174a028c0bd01fe 0x2fc24d40bd823a 0x13042358a1f167a)))))) (q (q (q (q (q (w 0x2fc5cd849a817f 0x27a205fc4c108d6 0x13842ba83e518de 0x11ac6478b3d0936) (w 0x2cf207fc9ed0982 0x323c07f811f89ae 0x48402880bc81ff 0x16ec64e40519ae2)) (q (w 0x4862908c42817b 0xcca091c203167d 0x122a131c3870616 0x182414e42a187a6) (w 0x2144682835c8797 0xc4c00a800b0846 0x137c2944145828a 0x5540a343f7830a))) (q (q (w 0xa341ac80af088e 0x2c01b8029050e 0x34a43f9407180e2 0xeca057cb6f1472) (w 0x13241f341558efa 0x6400b87f2850f 0x140c00c43e79312 0xb04692444b89f2)) (q (w 0x168655b812489bf 0x288a2e9c27506b9 0x308c3c94653818a 0x4a4571824a8f47) (w 0x1f9e0e782368497 0x20a61b68c011365 0xf9e4c4800f07cd 0x20921f9c04b07e5)))) (q (q (q (w 0x1a6466548258882 0x21460248ce49067 0x30a2431c8e716d1 0x1b2c36448db9822) (w 0x1b2e2fc8b888d93 0x31424eac0e91841 0x21440d4a2381ee 0x29160218b4a9037)) (q (w 0x2b7a26ac68b09a9 0xba40914a578b52 0x51634d81448247 0x335a546c6051979) (w 0xd046644aa58b76 0x291e6a98a469597 0x4fa4a8c31112a1 0x229c6224adf8472))) (q (q (w 0x2a6601f8a989603 0x35ca0b7c4bb02dd 0x11340904b0d8ce6 0x2cde2268b908243) (w 0x2db24f0c67f13c1 0x113c5764b3f8892 0xfae48c83ea95db 0x331a18dc67d0635)) (q (w 0x196c66649198cf6 0x290e33f8a429697 0x2bda51fc5b7147d 0x12ec5d24af78cf6) (w 0xaa62d982a896cb 0x37a0e8c1cd03a1 0x113c60f40df8682 0x2d9e2db8b6696d3))))) (q (q (q (q (w 0x325227ac44d09e9 0x12346324b6d88ba 0x2e266018bfa891b 0x1c322b3c5671861) (w 0x440a2470d97f2 0x2e462df8d64828b 0x2f2a565c67d1595 0xf0454c4b9b8cfa)) (q (w 0x4861df81209533 0x28fa2e7c3430b9d 0x8245ce4a3f83ca 0x74600681d0973b) (w 0x2db227acc0309e9 0x11241584b6d80aa 0x11260a1894a8563 0x9d42f986270bbd))) (q (q (w 0x252e0a181608c4f 0x2e9630285f3185d 0x1eec3f08d510915 0x2d144b64bcb8cf6) (w 0x264c600c9a517f7 0x26de2da89b69823 0x307e24e8d591aad 0xc442ab81f51621)) (q (w 0x7ec10688169623 0x28e469488169843 0x1be44db4c2996de 0x33a447987210596) (w 0xc844d280c503f6 0xd0c1838ca10646 0x3cc60b49b780b6 0x30a446a89b7102e)))) (q (q (q (w 0x147c36249b796de 0x32bc3e689b3108e 0x14c48780d501be 0x16c25d8bdf136e) (w 0x2d9c3098b51116a 0x16dc1a1819905aa 0x118422349b7935e 0x50c00785090c16)) (q (w 0x2a2c1ac8c8900e6 0x2cb4185886d130a 0x20cc3058580888f 0x3a223c4470cda) (w 0xd64644814307c6 0x68c0af4461930a 0x2bac55d82af06a6 0x20cc22285090c16))) (q (q (w 0x261422384610cda 0xd4e596830b10da 0x504284807902bd 0x322440b81871066) (w 0x75c10881fd15ce 0x319c48780d506a6 0x26dc4ce89af0976 0x8340e3881686a7)) (q (w 0x243c5138b6f0666 0xc2c1a989a5168a 0x17f42f88c2e86a7 0x79c0ec86e8888b) (w 0x11860748322888f 0x302c210841f0d39 0xd7c0e98b0c8be3 0x2a4c34d89e909ae))))))) (q (q (q (q (q (q (w 0x284c6478b3d008e 0x42a2fec30b08d6 0x1e7a34ec35b0e2e 0x50c1ac45d78bae) (w 0xa523cfc69b0e2f 0x1a6444049b784e2 0x2b9e4e28a429103 0xaae35b82ab0d65)) (q (w 0xc9a586c0770539 0x50c0af4c3183fe 0x311615b82949887 0x28fe33d83d3147d) (w 0x2cda628c619177d 0x2e1a632c2d7058e 0x3542444c678192 0x322c172831e992b))) (q (q (w 0x251453d42e581aa 0x1a9253dc1430d36 0xc8a645c6090d26 0x16d44b54c97860a) (w 0x16dc4b34c9d9346 0x203a64ecc9d0b66 0x19f439d89bd1476 0x26bc64e8cf30aee)) (q (w 0x224c4b6890f134a 0xb8c566894111aa 0x2bac14c81d703ea 0x3dc24d843f07be) (w 0x143c03c813d01d6 0x25441aa869510d2 0x4c0068a7b1672 0xd4433c486984e6)))) (q (q (q (w 0xa640e68a4902be 0x10fc21e844115d6 0xc44009800d07d2 0x220400c495184e6) (w 0x254424d850f02ae 0x4c0068a7b1aae 0x624a8c86904e6 0x126c2c0850f0bee)) (q (w 0x275a65bc55303fa 0x17dc440829b02fa 0x2b8465b83df0032 0x21a44a881fd0aa6) (w 0x4c0068a7b0622 0x169c468486984e6 0x26a24a8c8cf11a6 0x268a4ebc5ab0b66))) (q (q (w 0x25444eb89a10b5e 0x275e305801892a3 0x20824edc1fb13b5 0x62410c2990c0a) (w 0x25265bc60d0bf2 0x15644408ae102fa 0x2c4c4ba80790032 0x3453d831103ea)) (q (w 0x2a2a440c2730026 0x1e403980190d32 0x2b86009800d14f6 0x275a65cc1991125) (w 0x16c446749d78bee 0xeca65ec633193a 0x13044344cb99972 0x2e3445d486988d6))))) (q (q (q (q (w 0x331643c890d11fe 0x331e46682d51335 0x29ec17188811041 0x5f45708013001a) (w 0xc44139835706ba 0x243416a88ba9103 0x7f44eb829a9993 0x234c593890c93af)) (q (w 0x2c4c1748a72964f 0x8ac5884a738026 0x87c2a281d49623 0xa6a665c24d0ada) (w 0x1a54365888103f6 0x2b844eb89a51346 0x4c0068a7b04e6 0x333665b8ba49103))) (q (q (w 0x1df44028bdd0765 0x334637186fe97bb 0x222c66bcb4512c9 0x25243ae4ce59316) (w 0xf42f48531192a 0x305431f86430a42 0x1ae4565825503d6 0x26f44e2873d0fd2)) (q (w 0x1dec3be877f1406 0x7ae2d981050ef2 0x28441e98c231005 0x7ac4448883096e) (w 0xf4c2e741eb99ca 0x21e447f8905120e 0x14c467081ea8a63 0x35466941eb94c6)))) (q (q (q (w 0x232c46684b708b6 0x7ac43a88c51176 0x265c56188ce83d7 0x14c64468967131a) (w 0x265444a8b4512dd 0x14c40f5891111ae 0x1afc33c8465155e 0x642e485df0c26)) (q (w 0x6f4274850b0a26 0x21a40068a7b13ae 0x7ec0e681c703ae 0xc441ab83790582) (w 0xb8434a829b03ea 0x9cc0098ae10532 0x25aa0dec6950d4a 0x234c5578891168a))) (q (q (w 0x21a44408991121a 0x7d418881fb038e 0x7ae1398ae10536 0x21f4285cb451261) (w 0x22fc49d8937155e 0xc440f581bd11f2 0x21a40068a7b13ae 0xa6c0fa81fb038e)) (q (w 0x4c570829905c2 0xc4455741bd84e6 0x25b45a28893038e 0x275c4d288691326) (w 0x243c009800d14f6 0xa6c0fa88d503f6 0x6f60de8ae104e6 0x18b20f5c2b30c59)))))) (q (q (q (q (q (w 0x2cd2159c6990d2e 0x280c48f8be707da 0x8cc0ea45318fc6 0x2e6c2b689ab0a8a) (w 0x15160f4873b1476 0x26ac47089f71365 0x1f6c0ea88050aae 0x15141268ccb043e)) (q (w 0x9cc18881e9067a 0x19ec4d78c7d0b66 0x250416089a51326 0x20cc221815e8a8b) (w 0x4f41aa835d1492 0xa442a288d514e6 0x32dc2f0831105c2 0x2b844eb8869037a))) (q (q (w 0x340098a7b04e6 0x2d1455788928523 0x21a44c9831112da 0x2c4c46a89d7134a) (w 0xa540fd890f038e 0x32dc1398ae10522 0x4c0068a7b037a 0xa6447e82e2837b)) (q (w 0x3453d81bd199a 0x6f657082730026 0x1bb2148c8270d69 0x2b8c09342e197c6) (w 0x94e02d84bb04a6 0x15164c680d51119 0x49235fcc5119fd 0x21c64d416d82da)))) (q (q (q (w 0x19e434c82b303d6 0x1b4434284c7094a 0x16fc2cf859d0622 0x18f20f5c5570456) (w 0x1f6c402888188b6 0x25b447ecadd0b62 0x75c0fc89a50bd6 0x16fc2ce86130152)) (q (w 0x2a64ce822b0aae 0xbcc09e81c906bd 0x1a5c1178399012a 0x2c442ab83110026) (w 0x2a4370822b163e 0x7ac58888f30b7e 0xec404a40a98c66 0x249c05441eb8302))) (q (q (w 0x19e2054c5bf1326 0x1a54342822f894a 0x167c18889ed0152 0x2a62ab822b0b7e) (w 0x2812115c4590ed5 0x17ac4d2835f83f2 0x4c10e43998bc2 0x170c17944a5930a)) (q (w 0x169c5df459d83f2 0x10fc14349d79ad6 0x31242be857f0dc2 0x275c4d281f90b86) (w 0x18cc00689b30c32 0xe544a082cf0732 0xc441d082290666 0x243c4c281bd11e6))))) (q (q (q (q (w 0xa1e05489ab1472 0xa1e14384a51281 0xe544d9861913ad 0x25021ccc5eb059e) (w 0x26941ab8399070e 0xa1c336855303a6 0x23cc05489ab0622 0x28e44878985037a)) (q (w 0xa1e2f589d683a7 0xe54488836d11e9 0x8a451c83110666 0x129636389888733) (w 0x74c25281bd0731 0x275e2ce86108733 0xd7435281cf04ee 0xc4400c81430a02))) (q (q (w 0xa1a0e7c1bd0d2a 0x116c5414277859e 0x7b456e89f78b62 0x346c4c7899912d2) (w 0x23fa539c8ef1216 0x238a53dc90514ae 0x29ec14388e914ae 0x169c31f88031476)) (q (w 0x23ac22d8a8694f7 0x238c52b87db100a 0x186453d82cf1a3a 0x29ce1d08a730b4e) (w 0x29ee2c5821f155d 0x29cc476836d1211 0x29ce51c846b11db 0x126c34184cb03a1)))) (q (q (q (w 0x10fc539867911da 0x1b5435285e10c0e 0x1a5451c83110a26 0x15644f941d1837a) (w 0x7440e783110d2a 0x17d447686330742 0x73c0de8a390bc2 0x74631983a103a2)) (q (w 0x1842317c2bf0c5d 0x275a476c1f903ea 0x1a0c65449d78452 0x75433984ab155e) (w 0x3411489d704e6 0x114404984530622 0x18cc209841d11da 0x74636a81d10742))) (q (q (w 0x66425c80d513a1 0x756557888712c2 0x7521afc55306bd 0x25dc4b989790452) (w 0xd5a0eac3111206 0x156413c85df0c5e 0x144c1af81d5039e 0x74435284e90a22)) (q (w 0x1b5451c83110c66 0x73e35383a10d2a 0xe620e8c5010891 0x73e0e980a9039e) (w 0x1f5c1618a030455 0x169c6b582871502 0x167404b83791276 0x8a41d881eb157a)))))))) (q (q (q (q (q (q (q (w 0x24e418886330c32 0x6f446e893d0daa 0x23e449689331092 0x2e0c51c80130dae) (w 0x1b5c49a41d58dae 0x2a40e981cf03aa 0x73e02b84048153 0x74e19b80b30f8d)) (q (w 0x75622884550a39 0x295a0f5c6d31309 0x9e638e822b9476 0xa1e5138c83182d) (w 0xd7e0fd820d0f8d 0xa5a1ccc0f7182d 0x2243e3883703ea 0x2c3228ec8570122))) (q (q (w 0x66c379459d8406 0x17438186ee8bbf 0x260204cc099031a 0x16e40ea41eb83d6) (w 0x18be648864283ab 0x2012381c6d512ed 0xca218dc6450636 0x3b4194483781d2)) (q (w 0x114c6b3835e90af 0x26121afca2708a2 0x8dc0e948ed8dae 0xd7455586a483a7) (w 0x71c199839f0d2a 0xc8c01982190392 0x24c0488303144e 0x104c0f586330c22)))) (q (q (q (w 0xd7c4768239083a 0x84c0e9435f8d8e 0xc0c5138ca10646 0x8e4049835f03aa) (w 0x11bc1e441d3930a 0x2c1450c81ff0426 0x75607884cb142e 0x2cc21afc4470f41)) (q (w 0x26062288453098e 0x27465a181db044d 0x16dc02d8845108d 0x21160cc82d50682) (w 0x25824ebc6c71309 0x262406a81eb195e 0x25cc0e9890313ae 0x221c2288453191e))) (q (q (w 0x23b449a41d39302 0x1b544c241d383a6 0x2c7a0e9c1d312ee 0x74c46482310b7e) (w 0x74c46449d792fa 0x1c39981f083a7 0x7c62638c48800f 0x8c419986750b45)) (q (w 0x1cce0e9845108aa 0x2472464c01f13b9 0x1a3c34a898906f6 0x1ccc4be4989930a) (w 0x2443538a0d073e 0x247449a81eb0126 0xc8410486108123 0x74c20e8413190e))))) (q (q (q (q (w 0x1cce18281eb0c66 0x2cda252c4a51309 0xb6416485e30bd2 0x18be31783b293e7) (w 0x1a9428e859d0a2d 0x26e44818361123a 0x106c20986770cde 0xa72209c98503a6)) (q (w 0x74c1018267004a 0x147453587c68a3b 0x2242098b3d0d06 0x323c25286a70836) (w 0x359c0e989850daa 0xd5a044c45308a2 0x2af448e827b0616 0x18bc1bc898906f6))) (q (q (w 0x24c20e88e7059e 0x7ac22d819903a6 0x202c4c484e68127 0x22416086430c5e) (w 0x12e40cc84a50126 0x11442298c8f12e6 0x25dc4b0845b110e 0x2260f589850daa)) (q (w 0x2d944548a391abd 0xc0c4dc88e7059e 0x16b46b3808900a2 0x74c4b089d70c32) (w 0x12940f588ed126a 0x11442298c8f12e6 0x261436a8977110e 0x33c430480928113)))) (q (q (q (w 0x24452b873312f2 0x20044018a031476 0x24d44c2845b0c7a 0x16b430c85e1110e) (w 0x25f44b0870303d6 0x74c22a80891722 0x25cc47684a5130a 0x2262288453191e)) (q (w 0x24652b8a3d0c79 0x2ba2044c9810111 0x17144d440938606 0x7ae1e98ac083a7) (w 0x2b0418f83cd18e1 0x106e18583368827 0x494029841d820e 0x3292228c6fd06c2))) (q (q (w 0xde409483b3009a 0x1e0c19b8333020e 0x17bc31f44538dfa 0x117c38582430ade) (w 0x16c373826f07b6 0x13dc094840d081e 0x1ea43fa874b0216 0x1c243c487150f8a)) (q (w 0x2f4c1ad87070102 0x28ec32c865d0c9a 0xdf435681991832 0x712121c42b06fe) (w 0x102c37381c584de 0x9be32c865d0812 0xf6e34a88db0d49 0x3482204ca1f1325)))))) (q (q (q (q (q (w 0x14345a9440d943e 0x348422ac51109fa 0x143c27f8c2e894b 0x1294273c993116a) (w 0x25642608a78894b 0x4e228ec8a11292 0x1c3c3fc816b0e4e 0x280c35c8c4b0c4a)) (q (w 0x2cdc29d87c90f96 0x196c32b8c190252 0x144442c41398d02 0x148c59b8b0110d6) (w 0x1d140e2416b8a42 0x8fc3fd87f90dd2 0x1ae460c81390c4a 0x1f243ea8a030dfa))) (q (q (w 0x172428e816b0a76 0x31c20684e9094a 0x196432e80c501aa 0x1ea209cc3410d02) (w 0x1ae422f86250f0a 0x1c5408541c58a7a 0x148c59b86ef0006 0x1b620e2cc09038a)) (q (w 0x1c1c3e287a909ee 0x1f1228ecc0906b6 0x14f427b845f0f5e 0x147628e852302ce) (w 0x1ae422f85cb181d 0x172e32c864d0a7a 0x195e2f08cd512d9 0x1bbc3c483dd0ada)))) (q (q (q (w 0x325427485cb0a46 0x714207851d1582 0x4940958c090492 0x1f444e48c1919d2) (w 0x1d7c50187230df6 0x4e418f87590ec2 0xdbc1b083a500a6 0x196c32c865d0c9a)) (q (w 0xb2c0cc83410d02 0x4e616982d5058a 0x71629d842b0a79 0x103e4b686d312d5) (w 0x90420784570805 0x1d141f8826f047e 0x31c3fd87f90f1a 0x1ae418f8c190c4a))) (q (q (w 0x280c3b186fd0f2a 0x7143e487d50f9a 0xd04340865d0c9a 0x8fc09442418816) (w 0x1c543a5810b04de 0x306437780810e12 0x13a429f87d50dfa 0x31406a80c7081a)) (q (w 0x103a11fc4070682 0xc7c3b0872319d2 0x148c32e864d047e 0xd041b083a50482) (w 0xb1416a82d30272 0x25b211fc1990596 0x1444459424187b6 0x25b4137cd210da6))))) (q (q (q (q (w 0x10bc2b88241080f 0x1d843af86fb1392 0x196432e864d063e 0x101c20642418cb6) (w 0x10a412080c501aa 0x14c11f8457085a 0xd0409c836f06c2 0xc7a09cc2d50596)) (q (w 0x13c068812b0eb6 0x3461a0865d0c9a 0x8fe4748bff1319 0x12b41858a9306b1) (w 0x1a5411f846b0982 0x89c5a18b8912da 0x13a422f810b0002 0x14f438a87370f52))) (q (q (w 0x2f4c38381c50a76 0xde41be837f0d5e 0x2e3c60483b3020e 0x1df460c8ce9024a) (w 0x1c8c37d87d10df2 0x1d843af86f706da 0x19341b0831f00a6 0xd0434086a70cba)) (q (w 0x66406881390a56 0x15dc50f8962844f 0x14f422e8242847f 0x30241d986af0a76) (w 0x1f443be880506c2 0x1cec3a0873d0e46 0x66406881390682 0x89c06380cd01aa)))) (q (q (q (w 0x34635783b2818f 0x144445241398a76 0x8fc120c96d12c6 0x35406280c70aee) (w 0x22ca063c227019a 0x1554313423f8da6 0x1a644d588f3135e 0x9be252826f0487)) (q (w 0x14c1b680c7081a 0x31406a80cd06c2 0x14a063c681044e 0x78c340836104de) (w 0x32bc1204227818e 0x89e0638227063a 0x4ac29d824501a1 0x1ed43c186fd0f9a))) (q (q (w 0x89c06a8c950f76 0x196c32684e906de 0x34606381990682 0x1ed43c187cd0271) (w 0x196c3268c950f76 0x195c31f41398332 0x1c1c12387a908be 0x3064674812b171e)) (q (w 0x214c5c442278332 0x1caa120cb6708ba 0x23cc4d789a50b7a 0x904137c3db1356) (w 0x196c3268ac1079a 0x90606a83410d02 0x1edc37e87e9044d 0x302429e82410f76))))))) (q (q (q (q (q (q (w 0x79c0f181e903ae 0x35406880c703b2 0x4e4277836100a6 0x1abc1bf837d0d5a) (w 0x89e1a081990766 0x2e241e68c1504dd 0x4ac5c78ac1048e 0x27143f48c1919d2)) (q (w 0x1f543e587cf0dfa 0xecc1be837f044e 0x75c340865b0c9a 0x7640f381e303d2) (w 0xd0406a80d1018e 0x89e0cc836100a6 0xab42e6861704dd 0x2f4c0848b890c42))) (q (q (w 0x1e1c3c486e50dc6 0xf341ee8247047a 0x4940958b8f1812 0x300c5608c1919d2) (w 0x271438f87e90fa2 0x1dec3be877f0f02 0x4e427784eb044e 0x75c340865b0c9a)) (q (w 0x7640f381e303d2 0xd0406a80d1018e 0x89e0cc836100a6 0x271456083cd04dd) (w 0xb54122812b0e3a 0xd8406a8053044e 0x6641a086810cb6 0x31c0f181e903ae)))) (q (q (q (w 0x287c2a2422781a2 0x287c4c7423d818a 0x23cc2ff89ae8483 0x314657424591b6) (w 0x31ba137c40912da 0xf9434989e90096 0x17d44748863057a 0x914319826f0c12)) (q (w 0x153c411857f087e 0x7a40eb86a70b72 0x32bc4b3426f83c6 0x269411e86d3164e) (w 0x8e408e831504de 0x89c06880c703d2 0x14c65783da847b 0x904062836112d2))) (q (q (w 0x7a4340823d1356 0x89c06880c703c6 0xfa421f86a4818f 0xc2c34a86790a9e) (w 0x25a44b6836100a6 0x11ac24d849d006a 0x1a0406384b5097a 0x2294288896c81a3)) (q (w 0x108c27e84e6844f 0x3441b78226847b 0x12e44b180c7097a 0x2594063c0c7097a) (w 0x89e1b788ac81a3 0x318c64a42418a02 0x196c32680d50976 0x297c01b8c6e84df))))) (q (q (q (q (w 0x1a8435186790afa 0x12c66e854f0b72 0x18244ef42ad967a 0x19cc1edc5b9063e) (w 0xab44cb876311d6 0x12ec64a87bb06da 0x14444c58b4501aa 0x344120836f115a)) (q (w 0x19743268999133a 0x1a04353811d0cb6 0x13a406383410472 0x9065a2899081a3) (w 0x15f2156c36f1149 0x23cc23985f7193e 0x9bc083836d1616 0x16e42a0896d00b6))) (q (q (w 0x30bc2aa8bfb134a 0x141c28484fb1326 0x21b44d5836f116a 0xd0434080d10daa) (w 0x153c1ed40d189d2 0xdb44cb876311d6 0x35464a8b450f76 0x2664260898b12ca)) (q (w 0x196c32e864d098a 0x13a406383410d02 0x31c0688b79096a 0xdbc07188ac81a3) (w 0x31c36a898b143e 0x1a541b0892084df 0x206418685570cf2 0x262c2358a1f006a)))) (q (q (q (w 0x9be063826f0daa 0x10021edc36100a5 0x1edc15e879707da 0x2b042a785b90c6e) (w 0x2d1425d85b7132e 0x11dc32d896500b6 0x1a9c13786d51716 0x9be36983cd018e)) (q (w 0x297c304836d11d5 0x25945a289970b72 0x101e26284c11316 0x193418f873f0aed) (w 0x75c205c3410cba 0x153c2dc857f12ca 0x103466b8996881b 0x1b544c58b8b01aa))) (q (q (w 0x31c137840715b2 0x9bc36a899884df 0x9be06880c70d02 0x101e0f48bef1349) (w 0x102606280d50811 0x101c204840b12d9 0x26ac5bc86db135e 0x1a04068826f133a)) (q (w 0x2c408540c7818e 0x16cc5de40d18e2a 0x16cc2b6426f8bd6 0x1964326826e880f) (w 0x268c120896a84df 0x10262e883368483 0x104a205c0c71a25 0x1e6c3c98763138a)))))) (q (q (q (q (q (w 0x16c1f68ab1081b 0x193425c89310902 0x18cc1a0865b0cba 0x16e42a7893701aa) (w 0x104e2388448881f 0x103c215cb551281 0x103c285893a881f 0x1a04353893d126e)) (q (w 0x3002207c40b018e 0x1e7222bc40f0dae 0x341a252c31f03d2 0x142e20786df018e) (w 0x196c32e864d0819 0x2d6c4b6440d81aa 0x1a9c24083ed0dae 0x1034205840f0c66))) (q (q (w 0x153c2dc850b0972 0x3432205c34108ae 0x103c1d4840b018e 0x16e44f6440b8d02) (w 0x102c34083a9081b 0x94637c8250881f 0x103c49e840d0815 0xcd2207c0c70d02)) (q (w 0x35b44984457876e 0xea61d4893c8a17 0x193405f8cc3143d 0x64c63c40bf8cba) (w 0x13a4288889f019a 0x11ac26081e9017e 0x1974326893b1282 0x14ac2078cbd0682)))) (q (q (q (w 0x102c285845b097a 0x2fe3538239018e 0x10143cd87630949 0x287c56c80c5079a) (w 0x32f432e864d0982 0x16542fe44a58472 0x14762608263070e 0xb5c16383d102d5)) (q (w 0x1f345c6856f0a72 0x1e4c3ca87431476 0x17241f68b5b0f36 0x193411e84e7167a) (w 0x14ac23b86a70cb2 0x11ac274845b097a 0x1474029836912b2 0x32f436b89a503d2))) (q (q (w 0x129426089ed0a56 0x2fc1a0840f08b6 0xea4285805b097a 0x1a9c11c80c70d02) (w 0x1b7c68340bf8816 0x31c05f816b8856 0x268205fc0c71a26 0x233a063c8d11892)) (q (w 0x2fc4f685bf0b72 0x22fc1b088bc8817 0x235436b8695081f 0x27b42df85910cf2) (w 0x105c59e804b18de 0x1a9c205855d07d2 0x287c235849b006a 0x11c6b1440b817e))))) (q (q (q (q (w 0x102c46883f31426 0x102e3538681017e 0x129634285bf11a9 0x129228ec5bf13d9) (w 0x102c252c0bf0daa 0x15c636a89aa8a8b 0x102e340840b0a8a 0x19e418583691179)) (q (w 0x225c5f486910aaa 0x235428884fd0a1a 0x2a8c205846b017e 0x135c2a08b3c8a8b) (w 0x1a9c2a283f3191e 0x2352205c40b08d6 0x151655188d30da6 0x1edc4e48b070ad5))) (q (q (w 0x233c65e81eb07a6 0x12e432d86590c9a 0x103c2aac8c50d2a 0x1a142dc88d50dae) (w 0x2a8c466840b1196 0xb64656440f817e 0x2784095853f02ce 0x6643558ad70272)) (q (w 0x14406a80bf0cba 0x1eec37e8783062a 0x196c64a87b50f9a 0x22fa09cc4b90c9a) (w 0x103c27481390b36 0x2a8c46388cb119a 0x59e25280bf0816 0x103e0f583d315fd)))) (q (q (q (w 0x1512252c4bb12c9 0xea20b3c167017e 0x1eec08386fd15ae 0x25a41f981eb0cd6) (w 0x2fc06386a70cb6 0x102c4c784b901aa 0x59c4cc831500a2 0x26aa063c0890d02)) (q (w 0x59c06389a90da6 0x1a040b385710d02 0xd40188160818f 0x155434a8bfe82cf) (w 0xdb427488bd1172 0x2fc463813906c2 0x102e36b88be8753 0x31c26088cb0752))) (q (q (w 0x1b4c46943a9817e 0x2fc46683a90a8b 0x2a9454e8ca88753 0xd846ba45558a9e) (w 0x178c512445388a6 0x148c16482d90bd2 0x211c321863d0a42 0x16c422987d5101a)) (q (w 0x184c22d8555131a 0x2e444e7819912c6 0x21644a489371316 0x47418a8d0312e2) (w 0x114e2df8231096a 0xc2c1d886490811 0x8c44e78b910b7e 0x190c0eb84de8ae3))))))))) (q (q (q (q (q (q (q (q (w 0x1e5c3f4831f080a 0x7ac3dd87b70ec6 0x1442d883d308b6 0xd8449c893b1262) (w 0x184c2aa857100a6 0x114c06a8b91139e 0xc5432d865d0c9a 0x8c426086d7096a)) (q (w 0x47406383a90b7e 0x137e2b883da88a7 0x31c1d484531a26 0xea405f88d48753) (w 0xce43f5842088a7 0x167c20484a7061a 0x1b840348cd90c5a 0x344a186c231139e))) (q (q (w 0xd84022830d0c66 0x4745c8857100a6 0x16fc1d480c70d4e 0x31c26284530462) (w 0x19e42398c0a808b 0x6f4545855b1a96 0x22c46a98bff0bf2 0x13c4185869519aa)) (q (w 0x4e402988ef09d2 0x1b4c4d4836106da 0x23444bd86d7127a 0x2664260898f017e) (w 0x1a0402280c7098a 0x26ac06386830112 0x1272022c681008a 0x2b5a05fc49b006a)))) (q (q (q (w 0xf9a063c0d5067e 0x17e430688b70286 0x29dc35286c71a3e 0x1b1c28988b68273) (w 0x253c0078c0a861b 0x347c1d4c089165a 0xd6409c84db061a 0xdbc1b0805314ee)) (q (w 0x29dc1988b3906da 0x4e61b080530616 0x1eec55987631589 0xc342808c9507ce) (w 0x196c32e864d09d2 0xc3606a8045116e 0x227c198c36900a5 0x3c2128c0a88a7))) (q (q (w 0x136e04484db002e 0x160a2aac5d91169 0xf8425143e387c6 0xd4c4b643e181ea) (w 0x14a1a9c8d51326 0x29944a042938526 0xf8e30583e28947 0x110c1f0840f1325)) (q (w 0x196c32c864d0bc2 0x1a3c34b8292881f 0x68e04481a28887 0x27ba04ac0890129) (w 0x2241c445918112 0x167e0448a8a8713 0x291a2e5c08914c1 0x22417145cd8112))))) (q (q (q (q (w 0xe6e044839a85c7 0xe3a2e8c0891491 0x2244a9438f8112 0x6604480188bb3) (w 0x2b322fec08912ad 0x22400b46178112 0x3e044800e802f 0x179a310c0891879)) (q (w 0x22433545e78112 0x189e044869e8c4b 0x130a10ec0890439 0x2240b944c38112) (w 0x18b6044886882e7 0x112a0dec0890379 0x224410444b8112 0x18f60448cb68c6f))) (q (q (w 0x307a1cec0890739 0x257c4ca40898112 0x195e12c89c70d42 0x2fc24d860d07d1) (w 0x2dfa335c5110d4a 0x12ec0f546738a1a 0x1a8e5c689308d3f 0x1b1c4c946af984a)) (q (w 0x26f418f46d9932a 0x414414877b03d2 0x4e40398379061a 0xd8447a80530b3e) (w 0xdbc16a836d116e 0x1b4c5c282591a46 0x21c446b89b30682 0x354022865d0c9a)))) (q (q (q (w 0x1b3c4ce41398972 0x26ca32ec6c7061b 0x2d8a367c65d14de 0x195c06f86a5100a) (w 0x22dc28889ed0d06 0xdbc16a85b708b6 0x16c25e8d230332 0x25bc3698b850db2)) (q (w 0x1b3c46b89b30272 0x1b1414940df808a 0x27b44f283f30b26 0xde41a941398982) (w 0x1b645618a650526 0x22d4422851f0272 0x25b4691836f097a 0x1b44366894111aa))) (q (q (w 0x11436780df0d8e 0x14ac4388d6281bf 0x2cb414941398d9e 0x35ac0668d1f09ce) (w 0x1f2c37e8a3b024a 0xcfc0cc88470faa 0x1b3c25e84770742 0x41c28f896d1a46)) (q (w 0x205c05f8c49134a 0x1b0455e8a130232 0x130423583f3191e 0x1b1c366851d1356) (w 0x147602280df0272 0x1b1c28e86d11281 0x4e606f80450272 0x11444d387bb0d3d)))))) (q (q (q (q (q (w 0x11432d82310d76 0x13a4414451d81aa 0x2b043da87cd0a7e 0x18241028583079a) (w 0x96425c865b0aba 0x33522c9c199008a 0x14fc02985e109d2 0x27243e6836114ae)) (q (w 0x12e434f87b70f6a 0x170c2c946578332 0x14744d68657134e 0x66422d836d1a3e) (w 0x1b5c5c28d2315ea 0x196c4d9896f0da6 0x11436784b9062a 0x153c102857e8a3b))) (q (q (w 0x269434f896c8b27 0x1eec56083cd0b26 0x196c2df823108a2 0xdb468f84b901aa) (w 0x47469886cf0332 0x147436886c71282 0x11409c86d901be 0x32246a5859e88a3)) (q (w 0x15541498443072a 0x103c307459390da 0x80c17489d9134a 0x167c59686830b86) (w 0x110c2c983951912 0x25b42d685550526 0xdb468f84511356 0x1b44691894110da)))) (q (q (q (w 0x37c28e86cd0d8e 0x1b3c09c86d90972 0x1a7c4cb4045808a 0x2d144c940df9316) (w 0x12c2574139934a 0xc2c33c440f808e 0x2ffc46e44518d2e 0x164e1858a708a3b)) (q (w 0xf121f0c50f07c1 0xf7c21280170032 0x6440c43df87ca 0x2b62307c017001e) (w 0x279232bc4bf07be 0x112c0078017078e 0x337a225c503097e 0x11cc33c430f861e))) (q (q (w 0x5d405181b8897f 0x139a35dc15d02c2 0x2f222ac47708aa 0xcea05ec231061e) (w 0x1602362c3950616 0x12413147038bea 0xd8448b421d843a 0xdbc1b0889c8e17)) (q (w 0x13e4225445388a6 0x18342898cd48897 0x32140a18815001e 0xc2c1ac81bd165a) (w 0x224c43b887b0d2a 0xdbc1b6836110e6 0xf7c52f44f990fa 0x1cce1e988828e1f))))) (q (q (q (q (w 0x120239bc46b0cd5 0x21ec34a830b045e 0x2fbc022887d06c2 0x1034263854f0b72) (w 0x1a04447422f97de 0xfcc312440d912a 0x1d06263873f822a 0x1141178745881a)) (q (w 0x130439b422f8da6 0x18740c68a448e97 0x1e645ee83b307fa 0x1f7c3ed8a030f06) (w 0xf4c2b787d70fc2 0x25c3a58889096e 0x220c6a9845b0b3e 0x21dc43d86950616))) (q (q (w 0xb541bc85b310e6 0x2ca41b7836d06c2 0x338c44884f9111a 0x21d4445889510fa) (w 0x1b4c02286590c9a 0x167a27cc585045e 0xc3c557474b961e 0x11ac0a780ef0b2a)) (q (w 0xa40128c4481df 0x4c446e839f0ba2 0xd841b38185025e 0x14c22984ad01ce) (w 0xce420d8677061e 0x18940258595155e 0x13e426381150d0a 0x131c2e38684804b)))) (q (q (q (w 0x1b4c1178025081a 0x2b544494025808a 0x9437085bd008a 0x224a012c0450e8a) (w 0x1654312422f808a 0x1d6e36a802489f3 0x4bc01380db102d 0x128c0d581bd022a)) (q (w 0x1e1626682930aaa 0x3be08a80ef13d9 0x943ad8785045d 0x2abc2ca8a06804b) (w 0x1e162da8baa8eb7 0x1e123cec37b00a5 0x10323c2c6590c9a 0x103426f80451546))) (q (q (w 0x16fc1f944df808a 0x18943e2c6850f5f 0x1f1e26f84c7022a 0x4ca3f5c6d51125) (w 0x19dc2a18aaf04ba 0x1a141f98a070962 0x9762668aa3022a 0x2a8a26fc7c709be)) (q (w 0x1a0449e8543898e 0x11426f887d1286 0x1744019825e89bf 0x1f1e03280270262) (w 0x923fcc5bb1539 0xb54508402589be 0x1fee0d3813489bf 0xcd411a81110129))))))) (q (q (q (q (q (q (w 0x4466a9839b0666 0x44407380610ff5 0x128c1ca830b1912 0x131c22182930aaa) (w 0x9402286c71126 0x8be363822e8223 0x8bc26383f31249 0x6de04381b6845f)) (q (w 0x8ba1cdc4c71249 0x1d2a012c0250222 0x69c04a41118d2e 0x8be00b8814834f) (w 0x224a221c20514b9 0x1b5c5f7874b898e 0xfb45e447fb808a 0x18943c284b707a6))) (q (q (w 0x116c07781151326 0x26944ce896d03d2 0x169402288d51126 0x1b5c3fd86850b7e) (w 0x1b744d786df0da2 0x1b5c3a580250dae 0x26aa3a5c045004a 0x1fee4d987858d02)) (q (w 0x1b7c368874b0e89 0x252012c025008a 0x1452022c1b1034a 0x8c419c4745887a) (w 0x11411a8a4a8e97 0xea621283a89033 0x8be0078019045d 0x19d411887f90179)))) (q (q (q (w 0x1fe61f9814e817b 0x208607280f91815 0x332456186ad16cd 0x9445d8343121a) (w 0x13e44e746ad8332 0x28fc43b44f98232 0x20a66508a5b111a 0x32c2431c0f714f1)) (q (w 0x16f437048698d22 0x81c6ab48878d0a 0x8343f9489d864a 0x39c40b48a983f6) (w 0x8d419948bd81b6 0x354c2cf809506a2 0x2ea21a8c13d0616 0x16e424048c78c2a))) (q (q (w 0x236e149890e8903 0x2b3a473c18d0a75 0xf4c51d89c508fa 0x15242a58bac88fb) (w 0x152e2b7847d1726 0x23da385c70b1021 0x243a476ca6d16c2 0x7a42a5490394ca)) (q (w 0x152e1e98a3b138a 0x1bbc5e982c50765 0x247609187f2922f 0x57249ac213102d) (w 0xdbc44c494f8a02 0xdc444d495386da 0x254e4a9895791b2 0x440a08b250129))))) (q (q (q (q (w 0x14f41698bc692bf 0x14ea4b0c3b3038a 0xad43f343a7874e 0xc2c1ab8333056b) (w 0x106c42a83348fcf 0xb8c14e49678616 0x1e9c14849718bfe 0x215642a8ab48523)) (q (w 0x1aa632f86a90b15 0x1ad469c861f166d 0x67e0cf81a68c3f 0xe7a0d3c3c9107d) (w 0xa520dbc177036e 0xadc1c888ed00ee 0x20cc2e545d18ba2 0x19dc1878a06907f))) (q (q (w 0x25ce2908c1a861f 0x284a4bbc0a10a79 0x17324bcc11507e6 0x4be098812f014e) (w 0x25c2cf497b822a 0x189467383c692fb 0x3b41e34981822a 0x25ec3128ce701ba)) (q (w 0x19ca4c2c303022a 0x354c605467389fa 0xc2c34a81bd1313 0x275e08a8624938f) (w 0xe7c09880290ba1 0x106c0db817701ce 0x12c42880270672 0x45427c89d71302)))) (q (q (q (w 0x131c39f8685098e 0x12b43468c2c8053 0xde433b80531406 0xce419b841b0f22) (w 0x275c1f6885107fa 0x12dc22d85a5022a 0x54081404b87a6 0x6de07789788207)) (q (w 0x2fbc49d804b1261 0x131c3428d130e7e 0x131c0db8029126e 0xd941b18c388097) (w 0x13e64c2873e836f 0x24e2025c4c70096 0x131c27c804b0052 0x43406d81308053))) (q (q (w 0x357420d839e8097 0x11c024808b011a 0x9de30c827681b7 0x1d2c52a87c7078d) (w 0x8c408a89d7139e 0x171452c44f981b6 0x13e627c873e8ba3 0x4c239fc4b712dd)) (q (w 0x12c08a898101ce 0x267a025c741098e 0xdbc45b41318e7e 0xa44a189110096) (w 0x12e2638741130a 0x152c1e987930801 0x275c1f6896f0b6a 0x267c4c3895d10de)))))) (q (q (q (q (q (w 0x2fbc4d3867b0262 0x12c02688d71222 0x131c01489950e82 0x13e42638741130a) (w 0x3bc3a04029898e 0x127a025c029098e 0x1fc2098cd57006e 0x30a27cc21303fe)) (q (w 0x1cfe0a08c850cde 0x56c01c84dd0e89 0x25da26ec07702c6 0xc144fc4741813e) (w 0x21460a1894e8e8b 0x2ea429c84290909 0x14e60cd86f3044a 0x24d2437c6890821))) (q (q (w 0x24d61948ca116de 0x177a1f4c03107d1 0x31464b45df831a 0x253e346881d00a6) (w 0x257616a8a1b108d 0x18644b0818d0a71 0x1984344868b0c46 0x14fa29cc6b70d72)) (q (w 0x11fc2b74623813a 0x1dde106877692c3 0xb724bbc68d00a5 0x28404082b10eaa) (w 0x2bdc0c687088103 0xecc345861d0336 0x1e0c51d86b70d72 0x1f243ea87cb1406)))) (q (q (q (w 0x17ac6b589d08eab 0x3a464b49798b66 0xecc04c8b089303 0x26616a87830e86) (w 0x2a3c32f8961063d 0x28ec4de867f0d6e 0xecc29b84d092c3 0x16cc16a87830132)) (q (w 0x187430c8a448133 0x101432183fd00b2 0xf4c22d87931006 0x13462d9867f0a96) (w 0x1dc1088ab3001d 0x1a545ff85010a26 0x275e0a1800e93a3 0xc4c0a085d3002d))) (q (q (w 0x23c24f0c50113bf 0x1b4c48649e58da6 0x28662db8b9e93df 0x6a268c4b709a1) (w 0x1b4c47881bd13a2 0x28f636989a29437 0x2862523c6d31351 0x286648588ff0b72)) (q (w 0xf122a5c4b70a95 0x15f42bd821103fa 0x29262ae854f048a 0x1f72525c0ed17e5) (w 0xb5425b8a11176a 0x5f60be814694b3 0x29761ab835d08e2 0x2e1a530c4b70fb9))))) (q (q (q (q (w 0xeca535c67f0196 0x1a2c5764a6d97ca 0x2a42537c6b90d6e 0xb641d9877d0f2a) (w 0x2bb411286b494e3 0xf4c3d183fc94e7 0x19844a747a38b62 0x13c40ca8a290c9e)) (q (w 0x136e33a84da929f 0x1842541c31113f1 0x5f41ae4611887e 0x9d4007417d86ae) (w 0x11bc1e4835707c2 0x18b433b866f08da 0xfcc08f8c8e87c3 0xb7c4db411f943e))) (q (q (w 0x1a143d784ae8c5b 0x1ffa087c473021e 0x26de2f582cf13ee 0x113e227844d0d71) (w 0x27de33f80cb18a5 0x66c1d980a10a7d 0x10442ef8a6c9517 0x13bc35c844f1752)) (q (w 0xecc3a082dc8823 0x10443ab85df0c32 0x104635c844f1752 0xecc29f82a30101) (w 0x1d5e29188e68e83 0x13ac03f85230821 0x15442fa857c8823 0xfae1f5858291cf)))) (q (q (q (w 0x170c304820513a2 0x2a4c1fb83589523 0x1a5425784b10cee 0x17ac22d8b4887ef) (w 0x31b42424a9d8b62 0x1b82552c7db0f6a 0x13f454d4aab8b8a 0x31240c18529082e)) (q (w 0x1f142358c8f1426 0xc94104889c9563 0x5e60bc8528864b 0x205a44ecaab13d9) (w 0xca45058a39040e 0xa5c174807a9557 0x2ad62fc82751566 0x2b162a885f51629))) (q (q (w 0xfaa381c5510e05 0xfae2e18609040a 0x28d469788570fe5 0x84c19448579472) (w 0x28d44544acd81da 0x66429f4837906e 0x10a61eb84291112 0x1a2c29083a70d6d)) (q (w 0x21640638830874f 0x42c06348a9807e 0x2b863b186fd1596 0x42c3b08723018d) (w 0x2b843dd8c671486 0x6643ab89170e2a 0x21fa570c4b901aa 0xf041de89491582)))))))) (q (q (q (q (q (q (w 0x1a2c29086b68783 0x17e413a8b2095c7 0x14044ef822f102a 0x2ba60de86950a26) (w 0x257c0b180771029 0x213c2fc829895ff 0x213e2898501109a 0x1c4c02f807d0215)) (q (w 0x2b041ec86e70e02 0x19a417d82fd03d6 0xbbc34487d280fb 0x2b0402f85630e02) (w 0x2f5429e4b0183d6 0x1c4c3c383dd07f6 0x2b0401086e70dc6 0x1b8e33482fb05fa))) (q (q (w 0x1a245d487190215 0x42c1518b408e27 0x1b8a38cc7130d6a 0x32cc1d9478780fa) (w 0x1a2427a4b058256 0x2c2e35c8b078cc2 0x17a588c7410d69 0xbf40f586e70e02)) (q (w 0x290258ac66905f6 0x1ae434482a30822 0x13ac27784b90d6e 0x1d843e887591406) (w 0x66437b877d0766 0x2a3c29187188823 0x2f9458087c88def 0x2c7e0f784b91696)))) (q (q (q (w 0x277402f810919a1 0x2c7c41687d1108e 0x7bc0f083b30d56 0xcfc06a812b15ae) (w 0x2c0258fc1990972 0x2c7c3bc8a031696 0x3540cc833f0256 0x29b2580c1ef0972)) (q (w 0x1c7c501877d0f9a 0x2a540954a6d8e36 0x1d5c3308b10963f 0x2f840cc833f192a) (w 0x7644ee4b2181aa 0x14fc54c83fb013a 0x7c06a8c95090e 0x2cd60ec8b88964b))) (q (q (w 0x1e2402e8b0907b9 0x12143e987a10e02 0x2bb435a86610d12 0x1d5c29f87dd08b2) (w 0x271439e87d1074e 0x1dec3be87811406 0x19fc16a83b30ef2 0x8bc039894a87bb)) (q (w 0x2bfc30685f90372 0xc2c54481bd0d4a 0x25f23c4c69514fe 0x21d440a83dd0012) (w 0x144c2808ae913be 0x221406280d90f12 0x21dc0de883110fe 0x1a541b7887306da))))) (q (q (q (q (w 0x252e4de8ae687bb 0x25cc3ab82b10a7d 0x1f2c41386ab0766 0x21fc1ee894b0ef6) (w 0x28ec59d42b19062 0x16cc1d9877b137a 0x1a0c1fb43dd85aa 0x99c19783f78f5e)) (q (w 0xf7443a897d84be 0xa3c0af81b9014e 0xd641ae828d0516 0x17e4062822f0286) (w 0x1e2444685e10c1a 0xac42748bff0d4a 0x21cc33f830b1512 0x1a54369889106de))) (q (q (w 0xdb443b836100a6 0x5dc1aa428b8096 0x584039828f0372 0x1ad2158c14310a2) (w 0x1740df4ae795da 0x1c0437884d10e7a 0x2bb43e987a517ba 0x2a94402405d8b66)) (q (w 0x10a422c85e90c8a 0x8843a18b42837f 0x1e9402e86f1105e 0x1cb4416405d944a) (w 0x1a2c29083a708ce 0x221433f81bf00ba 0x8862d9883110fe 0x1fa429a8bc100b9)))) (q (q (q (w 0x1f243e7875509aa 0x56c2d981370442 0x20544e88077111a 0x8bc4ef88750b92) (w 0x2144274851315d2 0x31406c80cb0f12 0x6f4418887f110a 0xdbc439836d10ee)) (q (w 0x66c0c681870d2a 0x277c40a405d875e 0x2ffc4e885130a02 0x311a09bc695037a) (w 0x15cc2b785210bd2 0x1dec5018a3b12c2 0xa2c1d9847f0ef2 0x20c443f88850cfe))) (q (q (w 0xb5406580d90632 0x1e2457488750b66 0x22343698891018a 0x21dc1b08053026e) (w 0x12c1b7887306da 0x8862f48a6e8197 0x2643f0882f0ae6 0x17425b847f0a66)) (q (w 0x16cc065818d0336 0x3643c48ae910ea 0x221433f80c50632 0x1b4c448883110fe) (w 0xd840298137111a 0xdbc439836d10ee 0x12dc441405d8096 0x366025828b0197)))))) (q (q (q (q (w 0xe9c5378aed0c71 0x1f2c4018827037e 0x20c443f867f1296 0x6fe1d7819b031a) (w 0x1dc147885b1029 0x17e4117814302be 0x1a540de86a50c1a 0x20bc11086448517)) (q (w 0x14cc29b8099101a 0x16cc00e81bf096e 0x2ba44ef8875102a 0xa2c27485130a02) (w 0x61c0c6819b075e 0x20c443f888501b2 0x1a543698891037a 0xd840298137111a))) (q (q (w 0xdbc439836d10ee 0xc6a02ec05d0096 0x12dc22d85b10bc2 0xeb457488830d4a) (w 0x1a54369889119c6 0xd840298137111a 0xdbc439836d10ee 0x144c30686a48133)) (q (w 0x27145a5848881b3 0x6363bc877b1406 0x1f3429f87570101 0x133c5a584890f6a) (w 0x29ac3ab86ea8337 0x209c41689c50fa2 0x1aac1d982d90336 0x122a0c6c67f031a)))) (q (q (q (w 0x280c4e28b4b0e66 0x61c1d987790ef6 0x6e405382668337 0x223c2df8a7302ca) (w 0x20c443f88850ed6 0x6fe16482d90582 0x289457685490e5d 0x211c4414221844a)) (q (w 0x20b43e882210a46 0xa5413481bf104e 0x66c16082d90592 0x221433f818d09de) (w 0x75c43b883110fe 0x61c0f481ef03c2 0x54411780cb099e 0xa2c2f085f902b2))) (q (w 0x2ca457486a50f12 0x1b4c448805d063a 0x36404c8137111a 0x21dc1b080530d2a) (w 0x12c1b7887306da 0xbb 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(3,1338767792904755849467804898082820),(7,128657491853445),(11,128657491853459),(12,128657491853475),(13,1080952980809744496),(18,974901),(19,972865490711134341),(20,9371954912322101911670),(29,89070240825351),(34,869290396399902854),(37,1144037463540572278),(40,6641399885817031630873),(41,1523770),(46,23204159841823927147897180859538019911993729130520),(47,9740205152083120300036),(52,1044941228167471256),(53,65288193085858804929790084),(56,22838394147670992534588661047346903572227323732101),(62,3791264172449674115074801638147680441974464518),(64,2341748229905200264175557398049320129977479323394483929094),(68,70730573135648049870381204),(71,1080969475564830879),(72,2292184664666116057855129167724617),(73,15369412777),(74,95668115996806),(84,842266049990860913),(87,1144013822497103998),(94,127008962404521),(95,990910679573217413),(99,84628386424216047893815318),(101,684600475647647768),(104,218262923362327),(108,1139548158436941981),(109,17047224455),(111,6896583833607149827844555175010329),(119,127008090267801),(127,628942759225260356822481027206),(129,954862087989067925),(130,96717644530288697490612249),(133,152834129715218),(135,118758598451347),(136,631415917855484237428001243270),(143,76775276056727937070284948),(144,38387305919409498479984711),(145,779215655408902277),(150,53198971810228306418278551),(151,972875386315784340),(152,8412688192243150135444),(155,76473007541679302886227992),(156,76170739305822506296090649),(159,8117522257819062239384),(162,120409074008211),(166,12986944725439259844629),(167,14295810201),(170,15495557789980421390368),(179,990900230454198405),(181,786496),(182,693273020692386448246155976724),(183,30528955996469640005132313),(185,797232802361991302),(188,1144037465621479585),(190,75565907348601459046580370),(191,1004422576154566802),(192,11946737823),(199,693273020434064475570141560849),(206,1582186419313723367543556622385158),(207,783714856385847430),(209,1013405584475791494),(211,66498779121444518171295876),(215,71333670855769177309012108),(218,1008911880453062808),(219,125906228617275),(221,76776013998561125484421298),(222,102815948365981),(225,71335183677961896250146981),(226,12986944728738331992096),(231,812120101089506725772176597009),(232,9335052420824927002781),(233,1049465168356835430),(234,1031441424804159622),(237,107598678076773038303813667),(245,841829755338013664344149499929),(248,15369314457),(251,132502493790265),(267,1026919682631073957),(270,106115422822557),(272,312048047506082533172891877976110935578258321090674694),(274,2576170576490284032236265043787782),(275,1008892084880941109),(277,15385071002865149583433),(279,1053962173263577112),(283,1035923583082487970),(286,995415928466997276),(287,139098690813980),(288,72543961847000059248713753),(289,9298217461873900306476),(290,1067479013285199916),(293,14622643887426515758647871830887677960),(296,128452205509045803070816264),(297,17281688130776389207947751796959789076),(300,139105066270805),(302,15100879001),(305,12953542822),(310,15768827496442123310264593983873584913044992463107832351424518),(311,13134617770966043172905),(315,38387564200851425974460461),(316,10367556614816151543881),(323,954862637275086994),(328,2576168112700939595334878153392178),(329,138551351525429),(336,841834289289466077568756686868),(339,285875019621617887318861433984877724999413681929453574),(340,7464659628802952618334504932991017),(341,14093884496544902397999),(342,85766739337269),(344,344405138247169364188702636183750532333716),(345,1130535463905878190),(346,126455314186407),(348,111225344855152483302244369),(350,76775645036654204836135110),(365,1582186420220897410657437207363590),(368,545872069540037044059867312504847427190820),(369,1085464828586475654),(370,2084424419136956392566599408430485459404965685234652880902),(375,124826092412252981700476978),(376,128108004524230),(377,594281343638853625652685619364),(384,1032478869355459468289701797907),(390,17114824800),(391,118759269539972),(402,65289853518020815200002196),(408,12482682909),(424,8523238030302424293520),(425,41875550170473733930666099854587469849),(426,104466155389082),(429,14794640053176776130566),(431,17614096554156082120614530692296097798),(450,193137991266184144307630505990),(452,869299743993495686),(455,106115691053190),(460,14295670941),(461,17114382489),(462,869292046204256390),(467,7748752016770343650926998223257665),(468,5071181822745287460321574614573218),(469,14295670937),(472,12550791337),(477,89070240825411),(480,12544740816812287483957),(482,887298196832829572),(483,109412279795844),(484,950348591616016516),(485,9335083922380335382668),(493,12482781237),(494,1293597047091251033811835731627890179962044436),(495,1053968221517553861),(496,534854480056560543610554261638),(497,8560320687227452817541),(499,1144042962843959422),(500,125358017388685),(501,9335083942171544723588),(503,21878079559),(504,21878325319),(505,1884359),(507,76776124647492120657338518),(515,881448370989410184924271812644),(516,8560329705974532554918),(517,139099495727144),(518,1144040759390822424),(519,14497235079),(520,629978855516490163868212481428313093262625741195582371333248720675020080035266566),(521,999920078253678749),(522,923326993851793540),(525,12550717590),(526,12550717463),(527,986377388634980484),(528,1058434982672908420),(530,128657491853447),(533,12885688384),(535,102762974708232082422341652),(538,128452353245149422426816524),(545,9335097462319832473769),(546,1135039613155188954),(547,119988322805682997972582406),(548,8191345281055680061597),(549,1053966022762799317),(551,210015244378174),(552,140202900865211),(553,105565599793205),(554,128657693253660),(555,106114818777238),(559,12396716465226405969936),(560,99517748977817),(574,69288362297324820596267217313528881188),(576,9372026980363983814854),(579,12544200349672429617172),(582,31058203380799044118089469299689727936318880743430),(583,2695489),(585,257522056795314166893839196185),(586,732894658104826097096957657113),(588,7160005061015046789986060534743072),(593,138551351410741),(594,1008859099062509593),(607,137454121533587),(609,7121240442505805373574),(618,15237582615369187237914),(620,121510733480134),(621,619040750178954810401005985954),(622,41875225651914936720597174290861850757),(623,111225344864155832655814697),(627,1135035763789561884),(630,106390158035981287140098077),(634,56494542842845254245630084828641853460),(636,8449424029661579591720),(645,589888),(652,1135030266232471708),(654,76473782494107423908298796),(658,123709756735686),(660,1144037465621479582),(664,1022603762192187832230591914085),(668,86401472884189541389864298348371466994390516647676985337349633398853551333382),(673,15503532185),(674,139099496120360),(677,4649863282193898949217179605178800929792925702),(682,138551351279669),(685,1053968771944571042),(691,254428528097405331854512304655125540310407590812106756),(696,127008157163689),(699,89464679944441726964629529),(707,2292184664665230442981362846007328),(712,76775645027646453610619049),(713,17114292374),(717,12953387048),(718,8707655931444424056965),(719,9224214305103387164806),(720,97019543903250137147949076),(741,75564763609927145485369478),(742,97867340628112),(743,279803768023152512159233417241),(744,1085462629294833800),(745,9224430485583491866778),(747,1067482317055287474),(748,7121285480700699680902),(749,1892521),(751,123616244075262640916799494),(755,8523265054648699060358),(760,628949709146599426510627586180),(766,7010559980262772686906),(768,9335119983066211024996),(775,1053965472738410592),(776,8855504637150434468012),(779,869292046472691846),(783,34894767854672817126366638836999545505940800405510),(784,7121298994249233334406),(785,106389051208817213404487689),(786,1144037465151553686),(787,869292596295499910),(789,9297974259800998125717),(790,6899870508621260685452),(791,2292184663456304623366733671301152),(792,1144045712696983726),(795,596752992034342884980420837516),(798,1139541012483776675),(803,1032473428561955796014757871636),(804,8818584123553336336530),(809,972894631593811989),(811,8634107674520561860821),(814,2089056),(821,626473226154816525665526194333),(825,9335106465120168443968),(846,23575750718060684598444038),(847,102762421292397422382063641),(849,6004068645810495871096626815991833),(852,886403456061535565374166917158),(853,96718751551107551981854752),(854,39880491123262374473213044596916363289),(855,6004068663643959527364825744441369),(860,1720444884026638398),(861,554663635604186041877978603668),(863,2576153255909015721329265832493092),(866,140200283259030),(868,139096677417024),(869,1139541012483776624),(871,1032288),(876,14228111444),(881,17678402775826288572552835510705363113317473388343195305320454),(882,14352044320389790793794),(883,14499438098204019703812),(884,14647012050793696116740),(886,14794766178158820032578),(887,14610172612439680614406),(888,15089733908562725355524),(889,15089787958356128956422),(890,1338797507697086627684096847953924),(891,2341748229905200268259610415098474149548226991653214355462),(892,3481897),(893,3514709),(894,3547417),(897,1139539913710534820),(898,3285261),(899,14351918195407746891782),(900,14462598659850004201478),(901,6862999532423120715841),(902,34897455101275552323147618288940118525485949198342),(903,71335257478451739890499797),(904,3991994022093162792976290963155454355017170950),(905,21103989409655266920777705640056512530),(906,3252503),(907,9224358429639325401245),(908,2341748229905200268259610415098474149474354446965456109574),(911,3449113),(913,3514649),(914,139105067114622),(915,3219739),(917,8892375604548789969060),(919,126035018195834416413818922),(920,3252517),(923,76473782489601626667851933),(926,3449129),(927,57430876315705508573118611),(928,86401472816710278675102701628691903738106957988619209096413994427597346553862),(929,3547433),(930,1139534964633067701),(932,3285291),(933,127006345076886),(934,3416365),(935,128452869835063674763231274),(939,106390158035981836896182303),(941,8597223188623923757209),(942,2150158270771006118228631549427716),(945,3547445),(946,3383611),(947,3416379),(949,4259615215139179625607818890244983145778774022),(952,7220825055145358928876528921354276),(953,3350845),(954,8707908163811694452905),(955,6678500568138974904392),(961,3547457),(962,138553901178999),(963,17678402775826014440638397689032992982826282483983702919553030),(964,42041379171200835079528178246426460184),(966,3252551),(970,3449161),(971,3481929),(972,3514697),(974,102263104741439),(975,986392784549593245),(976,14610298737421724516418),(977,19276098101258189272370868440655274054),(978,15053020595190753755202),(979,126035018231867610875183154),(983,15637995689),(985,2109531549725297279084583350206496),(986,3449173),(988,12148162581),(990,115759148765143262890180658),(991,129359564235807841105625138),(992,3481959),(994,14497145001),(995,534847829414918055874192785541),(1000,3514721),(1001,14499618272979467206722),(1004,2109531549725297279084583215955976),(1005,3449189),(1006,106389641527147773028802592),(1009,3383655),(1011,1126026363432034472),(1012,3481969),(1013,15100739608),(1015,774708206148550700),(1016,756693807639068712),(1017,1144003375592931454),(1019,1026909785281298532),(1020,15436783769),(1021,139654890045559),(1022,729668911339962396),(1023,107598567364772951415431204),(1027,8486317514509389709340),(1028,954852191243370580),(1031,3969951909772648927365849616928851180145516580),(1032,810737003167514676),(1033,864780198695960640),(1034,729666712316706840),(1035,138549337931908),(1036,8523265045302850273414),(1037,1126002723126517919),(1038,2352999702804218903703022731501588),(1039,65893984305373307922112576),(1040,75565722854139123649912966),(1041,129757876101284),(1042,108312365498509),(1044,3671519752657109927116534593167384),(1049,16845996219),(1051,9371761236095299428478),(1055,61662116684358909976248454),(1058,2292152473993263838378638795153433),(1059,106389641527148872540430368),(1062,1053962173800874068),(1063,5131996863301205069927726330249300),(1064,9335038892430503157908),(1066,8486362560952299438230),(1067,1144013822497071230),(1073,1139529467276206237),(1074,8412471988114417819676),(1076,1139539913844867250),(1079,2576170586767444933199551625969710),(1088,111225344864161882050404425),(1091,9372081023559176749248),(1102,9372081019710147657897),(1105,1076465876877131927),(1108,84632629477111769116090375),(1118,1134996177076560021),(1121,62870636635070970534658181),(1123,8275537589216110037758237458677826),(1124,193140408490553005318760169481),(1133,138551351525556),(1136,17114292394),(1139,1139539913912131748),(1142,102266662387777),(1150,279807698323486981245152862244),(1153,138550546104385),(1162,9335115478367811109028),(1163,539060440898657080717902982357675717820422),(1164,7221379650771543236786418746949652),(1165,108203546859990918712041510),(1166,628925832234418695882774028414),(1167,13208440776058035019846),(1169,16175128792),(1170,140202229678233),(1171,1900769),(1175,14647012061241271173124),(1178,1135033012326736020),(1186,986391134744920196),(1187,1126029114828538034),(1189,1032469801304868079467978063892),(1191,30076359562836554577452125031647133725),(1192,1080990369708310633),(1193,98967590502465),(1195,810742501396193332),(1197,554626153516774707917492453380),(1198,18777313066952817363997813958706012192),(1199,463042169349179571497212215443),(1203,1035930729908027542),(1208,72846230019780072843608198),(1209,106390158035981287140532256),(1210,6494033130150792765585),(1211,12483289211),(1212,3969935588512367194748756732765959849028984873),(1213,118759202431124),(1214,5152358504694296087026990300037256),(1216,102816485187737),(1218,9371986444118174113945),(1220,1125997774250328196),(1242,106389641527145573267013661),(1243,279804977834492407918379769892),(1244,99517749108905),(1245,11252865191024542220294),(1246,3416373),(1247,9224358427989453914269),(1248,144296506903552030783294527340900364894212),(1249,99517747994645),(1250,3416405),(1251,9334894769545644490884),(1252,3481957),(1253,11843246595068828188704),(1254,1053968771944571045),(1255,1360019),(1256,9335083928427649278085),(1257,71335257271255916770336908),(1258,815240603533221912),(1259,8633995063634928296069),(1260,8707655931444088512657),(1261,7859128224800969089181),(1262,193140408490553001469529890820),(1263,75565907425167600715538579),(1264,626473225896508051141929705619),(1265,2793753),(1266,139099764555820),(1267,15235195044),(1268,1126024166355148978),(1269,693275741144415467583658205204),(1270,1900757),(1271,139100301426740),(1272,1139548160517644445),(1273,21103786615272209641360240988515606534),(1274,127006345150633),(1275,12544182333623511719955),(1276,1139534964633067698),(1277,12752167062),(1278,117110136447048),(1279,2892105),(1280,111225344864159682825420845),(1281,3383679),(1282,1062975421308805284),(1283,118761350283417),(1284,12752142489),(1285,14295670931),(1286,14093884491596093202491),(1287,3137905),(1288,111225344864155832655675433),(1289,118761551610006),(1290,12581116358017210253344),(1291,15571001497),(1292,70619882393565462041214998023720271913),(1293,76473007541670506054680620),(1294,117112082825364),(1295,14765695124),(1296,8302007727800892760212),(1297,815240603533221972),(1298,2150158270771006118235229424582662),(1299,1482916),(1300,2576168112700238546999185020272672),(1301,2576168112700718175857000131002448),(1302,12080119860),(1303,954858789118541908),(1304,2629941),(1305,70126220951329627331510441),(1306,12147957907),(1307,1035933474190286912),(1308,12148088995),(1309,3416421),(1310,139103522652260),(1311,34155881083312061513310249),(1312,2084403467049405538270549240874693975910806444111651045392),(1313,6896781864114308599321605406228500),(1314,459406197741830160),(1315,139103656869990),(1316,574474002143887181155884990508),(1317,99517413400709),(1318,106114617516182),(1319,2190750330402161762012256058769428),(1320,12550660246),(1321,130870499870139428324540436),(1322,11342733462),(1323,13134568225872584286281),(1324,2292184661341127250976942110089248),(1325,12148121763),(1326,75565649094184427112857746),(1327,1062977070912282820),(1328,106389641527147772827476000),(1329,125358554120309),(1330,138550008356917),(1331,138552693137461),(1332,12953542806),(1334,46691709497768602595895899540842545184),(1335,519972560543231193803855317375378369150982),(1336,153824911597242194917586628096535715643409),(1337,34894767849227468224415885537433830870050612051974),(1338,111225861386506744732852297),(1339,16845856894),(1340,1139529467276009620),(1341,886418870972540299617319575650),(1342,138550947881005),(1343,137451504263341),(1344,314470925970277396722475245613),(1345,1139534964633067683),(1346,9335115476717939490980),(1347,111225861386506744800010320),(1348,1126002723126501533),(1349,7140200491430376355522193434017809),(1350,8892253976570713374877),(1351,1720444882952634419),(1352,76473007654276991225766045),(1353,139653010940059),(1354,11806208975238510813193),(1355,111225344855152483302383633),(1356,3136320309993406652420),(1357,8412706208291128754380),(1358,111225344823623436009480237),(1359,106389641527147772021833753),(1360,1139531116543770772),(1361,15503917225),(1363,12550840484),(1364,995382389537726610),(1365,1135024216233812116),(1366,57430876315712655801376914),(1367,11946737817),(1368,9372085523309976527017),(1369,9335110950025413558412),(1370,5132031523204453407833167720841348),(1371,2629913),(1372,119859250946199),(1373,8707786537483153735837),(1374,12752068771),(1375,250093207523047756379608817689),(1376,102761941677051505598177305),(1377,279803768465896887926399508505),(1378,9335110974768183320709),(1379,106389051208817216625811481),(1380,693272114366956623696335413268),(1381,11363649242107258019859),(1382,125906229338245),(1383,102762421346446116274118676),(1384,7221379649562506678158901750562836),(1385,102762421346442267177754644),(1386,1900697),(1387,693275741587177865995402526740),(1388,120960776315076),(1389,89466672332408328712167460),(1390,107598567396306945705582628),(1391,8117522257818525302825),(1392,144820471203303267104319401749617562039040220348740874756941807622),(1393,14093884494344469831742),(1394,18777394181725372475888011872353550344),(1395,4259615216634865396627612056909137980585803782),(1397,8707786535833684967581),(1398,2576145827663652890332513010057222),(1399,1293584793602545979772038700099113383278837768),(1400,693275741697817783197606526996),(1401,12752142359),(1402,9371810779537410039833),(1403,65305546110558776927524043133746167844),(1404,89466672332408328712167432),(1405,6652910155882276769684387766018073),(1406,102763233088753752615854100),(1408,190397443615104150206416101314175686163920568624020277118264463756379051152109978085684170865508721229830),(1409,1967621539120760303886273182072840),(1410,3568500376099159850746279547559596369857683476),(1411,56494765991446900415730765735129219092),(1412,732894659137843769623208861704),(1413,4259905138042350953045759133770878578017402900),(1414,8707655931444088512645),(1415,8117346601489669456017),(1416,86401472816710278876012867036209933068886253248024743068830693345867591827462),(1417,6899875012220888047756),(1418,31058036100707730350692775019705798176806522634244),(1419,118761349439511),(1420,837765198806908986),(1421,137451705688218),(1422,104465551450281),(1423,53174799123982751630315138060889784337),(1424,86401472884189541389864298347823348120361156318185227316939661714057492373510),(1425,19275915448145364442792380209073258516),(1426,17678402767594837263796327734799021721364082664757725086539785),(1427,8855464075062946955301),(1428,8412471985915394564120),(1429,1058450378587521197),(1430,129205368479917),(1431,107603142224867673034735652),(1432,122060287819929),(1433,12752142495),(1434,17074427873019656488299025882382094088894699298909222701416452),(1435,2576128492272046993798200480104454),(1436,1126004372998037667),(1438,9371954915622247874758),(1439,2292174757820739162940200003551238),(1443,12752216214),(1445,945861755995310209767865737278),(1446,10957874945921974403120),(1447,111225344855152482161369129),(1448,279803768465896882977187799065),(1451,99136086609449551411879961),(1452,1135006623845589051),(1453,812122821504678280811744927769),(1454,12147007509),(1455,15237582629114894729278),(1458,2292184663456931902743279120392217),(1459,18777576745704398377020355856252010521),(1460,153826074712310752356334116195437035700228),(1461,1008892082800304153),(1462,18777536198219978954535994059783323665),(1463,12147990675),(1464,8264956585625412206688),(1465,14093884491596093177915),(1466,6678392463599935520796),(1467,2695449),(1468,16913211488),(1469,106389051190801168849281056),(1470,2695465),(1471,1053962173263904832),(1472,1053962173263806516),(1473,139101106847808),(1474,16979574848),(1476,254428802028591282491371421251298301037893019624325124),(1477,139103254216800),(1478,732894658104826098746225098777),(1479,693275741697817789794676277265),(1480,15973802153),(1482,2292179711696442697310855957446664),(1483,139103993372892),(1484,14093884496544566927422),(1486,8486533703786325909568),(1487,70619943367099216258004313766825107504),(1488,864726315578892297),(1489,33615953909756450349072306871418365109981552033798),(1490,1135039613155098797),(1491,125906229543085),(1492,123314344747336099095494722),(1495,1482789),(1496,102762974748764479068282905),(1497,864790644794064940),(1499,2892073),(1500,119309897302080),(1501,881471340579982862877719003172),(1502,881448370804924729788666847273),(1505,9335119980317432512564),(1506,8782731524110712790393974876741640),(1509,71781983329261807872741377967280242756),(1510,104465551376407),(1511,9297974262549911478429),(1512,119310367735974),(1513,119688341966159519812812806),(1515,693275741697817784297118154772),(1516,693275741144415474181533311001),(1517,14093884494344469569567),(1519,16911966267),(1520,102762974748767778006278164),(1521,107598678099292685909925924),(1522,63477776521381144031128456706700746784),(1523,14093884496544566927454),(1524,1053962173263708200),(1525,76166496054799190748012569),(1526,11946737687),(1527,15504023768),(1528,815243895893352488),(1530,99517413433477),(1531,14093884494345543311407),(1532,1720444884832141391),(1534,102762974739760578751537172),(1535,1139548160047939757),(1536,9298185880597455773721),(1537,12544308436063486500884),(1538,1080963427982352496),(1539,106389641527148872540528717),(1540,1585320401054588960),(1541,9224173766658688598148),(1542,71286666440920829365164180629734293520),(1544,9298185950416444137497),(1545,12544182333624384331796),(1547,1482900),(1548,10330573028833030774791),(1550,8264956587270854148140),(1552,1135006623510864018),(1554,864785694038827049),(1555,76473302829213114661445684),(1556,138550613188765),(1557,1139548708125802560),(1559,138554170360012),(1560,1031423832416870548),(1561,693273021061321329719944314897),(1562,104465551368355),(1563,12544308438262711230531),(1565,8264956585624875040796),(1567,115457101795695841316945967),(1568,815244451488366616),(1569,8117553783565672751244),(1571,2048768509300306193827614299308036),(1572,15369699497),(1574,693273020434028447872634224648),(1575,1032478869355459469938767912995),(1578,2793801),(1579,118780098020886115820675078),(1580,99516809453715),(1581,6678496062888065990684),(1582,1031423831543480348),(1583,8302007727800892956829),(1584,1008905828776116252),(1586,21103786607843360405955800021114101766),(1587,102762974726248130400165907),(1588,2892057),(1589,2576168112700828914875934930878544),(1591,108313908920452),(1593,1135035204906491929),(1594,623972558853656529529712386073),(1595,128654404575399),(1597,1080992018975752295),(1599,12148121769),(1600,12752167078),(1602,1126004372997906579),(1603,102816485318825),(1604,76171550863545237931008132),(1605,1139536614571860141),(1606,26307264583),(1607,14899912902),(1609,13023910282177444184112),(1610,841834288957424684241984593945),(1611,12550840468),(1612,990910679572963476),(1614,131956697014313),(1615,8671001134076987064454),(1616,15369412771),(1617,14295810143),(1619,17281748935912820717339926705188552712),(1621,107598235323386772274618404),(1623,314470925711887851907893633044),(1626,14093884494345342271579),(1628,792357793077526180883293732912),(1629,1582171565847120350799612606545926),(1631,108203214755541699262816303),(1632,972865491113812104),(1634,6004187508307612101265350407356452),(1635,8855446054062535483441),(1636,8855247895676850700337),(1639,693275741144415467583859531796),(1641,18777576755608825828498066931777306644),(1642,139104060407995),(1645,1026919682362613907),(1649,864783497632882741),(1651,15503483030),(1652,84628386370172851560062996),(1654,108203214796077944535818278),(1657,1135012671293693977),(1658,116561185472596),(1659,8456634432),(1660,8855301945472603070489),(1661,13208440776058035019814),(1662,9335097462317819207844),(1663,107598678099293235598630948),(1664,115457101795695840645857311),(1668,544758907139085341769740632196),(1670,14227767360),(1672,15100411968),(1673,917568),(1674,16107708528),(1675,1581168),(1676,8412580083305594781745),(1679,11543756844),(1680,14227996756),(1683,4523291815260892416426938196492368),(1684,99517144998021),(1685,1139515171880214682),(1686,68915450169053607925415964),(1687,9371761233896812986494),(1688,140199075184697),(1689,12885934144),(1690,13577871053491706396720),(1691,76473302901284452192051362),(1694,76775202269751642232078534),(1696,127005539770518),(1697,126033763704633117211271193),(1698,126037785108353634982600729),(1699,5071181823046891671876383026725021),(1700,8265006135112823676953),(1701,1044930232648343685),(1703,1044931881915957381),(1705,1458311),(1706,119307212849176),(1707,8412688192243149996164),(1709,7859263334438789087366),(1710,1556615),(1712,8117409651884117090444),(1715,14899789971),(1717,13134590743870720876589),(1718,1581128),(1719,999917877821161638),(1724,12482781229)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2478315 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0xc2c5968717001d 0x1741bc8c85102a 0x14c0de869501b2 0xdb41b0887310ee) (w 0x15f202ec04b06de 0x1bc446340998aa2 0x6363098b9082b3 0x1ad40cdc52315d9)) (q (w 0x290c3318a8f09de 0x6fe33f8be1063e 0xa2e3ab8a990911 0xdb406a8caf11c5) (w 0x2b5c3c3812a851f 0x20b437e87d10633 0xc7c0df84ef105e 0x19fc4de89c51296))) (q (q (w 0x66425c80d5067e 0x29cc0408b7a8637 0xecc4b98be50a46 0x1dec3e588270d56) (w 0x206472883d11be 0x2e6435a818d11dd 0x2f920c6c4890cc2 0x1aac1d98a730a46)) (q (w 0xb242968586875b 0x18643b586b9075f 0x16fc11882f28853 0x33542f0842885e7) (w 0x12e40c684e909de 0x239441e88df0332 0x33b42e18d18831b 0xb04026821f04ce)))) (q (q (q (w 0x1f041d9812b160a 0x20bc41587830dfa 0xbcc4778619031a 0x2044e2831b03ae) (w 0x36c1d88095012e 0xcfc33f830b1512 0x14c34a84b901aa 0x20f446f819906c2)) (q (w 0x29ba040c8b90c66 0x6365768a73075e 0x27941b6828f0101 0x4240ac408186da) (w 0x33542f0818d0c7e 0xa2c12384e909de 0x1fa43e88ad70256 0x1df43bf87810e3e))) (q (q (w 0xb540f381d9020a 0x2f842278199067e 0x42633f84b901aa 0x153c59b83d7119d) (w 0x1adc468861d0c2a 0x198433c8b990d6a 0x566244848708ca 0x148c0a18a6d1601)) (q (w 0x17842fc818d17d2 0x13bc5ff8cd5119e 0x66419f815909d2 0x2f84227869501b2) (w 0x56633f84b901aa 0x7662df823104c1 0x10a44d083d312d1 0x119464a8ac1085e))))) (q (q (q (q (w 0x18240ec855b0cf2 0xba44ec8ab30bc2 0x56406d859f00e6 0x6fc0eb83170212) (w 0x2040de8695067e 0x6641b080530616 0x19fc25c80d5089e 0xffc1e9886082b3)) (q (w 0x20e44298a9108b6 0x1e5c3be83b305aa 0xf445487210e3e 0x27140ac42478086) (w 0x116429f4159937a 0xa3e1d6828b89de 0x5643bd87cb12e6 0x113c0cc84b9067e))) (q (q (w 0x2f94291869c82b3 0x1f3435583b315ae 0x1eec3da87830dfa 0x19fc0ac80031806) (w 0x66425c80d5067e 0x354c2cf4159889e 0x2c92179c30b012e 0x12e4604867f0eae)) (q (w 0x147c22443af8332 0x2fa40a18b0108e2 0x35433f8be1119e 0xfdc13343ff8972) (w 0x2ffc66a85f907fe 0xc5c1d784e909de 0x41c026831b03ae 0xf0460482c105aa)))) (q (q (q (w 0x1aac1d98ad70256 0x1e0c37e89c50fa2 0x5644178827105a 0xcfc025824705e6) (w 0x20406c84b901aa 0x6641b080530d2a 0x104c365415980ba 0x13a45478cd50a3e)) (q (w 0x26f433f894b063e 0x286c4f08bfe848f 0x25aa179c69501b2 0x7642f08a4714ae) (w 0x167c03982e9053a 0xbcc51e86d301b6 0x75c593829d8d2a 0xc5451d8247075f))) (q (q (w 0x1b4c25c80d5067e 0x14c1b6808105e6 0x2b2c37b424786c2 0x35419f867f063e) (w 0x152459b86b687ef 0x1d7c4e4856d0cbe 0x13bc66a85e107ee 0xb141248ae109d2)) (q (w 0x66419f83b30cfe 0xa74146835c87ef 0x1d7c36589c90286 0x1f4274831f19aa) (w 0x2554433867f1642 0x1dec1798a3d12fe 0x1c740958ad70f96 0xc2c25c833f01aa)))))) (q (q (q (q (q (w 0x14c34a86d311a6 0x1d021ffc19906c2 0x2a3c35a85230e32 0x1d8c18f866305fa) (w 0x19fc1fb83ff0f76 0x1b4c4bf895510ce 0xd8402982f3147a 0x4ac56b877b0766)) (q (w 0x25cc19f80d50e3a 0xfde0cc84b90f96 0xd343658b4b0d3d 0x25d44ec896b09d2) (w 0xcd437d859f1642 0x7a414e87df01b6 0xc2c1fb81d7164e 0x2554433867f062a))) (q (q (w 0xbcc51e86d312fe 0x1f2c1b080530d2a 0x41c3bd83b30582 0xcfc06a871d15ae) (w 0xb7214ec1990972 0x91c14e43f79376 0x2c7a14ec08106da 0xa74123877b0e3a)) (q (w 0x66425c80d5067e 0x33541248b2e848f 0xc7c274866700fa 0x12e406a867f1296) (w 0xc541d78a3b138a 0x28f4369895510ce 0x2b5c0958a3b05e6 0x1e0c3b186fd0766)))) (q (q (q (w 0x564123882f104e 0x12e406a833f0102 0x1740cc836100a6 0xb24317407d86da) (w 0x10bc512845b0b5a 0x198434488a50a46 0x22c430c8b990d72 0x6fc08488970bb6)) (q (w 0x6641b08053067e 0x22cc45088a7106a 0x3544e28be1137a 0x2292040c67f0972) (w 0x1df438f812b00ae 0xcfc04082d90766 0x22cc0cc84b901aa 0xb6414740818da6))) (q (q (w 0x1dec3e583b312e6 0x20d425c833f0102 0x1b4c45988a1114e 0x33b445740818332) (w 0x22c410f85c30c32 0xb042ed8b0504ce 0xb5444b812b009a 0xb6418d81d70766)) (q (w 0x1bf43e083b305aa 0x20bc413882b0f06 0x228436988b30102 0xcfc1b7807d106a) (w 0x1740cc84b901aa 0x2bb42f0872e80fb 0x2ea433186670d4a 0x252c18f84e909de))))) (q (q (q (q (w 0x19fc4e28be1137a 0x7a40f38b348103 0x12e406a867f195e 0x2ea424688e28213) (w 0x2a41d8827b0b92 0x9a404081091172 0x2394379830b06ae 0x12e406a833f0cfe)) (q (w 0xd840298695138a 0x9a43978a248103 0x2bb41ab8bf90bc2 0xbdc33186670d4a) (w 0x252c18f84e909de 0x27145f089bd0d2a 0x50c1d441598cfe 0x6f41858b2d06b2))) (q (q (w 0x2040dfc69501b2 0x14c1bc837d06fe 0x31dc5e6408186c2 0x19e437e85dd15ae) (w 0x122429f84650faa 0xcca0f3c1990972 0x13a435285d718ee 0x19fc185835703ce)) (q (w 0x271434a80d5067e 0x91e30a872e83cf 0xd5c3d085e104d2 0x198c333892f0d4a) (w 0xc7c27484ef05ee 0x2f844de86951296 0x79a124c67f138a 0xf04040845d037e)))) (q (q (q (w 0xde402584b9138a 0x1741b0805300fa 0x2040df883c8103 0x1f41bc836100a6) (w 0x99c27282f08103 0x1ff40a383f300c6 0x5ec05d80950bfa 0x225c2ed80db066a)) (q (w 0xcfc0ac81d70212 0x20d44e284b901aa 0xd6453f8b39114e 0xd8402986950616) (w 0x5665798ad68213 0x13a43588d350d49 0x1fa43e6853f0a7a 0x11740ac87210e3e))) (q (q (w 0xc2c1ac8a930212 0x27141e080811132 0x12e406a833f0096 0x6641b080530d2a) (w 0xdf41bf837900ba 0x1f41d2836d06de 0x16c42d989dc8103 0x2b5c0838b468213)) (q (w 0x35419f80810e3a 0xde402e836100a6 0x6fc4f2408180fa 0xdbc1b68081047e) (w 0x1f41bc836100a6 0x2b5c371812a8103 0x79e12387a082b3 0x14a11fc4f1047d))))))) (q (q (q (q (q (q (w 0x41c1bc8361168e 0x20441786fd15ae 0x1f402e80d5067e 0x183c28f81d080bb) (w 0x11943308ab30d6e 0x19fc4a5848903ae 0x37c4b2407d938a 0x17e430781431696)) (q (w 0x1f427486a517fe 0x271406c80d5067e 0x14c34a859f00e6 0xdbc456885f06c2) (w 0xf2a03ec36d11d6 0x18646768997040a 0xcdc10f82311332 0x4941608cc7020e))) (q (q (w 0x310a040c6330766 0x13a44a540df8a02 0x2acc66a81d703a3 0x61c06f860f0bf2) (w 0x1e0c37e87c10102 0x1cc03e882f1056 0xcfc42f830b0b3e 0x364025888b01aa)) (q (w 0x22b41b080530d2a 0x1741b688eb06de 0x91e4e8842080fb 0xa3e2fc8275052d) (w 0x277c55980770841 0x1a540de885f0c1e 0x222c252807c852f 0x256a03ec05d0096)))) (q (q (q (w 0x198c17d86b50c3a 0x2b9a14ec31f1596 0x1bec27a8bfd0cc2 0xf5c537829d0ec2) (w 0x265c46685b30926 0x75c108801d0406 0x277c14b85c90842 0x61c0c480df0c1e)) (q (w 0x167c04b80730102 0x21744a6867f0616 0x6f406a833f10be 0x1294456869501b2) (w 0x1dec3f2871d104e 0xd84475805300fa 0x174445836f06da 0x6fc475407d8096))) (q (q (w 0x14c1b7836d115a 0x17403e837906f6 0x258a02ec05d1716 0xdb4474407d8aee) (w 0xc7403e408180ba 0x262c082877d0e7a 0x32bc4b1407d85aa 0x12c444898b00fa)) (q (w 0xa344be407d80ba 0x50c06f835d014e 0x213c35285f9109a 0x1cc03e88cb05d2) (w 0x6fc53f8a89145e 0x1a5406c805d0616 0x1cc0dc407d8102 0x29e0a1885102c2))))) (q (q (q (q (w 0x14a03ec07d07b5 0x1f41bc837b037e 0xdbc455407d8102 0x174690805d00fa) (w 0x1f631986e080bb 0x12c449408180ba 0x13a44a5871c8313 0x2b44b6815f19d2)) (q (w 0xa6413a86310c96 0x3542e085ff035e 0x2b603984b9067e 0x1d64501861f0d6d) (w 0xf64112892f063e 0x26942d5849307ae 0x12e406a8585015a 0x1bbc1b0805312b2))) (q (q (w 0x2b619f886b1306 0x2e4617843d02c1 0xa641a7867908ea 0x29242a78a5f035e) (w 0x254039830b0bfe 0x26bc2de83910726 0x4ac4f18ac0852f 0x19a4497804f07b2)) (q (w 0xa5c608429d81aa 0x25405689ab0486 0x26bc53383930722 0x2a3a056c36100a6) (w 0x1c6c2138a030c3e 0x13c644812b1066 0xcfc331892f003a 0x90e43589590332)))) (q (q (q (w 0x65c480010215 0x31c674812b009e 0xc7c3b087230df6 0x66425c80d50486) (w 0x21ac4c186ef0e2a 0x2d7c38d4243867e 0x25b43258ce90c26 0x32143438833086e)) (q (w 0x90c4d58a4914be 0x3542ae85c10bfe 0x90e1b08053135e 0x152414bc46905dd) (w 0x13bc5d48719044a 0x1c8c3e880c715c2 0xc7c3ac87611406 0x2b412189a5053a))) (q (q (w 0x3545338cb90582 0x1bbc4ac81990972 0xcfc43589830de6 0x4ac14e86e2815b) (w 0x1f4418f84ef018e 0x26f44e2894b0e3e 0x2b43bd877d0f02 0x12e406a8a670dde)) (q (w 0x260c43589590332 0x2adc65c40ad867e 0x2b4121c2d3171e 0x2b619f80d50972) (w 0x19d426e881b12e1 0xd401580310cda 0x1704395857d102e 0x111c4d282450162)))))) (q (q (q (q (q (w 0x1bbc05681d703d2 0x26bc4c1886b12b2 0x90c1b08053037a 0xae19f80d50972) (w 0x1eb441684ef1819 0x198c14e8a8f1452 0x71443740318972 0x1ae4056cbe10a72)) (q (w 0x280c37d87d10d6e 0xc418f87590ec2 0x35453389a50272 0x21ac4ac81990972) (w 0x562018c33f1306 0x13bc37e89c50fa2 0x28a44178827105a 0x35419f8663151e))) (q (q (w 0x2b209cc1990972 0x1f4435b86b919d2 0x1d8450187230df6 0x157409c831f0eb2) (w 0x12e406a8a670062 0x260c43589590332 0x2a3c18f4031867e 0x1de43bd8a03137a)) (q (w 0xcfc5338031015b 0x19b42cf403181aa 0x9142e089d90afa 0xc40eb81e9134a) (w 0xac0b2852305c6 0x90c1b08053135e 0xae19f80d50972 0x1df438f8ce912d9)))) (q (q (q (w 0x35401582c51972 0x42a015c36d067e 0x1c7c18f80c705fa 0x32e43bd877d137a) (w 0x1c1c38a875105ba 0x260c43580d50dde 0x45c40b4031867e 0x2545468a510406)) (q (w 0x6f42cf83b11066 0x209c1ec8d42822f 0x19a45478139125e 0x10443ab41398972) (w 0x1d8439186fb0fa2 0xb743a98139063e 0xc429180ad1972 0x21ac4c184b901aa))) (q (q (w 0x1e1a018c33f12b2 0x1f44063812b085e 0x209c41686fd138a 0x198c33486b5105e) (w 0x66425c80d5067e 0x31c3898b20815b 0x1c8c37d87d10d6a 0xc7c3ac87611406)) (q (w 0x35465c82a3015a 0x256443589830972 0xc6203fc07f067e 0x1c7c3e8831f09de) (w 0x1e044de89c51296 0xc403f877b0efa 0x352c04b88170162 0x256425c80d5022e))))) (q (q (q (q (w 0xd8402981bd10d6 0xcfc4d785c50332 0x25b413c89a48063 0x1344b885e10256) (w 0x174403989d91356 0xc2c08b81d91512 0x2a3441982eb01aa 0xc40eb85550946)) (q (w 0x12e4025802b11aa 0xdb419f89af10da 0x6641b080530946 0x155453380810312) (w 0xa5c085402b80ba 0x13bc5d482250a92 0x4ac027800115c2 0x1bec3e880c719d2))) (q (q (w 0xc7c3ac87610e46 0x66425c80d5067e 0x35142bd40018de6 0x3224095866d0e3a) (w 0x91400e804f0b82 0x19a414e892f134a 0x26bc435895901aa 0xc7c51880008063)) (q (w 0x3545e987150062 0x260c43589590972 0xde40cc836100a6 0x619f837d06fe) (w 0x2b041e6857b1821 0xc7c12a86690b4a 0x26f44e286f90c0a 0x1c74390866d1066)))) (q (q (q (w 0x25c5c780550b3e 0x12e406a8a670002 0xcfc1b08053135e 0xd641f189d68003) (w 0x17042be866d1912 0x75c0f489a5048a 0x2cb418589af0002 0x61bc836100a6)) (q (w 0x18c430284630c95 0xccc64482311066 0xbac08b83b11a96 0x2cb400088d50b8a) (w 0xac1bc83a50616 0x21b41b685550946 0x6241b08053135e 0x1744ce805d0102))) (q (q (w 0x2da2000c05d1326 0x14fc35a804f08b2 0x209c29085230256 0x252c514871d0f96) (w 0xbec33184b901aa 0xa743b6402b85fa 0x13c45ff83751276 0x2124496802b09d2)) (q (w 0x1a541a288dd0972 0x277c00e8c0a8057 0x1cc3b680df125e 0x227c1ba80d9037a) (w 0x25c01581870326 0x23744258849125a 0x63a018c695068a 0x13c4015894b0e3a)))))))) (q (q (q (q (q (q (q (w 0xc42cf889f0326 0x237425c80d51096 0xb82015c30b0d2a 0xdd449d876f0b66) (w 0x13a427884ef17fe 0xc646e892d1266 0x29042a783d71275 0x187430a8523127a)) (q (w 0x19e435a86b71732 0x122424384650cc2 0x27245c78be10062 0x1d7c50187230df6) (w 0xac18f87590ec2 0x24cc1a286950616 0xae33f84b901aa 0x2e3c5228b5b1261))) (q (q (w 0x1e645ed8bf716e6 0x1d643b08a030e46 0xac48982f9063e 0x24e433f84b901aa) (w 0x1a8a015c04b10fa 0x4040b0404f8e76 0x9ec142800d00da 0xd641ae839104d2)) (q (w 0x181c5bf8143028a 0x1784203893b172e 0x28ec4a584e919aa 0xc54333804f0e9a) (w 0x24e433f84b901aa 0xb3413f804b10fa 0x449b830b0d2a 0x1ad40cd86b6809f)))) (q (q (q (w 0x1d7c37c86a280bb 0x244c027831f00db 0xdcc1b382cd113e 0x24dc33f80d50056) (w 0xae000804b10fa 0x401586d3127d 0x184c5c8893c8057 0x24ba027c6b51732)) (q (w 0x2ffc3b6893b07b2 0x212449688dd06ea 0x1fe17c89130d2a 0x2e5c3038d4716fd) (w 0x8c45f640818d2a 0x33fc58a893d024e 0x9fc040893b07b2 0x178404a809700fe))) (q (q (w 0x227c66a8a890152 0x252c5d88ac109d2 0x209c37e89c51476 0x1a541d8804f105e) (w 0x198c33482f91226 0x2124496831f05ee 0x19fc25c80d51096 0x22fc025887d1272)) (q (w 0x14fc0cb848c80ff 0x187430a8b3f1262 0x198435b86b50a46 0x212449689330912) (w 0x24c2056c4b917c2 0x9fc040893b03d6 0x2a41d8877306ea 0x1a944898ba90616))))) (q (q (q (q (w 0x1a1c330868d0d12 0x12e44968933009e 0x13c444f84e91406 0x280c37d87d1015a) (w 0x35403f87590ec2 0x12c43e89390cfe 0x24dc0158d13117e 0x27ac498402b8002)) (q (w 0x33e2056c72300ff 0xc540288ce303ee 0x2b41ba40c790fa 0x111c35a876d105a) (w 0x24b42448c670cc2 0x19fc25c80d51092 0x8ec50840ad83c6 0x197c35485230e22))) (q (q (w 0x1fa45cc86b9171e 0x1edc3f18a030dfa 0x18642d787b10f76 0x144c2808b7e81bf) (w 0x1c0c5428453022f 0x121c05683cd068a 0x208c49e861901be 0x78c49d88dd0c12)) (q (w 0x354424893303d2 0x13a056c1d70972 0x37e25c84890cc2 0x1c0c49d81e11381) (w 0x212449689330b92 0x4e601183cd03ae 0x1d3c37884590f49 0xa040ee86190c82)))) (q (q (q (w 0x153c46e893d0506 0x24cc2e1857f17fe 0x1fa40eb8849125a 0x7840f686f482b3) (w 0x33542f081591276 0x2124496814b022e 0x56634a83451272 0x62629f845b1261)) (q (w 0x5640c7c89f0326 0x20b441587d10272 0x19941e6802301be 0x12242438c670cc2) (w 0x19fc25c80d517c2 0x24e406380ad117e 0x239a011c04b10fa 0x1dc40940df8b86))) (q (q (w 0x7b446e8ab313be 0x140408b80df1276 0x4e634a81d70a26 0xd7404082b706b1) (w 0x2dfc0a1869517fe 0x15fa040c5f50c0e 0x204c040867502ce 0x181c5bf8143028a)) (q (w 0x1a542e185f517fe 0x10d40cb806e8103 0x12e422c83d70a7e 0x1be3da87cd0f6e) (w 0x1e9434485490f7d 0x1c1403784cf08d2 0x1dbc3b98b7f0dd2 0xdd406c85f90eda)))))) (q (q (q (q (q (w 0x7840f781ed11ba 0x33542f080811276 0x21f40a580a90272 0x212449689330096) (w 0xc5c49c81d70cfe 0x1be37d8695068a 0x17c34486e50dfd 0x117422d813980ba)) (q (w 0x4ac29f89b5003e 0x1bc44f819309da 0x1ed450186fd0f9a 0x24cc01187b10f76) (w 0x12e406a8849125a 0x24e406380ad117e 0x33f2011c04b10fa 0x2b3c498406f8b86))) (q (q (w 0xf34037893b02b3 0x75c25c80d5090e 0x13a0b3c8dd117e 0xd9c0b387b11406) (w 0x22fc01189130d1a 0x12c063887d015a 0x2ac17a40239272 0x2b7c5758abb055e)) (q (w 0x2e5c645869516fe 0x24ec46e8bff0c12 0x75c11c81e903c6 0x152430a8290815b) (w 0x1ba437684690d12 0x7b41ba876d0ede 0x20449d81e103de 0x24cc1a28cd50152)))) (q (q (q (w 0x75c33f8849125a 0x13ac27784e9062e 0x24e401184f1113e 0x170c304891482cf) (w 0x58c0b981608337 0x9f400a800d0202 0x1e45758abb055e 0x1a94349869116fe)) (q (w 0x158c4fb400d9096 0x24c2080c67f0602 0x1e9c23c856b0b62 0x24cc2b38101188e) (w 0x19fc25c8849125a 0x209c51d84eb09de 0x1a340f081ef009e 0x13c41389c5117e))) (q (q (w 0xd9c46e819b1276 0x22fc0b389130d1a 0x13a4278889f015a 0x24dc43e83170046) (w 0x12c063802b03ae 0x8e00089390c66 0x344a015c07f113d 0x1aba011c0010046)) (q (w 0x3544a5873b037e 0x2e84093404f90fa 0x1c5437d8c670216 0xe0c18f86ef0ec2) (w 0x13c48982f917ee 0x1c741bc88491266 0x21f406a894b104e 0x2e3c01589370cfe))))) (q (q (q (q (w 0x12e4063894b0e3a 0x24dc43e80d51272 0x45c04086a48057 0x2a44098ac50416) (w 0x13e2e18695190a 0x8140cd80df022d 0x13c489836711ba 0x8c46b5893c80ff)) (q (w 0x24bc3b6833306ea 0x1d8c4e4831f05ee 0x740ac87bb0f6e 0x1a5464280a91026) (w 0x354424892d068a 0x21f403f893b0296 0x562040c0c70cfe 0xbe418f87610df6))) (q (q (w 0x1fc49d80811226 0x19fc43e837901aa 0xac45f818f018e 0x35425c894b0f96) (w 0x24e4063893710fa 0xae00080230096 0x181c5bf81431635 0x2e5c1bc869519aa)) (q (w 0x1bbc06888128103 0x2e3c092821103fa 0x1d843048723001a 0xe0c0c3831f11ba) (w 0x2b7c17c83670702 0x24cc18a80811226 0x21f425c80d51092 0x227c27480230cfe)))) (q (q (q (w 0x24e4063802b09e2 0x20600089370096 0x24bc38686150f41 0x25e2068c31f0cc6) (w 0xc457b82cd0e6a 0xaa4068875f1392 0x178439d8803104e 0xd1434a8cd50492)) (q (w 0x354424892d1266 0x13bc27483790cfe 0x124c1ec80c709d6 0x21f449c84b90b66) (w 0x2e3c52040318096 0xbbc39186fb0a92 0xe0c18f87590ec2 0x244c34682f90702))) (q (q (w 0x16cc24984790062 0x35449980811276 0x31c33f887d0972 0x13ac27780230096) (w 0x449b89390056 0x6fc1d8827a8063 0xc7c17b83570bae 0x27245dd40818d2a)) (q (w 0x33542f080810ebe 0x19fc43e80d50152 0x2ae405986ba8103 0x1a4c10183351026) (w 0x2af4352800d0ce2 0x3442f08bba81a3 0xc7c46e875f1392 0x20448982f906ce))))))) (q (q (q (q (q (q (w 0xc445f807f1276 0x19fc43e80d5062a 0x227c274802306f2 0x24e4063802b09e2) (w 0xae00089370096 0xc62a780bd1465 0xae000802b1a25 0x91a040c60d16fd)) (q (w 0x24ec46e8117037a 0x212c0f481e3015a 0x7b40df88dc817b 0x2f445f804f1276) (w 0x1a543198379190a 0x24e45a88930809f 0x136a05ec89f126e 0x1bc2218b39087a))) (q (q (w 0x170c34a837311ba 0x1f2c0c4406f81be 0xdcc037851c81a3 0x22fc34a81d706f2) (w 0x1cbc152826a80df 0x1ba43a387a10c2a 0xb94330866507ae 0x2f84244848718ce)) (q (w 0x19fc25c80d5138a 0x7b406889bd062e 0x1bc49d81e103de 0x227c0c984f1017a) (w 0x24b44998345009e 0x21f449b84b91092 0x2bea027c939018e 0x121c3db89310f2e)))) (q (q (q (w 0x13a408b8703079a 0x24dc25c80d5015a 0x24f42d7863310fa 0x78c46e86091046) (w 0x114c0f4893b03ae 0x1fe1bc807e80df 0x15841a484d51745 0x1b9c23482ef0abe)) (q (w 0x3440cb870905b6 0x1ec43db89c50fd2 0x2124496893302b2 0x1a3433f84b901aa) (w 0x7841c1838105f2 0x79a056c1ed03de 0x271408086e9188e 0x2f60f781e10d1a))) (q (q (w 0x15944ee809b1745 0x4ac54c8ac10d3e 0x78425c80d5024a 0x346401871d03de) (w 0x65c2978aed0d65 0xbbc1188a3681bf 0x41c54c87b10672 0x209c06f812501a2)) (q (w 0x212449689330e3a 0x22fc33f84b901aa 0x13ac27781ef03c2 0x3441a380bc81a3) (w 0x13bc275800d0bc2 0x7b446e80ad09d2 0x24cc18a807f1276 0x24dc25c8849125a))))) (q (q (q (q (w 0x1a340eb837910fa 0xe0c03788bf05f2 0x114c48980c70702 0x12c0008939009e) (w 0x4689802b0046 0x2f84633835e801b 0x8e33f84b901aa 0x6000800d1281)) (q (w 0x1d5c1d38aed09bd 0x1f2c40188271516 0x16cc33d847d0ef6 0x12c60b8878801b) (w 0xdc4439402b8002 0x83c0ff887713aa 0x443c8a270096 0x17a4006404f8096))) (q (q (w 0x13c4468883149e 0x12c445883110fe 0x2752006c02b018a 0xf3c539404f9472) (w 0x1aac24382d900df 0x280c3c189c50766 0x1f743e487d50f96 0x253c29085231106)) (q (w 0x21d40278873032a 0x221401580c5001a 0x222c43c883110fe 0x222c06580010096) (w 0xcc40a400d8096 0xc8c19080b3038e 0xde418189fb0666 0x2cdc1f88a7080ff)))) (q (q (q (w 0x1e842ef878d12ba 0x187430c86151752 0x13bc22d83d319a6 0x220c2d982d509d6) (w 0x3144ea8ca1111a 0x20c443f88850056 0x1fc00684f110e6 0x12c00088791116)) (q (w 0x13e0278c408057 0x13c43a80cb0055 0x1fc00684f110e6 0x12c445800110f2) (w 0x343698890801b 0x20a4441400d8096 0x222c4ea86d31122 0x19e43508ade8057))) (q (q (w 0x12cc11b85990e8a 0x147c4fd83370576 0x253c00a80b30172 0xac0da887301fa) (w 0x1fc44583210066 0x21e41818239182e 0x222c065804b0002 0x279c2bf407f8096)) (q (w 0xf3444682090b86 0x1f2c4e2848715a6 0x65427884b714c2 0x13c44888731106) (w 0x31403f887503ee 0x21e4445800d182e 0x23fa006c0010096 0x2982027c90d1586)))))) (q (q (q (q (q (w 0x332447f8cc5176e 0x664025807f921a 0x341a18239120e 0x200a056c0010da6) (w 0x16cc5b68ba30442 0x2f0c19d8909020e 0xd5c0a1826918ee 0xc2c2f085d706b2)) (q (w 0x14c34a81bf19aa 0xde41bd837f06fa 0x13a427784eb009e 0x1b4c664890d015a) (w 0x12e448088fb1082 0xd0c11c8001120e 0x1b4c03f40ad801a 0x12c056889b09e2))) (q (q (w 0x8e400089070332 0x104a03fc00d0686 0xb641d640ad8a02 0xc4c25f40bd8766) (w 0x2e042a88ac51022 0x1a545e186a50a26 0x1aac1678cba8197 0x23fa068c1990766)) (q (w 0x37e0cc84b90fba 0x298c48485b108f9 0x18241028b0c8203 0x236447f810107d6) (w 0x1e0c1d982c1059e 0x12e406f87d50f96 0x40648680510332 0x170c05480ad0195)))) (q (q (q (w 0x45e102819a8197 0x243445d80cb11da 0x36461341598a3e 0x2b634a8cd5015a) (w 0x28944138a3b17c5 0xecc35580bd05b2 0x1e540e7805c82cf 0x59c3bc877d1406)) (q (w 0x236405680530d1a 0x24242d883d3136e 0x147c291815914c6 0x23ec420845b108e) (w 0x1440cc84b91202 0x13ac27784e9121a 0x1fc45d86d30202 0x23fc0008907001a))) (q (q (w 0x1dc448440ad8002 0x193c32f84990d72 0x236402e8523022e 0x1aac16782d914e6) (w 0x280c3c18a3b0766 0x2b43e487d50f96 0x40427484ef09d6 0x66448088fb1082)) (q (w 0x22ec369890d00a2 0x4483800d00fe 0x37e27880de815b 0x4062e186090ee9) (w 0x2f841eb866100b9 0x40453189091762 0x255c24382d9079a 0x280c3c189c50766))))) (q (q (q (q (w 0x37c3e487d50f96 0x2b444d80cf09e2 0x66425c88fb1082 0x22ec369890d00a2) (w 0x4483800d00fe 0x23644db8908815b 0x32e47f81bf0196 0x108c66a8d371211)) (q (w 0x226c0a38aa902de 0x2a4c47f845b0196 0x2af41ac817b0176 0x1a541ab83350762) (w 0xde41bd80530616 0x34369890d015a 0x403f88bb120e 0x1c1c3448c3e80ff))) (q (q (w 0x117c3d587a90fa6 0x32e2da847c815b 0x1a2c1bb87730f49 0x2bf2080c68d0d12) (w 0x17405641478c9e 0x31460b417387f6 0x304c1de81728313 0x113c0958487028e)) (q (w 0x6240b9c4b91832 0x63e25c853f12e6 0x63c04e81890255 0x1c7c3e887570a7e) (w 0x1df43c08a03138a 0x12e41d987790ef6 0x1c7c0b9409d8332 0x1dec3be8a03138a)))) (q (q (q (w 0x12e429f89730ef2 0x66e2cc8d66831f 0x2e420d89670e8a 0x52c07e80150166) (w 0xb141ad876f06ee 0x19ec0b341c5868a 0x234c467828b0c76 0x22e446086d3041e)) (q (w 0x14fc28f818f038a 0x12e460489730a76 0x289c01981890332 0x1bc1fb4167982e) (w 0x14840e282a313ba 0x8451486b50a3e 0x4ac2438147077a 0x280c37e89c5089e))) (q (q (w 0x59c3e487d50f96 0xcc0c481990972 0x31da037cc17144e 0x106c1ae87450bba) (w 0x302c05980b50172 0xcc0378a391372 0x1a5460b8a2701b6 0x51a037c09d060a)) (q (w 0x28a43e58147938a 0x219a0b3c5230eae 0x321c369883905aa 0x31a409541c5907a) (w 0x28404d8b02839f 0x6240b381c500de 0x1be0cc84b9013a 0x30dc04dc65504d9))))))))) (q (q (q (q (q (q (q (w 0xa2c30a805d000a 0x148c290844d0c3a 0x27634686b51452 0x81c10083090fdd) (w 0x28651c83290646 0x1e043e88189031d 0x12e43468a290a46 0x76607088b2838b)) (q (w 0x27141538c130c3d 0x1c6c38e87651406 0x4ec3748ad705fe 0x113434684b90216) (w 0x77638a85230a42 0x7864f286d31809 0x289c01980b101fa 0xf540ee41e7982e))) (q (q (w 0x121c60983bd015a 0x1c6c38e8a03138a 0x1ca40f3810b15ae 0xb5448b835b0e2a) (w 0x14842268bf1058a 0x12e43468a290a46 0x6640e283650766 0x14fc037818900a6)) (q (w 0x316a056c4b90332 0x28e45138c7f0066 0x34a45ba41dd8142 0x2b2050c0a1114a) (w 0x1bc029836503ba 0x71c33d87f6815b 0xcdc01980b118ce 0x305c51381b70216)))) (q (q (q (w 0x17a085c1070606 0x8416a8aed079e 0x1c540854021877a 0x1ad409282a30dde) (w 0x1f2c50186fd138a 0x62405687c90faa 0x1a345148523089a 0x6640e283b30972)) (q (w 0xea056c06f00a6 0x305c52d8b6f01e6 0xd94056883d106a 0xeca01dc06f00a6) (w 0x1be16c845d1396 0x1c7c3e886230255 0x2a2a056c77d0f02 0x6240568a95039e))) (q (q (w 0xee0cc84b90076 0x23c414689bf0d95 0x1fa085c695047e 0x3844e341b78312) (w 0x34b20e2c8971172 0x87c0e3824d0b66 0x1cf40928107066e 0xb541d9877d0e3e)) (q (w 0x7740198c5d038a 0x7161828c17144e 0x73e07080f30fe1 0x13c40cc84b90389) (w 0x3cc00d41c580a6 0x6f41938c5903cf 0x71411f88f10216 0x1a5418286d30d4a))))) (q (q (q (q (w 0x2fc2085c4e900a6 0x3cc1dd41c583ba 0x7120f5c8a101c2 0x7160cc83b305aa) (w 0x290400180050135 0x2fdc60c861515da 0x1c7c2278bdb0d6a 0x1df43b28a03138a)) (q (w 0x12e40e287790ef6 0x6d2001c68d0332 0x12c09f804b03c2 0x42c00181dd068a) (w 0x13bc27884e9036e 0x3403f803b09d6 0x2312001c04b0002 0x4ac5c780570142))) (q (q (w 0xecc3be871f0312 0x13c40cc84b905b2 0xb4c38f8154800b 0x79a04dc199171e) (w 0x28e411f86d301c2 0x305c062809b0a8a 0x12c01d8003000a 0x3425c807f0002)) (q (w 0xcc0e48c0a8007 0x305c05a8a2701b6 0xc1434a83571a56 0xde41bd8053000b) (w 0xe03f80030077 0x66425c8167031d 0x5a050c7810fa2 0x302c2fa8607028a)))) (q (q (q (w 0x36c01981c70432 0xc1434a8a27066e 0x51635281070217 0x201a0aac69509d2) (w 0x7ac21483370462 0x1a942f081551472 0xc1434a80a109d2 0x30643bc8a03089e)) (q (w 0x41c3c087d10516 0x3143be871f024a 0x106a0aac1990972 0x42c51c88070462) (w 0x1a942f085870c32 0x554037845d09d2 0x1df438f8125020e 0x66425c82cf0766))) (q (q (w 0x305c062869504fe 0x13a40a281248217 0xecc3be80a10e3e 0x66425c85450596) (w 0x516062869504fe 0x28e436981d90035 0x151404d814482ab 0x42c513803302aa)) (q (w 0x35e460b80c50972 0x2b605680a08217 0xc01d83710215 0x305a001c00d00fe) (w 0x22e444b8a5b039e 0x26dc462410b83ba 0x38427c8145919e 0x22920c4cc97112e)))))) (q (q (q (q (q (w 0x302c69680e1136e 0x36c0c48a390412 0xc1419080330d2a 0x5542a24189992e) (w 0x305c51380330312 0x5561a1810b1af2 0x9ec643819b12cd 0x1a541ae87450bba)) (q (w 0xaec05c80b5002a 0x2cc4fd8303066e 0x116c0b74189982e 0x6241b28052831f) (w 0x27ec1bc894f0a3e 0x5540a580fd0166 0xc60b8a270066 0x3425c807f0096))) (q (q (w 0x5562d083b28007 0x1a944cc81bb0b45 0x17ac0ab84a90d7e 0xd743a286330b66) (w 0x24820abc6951716 0x2334165815706c6 0x7fc19b89970cf6 0x30ec0e481c7039a)) (q (w 0x22b41818c17144e 0x55e001807f18c2 0x55c51c8d2916e1 0x55e001807f115a) (w 0x266c66385b30f65 0x2cc19b821f0da6 0x305c60e803301fa 0xdc418188cd0642)))) (q (q (q (w 0x23aa0c4c1910296 0x62463f819b86e2 0x23344dc819a8313 0xec0c483430606) (w 0x3403f800302ae 0x1d5c58840038096 0x1fe0798816801b 0x55e23981190959)) (q (w 0x22ea0c4ca6111fd 0x1441a1890d03ee 0x12e404d81728337 0x27143bc8a030332) (w 0x26e3be871f0ef6 0x1a72065c67b0195 0x7dc370403f807e 0x224c1d0834311aa))) (q (q (w 0x23cc5d389a482e7 0x92c38e82cb0196 0x6644b6805b0252 0x87c19a81070972) (w 0x24a418283790666 0x2f3c190412986f6 0x13c409441b5860a 0xc1419981b5116a)) (q (w 0x4a61bc837b1252 0x32c062871d1591 0x12e45d389a50646 0x1ee404d40cb860a) (w 0x32c47982cb020a 0x25cc3ab853f12da 0x5cc09484b90332 0x243c182804b1126))))) (q (q (q (q (w 0xe8423b80010006 0x2c401f409b8d4e 0x31440b816715ae 0xc8c479803303f6) (w 0xb4c16582c50642 0x1f543c186fd0766 0x12e40cc89830136 0x12c44981730252)) (q (w 0x4001890f060a 0x26e35383a108ee 0x23cc165841d02a9 0xcc0628817037a) (w 0x6d45b783210646 0xc1404d84f1116a 0x5cc09484b90332 0x4487804b1126))) (q (q (w 0x1a9c1d084770006 0xcc0fd85f08137 0x2c6190832316de 0x2dbc1838bf5102d) (w 0x21b41b188f30162 0x26c0298365116a 0x11dc0018001121e 0xc8a04dc6a70742)) (q (w 0x22d2058c3210c56 0x23cc61480cb86e2 0x2354000890f190e 0xe8423b80030136) (w 0x2d64029409b8d4e 0xc000890f0136 0xc0c35383a108ee 0x11dc0018001121e)))) (q (q (q (w 0x21e204dc6a70742 0x186450c41298336 0x298422d8a590f9e 0x7dc46a417391fe) (w 0x22d20cdc8930686 0xca451c807f80fe 0x26a0dbc8b518b2 0x232409541bb975e)) (q (w 0xa2c05e882f0dfa 0x1bc05086ab14c2 0x121a0e2c1990972 0x271435a812b0042) (w 0x1f543e58a030dfa 0x28a429081c50f92 0x1aac38386ff0766 0x12e40cc806f0142))) (q (q (w 0x66414183b28043 0x12e40cc80ac8143 0x33c65788fe815b 0x6fc369889b121a) (w 0xde41bd88f711b2 0x33542748172838b 0xdc444d81431786 0x79448486d3121a)) (q (w 0x6641ac81c50596 0xc2c34a83790972 0x226a0b9c37b11ee 0x23640f981bf02de) (w 0xd6405d8811003a 0x2af418583350d2a 0x22ec369890d08b6 0x2ea43e88a60803b))))))) (q (q (q (q (q (q (w 0x9ec32185c91016 0x1cc400e827f059e 0x2f4c379845b0b5a 0x5ec04a809711fe) (w 0x210c420835906ae 0x21e40cc890111f6 0xec434a837f06fa 0x242c30c8335157a)) (q (w 0xc2c1bc83330462 0x1b4c486837b11ee 0x7643c81731176 0x26c00e86d3009d) (w 0x4487804b10f2 0x6ec35383a108ee 0x1f2c0a38020809f 0x33c27880df02ce))) (q (q (w 0x66448088fb1082 0x140405340bb8972 0xb040b2828f1702 0x243c1d083b301a2) (w 0x21e40cc89011082 0x29e1a2889b0252 0x29c3c087d10311 0x12e40cc81d700de)) (q (w 0x2ec44d869501b2 0x7402786d3121a 0x26c02588790252 0x11dc00081bb121e) (w 0x2e02053c6a70742 0x13a466a85f90562 0x226c34a80d9014e 0x13c369890d0176)))) (q (q (q (w 0x21e4094890f003a 0x11dc000809b0096 0x29e0dd86a70742 0x1d9c3e888270019) (w 0xbfc0e0834b0ed2 0x1c243938c570276 0x148c03780c90d56 0x12e40cc8a290a42)) (q (w 0x1f4404e400d8d1a 0x1e043b28a03138a 0x1bc00687790ef6 0x3606484b90332) (w 0x1dec3e588270179 0x45c4848007189e 0x13ac277847b0906 0x14c346800d09d2))) (q (q (w 0x31406480d3014e 0x66448088fb1082 0x1b4c48680bb0972 0x243c00e804f1176) (w 0x26c02588790252 0xe8423b800111b2 0x342003c1bb0d4e 0x6640b380ad00de)) (q (w 0x704135400d8972 0x209c30a85490e5e 0x1dbc02e87490dda 0x1aac1bb810105b2) (w 0x4e2037c1990766 0x7c1e98565152e 0x1fa45a5812b0916 0x1dfc50189c50e3e))))) (q (q (q (q (w 0x1bc3bc877b0efa 0x298c4848b810286 0x335408b85e10bf2 0x3427484eb09de) (w 0x21041a2869501b2 0x12e40cc890111f6 0x1b4c48680bb1136 0x243c00e804f1176)) (q (w 0x26c02588790252 0xe8423b800111b2 0x3600381bb0d4e 0x12e40cc81670041) (w 0x4242f188808043 0x1be5128aed13ba 0x276291884711fd 0x1fa4095801f00de))) (q (q (w 0x20b441586fd0fa2 0x1aac16c805d105e 0x240447d88410766 0x172037c68d0332) (w 0x280c38f88ff1866 0x242403787790efa 0x13a427584ef022e 0x34029868d0042)) (q (w 0x23ec42088d9000e 0x4a425c81991202 0x26c00e86d3121a 0x243c43c804f1176) (w 0xe8423b80010096 0x632003c1bb0d4e 0x240447d8841013a 0x62414589731406)))) (q (q (q (w 0x2843bc87810fa2 0x74369890d000e 0x12e4094809b121e 0x40dd88790332) (w 0xe84353804b08ee 0x24240ef86f0801b 0x14f430a81591752 0x2104006845d0c82)) (q (w 0x2ec44d890111f6 0x13a43bf87e9059e 0x2843c087d10312 0x13c369890d000e) (w 0x4a404d890f003a 0x34c06481990972 0x11dc00081bb10f2 0x361d086a70096))) (q (q (w 0x1a94484866d1409 0x17a010c5e10bd6 0x148c37288470dfe 0x17602e818d0d12) (w 0x7c02e805711fd 0x13a4010800d0256 0x1f444b9828b0312 0x1df43c08a030e3e)) (q (w 0x243400380a10ef2 0x7402788bb0da6 0x2104487809b03ae 0x12e40cc890111f6) (w 0x40dd812910f2 0xe84353804b08ee 0x19bc23a89de800f 0x1aec6b080c300f2)))))) (q (q (q (q (q (w 0xc4ce400d8282 0x1a9c1d08477000e 0x11dc0008907175e 0xe00386a70742) (w 0x13e2003c43f0071 0x17ac35f401d8412 0xf2200fc67b03ca 0x2a9c64b80b90066)) (q (w 0x1fac00140218e8a 0x1762628aa2809f 0x17e5138a351841 0x1be1df83c30b11) (w 0x122a04dc51f1661 0x163c1fa83f90ca2 0x31410f84650b16 0x190c4bd8aaf140e))) (q (q (w 0x20ac4e287c10fd2 0xc2668b99104e 0x26a04ec2d50c32 0x29ea04dc003099a) (w 0x26c35c882b0f82 0x25b41f9809d0cbe 0xe8c4d788d50c32 0x1b6c36a85850606)) (q (w 0x13c26686850b4a 0x13c001825d0006 0x3b406e83c88137 0x25ec3ad8233013b) (w 0x36c36a89ab155e 0xc0c1d084cd0d0a 0x26c00186a70143 0x29743a2409b809e)))) (q (q (q (w 0x13345f740a78d2a 0x1a1436d85c6815b 0x235205ec4cd0177 0x572061c90f067a) (w 0x30a064cb0f06a2 0x26e04d80030daa 0x13c061c25d0005 0xb3c500404f8136)) (q (w 0x17ac11588028137 0x13145f740d18136 0x37e1a188d481a7 0x31cc080cc291169) (w 0xc06f84c50d0a 0x37e00186d5009e 0xe8406f86d519e5 0x224a027c04f0006))) (q (q (w 0x205a06fc0bb099a 0x224c07680dd1942 0x37e60b800301be 0x11dc08a810312cd) (w 0x22f40de8a648207 0xc2c4bd890f0206 0x224c2668bdf00a6 0x259a06fc0df0006)) (q (w 0xcc0fd80fd0166 0x23cc0588a27182e 0x16bc00f41038616 0x24d4650807e803f) (w 0x31cc45a81b5139e 0x7c4d28b790d0a 0x47429584770206 0x40e1d08554803f))))) (q (q (q (w 0x27141bc8b0b1731 0x1c6c38e83331406 0x41c1298127043e 0xdb447981bd12ce) (w 0x12ec02d81030296 0x243c33f80d512da 0x2f7c029830b003e 0x14ac16a85af0c32)) (q (w 0x7e06f804f0006 0x305c5b780330035 0x6e4598a271942 0x23544d5801f135d) (w 0x277c34c8016803f 0x40e27d850901bf 0x4264198717185d 0x161435380a1121d))) (q (w 0x167a050c003003e 0x142440b883300c2 0x21b406481350206 0x6f445e81ab099a) (w 0xc54532855511b6 0xc1d088930142 0xa1803e 0x0)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,76775054641742657115570229),(1,1008876143438897217),(2,9372085505716045439157),(3,71636418715908711663075461),(6,37222846487515946744272974856313798803),(7,128657491853445),(11,128657491853459),(12,128657491853475),(13,1080989816797921308),(14,1031423831544315944),(15,623994323835267484770340872257),(16,9335070417629304078470),(17,31058091864822055346328412373163492962974998667270),(18,974901),(19,972865490711134341),(20,9371954912322101911670),(21,5132004281571158767451987018850328),(24,8560329707622122340521),(29,76776124462820892407767103),(31,2877899257575767162896),(34,869290396399902854),(37,1144037463540572278),(39,572022029566877753),(40,6641399885817031630873),(41,1523770),(46,15503990953),(47,138550613221529),(52,1044941228167471256),(53,65288193085858804929790084),(54,6267739970657967586607941082710041),(55,13208400242012188368963),(56,22838394147670992534588661047346903572227323732101),(62,1144052858851164273),(63,9297974253752610340892),(64,76473302901278406086074432),(68,70730573135648049870381204),(71,1080969475564830879),(72,2292184664666116057855129167724617),(73,15369412777),(74,95668115996806),(76,1062978720246833316),(77,111225344864159682825560109),(78,7785341239708695568518),(80,623994321547686567095617200152),(83,626465971087108178615198777490),(84,842266049990860913),(86,127008962781337),(87,1144013822497103998),(88,1135006623846473885),(93,1035953273722044584),(94,1035953273721651353),(95,990910679573217413),(97,6235688617483724038209),(99,58034047723711091375022133),(101,138548934615085),(104,2292184663457153335736356420722733),(105,15504023777),(108,1139548158436941981),(109,17047224455),(111,8043699253277296402579),(119,127008090267801),(127,628942759225260356822481027206),(128,138550613188636),(130,96717644530288697490612249),(132,76170960630786924215681181),(133,99508755431452),(135,118758598451347),(136,631415917855484237428001243270),(143,76775276056727937070284948),(144,38387305919409498479984711),(145,779215655408902277),(148,54407270264867203918012468),(150,53198971810228306418278551),(151,972875386315784340),(152,8412688192243150135444),(155,76473007541679302886227992),(159,8117522257819062239384),(162,4624805371641514199737618712035364),(166,12986944725439259844629),(167,14295810201),(170,1785012996066870552296478654775316),(171,14899937427),(181,786496),(182,693273020692386448246155976724),(188,1144037465621479585),(190,75565907348601459046580370),(191,1004422576154566802),(192,11946737823),(199,34155881083312061513179161),(205,1135039607449591865),(206,1582186419313723367543556622385158),(207,783714856385847430),(209,1013405584475791494),(211,66498779121444518171295876),(215,71333670855769177309012108),(218,1135009922582634653),(219,1135006623242420252),(222,102815948365981),(223,1139515171880149149),(225,71335183677961896250146981),(232,1032508789162550651258862338068),(233,1049465168356835430),(234,1031441424804159622),(237,107598678076773038303813667),(248,15369314457),(267,1026919682631073957),(270,106115422822557),(275,1008892084880941109),(279,1053962173263577112),(286,995415928466997276),(288,72543961847000059248713753),(296,128452205509045803070816264),(300,139105066270805),(302,15100879001),(305,12953542822),(310,15768827496442123310264593983873584913044992463107832351424518),(311,13134617770966043172905),(315,38387564200851425974460461),(323,954862637275086994),(325,106389641527145573804253216),(327,9335110950025614958756),(329,138551351525429),(336,841834289289466077568756686868),(341,14093884496544902397999),(342,85766739337269),(345,1130535463905878190),(346,126455314186407),(348,111225344855152483302244369),(350,76775645036654204836135110),(369,1085464828586475654),(370,2084424419136956392566599408430485459404965685234652880902),(375,124826092412252981700476978),(384,1032478869355459468289701797907),(390,17114824800),(391,118759269539972),(402,65289853518020815200002196),(408,12482682909),(425,41875550170473733930666099854587469849),(426,104466155389082),(450,193137991266184144307630505990),(452,869299743993495686),(455,106115691053190),(460,14295670941),(461,17114382489),(462,869292046204256390),(469,14295670937),(472,12550791337),(482,887298196832829572),(483,109412279795844),(484,950348591616016516),(493,12482781237),(494,1293597047091251033811835731627890179962044436),(495,1053968221517553861),(496,534854480056560543610554261638),(499,1144042962843959422),(500,125358017388685),(503,21878079559),(504,21878325319),(505,1884359),(516,8560329705974532554918),(517,139099495727144),(518,1144040759390822424),(519,14497235079),(522,923326993851793540),(525,12550717590),(527,986377388634980484),(528,1058434982672908420),(530,128657491853447),(533,12885688384),(546,1135039613155188954),(547,119988322805682997972582406),(549,1053966022762799317),(551,210015244378174),(552,140202900865211),(553,105565599793205),(554,128657693253660),(555,106114818777238),(560,99517748977817),(576,9372026980363983814854),(579,12544200349672429617172),(583,2695489),(585,257522056795314166893839196185),(586,732894658104826097096957657113),(593,138551351410741),(609,7121240442505805373574),(620,121510733480134),(627,1135035763789561884),(645,589888),(652,1135030266232471708),(658,123709756735686),(660,1144037465621479582),(664,1022603762192187832230591914085),(673,15503532185),(674,139099496120360),(677,4649863282193898949217179605178800929792925702),(682,138551351279669),(685,1053968771944571042),(696,127008157163689),(699,89464679944441726964629529),(712,76775645027646453610619049),(713,17114292374),(717,12953387048),(718,8707655931444424056965),(719,9224214305103387164806),(741,75564763609927145485369478),(742,97867340628112),(743,279803768023152512159233417241),(745,9224430485583491866778),(748,7121285480700699680902),(749,1892521),(755,8523265054648699060358),(766,7010559980262772686906),(768,9335119983066211024996),(776,8855504637150434468012),(779,869292046472691846),(784,7121298994249233334406),(786,1144037465151553686),(787,869292596295499910),(790,6899870508621260685452),(791,2292184663456304623366733671301152),(795,596752992034342884980420837516),(798,1139541012483776675),(803,1032473428561955796014757871636),(804,8818584123553336336530),(809,972894631593811989),(811,8634107674520561860821),(814,2089056),(821,626473226154816525665526194333),(825,9335106465120168443968),(847,102762421292397422382063641),(849,6004068645810495871096626815991833),(854,39880491123262374473213044596916363289),(860,1720444884026638398),(863,2576153255909015721329265832493092),(866,140200283259030),(868,139096677417024),(871,1032288),(876,14228111444),(882,14352044320389790793794),(887,14610172612439680614406),(889,15089787958356128956422),(893,3514709),(894,3547417),(901,6862999532423120715841),(902,34897455101275552323147618288940118525485949198342),(903,71335257478451739890499797),(904,3991994022093162792976290963155454355017170950),(911,3449113),(913,3514649),(914,139105067114622),(923,76473782489601626667851933),(926,3449129),(927,57430876315705508573118611),(929,3547433),(930,1139534964633067701),(933,127006345076886),(941,8597223188623923757209),(942,2150158270771006118228631549427716),(945,3547445),(946,3383611),(949,4259615215139179625607818890244983145778774022),(955,6678500568138974904392),(962,138553901178999),(964,42041379171200835079528178246426460184),(970,3449161),(972,3514697),(974,102263104741439),(975,986392784549593245),(976,14610298737421724516418),(977,19276098101258189272370868440655274054),(983,15637995689),(990,115759148765143262890180658),(994,14497145001),(995,534847829414918055874192785541),(1000,3514721),(1001,14499618272979467206722),(1004,2109531549725297279084583215955976),(1005,3449189),(1009,3383655),(1011,1126026363432034472),(1012,3481969),(1017,1144003375592931454),(1020,15436783769),(1021,139654890045559),(1023,107598567364772951415431204),(1027,8486317514509389709340),(1028,954852191243370580),(1031,3969951909772648927365849616928851180145516580),(1032,810737003167514676),(1033,864780198695960640),(1034,729666712316706840),(1035,138549337931908),(1036,8523265045302850273414),(1038,2352999702804218903703022731501588),(1039,65893984305373307922112576),(1040,75565722854139123649912966),(1041,129757876101284),(1042,108312365498509),(1049,16845996219),(1051,9371761236095299428478),(1055,61662116684358909976248454),(1058,2292152473993263838378638795153433),(1059,106389641527148872540430368),(1062,1053962173800874068),(1066,8486362560952299438230),(1067,1144013822497071230),(1073,1139529467276206237),(1074,8412471988114417819676),(1076,1139539913844867250),(1091,9372081023559176749248),(1102,9372081019710147657897),(1105,1076465876877131927),(1118,1134996177076560021),(1121,62870636635070970534658181),(1133,138551351525556),(1136,17114292394),(1150,279807698323486981245152862244),(1153,138550546104385),(1164,7221379650771543236786418746949652),(1165,108203546859990918712041510),(1166,628925832234418695882774028414),(1167,13208440776058035019846),(1169,16175128792),(1170,140202229678233),(1171,1900769),(1175,14647012061241271173124),(1186,986391134744920196),(1187,1126029114828538034),(1189,1032469801304868079467978063892),(1192,1080990369708310633),(1193,98967590502465),(1198,18777313066952817363997813958706012192),(1199,463042169349179571497212215443),(1203,1035930729908027542),(1211,12483289211),(1213,118759202431124),(1216,102816485187737),(1218,9371986444118174113945),(1220,1125997774250328196),(1246,3416373),(1247,9224358427989453914269),(1249,99517747994645),(1250,3416405),(1252,3481957),(1254,1053968771944571045),(1255,1360019),(1256,9335083928427649278085),(1257,71335257271255916770336908),(1261,7859128224800969089181),(1268,1126024166355148978),(1270,1900757),(1271,139100301426740),(1272,1139548160517644445),(1273,21103786615272209641360240988515606534),(1274,127006345150633),(1275,12544182333623511719955),(1276,1139534964633067698),(1277,12752167062),(1278,117110136447048),(1279,2892105),(1281,3383679),(1283,118761350283417),(1284,12752142489),(1285,14295670931),(1286,14093884491596093202491),(1287,3137905),(1288,111225344864155832655675433),(1289,118761551610006),(1290,12581116358017210253344),(1291,15571001497),(1294,117112082825364),(1295,14765695124),(1296,8302007727800892760212),(1297,815240603533221972),(1298,2150158270771006118235229424582662),(1299,1482916),(1301,2576168112700718175857000131002448),(1302,12080119860),(1305,70126220951329627331510441),(1306,12147957907),(1308,12148088995),(1309,3416421),(1311,34155881083312061513310249),(1314,459406197741830160),(1317,99517413400709),(1318,106114617516182),(1321,130870499870139428324540436),(1322,11342733462),(1323,13134568225872584286281),(1325,12148121763),(1329,125358554120309),(1331,138552693137461),(1332,12953542806),(1337,34894767849227468224415885537433830870050612051974),(1338,111225861386506744732852297),(1339,16845856894),(1340,1139529467276009620),(1342,138550947881005),(1343,137451504263341),(1344,314470925970277396722475245613),(1345,1139534964633067683),(1347,111225861386506744800010320),(1348,1126002723126501533),(1353,139653010940059),(1355,111225344855152483302383633),(1357,8412706208291128754380),(1358,111225344823623436009480237),(1359,106389641527147772021833753),(1360,1139531116543770772),(1361,15503917225),(1363,12550840484),(1365,1135024216233812116),(1366,57430876315712655801376914),(1367,11946737817),(1368,9372085523309976527017),(1369,9335110950025413558412),(1370,5132031523204453407833167720841348),(1372,119859250946199),(1373,8707786537483153735837),(1374,12752068771),(1375,250093207523047756379608817689),(1377,279803768465896887926399508505),(1379,106389051208817216625811481),(1380,693272114366956623696335413268),(1381,11363649242107258019859),(1382,125906229338245),(1384,7221379649562506678158901750562836),(1386,1900697),(1388,120960776315076),(1389,89466672332408328712167460),(1390,107598567396306945705582628),(1391,8117522257818525302825),(1393,14093884494344469831742),(1394,18777394181725372475888011872353550344),(1397,8707786535833684967581),(1398,2576145827663652890332513010057222),(1399,1293584793602545979772038700099113383278837768),(1400,693275741697817783197606526996),(1402,9371810779537410039833),(1404,89466672332408328712167432),(1411,56494765991446900415730765735129219092),(1412,732894659137843769623208861704),(1417,6899875012220888047756),(1419,118761349439511),(1420,837765198806908986),(1422,104465551450281),(1425,19275915448145364442792380209073258516),(1428,8412471985915394564120),(1429,1058450378587521197),(1430,129205368479917),(1432,122060287819929),(1433,12752142495),(1435,2576128492272046993798200480104454),(1436,1126004372998037667),(1438,9371954915622247874758),(1446,10957874945921974403120),(1447,111225344855152482161369129),(1451,99136086609449551411879961),(1454,12147007509),(1458,2292184663456931902743279120392217),(1459,18777576745704398377020355856252010521),(1461,1008892082800304153),(1463,12147990675),(1465,14093884491596093177915),(1467,2695449),(1468,16913211488),(1470,2695465),(1471,1053962173263904832),(1473,139101106847808),(1474,16979574848),(1478,732894658104826098746225098777),(1479,693275741697817789794676277265),(1480,15973802153),(1482,2292179711696442697310855957446664),(1483,139103993372892),(1484,14093884496544566927422),(1486,8486533703786325909568),(1487,70619943367099216258004313766825107504),(1490,1135039613155098797),(1491,125906229543085),(1495,1482789),(1496,102762974748764479068282905),(1497,864790644794064940),(1500,119309897302080),(1502,881448370804924729788666847273),(1506,8782731524110712790393974876741640),(1509,71781983329261807872741377967280242756),(1512,119310367735974),(1515,693275741697817784297118154772),(1516,693275741144415474181533311001),(1517,14093884494344469569567),(1519,16911966267),(1520,102762974748767778006278164),(1521,107598678099292685909925924),(1523,14093884496544566927454),(1525,76166496054799190748012569),(1527,15504023768),(1530,99517413433477),(1531,14093884494345543311407),(1535,1139548160047939757),(1536,9298185880597455773721),(1539,106389641527148872540528717),(1541,9224173766658688598148),(1547,1482900),(1552,1135006623510864018),(1554,864785694038827049),(1557,1139548708125802560),(1559,138554170360012),(1560,1031423832416870548),(1562,104465551368355),(1572,15369699497),(1574,693273020434028447872634224648),(1578,2793801),(1583,8302007727800892956829),(1584,1008905828776116252),(1586,21103786607843360405955800021114101766),(1588,2892057),(1589,2576168112700828914875934930878544),(1591,108313908920452),(1593,1135035204906491929),(1594,623972558853656529529712386073),(1597,1080992018975752295),(1599,12148121769),(1600,12752167078),(1602,1126004372997906579),(1603,102816485318825),(1604,76171550863545237931008132),(1605,1139536614571860141),(1606,26307264583),(1607,14899912902),(1609,13023910282177444184112),(1611,12550840468),(1612,990910679572963476),(1614,131956697014313),(1615,8671001134076987064454),(1616,15369412771),(1617,14295810143),(1619,17281748935912820717339926705188552712),(1621,107598235323386772274618404),(1623,314470925711887851907893633044),(1626,14093884494345342271579),(1631,108203214755541699262816303),(1632,972865491113812104),(1639,693275741144415467583859531796),(1642,139104060407995),(1645,1026919682362613907),(1649,864783497632882741),(1651,15503483030),(1652,84628386370172851560062996),(1658,116561185472596),(1659,8456634432),(1661,13208440776058035019814),(1663,107598678099293235598630948),(1664,115457101795695840645857311),(1668,544758907139085341769740632196),(1670,14227767360),(1672,15100411968),(1673,917568),(1674,16107708528),(1675,1581168),(1679,11543756844),(1683,4523291815260892416426938196492368),(1684,99517144998021),(1687,9371761233896812986494),(1688,140199075184697),(1689,12885934144),(1694,76775202269751642232078534),(1696,127005539770518),(1700,8265006135112823676953),(1701,1044930232648343685),(1703,1044931881915957381),(1705,1458311),(1706,119307212849176),(1707,8412688192243149996164),(1709,7859263334438789087366),(1710,1556615),(1712,8117409651884117090444),(1715,14899789971),(1718,1581128),(1719,999917877821161638)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2478315 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x289c06281d715a1 0x2f143dd87e1182e 0x327425d805b07a6 0xb5406989a512da) (w 0x38403f40c9935e 0x191c39d407f916a 0x16cc25d83d30aee 0xc064890e8207)) (q (w 0x28446a801f009e 0x45c0698c00822f 0xc00f88d50142 0x28636d8002803f) (w 0x7e00186d5003e 0x342069c6d50005 0x269430c88f30b5a 0x26aa068cc8712da))) (q (q (w 0x346068811780ba 0x26c4798201036d 0x169c41587e906ca 0x45c0298619141a) (w 0x3444d2801f0006 0x26e4d7801f0006 0x30e44980c3003d 0x295c068c66905c9)) (q (w 0x28ec4b684bb0d3e 0x1fb43f28763138a 0x87c11889ab1236 0x13c1bc830b0666) (w 0x260c4ac886b003e 0x1a7c0688918826b 0x209c3b189c51476 0xf4c25d80d5105e)))) (q (q (q (w 0x48c10f891a81a3 0x55c3d888170fc6 0x1a1c28f8b070b3e 0x6f40688b990d72) (w 0x2de43428c73116a 0x21ac295896d0976 0x354436898312b2 0x9dc47985a70c32)) (q (w 0x4d400f804f0006 0xc061890f022e 0x26c53189a5003e 0x26c1d088db08ee) (w 0x156a027c0a1135e 0x34c027409b8baa 0x170c4938002809f 0xfa2001c01f009e))) (q (q (w 0xc1c4ed401f8882 0x2862fd8444809f 0x8f2061c6031749 0xe8446d40d188ee) (w 0x45e2808c8a81a7 0x43a091c30b1511 0x131c077410f898e 0x4d6189873e81df)) (q (w 0x1d6a09cc5a71501 0x243e3413b898e 0x55e2608ab0828f 0x18820acc4191569) (w 0x16b404841659aba 0xc62dd80308123 0x1afa0b3c67b0f45 0xc14053416f8b4e))))) (q (q (q (q (w 0x5ce2da854a814f 0x1c20bdc67d101d 0x113c5394071810a 0x63633e82e48313) (w 0x21120d5c305174d 0x19ec0b941b7897a 0x1c620b807082e7 0xb6559802d02b1)) (q (w 0x23ca0acc05d0dc1 0x6ee1b8805f80be 0x1a144bd809d0275 0x27608a84c719ce) (w 0x26040dd813b9162 0x243c1d080db060a 0x118409d41c1804a 0xe8418180db0376))) (q (q (w 0x1a9c0e080d30277 0x6ee44980030d02 0x9445d85431215 0x12d440e888a8383) (w 0x359c25786d50a3e 0x273c05c80210b32 0x21cc07e80150232 0x314553803308ee)) (q (w 0x1b5401541c5992e 0xe8406d8c97038a 0xac60b41c58d4e 0x714029836510e6) (w 0x21e4206865b0c9a 0x6ec35386d5004a 0x176c43a402b8006 0xc353840d0056)))) (q (q (q (w 0x18944c283f28057 0x71636a8115098e 0x39c03b8a9302c1 0xc3c46c889b095a) (w 0x28fc27484f10cee 0x16544848167155e 0x2fbc25b845b07da 0x131c47f86250d0a)) (q (w 0x7144858907022a 0x59e36a80250cb6 0xac0b381c50381 0xc34086a70376) (w 0x1a04353813a82cf 0xa015c02b0006 0x324370413b8f0a 0x4ec1a186330742))) (q (q (w 0x14a064c6a702ce 0x56446a41bb97be 0x1a9c1d080c90276 0xc012890f0c66) (w 0x259c0e383368193 0x66425c8155020e 0x1f9c36a83791332 0x40c4cb413b8d2a)) (q (w 0x2b6c19b41039586 0x5543be81070e7a 0x25940cc84b9020a 0xb543198c9d0206) (w 0x328401041038686 0x141bc81030a9e 0x75c062813b0daa 0xb5411c8aa7192e)))))) (q (q (q (q (q (w 0xe8406d83030686 0x2b0c1b18c60800b 0x14029837b06ca 0x1a9c0b380030d02) (w 0x1dda081c0c90daa 0x238c5b78a2714b6 0x27145d88363114a 0x40c4b281050ef6)) (q (w 0x14029837b0daa 0xc326865b0d02 0x59c16a80c90d4e 0x1a9c1d0803a800b) (w 0x31fc1b888ee8077 0x2852081c8d11162 0x12ec22d8bb109e2 0x176c46288cd112e))) (q (q (w 0x201a081cb6b0206 0x233209dc8d11472 0x2f442c84145828a 0x5142df82311546) (w 0x305c00e81d70276 0x52c5b7810b144e 0x196c34086d50206 0x18cc35380030c9a)) (q (w 0xc0c00280c902ce 0x7636a8906800b 0xe8402886d51a91 0x40e00280c902ce) (w 0x23fa085c0250005 0x1b5448386330d5a 0x9400280c98192 0x2a8a09dc1670006)))) (q (q (q (w 0x1a04485813b0ae2 0x4ee0028003004a 0x3240b341458f3a 0x2042064c0050006) (w 0x9846a788d903ea 0x16c431782c1059e 0x116c30981991212 0x2e444838031139e)) (q (w 0x17411888ff0b7e 0xc340890b0192 0x140b383a10206 0x1608581450276) (w 0x26a2018c1151125 0x1761818891013a 0x243448584c71245 0x1a04002802b10f2))) (q (q (w 0x1b4c02e402b8006 0xe8401589ef01b6 0xc34080050d4e 0x10c020858c8057) (w 0x1760e688208083 0x2a9c64b89f90d2a 0x218c439836510f6 0xc0c6a984c108d6)) (q (w 0xc5401588891126 0x264c0ea80ba813b 0x1a0402584cd0daa 0x8e435383a10b0a) (w 0x26aa05dc3031aa6 0x2ec4c980c981de 0x40e18a802b013a 0xeac4c784c71309))))) (q (q (q (q (w 0x1a9c05d81030daa 0x2ee04e83150056 0xa2081c6d502ad 0x150c36a898f0d02) (w 0xeac35388cb1326 0x2ec18a802b0742 0x13fc06f4029813a 0x36006809d8a1e)) (q (w 0x205205dc63d0d49 0x3552085c0e301ea 0x4ee43c80250006 0x33520a2c46b1679) (w 0xd840b7887b0bc2 0x8e4594889105aa 0x556369888d0cfa 0x55427e83f30289))) (q (q (w 0xc44486a7111e 0x1e220a2c6d5004a 0x21dc43981bd0216 0x22241d0836d06de) (w 0x21ec36a80250006 0x11ac434410b86c2 0x42c28684fd045e 0x5141b0887b0616)) (q (w 0x42e01280031112 0x21ec43b813710e5 0x42c1b0836d06de 0x42e43c813b1126) (w 0x21d444986a70205 0x9400188890216 0x2412085c02910f2 0x264a015c0290056)))) (q (q (q (w 0x1a9c1d0804b0daa 0x42c01580250006 0x1a04077890a8057 0x12c36a890e826f) (w 0x4ee35383a1026e 0x1a9c1d080bd0095 0xac2c2813b004a 0x12a05ec0290216)) (q (w 0x9435383a104ba 0x12c36a80c8828b 0x2f401286a70742 0xa4085802b0276) (w 0x42c015813b028a 0x16143fc40bd8052 0x324056890a8193 0xe8435381370096))) (q (q (w 0x4ee1ef849a826f 0x51633786990d36 0x55624d85750cf1 0xe8402580ad0ff1) (w 0x42c09b80250d4e 0xa605e802b0052 0x264a015c0370789 0x144c940378006)) (q (w 0x2f636d80ad935e 0x2a8c4c7800503a5 0xc1c511410b8d0a 0x2f2a09bc3290642) (w 0x2c447982cb178a 0xf4c2da8abf116a 0x2674181805b0976 0x269446a896d0336))))))) (q (q (q (q (q (q (w 0x196c32c8029023a 0x2b401b890f1326 0x18a432440ad817a 0x2e441818409139e) (w 0x26bc058c5bd0462 0x2f634080051356 0x2f44c780b102b1 0xe8401b86810216)) (q (w 0x2b648780ad0d4e 0xde0568025006d 0x2b6260846b1a79 0x1304056888707e5) (w 0x2fc07183c48163 0x141c51080bd8936 0x2d5c24781048217 0x2fc684415785aa))) (q (q (w 0x59e0de810a82b3 0x66e50580f9102d 0x289c5058c2111e5 0x2c462f88b506e2) (w 0x130423586a70742 0x33a432984008163 0x12f402d871f0f2a 0xdc058890e8383)) (q (w 0x59e1f081668163 0xf6021803d0805 0x205c021c0f502c5 0x68c04a846f00e6) (w 0x6f41c983910216 0x42e283886d02ce 0x26f451d850702f5 0x15dc1b7873b116a)))) (q (q (q (w 0x132436d846b135e 0x16d40f48029067e 0x139c05e808882cf 0x128c59681bd07c2) (w 0xe8445a886d08ee 0x2f605e849c8113 0x34427382750c6d 0x6bc0b040d188ee)) (q (w 0x11b440b80c301ea 0x1cc06880bd08de 0xb5447989af037a 0x1f6404a82c10596) (w 0x2241bc83930722 0x7a411c886d062a 0x22d44d2896d0b6a 0xd841b780530982))) (q (q (w 0x16c0b3899d0332 0x25b4014833f006e 0x1552044c0b1134a 0x26bc13b88f30216) (w 0xe8455186db1356 0x22446a83db0992 0x2c605889a5006e 0x2c435383a11139)) (q (w 0xde01b808911aa 0x195a044c0250001 0x2c62358525128e 0x150422540d1828a) (w 0x11ac33c8699028a 0x154c1e2410b8a9e 0x1a6c56c80bf0cf2 0x323c59e80b309ae))))) (q (q (q (q (w 0xc2c1f9811f1426 0x3fa05fc46b081e 0x241a07fc46b081e 0x26ba08fc8ff097a) (w 0x251a0a2c0050db6 0x3442818c2f1066 0xfca068c46b0a4a 0x14c18580d10216)) (q (w 0x264c264803717be 0x130405f40d1828a 0x1a9c3fd80031326 0x6d406588f28217) (w 0x243c34281ab0812 0x16e41858003004a 0x28438740cb8a9e 0x19e437086990d36))) (q (q (w 0x153c065899308d6 0xe84185810b0b72 0x34401b81bb0d4e 0xec094801c806f) (w 0x22b200ec11d067e 0x144f740a18daa 0x1b5400040cb920a 0x1a9c1d080cb004a)) (q (w 0x2a0c2ac86108197 0x1b4c1b788b281a3 0x1a940688ad88217 0x1a542888737017a) (w 0x1f32068c46b081e 0x32bc1f6814d0382 0x226c0568c9d08b6 0x22ec483811f121a)))) (q (q (q (w 0x47e23584c10d4e 0x16c64e8b17194d 0x219445984bd036e 0x47c1b780a1112e) (w 0x1b4c0688b6b074a 0x32c260846b0daa 0xab200ec03b003a 0x258c26086d301a2)) (q (w 0x7447f80250006 0x40c065401d8076 0x76353801d0076 0xfcc05f85050161) (w 0x1a5418589f90a9e 0xec065846b0982 0xdec029801d0d4e 0x23fa00ec029006e))) (q (q (w 0xd84486403b855a 0x1a44349813a8143 0x144b540b18cde 0x90448640bf92c6) (w 0x4a636a8036823f 0x148c2908a9715d9 0x18bc1e885690fd2 0x173c3bf87d912ba)) (q (w 0x4140cc84bd08b6 0x263442c89491316 0x16c1a1800505aa 0x31437e8cce820b) (w 0x196432d8c171796 0xd0c00184bb07a6 0x268c4cd89910332 0x4ee64e80bf020a)))))) (q (q (q (q (q (w 0x2a9c02ec05d0261 0x13042358745081e 0x4c634a83050276 0x327405f8105023d) (w 0x47e1138906820b 0x55c42383ed1945 0x1e043e8811f097a 0x2dac1a182d50766)) (q (w 0x47c085890c823f 0x41426080d10076 0xc0c09d403b8262 0x2dac5d787d88217) (w 0x218c1a182d500b6 0xd9445941318982 0x4c626088630262 0x218c09883651149))) (q (q (w 0x42e64e810b0982 0x3146578361120d 0x47e260811f14f2 0x41408f836111fd) (w 0xec029810b0142 0xa400e80370252 0x2861b288aa8077 0xee01b86d30075)) (q (w 0x1d12082c0050a89 0x1a541828aa700ba 0x225a02ec46b0982 0x14c260886306ca) (w 0x20ec08288cb00ba 0xf6a02ec03b006e 0x13041b7889701a2 0x17445d80250002)))) (q (q (q (w 0xec36a86a70742 0x601b86d3006e 0x328406d854f0041 0x1400186811352) (w 0x1f62010c6a70742 0x16dc65781991386 0x844c8898b05aa 0x8602d8343060a)) (q (w 0x6e00283650035 0xfb430c8481131d 0x116c0ab81990c5e 0x26444c582d50b6e) (w 0x2fc01080530036 0x1b541a1801d0d4e 0x1b4c01480370002 0x6e01b80cb006e))) (q (q (w 0x3fc010cbef07e5 0x1a9c36a84c10077 0x401b801b00bb 0x41402e88ca8037) (w 0x600080370036 0xc34085db1351 0xdc4455401b800a 0x325c00d88e91446)) (q (w 0x350200dcc871472 0x26a45c889f51146 0x1400186810606 0x27cc32140038742) (w 0x1f443f4884714ea 0x18645cc882d1056 0x28ca02ec5b108b6 0xc0c5c885910b2e))))) (q (q (q (q (w 0x28e440440d18b7e 0x263a06dcd2916de 0x66425e805d01a2 0x21644a4898b1322) (w 0x14c3468003131a 0x4a436980bf0036 0xdc01486a70742 0x28200dc001003a)) (q (w 0x2a9c029800301b6 0xdc00d82090da6 0x40c01b80cb0002 0x601b86a70002) (w 0x15f2001c36f121d 0x61c564401b8386 0x358403c80de803b 0x1e4039883e8053))) (q (q (w 0x174a01bc16102ba 0x71c3f9405d8d32 0x5a40b640a18066 0x80c0038aba817f) (w 0x1e03980630bfa 0x17f42ce843b1185 0x1a5c494406380ea 0x30d403f40758d1e)) (q (w 0x52c1818a27182e 0x321c63a40cb86f2 0xd941b8892911e6 0x1b344d780cb116a) (w 0x19e2065c90f061a 0x1b1c06540d18ab6 0x36e05581b88197 0xd0c3638d3111a9)))) (q (q (q (w 0x2aea065c11d0196 0x30c171846300e2 0xd5c13880950f3e 0x1a061c359027a) (w 0xd4c003c06302a2 0x4f461780950186 0xd64644827504e2 0xd84251879f06ae)) (q (w 0x11dc1d085550526 0x18e43680cb06f2 0xe84031830b0525 0xd8403a40638196) (w 0x18e36380cb00c6 0x46451380a1182d 0xde418189fb0666 0x24aa03ac0630002))) (q (q (w 0xd8445b88f5037e 0x1d4488836f06da 0x18c00089b306f2 0x1d61818d5280c7) (w 0x305c0e480f31815 0xe541ab8c85144e 0x2861818d530d2e 0x342061c1ed15b9)) (q (w 0x6f40a0847300ba 0x2cc05080fc8197 0x305c02985930066 0x11dc08e8bdf144e) (w 0x32e18980ca8143 0x32241ac8007185d 0x167c091879f165a 0x1a5c1a2830b072a)))))))) (q (q (q (q (q (q (q (w 0x34c00188b510da 0x2b0c36740039206 0x44d7806312da 0x1b34050800311aa) (w 0x28c0ae40038d8e 0x44d9400782c2 0x25ba051c0030143 0x1b4c4d880d19586)) (q (w 0x2bc36a88d7133e 0xc03180a301a7 0x3843f940a38002 0x1b544d940fd81e6) (w 0x235a07fc0010006 0x1b4c64389b101a2 0xdc447a89b300c6 0x28c45b80ff133e))) (q (q (w 0x34a051c0030002 0x26cc1b288b700c6 0x400180a31256 0x274406f87f28147) (w 0x352a068c1bd022e 0xfcc3f986250d06 0x34436a81bd0196 0x964438859f01b2)) (q (w 0x2472065c41b0462 0x6f40658119065e 0x6fc12c88710b3e 0x24ac1b788b711ae) (w 0x26cc1b688f506c2 0xc00080a31222 0x1dec0e88cd48197 0xb541ee83b30bc2)))) (q (q (q (w 0x3444d380cb03d2 0x26c406c81990972 0x18c36a86d3133e 0x26cc12c867f01aa) (w 0xdb447a836f116e 0x28c48883611256 0x22da031c0010006 0x3f447a80a386e2)) (q (w 0x289c60b8a390402 0x18c1a18af511ae 0xe1d080010006 0x130419240639326) (w 0xc0c03a80f71ab6 0x1b1c46a890300c6 0x32e0fc826080eb 0xc455837111d1))) (q (q (w 0x208419240d380ea 0x2af44a980df8606 0x323c20786bd0d82 0x176c1f984c108d6) (w 0x22e2069c07501a6 0x1d4069889706e2 0x147c3d78c8e80eb 0x37c48740d393da)) (q (w 0x323c35e86c1157a 0x11ac4f6840f0f5e 0x26206fc0630982 0xc4c00640998bee) (w 0x1144596855a801b 0x27d4260846b1892 0x1d41ca8abd0616 0xe84149407580c6))))) (q (q (q (q (w 0x235403ac0df00ea 0x11402540df8d8e 0x44a040fd8366 0x3fe1ca83871366) (w 0x40e0e381cb0665 0xf22082c3031311 0x522085c21303fe 0x237208cc6950d26)) (q (w 0x3208fc0010dae 0x2a7c498400d81c6 0x3d407188128247 0xde428f8d6e8253) (w 0x2e645f3821f07da 0x1f8c5018cfb123e 0x4ee34c817c8263 0x244a053c0a71281))) (q (q (w 0x3dc44f80a706d6 0x130456c40a781ca 0x23720a5c3cd028b 0x7ec0e481cd014e) (w 0x29e01980e51026 0x155436a868f0095 0x2ec4a0414d804a 0x53433c89e90922)) (q (w 0xa4a07dc8f901f6 0x19e44f484910176 0x52406d815e829b 0x1e436a8299011e) (w 0x1a4c31e851116fe 0x6f40a682930d22 0x7340e580fb01d6 0x85c10d8cdb0392)))) (q (q (q (w 0x18cc05388f90066 0x2c4341857a811f 0xf7c5bf850d0c0e 0x36e33686910d26) (w 0x128c07181fd1025 0xcc06d80fb8aaa 0x36e04780a711f2 0x29c47c803301f5)) (q (w 0x26fc44f40fb811e 0x7240e58b7f1226 0x854303836706e6 0x2e5c5ff86a511ba) (w 0x2dc02e414991f2 0xdcc46e8c9f016a 0x143444f845316fe 0x3ec0a4851109fa))) (q (q (w 0xcc425808f01b6 0x207a047c0a711f2 0xa3435284fd0a1a 0x1554229869506ba) (w 0x204c05a80b701c6 0x29c47c803303ea 0x38c0548812816b 0xd9c1b98913113e)) (q (w 0x23e401980b511ba 0x52a047c08f014e 0x23c68940b589d2 0x2de363804a811f) (w 0x36e35a81710d65 0x33449b8511113d 0xc44a40fb81aa 0x204a0a4c001132a)))))) (q (q (q (q (q (w 0x52e0de800d01ea 0x250a0a6c4c70265 0x31e67180c71a62 0x2aba0a8c6d51281) (w 0x12c340893d0466 0x5444a08b830d4e 0x3740768813060e 0x131c181897a81bb)) (q (w 0xb1c51240dd81ba 0x2244a140ed85ae 0x2062fc80808113 0x54626084c50111) (w 0x55e36a86c70111 0xee36a86c70075 0x59e30d82230b1d 0x126a0a8c6a702a1))) (q (q (w 0x3c00b83c50792 0x23720b6c4250032 0x1dc4a241718102 0xde0a18161006e) (w 0x5fa035c02700d5 0x149c025416189c6 0x9423884ab0a4a 0x5fe2d88d1282f7)) (q (w 0x3ec06a8a1f126d 0x21f40f1831f018a 0x199c33e823919c6 0x338c43e81e300da) (w 0x9fc25182cd0472 0x21f416686a280db 0x2ef43f0874303c6 0x19f42f585b300da)))) (q (q (q (w 0x128a036c23919c6 0x9413f806d016e 0x10a036cd130a56 0x215419a404380ee) (w 0x2de1818015021a 0xca207dc4f1158d 0x8a406541a381f2 0x436389ac8197)) (q (w 0x2ab20d5c6d7127a 0x176415a810d0352 0x98c53483870616 0x6ae0d589aa835f) (w 0x6d622e82d70c89 0x204a0dbc18300d5 0x21c419d83870002 0x4458c830b0d8a))) (q (q (w 0x1240098009008e 0x11e046808b0106 0x4408283450e15 0x21b434780090026) (w 0x4c0088813008e 0x2400887f30012 0x4440980010026 0x21b2004c0130012)) (q (w 0xfca004c0090dae 0x153c0d540118b0a 0x11e2c289cc8027 0x6aa024c5a30355) (w 0x16e40d540838b7e 0x23611881aa8117 0x6aa082c5570355 0x2e7c0d541b9846a))))) (q (q (q (q (w 0x6fe41181aa8377 0x6aa0e0c5851739 0x2fbc0d541c38bce 0x72615e81aa838b) (w 0x25420e5c5db0355 0x10240d541cd8b0a 0x74655181aa839f 0x6aa0e9c5850569)) (q (w 0x20640d540ef81de 0x7663a581aa83ab 0x6aa0eec8690355 0x35040d541df8902) (w 0x26e2c2809a8357 0x6ba05bc585016d 0x1b1c3f941af8b0a 0x2bc20f0c8170002))) (q (q (w 0x1a0c0e441e7819a 0x22c2bf41c98dba 0x45401341eb8026 0x2404a41ef861e) (w 0x7ce0048388812b 0x172a0fac0090b3d 0x241c741f78012 0x80600485d883f3)) (q (w 0xf22103c0090829 0x24210420b8012 0x85e004841e842b 0x70a110c0090c2d) (w 0x2463741c38012 0x89600486268447 0xe72113c0090985 0x240ea42298012)))) (q (q (q (w 0x116004804483ab 0x69a088c0090221 0x240ac41a78012 0x2f600480bc82b3) (w 0x67a015c0090055 0x2401b419f8012 0x42e004810a806f 0x6ba07ec00901f9)) (q (w 0x6f40be40098012 0x284a00ac01504e6 0x6be26089ed0f5e 0x26c405680011a21) (w 0x27b43d784c11892 0x1b1c03a8cf6815b 0x53c44880ad0d4e 0x1d64f687af0472))) (q (q (w 0x2b654f89ff16ad 0x4ca0a7c1f306b1 0x7943ff422b80ce 0x8c636b899c845f) (w 0x1b3a06fc23901bd 0x8c611889390002 0x712119cc7b0d09 0x445034235898e)) (q (w 0x8ee0098678846f 0x8626380210735 0xa6a0d8c1b10385 0x5720e1c2750bee) (w 0x2932003c00703ee 0x4b6022822d025a 0x7de17482df0129 0x340211ec08313d9))))))) (q (q (q (q (q (q (w 0x19dc0be40bf817e 0x1ec016800b093e 0x2acc45f80a5104a 0x207c34a81d703d2) (w 0x86c0528ab2805b 0xe4c00581f7012a 0x541ab813b14fe 0x1a5418a831f05ee)) (q (w 0x48a005c93b0cfa 0xb400587610fa2 0x64c0668d13018e 0x19cc274887d113e) (w 0x335427e850d103e 0x250c0a8803b1276 0x22411880250096 0x4ec0608d568017))) (q (q (w 0xc44409402d80ba 0x23c017802d0626 0xec005828f0532 0x13f43398151103e) (w 0x2244a18cd50a1a 0x11b40a88a9a8017 0x1824306808109fa 0x2244a184530016)) (q (w 0xdc040400b91ba 0xb6288814b19aa 0x46404a80ab02bd 0x5e40ba84ac805f) (w 0x2ae40b084ac80bb 0xabc017805d02be 0x23c0718abb15d6 0x30ac0a88079093a)))) (q (q (q (w 0x250c0b889f10cde 0x22446e802d0a22 0x19aa016c0250096 0x1a4c08b846d02a2) (w 0x22446e800b005a 0x4a450f400b9286 0x24ec03688bf0152 0x227c28881510076)) (q (w 0x2c1b3837300a6 0x344c11880891286 0x2c03e8d128017 0x1fcc07a80368017) (w 0x6f400685f907ce 0x1a544f8851101b2 0x26cc68f8053116e 0x41b6836106de))) (q (q (w 0x94025800b0292 0x11b420b8a9a8017 0xb626080b0801b 0x14ac36b86c70015) (w 0x1b54118402f9306 0xbe4c1802f006f 0x8c2025c6d71265 0x1314118405d8dbe)) (q (w 0x1b5c36a800a80db 0x1324118400b8d8e 0x1f6266823080f7 0x8c2040c5070461) (w 0x14ac28c40898366 0x2962958528811f 0x145a054c52b0a29 0x14ac28d40ab8a56))))) (q (q (q (q (w 0x30629586e08163 0x30a043c08701f9 0x16bc0b340c38bd6 0x3f61a08bd8818f) (w 0x722017c02f02e5 0x402541178da2 0x12c36389868097 0x4662358a9a8097)) (q (w 0x190a025c04b1305 0xcda091c61b0586 0x4ac083809f15f2 0x1d0c37e8055024e) (w 0x27e2f08a7480ab 0x4094c6d71025 0x5c00c800f0277 0x12820a5c5810c0e))) (q (q (w 0x19bc019800f0a1a 0x4ea0a8c6930d22 0x54439280170032 0x4ee348869307be) (w 0x52c09d850d0059 0x1a4c348866d07be 0x1b5c47c402d8e4a 0x4ee51387250002)) (q (w 0x4ec0a5c6d702ad 0x4ee01687250002 0xb442680050251 0x181c00b800f0032) (w 0x1a4c2ae86010e4a 0x12c13640058d22 0x5e02586ee801f 0x1bca00cc04b0f41)))) (q (q (q (w 0x12c3e941298096 0x55e02586e482a3 0x1c420b0c04b1449 0x12c3b541678096) (w 0x5ce025818c82e3 0xe120bcc04b0339 0x12c01f417d8096 0x8e0258022807f)) (q (w 0x3b20c6c04b0eb9 0xb40a5404b8096 0x1b5c47c87250002 0x24da076c7250002) (w 0x4016819d8dae 0x1b5c0e041b38e4a 0x1c94000813b01da 0x87c0e786848393))) (q (q (w 0x10043cd8743049e 0x77c2bd83ed079a 0x16c25d81c90116 0x18cc61285b710fa) (w 0x1b5c68980dd1262 0x1a3c338866d0366 0x400281d7005a 0x4ec076820f0e4a)) (q (w 0x1639280010816 0x14104800b1459 0x16392813b0002 0x19e2016c4c10075) (w 0x2df45ab40ed8606 0x1184051413b971a 0x296c68f40a38606 0x312405b80a30fe6)))))) (q (q (q (q (q (w 0x28e11a84c7159a 0x78c1a082cd0275 0x44e08980a4816f 0x1e34d8143000d) (w 0x1f0a0a1c69703e9 0x2aa0d9c4f702ae 0x283c5b940ab8846 0x68c3f941c9950e)) (q (w 0x68e5058a391a5e 0x73e0fc8b1d0449 0x11c35284190155 0x6ac36486790136) (w 0x305c12c80b90166 0x289c51c8995050e 0xc0c42b81a30126 0x2652023c0af1366))) (q (q (w 0x225402380030346 0x11bc3f9404790ae 0x1ec0278043017a 0x225441b88b68087) (w 0x1fca027c199032a 0x1ee51a8a4b14b6 0x64445b80810085 0x13c03d88950292)) (q (w 0x2341314043830e 0x1d0c2bb8894809f 0x7944ca880d0756 0x15da04dca3f153a) (w 0x1bf43a18ce916ba 0x101405a8a9e8157 0x12f4055879b0faa 0x16c41d5889500b6)))) (q (q (q (w 0x26c47a804308b6 0x1ec0a440439222 0x244404d88f50086 0x1b4c4d88b850016) (w 0x11c00589108087 0x44a021c04311ae 0x10c367404782f6 0x11bc10540439366)) (q (w 0x4b426381ee80f7 0x26c12d82268137 0x26c2638cc08137 0x88a055c229034a) (w 0x1a0c0994035806a 0x97c133812d065a 0x282404dc09b0156 0x19c34182668157))) (q (q (w 0x2ae05581f9076a 0x73a057c09b155d 0x8b402281150456 0x26e04d80ab015e) (w 0x95c03381f90671 0x2c40b6409b8136 0x2ae10a8217040e 0x2be2a385a91955)) (q (w 0x293404d80450299 0x26e06e8045822a 0x28240ec8677046d 0x249404340b5822a) (w 0x8b404680950022 0x4cc05a814702ee 0x26c47c8065004a 0x45452a810f1026))))) (q (q (q (q (w 0x2d2032c4c7008a 0xcac2e64087898e 0x45401381470112 0x4ca04dc07d010e) (w 0x2cc2044c0670112 0x2540c280b58022 0x8b40468089017b 0x1f404d830f155e)) (q (w 0x23203ec087022a 0xc3c557822d017a 0x454099802700ce 0x51c1874027810e) (w 0x19e04381150656 0x281c238839b0149 0x9c0bb807d0f8a 0x2abc04680b5010e))) (q (q (w 0xc0c0d5402780ce 0x9e263802680cf 0x25ba03ec303025d 0x28c4d380438086) (w 0x23cc08f8d1e810f 0x26e53480528113 0x28e218842d0809 0x8ea05ac1750129)) (q (w 0x42c19340bd800a 0x43e00588f88217 0x2e32089c6d70732 0x4b62f5811f969a) (w 0xae2089c1130339 0x74446a412f85a2 0x51e27584848267 0x2220a6c5211969)))) (q (q (q (w 0x6940db416d98fe 0x31ec0774085810a 0x5de363890e81df 0x33c07d8c690249) (w 0x451641258326 0x2a20bbc1771222 0x2aa054c207042e 0x2a2055c0f9092e)) (q (w 0x296c0478b6f17ea 0xca409b80aa811f 0x2c2054ca0b08ee 0x83410382170732) (w 0x1740478a0b0152 0x784409408f94b6 0x37443e40a99416 0x2c63d789ec8157))) (q (q (w 0x2f9a09bc2050111 0x4b20bdc5470f7a 0x7942da82cd08b6 0x616001888c825b) (w 0x24ea0c8c1fd0111 0x344a0cac9a70002 0x68e4d8819d8002 0x153459b8121018d)) (q (w 0x117422c852302ce 0x31e2d7861908b6 0x1a242c481511919 0x53406386b30cbe) (w 0x116c22c87e31406 0x222063c5af0c32 0x83c044412194b6 0x6962f58b4e82cf))))))))) (q (q (q (q (q (q (q (q (w 0x6ae00086d710f9 0x6ae0d586c71129 0xa2a0dbc3071861 0x1fd42f7417982f2) (w 0xa54044415782ae 0x7661388088839f 0x344a013c0271121 0x22420efc8910006)) (q (w 0x1d467a41ef808a 0x1d408e81de80eb 0x37c013407583de 0x9e03a81a3127e) (w 0x22203ac2ed0111 0x83404440df8422 0x77e0fd80888347 0x2220f7c2030111))) (q (q (w 0x182c04441f58be6 0x1e603c808883f7 0x2220fec2990111 0x274c04442038536) (w 0x81e13f827a840b 0x222105c27f0431 0x9cc044420d85ce 0x1de03b8088841f)) (q (w 0x222108c5f70111 0xa24044421784ea 0x1ce03980888433 0x22210dcb2d0111) (w 0x80404442239626 0x88611080888403 0x222112c27f1849 0x2e9c044416582ca)))) (q (q (q (w 0x1c60388088844f 0x222114cb390111 0x44404441bd837a 0x8ae4af80888223) (w 0x222116c27f1205 0x34404440d981b2 0x26604c808881a3 0x22204ec09d0111)) (q (w 0x2ec04442318c5a 0x2600480888177 0x22211bcb2b0111 0x5404441f783ee) (w 0x70e0e18088802b 0x2220a1c1430111 0x23c04440298052 0x23e0a489368113))) (q (q (w 0xdc050c0a102d5 0x1e00380288477 0x8ea014c1851275 0x77c03d41858cba) (w 0x68c0f0423b8346 0x8fe51381211416 0x3020acc4c102b1 0x8fc0c28d130c66)) (q (w 0x30404481588183 0x1b5c51381df0476 0x3e40d183288183 0x2a606081210152) (w 0x30654f8c69199d 0x305c36880a7144d 0x2632053c0a9047e 0x404340298052))))) (q (q (q (q (w 0x1b5c36380ab010f 0x18a02fc11d00be 0x1b1c4a08893014e 0x224a054c05f0da2) (w 0x77e02f81598356 0x2cc5348457027d 0x289c0b681a3102e 0x22402f8c170606)) (q (w 0x22636b80a70242 0x59c0ca818f1261 0xc0c5d98321113e 0x77c044808f1a26) (w 0x61402f80a90292 0x9c469405f814e 0x18e0318892804f 0x26ca044c0030355))) (q (q (w 0x18cc0ce86cd0da6 0x29e02f8176811f 0x2b8c29082ab02f9 0x80418581b08153) (w 0x11c404280a48243 0x454042c4af0962 0x22dc000889e822b 0x4fe45a86d70d8e)) (q (w 0x39607280f903c1 0xe8407ccb851365 0x5b61b8805e82cf 0x4fa0bec1671286) (w 0x5240be81858732 0x52608e81671286 0x22540b3808701b9 0xdbc5c240878292)))) (q (q (q (w 0x5264d980871222 0x2442064c0c90389 0x59e07c808706da 0x24ac00280d901a1) (w 0x21c48883611366 0x4fc0b38043134e 0x4fa021c0f90292 0x44c09f4087843a)) (q (w 0x4fa068c36d06e6 0x2c464740d981d6 0x3ae0778a168163 0x5da077c04511a9) (w 0x1b5c07740f98756 0x6bc02380b081df 0x250445f87c5006e 0x426580f901de))) (q (q (w 0x10c0008d0d0086 0x10c0008d0c808f 0x250401d819481df 0x269201dc0430002) (w 0x1b5c07784cb0192 0xee07784cb0076 0x11c11c808f01d5 0xee01d855d01de)) (q (w 0x4740f880310109 0x44a082350022 0x25044d2805d0086 0x23e2023c0430002) (w 0x10c00080dd0296 0x1b5c023803b08ee 0x242023c4c7008e 0x28fc09980858c32)))))) (q (q (q (q (q (w 0x17ac263896d08b6 0x474055805d00be 0x1144a040c98002 0x2504263811481d7) (w 0x116c1fe83ed0002 0x1e4c2d983d3096e 0x256446a896d005e 0x11c064817710d6)) (q (w 0x11e05080430076 0x10c023800101d5 0x1b5c06e8176808f 0x10c00080470296) (w 0x24fa01dc03b08ee 0x4047803b1a2a 0x1b1c021403b8086 0x166c45f8001008f))) (q (q (w 0x27400340a191aa 0x27607b813e800f 0x8c2013c08f004d 0x7bc0e740c983de) (w 0x89449f40dd83ee 0x6e405a40eb8596 0x250205ac333066a 0x58c09f40ef80c6)) (q (w 0x3e63cf813e81ef 0x8aa089c0010db1 0x4d41c88393033e 0x38c40b410d821a) (w 0xc4c003411581ea 0x70c22a84a0800f 0x4fc03b83e501be 0x116c2d88c928267)))) (q (q (q (w 0xb044d7896d153e 0x80c0e785e103ea 0x287209ac19900ee 0x4cc4d281350056) (w 0x454003881708d6 0x4fc04084e9037a 0xdbc27382171126 0xe84149806308ee)) (q (w 0x45450f400786da 0xdb40318007037a 0xdbc09f83a10526 0xdb407f8236800f) (w 0xae1d082930616 0x10e4038843d0071 0x23841ca80610212 0x10c53b81430222))) (q (q (w 0x43440b80770616 0x4fc00081bd117a 0xe8414980070056 0x10a003c36f06da) (w 0x1b1c003402b8002 0x44c49b40078056 0xe6368803a8057 0xea030c1131a19)) (q (w 0x11403440638d8e 0x86010803a80d3 0x3ea00ac3110029 0x19ec150403b8972) (w 0x20633b810a80e3 0x69207dc467028d 0x12e409241098b66 0x2602280088217))))) (q (q (q (q (w 0x31a086c68102f5 0x1b4402140c78d02 0x45636180428223 0x292021c3970085) (w 0x1a9c1cf40a58d4e 0x4ce0a0813e824b 0x4fa09ac153027d 0x1e409f413d827a)) (q (w 0x3a6074813e80f3 0x4fa070c0e1027d 0x144409f40e381c6 0x50e0d4813e8283) (w 0x4fa0a3c1ad027d 0x3d409f40f381e6 0x39e073813e81eb 0x4fa03bc077027d))) (q (q (w 0x68409f407380e6 0x52e0ae813e8293 0x4fa0a9c15f027d 0x704513413f82b6) (w 0x24c451f893b02b7 0x22fc036805f1a26 0x1a140ad8c7a82bb 0x10aa0adc08f02ba)) (q (w 0x24ec2f5809108b6 0x344c30c805f1892 0x201453a8bb882bb 0x344c2f58a570fb6) (w 0x57c049893a82bf 0x56c498805f02ba 0x2f44a040939a66 0x24c0ff88130172)))) (q (q (q (w 0x305c51380330606 0x204c05980668173 0x492019c0330416 0x3b415f81150566) (w 0x1c41f684650092 0x1f7c3cc86fb0802 0x12ec02d822f07a6 0x22fc0c085b31262)) (q (w 0x28e40828103038e 0x289c05c893b0066 0x23c60b80c50606 0x24c055805f1a26) (w 0x2b22019c941021e 0x12625d805b189a 0x12438d8a0301b5 0x2714011894a8093))) (q (q (w 0x60c052402381aa 0x13f408c4067895e 0x6bc0c180a5082e 0x1c6019802b0162) (w 0xc0c0a281dd0ce5 0x3ac02d8b95079a 0x11ac26081d1117e 0x17ac019802b011e)) (q (w 0x116c49d817f00be 0xdc49884bd1a26 0x1c411940938156 0x23c01b80930982) (w 0xb45c280330056 0xb608780330056 0x2b6406283cd15dd 0xbe4019c4c1143e))))))) (q (q (q (q (q (q (w 0x2f8c6328846806f 0x1c7c2798a3b0f9a 0x3f457280c10e3a 0x16cc33e80cd0326) (w 0x1c625e805b03d2 0x250203dc0bb00f5 0x8641aa402d805a 0xd9c0bb409382a6)) (q (w 0xc08940a580a6 0x2aac51c80e48007 0xbe402789288157 0x2ce0998816809f) (w 0x205c1898133029d 0x1cc03b81f30452 0x2ee51c819a8173 0x2f603b80e701ed))) (q (q (w 0x31608e803103a9 0x1aa066c11d0061 0x31402280cd098e 0x1ae0038176808b) (w 0x27401440c58606 0xc0c1d0832301d2 0x116c08f402982da 0xa436b893a819b)) (q (w 0x51c04a4029934a 0x25c0bc818881b7 0x3961d0837903f2 0x24ec01480071211) (w 0x4f404940298dae 0x39e10683b88127 0x15b2014c0291349 0x3ae0148547039a)))) (q (q (q (w 0x25b2076c0070059 0x17c04789af147e 0x1b3c01480ed02ee 0xb2076c8d50056) (w 0x1c48740fd80d6 0x132c018807c8207 0x3b4016810301e2 0x1c05340319126)) (q (w 0x1c02f890e80fb 0x61448740a79282 0x250408e80ef000e 0x23c4d740078062) (w 0x1c1b880a68063 0xb2003c0471282 0xb4116807d80fa 0x3a464b8a7c814f))) (q (q (w 0x3a6053802d00fa 0x29c07480ab01dd 0x81a003c02d000e 0xd641ae80430bba) (w 0x10e53b81330cf2 0x1f2003c047000d 0x444016800706e2 0x3840798214800f)) (q (w 0x1f60a480da808f 0x1a053c13506a9 0x2ec64b40ab833a 0x1a242918be68177) (w 0x1e2c3c781510252 0x3b600588d481d3 0x1e2c2918c0702a1 0x25b2078c3f1148a))))) (q (q (q (q (w 0x3ce01485b10016 0xff407d812f01e1 0x1e6437d87d1100a 0x1f7c3ed861d0c2a) (w 0xf4c06188fd096e 0x19f42f589591326 0x116c09c80f303da 0x30e01480ab000e)) (q (w 0x3c6003800102d5 0x1c00086d70059 0x3ec061896c81f7 0x40e07880c382ee) (w 0x25b422d81390479 0x2ac01480fb11aa 0x1740818177000e 0x40e0038001005a))) (q (q (w 0x2ac2f58085000d 0x63c08040858052 0x74436b84c71126 0xb4014845b010a) (w 0x2ac08180a10002 0x4030850b000e 0x2ec4bb4085800e 0x11ac26086d70a62)) (q (w 0xa42f58a751002 0x28404289fd0156 0x1c000802d0206 0x1740508085047a) (w 0x2160038001005a 0x2ee00380010a15 0x34444980510259 0x30c23b80390176)))) (q (q (q (w 0x4016802902ee 0x30e00380ab010a 0x7245ed8bf71489 0xde40fc8053012e) (w 0x93c10f8c8104c6 0x3ec449805b16ae 0x1d0c51d879504de 0x203440188051406)) (q (w 0x2ec22d81091002 0xb42f580c30072 0xb340f280070002 0x2ac01480850b66) (w 0x1c000802d00ba 0x116422e80e8810b 0x32fc0a68a8707de 0x201448f806f0082))) (q (q (w 0x1f5c3ed87e31406 0x1c30c8cff02de 0x192020c0290a8e 0xb42cd80070002) (w 0x582032c0070002 0x5cc48c406f829a 0x25e3b189c51476 0x2ae06a882f104e)) (q (w 0x2ee0958b770809 0x29a4073817501b5 0x14c07f80c38762 0x15c0cb80ba81a3) (w 0x2f6c5fb806e80af 0x1c01482f90156 0x15c06884b9004a 0x116c04885e90bc6)))))) (q (q (q (q (q (w 0x169c016896d07a6 0x256443586190052 0x35400380510972 0x21402f81771126) (w 0x3ec4c9889317d6 0x9c00080650052 0x25c3c9406f800e 0x992048c0d50f36)) (q (w 0x244202804d011a 0x25b407983d308b6 0x224c02784b900a2 0x2c43589591326) (w 0x9c0bb806f0106 0x214014820d00be 0x1940038001005a 0x1c000802d0b36))) (q (q (w 0x9e03384aa8017 0xd456c404d89b2 0x3d440b40359932 0x20cc05c404f81c6) (w 0x19e000802c80cb 0x52037c07303f1 0x19200ac66f08da 0x24c110406580f2)) (q (w 0x63430a870c80f3 0x280c17782fb05fa 0x1f6c40287d7004a 0xa42d980070ada) (w 0x2f845f181608107 0x2365fb8bdb171e 0x2b8c5fb8bdb01c9 0xbc1bc87cb104e)))) (q (q (q (w 0x11403a850b0772 0x5dc012800b0052 0x256443580f100be 0x224c0a1820100a6) (w 0x11dc000802d0dae 0x1f5a017c085000e 0x142c05784c70262 0x2c02f817703d2)) (q (w 0x14c34680f10052 0x1b5c44981430402 0x21423b8001005a 0x12dc2854045800e) (w 0x40788045005e 0x2fc054402f800e 0x1eec38e882700aa 0x1a2c2758be11296))) (q (q (w 0x16cc0f480250cf6 0xb436b886b0052 0x35425c80070002 0x17c0bb802f0682) (w 0x3c423b800b010a 0x2f5a022c0530616 0x2c8c3b0804b0e46 0xd0400c892f063e)) (q (w 0x1f843348a528033 0x1a242f18be30106 0x41c02280190a92 0x14c1318a69043e) (w 0x256443581e90cf6 0x1c000802d0dae 0xf641eb834101aa 0x21402f81770926))))) (q (q (q (q (w 0x12e423b800b0b66 0x6601480f1005e 0x1c8c37d89c90119 0x1d643b0875f1406) (w 0xf5c00c82f9063e 0x12e406a83410926 0x1b5c4358959005e 0x94000802d0cf6)) (q (w 0x21402f817703d2 0x2c01485b3000e 0x48200cc0f108ee 0xb444983310012) (w 0x5dc00c80070002 0xb436b808500be 0x26a004c0070002 0x79c017c10706d2))) (q (q (w 0x12e41a0894b0e3a 0x6427880d70012 0x7a40038001005a 0x2c042805f02ee) (w 0x344c01480f108ee 0x224a000c0070002 0x1d0c58440098072 0xb5c0da8059101a)) (q (w 0x2e01485b301e2 0x2a84250866f00f5 0x36407b80bd003e 0x1840a080850286) (w 0x6600080090356 0x7c0d380150941 0x52c07b813300ee 0x29c0fe4015810a)))) (q (q (q (w 0x8840f9809503b2 0x7f200fc149028e 0x37410a40398442 0x11541c58133069a) (w 0x88c00a83b9027e 0xd5200ac085041a 0x2540ec80c90166 0x540a48147076e)) (q (w 0x8340328223009e 0xe1c0614015810a 0x12e0398204808b 0x1e4027820f03f9) (w 0x7e032801f01ee 0x13e1dc81470169 0x14c17c810d0479 0x1c0008993002a))) (q (q (w 0x7a02ac0290cfa 0x116c019401f81fe 0x264c4b684bd00b6 0x16cc33e80f10002) (w 0x14c17c802903d2 0x134c02a88d5003e 0x178c0d9868b0a42 0xc402885e10866)) (q (w 0x5dc00c800701e2 0x214000899300be 0x31aa02ac4e90052 0x116c11e861901a6) (w 0x14c079896d0d1a 0x3c40008993002a 0x13a02cc025000e 0x14a027c0ff0616)))))))) (q (q (q (q (q (q (w 0x334160804f006e 0x25b425e805b08b6 0x6400380f100a2 0x7a42d984e90cfa) (w 0xc402a805911aa 0x44c9805f02ee 0x2a1a01bc029010a 0x1f5c3ed8805018e)) (q (w 0x16cc0f4803701d6 0x1c02a805911aa 0x23c018886b01e2 0x21402f81770cfa) (w 0x349c05840378052 0x186434684bd08b6 0x5411e805312da 0x1c07880011326))) (q (q (w 0x7c10d8454802b 0x3194515401f81fe 0x1341f6813b0c6a 0xbe4260846b0066) (w 0x178c00f80530d1a 0x14443585e10bd2 0x7a42d9867d000e 0x235402d84bd0052)) (q (w 0x5dc0128037002a 0x214000899300be 0x3c4018845b0032 0x76c571800e803f) (w 0x1d8c51d83791596 0x1e4c1dc87651406 0x61c0c587910f36 0x17241f680ad16ae)))) (q (q (q (w 0x11ac0198455009a 0x14c34682f90982 0x33416082c7009e 0x16c22d801f0016) (w 0x144435896d097a 0x16cc33e800701e2 0xdc00a88d503d2 0x5dc00c8031004a)) (q (w 0x214000899300be 0x7c4b6400b8052 0x201453a8040801f 0x2c00780eb0fb6) (w 0x5446a85b303d2 0x5dc012867d006e 0xa4018805f011e 0x640788085000e))) (q (q (w 0x3e02581f88017 0x2562005c6d70015 0x1c033800b0dae 0x19c11e859a8017) (w 0x340134015800e 0x44260846b009a 0x3600a80f1000e 0x21ac018807112d9)) (q (w 0x3400580f10682 0x214003805f02ee 0x1c03380090052 0x18400380670dae) (w 0x19c36b89590002 0x1e2ae8001800e 0x2004c2090001 0x160c000400b8b86))))) (q (q (q (q (w 0x562bc8000801b 0x200cc1fb0001 0x844000401f8426 0xce0dd80008053) (w 0x201bcca10001 0x6c000404182aa 0x12e04c80008037 0x2027c1eb0001)) (q (w 0x6fc00040558116 0x1c6065800080b3 0x2009c0130001 0x1400040218042) (w 0x1ce0408000800b 0x203ac2270001 0x1c0ab40778322 0x1e609b8000800f))) (q (q (w 0x203dc0df0001 0x78c24a4001836e 0x10e18980428103 0x27b2041c21f04a1) (w 0x16dc066408580aa 0x640148c2e8117 0xa600f83288033 0x236185838701f1)) (q (w 0x24618480e10645 0x264a049c3c7022d 0x129c08b4095810a 0x4c1c3821b14d2) (w 0xfa04bc0550d0a 0x271405f812713ee 0x1e4c1638a030dfa 0x10145ca87910f36)))) (q (q (q (w 0x1641e685e100ae 0x16dc06a8025009e 0x273a01fc45b00b6 0xc7c40b875f0106) (w 0xfc0eb807700f6 0x14406a85b700b6 0xc444980ed12da 0x25c02982f90d1a)) (q (w 0x72c0bb8a67012a 0x21434284b50222 0xfe07e805500ba 0x178408b84190035) (w 0xb3405b808b07da 0x3b44b6805103c6 0x4c01f80311126 0x4440e58177010a))) (q (q (w 0x6e02a805d0d0a 0x15434284c701fa 0x7c02380928063 0x289c60b80370122) (w 0x3bc02a86850026 0x1a1426380850062 0x131c00d401380aa 0xca00dc0550d0a)) (q (w 0x2405082cd0b6e 0x271424383cd009e 0x116c54f87cb0f9e 0x224c4b680cf0326) (w 0x17c009899309e2 0x1b40478085135e 0x15400d8685096a 0x4e02a8685098e)))))) (q (q (q (q (q (w 0x2140098ad501dd 0x6e36b801380aa 0x6c01680890055 0x4e042801300c6) (w 0x190a00dc46f00e5 0x4c30c80c7059a 0x2cdc0b488468057 0x1794168817102c2)) (q (w 0xf432181230bda 0x18640a6845b14ea 0x200c41380130d02 0x4c2d687930f96) (w 0x243c040896c8063 0xd4020403391aa 0x27b4013804d09c2 0x9e647846b0982))) (q (q (w 0x284201ac0130022 0x186463280231006 0x73a011c013097a 0x1f413e80e700de) (w 0x1e403480710096 0x2e0058045041a 0x74c59980190071 0xc2c1c3808d00ca)) (q (w 0x6600986d704c6 0x26f41808447063d 0xa7c16b871d002e 0x1f42a68b671592) (w 0x13ac56f8007030e 0xbe406a802509d2 0x46c25940078026 0xee40b282210cee)))) (q (q (q (w 0x3a00bc0130022 0x172400b838d076a 0x28ac0c3851f0046 0x12f422d80070182) (w 0x186406a868d0092 0x1e00985e1004a 0x10c40518c55090d 0x12f42d6800709de)) (q (w 0x1e009805b01aa 0x147c37e801d002d 0x724635880d06f2 0x14c346800714ea) (w 0x9400588d50032 0x299c2d6845b0c32 0x35b44ac886b00a2 0x1b5c4c980d51a2e))) (q (q (w 0x1e0098177006a 0x264c003802f0215 0x116c01a817700a2 0x224c36b8d171ada) (w 0x201401540078dae 0xcc46a87390e7a 0x21ac4ac80a5010e 0x4c02885ad0dae)) (q (w 0x345c6b6817706e6 0x8402e8159000e 0x1fc01440078222 0x1c01b8091102e) (w 0x2404f800c8017 0x1f3c05083cd0fd2 0x33c01d82cd090e 0x2c63984f116ca))))) (q (q (q (w 0xc401389c500c2 0x18642d6845b097a 0x142c689889312b2 0x1d400883a10dae) (w 0x8400980070606 0x1282003c05d0222 0xc9c352801b002a 0x16002809d0282)) (q (w 0xb2004c00700cd 0x36035800b800e 0x7c0f0400f80be 0xc9c000801b0086) (w 0x3404e800514fa 0x2400580c5001e 0x6005800f06e2 0x2c00080030355))) (q (w 0x84003800101de 0x0 0x0 0x0) (w 0x0 0x0 0x0 0x0)))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1.H1 := by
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
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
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
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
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
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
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
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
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
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z494 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z560 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z563 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z568 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z671 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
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
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z769 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z880 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z890 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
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
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z918 := (m.upC 18 0 [19, 16, 22] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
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
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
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
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1408 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1489 := (m.upC 28 1 [30, 12, 60] (by decide))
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
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1607 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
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
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1874 := (m.upC 36 0 [37, 32] (by decide))
  have Z1876 := (m.upC 36 0 [37, 52] (by decide))
  have Z1882 := (m.upC 36 0 [32, 44] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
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
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1931 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2136 := (m.upC 41 0 [45, 57, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2139 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2234 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2238 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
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
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2442 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2559 := (m.upC 49 0 [53, 57, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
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
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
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
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3227 := (m.upC 62 0 [60, 46, 30] (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3230 := (m.upC 62 0 [58, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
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
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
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
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3479 := (m.bitC 16 1 (by decide))
  have Z3486 := (m.bitC 16 5 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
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
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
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
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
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
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3897 := (m.pairC 2 0 13 0 (by decide))
  have Z3898 := (m.pairC 2 1 13 0 (by decide))
  have Z3899 := (m.pairC 2 0 19 0 (by decide))
  have Z3900 := (m.pairC 2 1 19 0 (by decide))
  have Z3901 := (m.pairC 2 0 21 0 (by decide))
  have Z3902 := (m.pairC 2 1 21 0 (by decide))
  have Z3903 := (m.pairC 2 0 25 0 (by decide))
  have Z3904 := (m.pairC 2 1 25 0 (by decide))
  have Z3907 := (m.pairC 2 0 28 0 (by decide))
  have Z3908 := (m.pairC 2 1 28 0 (by decide))
  have Z3909 := (m.pairC 2 0 31 0 (by decide))
  have Z3910 := (m.pairC 2 1 31 0 (by decide))
  have Z3912 := (m.pairC 2 0 32 1 (by decide))
  have Z3913 := (m.pairC 2 1 32 0 (by decide))
  have Z3914 := (m.pairC 2 1 32 1 (by decide))
  have Z3915 := (m.pairC 2 0 35 0 (by decide))
  have Z3916 := (m.pairC 2 1 35 0 (by decide))
  have Z3920 := (m.pairC 2 1 38 1 (by decide))
  have Z3921 := (m.pairC 2 0 41 0 (by decide))
  have Z3922 := (m.pairC 2 1 41 0 (by decide))
  have Z3925 := (m.pairC 2 0 47 0 (by decide))
  have Z3926 := (m.pairC 2 1 47 0 (by decide))
  have Z3927 := (m.pairC 2 0 49 0 (by decide))
  have Z3928 := (m.pairC 2 1 49 0 (by decide))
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
  have Z3942 := (m.pairC 11 0 25 0 (by decide))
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
  have Z3962 := (m.pairC 13 0 25 0 (by decide))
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
  have Z3981 := (m.pairC 19 0 25 0 (by decide))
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
  have Z3999 := (m.pairC 21 0 25 0 (by decide))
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
  have Z4018 := (m.pairC 25 0 28 0 (by decide))
  have Z4019 := (m.pairC 25 0 31 0 (by decide))
  have Z4020 := (m.pairC 25 0 32 0 (by decide))
  have Z4021 := (m.pairC 25 0 32 1 (by decide))
  have Z4022 := (m.pairC 25 0 35 0 (by decide))
  have Z4023 := (m.pairC 25 0 38 0 (by decide))
  have Z4024 := (m.pairC 25 0 38 1 (by decide))
  have Z4025 := (m.pairC 25 0 41 0 (by decide))
  have Z4027 := (m.pairC 25 0 47 0 (by decide))
  have Z4028 := (m.pairC 25 0 49 0 (by decide))
  have Z4029 := (m.pairC 25 0 50 0 (by decide))
  have Z4030 := (m.pairC 25 0 55 0 (by decide))
  have Z4032 := (m.pairC 25 0 61 0 (by decide))
  have Z4033 := (m.pairC 25 0 62 0 (by decide))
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
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4084 := (m.pairC 32 1 38 1 (by decide))
  have Z4085 := (m.pairC 32 0 41 0 (by decide))
  have Z4086 := (m.pairC 32 1 41 0 (by decide))
  have Z4089 := (m.pairC 32 0 47 0 (by decide))
  have Z4090 := (m.pairC 32 1 47 0 (by decide))
  have Z4092 := (m.pairC 32 1 49 0 (by decide))
  have Z4094 := (m.pairC 32 1 50 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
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
  intro h30 h62 h64 h91 h92 h100 h107 h122 h124 h128
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u62 := negOk (f:=f) (i:=62) (fun eq => h62 ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u27 := (R u91 Z1341 91)
  have u94 := (R u30 Z1500 30)
  have u37 := Z1871
  have u101 := Z1872
  have u43 := (R u107 Z2170 107)
  have u57 := Z2912
  have u121 := Z2913
  have u123 := (R u124 (R u121 (R u107 Z3028 107) 121) 124)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2478315 := ⟨⟨⟨⟨⟨⟨(R u1 Z15 1),Z3826,(R u1 Z15 1),(R u1 Z15 1)⟩,Z901,Z1842,Z2793⟩,⟨⟨(R u7 (R Z317 u5 5) 7),Z3947,(R u7 (R Z317 u5 5) 7),(R u7 (R Z317 u5 5) 7)⟩,(R u30 Z1081 30),Z2135,(R u57 Z3010 57)⟩,⟨⟨Z490,Z4023,Z490,Z490⟩,(R u57 Z1254 57),Z2365,Z3352⟩,⟨⟨(R u71 Z748 71),Z4125,(R u71 Z748 71),(R u71 Z748 71)⟩,Z1568,(R Z2592 u122 122),Z3618⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3875,(R u1 Z39 1),(R u1 Z39 1)⟩,Z918,(R u101 Z1899 101),Z2821⟩,⟨⟨(R u7 Z344 7),Z3966,(R u7 Z344 7),(R u7 Z344 7)⟩,(R u7 Z1135 7),(R Z2168 u122 122),(R u128 Z3187 128)⟩,⟨⟨Z563,Z4058,Z563,Z563⟩,(R (R (R Z1336 u92 92) u94 94) u122 122),Z2385,Z3436⟩,⟨⟨Z787,Z4153,Z787,Z787⟩,Z1606,(R Z2645 u123 123),Z3665⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3903,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,Z977,(R u101 Z1938 101),(R Z2883 u64 64)⟩,⟨⟨(R u65 Z431 65),Z3985,(R u65 Z431 65),(R u65 Z431 65)⟩,Z1182,(R u124 (R u107 Z2252 107) 124),(R u128 Z3247 128)⟩,⟨⟨Z631,(R Z4077 u62 62),Z631,Z631⟩,Z1408,(R u128 Z2464 128),Z3514⟩,⟨(R u1 Z817 1),(R u37 (R u1 Z1677 1) 37),(R u124 Z2684 124),Z3739⟩⟩,⟨⟨⟨Z178,Z3927,Z178,Z178⟩,(R Z1018 u92 92),Z2052,(R u57 Z2924 57)⟩,⟨⟨Z472,Z4004,Z472,Z472⟩,Z1210,(R u101 Z2316 101),(R u128 Z3314 128)⟩,⟨⟨(R Z703 u94 94),(R Z4104 u100 100),(R Z703 u94 94),(R Z703 u94 94)⟩,(R u30 Z1501 30),Z2548,Z3569⟩,⟨Z873,Z1756,Z2753,Z3783⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3830,(R u65 Z19 65),(R u65 Z19 65)⟩,Z905,(R u37 Z1874 37),Z2797⟩,⟨⟨(R u71 Z322 71),Z3951,(R u71 Z322 71),(R u71 Z322 71)⟩,Z1105,Z2140,(R u57 Z3116 57)⟩,⟨⟨Z494,Z4028,Z494,Z494⟩,(R u121 Z1271 121),Z2370,Z3384⟩,⟨⟨Z764,Z4131,Z764,Z764⟩,Z1581,Z2615,Z3635⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3883,(R u65 Z64 65),(R u65 Z64 65)⟩,(R u91 Z945 91),(R u37 Z1906 37),Z2839⟩,⟨⟨(R u71 Z366 71),Z3970,(R u71 Z366 71),(R u71 Z366 71)⟩,(R u7 Z1146 7),(R u107 Z2211 107),Z3225⟩,⟨⟨Z571,(R Z4063 u62 62),Z571,Z571⟩,(R (R (R Z1340 u92 92) u94 94) u122 122),Z2432,Z3446⟩,⟨⟨Z796,Z4158,Z796,Z796⟩,Z1611,Z2650,Z3689⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3909,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,Z989,(R u37 (R u7 Z1962 7) 37),(R u128 Z2894 128)⟩,⟨⟨Z444,Z3989,Z444,Z444⟩,Z1191,(R u124 Z2261 124),(R u128 Z3293 128)⟩,⟨⟨(R Z651 u69 69),Z4085,(R Z651 u69 69),(R Z651 u69 69)⟩,(R u30 Z1450 30),(R u57 Z2493 57),Z3522⟩,⟨(R u65 Z843 65),(R u101 (R u65 Z1703 65) 101),Z2700,Z3758⟩⟩,⟨⟨⟨(R Z189 u100 100),Z3932,(R Z189 u100 100),(R Z189 u100 100)⟩,Z1023,(R u57 Z2074 57),(R u57 Z2928 57)⟩,⟨⟨Z478,Z4008,Z478,Z478⟩,Z1220,Z2329,Z3321⟩,⟨⟨(R u7 Z713 7),(R Z4109 u100 100),(R u7 Z713 7),(R u7 Z713 7)⟩,(R u30 Z1506 30),Z2560,Z3595⟩,⟨Z879,(R Z1761 u100 100),Z2765,Z3789⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3835,(R u65 Z25 65),(R u65 Z25 65)⟩,Z909,(R u37 (R Z1888 u5 5) 37),Z2802⟩,⟨⟨(R u71 Z331 71),Z3956,(R u71 Z331 71),(R u71 Z331 71)⟩,Z1115,Z2150,(R u121 Z3136 121)⟩,⟨⟨(R u91 Z525 91),Z4033,(R u91 Z525 91),(R u91 Z525 91)⟩,(R u121 Z1279 121),Z2374,Z3390⟩,⟨⟨Z770,Z4136,Z770,Z770⟩,(R u91 Z1590 91),Z2623,Z3652⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3895,(R u65 Z68 65),(R u65 Z68 65)⟩,(R u91 Z952 91),(R u37 Z1911 37),Z2858⟩,⟨⟨Z387,Z3975,Z387,Z387⟩,(R u71 Z1163 71),(R (R u107 Z2221 107) u123 123),Z3231⟩,⟨⟨(R Z596 u92 92),(R Z4067 u100 100),(R Z596 u92 92),(R Z596 u92 92)⟩,(R (R u91 Z1388 91) u92 92),Z2440,Z3491⟩,⟨⟨Z801,Z4164,Z801,Z801⟩,Z1623,Z2659,Z3707⟩⟩,⟨⟨⟨Z156,Z3914,Z156,Z156⟩,Z994,(R u101 (R u71 Z1997 71) 101),(R u57 Z2916 57)⟩,⟨⟨Z454,Z3994,Z454,Z454⟩,Z1198,(R u37 Z2278 37),(R u128 (R u124 Z3297 124) 128)⟩,⟨⟨Z679,Z4092,Z679,Z679⟩,Z1489,(R u121 Z2519 121),Z3545⟩,⟨(R u65 Z853 65),Z1724,Z2722,Z3762⟩⟩,⟨⟨⟨Z285,Z3938,Z285,Z285⟩,Z1051,(R u121 (R u107 Z2102 107) 121),(R u121 Z2941 121)⟩,⟨⟨Z482,Z4013,Z482,Z482⟩,Z1225,Z2342,Z3327⟩,⟨⟨(R u7 Z725 7),Z4114,(R u7 Z725 7),(R u7 Z725 7)⟩,(R u30 Z1514 30),Z2566,Z3603⟩,⟨Z885,(R Z1791 u43 43),Z2780,Z3803⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3854,(R u65 Z33 65),(R u65 Z33 65)⟩,Z913,(R u101 Z1892 101),Z2811⟩,⟨⟨(R u7 Z339 7),Z3961,(R u7 Z339 7),(R u7 Z339 7)⟩,(R Z1126 u94 94),Z2158,(R u121 Z3149 121)⟩,⟨⟨(R u107 (R u91 Z535 91) 107),(R Z4053 u100 100),(R u107 (R u91 Z535 91) 107),(R u107 (R u91 Z535 91) 107)⟩,(R u30 Z1300 30),Z2378,Z3430⟩,⟨⟨Z777,Z4148,Z777,Z777⟩,Z1595,Z2636,Z3658⟩⟩,⟨⟨⟨Z87,Z3899,Z87,Z87⟩,Z970,(R u101 Z1933 101),Z2869⟩,⟨⟨(R u65 Z422 65),Z3980,(R u65 Z422 65),(R u65 Z422 65)⟩,(R u71 Z1171 71),Z2236,(R Z3235 u64 64)⟩,⟨⟨(R Z620 u5 5),Z4072,(R Z620 u5 5),(R Z620 u5 5)⟩,(R (R (R u91 Z1392 91) u92 92) u123 123),(R Z2456 u64 64),Z3508⟩,⟨Z809,(R (R Z1653 u92 92) u94 94),(R u124 Z2675 124),Z3713⟩⟩,⟨⟨⟨Z160,Z3921,Z160,Z160⟩,Z1000,Z2025,(R u57 Z2920 57)⟩,⟨⟨Z460,Z3999,Z460,Z460⟩,Z1202,(R u101 Z2307 101),(R u128 Z3306 128)⟩,⟨⟨Z689,(R Z4099 u62 62),Z689,Z689⟩,(R Z1496 u94 94),(R u121 Z2532 121),Z3563⟩,⟨Z866,Z1732,(R u101 Z2740 101),Z3776⟩⟩,⟨⟨⟨Z293,Z3942,Z293,Z293⟩,Z1067,Z2122,(R (R (R u121 Z2945 121) u122 122) u123 123)⟩,⟨⟨Z486,Z4019,Z486,Z486⟩,(R u57 Z1242 57),Z2356,Z3335⟩,⟨⟨(R u71 Z740 71),Z4121,(R u71 Z740 71),(R u71 Z740 71)⟩,Z1553,Z2586,Z3614⟩,⟨Z894,Z1823,Z2788,Z3820⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z3827,(R u1 Z16 1),(R u1 Z16 1)⟩,Z902,Z1843,Z2794⟩,⟨⟨(R u71 Z319 71),(R Z3948 u100 100),(R u71 Z319 71),(R u71 Z319 71)⟩,(R u30 Z1087 30),Z2136,(R u128 (R u124 Z3095 124) 128)⟩,⟨⟨Z491,Z4024,Z491,Z491⟩,(R u121 (R u91 Z1265 91) 121),Z2366,Z3353⟩,⟨⟨(R u71 Z749 71),(R Z4128 u62 62),(R u71 Z749 71),(R u71 Z749 71)⟩,Z1569,(R Z2593 u122 122),Z3619⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3880,(R u1 Z45 1),(R u1 Z45 1)⟩,Z924,(R u101 Z1901 101),Z2824⟩,⟨⟨(R u71 Z362 71),Z3967,(R u71 Z362 71),(R u71 Z362 71)⟩,(R u7 Z1139 7),(R Z2169 u122 122),(R u128 Z3198 128)⟩,⟨⟨Z568,Z4059,Z568,Z568⟩,(R (R (R Z1337 u92 92) u94 94) u122 122),Z2392,Z3437⟩,⟨⟨Z788,Z4154,Z788,Z788⟩,(R u30 Z1607 30),(R Z2646 u123 123),Z3666⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3904,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,Z980,(R u101 Z1939 101),(R Z2884 u64 64)⟩,⟨⟨Z436,Z3986,Z436,Z436⟩,Z1186,(R u107 Z2253 107),Z3252⟩,⟨⟨Z635,Z4078,Z635,Z635⟩,Z1411,(R u128 Z2471 128),Z3515⟩,⟨(R u1 Z825 1),(R u37 (R u1 Z1678 1) 37),(R u124 Z2688 124),Z3742⟩⟩,⟨⟨⟨Z179,Z3928,Z179,Z179⟩,(R Z1020 u92 92),Z2053,(R u57 Z2925 57)⟩,⟨⟨Z473,(R Z4005 u100 100),Z473,Z473⟩,Z1212,(R u101 Z2317 101),Z3317⟩,⟨⟨(R Z704 u94 94),(R Z4105 u100 100),(R Z704 u94 94),(R Z704 u94 94)⟩,(R u30 Z1502 30),Z2551,Z3570⟩,⟨Z875,Z1757,Z2754,Z3784⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3831,(R u65 Z21 65),(R u65 Z21 65)⟩,Z906,(R u37 Z1876 37),Z2798⟩,⟨⟨(R u71 Z327 71),Z3953,(R u71 Z327 71),(R u71 Z327 71)⟩,Z1106,Z2141,(R u57 Z3117 57)⟩,⟨⟨(R (R Z519 u27 27) u43 43),Z4029,(R (R Z519 u27 27) u43 43),(R (R Z519 u27 27) u43 43)⟩,(R u121 (R u91 Z1274 91) 121),Z2371,Z3385⟩,⟨⟨Z765,Z4133,Z765,Z765⟩,Z1582,Z2616,Z3644⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3884,(R u65 Z65 65),(R u65 Z65 65)⟩,Z947,(R u37 Z1907 37),Z2850⟩,⟨⟨(R u71 Z368 71),Z3971,(R u71 Z368 71),(R u71 Z368 71)⟩,(R u7 Z1149 7),(R (R u107 Z2217 107) u123 123),Z3227⟩,⟨⟨Z572,Z4064,Z572,Z572⟩,(R u91 Z1378 91),Z2435,Z3469⟩,⟨⟨Z797,(R Z4160 u62 62),Z797,Z797⟩,Z1614,Z2651,Z3690⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3910,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,Z991,(R u37 (R u7 Z1971 7) 37),Z2908⟩,⟨⟨Z450,Z3990,Z450,Z450⟩,Z1193,(R u124 Z2265 124),(R u128 Z3294 128)⟩,⟨⟨Z652,Z4086,Z652,Z652⟩,Z1473,(R u57 Z2497 57),Z3524⟩,⟨(R u65 Z845 65),(R u101 (R u65 Z1704 65) 101),(R u37 Z2703 37),Z3759⟩⟩,⟨⟨⟨(R Z190 u100 100),(R Z3935 u62 62),(R Z190 u100 100),(R Z190 u100 100)⟩,(R Z1044 u5 5),(R u121 (R u107 Z2093 107) 121),(R u57 Z2929 57)⟩,⟨⟨Z479,Z4010,Z479,Z479⟩,Z1221,Z2330,Z3322⟩,⟨⟨(R u7 Z716 7),(R Z4110 u100 100),(R u7 Z716 7),(R u7 Z716 7)⟩,(R u30 Z1508 30),Z2562,Z3599⟩,⟨Z880,(R Z1762 u100 100),Z2766,Z3791⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3837,(R u65 Z26 65),(R u65 Z26 65)⟩,Z910,(R u101 Z1889 101),Z2806⟩,⟨⟨(R u71 Z332 71),(R Z3958 u62 62),(R u71 Z332 71),(R u71 Z332 71)⟩,Z1118,Z2152,(R u121 Z3137 121)⟩,⟨⟨(R u107 Z526 107),Z4050,(R u107 Z526 107),(R u107 Z526 107)⟩,(R u121 Z1280 121),Z2375,Z3424⟩,⟨⟨Z771,(R Z4138 u62 62),Z771,Z771⟩,(R u91 Z1591 91),Z2626,Z3653⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3896,(R u65 Z69 65),(R u65 Z69 65)⟩,(R u91 Z958 91),(R u37 Z1913 37),Z2859⟩,⟨⟨(R u65 Z415 65),Z3976,(R u65 Z415 65),(R u65 Z415 65)⟩,(R u71 Z1165 71),(R (R u107 Z2222 107) u123 123),(R Z3232 u64 64)⟩,⟨⟨(R Z597 u92 92),Z4068,(R Z597 u92 92),(R Z597 u92 92)⟩,(R (R (R u91 Z1389 91) u92 92) u123 123),Z2442,Z3495⟩,⟨⟨Z802,(R Z4167 u62 62),Z802,Z802⟩,(R Z1631 u64 64),Z2660,Z3708⟩⟩,⟨⟨⟨Z157,(R Z3915 u100 100),Z157,Z157⟩,Z995,(R u101 (R u71 Z1999 71) 101),(R u57 Z2917 57)⟩,⟨⟨Z455,Z3995,Z455,Z455⟩,Z1199,(R u37 Z2281 37),(R u128 (R u124 Z3301 124) 128)⟩,⟨⟨Z680,Z4094,Z680,Z680⟩,Z1493,(R u121 Z2523 121),Z3547⟩,⟨(R u65 Z856 65),Z1726,(R u101 Z2729 101),Z3763⟩⟩,⟨⟨⟨Z287,Z3939,Z287,Z287⟩,Z1054,(R u121 (R u107 Z2106 107) 121),(R u121 Z2942 121)⟩,⟨⟨Z483,(R Z4015 u62 62),Z483,Z483⟩,Z1232,Z2344,Z3328⟩,⟨⟨(R u71 Z733 71),Z4115,(R u71 Z733 71),(R u71 Z733 71)⟩,(R u30 Z1517 30),Z2567,Z3604⟩,⟨Z890,(R Z1814 u100 100),Z2783,Z3806⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3861,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,Z914,(R u101 Z1895 101),Z2813⟩,⟨⟨(R u7 Z340 7),Z3962,(R u7 Z340 7),(R u7 Z340 7)⟩,(R Z1127 u94 94),(R Z2164 u122 122),(R u121 Z3150 121)⟩,⟨⟨(R u107 (R u91 Z538 91) 107),Z4054,(R u107 (R u91 Z538 91) 107),(R u107 (R u91 Z538 91) 107)⟩,Z1302,Z2379,Z3432⟩,⟨⟨Z778,Z4149,Z778,Z778⟩,(R u91 Z1597 91),(R Z2641 u123 123),Z3660⟩⟩,⟨⟨⟨Z88,Z3900,Z88,Z88⟩,Z971,(R u101 Z1934 101),Z2878⟩,⟨⟨(R u65 Z424 65),Z3981,(R u65 Z424 65),(R u65 Z424 65)⟩,(R u71 Z1172 71),Z2238,(R Z3236 u64 64)⟩,⟨⟨(R Z621 u5 5),Z4073,(R Z621 u5 5),(R Z621 u5 5)⟩,(R (R u91 Z1393 91) u123 123),(R Z2458 u64 64),Z3509⟩,⟨Z810,Z1659,Z2677,Z3715⟩⟩,⟨⟨⟨Z161,Z3922,Z161,Z161⟩,Z1002,Z2028,(R u57 Z2921 57)⟩,⟨⟨Z467,Z4001,Z467,Z467⟩,Z1203,(R u101 Z2310 101),(R u128 (R u124 Z3307 124) 128)⟩,⟨⟨(R Z699 u94 94),(R Z4100 u62 62),(R Z699 u94 94),(R Z699 u94 94)⟩,(R Z1497 u94 94),Z2537,Z3564⟩,⟨Z868,Z1734,(R u101 Z2742 101),Z3778⟩⟩,⟨⟨⟨(R Z295 u69 69),Z3944,(R Z295 u69 69),(R Z295 u69 69)⟩,(R Z1072 u69 69),Z2124,(R u57 Z2954 57)⟩,⟨⟨Z487,Z4020,Z487,Z487⟩,(R u57 Z1244 57),Z2359,Z3337⟩,⟨⟨(R u71 Z742 71),Z4122,(R u71 Z742 71),(R u71 Z742 71)⟩,Z1557,(R Z2588 u122 122),Z3615⟩,⟨Z895,Z1831,Z2790,Z3821⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z17 1),Z3828,(R u1 Z17 1),(R u1 Z17 1)⟩,Z903,Z1844,Z2795⟩,⟨⟨(R u71 Z320 71),Z3949,(R u71 Z320 71),(R u71 Z320 71)⟩,Z1099,Z2138,(R u124 (R (R (R Z3102 u92 92) u122 122) u123 123) 124)⟩,⟨⟨Z492,Z4025,Z492,Z492⟩,(R u121 Z1268 121),Z2367,Z3376⟩,⟨⟨(R u71 Z751 71),(R Z4129 u62 62),(R u71 Z751 71),(R u71 Z751 71)⟩,(R Z1574 u27 27),Z2594,Z3620⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3881,(R u65 Z62 65),(R u65 Z62 65)⟩,(R Z938 u27 27),(R u101 (R Z1904 u69 69) 101),Z2829⟩,⟨⟨(R u71 Z363 71),(R Z3968 u100 100),(R u71 Z363 71),(R u71 Z363 71)⟩,(R u7 Z1143 7),(R u107 Z2198 107),(R (R Z3209 u94 94) u122 122)⟩,⟨⟨Z569,Z4060,Z569,Z569⟩,(R (R Z1338 u92 92) u122 122),(R u107 Z2409 107),Z3439⟩,⟨⟨Z790,(R Z4156 u62 62),Z790,Z790⟩,(R u30 Z1608 30),Z2647,Z3670⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3907,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,Z982,(R u101 Z1941 101),(R Z2885 u64 64)⟩,⟨⟨Z440,(R Z3987 u100 100),Z440,Z440⟩,Z1187,(R u124 (R u107 Z2255 107) 124),(R Z3263 u123 123)⟩,⟨⟨Z644,(R Z4080 u100 100),Z644,Z644⟩,Z1447,Z2488,Z3519⟩,⟨Z833,(R u101 (R u65 Z1692 65) 101),(R u124 Z2691 124),Z3746⟩⟩,⟨⟨⟨Z181,Z3930,Z181,Z181⟩,(R Z1021 u92 92),Z2064,(R u57 Z2926 57)⟩,⟨⟨Z476,Z4006,Z476,Z476⟩,Z1213,(R u101 Z2320 101),Z3318⟩,⟨⟨Z705,(R Z4107 u100 100),Z705,Z705⟩,(R u30 Z1503 30),Z2557,Z3589⟩,⟨Z877,Z1758,Z2757,Z3786⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3832,(R u65 Z22 65),(R u65 Z22 65)⟩,Z907,(R u37 Z1882 37),Z2799⟩,⟨⟨(R u71 Z328 71),Z3954,(R u71 Z328 71),(R u71 Z328 71)⟩,Z1109,Z2142,(R u57 Z3118 57)⟩,⟨⟨(R u91 Z522 91),Z4030,(R u91 Z522 91),(R u91 Z522 91)⟩,(R u121 (R u91 Z1276 91) 121),Z2372,Z3386⟩,⟨⟨Z768,Z4134,Z768,Z768⟩,(R u91 Z1584 91),Z2618,Z3645⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3885,(R u65 Z66 65),(R u65 Z66 65)⟩,(R u91 Z948 91),(R u37 Z1908 37),Z2856⟩,⟨⟨(R u71 Z369 71),Z3973,(R u71 Z369 71),(R u71 Z369 71)⟩,Z1151,(R (R u107 Z2219 107) u123 123),Z3229⟩,⟨⟨Z577,Z4065,Z577,Z577⟩,(R u91 Z1381 91),Z2437,Z3479⟩,⟨⟨Z798,Z4161,Z798,Z798⟩,(R u30 Z1617 30),Z2653,Z3691⟩⟩,⟨⟨⟨Z141,Z3912,Z141,Z141⟩,Z992,(R u37 (R u7 Z1973 7) 37),(R u57 Z2914 57)⟩,⟨⟨Z452,Z3992,Z452,Z452⟩,Z1195,(R u124 Z2268 124),(R u128 (R u124 Z3295 124) 128)⟩,⟨⟨(R u30 Z664 30),Z4089,(R u30 Z664 30),(R u30 Z664 30)⟩,Z1487,(R u57 Z2499 57),Z3528⟩,⟨(R u65 Z847 65),Z1712,(R u37 Z2710 37),Z3760⟩⟩,⟨⟨⟨Z247,(R Z3936 u62 62),Z247,Z247⟩,(R Z1046 u5 5),(R u121 Z2096 121),(R u121 Z2939 121)⟩,⟨⟨Z480,Z4011,Z480,Z480⟩,Z1222,Z2333,Z3324⟩,⟨⟨(R u7 Z722 7),(R (R Z4112 u62 62) u100 100),(R u7 Z722 7),(R u7 Z722 7)⟩,(R u30 Z1511 30),Z2563,Z3601⟩,⟨Z882,Z1765,Z2769,Z3792⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3839,(R u65 Z31 65),(R u65 Z31 65)⟩,Z911,(R u101 Z1890 101),Z2808⟩,⟨⟨(R u71 (R Z333 u69 69) 71),Z3959,(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,(R Z1123 u94 94),Z2154,(R u121 Z3138 121)⟩,⟨⟨(R u107 (R u91 Z529 91) 107),Z4051,(R u107 (R u91 Z529 91) 107),(R u107 (R u91 Z529 91) 107)⟩,Z1288,Z2376,Z3425⟩,⟨⟨Z774,Z4139,Z774,Z774⟩,(R u91 Z1592 91),Z2630,Z3654⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3897,(R u65 Z70 65),(R u65 Z70 65)⟩,(R u91 Z961 91),Z1931,Z2863⟩,⟨⟨(R u65 Z418 65),(R Z3978 u62 62),(R u65 Z418 65),(R u65 Z418 65)⟩,(R u71 Z1167 71),Z2223,(R Z3233 u64 64)⟩,⟨⟨(R Z598 u92 92),Z4069,(R Z598 u92 92),(R Z598 u92 92)⟩,(R (R (R u91 Z1390 91) u92 92) u123 123),Z2444,Z3500⟩,⟨Z807,(R u128 Z1641 128),Z2663,Z3710⟩⟩,⟨⟨⟨Z158,(R Z3916 u100 100),Z158,Z158⟩,Z996,(R u101 (R u71 Z2000 71) 101),(R u57 Z2918 57)⟩,⟨⟨Z456,(R Z3997 u62 62),Z456,Z456⟩,Z1200,Z2299,(R u128 (R u124 Z3302 124) 128)⟩,⟨⟨Z682,Z4095,Z682,Z682⟩,(R Z1494 u94 94),(R u121 Z2525 121),Z3550⟩,⟨Z859,Z1727,(R u101 Z2732 101),Z3764⟩⟩,⟨⟨⟨Z289,Z3940,Z289,Z289⟩,Z1058,(R u121 Z2109 121),(R u121 Z2943 121)⟩,⟨⟨Z484,Z4016,Z484,Z484⟩,Z1233,(R Z2353 u62 62),Z3331⟩,⟨⟨(R u71 Z736 71),Z4118,(R u71 Z736 71),(R u71 Z736 71)⟩,(R (R u30 Z1524 30) u62 62),Z2570,Z3610⟩,⟨Z891,Z1819,Z2784,Z3810⟩⟩⟩,⟨⟨⟨⟨Z35,Z3866,Z35,Z35⟩,Z916,(R u101 Z1896 101),Z2815⟩,⟨⟨(R u7 Z341 7),Z3964,(R u7 Z341 7),(R u7 Z341 7)⟩,(R Z1128 u94 94),(R Z2166 u122 122),Z3155⟩,⟨⟨Z546,Z4055,Z546,Z546⟩,(R u30 Z1305 30),Z2381,Z3433⟩,⟨⟨Z779,(R Z4151 u62 62),Z779,Z779⟩,(R u91 Z1598 91),(R Z2642 u123 123),Z3661⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3901,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,Z973,(R u101 Z1936 101),(R Z2880 u64 64)⟩,⟨⟨(R u65 Z428 65),Z3983,(R u65 Z428 65),(R u65 Z428 65)⟩,(R u71 Z1174 71),Z2241,(R u128 Z3240 128)⟩,⟨⟨Z628,Z4074,Z628,Z628⟩,Z1405,(R Z2460 u64 64),Z3510⟩,⟨Z811,(R u37 (R u1 Z1666 1) 37),(R u124 Z2678 124),Z3733⟩⟩,⟨⟨⟨Z163,Z3925,Z163,Z163⟩,Z1006,Z2031,(R u57 Z2922 57)⟩,⟨⟨Z469,Z4002,Z469,Z469⟩,Z1205,(R u101 Z2311 101),(R u128 (R u124 Z3308 124) 128)⟩,⟨⟨(R Z701 u94 94),Z4101,(R Z701 u94 94),(R Z701 u94 94)⟩,(R Z1498 u94 94),Z2541,Z3566⟩,⟨Z869,Z1735,(R u101 Z2745 101),Z3780⟩⟩,⟨⟨⟨(R u7 Z304 7),Z3945,(R u7 Z304 7),(R u7 Z304 7)⟩,(R Z1075 u69 69),Z2126,(R u57 Z2955 57)⟩,⟨⟨Z488,Z4021,Z488,Z488⟩,(R u57 Z1245 57),Z2361,Z3339⟩,⟨⟨(R u71 Z745 71),Z4123,(R u71 Z745 71),(R u71 Z745 71)⟩,Z1562,(R Z2589 u122 122),Z3616⟩,⟨Z897,Z1839,Z2791,Z3823⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3829,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z904,(R u37 Z1873 37),Z2796⟩,⟨⟨(R u71 Z321 71),Z3950,(R u71 Z321 71),(R u71 Z321 71)⟩,Z1103,Z2139,Z3105⟩,⟨⟨Z493,Z4027,Z493,Z493⟩,(R u121 Z1270 121),Z2368,Z3382⟩,⟨⟨Z758,Z4130,Z758,Z758⟩,(R u91 Z1580 91),Z2613,Z3632⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3882,(R u65 Z63 65),(R u65 Z63 65)⟩,(R Z943 u27 27),Z1905,Z2833⟩,⟨⟨(R u71 Z365 71),Z3969,(R u71 Z365 71),(R u71 Z365 71)⟩,(R u7 Z1145 7),(R u107 Z2205 107),Z3211⟩,⟨⟨Z570,Z4061,Z570,Z570⟩,(R (R Z1339 u94 94) u122 122),(R u107 Z2420 107),Z3443⟩,⟨⟨Z795,Z4157,Z795,Z795⟩,(R u30 Z1609 30),Z2648,Z3675⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3908,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,Z986,Z1957,(R u128 Z2887 128)⟩,⟨⟨Z443,Z3988,Z443,Z443⟩,Z1189,(R u124 (R u107 Z2259 107) 124),(R u128 (R u124 Z3291 124) 128)⟩,⟨⟨(R Z647 u69 69),Z4084,(R Z647 u69 69),(R Z647 u69 69)⟩,(R u30 Z1449 30),(R u57 Z2490 57),Z3521⟩,⟨(R u65 Z840 65),(R u101 (R u65 Z1698 65) 101),(R Z2696 u100 100),Z3756⟩⟩,⟨⟨⟨Z184,Z3931,Z184,Z184⟩,(R Z1022 u92 92),(R u57 Z2070 57),(R u57 Z2927 57)⟩,⟨⟨Z477,Z4007,Z477,Z477⟩,Z1219,Z2325,Z3319⟩,⟨⟨(R u7 Z710 7),(R Z4108 u100 100),(R u7 Z710 7),(R u7 Z710 7)⟩,(R u30 Z1505 30),Z2559,Z3591⟩,⟨Z878,(R Z1760 u100 100),Z2760,Z3787⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3833,(R u65 Z23 65),(R u65 Z23 65)⟩,Z908,(R u37 Z1885 37),Z2800⟩,⟨⟨(R u71 Z330 71),Z3955,(R u71 Z330 71),(R u71 Z330 71)⟩,Z1112,Z2143,(R u121 Z3132 121)⟩,⟨⟨(R u107 Z523 107),(R Z4032 u62 62),(R u107 Z523 107),(R u107 Z523 107)⟩,(R u121 (R u91 Z1277 91) 121),Z2373,Z3388⟩,⟨⟨Z769,Z4135,Z769,Z769⟩,(R u91 Z1585 91),Z2619,Z3651⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3886,(R u65 Z67 65),(R u65 Z67 65)⟩,Z950,(R u37 Z1910 37),Z2857⟩,⟨⟨Z386,Z3974,Z386,Z386⟩,(R u71 Z1158 71),(R (R u107 Z2220 107) u123 123),Z3230⟩,⟨⟨(R Z595 u92 92),Z4066,(R Z595 u92 92),(R Z595 u92 92)⟩,(R u91 Z1384 91),Z2439,Z3486⟩,⟨⟨Z799,(R Z4163 u62 62),Z799,Z799⟩,(R u30 Z1620 30),Z2654,Z3692⟩⟩,⟨⟨⟨Z155,Z3913,Z155,Z155⟩,Z993,(R u37 (R u7 Z1974 7) 37),(R u57 Z2915 57)⟩,⟨⟨Z453,Z3993,Z453,Z453⟩,Z1197,Z2276,(R u128 (R u124 Z3296 124) 128)⟩,⟨⟨(R u30 Z671 30),Z4090,(R u30 Z671 30),(R u30 Z671 30)⟩,Z1488,(R u121 Z2516 121),Z3540⟩,⟨(R u65 Z849 65),Z1723,(R u37 Z2716 37),Z3761⟩⟩,⟨⟨⟨(R Z268 u5 5),Z3937,(R Z268 u5 5),(R Z268 u5 5)⟩,(R Z1047 u5 5),(R u121 Z2100 121),(R u121 Z2940 121)⟩,⟨⟨Z481,Z4012,Z481,Z481⟩,Z1224,Z2340,Z3325⟩,⟨⟨(R u7 Z723 7),(R Z4113 u100 100),(R u7 Z723 7),(R u7 Z723 7)⟩,(R u30 Z1512 30),Z2565,Z3602⟩,⟨Z884,(R Z1787 u43 43),(R Z2778 u62 62),Z3801⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3840,(R u65 Z32 65),(R u65 Z32 65)⟩,Z912,(R u101 Z1891 101),Z2810⟩,⟨⟨Z334,Z3960,Z334,Z334⟩,(R Z1124 u94 94),Z2156,(R u121 Z3144 121)⟩,⟨⟨(R u91 Z531 91),Z4052,(R u91 Z531 91),(R u91 Z531 91)⟩,(R u30 Z1293 30),Z2377,Z3427⟩,⟨⟨Z776,Z4147,Z776,Z776⟩,Z1594,Z2632,Z3656⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3898,(R u65 Z71 65),(R u65 Z71 65)⟩,Z966,(R u101 Z1932 101),Z2866⟩,⟨⟨(R u65 Z421 65),Z3979,(R u65 Z421 65),(R u65 Z421 65)⟩,(R u71 Z1169 71),Z2234,(R Z3234 u64 64)⟩,⟨⟨Z599,Z4070,Z599,Z599⟩,(R (R (R u91 Z1391 91) u92 92) u123 123),Z2453,Z3501⟩,⟨Z808,(R u128 Z1642 128),Z2666,Z3712⟩⟩,⟨⟨⟨Z159,Z3920,Z159,Z159⟩,Z999,Z2022,(R u57 Z2919 57)⟩,⟨⟨Z459,Z3998,Z459,Z459⟩,Z1201,(R u101 Z2304 101),(R u128 (R u124 Z3303 124) 128)⟩,⟨⟨Z685,Z4096,Z685,Z685⟩,(R Z1495 u94 94),(R u121 Z2529 121),Z3551⟩,⟨Z864,Z1729,(R u101 Z2736 101),Z3775⟩⟩,⟨⟨⟨Z290,Z3941,Z290,Z290⟩,Z1060,Z2117,(R u121 Z2944 121)⟩,⟨⟨Z485,Z4018,Z485,Z485⟩,Z1235,(R Z2354 u62 62),Z3333⟩,⟨⟨(R u71 Z739 71),Z4119,(R u71 Z739 71),(R u71 Z739 71)⟩,(R (R u30 Z1525 30) u62 62),Z2583,Z3613⟩,⟨Z892,Z1822,Z2786,Z3818⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3868,(R u1 Z38 1),(R u1 Z38 1)⟩,Z917,(R u101 Z1898 101),Z2817⟩,⟨⟨(R u7 Z342 7),Z3965,(R u7 Z342 7),(R u7 Z342 7)⟩,Z1129,(R Z2167 u122 122),(R u128 Z3186 128)⟩,⟨⟨Z560,Z4056,Z560,Z560⟩,Z1312,Z2382,Z3434⟩,⟨⟨Z785,Z4152,Z785,Z785⟩,Z1603,(R Z2644 u123 123),Z3663⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3902,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,Z976,(R u101 Z1937 101),(R Z2881 u64 64)⟩,⟨⟨(R u65 Z430 65),Z3984,(R u65 Z430 65),(R u65 Z430 65)⟩,(R u71 Z1175 71),(R u107 Z2250 107),(R u128 Z3246 128)⟩,⟨⟨Z629,Z4075,Z629,Z629⟩,Z1406,(R Z2461 u64 64),Z3512⟩,⟨(R u1 Z814 1),(R u37 (R u1 Z1672 1) 37),(R u124 Z2682 124),Z3735⟩⟩,⟨⟨⟨Z164,Z3926,Z164,Z164⟩,(R Z1017 u92 92),Z2034,(R u57 Z2923 57)⟩,⟨⟨Z470,Z4003,Z470,Z470⟩,Z1209,(R u101 Z2313 101),(R u128 (R u124 Z3309 124) 128)⟩,⟨⟨(R Z702 u94 94),Z4102,(R Z702 u94 94),(R Z702 u94 94)⟩,Z1499,Z2545,Z3568⟩,⟨Z871,Z1755,Z2748,Z3782⟩⟩,⟨⟨⟨(R u7 Z314 7),Z3946,(R u7 Z314 7),(R u7 Z314 7)⟩,Z1076,Z2132,(R u57 Z2956 57)⟩,⟨⟨Z489,(R Z4022 u100 100),Z489,Z489⟩,(R u57 Z1253 57),Z2362,Z3351⟩,⟨⟨(R u71 Z746 71),Z4124,(R u71 Z746 71),(R u71 Z746 71)⟩,Z1563,(R Z2591 u122 122),Z3617⟩,⟨Z899,Z1840,Z2792,Z3824⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
