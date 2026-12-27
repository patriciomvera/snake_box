import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H1_R1_H1_R1_H1_R1_H3_R1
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
private def s2449824 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 138548935098396) (lf 155653) (lf 155653)) (lf 125906229469349) (lf 1630279) (lf 68726792478821)) (node (node (lf 5436088337) (lf 125357748158536) (lf 5436088337) (lf 5436088337)) (lf 102816082665643) (lf 48933972369429) (lf 17114587327)) (node (lf 100615985504407) (lf 1387137825643986964) (lf 6241869851) (lf 3522857)) (node (lf 10671579287) (lf 106115557187765) (lf 1013430876934635680) (lf 3318163))) (node (node (node (lf 13221568645) (lf 109962706092076) (lf 13221568645) (lf 13221568645)) (lf 56628540153895) (lf 128107668906183) (lf 1067481769849749676)) (node (node (lf 10403111059) (lf 139652339056726) (lf 10403111059) (lf 10403111059)) (lf 130304812884133) (lf 120960574849172) (lf 3318163)) (node (lf 10330573015638421454856) (lf 11437512784544503578662) (lf 68725718556749) (lf 3522869)) (node (lf 123705863954589) (lf 1564735) (lf 13134568226422339960868) (lf 3211631))) (node (node (node (lf 40134926082057) (lf 138550545711156) (lf 40134926082057) (lf 40134926082057)) (lf 22542605918217) (lf 1925325) (lf 679987)) (node (lf 83418980732527781374738436) (lf 16040468655) (lf 999917878962077846) (lf 3260687)) (node (lf 32437673631771) (lf 101717107875993) (lf 139103322218653) (lf 3547567)) (node (lf 2886000675) (lf 140200551833775) (lf 108203214755541699262988326) (lf 3219847))) (node (node (node (lf 774704907479523460) (lf 125356808634426) (lf 774704907479523460) (lf 774704907479523460)) (lf 128105521160357) (lf 15906480269) (lf 2089179)) (node (lf 6641530511650192507012) (lf 106114751733905) (lf 53332287234073) (lf 3244315)) (node (lf 121508719763613) (lf 35738222026781) (lf 1008928926708973726) (lf 3473749)) (node (lf 55528088969221) (lf 1613893) (lf 7047258185) (lf 105563317338136)))) (node (node (node (node (lf 1335429) (lf 105564391079976) (lf 1335429) (lf 1335429)) (lf 125905692565637) (lf 179227241136199) (lf 68726792429613)) (node (node (lf 10805715081) (lf 139651399532616) (lf 10805715081) (lf 10805715081)) (lf 1053944579064422562) (lf 12544200349672429731908) (lf 1040449)) (node (lf 118209782145171) (lf 103915996881045) (lf 14967087323) (lf 3375405)) (node (lf 14966841503) (lf 139100906021045) (lf 7181492323) (lf 3375461))) (node (node (node (lf 11074183301) (lf 126455380754476) (lf 11074183301) (lf 11074183301)) (lf 96218610196643) (lf 128107668971721) (lf 1648378493627318318)) (node (node (lf 46730922074131) (lf 138553498501216) (lf 46730922074131) (lf 46730922074131)) (lf 8707709974640019669132) (lf 52232775721031) (lf 3416479)) (node (lf 88520954929289) (lf 93696104730988573316399126) (lf 105181121531399715726983244) (lf 3473719)) (node (lf 88521223381137) (lf 69823216705591) (lf 1062977070777794724) (lf 3359091))) (node (node (node (lf 92919001325701) (lf 109963377180726) (lf 92919001325701) (lf 92919001325701)) (lf 10920940892388331929636) (lf 6241755205) (lf 974935)) (node (lf 99516339626131) (lf 16040452263) (lf 5973401685) (lf 3178773)) (node (lf 10404368998033204142098) (lf 106115288604825) (lf 9298167940976811344028) (lf 3260743)) (node (lf 93469629776035) (lf 35738356162593) (lf 130857454854342) (lf 3441021))) (node (node (node (lf 385041) (lf 139650460008506) (lf 385041) (lf 385041)) (lf 8560081976655523119240) (lf 123709085556937) (lf 2072701)) (node (lf 30238247673875) (lf 3959857203) (lf 123709622509781) (lf 3440925)) (node (lf 8117288054694580748428) (lf 33539064438813) (lf 106389051217826615441096736) (lf 3408215)) (node (lf 55528894275589) (lf 55531042021381) (lf 128108608659657) (lf 123155503644696)))) (node (node (node (node (lf 872488965) (lf 125355600674856) (lf 872488965) (lf 872488965)) (lf 8412490009117514285188) (lf 15436792007) (lf 139104127639781)) (node (node (lf 14027071633) (lf 126458065109076) (lf 14027071633) (lf 14027071633)) (lf 59927477723179) (lf 12544200349672429617172) (lf 1729451534465105984)) (node (lf 963870386419859607) (lf 101167217803412) (lf 53332555817045) (lf 3359023)) (node (lf 18143888220177) (lf 139101174472885) (lf 57731139264581) (lf 3506533))) (node (node (node (lf 13745036271621) (lf 102266661453876) (lf 13745036271621) (lf 13745036271621)) (lf 127005338443943) (lf 8560226109437932765320) (lf 139654017663206)) (node (node (lf 29139004497941) (lf 138553766936676) (lf 29139004497941) (lf 29139004497941)) (lf 3154468903) (lf 103367511432038939215151174) (lf 3514795)) (node (lf 119309428007061) (lf 104465954168982) (lf 123709890977949) (lf 3391803)) (node (lf 123708011454621) (lf 106115691405471) (lf 1892455) (lf 3252619))) (node (node (node (lf 110512261177481) (lf 126456051843126) (lf 110512261177481) (lf 110512261177481)) (lf 97318121824421) (lf 14832771277) (lf 7986798647)) (node (lf 99516339658901) (lf 26941189365801) (lf 5973401625) (lf 3277079)) (node (lf 981886983818403986) (lf 33539064422427) (lf 53332690034775) (lf 3195211)) (node (lf 29140078338083) (lf 106115557171361) (lf 130857387475110) (lf 3441023))) (node (node (node (lf 1433759) (lf 123158187999296) (lf 1433759) (lf 1433759)) (lf 1400875) (lf 114912656949392) (lf 16980484317)) (node (lf 47832446984211) (lf 3691405347) (lf 123709622509721) (lf 3178785)) (node (lf 4228128799) (lf 35738221977629) (lf 123710025179297) (lf 3539287)) (node (lf 125905424130211) (lf 125908377215173) (lf 128108541542600) (lf 139648178307096)))) (node (node (node (node (lf 2483200005) (lf 98967589650476) (lf 2483200005) (lf 2483200005)) (lf 30239321546787) (lf 57729259970569) (lf 139104127590573)) (node (node (lf 1812111379) (lf 123159664394326) (lf 1812111379) (lf 1812111379)) (lf 97318390292645) (lf 121510330671253) (lf 3219847)) (node (lf 13745439023113) (lf 30239992635415) (lf 68725987057749) (lf 3391797)) (node (lf 87046201075363972919820304) (lf 103915996946589) (lf 13134568226422340206660) (lf 3424615))) (node (node (node (lf 40134925950981) (lf 123157382692916) (lf 40134925950981) (lf 40134925950981)) (lf 819750800968704162) (lf 876621) (lf 974931)) (node (node (lf 46732801155093) (lf 139653412798566) (lf 46732801155093) (lf 46732801155093)) (lf 91277957943850287122169894) (lf 122060287959238) (lf 3227913)) (node (lf 7969822186296669536392) (lf 106115288719541) (lf 139103322218709) (lf 3277119)) (node (lf 123708011454609) (lf 140200686117047) (lf 61029808365607) (lf 3473785))) (node (node (node (lf 24740957921293) (lf 109963645616186) (lf 24740957921293) (lf 24740957921293)) (lf 97318121824393) (lf 15906480325) (lf 2072811)) (node (lf 117110136316053) (lf 106114751783085) (lf 5973385289) (lf 3408153)) (node (lf 85835946946058649289785356) (lf 11584825526706189451290) (lf 140202833862871) (lf 3195219)) (node (lf 24741763391493) (lf 869299194305118368) (lf 57731273498665) (lf 92369177608216))) (node (node (node (lf 2214731785) (lf 138551351017536) (lf 2214731785) (lf 2214731785)) (lf 10994520702001000833058) (lf 5704933395) (lf 8523735135)) (node (lf 10256777044239291965458) (lf 33538661720085) (lf 119311307448473) (lf 3260711)) (node (lf 6375858207) (lf 33538661785629) (lf 8302034753247350751392) (lf 3277149)) (node (lf 99517413531813) (lf 125908377182341) (lf 7449960491) (lf 109961632350236))))) (node (node (node (node (node (lf 286725) (lf 94569274638376) (lf 286725) (lf 286725)) (lf 125905424130181) (lf 56630687899719) (lf 59930565189677)) (node (node (lf 5436219409) (lf 126457259802696) (lf 5436219409) (lf 5436219409)) (lf 129204227498147) (lf 46734814781461) (lf 140203706269886)) (node (lf 118208171548823) (lf 11363464594523139899412) (lf 6376087579) (lf 3195179)) (node (lf 12819095707) (lf 106115557187757) (lf 6913040483) (lf 3408225))) (node (node (node (lf 10000375941) (lf 116559775957036) (lf 10000375941) (lf 10000375941)) (lf 30239724199971) (lf 128107132035269) (lf 1135037413930401964)) (node (node (lf 84672462880915) (lf 125359358771296) (lf 84672462880915) (lf 84672462880915)) (lf 6936768500368374268044) (lf 990910679573102740) (lf 3326211)) (node (lf 10330573015638421438472) (lf 11437512784544503578646) (lf 51132995575837) (lf 3359031)) (node (lf 106113677910169) (lf 35738356244535) (lf 130307766132901) (lf 3285391))) (node (node (node (lf 9740205143287027277828) (lf 139650057355316) (lf 9740205143287027277828) (lf 9740205143287027277828)) (lf 26940786663433) (lf 1925339) (lf 1666396739890462770)) (node (lf 86321931657363) (lf 11745452199) (lf 122060220711062) (lf 3293455)) (node (lf 32437539397651) (lf 106115288703145) (lf 139103053717709) (lf 3342661)) (node (lf 11208532131) (lf 140200551833759) (lf 108203214782563847118569510) (lf 3375485))) (node (node (node (lf 918820095555379332) (lf 126456320278586) (lf 918820095555379332) (lf 918820095555379332)) (lf 128104984289417) (lf 8707854109071898083468) (lf 2089147)) (node (lf 7822122132367603810436) (lf 797232803100295312) (lf 6510288921) (lf 3277083)) (node (lf 121508719730837) (lf 33539064504365) (lf 1144036915530088606) (lf 3490133)) (node (lf 29140078338053) (lf 55531042054213) (lf 7047258153) (lf 109961363914776)))) (node (node (node (node (lf 1335443) (lf 109962437656616) (lf 1335443) (lf 1335443)) (lf 125906229436549) (lf 127008023060679) (lf 59930162339885)) (node (node (lf 11879456905) (lf 117661971955796) (lf 11879456905) (lf 11879456905)) (lf 1417261) (lf 12544200349672429731860) (lf 1024097)) (node (lf 118209782210711) (lf 846777897163456660) (lf 1810651) (lf 3391789)) (node (lf 8191210140627843104918) (lf 103916399599773) (lf 6913024035) (lf 3391845))) (node (node (node (lf 13221666949) (lf 1409068) (lf 13221666949) (lf 13221666949)) (lf 100616656707747) (lf 128107132035209) (lf 1648386740300103726)) (node (node (lf 46731190509587) (lf 139653010145376) (lf 46731190509587) (lf 46731190509587)) (lf 1433647) (lf 52232775720983) (lf 3449251)) (node (lf 119307817394327) (lf 105015642742935) (lf 105181121531399715726917660) (lf 3506487)) (node (lf 106113677893785) (lf 96114251527134608856825886) (lf 127558718357668) (lf 3391859))) (node (node (node (lf 110512261111941) (lf 116560447045686) (lf 110512261111941) (lf 110512261111941)) (lf 10920940888539839889416) (lf 7315497029) (lf 974903)) (node (lf 117108525670547) (lf 16040583343) (lf 48934106603545) (lf 3162391)) (node (lf 10404369013426501148690) (lf 833265998702641304) (lf 9298154428528259072156) (lf 3342663)) (node (lf 1351717) (lf 11806208975238779502624) (lf 130857454854310) (lf 3473789))) (node (node (node (lf 148437157003280) (lf 109964048269376) (lf 148437157003280) (lf 148437157003280)) (lf 8560118005452542083208) (lf 123709085556881) (lf 8389501021)) (node (lf 30238650343447) (lf 3557187619) (lf 119311441764553) (lf 3473693)) (node (lf 8117414157133615939732) (lf 68723570860077) (lf 123710025212121) (lf 3424599)) (node (lf 88255274414894044026257412) (lf 11953940565911115702276) (lf 128108608659625) (lf 125354526933016)))) (node (node (node (node (lf 1409359877) (lf 1376296) (lf 1409359877) (lf 1409359877)) (lf 8412526040113556504708) (lf 1646665) (lf 130307900350637)) (node (node (lf 14027202705) (lf 1736788) (lf 14027202705) (lf 14027202705)) (lf 90671650296583557193433100) (lf 121510599237829) (lf 3162371)) (node (lf 963870386419851410) (lf 103366241058964) (lf 68725718605909) (lf 3211569)) (node (lf 53328528777241) (lf 106115557073053) (lf 59930162520133) (lf 3539301))) (node (node (node (lf 22541129293829) (lf 105565196386356) (lf 22541129293829) (lf 22541129293829)) (lf 127005875314855) (lf 8560262142083443769480) (lf 131407344877742)) (node (node (lf 46731190542357) (lf 139653278580836) (lf 46731190542357) (lf 46731190542357)) (lf 4228243495) (lf 103367511432038939215151126) (lf 3547567)) (node (lf 6789122479188201341064) (lf 101167352037526) (lf 139103053766869) (lf 3440955)) (node (lf 106113677861009) (lf 140200686117051) (lf 57731273482279) (lf 3375481))) (node (node (node (lf 110512261243017) (lf 1490998) (lf 110512261243017) (lf 110512261243017)) (lf 101716168335525) (lf 15906513101) (lf 7986667575)) (node (lf 117108525703317) (lf 26941055115281) (lf 53332287332425) (lf 3293463)) (node (lf 981886983952621714) (lf 34638576050203) (lf 12913153249393756520478) (lf 3244363)) (node (lf 55528357404707) (lf 106115557105825) (lf 1908841) (lf 3178881))) (node (node (node (lf 11678236816) (lf 125357211287616) (lf 11678236816) (lf 11678236816)) (lf 32438747504683) (lf 123159329734800) (lf 16980353213)) (node (lf 47832447049751) (lf 3691405331) (lf 119311441666201) (lf 3326241)) (node (lf 6375612447) (lf 68723839311925) (lf 123709890961617) (lf 3178841)) (node (lf 99517413499043) (lf 117111478853765) (lf 128108541313192) (lf 98966515908636)))) (node (node (node (node (lf 78582687194285503361908741) (lf 100067101294636) (lf 78582687194285503361908741) (lf 78582687194285503361908741)) (lf 56627600613411) (lf 99135754527523827993837576) (lf 130307497500845)) (node (node (lf 82814444134824463330082835) (lf 126458199326806) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (lf 97318390292621) (lf 120960776315076) (lf 3227907)) (node (lf 48929945346057) (lf 34638307581975) (lf 53332555767837) (lf 3424565)) (node (lf 87046201075363972919787536) (lf 139100905971885) (lf 13134568226422340206628) (lf 3457383))) (node (node (node (lf 22541666230281) (lf 125356405981236) (lf 22541666230281) (lf 22541666230281)) (lf 1035923583082487970) (lf 876635) (lf 974899)) (node (node (lf 46731190509573) (lf 2064508) (lf 46731190509573) (lf 46731190509573)) (lf 11879702699) (lf 999917878962077846) (lf 3162383)) (node (lf 7969822190145161576584) (lf 101717107974297) (lf 123709890928797) (lf 3350935)) (node (lf 8265006124671624773776) (lf 140200686117039) (lf 56631493189671) (lf 3506553))) (node (node (node (lf 24740957888517) (lf 116560715481146) (lf 24740957888517) (lf 24740957888517)) (lf 128104984289447) (lf 13758931085) (lf 2072795)) (node (lf 99516339626117) (lf 106114751783081) (lf 48933972287513) (lf 3490073)) (node (lf 85837127663781805736280084) (lf 855787295844155546) (lf 123710025162911) (lf 3375445)) (node (lf 55528357437477) (lf 869299194305052832) (lf 7047274569) (lf 94568200896536))) (node (node (node (lf 3288473609) (lf 116561655005256) (lf 3288473609) (lf 3288473609)) (lf 10994736874783114616866) (lf 12470404365078758055954) (lf 69826438225983)) (node (lf 87421443301523) (lf 11363464594523139899412) (lf 123709622395033) (lf 3309863)) (node (lf 10805829787) (lf 68723570810925) (lf 1013431976714764448) (lf 3244383)) (node (lf 95119098552453) (lf 954875284611965060) (lf 7181459499) (lf 123155772080156))))) (node (node (node (node (node (lf 141839281831940) (lf 98967321215016) (lf 141839281831940) (lf 141839281831940)) (lf 99517413499013) (lf 179226167279687) (lf 68726792478765)) (node (node (lf 9731940489) (lf 1638472) (lf 9731940489) (lf 9731940489)) (lf 129204361715875) (lf 51133264076869) (lf 1040509)) (node (lf 118209782161559) (lf 1387141674136010772) (lf 6107586587) (lf 3260715)) (node (lf 14966579355) (lf 106115557187741) (lf 7181475939) (lf 3514795))) (node (node (node (lf 11074117765) (lf 123156845821996) (lf 11074117765) (lf 11074117765)) (lf 10846928735012546469922) (lf 114912455598217) (lf 1135037413527748780)) (node (node (lf 1220629) (lf 126458870415456) (lf 1220629) (lf 1220629)) (lf 8707709976289488486564) (lf 1761367) (lf 3350935)) (node (lf 88520954929301) (lf 11437512780695877238806) (lf 68725718556701) (lf 3408183)) (node (lf 123705863954585) (lf 34638576148527) (lf 129757943210180) (lf 3309935))) (node (node (node (lf 9740205152083120300036) (lf 102266795671606) (lf 9740205152083120300036) (lf 9740205152083120300036)) (lf 57727112241161) (lf 15705260236) (lf 1040503)) (node (lf 99516071190675) (lf 16040452267) (lf 1777753) (lf 3326223)) (node (lf 50031738724379) (lf 106115288703129) (lf 139103053717661) (lf 3211591)) (node (lf 11476967587) (lf 9371806279240076607646) (lf 131407277777063) (lf 3391869))) (node (node (node (lf 918828891648401540) (lf 1523770) (lf 918828891648401540) (lf 918828891648401540)) (lf 6789194545579406164104) (lf 1712209) (lf 1925307)) (node (lf 7822230220957683957892) (lf 864788446912544912) (lf 5973286937) (lf 3375389)) (node (lf 121508719730829) (lf 33539064504349) (lf 1843297) (lf 3539285)) (node (lf 55528894341157) (lf 46734143692805) (lf 57731139051561) (lf 116558433779736)))) (node (node (node (node (lf 10872832132) (lf 116559507521576) (lf 10872832132) (lf 10872832132)) (lf 6641602578041397330052) (lf 14362935495) (lf 68726792233005)) (node (node (lf 14026940553) (lf 123159530176596) (lf 14026940553) (lf 14026940553)) (lf 59926672416811) (lf 12544182333624451366932) (lf 1024065)) (node (lf 819742003801809042) (lf 103366442524836) (lf 14967070875) (lf 3440941)) (node (lf 1318945) (lf 106115557138605) (lf 13060772241828668530722) (lf 3424613))) (node (node (node (lf 13221798021) (lf 138550008840236) (lf 13221798021) (lf 13221798021)) (lf 127004935774371) (lf 8560262142083443769540) (lf 140203773485287)) (node (node (lf 46732801122323) (lf 126459138850916) (lf 46732801122323) (lf 46732801122323)) (lf 4228259887) (lf 48934106488855) (lf 3482023)) (node (lf 88520954912905) (lf 855785096552431766) (lf 123709890978005) (lf 3522871)) (node (lf 123705863938201) (lf 106115691405495) (lf 129757741613220) (lf 3424627))) (node (node (node (lf 92919001391241) (lf 117659958689846) (lf 92919001391241) (lf 92919001391241)) (lf 10920940892388331929608) (lf 7315628109) (lf 8523800631)) (node (lf 117110136283283) (lf 8781505959783715651750) (lf 5973401673) (lf 3211543)) (node (lf 102815008792731) (lf 864792845495894168) (lf 9298167940976408625308) (lf 3490121)) (node (lf 24741763391523) (lf 106115691421873) (lf 127558852591782) (lf 3359103))) (node (node (node (lf 1302673) (lf 116561118134336) (lf 1302673) (lf 1302673)) (lf 8560118009301034123400) (lf 123709085524113) (lf 68726792364093)) (node (lf 47830836387863) (lf 3557187603) (lf 119311441764505) (lf 3490077)) (node (lf 8117414157133615939724) (lf 68723570860061) (lf 123710025212113) (lf 3473751)) (node (lf 95119098552483) (lf 117111747322053) (lf 128108608430249) (lf 1245208)))) (node (node (node (node (lf 2483101701) (lf 138549740404776) (lf 2483101701) (lf 2483101701)) (lf 8412526040113757855876) (lf 57729259986953) (lf 139104127639725)) (node (node (lf 7674638256168252833928) (lf 138552693194836) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 90673421184014633310388236) (lf 121510599237781) (lf 3187075)) (node (lf 1253401) (lf 846777897163456660) (lf 51133398294557) (lf 3309873)) (node (lf 53328528744465) (lf 139101174472877) (lf 59930430971973) (lf 3359079))) (node (node (node (lf 40133315338245) (lf 109963242962996) (lf 40133315338245) (lf 40133315338245)) (lf 127005875298467) (lf 8560262142083443753096) (lf 139654017663150)) (node (node (lf 29138736029701) (lf 1884262) (lf 29138736029701) (lf 29138736029701)) (lf 7449468967) (lf 103367511405016791359471638) (lf 3383707)) (node (lf 7969714099905612644488) (lf 855785096552431766) (lf 121510733455517) (lf 3522875)) (node (lf 123705863905425) (lf 106115691372719) (lf 61029942616103) (lf 3408249))) (node (node (node (lf 900803498022609028) (lf 138550679928886) (lf 900803498022609028) (lf 900803498022609028)) (lf 92919941079177) (lf 14027432077) (lf 206716105719896)) (node (lf 99516071190661) (lf 11215908654132681342992) (lf 6510288981) (lf 3326231)) (node (lf 1286173) (lf 11584834534455804051498) (lf 123710025195735) (lf 3260747)) (node (lf 55528894275619) (lf 7121298999747529801888) (lf 7047274597) (lf 3342721))) (node (node (node (lf 1187857) (lf 126456722931776) (lf 1187857) (lf 1187857)) (lf 32438613270563) (lf 5839167571) (lf 139104060407996)) (node (lf 10256632915856673923090) (lf 3959840803) (lf 123709622493385) (lf 3178789)) (node (lf 2080595991) (lf 35738221912093) (lf 123709890896033) (lf 3359067)) (node (lf 125905692565667) (lf 125907571875973) (lf 128108407095464) (lf 102265050841116)))) (node (node (node (node (lf 10000343173) (lf 102266124582956) (lf 10000343173) (lf 10000343173)) (lf 30239724216359) (lf 99135754527527676485877768) (lf 139104127393965)) (node (node (lf 10134659219) (lf 1753174) (lf 10134659219) (lf 10134659219)) (lf 103915728511141) (lf 120960776315028) (lf 3252619)) (node (lf 10330573015638421454868) (lf 65424633159703) (lf 53332555702301) (lf 3473717)) (node (lf 88521357631641) (lf 139100905971869) (lf 13134550210374361710628) (lf 3539303))) (node (node (node (lf 40133852274697) (lf 126455917625396) (lf 40133852274697) (lf 40133852274697)) (lf 1035927981531652258) (lf 181426532859980) (lf 811091)) (node (node (lf 46732801187861) (lf 2080894) (lf 46732801187861) (lf 46732801187861)) (lf 11879702695) (lf 122060287959190) (lf 3211535)) (node (lf 7969822190145161560200) (lf 106115288719529) (lf 139103322218701) (lf 3375425)) (node (lf 1335331) (lf 140200686117023) (lf 108203214782563847118798918) (lf 3539321))) (node (node (node (lf 95118293082253) (lf 117660227125306) (lf 95118293082253) (lf 95118293082253)) (lf 128104447402121) (lf 15906611405) (lf 2072763)) (node (lf 117110136348821) (lf 106114751766697) (lf 5973385241) (lf 3522841)) (node (lf 85837127663781805736230924) (lf 1548349) (lf 140202833862815) (lf 3391829)) (node (lf 29139809902597) (lf 869299194036617376) (lf 7047274537) (lf 98966247473176))) (node (node (node (lf 5435957257) (lf 117661166649416) (lf 5435957257) (lf 5435957257)) (lf 10994736881380318601250) (lf 1744981) (lf 14093884494345342271550)) (node (lf 100615582834835) (lf 1387141674136125476) (lf 977398781112287384) (lf 3326247)) (node (lf 10805829783) (lf 68723570810909) (lf 1013431976714698912) (lf 3277151)) (node (lf 125905692598437) (lf 1026932878649892996) (lf 1958123) (lf 126454307012636))))) (node (node (node (node (node (lf 1204357) (lf 102265856147496) (lf 1204357) (lf 1204357)) (lf 125906229502117) (lf 179227241021511) (lf 68726792429645)) (node (node (lf 14026940557) (lf 138551887888456) (lf 14026940557) (lf 14026940557)) (lf 1053944579064430763) (lf 51132995510293) (lf 1040481)) (node (lf 100615985488019) (lf 103916265447573) (lf 12765570287955625000986) (lf 3309867)) (node (lf 12819095703) (lf 139101174472891) (lf 6778806307) (lf 3228003))) (node (node (node (lf 13221601413) (lf 125355869110316) (lf 13221601413) (lf 13221601413)) (lf 10847144907794660253730) (lf 128106595131529) (lf 1957999)) (node (node (lf 15944596496403) (lf 1835104) (lf 15944596496403) (lf 15944596496403)) (lf 8707709976289488486540) (lf 48934106587159) (lf 3391749)) (node (lf 119307280507029) (lf 11437512784544503480342) (lf 68725718491165) (lf 3424567)) (node (lf 123708011454623) (lf 34638576148511) (lf 129757943210148) (lf 3482023))) (node (node (node (lf 92918464454789) (lf 105565330604086) (lf 92918464454789) (lf 92918464454789)) (lf 57727112224777) (lf 1679437) (lf 974951)) (node (lf 117108257235091) (lf 12819226791) (lf 53332287348821) (lf 3358995)) (node (lf 10404224882845128286226) (lf 101716973658265) (lf 139103053652125) (lf 3227975)) (node (lf 11476983971) (lf 1581121) (lf 131407143297191) (lf 3416479))) (node (node (node (lf 253969) (lf 138550948364346) (lf 253969) (lf 253969)) (lf 8560118009301034123428) (lf 53331750363153) (lf 1794235)) (node (lf 1237015) (lf 3691421747) (lf 103971162662587912732344344) (lf 3391773)) (node (lf 6936696433977169445004) (lf 68723570860085) (lf 53332690051105) (lf 3359063)) (node (lf 55528357404677) (lf 55531042086981) (lf 7047028777) (lf 117657945423896)))) (node (node (node (node (lf 1089541) (lf 123156577386536) (lf 1089541) (lf 1089541)) (lf 8412526040113757855906) (lf 15436677319) (lf 13429788191944845590604)) (node (node (lf 11879587985) (lf 125358553464916) (lf 11879587985) (lf 11879587985)) (lf 59926403964965) (lf 12544200348022960848916) (lf 794689)) (node (lf 963857191877664914) (lf 103366442524820) (lf 1810525) (lf 3457325)) (node (lf 18144022470681) (lf 106115557138589) (lf 1876069) (lf 3457381))) (node (node (node (lf 1122313) (lf 100067638165556) (lf 1122313) (lf 1122313)) (lf 100617059377319) (lf 7969930299079227113608) (lf 140203773452463)) (node (node (lf 15944596496389) (lf 1867876) (lf 15944596496389) (lf 15944596496389)) (lf 7449485359) (lf 52232641470487) (lf 3490053)) (node (lf 119307817394325) (lf 104465954168998) (lf 139103322218715) (lf 3359035)) (node (lf 106113677893777) (lf 106115691405487) (lf 1062977070777794724) (lf 3539315))) (node (node (node (lf 110511187435657) (lf 123157516910646) (lf 110511187435657) (lf 110511187435657)) (lf 10920940892388331913224) (lf 14027432133) (lf 7986798679)) (node (lf 86321931657349) (lf 1450033) (lf 48934106505241) (lf 3227927)) (node (lf 120407060603027) (lf 1531963) (lf 1826911) (lf 3162443)) (node (lf 55528088969251) (lf 106115691421857) (lf 1071984270166769830) (lf 3383707))) (node (node (node (lf 1433745) (lf 117660629778496) (lf 1433745) (lf 1433745)) (lf 8560118009301034107016) (lf 123159329734856) (lf 1711436585126035516)) (node (lf 47832447000599) (lf 3959873587) (lf 123709622509769) (lf 3522845)) (node (lf 8117414157133615890572) (lf 35738221977645) (lf 123710025212065) (lf 3490135)) (node (lf 99517145063587) (lf 125907840344261) (lf 128108474212521) (lf 138548666662936)))) (node (node (node (node (lf 4630585349) (lf 139649252048936) (lf 4630585349) (lf 4630585349)) (lf 1368103) (lf 48933166948361) (lf 139104127590605)) (node (node (lf 1204243) (lf 139652204838996) (lf 1204243) (lf 1204243)) (lf 90673421238059478307602444) (lf 119311307415701) (lf 3195139)) (node (lf 18143619768341) (lf 1499191) (lf 53332555767885) (lf 3375413)) (node (lf 53330676293657) (lf 139101174472861) (lf 59930162274341) (lf 3408231))) (node (node (node (lf 22541666164741) (lf 116560312827956) (lf 22541666164741) (lf 22541666164741)) (lf 127005875364007) (lf 745549) (lf 974947)) (node (node (lf 46730922074117) (lf 138553901154406) (lf 46730922074117) (lf 46730922074117)) (lf 7449600047) (lf 103367511432038939215052822) (lf 3178761)) (node (lf 7969822190145161576596) (lf 104465886920854) (lf 123709890928845) (lf 3211583)) (node (lf 123708011454617) (lf 106115691372703) (lf 57731273252903) (lf 3449251))) (node (node (node (lf 900812294115631236) (lf 105565599039546) (lf 900812294115631236) (lf 900812294115631236)) (lf 128104447402149) (lf 14832738501) (lf 2089213)) (node (lf 117108257235077) (lf 97318524526761) (lf 53332287332377) (lf 3375385)) (node (lf 51131384569883) (lf 11584834534455804051482) (lf 140202833862875) (lf 3342667)) (node (lf 29140078370853) (lf 869299194305118384) (lf 57731273498697) (lf 85772107743256))) (node (node (node (lf 1140957193) (lf 1572928) (lf 1140957193) (lf 1140957193)) (lf 58827831877675) (lf 6107603027) (lf 2089087)) (node (lf 10256777031044749778962) (lf 1482805) (lf 123709622493337) (lf 3211559)) (node (lf 4228112407) (lf 68723839311901) (lf 1013431976714764496) (lf 3178845)) (node (lf 125906229436579) (lf 125908377247941) (lf 7315742763) (lf 105563585773596)))) (node (node (node (node (lf 11074084997) (lf 105564659515436) (lf 11074084997) (lf 11074084997)) (lf 56628003282983) (lf 99135754527527676485861384) (lf 1135037413930598572)) (node (node (lf 10403094675) (lf 138552827412566) (lf 10403094675) (lf 10403094675)) (lf 130304007577765) (lf 118761551593620) (lf 3285391)) (node (lf 10330573011789929414664) (lf 11437260579116744491030) (lf 68725987057693) (lf 3506485)) (node (lf 106113677910173) (lf 9298010295745849426076) (lf 13134568224772871192612) (lf 3178861))) (node (node (node (lf 40134926016521) (lf 1474612) (lf 40134926016521) (lf 40134926016521)) (lf 1384489) (lf 1794253) (lf 811059)) (node (node (lf 46732801122309) (lf 139654889193596) (lf 46732801122309) (lf 46732801122309)) (lf 12819243183) (lf 118761685827734) (lf 3244303)) (node (lf 1269787) (lf 106115288719513) (lf 123709890863261) (lf 3408193)) (node (lf 2617548835) (lf 105015911309487) (lf 108203214782563847118798886) (lf 3187075))) (node (node (node (lf 112711552868493) (lf 123157785346106) (lf 112711552868493) (lf 112711552868493)) (lf 97318121808009) (lf 14832738445) (lf 2089195)) (node (lf 117110136283269) (lf 106114751766673) (lf 6510288969) (lf 3195163)) (node (lf 103914386186389) (lf 35738222026805) (lf 140202699579551) (lf 3424597)) (node (lf 55528894308389) (lf 869298094524989600) (lf 57731273269289) (lf 100065759117336))) (node (node (node (lf 3288604689) (lf 123158724870216) (lf 3288604689) (lf 3288604689)) (lf 96218878664867) (lf 48933972369477) (lf 17114718431)) (node (lf 118207768879251) (lf 1387141674136125460) (lf 6376104027) (lf 3457321)) (node (lf 12819112095) (lf 68723570745373) (lf 1013431976446263456) (lf 3293535)) (node (lf 99517145063557) (lf 1026937276964839556) (lf 1941613) (lf 1277980))))))
set_option maxRecDepth 524288 in
private def p2449824 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x19f43a78709102a195c40b474f8fde195c3f847098e121a5449c47098ba61c1613586e5868e20fa34ac695107607f440c4695927e07e44134437886e202440188110fb220141c684a7040e0c3221bc529086e1a52294c5250a36203a21bc47b02ba1b9437486b50d561e543af85bd0922174c1358437127111ee1a38349106510de136843710660b7440c443789aa149a148c06700d200c4019822506320c6c10b80e70006000423d80f7086e14a41ae837f06f20dd41b48157052215442b486990dee089c38287090fca1f843ee8343125d1c260198035005e1c22382c07d00f200cc01a803100d2019c00a8013002e00bc365875b0eba1d8435a86a90d5a1ea43c1878f098e160c2cf44c7844a0c6418e8217098e1a563f1893d0fd515a603480030e0610ec49d4551902a197440344c7898e21ac41a8939068a0c32263c0e7098e149c4518832898f11d40018001098e15a42a8814b0dc61a7c382827d0b12190a307c861127e20c2294c0e7042e019c03480310066089418d8319000211ec07b8437063a01ec03c8035002a004c008802f0006183c1e5873d0e7e1ad435487a90dce1c2c38c815d052e0bec28085f7127610f434c874f0dee1a5411387770f3e25042c1860912921a3c294494988ea190a4a0c5ff129225043f187e50fd61f643ee83f10bde08042d74941902620fc1a3888509ce20fa49cc83504022202307c0e7042e019c03480310066089418d8319000211ec07b843700f601e400a8013002e0044001894105f624e438d871d0e9e1d4435586ad0d2a1a64374870d0f1e1e7c37b815d052e089c2fb860f0cd7160c2ea859c8c1f19ac3074955869221da4a9c0c7001925460db88a692931494307494181ce00c40198035005e250401980690006039c10b80670062089418d8319000211ec07b8437005e004400b8013006a01e44a4850112761a6437b8227063a149428d8475101e160c32187a90d6a1d6c264848c929f0a5c2cf894d8e1a25163db878c901f2514407883510662014451c83906921d62407c4a70a4e202c435888711020e44100830c8a4f129c21c893f101e149c4a54439914610e44a5c4fb027525260ae86e90d561d7c36589418fda1c2641f8885094e14762558892887321cc0db88a2886f01ec03c8033006a00c40348067002a004c00b8011005e003c0018001086e10e428e8369029609f437187a30e0914764a086a90e7e0f2c28e82fb0e361aac374870d0e112506373870b0e13057422682968a3b111c38482970e1e1ab4375815d0a1e147429189410b1e1fb441f84a7128e21fc43d83fd09ee0364251494789562234436875989f61d624a2c7e30fd61f6449ec5ef12791d660db813a8e13182c226894102ba1ba4355875f0d971324248447b80ce01a40188033044a0c6403d8079002a004c008800300021b2c36686d10d2a1a6434f86df0e061d443ac86f9044e24e421d814b12760da40338069006200cc112831b042e039c03d8079006a00540098017002200bc23d815d0dce1ba437586a90d561ab439f875f0e1e0f2c14b85ff0c1618343848941128713542484941910a20fc3b987ec8e13085c07387090922131444287ed107e129c09d85270fa724fc4574709910a20fc3b987ef0fca1f8438487e88ee7129c27347098a7216ce1c886748a4f20240db880e89cf12ac447893f101912ae06c84f90271129e1a28347101111ee3e9877300ce01a40188033044a0c6418e831b00f601e401a801500220004226851d0a46149c14b87090e161ad435487a90f9a1cfc3da83cb095611ec25784a709ce19f42da865489cf1f4c34844ab8956139c2d9493d8fc21fac3ec87dd068624f249fc5ef068e24f6100826a8b7313e424e849b01b20fc441d44ab8b6612ac32185b90cfa1a422d9c6430b66195221dc43b028a09f249dc7510dbe019c000814b04ee10f249cc37905f61c6c35586e90e1a057414b844d0a0217dc21e42258006000407a82250da21e8c37c46118c22249a36bc7230f9e1b5a49bc06b087a1af43e08750926b0cbc1998187021d24ce066800c8f331edc3cc472d8d661cb2498c7cf0f9924be186830f019a2332496c8ef0f6524ae0fb820b001924a606680df00191c9e3db87268ed71edc3b549278c2e1112492c2210b7d248e268887c92431acc390491f823e247638c87c70db1246e47e871e9233031c24e49178b56169c22c83fa922b1ea43214913834601ca488c06b008a1aec3df86b6921f19442df863f064924363a586c580d61a94362490b834606cc0394909827e062a483c1d705f924160f282fc9207069c0dc807292031c8432a86b30f7923fe1f0848c91fb1ac43b148fb8d661d9247cc2e905fd23de29b844491eb1f1c39f47c58f8e1f12479c8ed0f6523c6328858303b608842cd85bf0f1223be3e7879491db1f3c39148eb801a08ec04e833291d3001c005821091cf05740ad805b02860504472c00500d61a5c3e086bc8d37001434e869a91c71c74470c7a70f1d237e17382fe8a6714cc2a1844491bb1f1c3ae48db800a10f434d87b10ea52366221854a91af1aac38d48d58f8e1ed2469c7b511a31f1c38c48cf8cbe198422248cd83de07fc00648cb868e0c3418781ff1193031400648c78966190419148c587e2126a461c8af0baa22d2460c30d061e031406a81ef0019) (ReplayFast.packedGroup 6 0x1324282836501ee052c1bac6cd0f821b7a1a8c5ef04d609b40fe8783103d0a5614a87db0fc2167c3ee429586ee20444144291852a0a441ba83cb05261cfc3e3870a852b0de417d829308761c6a148c7ed06ee20fc442847b06a207bc14885d3052a182443b88bb001a0e4441d429183de11ec136887705b60a44006435184ca09ac2e985ed10ee0b6c1a84295852a16821a8c35111690a564a6829488771edc3864377907e11ec3e9886b1272099413582db0ba601cc0d1813b0266131406c887b0a5212441b0c4370ca90a46062815780e6068c099407d80ce01a40188033044a0c6418d807b00f200d400a801300220a4403e851d10161f641b08795100a055c27c80d906ee10ec287849c82af0a4403e851d06c200cc034877b002a005c001815710190d8601980310fb2200c034877b00ce089418c80150026005c0078003094e0d8440244a79012129c1c686e703e620f6006883b818a0c3a28ec0310a3a1fb22cfc2dd03f20d0c132451d80d200cc148807d00ce00c411283190636039c03d8079006a0054009802f0b3e20ec3ca86e50dee147441a887b01b207e4188451d8a3a20fa37bc6f7104120ee03480330ef6085c01a80150026005c017800f000620a41b0c3010e3a1ab43c78360906f20ac16e8876905311ec414847b0dee1ea416e826503f207b440388368f5320cc255886c8def206425588228b3f01a4019829100fa1dec0338031044a0c6418e8217027e039c01a8075002a004c00b802f00061ea4180881102af055c1b0c59d0b3e17dc13d87030d321bdc2ea822684f307e441f41578522019c03480310066089418d807b00f2004c00b800300021e2c3c786a90d5a1cfc3b083cb06c2055c13c848f0e0611d434c86cd01ed20c60f788cd018a04e427d88251196146c1ae843a902311ec408882990d620d441082dd03f209923d4c06900661dec0338031044a0c6418e8015002e000c00087170e3a1ad435687a90f1e167c2fb827b0e061a64366894901ed1dee00185830b0a089c13d873d0ded154623e858f02aa207c2a88213001603940998139036e13143bd481188f6204441481f910660b7413685d30bda20f42c1859d0f161aa43da8655098a135409d81b7107120a613582650ba617b416e82d710ea01cc2c1859d0f161aa43da8655098a135409d81a510e1204623d881f103215443f5c8cd018a028a3a4c6ab0dd205722a8c26b04ca174c2f682db10520d4603985830346167409d878b098a1aa43da865480fb0a440338069006200cc1128319063601ec03c8035002a004c008807d0f2a1d24405880310221f642a8880d09f20fc4180871b0d561ba41a8815d0a1e126a2a8c80906021c6c35586e90aa2143c29288150c320e5433a455182ba0d461a8837d0aa11d26009801500f201ec0338069006200cc112831b063201f43ca8291042e00d401787490fc61f6c3f587e105ba209e0fe85ef04d11d26009801500f201ec0338069006200cc112831b063201f43ca8291042e039c01a802f001e1d24154479586e21e5417d88d10e7d0aa63cf82a9102f205c0fe81f1103e208c00683490fe313e43f8481790e6209c4478349101f07b4403c4f9001a1fc6063813885530aa42f7826b069221b43e6c3f10b551d2603e829100ce01a40188033044a0c6418d821700f601e401a8015002600bc18087190e361c7c35486ab0d621cfc37487630f2a1d243cfc86b110220841a482dd03fa09923cac37107951d2607380750026005c01787490eee17bc0fe881f069209b43c1c2db00e6068c09d84c509f61dee248851b10491dde439834908721dce28d89428e9301e4018806900ce004c00b8011005e000c00082a90bde09ac1a4881f098e12440ae84c906a203dc13c86cd0e7b1f0438144c78a4a21e430c85a6855321cc4138349055101f6148806700d200c401982250636085c073807b00f200d40098011005e01f4263880b101a20443ec88050e1313e437cc3f10b73036424f44c7898e1f8c3ed87e50fd60fc42f784e783fa16aa263c6f9098e10ec287888509ce16e441b44e7868e139a37cc47b0df221ac49c82a910411be623d87730d2a20cc40c82a985ba099203ec29104e2019c03480310066089418d807b00f200d403a80130022003c03e880b100620443ec8805040e1b9c154843b06ef0d841bb85508553081c0aa8525102a0e6c30c82a900c60fbc2d646e79012129c2fcc38d061901f6148806700d200c401982250636085c03d8079006a004c008802f00fa17e43f646cb891a10de46e87b480fb10dc148821701ce01e40198035006201a40098017002200bc001852900fa1b2c113875f0dee1aac34c86e90e0605741a882788bf3131c21d85250bf220d4443893910420d1c307c39b061917e63e9883e898f0d741b083770bf220d449c84c68bf3183c34a84c70cba2102263c347061910ee0ae83cb11ea1b9a03ec437042e039c03e8079006600d4018806900ce004c00b8011005e14a4365875b0eba1d7c35a86a90d561ea43c186e902ba0d741a884c6886f0a440338069006200cc112831d0636085c073807b00f200d40098017002200bc001800101ee1b3436786d10d321a7434f87030ef61be43a4827904f610ec113840506a216242fc843707961cf439f86b50d521e543e686e70b7a0574292851b0aa6)) (q (ReplayFast.packedGroup 6 0x4ec09c81a5018a1f2a3e9c6ad0f711f2e00688cd00e608a413282bb0391028e1a380d9125e028c188477b87460f2a37bc68f114d167e00680c7093d0dde3af87b70dd1018e01880630fd90d863d387ca8147233418480a2863b21d43358872861707b416b822904d1018e031887682af08ac199414b92420c0203ec22904c9018e0a5807d02aa039c03c803500ea00540098017002200bc007834905ba0ddc031883506c221ec0ab85d3061621243a48073034604cc063800d03da08ac132430b8c960b9c18087170e321c6c35a86a90d561c8c3da86e9064219541d084c502760f5c0db839510fe0c74443415785ba0d24137826d03fa07b4440800d0616031c0ab436185ba0d242cf85d306c221243a486f686c3192c173830106c21c6443f86a9036e1ed409d84c50ca9167e16e834904de09b40fe8881061601cc0d187d3027621fc26284f110fa11d424687610ec61ab4358878f0e3e19ac4418233109210e6173830086171bbc11888490fb6220a031c2dd0692167c0fc838d00c60c2c0e388c886ef052c03e80e700f200d403a80150026005c008802f001e04bc1d885d30bda17bc21c82a98bda17bc154834905ba0ddc37bc0730346200a1bbc3770fba13e437b42a986921d2415482290ef6201c3ee477b900e223a154c3490e920b7414582a904ca203c3ee443986921d6416e877b087201cc0d183b707aa0d741ca86e288731d6421c87d90fa601ca3bdc3490eb21d2421c877b0fb3213c45282e70b061f623bdc51d0f060d941d78864887310e4456864706c10ec61a4875905ba0a2c137826d03da0ec440b88070fd61bdc03984f30346222c324877b1096200e1db83dc8ef70b9c18087170e361ad435587230dd20c843bd83a1072a0f523f5c6ef04621f7642588910fb70b9c2c185d50fb30c043cac8e30b390ec616e834904de07f43ac87950dee1314279807303461f4c44c8475091a1d8c358871f060a0d741b283d50762217a3e9c51d0ee61e0c1b2875b07420edc1d886b5108a1c8c3cfc64b05ce0c823cac34904da1d643778231058e1e0c452884f05ce0c0438e87a70872160c2ea878f0b391e0e28e835d07ad04be41f82dd03f20e341a48783061604bc1ef406385460a9423080628f07167c1a4813b0272068c062800d045201ca3bdc88d063a2252372c3b100e51b8e37286e30a4a22a23bbc78f0f4e1d823a4c22f0e091c36115832c8e1705fc0394705876a0cb237bc91302751bbe16d86e7845e09b21bbc07306ee223a372c51b0dc7057437486ab0e361d7c1818641091d147628e87728da71acc37746a18f4e1c3a0a5c035029622122b4c3910d29052e0a5882a89ab23543c544c785b601ca253c3490eb2209417b86f70ee6146c3af86ab0dd20574172c35d0d29052e03e80e700f601e403a80150026005c008802f001e0b940a5883e889b1f1c3c5436189aa0d843b9435383e200320a5c07d00f601e40188067002a004c008800106f20c1438b871b0d6a1aac39186e90e1a057414b82930a0211342fb843d0ad21d5434c869f0d9a1b8c07a80f70296194c1a9438984de09b40e1821285cb0b9425383890ba61a5426388768d2b0d1c460455183de0c32263c35d0722131a1c4c2e50712129a263c8bb0c120a5c4a685a087130d1c2558893027e1fac1a3826b04de0c4418680c506ba0034115822d098e211c43a864b0b0617544a7859d0c121e243c688790d6a1aac1c487230e1a215c149835385de0d4c19044c7868e131c1e985298276147e27d88a684f30dfc304852504f20a5a28ec75f0a361d22172c3470bde080425582f70b4e17fc186835d052e1c3438786ab0d5a1d7c375815d05ca1ea44a383910a3e2252172c93f068e17bc100826f057a1dcc29282e507220f4c4a588a8898f0d1c3b9851b0ebe1aac374815d06ba0c32253c34708721a2c34388b10cae22ca03ec07d053110ee37d80f70d421b4a1a8c6590a650c761be851f02b90a660198812852b1324148c475091909e60ae870f0f4e1baa03ec07d00ce01a40188033044a0c6418e831b042e039c03d8079006a01d400a8013002e0044017800f05220a543f68013002a01e403d806700d200c4019822506360c643ca831d042e039c01a8075002e00440178299110a09e42e985ed0dca20ac41f88b503f2160c132859d05ae1e2c03986a90f6a195434784c5114e069409d42798dca09ac13c86f71062206214cc035110a0a642f788ae853300bc10b8013002a01e403d806700d200c4019822506360c643ca86950e090a5601887ed005e004400b8013002a01d40188035006601e4073813f042e019c0348225063a003c03d831b063201f4148829506a20c0438d871d0e3e1aac35686b10dd21e3c3b1829911090a762e985ed0b3a160c43a429992aa0a642e985ed0b3a160c45a429985ee09ac136843b103e07b414c82d7053a003403984a70fe221b2253c4a7098a13ec248851b10e1129e09d81a502fe21c41ad851b10ae0d940ae443b85ba0b6c2a8807310460dde0d184f902750d460178011002e004c00a8075006200d4019807901ce04fc10b806700d2089418e800f00f60c6c18c807d05220a54180871b0e3e1aac35886e90ec61e7c007802f00ea00d407382a900f200c40338013002e004400087770bde0d441a4881f03fa131c248848f02ba) (q (ReplayFast.packedGroup 6 0x8041884069878e205a033c00105ca019c27d802f01ce00041a384ab00c601e40098017002201a434787fa80d3056437486ab0ebe21ca033c00105ca1ffc007802f01ce00041a38139018a04ec031807900ea005400980170022056434786e90d561e343468689119a00340338073034a1f6a033c347045224fc13585ed0fb1000603180e700f601e401a8075002a004c00b8011005e003c000883504fa21ac1a480670ff214140d581330276030c006827f10b201a41ae836310420b741ef427f83560d241b84069898a06ac1a482e906061c5c38f86b50d621cbc3b18295092221f4278835710fe0e8428c870d110e21241cb882907522222033c86b00d2216403384c504fe0df4152427f80d2216407a834902b21ba4355871b0ebe10e418188490c821d24386848d00e6003443d81a3018e04ca033c06910b221ac1a4813b034601cc3a4884905ce0a641ae837d06f2019c410427d85261fe413e8341109210e438c86a90e7e09fc1df885884ff0d7c3bd427d91162204445827f10b20aa413e830485530dcc152c65d110d09fe174835f060609f638f868f0d6221fc3b184f1052a21f2000c0e700ea00bc000827d04fe11ec367883284ff00540098017054a13e4279827f06820d24423886d10de0ebc21c427f805e005c009801500ea039c15284f309f213ec0aa848f05f6039c01780170026005403a82a509f213cc00782a904fe04cc061835d05ae0f641ef82dd05b60c2c3b186b10e3e10e418e83b700e50c2e27c82910d160c2a18ec84506c6206a16bc86f10ae003414a83630ec6207c35881ed0e3e10e4423822b106e099213fc1ab033a21b4437885700e60a541b187610ec6207c35686b105ae1e3c38f8439108e08bc13f88270bda0c72154c4f309f20aa41a4830510da21bc1d7c72111f60a52154c4f309f213ec15482fb85f60ebc345868707610ebe4388371870a03d41ec42fb83560674436886f00e60a5417d8763108e1ac438f8438855313ec154836f8d16229a154c4f909e60aa40d584fb02aa123c18587630d621c7c18182e910ce217c1cb88290d0e21a2185c1ab09e613e414882950d0e227c34e88a0855321b44378857052a0ba440542a581ce00bc4aa813b035621da13fc2d70dcd09f6000800f005e005c009801500ea01e403d80e7107e0aa41a0827f04fa0f2a13fc4fb075d09f61df835f06e60d741b7886706e20aa41a0884508721c7c35887630e3a1ab43c781ad0a8209f409a885b01860a54006885d04fe01cc2ad857a84ff07b413f822905ae0c2c15288270ba617fc2d0886087970aa41a083050d1a1a2438c86a90e7e0f2c42983a3076221921dfc68d0d120ec632e8663117d0ebe1d787630d621c7c21c868f109d0ebe27c887286e31a3c42f42a9901a1bda000c0010ffd089636a843d028f1a943ab40018022004c00a807900c60dc44aa8001107d01a6174836505310006007802f0022005c009801500ea01e4073806306e200041ae836506fa0de44328069105621dc16e83d501eb0ebc372406980d21974416406980ce13ec27c806905ba068c03983af0cba22a43c1889480d3197443c406782720efc32e8879034601cc001c281075e0d6a000c00f005e004400b8013002a01d401a807900f6039c0318371006600c40348067000600040ac86e90dd61aac356871b0ebe1c3c21c830301ea089417486cd0d321c0c2fb81470cba0aa440d8819103d0aa643b875907621b8c15445f7908a215c3a4875900e6217c0d18773027613e442d437186e21ffa1dfc17b013e01cc00682d703da01f21b8c83f05270dc40ac829306090bee11783bf06590a660ac82fb0527235c374427d89f209f2031c063053109f60698134828f0a4c14b85f704f9018e01881470fe6018c1a187e10d1a1a243a7406380621fcc0a380630fae20741ce838f0fde1a343f0481d903a20e6064830e903b233418647f3828e039c01783470fe6034409981ab035a205e40b868f100b1a2c4028878902f21c434688a9100b0e7434a47f380c61ffa370c4690b011b7e32c83758cb611120a3c80500c6039c01a8075005e0dd40a38833106a1fcc23d86cf8eb206ac41c86870d16210c34e884082931fdc3ac87fa828f018c073803500ea00bc0a3871f0d621d8c0a4850512aa123e3ff880d091e13e4436888d03561a2c3438895112e1a761cb88288a0b21ac3fc887b069206ac0698132891f04e409d80d3102d051e031803100ce0054009800108720c0407a82e90d9e051c34e86e086eb20fc01a83750e3e1ac43b18149091e21d4440448f86ea1c7c35887630292018c073802f0ffe224c069881d02690526031803100ce004c00b8001052a03dc36686990dbe05242828501091d220643d84f71101222e09d81ad11031a3c43f487589f2004c00b83750e3e1ac43b188738d1e0a42418c0d30ffd20760d686f686df0dbc1af881c90530f64412c3bb077a01ca411c26d038609ba40cc3ad0661205e0d5886c902308bc039480f923612321bac0630062019c00a801300020c14180835f05ce0dd40a3480d89f606b409d480b92360c0a031c03300c6204a404c3c30661201e119826a900b00c43f6406380c6200e34686890fd722ec3eec65711790a4626284fb09e6223414888988fb722ac32b88a88fb322bc33588b486eb0dd407a47cb868e) (ReplayFast.packedGroup 6 0xe4c40e804f00ba0b7c04a481d904a01cc16c83da903711d424587630f0a1c7c37588198cc62192219c4750c9602e407784370916174c3ad875d0f9e1f1c3b386d9096a047c200802f086510d634588a70d0a22f4173850f0ab213bc3fd81b703621fb43ff80b9086a0df417f481788fa131426484dd113a1fb43fb87fa9023102c25c44838c7a120c2ce45a983fa16a2406c47509152016198832f020220423fbc1ab036e0a4a072c02901c905960b287f38d0a22f23d4c18700e514663228518898f0f641ef8187098d15ae1db83b500e505963d4836f02ca15ac43b885310260b9c325837b0a1e075c48387170e3e1f3c3c287670ec61fb40db87f7110a13ec3fd889d08ea1fe43f947fb8ab215fc3fcc451119d1fde2f384d905ad1fce2bf854f0ab2227426484b105ae122420085d307c210b23f0c36106ee0bf23c5c2e7120d15ae1b7856b10ee06dc19f83b907b20a2c33482f70fed15ae3d487ec82cb0dbc3d4828b0cd20bdc0b2856b0fc20ee419e8663119e0cbc29f822f073e240c1ec456d85c2131a2b5c34110ee06dc1dc829d07ba0b6c3ac856d0ad61fe23acc6830bfa0cbc119863287870f041e180728aeb041409d416586de1ea40b287ed10ee15cc2ba828b0cd20bdc3ac828b0cd20bdc43b83490fe601b4026878a8fe70d242288471104a014c1ec813d02c61fea3acc5730aea0d243ac82e1009a0a741ef813d0766058c1cf4759869211442ba87f308e20b6c0298759020601ca0b2c7a90fda0dbc1458877036e0d240b282e105b61fe42b5828b0cd20bdc41283d90d061fec29f8531100a17f4319480b842a1eca402c6830c5a11123fdc663073d1fe62bf855d00e5059633482f7036e0d241ee83df07660e7c0b287f3009a02523fbc663119e14fc1cf47f3869220941ee47db888223623ecc64b10a51f5e23a84b48a9b18244574549846218bc2e542938a9a10fc2a4404b80960a4a3e5c63b0c721dda3d4c0b909ba0dec28787a90e321c6c38f87c70f6e1e143da87c90ec6124424586390caa19bc2ff86090f9622ba3e9c0e709791f2e2e983e10b4910d638c87c70f6a137405c871f0f0a1d8c24586390caa174c27784348f531bac342878f90ca1ce633188bc886b15fc0c680b90e321c7c3e387850db21d8c39c8491005e0f8421a478d80a209b2349c7bf0d2600123c5c13b027a0274089478381de047a3bdc0e9023d1ae63d886b88e930cf43a4412d8112007409680548eef0bfc48d848a8ec30d0c18a47578eae10f23aac4d701721d523afc217066d1d56091891d05fd1d4e17383248e170ccc19882c70e151d3e196825506211cfe1c783148e7302e409144278042109c02a470f819e1c36061800c86c318fc33783610b351c0e17382a48dff03ac07488e48ddb077c21c46eb86ce23e2373c3010ccf190424540698cde01a424546658cca199c22246e581de194c19146e38806170236ec2df05b201ca1b0c3610f1d1ace35986dc8d7b1af403542d785ae195236dc90105fd06162c0844f0935054e0c281528dab1f4c37f46ad8d5a1bfa367c14511b51b3647986548d9308cc19746b5801602744758333058e0cc221bc64908ea195421b848a8d630ce4199809d061d1aae100834306191aa610383128d3b1a7435487b50caa18dc31c859d0eee1232084c10906651a963a9843c8d3f192c32a469d8eba1e2c34c45678ace04721dfc0a1077d1a662ce863d091917de26983e30921149e08283308a3b010409145198c8e22e2282c5eb0b4d137e05c848c895717342e482c90c69129e32384d9091f176c32a447b825209921fdc0fd001905ee36f865902f50fde115832e87eb076412743cb887a1a7c3aa42c3843a0e94190428987da13ac24d41c78586071c14443bf8302054a1d8c7850db50ebe1fa85aa86ef1c6c35587c90cdd0dce1b182e9120d0dc60d1820306bf09ac2d385ab08b200841fd431d820a0cca185c65104420c8217dc64b09be1952172c5d90442092216bc8d305f90aa605c8304842b1f3c3b3420f841e002410a42a586f60bf214ec1b305c20d241ee42998d821e8c39c4293840609aa047c08f00e5030600280c10d261efc3644291841207d4006427f87ee126a13cc3f10bd216aa0ddc49b0cb2196c0d2c3f70889068e10183f90b550676080807282f714cc1f6849a82b3160c2cd4149882217b4206413988ea12ca097c19d00e5028e47182fc80d31f24033c7b70ebd00ce32683a90645000601980011025018e1f885a4806b102c26140318ea210f2000c03100021fb2008c6b10dd9000603180e700f601e4019803500ea00540098017002200bc0078001068e019c03480d1026606ac0d6880510e101a644282e5068e12ac17b80690f52251c2b4868b112901a61a384ab00d2028c097851d0fee1a2c2b48800825f0524148837702b1028e051851d0ffd028e1a38139018a003409d82f7029221c409785690346129c454807304f208a42934069868e159427d8759029204ec09c8159034a03143748073119a003435582290f1a149c14e826a80cf000403180e700f200d403a8013002e0044017800f00ce0b941a380a301a204cc0d6806881470f1c1a387f902b21ba4355875f04fe21ec06c80a3026604e40bd84f7037509fe347829510fe21f427887ca80cf0004073802f00ce0d1c406806884fb)))) (q (q (ReplayFast.packedGroup 6 0x180c47f49238ad60f7248dc2f105e61a5a48ac6091099244e164823891f7166431e84888e570e3447d47118e221caa406c4cb1019056e0a0818f02b524363e48067092123064578885116a081c46048ff8b0a213247dc3d907be0b7c41248f9806e047a15ac2b5055e092247ac5850b310b0e17782c291430bbc07588a091e318f42e048ad8d2622b2475c6a50b0e1a6a45cc55911710c6e18d824c8bf3081c2fc4699889a23741f481e10d31239e085807291c70bbc18548d9871e1ffa38ac06b0e2a0b5246ac07f0245232e23b848890f7139443d48c987720cc243cc58710f123062f485a6917f029447f48b989de15ea1fac8b90d3600dc1fa48b9839a086412448b386421efc19148ad8dea07aa455c3b906720f62454c5590af9229601b81e1049d228e12781bf049922861d38322912f0ce41dc832e911f0f842d6488d924e22ba445c03b0322048a444c6490271220641283da90ff12cc073833090fb0ba43e74879839e166a295c339061913fe27f848b0ef214aa06dc249002a0932064c0c901b6003243ac041049521ce2c585c090e30ce4187486f905621b630c88ae8ef3122c224848c8a570f2c3bc852a8a0f11dc0a2851509fe141a435c2cf049113fe23b84ff09151e8e3d1819890d30e5442b486187420f5242fc3ef0bd216923c8c54f0965137e2ce87930f22248447e83010c82137a42bc3df07b20edc36e484d83b6166a424c0e7023d211e04e810e9087002c00480e2906b081c30742c1858218ca419c6a70e82101a2b3c6510442176441944d781de11d426b87170e3e08541d888fd0acd20ce2c185c08acf17542b3848a905317941f186988eeb1dd4180482780760654091409b88f203a404d429785a6016414b47e78cb2196c493461d88f2122a30ac61d0c2a11123e7c0b905fd1f1e0f9830c8ebb17943ae46a384ee236a326c3a90c9a0bbc01987bf064102ee05d805b07ca00e40ec86a28f7f08743df47c184e623923dfc2190dfd1ede08f86d700651ec61f284908f5f1cac38884b48f5b1bfc10e82d104991eae10c81cd04951e9e48684088f3701b417147878c9a0c823c2c62d0b9106060c080a102250a4e1d682928f030b741a483d48eff0b9c39d82ff0eeb234439242ed85da248c3f142ed899a13943f342eb85d60bb434d476f88ba1164250474d808e02521adc38305b20b7c07a8073029a0d6a39dc2e70645175632985d4800b1cec00246f38e761bca035c78100d51d1e3c0877e8b1b1ec42c647418f621d1a018c7c100611a5e3e086968d5f1efc35747018e821c0235fc7b70d7d1aee3e386ba8d471f1c35147318f8e1cc200dc78500351c463c2876e8d8f1e143a646c38f4e1e6a283c7cf0a0d0ae63e782b881371f3c04d46438f5e190a35fc7ad0c851aee3d586428b1b1e1c2c645078eea141a15cc7110571026e363809a80d71b0c03546af8d7601aa353c6bf00d5006e357801a8d471a9c00d40058d460012410c36911cd20161a08804886f132421b47b98bb223c22eac4cb0f71061629b818482b317540ac403385de00ca377c33d0ddd1fee029893e8fef160c2df47cb8ab215ea3dcc47501de12ca360c6c100d51e8632288bc8d2f1a5c0024763808e09923aec3e308351d46110824a8e6b204c397c5e3115d1bf63dc88e10b4110f63a08734828f10f40a386fc8e471f3c39746298bce19522a5c7cf12290a0e14181c88867186c3098444850310f431487510f821e820b2c165050220aa162c2e105b60f640cf8072850310cc287882910ee0a0416e82c507a220843f68813104e137405c845708ba1f2c33386550ba6178c285c5a5115d0f4633187f2858b0a0416c82df067e01cc08088090fe50a4e19f838307b10a06334847d05261c8c140856f0fe61a0c285854b08ba117c48182c9058a0cbc1e882a6850319a423e87f70e460a0441082930a1e0f7419e87f30a16152c228875d10ca1fb440982e901720bfc3e586670e3e19543c285e70ec6221424587fb08ea22723aec4c5099213742bf85590fcd1c8632a86678f7a1ed43a087c70e421d7433382fe85030a4c1c183db0a16240c2a5828108ba117c153482d8eb208bc19747f78cd211f43fb833f0e460f72414c36f0a7e209e3428767919e22f225dc10509751c8e1dc87f28e37014c09e471983be22ba219c165086620aa2d4c5e10ca910ce1b784330d0a1c8c429850f0c960b9c39c8821110a1ffc26c80bd0ece0bfc45787190e361c7c3e387b70f0a1ed43e487630caa19bc24885d30bce17fc1f085a9102520861be83670fe91c8e39188bc903f0d9c21a43b3876622f240ec47908ee236a241c48309111e8e03586bb0f7e1bc21e2c06f00da0f12260c40b09810a661d5829900d51b063d186c090370b9c18548178c92192c426443390a60594415843310ed1d9e1be80bd0ecd1fee27787fa8ecf0b9c32582ff0e321c6c38f87c70f6e1e143da87c90ec6195424885950cdd1c8e29f88ce89f70d241ef443585ce192c2f181df05ad10ce34288bd0ff219a43458685117a229c40b82e70c96104c2878435113a11d421984fb0fda02e4077848b0eb61d743b187cf0f8e1e1439187670db21c7c37283250272047408f8301056605e400a824100f22442219c66908fa1a2c3428435113a22f445388170a1e10cc3f687f70afe157440d80bd0ffe) (ReplayFast.packedGroup 6 0x27f41b787a10c8e061431c80b90216224231cc9fd06de137c3d08647030a22c4331810b1122137431c87fc82170dbc4fe87a10216061445885590d0618bc4f689031171061633088b10ab21a0c32f84450ab213a40c288010c5e240a085c4df06de27f41e387a10c96197c330810b0d020ee41de83bb102e11140398903030a11ac42581650af9042e3d086610cbe137c1b789fd078e042c0b2881191ee224a085c9fd06de1e8445886610cbe198c325864709be212405c84dd0c721ff408588528ffb15643fe886303621bac45c871f081e220c1d8881082171564341862f120622a40858444909321242ac86831122212c222862f0216240c2be484989d2069424d4811808221242614801897215dc234840e8dc314dc27a86e08c7318e431d89fa89bf0dbc4fe88010f42191c324864b0cae215445b889f0772156433086830cbe18bc2228903030a204426f418589d20612400c6390c76191c324864b0f42225405c84dd0cae198c32f866110aa22dc44f8867088a0ee42ac86830c5e240c08588a90a1e14fc3bb83651001042e2358453089e01cc2d2810b0b8a0cda44ac6490cae197c3308895113e11140d284e90a6e126a4fdc52506fa1dda1b7c36f13f5280626a859c93fb27f443b481189de20424ffc6570f4127f634689fb8f4227e632b88ba93ef02740704935846a24d2435c21710d50fce1f984a293eb191c45a49f38bce2212458c6491139137e40a88871162137c44a49f182ee0482010c02107f9012e2f5804a8057126c015849c80970d4c02589b693df0234049826c89d713ac46249ed915e27b444249ab87c226aa4f6c4df112521be43788ba93d70fc425149e9800a1d2a3c0c1ab0f01279e20184b093cb239419249cb83be272a4f1c0d506292786068873e8d7303f4199404380861ae435349df8396261a4eec221063d1d860fc87608f0f0bbc3c349db860a143c1ae86748dfb13641f186fd0ca927660ef824a92ef25dc38e49d785e603a419249d5868615424e9c38512aa03d4162432782ee047218fc3270c760c7a4e8c68d10ed273e0d8836e923b247408e46f7899611d407784b48c6f18fc31b83208d6f1a4c35b42a78dee21da151c2a7054617fc0e5859a8e33204c38c883e939b0b9c372478787521e1a4e5c9830601272605b86988c3b02a430e497791c20562246c3e309b212320a5c14b0f7906560ca87a9807604823d2c06b0f491b9e30483e311f51b4646e86e68d830f7c1ec82bf01161ea207cc6c10da203e2426c58312ee21324e3c33f066125e630d85ac92c307cc4b04665927a1992312c349009a04ca04dc0a90135187e30f84410c49252631e89488edb194c3b6495d87262572463c653118d251e32889788b7b19444a343718c9e16f2025c04b06e124e6174893881370bcc04d46b5800e1ad2444c4c91111271630a882a8eeb0b9c05c87750649190e372872d0c851426284856283ff03540ff831091e30fc424f476d864a1db439484b50d8623c24e1c44f08e116f610a88ef0b7a12d24e0c2331371014617080508ec70b843b149bf875a0cba210c4c3084212f2025c5ef009526f61f889bb8bde16924dcc5eb0b9926de4cf805504d5151e1cb85470ce9011e170804704dd0b1616283d68dc7175c2c186e288cf119c20f49b587be0f5c1dd845e936711d429280b300d123ee33787c900ce251447d49b1893e127422b83fc878308bc1e0832e935f027425049ad91e212d24d5c5ff0b4926a61198332926724cc24e49a7875a0f5a083c56b020d13861cc8314820f01cc083833080a301441374197832e13824d2c0d309f2128a4d1c2350665268602b813a803b04dc00e813a901b149440644df89b6179426f499f84ce022c135499d817a02c43f2435384060d4a2e7c5ed0816173a270c04109c2048a4cdc1f7061926661a2883a932f0da41ab499585ce192c16b4993817a10da1a6c31306220e341a6497192e20c92246c48d0c7a16624c1c63b0c7e260c32a497f8c960b9c1bc897e9323085c13248eb8b0a23aa4c7c349131b0b8416d856b00e60cd608083348fe303f43f8498b820a13b425f49898bfe260a4c3c249130b1b5432a498389aa166a403c341100d26061a08101027507560ea869a92ff079416b497d817a0f8c14a497b83be168222fc19f035e01ca0b3c16b02ce117c03244fb835613ea4bcc30b044218fc2df497789aa19524bac7b3094d25ce49685c2923f132c07782e70172247c3e748e5843a086447249638a1e258a4b8c241023d1db632887710eda1cb436183250c7e17024b7c32512db190425a496b8c02073c46d4969823e259e05480b70d2d0c6e3598701063604824b2c1ab01a604da4aec1af033e15ac4ae44df87c6137a4b1c3e109412586102800c92bf0e34295495d8dba0f5a4adc0d50019183e0fc860e92b311d425845bd8c7a16f24abc6410c7222ca4aac1af05c20f7a36bc3250dae047a26fc0b909bd253e06b89528d570e44355494d8a9e12f24a5c2010ec11afe35f87c8929318e423a84790b82203e34b874508091c4637287110ba9137e0ef84df0c7e18f4407830089bf077c26f410d82fa04324a3c2210616170c4a1c6c30e51250624e802b07f924fe29685570af524f624f8457093924ee01b80af024524e6058836505fd23fe19f856b065e0cc411b819c8c07)) (q (ReplayFast.packedGroup 6 0xb741a54a238a26282a22ac45508e1261e4c3807b04951d460208750912b081c44a48e3813e054a2bac4d913290dde26c862881eb0d241c388e307b20b8407a43618c120ddc1b0890689e7014c08284f30e92242a249c493093204f2095c90b02561d220eac1d50d4913ce2798574944311643114a1f85d20d9c17e4a1d8692238a50dc39709f5120e2f08983090527a617481e509052796276849c92e30e84191409b8286026a3d4c1910f512586075818f02390916122811e91631f1c4b088b092c70f7c1ec83b70ad90e2e29289a880070e2c001816c8f5b1eac3d643718c8e176c20183708f4f1f1433740f98f4e088407c432792c61682159c4330b5909ae02985ed04d506fe0e681d911b5054e2868152802b03bc05c82e702161d6c3b288ed042a248435989cd064a1f5c180811f023a0c9c1598971002a01e4488806b08061bec0df49a182160ba42a540478406011a4b6c3b9140d25a61dc80fd138d238e1ef83d7036603d23e0c35706aa05040a187c0803b00744d0483389a21952086c125013a0432120c84505f9083e077896c8293083c0e18148837f09040df476d88061db210ec0ef08ea1ecc10a84b50baa1ef435988ed064a1b9410c8221043a05e44198407007625a43a248898c96178c48086ec90a3178c32a47e985de22844f247b1816e1ec23e6c5df13d10dc607782150f9a0dc442884b68f2b1e5418146bf8d7e19ba2d4c287039109c6177843d0e5a0c841aa821704e1134e26284d903761f92001c38b0006117a258c9270b59121e2718654842713942d440fb800e002c07d8213018a04ca078c4c908ea222425880f10fd1120e2f080bf89ca0b5a056c10b07c6134c2f086550d3a1ed405680bf089a121c241487b846221ea1d1c3a311c528664958278821f05f40874a1783860cba50ac6490806176c2e049f186720cba3d2c1df049d05c60b889f08bd71334323892d0bd518ae3d2862a923b134444e46138c26169a28bc91d11bd144622e862285eb09cc1aa41e985ea237a0eac1e903a9121e28b8511090d284e32a88f30dc924b64968654901b02cc406442189861084207484585ce0ba442242b984e60ae2508c45308e11f3632987cc8c5f18bc45a44d58bc2195426a848c941f016449b4a0d85ce214a460c98305ad21b62f385dd0bc621b44604a0b88ee122a504c6890fb925ae32b866310cd0c9e0b88326919702e43e784cb05eb03bc48e427585ea09d41aa459d919623ac2ce896b0b31106e1f2841a85d71a6c17581d10549232e28988ca940318fc5004a078676149a502c00d03e620aa501c1cb06091f3607788ed042a1f324b6c0b10efd1f364b686e487e700ac49940d78bde1f3201fc0d707e500e601c803e9363014c02489b093ff0354105831093db181c2cc488385de27b43c3477584660d0418e81488907134c24146fd8bc21bf22ecc6470bb1194632887748bef07d42fb484d88a2114c33a46438ca6190a3f7c33d110517662ec884c80af061c02b477f82161dfa16bc10b05ad1dd62ec87ee8dc7042c3ba45eb8c9e1b8a0ffc34703fd139e2f584e68c4b06cc312473b82161cea437c58f10dd27561c889d48ec30e343b049e1868a2782013c45b004d27f648d832293f7039c3eb41f9868e07e24fac4c911391f3e17387ce93db0d54113c1c1044d27a6020824c9383013409e44e1938222d20fcc1f909c1278e014800c935311d4264848a931f0fdc006494183ee169a47bc0b711ed24fe02085e7049d24d621e876492270acc2df49038d1221da47bc037024522e623c854a8da3234436844e181a2138245bc00d01aa082c18a48b193c60032454c8a90fad00fe01f88e491531d14203483d8aa220f244cc0c5062121564a0849a909f03443ff41bf837e089a425c5eb1169201e22c86208fef00b400640f788ea11e407b47ef84421fda243c48711d616723d0c2210f0d07860f087a087fb02f446f4027804e0ff23f4c9e9080d1f2e2e685c90386244a3d0c3e90b391a064d8802d093d18e60f2830486a717ac1a988068c33029421b427184e207220d4c5830bb22452097c049019e06a40978132835301340d481328bef18642d6448387c6113446e84830bed05fe30888ae80af01b40bf8133003f007c02b41b7801624d2085c7a10c92042c4fe87e9036e1fb419f8681113906de4ff89fd0f421fa41e3864b0216205c3ef885509e206dc3e58165109624fc31c4681820a13c434047e98c9627fc3f4884f0d1621523f4c64913fe1fbc08587e913fa1e841dc8105138d1fbe44c868b113d1fa63f4868b0fdd226e36e882a912b184c2d64705867e242c11b87049013040440448918466263a441c233131e09b21fcc3f9041216b2340c3310d0212f243dc62f0291218e11a85cc87870f0c40248518742189c26fc54f0d050fb60278072854f0d044d4410b82160a9c4fe86470c961e841f684df10a215641dc833d0d06197c43143ed8c96042c4fe87a107da214a431c3c10c65212622985a490231ff443b480189ba21ea3fec68d117505262e881490b951f6631685d0854f0a9c4fa44df8c8e192444d42a78c96214c08587a1054e0fb611983b9067a0cba1b7c8af0bc222120c2c3ed0889042e40989fd06de137c3d08185021518e632f88f6830b0f1c0b286610cbe2042085c9fd0f42042c1dc87d88217) (q (ReplayFast.packedGroup 6 0x3ac3df80f9083512c60dd843d060e08044098391060e1f7432e81f7041628f42e98201125622143f688650bd2137422b885306721ad4438443d87221f9c32d86590b4a12c4222430385d2248421e8303132e0d5413a81e3028a050c35144d3872214aa22bc6450d9a1e82183c307107e115c1ae85190dbd115e32d8659088a185c2d385d30b5a115c22783ef07c209840bf87dd0c8a1974299854305fe234434387b50caa1314400858112a2134c3f145438c820ba442d885909b21b2a299c61704c205fc2a387ff017a224a28cc6170b5a12c622b867486a3216c05e87f4862701c43cd43078fba0c1c189839112050c1e36f86170b5a115c1a883070ce90d46186839104c3240c3ee41bb912605fe32d86590b1e06940bf888d0b5905fe36f85430376168c33a87dd1206196432d81a50dbe150c250830902fe1f741cb899e8377196432d81a5124d05fe32c865b034a05fc30885a481c30554070417f8cb2196c0d284b11096080c0f8825704c208040bf83510bed05fe32c85330cae146432c865b034a06ec25084c5107e072c3ee8903014a174c32e817f02aa038432a809d0f7a0ccc4908845060117de32c865b034a254c250417f8cb2196c2c7888d034a14cc25085ad005206ec262865d0ffe2194065817f001a17dc415499f8d0e14e44cf84f70375267e32c865b034a14e4250844514a2185c2d6867500520e54106495d8d0e1f72493c9270b490c6631f83190b8116ee236842e896b257442b4499842a23b432584dd08ea03bc2a584b50b760c92138c52511ba293424885ff111d022632a82710f79011e100882505c20eec1dc8343008e267c137823d011202344ea874f0b56245c24c8497145e16022afc56d0abe292a530c0a501661cfc3ff4a5f834e01ca52ec46d037215fa52dc55d0d0510b620584ef08592966100889894af254409b49b989ea26e2031c5e900c502462bd80910aed28ce29e86749463147c4f3c9510b01220e1b487c081e3194c078480b8752220a1b0c1d706c10dc626783708ea3193c40545df8bbe1d424b1c37d146511ee1a4847a829b13e40a648a78c9e279a2f5c64f1461175e2eb85ea8dbb0d2436e44f3867e13ca2b2c33d12c505ee27a817a807f13e401f44738aca11ca237c56508dd15862b285608aff15fc45345798af2229a2bdc57b114d15de2bb88a68b03160445341b5836a229a0dcc1b9114d06860d088a6834f069c45345558aaa229a298c531114d14be29788a68a5b14b445345718ae2229a274c4e9114d13c627888a689df13bc45345738ae6229a235c46b114d11b623688a68adf15bc453455b8ab6229a2aec55d114d15662ac88a68a6f14dc453453f8a7e229a29ec53d114d11a623488a68a7714ec45341ad835a229a2a0c541114d13de27b88a68a7314e445341b18362229a27ac4f5114d295630b885e94a7102c2e649438b86250c192480b94a6202c518448f89ca123a529c4cd13cd2946005800901c111ee485822f08f61d22527c6690ff929363e2837f0a4a19ba1fac3f5049a00ec35349c186720c423f7c235112d1d3e0f7834306211b760d989c086b70cec3a48625121615ac3a78132853717b402987ee829b0fc406b81f10406167a042c08504dd000e1ad86dd05360534001401d82020072525c6830cbe0b02524c5250dcd26e64dc80cd11e11b2e36586548f8309d43e048058ad62012523c90b02752916091811f03221bfa521c2e906ca0bf24edc7bd12421ed44ed86d094830d2408583a10efe0c84073821707762094485804d027609b413284c50ba6072c16b4a1d870e287231cc3790c7126d61a086c8935b0f1c4158837072626d24d3c54d13f10b9610a88ef1359023e1d689a700f70f6415e817d011d010e11082e702160c9440d817705ca2764156807b00851bde200840b0dee227251fc0d5147b2664006457d8afa229a51cc865103228e251dc4e5110928e632e8a34946f1a1445d4a358fe622ea519c0bd0a4a132423a8776946313342474a2f8d1622ea3e0c3690f8128b60ed86fc90e7137432a47ad880a21ca370c7010d66222c02087ad023d05fe1b183970fba15143438675114e196c32c85ff036218440bf844503ca2304370836e93d30d8c4f44a2b917a155e2ab88a694530d8c17481d71433179c05f48df81620df446f48b58c4e153c33e45b18c8201a2160c5b1058121ee43d88b48293052445a45058a0a22d2135c26b116926e650c88b4884316c421047758eea22d2364c6c911690d4e1a988b48f971f2c45a49a3934622d2448c891116906de0db88b48a3316c428c47058e0a22d23ecc7d91169139e27388b490c7218c45a47ef8fde22d2153c2a71169130626088b48097012c45a4035806a22d22e7c5cf116925de4dc88b4895712ac45a48ff91fe22d242fc85f11691e163c288b48a93152445a46b58b621ad213cc279116908de11b88b4846308c445a45c78b8e22d2116c22d116908d611a88b48817102c45a45c58b8a22d2316c62d116908ce11988b48bdb17b445a45e98bd222d211dc5b1047518ce2d88632847b16c411e45d18ba222d22e5c5cb116917362e688b48b93172445a46318b6218c2461c5b1118510462d884108be316c42f8440f8b62103a2f9c5b10be52416173890503ca25da4bac4dd06e225d2513c1d70bba2652512c3db07b2) (ReplayFast.packedGroup 6 0x4bc117890b04a20f72016c02d11260964377812f068200fc014819b020215b4039826d06560a7212cc12f0682070c4c6882284ab0edc19a403f84aa0032016c00f025e0d0412c84f3005a224c3f8803f06a60cb43d64353801e13cc20884f9085e2544236856b03b907b61a081ec865b0d041dc898e807f0d043f884f9025e1fdc211803f0f5a0ee41fb403f868225442498580805b10440168029112613e401f829b0dba10bc228847284b3096444942a787720d0441683dd0ac2254212cc2a704aa096400642a7801e04bc10185f08537254427b813c84b304bc0f881fa84ab03f4063819a83f717c400741ed8e92291a0cdc3410e92242c0994149825e0d0412a804d0ad60cb2097c12f113a0a6c0fd82a70682096409d868709e104be0f688bd025e0d040fd83bf054e096409983c308860cc41d6822b10ca22140a4835312b504be0fd8341077e0a9c12c8133045608bc09741498ffe003c1df821706820a9c0fd8259027613142b2813307860cc41e6826f0ba6052423a847b0dd21ccc052856b00ea0e841ae83c7022a11bc31f858b0b120d541ab81450282066c139868510560e5445d419b8d7a1abc49b873d0de2148c0cd827a88f7100c327876b0f32229c33c85c288df11d43278a150f2e1aec174883e829309641a081fb054e04ec1e1814884b30efc0fd8341009a0964491444380a614a21e1c1ed0f590a9e1df822f054d0efe0fd856506821e6c2b683cd06690a9e080832b053a01ca14dc1ed117907ee340847a83bb0d040ee83dc83db0f0c1dc829c83bb26042b6419d92160d0436e819d026d06ce1c587fe825f04bc386414989ee224a007c34104662244007814904c9003e0078149809a23fa007c00f06a62332007c8ff00de0a9c1198341136a0c741dc800f03da05242fe8634801f08cc1a0831d136a0ee419980fd074223fc0d9806f00ea0a9c44881dd053600340078029004a07ec3a6813d0eea18d4220844308de0efc27b857302d2221443288af107e2274449882b0ffe0ba44be893511051eb634388bc8f370d04132847b0eaf0134491408d8946270c036808d027a04d448c89e5067e044a3a9c2b310551d1e44e84e90a311d06101800c8e7f11b4039471b836a11b42bf46fb88da160236fc1d70bce0b5a36ac57d0af6147c23846cf8c5a22f22dac2170ba6189c2da85ca8d97253c24e44c194a6130410b80e70b0d1ad62c188ae8d63147c38d46a383561ffa001c7ff1056000c432468185b6242a011c16b004605b2339c84b102514f602984f902790e7645d839d107d120e19e85650a7a069c2b683d680f3047403c811e88730794304848283bb0cf411989be816b077405a84388ccf03bc07586a70dfe1d043d640a7843229143df80a70242063c4724641923627f419080e904321a5a30bc90b0279184641d88b08b0f042c3a9455181620df4085852509ba199c4394515872224ba246c38f068608342a888cd01921cfa055c4d90bc20f8c2cc848d0b4223d431e8587003202ac24480050a2a148c3ab435b88261a0434584f686a7031407e835a868f0d1c52c42a7854e03f41a945f783ca26522d1c2c114b615b22abc345133620ec45b4547845a00321e7c3a1079e0f3409d813d01ce0c244c883288337066c4104543877a20942b681b907bd14f62b581b90ac9140e177880b06ae1bec28187470aa514ce0a186ce8a570d0c1eb83d9034e15b2121c8ab0772090c22f45198ab212e225ac1b10ab215f21ccc399067212d226bc1a7037201ca1afc20110961fec1af44b183ca1c0a235c2210082177c3e687ab03b20b4416986fe88b711742be443d8aae11121a8c52f0a7a1112191c3f10a76269200ec06d00390c1e082833f12a204ec027856b0a4d0c0e06c8345026d0c0606c83450d020c42121c23713e108ee29688c4841b0e3c41c41bb82160ba417f871711da228426b86e51196247c1d2807980f21e8a0bfc88b126d002e0058260829702e40a5887281f31e84432400b8cb6196422287e70016090a04ac06d08d615f42c084f10ac5002e07c80950015051e0e1823a812b196432d8445107e1f7432283970ce60d7418381cb02fe19740a388d10f6a025444989f3110a136432a40958fba05fc52a85dd012a224a0a3c2fd060a0ba41a840958c8a19544398687098a1fb423489e6801702544094007800e002c106409581f21b7c19187e7012a02fe1f789ba812b20fc1ca839706ba111c18381cb02fe1f7432e8095110a211405f85db1126219441588530ffe13641d480bd06020c0c38b876511da1c8c283878706aa0ac413b8147101502fe449857510a502563ee8307040607c4006835d0fce072c32e833d110a2194174841b0bb602fc34381bb0fda25442d28805009a116c22782e10129106e270823302121032191c7e70487257451941bb84ae0ccc07e87ec81f30c1c10088130cba21941838207105606ec25887dd0c8a10f42e98391060e072c07c892b13321fb449f86d510e503e626c87dd0c8a174c121898501f1090e3ee86450ba60e4418381f70082090c32a87b311da1e1c1918871147e1fb2191c41b0fbd03e616982d107220c1c3ee80f90645106e4cc892a8647174c18381cb0496085c49583910d62214a07cc4d90c8a174c0e582ef0752195412587b30f7624ac47686c7012e266419187ed01de))))) (q (q (q (ReplayFast.packedGroup 6 0x177c23581cb000a21bc08b888f08cd045e15680eb0d66045c0cb8714800b1ecc47782210bba23b448787ed0c9602d404184e30b861ef44eb826d0b16251c3dd86c70f6a1f14144858f000902d611085dd0c9603bc26885290d9a243a041c2890fda1774325854301061fcc43988930e8e103c208831b09d5020e3f685430512163c11085dd0c961ecc3de87b50f7623b447789210e021f1436389d7121e09b42e1894701ce162c200800509ca046c202824b0e8a072c34b80b503b220fc415808303360fc44bc819c8337066c176419d87e208ec44a84448107137444940058bba08843808119055a03ac3598005080a1d143a586970d8a00dc00988d4800b0ab407587010d6608842ee85df08d6001408b871507921472002c04100fe020c28e841f0026001434987430dea07ac05c82f907d6112c0ce454590e6224a2a1c8bb00160a22293c65d10c90e6e2ee864b13090a263f685dd0c96149c3d988731126149c3d982890fda150c2a284d1115e1e2438b889d1176160c2ee853903de0d4c1f080a50cd6166437681db0bfe20fc415839b0ce915162ee869e8a87177432584870a4e1eca295c7450e961a5c3628013104d14a647787b30c9620ca144c2890fd90c6e29b88ce85131ad415387f309ba224c26884e50d162274144888482331f3406d880e822f1c0408c811700260c6c15686fe8a4f23bc32888ae88ff0ce441a44798a8614aa1d7c56b07ad04be09786c883ab18f423f847908ee07543ca420b841617a41d7452389ea2312111c3a504461e7a04fc09f09411426277855914b90dc61b887b30bd50c06278830089e71cbc22dc4bf0cd21ff410b82210ba612fc4f987f30b961a2c43b862f09ae19fc467885f08a6116a26dc0ef12ce22a225fc00b117512ee1c88556841b02cc45787ff14c2083449544af81de132c08f43cb88ea03bc37284cb0f5d0a0649886a505020f2c2c6867d0efa2684257855288f707d441541fd83fa20aa239c34908df25441ee441b85de0ea41aa42898cbe19842228537051108ce434882a8097106c119804a8033179426d83e311ba11344e48019091107ee2ae81fa88cb11942be44618aba15b222bc1a9105511461a4842f12160eec16d83d6830f0f641ef83c5030e0afc039443f87220d144a883d8872b0e54415442f87b20f7c1de856c883b24e44324383816218e2040c383072a219a01ec7bb0d8e1ef4359803d083a0204090442989d212e2211c81d09110ffe15b891287f7177422b427586d2265c13a853286ef042c1bb43c38786224a1fbc2e90dbd0f0e1e1839710ed0f0e4ae88770362197432c865b088a151433a884d0ede11842be80cb02a605b21dfc2130f6a237427280b909a90ede234844481eb1a0407a43ad8a3e254409e41cf8bc6192c11086510ace275c20287450c821a5c48d82b7039e0c944c38666809f0d1406c804f0c2d0e2626b857b0b02157439f435389d2127211dc4f50475029e3de86b30242047c3d988ed05de228416183250f4602bc05341dd89d207721a0c08d0b010cd633a8659100e126a196c9c50ce90cae2a7875084b314b422240198c7a11e44f6859c8027004c00c824a83c314842c181e104b2167207dc56d04be03ea166c2cf04990a9e32585dd125a09b632585dd1249096617988b884af179c43a4255872221c2117c4750a3e01bc0278109117e04f2101c9510a3e0c1c1ec83df07720edc2b580930e3614242c0407b80f60f5a097c2330bda04ba0fdc56d02ad07c608584a10936029426286da83df13a424d41ed8a6e1112016c51f005907760d8853b038b126c42a844f0b0106e632c8350836b13dc52b405b835a13dc29d857a80b3016c02c82ef0f810676224866e833713a425f415782ae297c1ee415783720f72015c02b13ee12720a4c3dd07ae06c41cf4145899618244d9412f867a0edc2b5856d0f1904ae3ec85a8825310342e8410980e60fb40da85bb027610044fd402d86560b1c03983ed00590396344833b101222f2012c145028224da007c00f004a2274082834109e20c741178233007e1c2c03984430312103c25d403f809a00b60da813a804b22741a08526801f1a3c43b8009868200240a4812f04be04a43ab4009825e0d0401f8009020a04240cd815713c50026097802503da03f400489e3001200940f680fd025e1d0401286dd068204bc0f680fd00121fdc072800f082200fc12a856d04da17c42178473087e0a9c3d6400981ca00940078411007e0d0412a856d005a11f40978009038a07c409581dd033a1b741da83c1059a18c422083ff08e610ba0eec03f068209542b680e5004a07b40928202825704bc0f8803f068209542b681fb04d9039601f834104aa15b4136812f001e04ac0f885f1068204bc0128951027a07b407e802d08fa04ac0f780e50682254409e81dd0aca15ac0b186fa825704bc012834112a204f401483fb03d9009601f834102561ae4012412b825e07c4095803f068209542b6826d001e17c428f820387ba0ee43d64025825600fc1a082550ada09b4007812f001a248c1018025085217c201fc12f04a20d04117890b007e0cac1ee4025804a1d3201fc22f121600fc2b2422b877222f201fc12f03360c2401f83ad077200a41a0825104ae08ac12c83890e1e04bc184800b073d0966117890b068221a451a403f8682) (ReplayFast.packedGroup 6 0xcf4429810b078e05540b283670dd61a2c0dd88d103621fcc44e87b5096a1564439857b0ba613bc1b788cf08a6113c2d2405b832e016a03cc3d11175016e23e8225078e0f0c4328225068620fc19e885305ce042c1e380490fda055445d836700b6029417f87170e3e23b41d888a10d161fcc29d81b1015a227407784d10dca0e9403c405b91761a2c43288bb00b608941a1883f06ce01243f6853b036228d419e8853068620fc05680c109ea1272060c89d09a220ac45d8885081a10e445783710cbe212c4bb82530a0a28842d540ad89d202862ac857a80b7089416e83930d1614ec0d8816f00ba22043f9404980920d241124049900621dc024868b11760e5c401887700b60126401887701420b14050804901a220fc40188770012214c17381ab01a6224c06780c3014a0d741cb816302be0e1417f88bb10ca1c5c47680ad110a110c28f80e7006622f41c482db08dd02b640188770012214c17382ff11a21ed4085800d082613642538655045a1fcc2e98549053a1734039840d020615740c540a18092034441f880310ee002442982e7014a02841ae8397079a0bfc45d871711da29043f940a1900621dc05088bb08a21fca050c04901a220fc4018877001206ac08580d31126150422880f51436002c33a8187106e22bc2ff844303ca1bf44424049900621dc0d5804911760e5c050854114360f640b581830ad9028602488bb100621dc1cb805b88a21eb2024c80310ee01244158837072613ea024c68b00b620fc1bd828b100621dc00488530cd206ac02484c509ee13c43588893113a221420681650fe6274c22880990142058445740a188a21ac4442800910a60b9c11f80a1053a11bc2b682db0aba15f434184711386110422986330ce616ba050c3cd104a0134312826504de039c10b85d30eda212a04cc2e70c96072c17e82d70e2e174c2ed88ed0b9a085c12883210742052202dc80310ee06ac0fc838f13c2252c46680fb09f5012605088af009209f441f4049814222bc401887703561b7409b813d100621dc004885305ce039c08a8155015a0d741cb8393070a22ec415886502ce1c9446887310f8a0bf40e5805b0d16012202dc2fd03a2078c17f835506ae09dc14780990cde030417585130a421a92024c0530092002442983a1075222f4237856d04c6016a0b3c053100621dc004885300921cec01983a1117a1a2c237856d04c6097c02dc55d00b6245a056c80310ee06ac26340a1815a06b43588137027a0134050880310ee002442984c702c3200c43b88850b1e0dbc1ae8393105617dc26c84cd1126077444e40a1815a06b409e804d009204dc41f82a703f2058418a8167014223320b0c38f13a102b62c780ad11260a1441f849f093a26c42498161125d0a1605688930566214c2c7880310ee06ac4b2853d01ce0dbc44282fb0f661ef447689210e760e84142882b078612c445d428587261e02056c58f050a04dc09e80e70092014c1b78885015a214c159c009044902b6159880305f621dc05687b303ca23b441588370e760e4c43042b38d160a9e41f839d10790a160d58225900621da07cc229050a072207bc4ed0d9503d607a8a1c80870d141c68610802711dc11280f6800b045c02180130ab2001427882210bba192c15380f912d6004a07cc68d01f10a9e17784bd0972039c200894283eb15642788951068a1cac2bd882b0a1e07d41d08a4b08dd07d61b582ef04420c2c39287290e621f1435683550cde0a3c146824881f3045c02180130ab20014278887712a215fc3fc857a8027004c48188bc8027004c00280f90e521b0c32888af097628d207cca350fba197407c4013907e07d40028115044217742c1865103be0a9c3ce87970e0211344ec866b082e004a0fac1f5117a1a1425f88ae83eb001408b82e7008613c4110864b0ab207d43e9832483eb15642ee87290d86170c20084b883d704ec04e813c80e301c41de831302ad06ce1a2872a8087010c4e881ea808722740fa81eb0566001408b89510c9617741108043110a20fc28f83450df2224c2648655054e1ecc3da863f11da237419280e7026e029406881b28567001408b895103ea07ac41f88af068a19443cb87f3089a1cac22b41f583d6227432585dd0442010c08b8005110a200c28f887712a207d41cd889283eb177400281150c9608840218013115e045c442851f05ce0fc411d83230ffe0df415981f51056241c38b88ed11de161c25685c283eb10cc2d683f903ea167a159c5dd05f2265441581cb05650e6e401887705ce17743258963099205943ff865505f21ecc41588ed0726206c1d083db05b20e243f942f986f6289a0f5c1eb1175004e110865103be1e74490872d0e02004c37641eb822e001444e81eb107e0be443b839b112613dc29c80d909390e6e2ee864b099219543d988ed0746149a17cc83f022e001411084bb115e160c2eb82a7110a0a26264826d82f6224a0f5c2e70cba21943ee85dd0c960fec3d083a90e4e16f43e884a90cf9010e20189730bd5004e0098042833b22f40cdc68b13f1065e1a78a38823709244c382ad0e29045e34580b58d0e1faa041c7ff071e20fa002c5dd0c961fb405a8083090e1fb405a808309c60e6c14482210bba192c3d987bd0f7623b447786b30d8e275c487826d0b86251c075858b02320ab429584050082)) (q (ReplayFast.packedGroup 6 0x20fc449886500920bbc00a87ff017a0d9417f88d10f6a1c7c47e8717008e192c050889d099211d414a85070caa1de43ee872311da0ea43c380330836268415881c101e616442fd82808143014c45d804d107e224c432804905de00543ff80bd06ca0bfc38b872311da011c11f84a50cae22f41d487870066106c1ab82b1044e05040a1843a80a70124026883f10ca00543ff82ef112608941e3866912c61a2c0b2889d146a156402987ed12a2016e278857a80a7013441f889310ca012417780150ffe02f41b282ff11ae1f24292866f0bfe1c7c47e84dd010a12442e983e10b2a142a026c0471126089400a87ff047e014402987ed09ba02cc02682010a0a19cc2d585ff0d560f8445d8525121a19ba026c04900a61fb400a87ff1126045c02882250686011c32588af00b6221402688bb0d0a22f423c838d1056051444e8069881613bc28c404d808e17b402480530fda224c08b886505de192c112804d0fba0ea432c84ab0802102c1e5889c80cf06e433a405b802a1ffc05984dd04260f8c3da88dd09aa12442ff850f0a4a16cc45d4053822e01441128343008e224c2b488bb00b6031406a88cd001a08b41af826b00a620ac1c684791469016e2b488bb12a20d0c44987610d6220ac13e8053910a136400a87ff115e0dbc5244051844a0d0c02d8864808f011c45e8687008e22f4024864b1126089402880530fda20fc1a186851176002c32c8391115e230c1a8830d0b0621cc33a81cb1311014e4498047117a219400a87ff00a21fb434288bb010a002c461405190ca012402388bd07520bbc4498225002a1ffc4a8834900a620fc1b280bd0efe0bfc07388d108861ed40284053808e1a541128391146901462538884808f066c33b87dd008d01361a1839108f1011e432804905de0c5c4498225002a1ffc45d80471186176c442804d113a01443f689510692014c221851f03d6019c2ae811280cf254452e882508e615ec3ed85a280a3203424c875a809b156427788cf017e11a422e8576808f22ec112886500920bbc44983c7002a1ffc023883f010a05944b187ed113a254427880a0808f224c00a87ff11761494432836d044a0124177834308f20e344158051008e013444e80670fda2544237829d0ada168c2ae84410fb61b52033c0b3086d013644980150ffe1494432836d044a0124325855f08de055c1ee88cf0fda0aac0c6844709ba02cc43987b30f7a1ed447686d311ba2934450815d0a0e18145074047868611e41c6882b112600543ff8825079a019c44e85590a12221426c8a49115e080402383110ec6099402680e3013a1082033c343002a1ffc292864b08ea019c45789a70b061afa033c2010c320c42028c225068611e41c6882b112600543ff852510ca0db433b804905de192c18b821700ce22bc1008311014a014444284d900d20e8441283bb008e01d411e825d108609c4392879706520f3c278889d1352100c50a80f30eb6170c2c4872305ea18aa034c4d90686080418880a5002a1ffc29280ab113a11d44ba80690fda17fc1a381ff08de003412d894080a300543ff85250bde014441280ab113a132423a80690bfe169a055c5590abe1a0c164815680cf14942c186090cde1f0c3e488ef0a96019c4a280ab02b2074c0f389488093224c1128853016a0124060865711761a2c04c40c1802a1ffc432822500121fb4042883f117a28d41c88687090502160858084816b214c06080b510a61a2c060c2250132002c51a4099867a0ee41e081fb0eb1021649c806591a621ca02dc0150ffe0da41b2836d105620fc30788ba80930cf41b788c3025d008e27484bc802b016c45e8903002a123441f4015878e005402487ed010a22ec1cb8099036215044e982c512aa002c1ef8865115e0b742b6883713d2060c0c4888502da008c2be846900c9026602d87ac810b1fcc02dc01500921fb40aa805b010a224c4018877013220fc08580b913a626b4217886505160d8c1cb82e910fa22ec38b88d10d16059447687b501a2151442985d3037622742ac84b50af613bc1b780c107422094190821713dd03060a482e1119e270c4244099802a016c4018877071e10ba042c225002a02144e98864810b195c45d805b002a01243f6834f01820a2c1b580cf071e20fc08582e90d1614ec056889d09a2034442980ef01320e841e68825139a1dfc39288ed014a234439887b3143e0d5c32a81cb027e174c04281688133005432b834f1176030414580cf071e01243f6883f0d160344429853b00b602b444e84d106d605242b682e10aba15ec2be84f508e2270c442840d08a610e404c85ad115d03461dc882d08c20522067c05b002a10ba060c0151359016e02d88bb149e273c43b405b9006005443b845f072e0eec1624015844a030445d801512ba06c200ac225018222ec1cb819710ca0d0c41f80490fda016c44980b9067a214c17383c702aa00541ed856d106e0d8c3e781bb0e2e227447687230cae22f43d683a90066156c1ab80e71211005611280c111760e5c0cb886500921fb402d889309ba0d0c41f810b067a214c0aa83a1019e0f143d685410cea002c2ff88af077e221400a889d09de15ec2ad855500e6271416382cb06c624142e7401581720b9c23a80150e22190c2c284fe819f27e4060c19710ca08941a1883f00921fb402d88930172) (q (ReplayFast.packedGroup 6 0x236c389821b0b7e261c01b403f900621dc00a885312be20aa01bc249056a0b52015c80310ee005442981cb12bd00661cc87fe802b224c40188770022204c26e864b002a1774110800510e61ecc3de87b511da1acc380802b10560e3401b80410f9a0abc00c88af007e1c54075817113b900fe03f80450a39006622688dd00320f8c0f040378022204c015864b0442177443987b311da275c3de87010d6623bc00284dd006e0c2c31b831f05e2170407780eb080a04643a282af007e1a5a01bc80310ee0044409802b10560e3432582210bba21cc3d988ed0f7a1c0435988ef042a001426e82b7006e03bc075803f039e199c457803b049a01fc0918045814a1aa201fc80311ee036c03f8714806f08844eb832505e200fc4b388f90d2d00ae32582210bba21cc3d988ed13ae1ef438086b311de085400284dd005601141258987056a00dc33389dd064a246c01f40458442275c0ec81cd0d2e1d140228637063e17040778404808b073411089d703b21a5c15b803f064a03ac37f82d307e900fe15b87370e8a200c31f82ef0b8210142ea867b02f20eaa015c2210082177c23587cd0f5607644ee82d305a21a6c0b886a6802b19a400a8a348047192c0088813115e153451640159126200c00a87ff0c96004440984dd022a19dc01587b30f7a23b410a86b30e0200fc44289f300820114011889d09fa03bc2ea84af024202dc0c68173008e065447287e9049a0c7c1568298808f17542a7857b0a7e233a011c89309ba0044409801500561ef435987ff007e2214020804513e61eec36387b5089a237438087b311da200c43b838f05ee1a2c0d8855900460f943d8841f0a1e1192022c0a90ef5008e40188770ab2008c00888130082192c26e804500ea209434183db0c5e233c16782e3088e24fc451828b115a0f8c2ce404591660e840b883db11ca0b3201fc64b0022204c26e8413007e22743458068807f1ef435987b3042a03bc10e87d705e20bcc20384db0e8a12bc01b86968057192c008881309ba18a4439868b110a174c397845b00d22274077802b0b4e16ac22c88ce80570c5c00887cb0dee1dc4396832500470bbc40c40158c960044409889309ba02cc34587f3002a1d6c3d9838b0c5222740348884802b224c3f985250166192c4018011102613744768215004622bc39788730f7a1ed4359870111ba1f1434c801512c2222c245861d0922255c472866f0b2e153408d402391261fcc0aa864b062e19a4008881309ba0454011862910e622142e986f70b921e142e687cb0592169c2d5823908b2210c1a6862280471fcc29280b30022204c26e87bd0f6a23743e2849107c2005433785ff0b5a169410385d30bd220ac44280bb0dc100561b688188023005445d83d10021005632e8011822e08940118853067a00440158099002a20fc28a8a34802b22f43228865044a0cf444280090fda00543ff893911a21ed4109848f009622ba015c2250046214c04c8413008e0042011c011044a008c41f83430a2a24bc45d838d0056187c02280df125203641848685117a00fc27a831b002a0e2403782db045203e4030826504ce10ac213857708c610f201fc023107e014411283430022145445d892f071a20ac01588af008a03643f68685117a0c24494854d0c96221401f82130f6a1f14337850f015a22742068371045a21ec0954045844a008c41f83430022145445d892f071a20ac015854d115e0144325831103960114442836f06b61fb410987b5089a0c9c3d340458022008c41f822506861d3c28a88bb09ea0fcc24f852d030a197c3f9402b844a008c41f834304fa008c41f820110ca08941a180110a2a22ec49780510c96037c49480d901ae1fb444284e50d0a22f401f802b074202242e985db045a26da01fc3d309ae04b403e402b87ba15b4170855d005615ec2bf853708e100ae24a84970afa28442d64023844a004401180a5002a1ffc05887ed12a20d2429e829b005606d427b86dd05ee1b041cf82dd07ba209451a402b92a213dc29c83408047219400a87ff06ca0bbc008822505fe1c5c47680230fda13dc1a48951005622f401980e7007e110c51a85390b02270c24d402b85fe1c5c47682f700562904239402b88a2254427b82dd0ada0e7c2ae85390af5008e43282ef002a1ffc1b282ff0e3e0ec438b88ed05ee192c00888a1008a22f40158023113a1b9407781e907420c9408f818d032201241d286c48093085c44e88d10f6a195411288bd0e2e085400883c70e961f5434880490a9e12dc20a85b7080d01262e98683009215ec27a8885081a176c2e6404991a21ed446b87c90a1e14b429b866f088a17fc316848f118626f444240238ab2008c0738517031a0c6c056402b822a004400a84c509a222742ac8023119e14dc015404590ca0bbc00a87ff06ca0bfc38b88ed0c96004433b83a90f0e00cc10780e7113a01142728047910a05ec51a404589d20bfc46887b50e2e24c432a85b5129a19f2008c865002a1ffc11f88930092192c1778047009a20fc1b280bd05fe1c5c47687231262014c05080851142004402287eb07521e1c10785030b6a19f2022c2ef074a0c84158835480230bbc05e836505fe1c5c476864b1142026c042871f11fa004428d877303261d540ae8419002e01dc488804504461ada050c0531176257402988bb009a) (ReplayFast.packedGroup 6 0x53e0a787fe82af19dc2b141498d0622f20a2c55d117905061de88bc827f0eec45e413b8c5e22f209bc661117904be32f88bc804b0da4012412d8902075202cc36900b1023e005808e812f134404b404b801e012a095c64f05c904a61bd8360824f192c51640e58ca6039208fc33f0405046e31d831882330cf409741118a3e0c1a086c0110e6904260088718810f021c22a4103893a24f412c40fb92521dba07cc9b9025103d600c883e801f003c27084a5081901ee19c89f100f60cc2079c559117902b61ae82e70c96195416b87bd03ae248405640f189ee14b424e40eb82de1ffa072c2e709e602e407784cb0dc6091c36b4093868a024a071c0d9068a0c4206ec5350ffd036e1bd878a81af14dc13f40d5846e172a069c3b70aed016e2aa805a80cb019415440d182fa04341a98110819f240420e402586aa265c1398024819302e426584750b621dda062c013100620fc45d81651125030606e87fe817f103c4d140bb8216214205bc1ad0ffd02d63608136815b0ff4011c0230ffd02ae29d87fe815306c43ff406f90ca077c521404f80de013a050c33f072a08cc48583b5008e0f5a04ec60906fe1e9a04dc47b0ea502660088812812f192c509409581de1eda049c0671131023e145833481030204415408987f220aa03fc28b062501f642b882a800f0a2c003407789ce20aa038ca25105501a6145851080cf0a2c4744061850620aa02fc61310550176219882a80a70a4441540518bf220aa026c2931055012602e882a808f0b644154045853e20aa021c28b0c4100fe16e882a80770a2c171403985160a1a01bc61b105500d6145839e80630a84415402d841220aa015c2df1055008e1c9882a802b0e344154013912600543f6802b117628bc00984c509b21324442889d0046214c0168877006201a451a40318022204c2ee87f30022204c33181f510c900b601587fc80470cec5038307063a21dc072802c802720443f68a2f006e1ed422688dd0f7a1c043d982151176004c51a801110261cbc4578951068a00c40d9807110a620ac32580230a9a076c0d4888510f21684034851f07c20fa444e822f021203c4412862f09bd004e3f683450f8a155c021835d071e20ac3ff85250cde1fcc302860d0062214c4ff87ed0aae0e0443282ef0c96004440985ff071e1ffc021882b06ba0d1446e872311da00ec01a8885017600e4192832102ee004c1d0848908de0f8416789df0b5900e617785ff0022204c10c84230a660f844cb83590b5a0e9c147828d1256093c04b8038806b0d14021801100e2204c01a8221008900ee325801110260d14021807113e6116c01a40379176004440987f30ffa21dc1a28951036601c401888530c9619542e985dd0e5e27cc22d855700d2082c1ae838f113a1ffc23a8525006a1c9446e87c5091226ac33740358aae0e0443282ef0a3e25441a283250642039c1d08137027611bc062830907da0aec00682bd039100c61a2801112a206cc038882b12da0ee444b88c9115625a444e846f057a039c1ae838f0c9211d417180930ffe1494018892b1382029409382710afe1da43c840318c92004440988af0e5e153437388fb0f4e22141f087690a3e042200cc0150fda098432b843f07220d144a883df057e019c0088018805700543f6801112ba282443b8345072210fc4a8806707be0afc32b80198cb2196c33884450c2a025417140158022204c44980190c8e177443987b5089a1ecc476880310ee005445d83910cae19743ee800b0cb2196c43288af088a1e842c1885309a6072c2cd85ff0f5a28ca00cc01511760044409889309ba0064429864b005622bc39788730f661ed43dd88ed042a24c44e486c70cba1f7443282ef0c9a1e1c1d480330076085c32086e501ce1d1444e84090eba221437b8035116a1742015c015097d006640188770022204c26e81150672134c12a86570396029445e8645003200ac0fb81c3036e285c45783b500621cbc43940318022204c3da88dd089a20a4442840b0ba2196431a402b8052004400582108033200c43b83390722195c45e864504aa029426980290396004440984dd051621b423f865d0f8e281443988af10ca032404b809d0f661ed434c869d0ffe0ccc198865911ba11341f385070ad6071c47582df0546017c1ba40159126200c43b801510a60ce400c802b10560e343f983b9119201ec44b402b900621dc01880b300561ffa018c80310ee0ce4008881309ba1fcc46487ef01ce00dc432836b00621b6408f811d0082221401f87ff0a4a064c034889d086e26cc39785ff008b217c467403f871e03244384037912e0ce44648381011d00c646e880310ee137401887ff0a4a20345268491113a1a2c3f985ff0a9a0f841dc8559112e16942e286828063200c43b802b871e090c3f940199126200c43b801510a60ce4008881309ba177432388730f661ef43da86b30da61c0446e844d003206a4457820d144600ac1ae838f07021ffc4328525149a056c30e848b0c0a18340df863d02fe23bc15a82d1043e0ffc15c402b900621dc19c8669061a0c3c495809d119228d200cc0111026224c32385dd10e61ed422688dd0f7a1c043d988ef002a214c40188770672137441585f9115e160c4e4802b02b21804303803f03e6081400680970062144c50580b3003100c632385dd0062)))) (q (q (ReplayFast.packedGroup 6 0x111426284dd1476224c29b80d280d7076c2f184d10c9217644608655027620fc3de84d7067227c4380886b07b900860018015003e22bc0d680170a9e03cc0ed85e30c1222742688649130619543d987bd0f6a0854490844d054a245441f863d067221fa00fc1ad115e005c00f814900da135c31385e30c12214c3dc8082803f22bc2a780f3102e178c429889d09a203bc32a87b30f6a085422684b30c7a245200bc3a1076608ac09e801f0042076c2f18609130601d4429864b002e025c32a883f113a1ed400984e9013a024200fc22b01e6205c1d081db0bc6182448e865513061ecc47688530dca227200ac099000606b445785e3002a01c439c8137107e0424432814b06ce0ba44498a1900d5005645785e3035a007c00a81490c4e01b426b8853000a020e39c886505de020c41f8013015a13d427485f5081a22742e682170335020e39c88650bc6077c1b38065086a224c26280ac80db189c09d800510a500564298115028a226c00a84d7055615c42b7818d00de03cc40b85e300da20fc04186550f7a1acc49d8013093a029406f888b023a258449980e90d4e06f434d408381e6247200ac3dd07b600541a5406d80de178c0ef837d05ce247416b401f915e06b4429813d00ea0ecc1d085e3078e192c00f80210caa1ecc3de88ed0e0201b4432401f8c960e842f180f3123a19543d987bd11da0854380801f00db0bbc45082c30e2a2294459404f802620fa010c4c514ba28ea00fc54f01e6217426880ef118d000e45d87ed013206b44a8806d0006013c00f8853067e00d41ee89f1138e0af408080730116004c06c829a803f013c03681ad12a2000c010801f067e020c1ec4021915e076c2f181ad12a218241bd87e11182143c262857b01e6214c01089f51125007e00f882e809f000c02781ac80db000c03687ec80df02a401183da80db06b4027895100da0524429833f032e04bc01580470c6623fa036c951028a226c1ee833f10a5013e1158852800722ec04c800300de013c3f688af035a01b405a84f7035a254418b883f015a024c181814501e6044a05ac4f712a2178c094897f025e143c2c0857b01e628ac44e8445099a11a4442406d802601b2027c0030fda22bc32585e3074206b41d9813d00ea005c18b80b5107e024c02740b5827a18244498127110a11b40628a3080df000c3f681ad115e076c2f18609062e007c03684f702e60f842d087931242036c41f406d915e20fc2f1860905ce04a41bd843501461214449401783b61824173870302520dec38b871d10ca028c476872311c20d5c22482c30e76180c0ba8501126d000e45d81ad00061fb400a8951068a06a2001c09900da000c0d688af002e20fc1be8435098a01bc44d81a7028a02b2037c8af000606b403680b5062e005c41f83dd069613dc03780ad829215ec31385370a5a0014367844480df0f6c1ae843505ce178c0798a2b113a1334035c885025e11140c2853703e1005e2f1864b078e0e841d9813d00ea20fc1be82e700de219438b871d11da1c8c35688e106ae0d543cf873b0586050c0ba81c100d6239438a87070f4a09ec00b81b680db026400181ad115e01b405a80ad1136051441f80c50af60df42628434816b25443f640ad87b6224c41f85e3078e05dc0b280ad098a15ec079889c80db06b409e883f112622bc3f68525078e02f41be816503662214013c46d1461000e18b8027002606b418b8027115e026401180a900da0f6c44d8145107e03142bd8003098a207a036c02301520c5c1d98141027a04fc44d83df0696031402480eb02da030c098815302d100d64a8833f04560f6439c8034809f254427b830300da013c180811280f7036427b812f020501c600a807a80cf05140c5405789d203cc0bc80d10af5008605580a909ee20c419f81730b020a6c22784250041007e46c80a9109e0d1418a8183016a0f640338057003e04ca013c1ad0152008c0138135069601c40d083de826b02ac0d680a909ee20c40c981730b0205ac212813480fb0cfc03e41b78c0223d20d9c10b0bc2136439041b181ea21020d7c4dd0177077c2f180bb0f7a276c49085ff1395052e08580b909ba0194439814b0f6a260c33686d0835b1f74408418183be178c1f184d906ee280416b41358af604d407981808357042c46f8a3b11a21ed4314415b81520ecc0ad83d883530f7c1ec81a18282226a0cfc0a502d5064e05584f71062064a0c8c4ef01e61302032c10b00c9016e297895100b505f60b3817c803f022c00f40b592a2147c05a83ac809f13e402740278182064405584a109ea009a0cdc64b09a203bc32a88f3064901ee115807a80fb01f40af815d11360eba0cbc22b07b9065608586548327009c0b94191818202ac24e4027804e03aa012c3a9004906260798428830f200426c87e2830702a446c83de827b050409f8072826704f409984f1022505fe097844482fb056433a417989d203cc25e416d809205b20bbc5251325028e0ef80a312f505ce41880ab094505c62678782813b143c04e80aa82df23b410a896e82d315ec048816900e5055604380ea806b055401a415182aa05420b6c16d0ffd05ae0b587fe82d306843ff41678a821ffa0b1c53f0ffd058629887fe82bf067c3ff404980921ffa0aec1af0ffd056e1c287fe82b30e5c3ff40c381861ffa065c0cb0ffd) (q (ReplayFast.packedGroup 6 0x342dc8034801b001c19f800f003a001c19f84f900c6020c022803107aa01c409287048007089451b8a2f00f2000c00688bb000e254442284f706f60064429810b0132221400b86df0e2e1334476889d02f203cc07389710159006603180830bfe072c12088d70f92023c287866e802f214c3c58098801b22ec0018a37044a001c34584f712a200641be8739002e01740064017945614b42bd400d90ca00344428845000e00fc085802911a21ed432a84cd113a05e407f813700a6005a014c00714860bfc0e580a501e2005a006c00709f2020c048802d001a031c038400f800e022c007400780161fb4401887700aa000c51788bb05ee00dc019804b026e04bc1bd8049000e02644428a291471001e04184f5000e1114034808108a600a407080a90b0101260258137025e01ac0858063009228ec01f81cb088a195429b87bd12420c1405284a080ab200c43b804b006e08ac0198a2f026e04bc02e806b00fa000c08580630112012451d803f039619543de89210e02015440a8887088a003412b8537135e1d7a02ac06b0092072c50f878e806f002c01b88ba8097002c51b40378cd2000c51b804b0d1600dc429805506f6072c38180110e3e0ec438b88ed010a06443e5840100ae042c04c87ed113a02c426880ef02de09144ca40578156023a025c0370d16000c51b809300960bdc1a58225007300e4010404b810a0234025403790a600dc041868b000628dc02ac039007e0dec055805705da26540eb8098806f1a2c0018a37044a020c17b8039010602ac010805706961034043805b006e151c2e6404b80ba025c025401989ee20c40558081003100fe4f9809880730264429888503561fb201bc0cb00ee021c02f806b007e016c01180dd029e05ac0af815d00aa01cc11882688007000c41f88bb0d0a026c09b8059046a00dc345812f046a01640e48137088a01ac29b81ef012a04ec39c8038806f018401b409b8d0a24a43458137013604bc0f6409b8942025e097806a806f01ac22280370091000606b8000812b03e4000400f801e0002016c02d0001024e0fe800080a7014c000408981120002048c47b0001023e291800080a30144000407780ee0002031c0630001023611d800081170534000408790960002042c5e90001020e13c8000810327ac000407d8136000202ec05d0001017e02f800080e323c4000406b834a0002005c00b0001016e0d1800080b307dc0004037806e0002025c5a5000101262d68000808716bc000404187de000201ec3f10001007600e889a8067000408c833d0095000e00188ba803f1c240004003907e000c34287ed0d1601ea00dc00111b2155a00bc001002e16b200cc95109ee20c401180ab02d624643328153011a15e2001c8bb13a2026441f801900021a2c4dc8a3b078e1a1439c885313e62214432864b0c5201043d988ed0586000c44e818902f21004073803d014d006634580010156030446c80a902d603ac4dc86850e72021c2be8a2b02a6027c00bc12f0349000e02087bd0d661ecc47680ef02e21ea40538121015e063c00f400180e200cc449822500061a1445d8017003602a400080230132000c3228033115e006407a81670cea042403585ff138a1bf402d8885113a147c264857b111214340cf4017915e026401987ed1176005c07a401b8066224c021801b0092000c3228033115e1fb426e80b30132178c43987b500b206c40ef86d080b301243f680030c8a026445785e310e61ef449080b309ba089401980010a1e06c44e580850bfe020433a88ba809300cc009801b013200cc0d88059009101ae050885280b306e445d4049915e089400080bd11760e5405d86750992271402d889c8087004c019c04900061a1400088bb072a14e432d832c804b031c07e81b48003000c34280710002000c457868910ee02640088013117614e432c83910cb6023c32e84450cea05ec26284e909ee1fb443285ff0ede03ec44285f5113a10342ec80a50082218c04a885280371a140014001907e000c3428001008622bc03880030c8a1fb41c188d10f6a084c45d8099110a05ec035400180061a1403880030d1221dc4a8804306f222bc0f280111176043404c8001067e006c4428181112613dc29c865b003a15ec0ab898b020a02fc07b401b823e04441c3889d10ca0ba414482d6800301c404c895100860de44578853086a131400088850302224c29c81c48003214c038826d021a0264457804306f21e2c38e88e10c061c7c38b843505ce02f403e860b025a149c457860b0e4623b417381e5000600cc1d489a1004a016413a85930002006a03ec8af0132010c1bc810d0f161c7447086030d421c5c39182e703ca000c051829707ce00942934043907e000c34288af013201c402187ed117601ac51c817b14522212021c0030d1201c443b80b7117605640b3817d0086224c0bd8192808717fc45781e50006191437e8885146211a432c804280e31a1c00140499206000a010c023004200ac024889a80db008c03e406b8fda005c4494049827a057c1ec402187ae0f7c0ae813c803f0a644fe86bc800706740014017817206ba001c7dd0022000a00ac04902da238c0754003917602644578015000606b400f8021025e04dc39c80170292076c2f1860910ca0dac035889d00da1764460883f002627c42e3818880db) (ReplayFast.packedGroup 5 0x1a00dc003045601bc167889b127e05140e5814900be0b02007c0030002045c02580170c8e026411f85dd0caa1ef4490834b107e006c1bd800e8037000401c40178006103c1768189002d006600588ba802f28ec0c387e4802b20541b988668003002c45d8019002e1a14000400d92a20cfc1158035026e065c02680470056226c083800c8003000400180150036224c41f8099113a14942ee8992800328bc00040198006006400a8893009e1fb404c85dd0aa1006e51784ef01e604dc097844508d203142bb4019945e1a14000c4f5000202340bf4017803e004a00ac015003622ec51780150a3e02a41e3801d0d0a005c41f8165003228c200ec8930a3e20c40558080802b28bc00a801309ea02ac0608080802b22ec0018a2f0132177400a883f06f6075c3f68065112600f427a80ab010207bc052889d060a134446887b5032900561e3883f002a05943428137025e007200ac0571125003e5068906801b05440808066800f02641b988648007002c0078225001a001c0018a37117600543458034802b0cfc3458951032e00ac47f4003800e003419f80030d46005451b822b145e056c03683d906ba20fc010c8930132221443284d907ed00560068007146e22ec04280150d460cfc004868b032e01b4097803b0052009a006c225001a22ea00ac13b01a9003651b8015107e1a2c010803f001a15443f64021825e04dc001899d06fa021400685250fda11140208469085a22741c580c90eca17fc4908a030085005651b8003004220fc345803f025e00a400a837b112602643f681d700c90056003822b000601bc39c80470056008c00a84fd0292239c19b85c70985008651b83c708260214006868b026e02a4097883f0216059400e837b01321fb422281d709ba02e40208469055210b42be87170e3e22742a78145042a0ec44ac81390802101c07685c908621d2c09d802f0de601cc0918075033100760548739002a0edc2be4017945605842bd40078016003c08b8017000e28dc45d8853001a0df417383fd12c61c5c46888ed0f6a026444e8377110a02140c84017844a001c51b80110006045c0108017117600fc1bd88930132075c42985751109005e45d808501520f1c001837b1126059404c81d7141a214c00b871711da064444e84c905ae039400e87ec805305840b18444804702a400a857a8043045c0548739004600841a58029003a00542bd857d0262055200ac0230152051400a889b027a01ba014c1630ecd007628f857b146228ac00cc46902fd003e0018012801b000c4494007809e000e0058225000628dc003833f045628bc27b813712a204bc1ee806b02e6))) (q (ReplayFast.packedGroup 3 0x72003c013000b045c0258007000a006c007800b0006006c000840f003e0024443800d113e01b439c85eb11a6005200dc22b12a20cfc1ec835d000219a4006806d0e7220fc01084f7106202ac1a04005822e001c02580030002103c442809910a6000c11080050c4e006c44e801f81e613c425c401d800608840028627029203cc442889d0037000c2ed86470bd6100c26687b3025623b4477811b064228541d0863d06560522007c00b1081001e00c8001022e012c00b8099107e001c3f687390006191c2ee80ce800f000c41f804b001e000408b80170c8e026411f85dd0caa1ef43808921110a1fb42f9801b0e72) (q (ReplayFast.packedGroup 2 0x600280130d0a004400181170002103c0c48007000a0ce4115833100a200240668847021e01fc0cb400980060014003833904560cbc08b89c1028e0af41648197029215bc2b8849c800f012c08b8009000e01ec00240098032214c00186470096000404c85dd0d16005c32a87b311da28e4177830b0742) (ReplayFast.packedGroup 0 0x89400c80050002004c08b8005000e0ce406c80e309ee009424f80590fed))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2449824 : (runProg 6 (evenMask 217) (s2449824,get4 s2449824 0) p2449824).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H1_R1_H1_R1_H1_R1_H3_R1.H3 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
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
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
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
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z441 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z451 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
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
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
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
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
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
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z662 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z694 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z697 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z769 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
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
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z865 := (m.upC 17 0 [16, 19, 21] (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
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
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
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
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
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
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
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
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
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
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1876 := (m.upC 36 0 [37, 52] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2121 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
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
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2177 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2234 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2237 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2238 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2245 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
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
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2350 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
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
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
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
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2772 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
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
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3253 := (m.upC 62 1 [60, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3288 := (m.lowC 63 0 [62, 61, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3330 := (m.bitC 1 1 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3336 := (m.bitC 1 4 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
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
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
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
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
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
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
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
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3887 := (m.bitC 63 0 (by decide))
  have Z3892 := (m.bitC 63 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3931 := (m.pairC 2 0 55 0 (by decide))
  have Z3932 := (m.pairC 2 1 55 0 (by decide))
  have Z3939 := (m.pairC 11 0 13 0 (by decide))
  have Z3940 := (m.pairC 11 0 19 0 (by decide))
  have Z3941 := (m.pairC 11 0 21 0 (by decide))
  have Z3942 := (m.pairC 11 0 25 0 (by decide))
  have Z3943 := (m.pairC 11 0 26 0 (by decide))
  have Z3945 := (m.pairC 11 0 31 0 (by decide))
  have Z3948 := (m.pairC 11 0 35 0 (by decide))
  have Z3951 := (m.pairC 11 0 41 0 (by decide))
  have Z3952 := (m.pairC 11 0 42 0 (by decide))
  have Z3953 := (m.pairC 11 0 47 0 (by decide))
  have Z3954 := (m.pairC 11 0 49 0 (by decide))
  have Z3956 := (m.pairC 11 0 55 0 (by decide))
  have Z3958 := (m.pairC 11 0 61 0 (by decide))
  have Z3959 := (m.pairC 11 0 62 0 (by decide))
  have Z3962 := (m.pairC 13 0 25 0 (by decide))
  have Z3964 := (m.pairC 13 0 28 0 (by decide))
  have Z3965 := (m.pairC 13 0 31 0 (by decide))
  have Z3968 := (m.pairC 13 0 35 0 (by decide))
  have Z3973 := (m.pairC 13 0 47 0 (by decide))
  have Z3975 := (m.pairC 13 0 50 0 (by decide))
  have Z3976 := (m.pairC 13 0 55 0 (by decide))
  have Z3978 := (m.pairC 13 0 61 0 (by decide))
  have Z3980 := (m.pairC 19 0 21 0 (by decide))
  have Z3981 := (m.pairC 19 0 25 0 (by decide))
  have Z3983 := (m.pairC 19 0 28 0 (by decide))
  have Z3984 := (m.pairC 19 0 31 0 (by decide))
  have Z3987 := (m.pairC 19 0 35 0 (by decide))
  have Z3990 := (m.pairC 19 0 41 0 (by decide))
  have Z3992 := (m.pairC 19 0 47 0 (by decide))
  have Z3993 := (m.pairC 19 0 49 0 (by decide))
  have Z3995 := (m.pairC 19 0 55 0 (by decide))
  have Z3997 := (m.pairC 19 0 61 0 (by decide))
  have Z3998 := (m.pairC 19 0 62 0 (by decide))
  have Z3999 := (m.pairC 21 0 25 0 (by decide))
  have Z4000 := (m.pairC 21 0 26 0 (by decide))
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
  have Z4002 := (m.pairC 21 0 31 0 (by decide))
  have Z4005 := (m.pairC 21 0 35 0 (by decide))
  have Z4008 := (m.pairC 21 0 41 0 (by decide))
  have Z4010 := (m.pairC 21 0 47 0 (by decide))
  have Z4011 := (m.pairC 21 0 49 0 (by decide))
  have Z4012 := (m.pairC 21 0 50 0 (by decide))
  have Z4013 := (m.pairC 21 0 55 0 (by decide))
  have Z4015 := (m.pairC 21 0 61 0 (by decide))
  have Z4017 := (m.pairC 25 0 26 0 (by decide))
  have Z4018 := (m.pairC 25 0 28 0 (by decide))
  have Z4019 := (m.pairC 25 0 31 0 (by decide))
  have Z4022 := (m.pairC 25 0 35 0 (by decide))
  have Z4025 := (m.pairC 25 0 41 0 (by decide))
  have Z4027 := (m.pairC 25 0 47 0 (by decide))
  have Z4028 := (m.pairC 25 0 49 0 (by decide))
  have Z4029 := (m.pairC 25 0 50 0 (by decide))
  have Z4030 := (m.pairC 25 0 55 0 (by decide))
  have Z4032 := (m.pairC 25 0 61 0 (by decide))
  have Z4033 := (m.pairC 25 0 62 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4038 := (m.pairC 26 0 35 0 (by decide))
  have Z4041 := (m.pairC 26 0 41 0 (by decide))
  have Z4042 := (m.pairC 26 0 42 0 (by decide))
  have Z4043 := (m.pairC 26 0 47 0 (by decide))
  have Z4045 := (m.pairC 26 0 50 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4048 := (m.pairC 26 0 61 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4053 := (m.pairC 28 0 35 0 (by decide))
  have Z4056 := (m.pairC 28 0 41 0 (by decide))
  have Z4057 := (m.pairC 28 0 42 0 (by decide))
  have Z4058 := (m.pairC 28 0 47 0 (by decide))
  have Z4059 := (m.pairC 28 0 49 0 (by decide))
  have Z4060 := (m.pairC 28 0 50 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4063 := (m.pairC 28 0 61 0 (by decide))
  have Z4064 := (m.pairC 28 0 62 0 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4070 := (m.pairC 31 0 41 0 (by decide))
  have Z4071 := (m.pairC 31 0 42 0 (by decide))
  have Z4072 := (m.pairC 31 0 47 0 (by decide))
  have Z4073 := (m.pairC 31 0 49 0 (by decide))
  have Z4074 := (m.pairC 31 0 50 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4105 := (m.pairC 35 0 41 0 (by decide))
  have Z4106 := (m.pairC 35 0 42 0 (by decide))
  have Z4107 := (m.pairC 35 0 47 0 (by decide))
  have Z4108 := (m.pairC 35 0 49 0 (by decide))
  have Z4109 := (m.pairC 35 0 50 0 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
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
  intro h28 h56 h58 h60 h64 h120 h122 h125
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := posOk (f:=f) (i:=125) ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mpr h125)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u123 := (R u125 (R u121 Z2935 121) 125)
  have u113 := (R u125 (R u121 Z2939 121) 125)
  have u105 := (R u125 (R u121 Z2940 121) 125)
  have u89 := (R u125 (R u121 Z2941 121) 125)
  have u124 := (R u60 Z3052 60)
  have u61 := (R u125 Z3105 125)
  have u128 := (R u64 Z3264 64)
  have u5 := Z3893
  have u69 := Z3894
  have u3 := (R (R Z3931 u56 56) u120 120)
  have u67 := (R (R Z3932 u56 56) u120 120)
  have u33 := (R (R Z4095 u56 56) u120 120)
  have u97 := (R (R Z4096 u56 56) u120 120)
  have u39 := (R (R Z4124 u56 56) u120 120)
  have u103 := (R (R Z4125 u56 56) u120 120)
  have good : Claims4 f s2449824 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3978,(R u1 Z5 1),(R u1 Z5 1)⟩,Z905,Z1765,Z2758⟩,⟨⟨(R u7 Z343 7),Z4108,(R u7 Z343 7),(R u7 Z343 7)⟩,Z1051,Z2121,(R u125 Z3253 125)⟩,⟨Z525,(R (R Z1312 u28 28) u58 58),(R u37 Z2285 37),Z3515⟩,⟨(R u71 Z742 71),Z1527,(R Z2487 u128 128),Z3756⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4005,(R u65 Z65 65),(R u65 Z65 65)⟩,Z926,Z1852,(R Z2802 u120 120)⟩,⟨⟨(R u65 Z424 65),Z4146,(R u65 Z424 65),(R u65 Z424 65)⟩,Z1120,(R (R Z2168 u105 105) u122 122),Z3326⟩,⟨(R Z571 u28 28),(R Z1363 u28 28),Z2346,Z3570⟩,⟨Z788,Z1553,(R Z2567 u58 58),Z3820⟩⟩,⟨⟨⟨Z161,Z4032,Z161,Z161⟩,Z973,(R u101 Z1892 101),(R u57 Z2928 57)⟩,⟨Z462,(R u71 Z1165 71),(R Z2221 u123 123),Z3386⟩,⟨Z602,Z1428,Z2371,Z3620⟩,⟨(R u1 Z823 1),Z1597,Z2618,Z3868⟩⟩,⟨⟨⟨(R Z294 u69 69),Z4059,(R Z294 u69 69),(R Z294 u69 69)⟩,Z1011,(R u101 Z1941 101),(R u125 (R u121 Z3143 121) 125)⟩,⟨Z487,Z1225,Z2241,Z3445⟩,⟨Z694,Z1503,(R Z2430 u103 103),Z3712⟩,⟨Z880,Z1712,(R u60 Z2661 60),Z3945⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3984,(R u65 Z22 65),(R u65 Z22 65)⟩,Z909,(R (R (R Z1791 u3 3) u33 33) u39 39),Z2771⟩,⟨⟨(R u71 Z365 71),Z4113,(R u71 Z365 71),(R u71 Z365 71)⟩,(R Z1075 u69 69),(R Z2138 u58 58),(R u64 (R u60 Z3271 60) 64)⟩,⟨Z535,Z1331,(R u101 Z2304 101),Z3527⟩,⟨(R u71 Z751 71),Z1533,(R u57 Z2499 57),Z3775⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4012,(R u65 Z69 65),(R u65 Z69 65)⟩,Z944,Z1861,(R (R Z2829 u39 39) u56 56)⟩,⟨⟨Z444,Z4151,Z444,Z444⟩,Z1127,Z2175,Z3331⟩,⟨Z577,Z1367,Z2350,Z3577⟩,⟨Z795,Z1566,(R Z2590 u113 113),Z3833⟩⟩,⟨⟨⟨Z181,Z4038,Z181,Z181⟩,(R Z992 u28 28),(R u37 Z1910 37),(R u60 (R u57 Z3002 57) 60)⟩,⟨Z472,(R u71 Z1174 71),(R u60 Z2226 60),Z3412⟩,⟨(R Z621 u5 5),Z1437,Z2378,Z3647⟩,⟨(R (R Z859 u89 89) u113 113),Z1614,(R (R Z2641 u113 113) u123 123),Z3876⟩⟩,⟨⟨⟨(R u7 Z305 7),Z4064,(R u7 Z305 7),(R u7 Z305 7)⟩,Z1019,Z2048,Z3158⟩,⟨Z496,(R u57 Z1242 57),Z2250,Z3454⟩,⟨Z700,Z1508,Z2457,Z3718⟩,⟨Z884,Z1732,Z2676,Z3953⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z3993,(R u1 Z36 1),(R u1 Z36 1)⟩,Z913,(R (R (R Z1817 u67 67) u97 97) u103 103),Z2784⟩,⟨⟨(R u71 Z369 71),Z4135,(R u71 Z369 71),(R u71 Z369 71)⟩,Z1085,(R Z2143 u58 58),(R u64 (R Z3288 u56 56) 64)⟩,⟨(R Z544 u67 67),(R (R Z1338 u89 89) u122 122),Z2330,Z3536⟩,⟨Z769,Z1539,Z2544,Z3782⟩⟩,⟨⟨⟨Z152,Z4018,Z152,Z152⟩,Z950,Z1867,(R (R Z2853 u103 103) u120 120)⟩,⟨⟨Z452,Z4156,Z452,Z452⟩,(R u7 Z1141 7),Z2191,Z3337⟩,⟨Z588,(R (R Z1390 u89 89) u123 123),Z2359,Z3591⟩,⟨Z800,Z1582,Z2594,Z3854⟩⟩,⟨⟨⟨Z186,Z4045,Z186,Z186⟩,Z997,(R u101 Z1933 101),(R u57 Z3014 57)⟩,⟨Z478,Z1183,(R u60 Z2233 60),Z3427⟩,⟨(R Z650 u69 69),Z1455,Z2383,Z3663⟩,⟨Z869,Z1644,(R (R Z2646 u113 113) u123 123),Z3883⟩⟩,⟨⟨⟨(R u71 Z330 71),Z4072,(R u71 Z330 71),(R u71 Z330 71)⟩,Z1023,(R (R Z2060 u103 103) u120 120),(R u125 Z3192 125)⟩,⟨Z509,(R u57 Z1250 57),Z2256,Z3469⟩,⟨(R u7 Z713 7),Z1512,Z2468,Z3724⟩,⟨Z894,Z1752,(R (R Z2694 u120 120) u124 124),Z3959⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),Z3999,(R u1 Z43 1),(R u1 Z43 1)⟩,Z919,Z1834,Z2797⟩,⟨⟨(R u1 Z392 1),Z4140,(R u1 Z392 1),(R u1 Z392 1)⟩,Z1103,Z2161,Z3320⟩,⟨Z548,Z1355,Z2341,Z3564⟩,⟨Z782,Z1543,(R Z2562 u58 58),Z3787⟩⟩,⟨⟨⟨Z157,Z4027,Z157,Z157⟩,(R Z964 u67 67),(R u37 Z1876 37),(R u57 Z2921 57)⟩,⟨⟨Z456,Z4161,Z456,Z456⟩,Z1151,(R (R Z2217 u105 105) u123 123),Z3353⟩,⟨Z596,Z1421,Z2367,Z3610⟩,⟨Z804,Z1586,Z2607,Z3862⟩⟩,⟨⟨⟨Z261,Z4053,Z261,Z261⟩,Z1002,(R u101 Z1937 101),(R u125 (R u121 Z3136 121) 125)⟩,⟨Z482,Z1210,(R u60 Z2237 60),Z3433⟩,⟨Z673,(R Z1472 u61 61),Z2414,Z3699⟩,⟨Z876,(R Z1655 u128 128),Z2651,Z3940⟩⟩,⟨⟨⟨(R u7 Z339 7),Z4077,(R u7 Z339 7),(R u7 Z339 7)⟩,(R Z1044 u5 5),(R u57 Z2074 57),(R u64 Z3219 64)⟩,⟨(R Z519 u3 3),Z1305,Z2264,Z3503⟩,⟨(R u7 Z725 7),Z1517,Z2483,Z3746⟩,⟨Z901,Z1758,(R u37 Z2716 37),Z3968⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3980,(R u1 Z6 1),(R u1 Z6 1)⟩,Z906,Z1773,Z2760⟩,⟨⟨(R u7 Z344 7),Z4109,(R u7 Z344 7),(R u7 Z344 7)⟩,Z1056,Z2126,(R (R Z3262 u123 123) u128 128)⟩,⟨Z526,(R Z1313 u58 58),(R u37 Z2291 37),Z3519⟩,⟨(R u71 Z745 71),Z1528,(R u57 Z2490 57),Z3759⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4008,(R u65 Z66 65),(R u65 Z66 65)⟩,Z928,Z1856,(R Z2803 u120 120)⟩,⟨⟨(R (R Z436 u89 89) u105 105),Z4147,(R (R Z436 u89 89) u105 105),(R (R Z436 u89 89) u105 105)⟩,Z1123,(R Z2169 u122 122),Z3327⟩,⟨(R Z572 u28 28),(R Z1364 u28 28),Z2347,Z3572⟩,⟨Z790,Z1554,Z2580,Z3823⟩⟩,⟨⟨⟨(R Z163 u3 3),Z4033,(R Z163 u3 3),(R Z163 u3 3)⟩,Z976,(R u101 Z1901 101),(R (R (R u57 Z2929 57) u58 58) u61 61)⟩,⟨Z467,(R u71 Z1167 71),(R (R Z2222 u105 105) u123 123),Z3388⟩,⟨Z605,Z1431,Z2372,Z3641⟩,⟨(R u65 Z840 65),Z1598,Z2619,Z3873⟩⟩,⟨⟨⟨(R Z295 u69 69),Z4060,(R Z295 u69 69),(R Z295 u69 69)⟩,Z1015,Z1957,(R u125 (R u121 Z3144 121) 125)⟩,⟨Z488,(R Z1231 u120 120),(R u60 Z2242 60),Z3446⟩,⟨Z697,Z1505,(R Z2434 u103 103),Z3713⟩,⟨Z881,Z1726,(R u60 Z2662 60),Z3948⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3987,(R u65 Z31 65),(R u65 Z31 65)⟩,Z910,Z1799,Z2772⟩,⟨⟨(R u71 Z366 71),Z4132,(R u71 Z366 71),(R u71 Z366 71)⟩,Z1076,(R Z2140 u58 58),(R u64 (R u60 Z3276 60) 64)⟩,⟨Z538,(R Z1335 u89 89),(R u125 (R u101 Z2310 101) 125),Z3528⟩,⟨Z754,Z1534,(R u57 Z2503 57),Z3776⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z4013 u56 56) u120 120),(R u65 Z70 65),(R u65 Z70 65)⟩,Z945,Z1863,(R (R Z2830 u39 39) u56 56)⟩,⟨⟨Z447,Z4152,Z447,Z447⟩,Z1129,Z2177,Z3333⟩,⟨Z579,Z1384,Z2353,Z3578⟩,⟨Z796,Z1577,(R (R Z2591 u113 113) u122 122),Z3835⟩⟩,⟨⟨⟨Z183,Z4041,Z183,Z183⟩,(R Z994 u28 28),(R u37 Z1911 37),(R u60 (R u57 Z3003 57) 60)⟩,⟨Z473,(R u71 Z1175 71),Z2227,Z3422⟩,⟨(R Z625 u5 5),(R Z1444 u124 124),Z2380,Z3651⟩,⟨Z864,(R Z1627 u28 28),(R (R Z2642 u113 113) u123 123),Z3877⟩⟩,⟨⟨⟨(R (R u7 (R (R Z317 u3 3) u5 5) 7) u39 39),Z4067,(R (R u7 (R (R Z317 u3 3) u5 5) 7) u39 39),(R (R u7 (R (R Z317 u3 3) u5 5) 7) u39 39)⟩,Z1020,Z2052,(R u64 Z3172 64)⟩,⟨Z499,(R u57 Z1244 57),Z2251,Z3455⟩,⟨Z701,Z1509,Z2462,Z3719⟩,⟨Z889,(R Z1737 u33 33),Z2677,Z3954⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),(R (R Z3995 u56 56) u120 120),(R u1 Z37 1),(R u1 Z37 1)⟩,Z915,Z1818,Z2786⟩,⟨⟨(R u71 Z370 71),(R (R Z4136 u56 56) u120 120),(R u71 Z370 71),(R u71 Z370 71)⟩,Z1097,Z2154,Z3317⟩,⟨(R Z545 u67 67),(R (R Z1339 u89 89) u122 122),Z2335,Z3546⟩,⟨Z771,Z1540,Z2547,Z3783⟩⟩,⟨⟨⟨Z153,Z4019,Z153,Z153⟩,Z952,Z1869,(R (R Z2855 u103 103) u120 120)⟩,⟨⟨Z453,Z4157,Z453,Z453⟩,(R u7 Z1146 7),Z2193,Z3339⟩,⟨Z593,(R (R Z1391 u89 89) u123 123),Z2361,Z3593⟩,⟨Z801,Z1583,Z2598,Z3858⟩⟩,⟨⟨⟨Z187,(R (R Z4046 u56 56) u120 120),Z187,Z187⟩,Z998,(R u101 Z1934 101),(R u57 Z3015 57)⟩,⟨Z479,Z1194,Z2234,Z3428⟩,⟨(R Z651 u69 69),Z1461,(R Z2404 u39 39),Z3665⟩,⟨Z871,Z1646,Z2647,Z3887⟩⟩,⟨⟨⟨(R (R u71 (R (R Z333 u67 67) u69 69) 71) u103 103),Z4073,(R (R u71 (R (R Z333 u67 67) u69 69) 71) u103 103),(R (R u71 (R (R Z333 u67 67) u69 69) 71) u103 103)⟩,Z1025,(R (R Z2061 u103 103) u120 120),(R u125 Z3194 125)⟩,⟨Z512,(R u57 Z1251 57),Z2258,Z3475⟩,⟨(R u7 Z714 7),Z1513,Z2472,Z3725⟩,⟨Z895,Z1753,(R (R Z2698 u120 120) u124 124),Z3962⟩⟩⟩,⟨⟨⟨⟨Z61,Z4000,Z61,Z61⟩,Z921,Z1842,Z2798⟩,⟨⟨Z410,Z4142,Z410,Z410⟩,Z1105,(R (R Z2164 u105 105) u122 122),Z3321⟩,⟨Z555,Z1358,Z2342,Z3566⟩,⟨Z783,Z1544,(R Z2563 u58 58),Z3789⟩⟩,⟨⟨⟨Z158,Z4028,Z158,Z158⟩,(R Z966 u67 67),(R u37 Z1885 37),(R u57 Z2922 57)⟩,⟨⟨Z458,(R (R Z4163 u56 56) u120 120),Z458,Z458⟩,(R u71 Z1158 71),(R Z2218 u105 105),Z3382⟩,⟨Z597,Z1423,Z2368,Z3613⟩,⟨Z808,Z1588,Z2610,Z3863⟩⟩,⟨⟨⟨Z264,Z4056,Z264,Z264⟩,Z1003,(R u101 Z1938 101),(R u125 (R u121 Z3137 121) 125)⟩,⟨Z483,Z1213,Z2238,Z3437⟩,⟨Z675,(R Z1494 u89 89),Z2415,Z3707⟩,⟨Z877,(R Z1656 u128 128),(R u60 Z2655 60),Z3941⟩⟩,⟨⟨⟨(R u7 Z340 7),Z4105,(R u7 Z340 7),(R u7 Z340 7)⟩,(R Z1046 u5 5),(R Z2086 u33 33),Z3231⟩,⟨Z520,(R Z1309 u28 28),Z2267,Z3505⟩,⟨(R u71 Z733 71),Z1518,(R Z2484 u128 128),Z3753⟩,⟨Z902,(R Z1760 u97 97),(R u37 Z2719 37),Z3973⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u3 3) u5 5) u33 33),Z3981,(R (R (R (R u1 Z18 1) u3 3) u5 5) u33 33),(R (R (R (R u1 Z18 1) u3 3) u5 5) u33 33)⟩,Z907,(R (R (R Z1787 u3 3) u33 33) u39 39),Z2762⟩,⟨⟨(R u71 Z361 71),(R (R Z4110 u56 56) u120 120),(R u71 Z361 71),(R u71 Z361 71)⟩,Z1062,Z2128,(R u64 (R u60 Z3265 60) 64)⟩,⟨Z529,(R (R Z1314 u28 28) u58 58),(R u37 Z2294 37),Z3522⟩,⟨(R u71 Z746 71),Z1529,(R u57 Z2493 57),Z3763⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4010,(R u65 Z67 65),(R u65 Z67 65)⟩,(R Z938 u3 3),Z1857,(R Z2805 u120 120)⟩,⟨⟨Z440,Z4148,Z440,Z440⟩,Z1124,Z2170,Z3328⟩,⟨Z573,(R Z1365 u28 28),Z2348,Z3574⟩,⟨Z791,Z1564,(R (R Z2588 u113 113) u122 122),Z3824⟩⟩,⟨⟨⟨(R Z164 u3 3),Z4034,(R Z164 u3 3),(R Z164 u3 3)⟩,Z980,(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u103 103),(R u60 (R u57 Z3000 57) 60)⟩,⟨Z469,(R u71 Z1171 71),Z2223,Z3390⟩,⟨Z609,Z1432,Z2374,Z3644⟩,⟨(R u65 Z843 65),Z1605,Z2627,Z3874⟩⟩,⟨⟨⟨(R Z296 u69 69),(R (R Z4061 u56 56) u120 120),(R Z296 u69 69),(R Z296 u69 69)⟩,Z1017,Z2011,(R u125 (R u121 Z3149 121) 125)⟩,⟨Z491,(R Z1232 u120 120),(R u60 Z2243 60),Z3451⟩,⟨Z698,Z1506,Z2435,Z3715⟩,⟨Z882,Z1727,Z2663,Z3951⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u67 67) u69 69) u97 97),Z3990,(R (R (R (R u65 Z34 65) u67 67) u69 69) u97 97),(R (R (R (R u65 Z34 65) u67 67) u69 69) u97 97)⟩,Z911,(R (R (R Z1813 u67 67) u97 97) u103 103),Z2773⟩,⟨⟨(R u71 Z367 71),Z4133,(R u71 Z367 71),(R u71 Z367 71)⟩,Z1080,(R Z2141 u58 58),(R u64 (R u60 Z3277 60) 64)⟩,⟨(R Z540 u67 67),(R (R Z1336 u89 89) u122 122),(R u101 Z2317 101),Z3530⟩,⟨Z758,Z1537,(R Z2511 u33 33),Z3778⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4015,(R u65 Z71 65),(R u65 Z71 65)⟩,Z947,Z1865,Z2843⟩,⟨⟨Z450,Z4153,Z450,Z450⟩,(R u7 Z1137 7),Z2179,Z3335⟩,⟨Z583,(R Z1388 u89 89),Z2356,Z3579⟩,⟨Z797,Z1580,(R (R Z2592 u113 113) u122 122),Z3837⟩⟩,⟨⟨⟨Z184,Z4042,Z184,Z184⟩,(R Z995 u28 28),(R u37 Z1913 37),(R u57 Z3012 57)⟩,⟨Z476,Z1177,(R u60 Z2231 60),Z3424⟩,⟨Z628,(R Z1445 u124 124),Z2381,Z3658⟩,⟨Z865,Z1634,(R (R Z2644 u113 113) u123 123),Z3880⟩⟩,⟨⟨⟨(R u71 Z320 71),Z4070,(R u71 Z320 71),(R u71 Z320 71)⟩,Z1021,Z2055,Z3178⟩,⟨Z500,(R u57 Z1245 57),Z2253,Z3456⟩,⟨Z702,Z1510,Z2463,Z3721⟩,⟨Z891,Z1749,Z2683,(R (R Z3956 u56 56) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3997,(R u1 Z38 1),(R u1 Z38 1)⟩,Z916,Z1828,Z2788⟩,⟨⟨Z386,Z4138,Z386,Z386⟩,Z1099,Z2156,Z3318⟩,⟨Z546,(R Z1340 u122 122),Z2336,Z3550⟩,⟨Z776,Z1541,Z2553,Z3784⟩⟩,⟨⟨⟨Z154,Z4022,Z154,Z154⟩,Z958,Z1870,(R (R Z2856 u103 103) u120 120)⟩,⟨⟨Z454,(R (R Z4158 u56 56) u120 120),Z454,Z454⟩,(R u7 Z1148 7),Z2194,Z3341⟩,⟨Z594,(R Z1392 u123 123),Z2362,Z3596⟩,⟨Z802,Z1584,Z2601,Z3859⟩⟩,⟨⟨⟨(R Z189 u67 67),Z4048,(R Z189 u67 67),(R Z189 u67 67)⟩,Z999,(R u101 Z1935 101),(R u60 (R (R Z3076 u28 28) u58 58) 60)⟩,⟨Z480,(R Z1206 u56 56),(R u60 Z2235 60),Z3430⟩,⟨Z652,(R Z1469 u61 61),Z2409,Z3666⟩,⟨Z873,Z1653,(R u60 Z2649 60),Z3892⟩⟩,⟨⟨⟨Z334,Z4074,Z334,Z334⟩,Z1028,(R u57 Z2067 57),(R (R Z3210 u122 122) u128 128)⟩,⟨(R Z514 u3 3),(R u57 Z1253 57),Z2260,Z3488⟩,⟨(R u7 Z716 7),Z1514,Z2476,Z3733⟩,⟨Z897,Z1754,(R (R Z2699 u120 120) u124 124),Z3964⟩⟩⟩,⟨⟨⟨⟨(R u65 Z63 65),Z4001,(R u65 Z63 65),(R u65 Z63 65)⟩,Z922,Z1843,Z2799⟩,⟨⟨(R u65 Z415 65),(R (R Z4143 u56 56) u120 120),(R u65 Z415 65),(R u65 Z415 65)⟩,Z1113,(R (R Z2166 u105 105) u122 122),Z3322⟩,⟨(R Z569 u28 28),Z1361,Z2344,Z3568⟩,⟨Z785,Z1545,(R Z2565 u58 58),Z3792⟩⟩,⟨⟨⟨Z159,Z4029,Z159,Z159⟩,(R Z969 u67 67),(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u39 39),(R u57 Z2926 57)⟩,⟨⟨Z459,(R (R Z4164 u56 56) u120 120),Z459,Z459⟩,(R u71 Z1161 71),(R (R Z2219 u105 105) u123 123),Z3384⟩,⟨Z598,Z1425,Z2369,Z3614⟩,⟨Z811,Z1589,Z2615,Z3864⟩⟩,⟨⟨⟨Z287,Z4057,Z287,Z287⟩,Z1006,(R u101 Z1939 101),(R u125 (R u121 Z3138 121) 125)⟩,⟨Z485,Z1219,(R u60 Z2239 60),Z3439⟩,⟨Z678,Z1500,Z2418,Z3708⟩,⟨Z878,(R Z1657 u128 128),(R u60 Z2656 60),Z3942⟩⟩,⟨⟨⟨(R u7 Z341 7),Z4106,(R u7 Z341 7),(R u7 Z341 7)⟩,(R Z1049 u5 5),Z2117,(R Z3237 u61 61)⟩,⟨Z522,(R (R Z1310 u28 28) u58 58),(R Z2273 u124 124),Z3506⟩,⟨(R u71 Z736 71),Z1519,(R Z2485 u128 128),Z3754⟩,⟨Z903,(R Z1761 u97 97),(R u125 (R u101 Z2740 101) 125),Z3975⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z3983,(R u65 Z21 65),(R u65 Z21 65)⟩,Z908,(R (R (R Z1788 u3 3) u33 33) u39 39),Z2770⟩,⟨⟨(R u71 Z364 71),Z4112,(R u71 Z364 71),(R u71 Z364 71)⟩,(R Z1073 u69 69),Z2135,(R u64 (R u60 Z3270 60) 64)⟩,⟨Z531,Z1326,(R Z2299 u61 61),Z3524⟩,⟨(R u71 Z748 71),Z1530,(R u57 Z2497 57),Z3769⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4011,(R u65 Z68 65),(R u65 Z68 65)⟩,(R Z940 u3 3),Z1860,Z2806⟩,⟨⟨Z441,(R (R Z4149 u56 56) u120 120),Z441,Z441⟩,Z1126,Z2174,Z3330⟩,⟨Z576,(R Z1366 u28 28),Z2349,Z3575⟩,⟨Z794,Z1565,(R (R Z2589 u113 113) u122 122),Z3830⟩⟩,⟨⟨⟨Z179,Z4035,Z179,Z179⟩,Z986,Z1905,(R u60 (R u57 Z3001 57) 60)⟩,⟨Z470,(R u71 Z1172 71),Z2224,Z3401⟩,⟨(R Z620 u5 5),Z1434,Z2375,Z3645⟩,⟨(R u65 Z849 65),Z1606,Z2639,Z3875⟩⟩,⟨⟨⟨(R u7 Z304 7),Z4063,(R u7 Z304 7),(R u7 Z304 7)⟩,Z1018,Z2029,(R u125 (R u121 Z3150 121) 125)⟩,⟨Z493,(R u57 Z1239 57),Z2245,Z3452⟩,⟨Z699,Z1507,Z2439,Z3716⟩,⟨Z883,Z1729,(R u60 Z2667 60),Z3952⟩⟩⟩,⟨⟨⟨⟨Z35,Z3992,Z35,Z35⟩,Z912,(R (R (R Z1814 u67 67) u97 97) u103 103),(R Z2774 u56 56)⟩,⟨⟨(R u71 Z368 71),Z4134,(R u71 Z368 71),(R u71 Z368 71)⟩,Z1083,(R Z2142 u58 58),(R u64 (R u60 Z3283 60) 64)⟩,⟨(R Z541 u67 67),(R (R Z1337 u89 89) u122 122),Z2329,Z3531⟩,⟨Z759,Z1538,Z2541,Z3780⟩⟩,⟨⟨⟨Z141,Z4017,Z141,Z141⟩,Z948,Z1866,Z2850⟩,⟨⟨Z451,(R (R Z4154 u56 56) u120 120),Z451,Z451⟩,(R u7 Z1139 7),Z2183,Z3336⟩,⟨Z585,(R (R Z1389 u89 89) u123 123),Z2358,Z3589⟩,⟨Z798,Z1581,(R Z2593 u122 122),Z3841⟩⟩,⟨⟨⟨Z185,Z4043,Z185,Z185⟩,(R Z996 u28 28),(R u101 Z1932 101),(R u57 Z3013 57)⟩,⟨Z477,Z1182,Z2232,Z3425⟩,⟨Z632,Z1447,Z2382,Z3661⟩,⟨Z868,Z1635,(R Z2645 u123 123),Z3881⟩⟩,⟨⟨⟨(R u71 Z321 71),Z4071,(R u71 Z321 71),(R u71 Z321 71)⟩,Z1022,(R (R Z2058 u103 103) u120 120),(R (R Z3183 u58 58) u61 61)⟩,⟨Z503,(R u57 Z1248 57),Z2254,Z3458⟩,⟨Z704,Z1511,Z2465,Z3722⟩,⟨Z892,Z1750,Z2689,Z3958⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z3998,(R u1 Z39 1),(R u1 Z39 1)⟩,Z917,Z1833,Z2796⟩,⟨⟨Z387,Z4139,Z387,Z387⟩,Z1102,Z2158,Z3319⟩,⟨Z547,Z1341,Z2340,Z3563⟩,⟨Z777,Z1542,Z2560,Z3786⟩⟩,⟨⟨⟨Z155,Z4025,Z155,Z155⟩,Z961,(R u37 Z1875 37),(R u57 Z2920 57)⟩,⟨⟨Z455,Z4160,Z455,Z455⟩,(R u7 Z1149 7),Z2195,Z3351⟩,⟨Z595,(R (R Z1393 u89 89) u123 123),Z2366,Z3608⟩,⟨Z803,Z1585,Z2604,Z3861⟩⟩,⟨⟨⟨(R Z190 u67 67),Z4050,(R Z190 u67 67),(R Z190 u67 67)⟩,Z1000,(R u101 Z1936 101),(R u125 (R u121 Z3132 121) 125)⟩,⟨Z481,Z1209,Z2236,Z3432⟩,⟨Z662,(R Z1470 u61 61),Z2411,Z3670⟩,⟨Z875,(R Z1654 u128 128),Z2650,Z3939⟩⟩,⟨⟨⟨(R u7 Z335 7),(R (R Z4075 u56 56) u120 120),(R u7 Z335 7),(R u7 Z335 7)⟩,Z1032,(R u57 Z2070 57),Z3211⟩,⟨(R Z515 u3 3),Z1288,Z2262,Z3500⟩,⟨(R u7 Z722 7),Z1516,(R Z2482 u128 128),Z3742⟩,⟨Z899,Z1755,(R u37 Z2710 37),Z3965⟩⟩⟩,⟨⟨⟨⟨(R u65 Z64 65),Z4002,(R u65 Z64 65),(R u65 Z64 65)⟩,Z924,Z1844,(R Z2801 u120 120)⟩,⟨⟨(R u65 Z418 65),Z4145,(R u65 Z418 65),(R u65 Z418 65)⟩,Z1115,(R (R Z2167 u105 105) u122 122),Z3324⟩,⟨(R Z570 u28 28),(R Z1362 u28 28),Z2345,Z3569⟩,⟨Z787,Z1551,(R Z2566 u58 58),Z3810⟩⟩,⟨⟨⟨Z160,(R (R Z4030 u56 56) u120 120),Z160,Z160⟩,Z970,(R u101 Z1891 101),(R u57 Z2927 57)⟩,⟨⟨Z460,Z4167,Z460,Z460⟩,(R u71 Z1163 71),(R (R Z2220 u105 105) u123 123),Z3385⟩,⟨Z599,Z1426,Z2370,Z3615⟩,⟨(R u1 Z814 1),Z1590,Z2616,Z3866⟩⟩,⟨⟨⟨Z289,Z4058,Z289,Z289⟩,Z1008,(R u101 Z1940 101),(R u125 (R u121 Z3142 121) 125)⟩,⟨Z486,Z1222,(R u60 Z2240 60),Z3443⟩,⟨Z684,Z1501,Z2427,Z3710⟩,⟨Z879,(R Z1658 u128 128),Z2657,Z3943⟩⟩,⟨⟨⟨(R u7 Z342 7),Z4107,(R u7 Z342 7),(R u7 Z342 7)⟩,Z1050,Z2119,(R u125 Z3251 125)⟩,⟨Z523,(R (R Z1311 u28 28) u58 58),(R u37 Z2278 37),Z3512⟩,⟨(R u71 Z739 71),Z1520,(R Z2486 u128 128),Z3755⟩,⟨Z904,(R Z1763 u97 97),Z2753,(R (R Z3976 u56 56) u120 120)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2449824 ok2449824)
