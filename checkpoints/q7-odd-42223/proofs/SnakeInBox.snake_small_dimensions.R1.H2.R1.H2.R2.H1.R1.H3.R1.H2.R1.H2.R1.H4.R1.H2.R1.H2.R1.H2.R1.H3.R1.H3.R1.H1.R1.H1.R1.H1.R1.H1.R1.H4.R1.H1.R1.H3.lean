import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H1_R1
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
private def s2442906 : Store4 := (node (node (node (node (node (lf 9518817198302440767492) (lf 96218878664867) (lf 15101272265) (lf 3350935)) (node (lf 1433735) (lf 3557187621) (lf 15839568036) (lf 3441023)) (node (lf 10604478619) (lf 69823216672815) (lf 139104396091565) (lf 136349911810076)) (node (lf 11476983971) (lf 6241787981) (lf 2072812) (lf 13893058618))) (node (node (lf 11074183301) (lf 130303739125925) (lf 68725987057693) (lf 3244369)) (node (lf 11879587985) (lf 105015642742935) (lf 130857387475110) (lf 1105987)) (node (lf 990879889489084564) (lf 140200551866527) (lf 132507192090855) (lf 136350717116456)) (node (lf 99517413499043) (lf 778319) (lf 3187075) (lf 13422420040))) (node (node (lf 79791760605864921497911300) (lf 12819226795) (lf 53332690001951) (lf 3195235)) (node (lf 10268876933) (lf 12416622761) (lf 6778593321) (lf 16912539772)) (node (lf 14966579351) (lf 13758963909) (lf 132507191877809) (lf 138550008840236)) (node (lf 8412526040113757855876) (lf 132506252353741) (lf 3293455) (lf 16107823216))) (node (node (lf 95118293082253) (lf 11879686289) (lf 123709890896033) (lf 3506547)) (node (lf 100066162565254) (lf 12550750362) (lf 68726792478821) (lf 138548666662936)) (node (lf 88521223381137) (lf 99135164195684672269221896) (lf 16711876792) (lf 102266795671606)) (node (lf 6715398561535624495238) (lf 120960776175764) (lf 3391797) (lf 138553498501216)))) (node (node (node (lf 10872733828) (lf 129205167038635) (lf 14564270233) (lf 3211591)) (node (lf 1187857) (lf 12349513892) (lf 129757741613220) (lf 10469212167)) (node (lf 2214830101) (lf 12819325111) (lf 130307497500845) (lf 98967321215016)) (node (lf 55528894275619) (lf 14027432133) (lf 2089087) (lf 126456320278586))) (node (node (lf 73735) (lf 1062946280693907596) (lf 15101304989) (lf 3473751)) (node (lf 3422724115) (lf 101167352037526) (lf 6913040425) (lf 1695879)) (node (lf 4228128799) (lf 12416589985) (lf 132507192058031) (lf 100067101294636)) (node (lf 95119098552453) (lf 1827023) (lf 3285391) (lf 125357748158536))) (node (node (lf 110512261111941) (lf 16040583343) (lf 139653010940110) (lf 3359079)) (node (lf 12147990677) (lf 136901614280857) (lf 8120770601) (lf 94568200896536)) (node (lf 18144022470681) (lf 125907571875973) (lf 1085498367919390896) (lf 12080144436)) (node (lf 56628540153895) (lf 132505178546321) (lf 3375385) (lf 16913129596))) (node (node (lf 112711552966797) (lf 16174686377) (lf 1013431976714698912) (lf 3424633)) (node (lf 10330573015638421454856) (lf 3959791645) (lf 68726792429645) (lf 98966515908636)) (node (lf 15100813469) (lf 972888033719779464) (lf 8523849851) (lf 13893025846)) (node (lf 1384489) (lf 12617996333166656798742) (lf 3424567) (lf 138553766936676)))) (node (node (node (lf 4630585349) (lf 1053937981860438178) (lf 1117015867454455960) (lf 3457353)) (node (lf 5436088337) (lf 1499191) (lf 61029808365639) (lf 11543085063)) (node (lf 121506840682651) (lf 12819292335) (lf 9298226494919463764140) (lf 109962437656616)) (node (lf 55528894308389) (lf 15906480325) (lf 1720444884831944766) (lf 139650460008506))) (node (node (lf 1122439) (lf 4228243495) (lf 14832738461) (lf 3195229)) (node (lf 29138736029715) (lf 101717107974313) (lf 8121016393) (lf 15301640199)) (node (lf 10805829787) (lf 12752126112) (lf 140203773452463) (lf 11543371820)) (node (lf 125905424130181) (lf 62128917192781) (lf 3449251) (lf 138551887888456))) (node (node (lf 110512261243017) (lf 11879702701) (lf 53332690051105) (lf 3285391)) (node (lf 30238247673875) (lf 9150418326558640242840) (lf 7449960547) (lf 10201096216)) (node (lf 53328528777233) (lf 1026932878649892996) (lf 1007715) (lf 12080300084)) (node (lf 96218610196643) (lf 8855378520966094717072) (lf 3522841) (lf 15435874390))) (node (node (lf 647185) (lf 3691421747) (lf 7181475939) (lf 3539321)) (node (lf 6789122479188201341064) (lf 8389042221) (lf 132507057873069) (lf 109961632350236)) (node (lf 8264866511433774596240) (lf 745551) (lf 8523833451) (lf 126456051843126)) (node (lf 6789194545579406164104) (lf 66526963769431) (lf 3522875) (lf 138553901154406)))) (node (node (node (lf 10000343173) (lf 97318390292645) (lf 68725987057755) (lf 3260747)) (node (lf 11879456909) (lf 1396149973036711974) (lf 15973802182) (lf 12214255623)) (node (lf 121506840682637) (lf 17114325151) (lf 69826572574823) (lf 123156577386536)) (node (lf 88253503491431971867082756) (lf 15906480269) (lf 17114710206) (lf 15435874371))) (node (node (lf 1122313) (lf 11879702695) (lf 1826911) (lf 3440993)) (node (lf 10182836931262867980292) (lf 16711622839) (lf 7584129097) (lf 16107044871)) (node (lf 10671579287) (lf 581699) (lf 9372022478413690945710) (lf 125355869110316)) (node (lf 125906229436549) (lf 62128917192721) (lf 3162383) (lf 15302516836))) (node (node (lf 7379454317793767399558) (lf 16174686383) (lf 12986944728738332016672) (lf 3482023)) (node (lf 47832446984211) (lf 105015911211163) (lf 16040943787) (lf 125354526933016)) (node (lf 88521357631641) (lf 113263121064070) (lf 2039929) (lf 131953475846196)) (node (lf 127005338443943) (lf 1810581) (lf 3309863) (lf 125359358771296))) (node (node (lf 1187975) (lf 3959873587) (lf 6778806309) (lf 3391869)) (node (lf 7969822190145161576584) (lf 1564735) (lf 139104396091621) (lf 123155772080156)) (node (lf 6644097059) (lf 1925325) (lf 8389615709) (lf 139650191573046)) (node (lf 828759099802173576) (lf 66526426882073) (lf 3277117) (lf 139654083887216))))) (node (node (node (node (lf 1106053) (lf 102816082665643) (lf 16711950553) (lf 3547567)) (node (lf 1433759) (lf 1387137825643986964) (lf 129757741613220) (lf 3506559)) (node (lf 12483543195) (lf 69823216672799) (lf 132507057627309) (lf 138548935098396)) (node (lf 93469629776035) (lf 7315529805) (lf 2072796) (lf 12482953274))) (node (node (lf 13221798021) (lf 792728653582860428) (lf 12839492372788972978204) (lf 3342673)) (node (lf 14027071633) (lf 855785096552431766) (lf 7584145509) (lf 13422878792)) (node (lf 990879889489084556) (lf 9371806279240076607646) (lf 140203907735787) (lf 138549740404776)) (node (lf 125905692565667) (lf 909391) (lf 3195139) (lf 13893173320))) (node (node (lf 84122371432581) (lf 16040452267) (lf 69825498701855) (lf 3342691)) (node (lf 12147957909) (lf 12416622745) (lf 8121098313) (lf 17046757502)) (node (lf 14966841503) (lf 125907840344261) (lf 132507057660081) (lf 139649520484396)) (node (lf 1368103) (lf 132505178579089) (lf 3326223) (lf 16643981391))) (node (node (lf 112710479126669) (lf 16174686381) (lf 1013431976714764496) (lf 3252619)) (node (lf 1253401) (lf 3959857197) (lf 68727060930661) (lf 139648178307096)) (node (lf 10805813401) (lf 114912455598217) (lf 16711876792) (lf 12214362166)) (node (lf 8486285992611741450374) (lf 1540282755513507910) (lf 3506485) (lf 126459138850916)))) (node (node (node (lf 1089541) (lf 102816082649251) (lf 16711884953) (lf 3227975)) (node (lf 2214731785) (lf 12349513876) (lf 1892455) (lf 10470088732)) (node (lf 6241361941) (lf 12819325103) (lf 139104127393965) (lf 100066832859176)) (node (lf 29140078370853) (lf 14832771277) (lf 69827243663423) (lf 131953878499386))) (node (node (lf 188423) (lf 1062944631225090188) (lf 139103322218701) (lf 3490135)) (node (lf 10109040946669330530323) (lf 855785096552431766) (lf 8121098343) (lf 704519)) (node (lf 6375612447) (lf 104465954111648) (lf 140203907735727) (lf 102266124582956)) (node (lf 125905692598437) (lf 1958095) (lf 3326211) (lf 126457259802696))) (node (node (lf 92919001391241) (lf 8781505959783715651750) (lf 123160269275294) (lf 3457383)) (node (lf 12147925125) (lf 12416524441) (lf 13282160192310947151912) (lf 98966247473176)) (node (lf 53328528793625) (lf 15369609413) (lf 1085498367919390896) (lf 109963242962996)) (node (lf 56628540137507) (lf 132506252353681) (lf 3408153) (lf 17046683727))) (node (node (lf 918820095555379332) (lf 132503030800529) (lf 1013431976446263456) (lf 3449251)) (node (lf 10330573015638421438472) (lf 8389091373) (lf 68726792429613) (lf 100066027552796)) (node (lf 10805780625) (lf 972891882211819656) (lf 8389615723) (lf 12214517814)) (node (lf 3288670247) (lf 1540282755446259734) (lf 3473719) (lf 139653278580836)))) (node (node (node (lf 2483200005) (lf 1053944579064422562) (lf 8255168603) (lf 3162443)) (node (lf 5436219409) (lf 34638307680295) (lf 61029808365607) (lf 11543830572)) (node (lf 86322065875085) (lf 12819292319) (lf 9298240007367613317292) (lf 11274936360)) (node (lf 29140078338053) (lf 13758931085) (lf 1720444884026638398) (lf 647235))) (node (node (lf 1237127) (lf 7449468967) (lf 16980353181) (lf 3318163)) (node (lf 15944596496389) (lf 136901614297269) (lf 8121016361) (lf 15301927012)) (node (lf 10805829783) (lf 104465954111648) (lf 9372026984762366017742) (lf 13892943916)) (node (lf 99517413499013) (lf 53331750395921) (lf 3547567) (lf 139651399532616))) (node (node (lf 6198790635083801870468) (lf 132503030849709) (lf 53332689952801) (lf 3309935)) (node (lf 30238650343447) (lf 1531963) (lf 8255299691) (lf 109961363914776)) (node (lf 53328528744465) (lf 1630279) (lf 1007667) (lf 123157382692916)) (node (lf 100616656707747) (lf 1810649) (lf 3178785) (lf 16107044950))) (node (node (lf 647199) (lf 3959857203) (lf 6778806307) (lf 3187075)) (node (lf 7969714099905612644488) (lf 8389042205) (lf 139104127639781) (lf 10469629980)) (node (lf 2617548835) (lf 876623) (lf 8523833435) (lf 131953610063926)) (node (lf 828759099802173604) (lf 53332287348761) (lf 3178813) (lf 139653412798566)))) (node (node (node (lf 11074084997) (lf 97318390292621) (lf 53332555816989) (lf 3293515)) (node (lf 14026940557) (lf 1396149973036711958) (lf 15973802150) (lf 12214919222)) (node (lf 121506572181645) (lf 105015911309487) (lf 69826572574767) (lf 125355600674856)) (node (lf 95119098552483) (lf 8707854109071898083468) (lf 17114579134) (lf 16107044931))) (node (node (lf 22541666164741) (lf 12819243183) (lf 53332690034775) (lf 3490145)) (node (lf 86321931657349) (lf 101717107875993) (lf 7584129065) (lf 16107233392)) (node (lf 12819095707) (lf 811075) (lf 1974385) (lf 126455380754476)) (node (lf 8412526040113757855906) (lf 101553901283135817486237712) (lf 3211535) (lf 15435874383))) (node (node (lf 1155085) (lf 11879686313) (lf 12986944727638820388896) (lf 3359091)) (node (lf 47832447049751) (lf 12752216234) (lf 130857723322538) (lf 126454038577176)) (node (lf 10805829789) (lf 126457663250566) (lf 25233924184) (lf 136351522422836)) (node (lf 127005875314855) (lf 1613973) (lf 3522857) (lf 126458870415456))) (node (node (lf 1302673) (lf 3691405347) (lf 7315693605) (lf 3416479)) (node (lf 7969822190145161560200) (lf 34638576148527) (lf 132507057823949) (lf 125354795368476)) (node (lf 87650737709102135901454371) (lf 1925327) (lf 8389501021) (lf 12482797626)) (node (lf 828759099802157192) (lf 53332287234073) (lf 3244351) (lf 138555109113976))))) (node (node (node (node (lf 1335429) (lf 129204361732267) (lf 15101272217) (lf 3227973)) (node (lf 1695903) (lf 101716973625493) (lf 15369535652) (lf 3539327)) (node (lf 1286173) (lf 11732412989545260630046) (lf 139104127590605) (lf 139648446742556)) (node (lf 1351717) (lf 6241755205) (lf 16980476124) (lf 123157785346106))) (node (node (lf 7231862348606289805445) (lf 1062946280693907620) (lf 15101305037) (lf 3359063)) (node (lf 14027202705) (lf 104465954168998) (lf 8121016421) (lf 647175)) (node (lf 990878240020267148) (lf 12819308721) (lf 132507192090799) (lf 139649252048936)) (node (lf 125906229436579) (lf 1712335) (lf 3227907) (lf 13422477384))) (node (node (lf 92919001325701) (lf 12819226791) (lf 105785658228184424664121374) (lf 3375461)) (node (lf 99516339626117) (lf 16711622837) (lf 8121098281) (lf 85772107743256)) (node (lf 8191210140627843104918) (lf 15369576645) (lf 132507124990160) (lf 100067638165556)) (node (lf 30239321546787) (lf 132506252353737) (lf 3358995) (lf 16644694136))) (node (node (lf 95118293049477) (lf 132503030833297) (lf 8302034753247350751392) (lf 3375481)) (node (lf 10330573015638421454868) (lf 3959857181) (lf 68727060930637) (lf 92369446043676)) (node (lf 123705863938201) (lf 972891882211819716) (lf 16711876792) (lf 109963377180726)) (node (lf 8486322021408760414342) (lf 1540282755513507862) (lf 3522869) (lf 131956697071716)))) (node (node (node (lf 1409359877) (lf 129205167055019) (lf 136904298930377) (lf 3293511)) (node (lf 5435957257) (lf 101167217803412) (lf 7449927751) (lf 11274616839)) (node (lf 88521223397525) (lf 12819325087) (lf 9298240007368016167084) (lf 102265856147496)) (node (lf 55528357437477) (lf 15906513101) (lf 1720444884832075870) (lf 136351925076026))) (node (node (lf 319495) (lf 1062946280693858444) (lf 139103322218653) (lf 3539287)) (node (lf 1220629) (lf 104465886920854) (lf 7584145481) (lf 1106006)) (node (lf 4228112407) (lf 12752191664) (lf 140203773485287) (lf 11543273516)) (node (lf 99517145063557) (lf 1712209) (lf 3350935) (lf 131954818023496))) (node (node (lf 110511187435657) (lf 26941189365801) (lf 139652943691934) (lf 3211625)) (node (lf 810733705035423876) (lf 16711622825) (lf 1925227) (lf 100065759117336)) (node (lf 18143888220177) (lf 13758931077) (lf 132507124760752) (lf 12080242740)) (node (lf 56628540203047) (lf 8855446076609906966728) (lf 3424537) (lf 17047347326))) (node (node (lf 918828891648401540) (lf 16174686353) (lf 1013430876934635680) (lf 3473785)) (node (lf 88520954929289) (lf 8389091357) (lf 132507057873125) (lf 102265050841116)) (node (lf 15100813465) (lf 972891882211803272) (lf 8389615707) (lf 123157516910646)) (node (lf 2751782921) (lf 1777753) (lf 3506487) (lf 131956831289446)))) (node (node (node (lf 4630683653) (lf 1417261) (lf 12765696389844770185242) (lf 3195211)) (node (lf 9731940489) (lf 34638307680279) (lf 61029808136231) (lf 12080021511)) (node (lf 121506572230805) (lf 17114325175) (lf 1957999) (lf 13892911144)) (node (lf 55528894341157) (lf 15906611405) (lf 140203773386943) (lf 704579))) (node (node (lf 1368199) (lf 7449600047) (lf 139103053652125) (lf 3342687)) (node (lf 29139004497941) (lf 12416639145) (lf 6912811049) (lf 15435874311)) (node (lf 12819112095) (lf 12349472928) (lf 8855513644349823500462) (lf 11543429164)) (node (lf 125906229502117) (lf 62128917192777) (lf 3383707) (lf 704591))) (node (node (lf 7379382255801213173892) (lf 11879702697) (lf 12986944728738600517712) (lf 3342703)) (node (lf 47830836387863) (lf 4228341787) (lf 16040960235) (lf 10201194520)) (node (lf 10625473221738958618640) (lf 56630687899719) (lf 811059) (lf 125356405981236)) (node (lf 127004935774371) (lf 1777861) (lf 3359011) (lf 16643981398))) (node (node (lf 647215) (lf 3557187619) (lf 106993846205060452603936802) (lf 3219847)) (node (lf 7969822190145161576596) (lf 8388976669) (lf 130307900350637) (lf 13892812828)) (node (lf 3422855203) (lf 876635) (lf 8523833403) (lf 136351656640566)) (node (lf 792726454291169416) (lf 66526426882121) (lf 3195197) (lf 136355548954736)))) (node (node (node (lf 11074117765) (lf 130304007577771) (lf 68725987057741) (lf 3342667)) (node (lf 11879456905) (lf 1396146124410372118) (lf 130857387475110) (lf 12482723847)) (node (lf 720662262378037388) (lf 140200551866551) (lf 69826438324327) (lf 126455112319016)) (node (lf 99517145063587) (lf 663631) (lf 140203706269886) (lf 16643981379))) (node (node (lf 22541666230281) (lf 16040468655) (lf 69825498701915) (lf 3514795)) (node (lf 10537345173) (lf 136901614297257) (lf 8121000009) (lf 16643981319)) (node (lf 14966579355) (lf 11953832472922519257092) (lf 13577312605488510795824) (lf 131952938975276)) (node (lf 8412490009117514285188) (lf 123709085556937) (lf 3244303) (lf 15436734566))) (node (node (lf 86321394720901) (lf 97318390276241) (lf 123710025212113) (lf 3391859)) (node (lf 100615985504407) (lf 12752216218) (lf 1941613) (lf 131951596797976)) (node (lf 10805829785) (lf 1646665) (lf 2040024) (lf 138550545711156)) (node (lf 127005875298467) (lf 14832836805) (lf 3195179) (lf 131956428636256))) (node (node (lf 1433745) (lf 3691405331) (lf 13134568224772871192612) (lf 3359103)) (node (lf 1269787) (lf 34638576148511) (lf 132507057823917) (lf 126454307012636)) (node (lf 11208532131) (lf 15705161932) (lf 1711436586065690716) (lf 109963645616186)) (node (lf 1400875) (lf 66526963769369) (lf 3277119) (lf 139654620758136))))) (node (node (node (node (lf 1335431) (lf 102815948431523) (lf 16711885001) (lf 3342661)) (node (lf 927837191354318982) (lf 101167217803412) (lf 129757741613220) (lf 10201653272)) (node (lf 2214830107) (lf 11732696719070832476190) (lf 139104127590573) (lf 94569274638376)) (node (lf 29140078338083) (lf 7315628109) (lf 16980476124) (lf 125356808634426))) (node (node (lf 1105927) (lf 8707655931444491223180) (lf 16980386013) (lf 3424599)) (node (lf 7674638256168252833928) (lf 104465954168982) (lf 6913040457) (lf 1105999)) (node (lf 990879889489035404) (lf 12819308705) (lf 140203907735783) (lf 98967589650476)) (node (lf 99517413531813) (lf 1695943) (lf 3252619) (lf 123158724870216))) (node (node (lf 110511187370117) (lf 16040452263) (lf 140202833862815) (lf 3391845)) (node (lf 10537312389) (lf 136901614280873) (lf 7583899689) (lf 92369177608216)) (node (lf 1318945) (lf 13490495621) (lf 132507124990128) (lf 102266661453876)) (node (lf 30239724216359) (lf 123709085524113) (lf 3195157) (lf 16912449615))) (node (node (lf 112710479093893) (lf 11879653521) (lf 1013431976714764448) (lf 3408249)) (node (lf 10330573011789929414664) (lf 8389091381) (lf 68727060930605) (lf 94568469331996)) (node (lf 10805813393) (lf 936859236700815496) (lf 16711876792) (lf 12214460470)) (node (lf 8486322024707295297670) (lf 1540279456911376406) (lf 3359031) (lf 136354743648356)))) (node (node (node (lf 2483101701) (lf 129205167022243) (lf 136903761928345) (lf 3342663)) (node (lf 3288604689) (lf 12148048020) (lf 6912794663) (lf 11275395112)) (node (lf 88521223397517) (lf 17114325179) (lf 8855504637150434525356) (lf 11274838056)) (node (lf 29139809902597) (lf 14027432077) (lf 1720444884832075838) (lf 138550948364346))) (node (node (lf 581639) (lf 7449468971) (lf 16980353229) (lf 3391835)) (node (lf 15944596496403) (lf 12416639157) (lf 7584145449) (lf 15033491552)) (node (lf 6375858207) (lf 12752191648) (lf 131407411994799) (lf 109962706092076)) (node (lf 125906229469349) (lf 53331750395977) (lf 3416479) (lf 136352864600136))) (node (node (lf 110512261177481) (lf 97318524526761) (lf 1843297) (lf 3211631)) (node (lf 1237015) (lf 16711622809) (lf 7449976939) (lf 102264782405656)) (node (lf 53328528777241) (lf 15369543813) (lf 132506990543024) (lf 13893009460)) (node (lf 88859811084653856798556166) (lf 8265082710607389065360) (lf 3490073) (lf 15301640278))) (node (node (lf 253969) (lf 8855234388183685070992) (lf 6913040483) (lf 3506553)) (node (lf 101715094462601) (lf 3557138461) (lf 139104396091627) (lf 10469531676)) (node (lf 15100813457) (lf 647245) (lf 8389615675) (lf 125356540198966)) (node (lf 10920688686960707141640) (lf 53332287348809) (lf 3522871) (lf 136354877866086)))) (node (node (node (lf 9463472261) (lf 90673421184014633310388236) (lf 1810525) (lf 3244363)) (node (lf 10805715085) (lf 34638307581975) (lf 13208364209366475784230) (lf 12080701492)) (node (lf 121506572230797) (lf 17114325167) (lf 69826572574827) (lf 11274993704)) (node (lf 55528894275589) (lf 14832738445) (lf 17114710238) (lf 15301640259))) (node (node (lf 1630343) (lf 11879702699) (lf 1135030266232406172) (lf 3375457)) (node (lf 29138736029701) (lf 12416639129) (lf 8121098341) (lf 15436144742)) (node (lf 14966595743) (lf 565315) (lf 9372026984762365821102) (lf 123156845821996)) (node (lf 125905692565637) (lf 53331750363153) (lf 3326217) (lf 15301640271))) (node (node (lf 7379454317793297612932) (lf 132503030849705) (lf 12986944728738600517664) (lf 3457393)) (node (lf 47832447000599) (lf 94905178124557991190806554) (lf 15906726059) (lf 10201251864)) (node (lf 10625756950164884652048) (lf 98531217785703672605851654) (lf 203417839222834) (lf 126455917625396)) (node (lf 100617059377319) (lf 1810629) (lf 3227941) (lf 16912449622))) (node (node (lf 9961593105864873607174) (lf 3557187603) (lf 1876069) (lf 3375485)) (node (lf 7969822186296669536392) (lf 1423169371576303644) (lf 139104127639725) (lf 10469687324)) (node (lf 6644080675) (lf 12175328519692063703106) (lf 2072701) (lf 138550679928886)) (node (lf 828755251310133384) (lf 48934106505241) (lf 3244349) (lf 138554572243056)))) (node (node (node (lf 13221601413) (lf 95119232770189) (lf 53332555702301) (lf 3178833)) (node (lf 14026940553) (lf 1396149973036613654) (lf 15503769766) (lf 12483354682)) (node (lf 8117288054694580748428) (lf 140200551866543) (lf 110620845065368920025317422) (lf 131952670539816)) (node (lf 125905424130211) (lf 647239) (lf 140203706269886) (lf 16912449603))) (node (node (lf 40134926082057) (lf 11745452199) (lf 69825498701911) (lf 3539297)) (node (lf 99516071190661) (lf 136901614297241) (lf 8120999977) (lf 16644104312)) (node (lf 12819095703) (lf 11953940561512599404548) (lf 132507192107185) (lf 136350985551916)) (node (lf 8412526037914533249156) (lf 132505178579145) (lf 3260687) (lf 16107044943))) (node (node (lf 95117487743109) (lf 132503030833321) (lf 123710025113761) (lf 3424627)) (node (lf 86871620378758) (lf 104466155389082) (lf 68727060930667) (lf 136349643374616)) (node (lf 15100813471) (lf 5436416071) (lf 2039992) (lf 139650057355316)) (node (lf 127005875364007) (lf 14832836757) (lf 3522861) (lf 136354475212896))) (node (node (lf 1302663) (lf 1482805) (lf 15839568068) (lf 3383707)) (node (lf 102815008792731) (lf 69823216705591) (lf 139104396091597) (lf 131951865233436)) (node (lf 11476967587) (lf 1679437) (lf 16980476124) (lf 12482895930)) (node (lf 10994736881380318609451) (lf 66526426767385) (lf 3326271) (lf 139654889193596))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x200625b84a50fd9 0x20043f184ab0fc9 0xfc41fe86d69003 0x35c1f983e69007) (w 0x201e0d68008900b 0x201a404c17f0011 0xb641144807833a 0x203633d86669017)) (q (w 0x16ae00085ad0b55 0xdf2407c42f06f9 0x169c2d2481189fe 0x19d42dd45a58002) (w 0x169e00080770b46 0x9ac0fd809f0a9d 0x205633f85e69027 0x157a324c67f0c91))) (q (q (w 0xacc2af42c7858e 0x205e160832c8567 0x11a240cc8150cc9 0x102c2b0481b8796) (w 0x19e215fc2bf103b 0xb2440e481f8cf6 0x208627e84808593 0x208e27e81b50901)) (q (w 0x16be2d7865d0aad 0x1c4432ec2cd0abd 0x57c0b78086904b 0x20a61318330904f) (w 0x79a415c167010d 0xc3c2cd482d8302 0x20c603080a6905f 0x170a419c42108ad)))) (q (q (q (w 0x8b22d6c0770b5a 0x32414745c380c2 0x20de07f82dc906b 0x20e6134815d0665) (w 0x196e2da865b0aad 0x2241dc2cf0abd 0x19ec2e5483d833e 0x1e922e5c0e70bc2)) (q (w 0x16cc2f245e187f2 0x6940dc80088bcb 0x2106282837c907f 0x1a04313c66b0c4d) (w 0x17a633585e89087 0x10cc2c348458d02 0x21062798840908f 0xf92424c43f08ad))) (q (q (w 0x10fc2dac5b50c4a 0x19f633f867c9097 0xa2a2f7c5b30bdd 0xf6c243484d8186) (w 0x18ee31e863a909f 0x203a428c4330b05 0x1604429c58309ee 0x215e1ea848490ab)) (q (w 0xa94154813f01bd 0x16ec33a861490b3 0x172242dc07706ee 0x3942f3c5e70cfe) (w 0x217e17f859090bb 0x402430c3df0b05 0x20fc1474863827a 0x219e33e863690cb))))) (q (q (q (q (w 0x11fa434c2690a99 0x1a7c004486b868a 0x21be203856690db 0x1772438c3450909) (w 0x1a4c00445dd8cea 0x21ce28385808d27 0x1cf243ac6970011 0x7c243bc25b04d2)) (q (w 0x21e612d81a70582 0x2243dc40901f1 0xfc42ad487d8d7e 0x220626a837c90ff) (w 0x1602441c16d01e5 0x16c431c48858a02 0x13c41be488788b6 0xbd4174878e9113))) (q (q (w 0x223618782dc9117 0x1212447c19d0511 0x191a41ec345107a 0x95404346478cf6) (w 0x9540eb81f89123 0xa8e18882a29127 0x8ee11d8135010d 0x21a151c1d70545)) (q (w 0xe640354895861a 0x166244bc223044a 0x9c41414899862a 0x93c0e881f49137) (w 0x69c14441d18336 0x227e403828c913b 0x15fa450c5270b31 0x68414448a38a02)))) (q (q (q (w 0x229e2838480914b 0xdf2454c1a1051d 0x109c2c148ab89de 0x22be1208086915b) (w 0x22c612f81ab03f5 0x21a459c2070449 0xc2415348b583ae 0x22e6166886e916f)) (q (w 0x22ee0fc817d03f5 0x22f618b8319010d 0x22aa45fc67d0ced 0x10a42c148ab89fe) (w 0x230e1a283e09183 0x231620480bd01e5 0xb741708135115d 0x1642463c131115f))) (q (q (w 0xc2c44a48c9887e 0x82e10582da912b 0x21a0b2c16501e5 0x1ca2465c31f0642) (w 0x512466c76105c6 0xc6c16d414581fe 0x234630a8376919f 0x234e1a284dd08fd)) (q (w 0x233a453c1ab114d 0x30c14748cf8406 0x16c4334855a91ab 0x235e17f829a8b63) (w 0x236629582570a99 0xb6a46dc5530b21 0x184c1bb48dd8486 0x8f404345a18b42)))))) (q (q (q (q (q (w 0xf2404346138142 0x9b412c808691bf 0x238e1fa86f691c3 0x23962ad83f10ded) (w 0x21a473c4ed08fd 0xd141b248e984ae 0x1bec1e2835b11d7 0x1bf425584a50dfe)) (q (w 0xfb437c86f50d16 0x13ec276837c91db 0x126a477c34508fe 0xdf40ea88f18a42) (w 0x37404348f38012 0xd041a388f291eb 0x12fc372805106da 0x1a2c1e288ef0df6))) (q (q (w 0x23b41f686f90dea 0x1212476c3f90d8a 0x20f61a2883d0362 0x12dc26286fb0dca) (w 0x23b634588ed0dfe 0x1bda477c5210931 0x2396472855b11da 0x156a476c4f90afd)) (q (w 0x238e47286f111c6 0x23960d8834f0909 0x4dc479c0a1010d 0x16fc32885fc91ef) (w 0x17f616583328b7f 0x702328c16b04ce 0xb720ddc1bb000a 0x19fc31241c18612)))) (q (q (q (w 0xac016829c8c4b 0xcd418c882a91f3 0x824115482b865a 0xd261a4848491f7) (w 0xa622e7c63d0b9d 0x8b217dc1c705f6 0x16a430c48fd80d2 0xd2c24345a986ee)) (q (w 0x3b607681f08c33 0x7c60a7803f01d5 0x116a30bc61706ed 0x6d414748ff876a) (w 0x6bc16082889203 0x2416162855e9207 0x40a483c1db0549 0x9bc1984909827a))) (q (q (w 0x2436064828a9217 0x17422ddc5bb00ed 0x19ac2e645b38b66 0x7c61fd81f08ba3) (w 0x18e447fc3fb11fd 0x21a2e6c5cd0cd6 0xa6a487c26104a2 0x74c42c491181ae)) (q (w 0x24560c8889a9227 0xa92334c8870cd1 0x20342ad488783ae 0x9c414e46798cf2) (w 0x245e1668566901b 0xdf248cc4fd0911 0x18741bb491b8a06 0x247616082868c3b))))) (q (q (q (q (w 0xa8a48fc39700d5 0x149c24c42a3856a 0x248e02881f89243 0x1812492c2f90531) (w 0x15a42c846058cc6 0x10ee21d83e2924f 0x24a6135804f03f1 0x88a495c2070305)) (q (w 0x842496c19b040e 0x1a7c043492f89b2 0x24ce13483329263 0x24d61d583a50a99) (w 0x224249bc6250cc9 0x1324351489184ce 0x12cc3d549398d1e 0x12c438e493b8e22))) (q (q (w 0x1c6a49dc93b0992 0x21a49ec1950316 0x163a49fc3130622 0x250e17c89418a2a) (w 0x15342a783951101 0xa9406e88b49103 0x14542a648b5854e 0x120e0d58482928b)) (q (w 0x156a492c1c31249 0xb2c19a48199032 0x25260a38330928f 0xcc24a5c5270a99) (w 0x140c2a5494d861e 0x20c61e48830929f 0x1e143c8843f0f05 0x254e0c8873892a3)))) (q (q (q (w 0x1da4aac2d10655 0x255e18385bf8b7e 0x120a4acc52d0b31 0x19cc2e9448389fa) (w 0x1dc0aa85d38b72 0x174e2e9807682ab 0x23824adc1c303f1 0xcd241bc30f106e)) (q (w 0x40416e495d85a2 0xbcc17386ec92bf 0x20de41b894c92c3 0x8924b1c4d50b31) (w 0x148c2cc4965830a 0x25a610482da92cf 0x8a2498c7811261 0x19921cbc395072e))) (q (q (w 0x19d4327496b8cfa 0x18561bb851f0c2a 0xb6a327c04d1061 0x94c0434831840e) (w 0x19e42be425384ca 0x28411d46798ad2 0x17c630185f08477 0x1f924b6c4390b3d)) (q (w 0x24b7c4bf098a 0x35c3c140018b46 0x25c60ec824a8b47 0xf922dfc5bf0609) (w 0x454080497381ae 0x24be121892e822b 0x79202bc03100ad 0xeac29c41e5806a))))))) (q (q (q (q (q (q (w 0x11261d484488a73 0x1132225c3a90895 0xeac29b444d8752 0x14ce1d585328a6f) (w 0x7820f3c03503cd 0xeac29a41e1806a 0x78e01a81e28a6b 0x382416c23f1059)) (q (w 0xcc06f40e18066 0xf361d283cc81bf 0xf421e7c3a5079d 0xc402c43d1874a) (w 0x156018805480b3 0x23da029c03100a5 0xeac30943a98752 0xd5e01783568c27))) (q (q (w 0xcf2020c0290081 0xcdc19f433d866e 0xcfe1d08444866f 0xeea222c3a30a3d) (w 0xcec23a43bb873a 0x73e01681ce88eb 0x235a28fc2b51125 0x13dc47d489384f2)) (q (w 0x20e6165883891af 0x1852042c085118d 0x24d444046158746 0x22d615d88b49103) (w 0x1da2dec5bd00ed 0x170403b45b98b72 0x2ae2e280aa80ef 0xdda0bdc5d502f5)))) (q (q (q (w 0x18bc20a43778c36 0x17063208474882b 0x155a23ac64308e9 0x19842ab45c58cbe) (w 0x2ae33f80aa8aaf 0x18420bdc67f02f5 0x196432545d58cb2 0x186e32c86568c23)) (q (w 0x1052315c63d0c55 0x19ac2e244158cf6 0x177e30185de8b8b 0x16e22edc6030bb5) (w 0x19d42e345b98ce6 0x17d633a85f48b8f 0x2301c6750c61 0x19d446840018cea))) (q (q (w 0x170633a85c08c5f 0x175a305c6630c15 0x18cc30645d78cc6 0x1de31980768c1b) (w 0x16da1bbc63306ed 0x18042ff45b78c02 0xe7c19c83568bff 0xd661d3835886af)) (q (w 0x20b21adc3a706b5 0x1a840044601806a 0x18ce01b80088c63 0x2231ec0270011) (w 0x1aa41be46418d4e 0x192e34780088c87 0x2232bc6c30011 0x1a2c00446598d66))))) (q (q (q (q (w 0x198635b80088cbf 0x22331c6ad0011 0x1a1c004466b8d36 0x19d636080088ce7) (w 0x2233dc6af0011 0x1fc042467f8d76 0x1a2e4448228810b 0xa62354c43f124d)) (q (w 0x9c414d46af84e2 0x1b940c886fa905b 0x231e07080f09113 0x225404380ff05bd) (w 0x16ac239865a91a3 0x234247bc43d0c3a 0x169247dc25104c2 0x1b5a13ac27504ee))) (q (q (w 0x1b4a1ffc3f507fe 0x1b321ffc3ff0bc2 0x198a2f0c76d07fa 0x17f24bac67307f2) (w 0x37415345fd84b6 0xc2415b832b121e 0x18c432085a692ef 0x25e603082228c63)) (q (w 0x1c624bdc13901c1 0xa2a4bec7d9097e 0xb143ac497f858a 0x39c2f388929303) (w 0x260e21c859a8bcf 0x21f21d8c3b110b5 0x204439e4985818a 0x110c42d49878e66)))) (q (q (q (w 0x182c1ab4989887a 0x14642c7498b8b7a 0x263e42183e2931b 0x126424f82470a6d) (w 0x1dae464876a8a6f 0x23224c6c5751319 0x18942e449918aea 0x1da41be499387ca)) (q (w 0xaa409f80de932b 0x135429a4997854a 0x266e3a7837c9333 0x26761a985150931) (w 0x267e015802901cd 0x157a4a9c18b12a5 0xc4c48749a18572 0xae44d1c335065e))) (q (q (w 0x269e2798586934b 0x16321a1c34308fd 0xc4c47049a98a32 0x26b60d982869357) (w 0x161a2e2c5c50d01 0x1c541be49af8a0e 0x26ce28d858e9363 0x16324dac33b0cb5)) (q (w 0x55a4dbc3a30742 0x4ac2c841578ba6 0xe8422c45d38252 0x141c3f249b9873a) (w 0x26ee157828a8a0f 0x16ea4dec2af0511 0x1ce24dfc3030602 0x11a24e0c73d09f2)))))) (q (q (q (q (q (w 0x140428349c3878a 0x1d6427c87548a0f 0x1f943dc8810938b 0x271e3e0837c9023) (w 0x271a4e4c4f90a0a 0x3aa4e5c5010a16 0x20420a6c03d029a 0x1f241be48119392)) (q (w 0xbf617e829a8f93 0xabc19a89ab065d 0x273631283e69357 0x216a4e7c2ff0e15) (w 0x1e5e3db87970d62 0x115247cc8f90d31 0x1a4a4e8c39d0742 0x6e40da89d3834a))) (q (q (w 0x3a24ebc28913ab 0x163a4ecc14b01a6 0x77424d49db85fe 0x26fc4d9885a93bb) (w 0x11cc2d249b38c5e 0x34c17e49df8c2e 0x9e417d42fd84f2 0x170e13085c285f7)) (q (w 0x9e44c888451221 0x134432d49e185fe 0x1bf4062866093c7 0x274e0dc89d293cb) (w 0x78248cc1b51231 0x127c24c8247848e 0x27a6131833493cf 0x19f41f1899d0b19)))) (q (q (q (w 0x10fc2c6499d8c4a 0x17462e8863893d7 0x18e613283c3129d 0x253e2f6862b07c9) (w 0x27b613d827d0001 0xa9415381df11e9 0x163a47ac2b7127e 0xb142b049ef8aa6)) (q (w 0x27ce15c856093e3 0x842135c26b11d1 0x20c433a48e98302 0x27de0cb828293eb) (w 0x2472474c23f11d1 0x13e42c049f9835e 0x6e40d2886c93f7 0x27fe3c0884093fb))) (q (q (w 0x28060d181b70011 0x280e0d6819d10d9 0x3924ffc9ff0b01 0x1e044074a05829e) (w 0x244e1588912901f 0x1572503c8710f0d 0x101c3be4a09880e 0x1e0445585809417)) (q (w 0x160c27b880e941b 0x100c2ae480f8b02 0x1c342608a0a941f 0x282e2ae855f059a) (w 0x1df426389fb0f15 0xb34386855d080e 0x282e50587870abe 0x1caa508c1c3093d))))) (q (q (q (q (w 0x99c19a480f901e 0x181a50ac1671427 0x207436745ab8b56 0x2836506878a942f) (w 0x7c250cc35307d1 0x8f429c4a1b816a 0xf9211ec54f0a8a 0xec250ec0d707e6)) (q (w 0x15cc2c643b18772 0x263e1aa898e943f 0x28862b8857310b5 0x116242ec85d1059) (w 0x243c1964a23876a 0x289e29384a0944b 0x84a514c14f1065 0x7da109c22309ae))) (q (q (w 0x216a515c0190042 0x196a28dc51b0a2e 0x24fc5124a2d84ea 0x2694512c16702b6) (w 0x2584178872b0572 0x282c3c787810d3e 0x28be09982a69417 0xace50582b30e8d)) (q (w 0x282e36782cf142d 0xa7250bc97b0241 0x219c22b4a3193da 0x27b42dd48678b22) (w 0x282425a877c9467 0x9c44828746946b 0x284251bc2b30ec2 0x1e24504869f06b2)))) (q (q (q (w 0x253c14e4a11946a 0x1e141f98a371422 0x1d843c180d7141e 0x169a159ca0b0566) (w 0x1e2a2d3c1c7038a 0xacc4a88921098e 0x283c504877d06b2 0xace51a87890d3e)) (q (w 0x24422e5c5cb1229 0x16cc2f780e90252 0xb34386495181ae 0xbe419642b38566) (w 0xace159855e9417 0x16d2508c25f0a8d 0x22f42cc45b581ae 0x2340458458946b))) (q (q (w 0x165c0a18598811b 0xefc1be4a378a4e 0x13bc2c04a398f02 0x252c51b88de9477) (w 0xacc2ad878c91bf 0xbc448187469297 0x28fe0d58480947b 0x28f43954a4189fa)) (q (w 0x1e1c3c5870d1482 0x1df425e84c30992 0x1532520c2b30f1a 0x27f44384a43878a) (w 0x27f639582f10e8e 0x27f4522c4fd10d5 0x148451c49fd9482 0x1e0448d854e9473)))))))) (q (q (q (q (q (q (q (w 0x246e13485211472 0xad436785b50ec1 0x232417c832b0bfa 0x51c22c45b58cfa) (w 0x19942b4843f0b6a 0x1e443c1866f0c76 0x21a41d683c9146a 0x1a7c48d8a430f0a)) (q (w 0xa222dac2690f02 0xbc43a382c11406 0x1e2438685b50e56 0x27f43c384a5097e) (w 0x29044a582b30f1a 0x1a7e0ad80868b6b 0x28f439581ab10e1 0x12dc26287870e1a))) (q (q (w 0x1e3452085b50f16 0x12dc50645b58566 0xacc3c689ff0f0e 0x7ca2dac5b50f1e) (w 0x1a7a464c2690582 0x13fc2c3469f82ce 0x6242d244ff886a 0x1696293849a8313)) (q (w 0x1e3a407c2ef101d 0x237a407c80f05e6 0x28dc45088e1062e 0x226629188989237) (w 0x252e084810b08b5 0xaaa4fec3fd0ab5 0x24fc04382ab81ba 0x27fe165826704aa)))) (q (q (q (w 0x277a501c5710cb5 0x280c30b49df88e2 0x106c21e84569407 0x28d61ac8920941b) (w 0x64413b80b10505 0x28e60d2828884ef 0x90612082450305 0x29063c882ed0e09)) (q (w 0x23ca455c7c51155 0x1f1442048f38262 0x290e01180089083 0x127a37ac6f506f9) (w 0x291e0d8819f0c66 0xdc1ac840f10b1 0x103e2b181db093e 0x2760f9809d03ed))) (q (q (w 0x216605e840907c1 0x14e2524c05103f5 0x110c2c84a4b89aa 0x1662526c9bf0b76) (w 0x294618b8a4f8a56 0xcaa529c3090659 0x6b433f4a558d3e 0x24bc2cf4a57833a)) (q (w 0x6740d6865694b3 0x29760d7887094b7 0x99c04381390381 0xa9c15281d714aa) (w 0xbac39341398612 0xb8c3a04a5f85ce 0x297e52f875d14c3 0x7ea531c0610245))))) (q (q (q (q (w 0x32c0044a658352 0xcc01a82a894cf 0x29ae065867294d3 0x29b60ce81ad0ce9) (w 0xcd419683170d3d 0x155e315855694df 0x29c606b835507ce 0x292e2a78a4b0a99)) (q (w 0xa92539c5690b19 0xf8a154c2a9027e 0x641464a75887e 0x29e61db845894ef) (w 0x1a7a53dc0cb0519 0x29f6196832f04aa 0xa9253fc4350b09 0xa92540c1d70636))) (q (q (w 0x1540fb4a838612 0x15428f409d813a 0xdc1ac4a8580fa 0x2a1400d81f286b3) (w 0x2a1628f81d704aa 0x1602543c43f0e2d 0x285449f4a8989e6 0x10fc1f24a8b94fa)) (q (w 0x2a3e063887c951b 0x21f2548c1db093d 0x14f2549c19f0362 0x84254ac091011e) (w 0x2a5e18582e102fe 0x29c1cd81110201 0x6c10c822105ba 0xf4202fc05f0046)))) (q (q (q (w 0x1f341be42198712 0x12c07080f88f9b 0xfcc5024a9980f6 0x13dc2c04a0581ae) (w 0x2a760d6828c9537 0x28ca54fc20305b5 0x78a519c03d0076 0x19432b41e38302)) (q (w 0xacc3c64aa1824e 0xd6e01b835a8f1b 0xdf2551c7c506f9 0x1ccc1be47818f02) (w 0x141e28389c0954b 0x272a4e0c4f31391 0x13e423f49c989ee 0x21603d80849397))) (q (q (w 0xd0a4c3c9c9130d 0xaf42074aa789f6 0x103e1758a3c857b 0x2a2a51ec2b51509) (w 0xad409c4a85856a 0x26261d089888273 0x169a318c63d0c61 0xe741d845a7805a)) (q (w 0x146e1d1851a8763 0x28ca31ec2c11139 0x26dc4d940298052 0x23de1d088f69367) (w 0x143628683790a25 0x23da289c0071225 0x148426d48f7936a 0x1f22489c20909e2)))))) (q (q (q (q (q (w 0x24aa519c50309e2 0xbe42cd4a8b8336 0x13ec27687c89553 0x27ce20189f29557) (w 0x2652556c03f01d1 0x160427f8aaf89de 0x2ace09d81029563 0x265255ac4170cf1)) (q (w 0x2ae62818ab789e2 0x98c0d98065045a 0xbac17387290e8a 0x2aee55887770ec2) (w 0x1760b3805d024d 0x88a55ec4d705b5 0xe5455b4abf8406 0x8b40bf866a956f))) (q (q (w 0x31c131811b0452 0x2b060d0866a8237 0x2aba08dcab70235 0x2f41684aaf872a) (w 0x2b0e2188994956f 0x1202562c4330eed 0x2abc2c04ac789da 0x2abc1788776955f)) (q (w 0x3243a2811b0e52 0x81610282288237 0x2abe16d820f0cd5 0x2b2644a820d05bd) (w 0xb6a565c2e70ec1 0x2b3e44a8acd841a 0x1a6c3b482e70ec2 0x2b465628ac300fa)))) (q (q (q (w 0x824114806111a1 0x1d84394826309e2 0x2b0c56882e705e2 0x2b46562869b0ed2) (w 0x1da43bc88bd12cd 0x19f43b54ad38d36 0xb0c36689fd0cca 0x1db43bc8569066a)) (q (w 0x74036476b85f2 0xc9409d8287023a 0x1dac470826304da 0x2b1408d869b0ed2) (w 0x10c42148ad10e8a 0xa1e0dc828e803b 0x13ac3b0876f155e 0xb0c2f0867905d6))) (q (q (w 0x74414832f0e52 0x1d14562811b082e 0x1de4561842915a2 0x744bf8774803b) (w 0x7656887450236 0xb14569826d0669 0xcbc13688bc8edb 0xbac3944ad3866a)) (q (w 0x237c3b24ad584c6 0x1da425984c90ee2 0x2b5419883170d36 0x1dd456982c10e16) (w 0x162441b87610eda 0x2b1434d8769003a 0x765618ad10e8a 0xbac26e82050e51))))) (q (q (q (q (w 0xb143ba85e10cf2 0x1d8452887790516 0x46408888e11592 0x56c0b1869f02ce) (w 0x105c34d8769003a 0x2b443a28ac50236 0x2b3200ec4291586 0xf407441198616)) (q (w 0x8d42c6411b82a6 0x19411642058b22 0x161627785848bc3 0x7409080ff1575) (w 0x48456781028edb 0x1da434d8087003a 0x49c036876d132a 0xbac3b0476d803a))) (q (q (w 0xe6453f87770e52 0x237e3b6801d024e 0x21c105c20b0cd5 0x1da446f889501fe) (w 0x49c03381210d36 0x1d12033c76d003a 0x2ac43bb82f10192 0x19e033876d8e52)) (q (w 0x1d1246fc20f05c1 0x2abc4ca4a7f85e2 0x9b417887450ed6 0x1ca409380630b12) (w 0x19c00e876d00ba 0x1dae39482eb0ec2 0x1dd419a82c514fd 0x19c13687290ed6)))) (q (q (q (w 0x1dac226881a8ed7 0x1624033801d00f6 0x1ddc2c289948ed7 0x1db409380630ed6) (w 0x40a031c067003a 0x4840318779106e 0x1da4033807b0eda 0x20d2031c01d0d36)) (q (w 0x19e55d80631582 0x19c2c2c2e70e89 0x7403188a30eee 0x2ae440540678ec2) (w 0x1da444a80610246 0x18c131801d0d36 0x18e031882900ce 0xb7c0878ab90451))) (q (q (w 0x101c1f040678406 0x94105405980b2 0xb1416681bb00b2 0x14a43b84025865a) (w 0x943ba84a50a9a 0x13ec3b78167021e 0x740868391071a 0x58c0338abd132a)) (q (w 0x18c34f815b11c2 0x151a012c69b0ed2 0x1da434f88e111ba 0x94031815b0d36) (w 0x15341c68546804b 0x1a6c3b488ae80b3 0x96031802502ce 0x19e0ce81ad0cd5))))))) (q (q (q (q (q (q (w 0x228c0ddc2e70eed 0x1d8441a8745003a 0x20d43a288cd004a 0x2ac43bb420b804a) (w 0x1dae012876105d6 0x2aec1738ac10e89 0x1ca445187770ec2 0x74012820b0ed6)) (q (w 0x742c181ba804b 0x1a6c01288950ec2 0x1d143b4806302ce 0x94193890c803b) (w 0xb7a00ec01d00c6 0xc3c16d40258616 0x6ee217899480c7 0x160a105c2ff0531))) (q (q (w 0x1dae2c08769872a 0x1db63f284c10f59 0x1db425d84c70f51 0x1c7c251871c8edb) (w 0x12ec3f647798e36 0x12bc3f2481b8952 0x1de63bc881b0fc6 0x20d240dc50906f9)) (q (w 0x140c34548af8342 0xe341e6468b8452 0x184114868b014e 0x1c2af8327112a) (w 0x15e0028057040e 0x744170813b010d 0x15c0cd897900aa 0x15e1038007000a)))) (q (q (q (w 0xf3600380611129 0x206a466c2711221 0x81c170481b89ea 0x1c47d805691bb) (w 0x142430c4057840e 0x15e02b88308c33 0xf3400382530d15 0x81c16d82e10276)) (q (w 0x15e41d805692f3 0x26560d1881b0455 0x21a02bca0f00ad 0x66c496825d0482) (w 0x15e50480568483 0x1de21cdc4310735 0xf344bc8207132a 0x1c46e813b0482))) (q (q (w 0x81c47d4241879a 0x90441848dd800e 0x1a2c25b871e8483 0x1c8410389950e36) (w 0x1c10388fb00ae 0x283e0ea8a8a92f3 0x49a1e6c3cd1061 0x12ec3fa4a7f8862)) (q (w 0x1a2c02b896f0fce 0x904507897911ba 0x15e10383cd132a 0x1eb2120c2b91505) (w 0x140c11443cd896a 0x12fc3ad48dd84a6 0x1fd24bcc7550e12 0xd624cac71f12de))))) (q (q (q (q (w 0x225453e4a8b90de 0xb044474a15942a 0xeac1d3849894fb 0x9f4068829c955f) (w 0x9f6162828881a3 0x24d63e082691269 0x1d3a558c1af1191 0xbe4354474f85e2)) (q (w 0x2aee24c87bc9573 0x20d238ac9350e29 0x12a43de4935834e 0x9cc32d4ac1955e) (w 0xc2416d4ac38aea 0x2b065608714958b 0x2aac39989050e9d 0x2b043dc881109fa))) (q (q (w 0x2aea1bdc7c106f6 0x1c541d383ab0966 0x12821bdc37b0f8a 0x30c4dd47158386) (w 0x1d3e184832e8e67 0x82a55dc0c91375 0x6a42f0420b84f2 0xe941d585448bc3)) (q (w 0x7821bdc37b0f82 0x11cc0bd41818302 0xeae55787bc82f7 0xcaa239c17d132d) (w 0x1f0615b87bd82c6 0x2abe085810908ad 0xb72560c2c31099 0x3640004a97952e)))) (q (q (q (w 0xd1425187b881b3 0x12b43d1840706ca 0xdec1d583a7074a 0xe9425587c4874b) (w 0x26ca1bdc3ab06f6 0xad415243a589be 0xeae21f894e874f 0x137e219842f0de9)) (q (w 0x137c38184310f91 0x115c1c084588f47 0x1c0421987fa8703 0x1d0427e87f68f73) (w 0xd424f47c58a0e 0x2b36172878c9593 0x7e2567c34706c9 0x1e32568c09f014a))) (q (q (w 0xdec1be4ad585c6 0x21561bd885495af 0xdf61bd896306f9 0x88c1cb8021024d) (w 0x40c08e439780d2 0x1d0c17887fe95b3 0x160427b87cc95b7 0xdec0434add8ed6)) (q (w 0x22561bd8894810f 0x209a415c37b1055 0xdec470482786f6 0x94e1bd825291c3) (w 0x20da45ac37b1169 0xdec45e483786f6 0x232e1bd88ca917b 0x24fa11dc37b0475)))))) (q (q (q (q (q (w 0xdec4bb493f86f6 0x23461bd88d092ef 0x243a47dc37b11f5 0xdec4d1490f86f6) (w 0x26ae1bd89aa9347 0x23d2135c37b04d5 0xdec4d248f586f6 0x246e1bd891a934b)) (q (w 0x289234fc37b0d3d 0xdec5424a2586f6 0x4e61bd8138950b 0x23ca4ffc37b13fd) (w 0xdec52a48f386f6 0x15e1bd805694ab 0x29ba569c37b15a5 0xdec3454a6f86f6))) (q (q (w 0x206e1bd881a8d17 0x2242429c37b10a5 0xdec46e489186f6 0xdee1bd8a1491bb) (w 0x197a50ac34b15ad 0x254c3834adf869e 0x142c4d8493d927a 0x1b924a9c70709ee)) (q (w 0x10bc56b4ae190a2 0xf761ee847e95c7 0x2b9626084a90f55 0x2b9438884a70e39) (w 0x2b9e0be81e095cb 0x261a574c12d01d1 0x2bae29d858109de 0x1eb2512ca251349)))) (q (q (q (w 0xf82576c4c9098a 0x13d45514aef868e 0x7744cb4af18a12 0x9b41e4888095e7) (w 0x2bde2918ad695eb 0x1bf257cc3bb08a9 0x12fc3d44afb85e6 0x142c56b4afd8992)) (q (w 0x2c062798ad695ff 0x1f32581c2f30e01 0x28542424b05885e 0x13cc2828ad6960f) (w 0x2b5a585c86b1613 0x214c2c34b0d89ee 0x130c25b87a8961f 0x1f9425e87ac9623))) (q (q (w 0x7f41114b119622 0xd454141fd85ae 0x2a8a09cc2b50272 0x14b425042d7886a) (w 0x2c4e02680868943 0x127a021c04301f5 0x2942a34b1583ba 0x9940b0864e814b)) (q (w 0x193e20280fa82c3 0x1cda58bc0bb10f9 0x13b45514b19961a 0x13c45514b1b89f6) (w 0x21a58ec73f0a06 0x121a58fc16b02ba 0x1e32590c34f036e 0x27fc0fc4b2385ce))))) (q (q (q (q (w 0x16455149ff83b6 0x2c9e27a8486964b 0xd9a594c09f0a91 0x266a1b3c01b0046) (w 0x6b443e4b2b8862 0xc6c1564b2d833a 0x18542c641df83be 0x6e443e431b840a)) (q (w 0xe7c4c54b2f834a 0x176630685d89317 0x19ea0a8c15114f1 0x4ec08e460d8366) (w 0xc45894a7995b2 0x24de49b83e495b3 0xfa2589c4ef15ad 0x1bc2598c02b005e))) (q (q (w 0x56408e4b3386aa 0xce453a879482b3 0xa9411f81e294eb 0x94c11641e385b6) (w 0x69433d4b3589fa 0x24dc2ad4b378372 0x6740d6867a9673 0x10fc1f883e49677)) (q (w 0x24e0498458967b 0x2b5a0acc0ff02b1 0x21ac5538b3f89da 0x2d0e21f87d09683) (w 0x26a204ac09500d9 0xfbc1f145c58b8a 0x13cc50a43ef86aa 0x2d16060887c9353)))) (q (q (q (w 0xda207bc03101ed 0x2d260288b47868a 0x1f325a5c6650ab5 0x1fac4358aa709da) (w 0x6e40d2864a969b 0x1c5628a8714969f 0x26c2047c08f0125 0x5f4123409389de)) (q (w 0x1eba123c49f0932 0x24ec3f78b51896a 0x7e00f835096a7 0xd460d281b90cc1) (w 0x19825aac1b3051d 0x6844594b578366 0x1604277899a9167 0x82c422859096b3))) (q (q (w 0x2fc4d648458aea 0x26b609d8100817f 0x2d5e4528b570511 0x16b25adc3ab1059) (w 0x111430a86550766 0x214c4234b5d8762 0xb6c4d682e090a7 0x2b8c57f8586935b)) (q (w 0x1e7c2b489b495ff 0xfbe31583ee936b 0x18341474b5f8d06 0x2d861278abe8c1b) (w 0x2d8e1d183a10b25 0x1d925b2c1a90cbd 0xd6a5b3c773095a 0x13bc3e64b698916))))))))) (q (q (q (q (q (q (q (q (w 0x2db641f887096d7 0x2dbe2b9843d0b21 0x2d6a5b8c50b0b0d 0x2340744b5b81ae) (w 0x2dd6282858696e7 0x2be2272c4e50a35 0x188e2d689890c46 0x192a4c4c2b10515)) (q (w 0x1b943838057018a 0x2dde0e3802895f3 0x15f221ac43516e9 0x13f42a748bf917e) (w 0x2cd60db8b3496eb 0x1c02421c84311b5 0x134430a4985930a 0x2dee13c878c96f3))) (q (q (w 0x192a5bec4f115ad 0x2dfe38381b30342 0x69c0ce81ad0d25 0x6bc5a741a796fe) (w 0x1b940d6865e969f 0x2cb6596872096ff 0x6e60d281b90cfd 0x21f25c0cb4f0511)) (q (w 0x3ea5c1c1b30342 0x22ac2c04b858096 0x28ae515809c9157 0x2c4a5c3c1a70511) (w 0x2dc25c4c5810ed6 0x135c4d6442b8856 0x13d44cd4b8b8a1e 0x19443e4b8d8a12)))) (q (q (q (w 0x8fc0c04b8f824e 0x7e1c9801e8303 0x28ca11fc4f91555 0x11dc3e24a338a02) (w 0x2aae0f48b528f8b 0x2cd2017c02f1315 0x15c550498b8006 0x277e19d89de9543)) (q (w 0x27fa422c2ff1089 0xe8c5ae49ff856a 0x17e03d805e966b 0x263a311c9d10c45) (w 0x223c5bf498f87ea 0x2d7658b8b8e96a7 0x205433e89ef1221 0x2dfe07f812293df))) (q (q (w 0x2e4625884a50f51 0x1b125c9c90d0d89 0x4cc06f485390a6 0x2e56063867281bf) (w 0x10d64d3843515ad 0x290a021c0c10085 0x2e5e240847f162a 0x2e661a780c107c1)) (q (w 0x2c1a5cdc0c115dd 0x1c5414f4b07958e 0x1c5606b881513de 0x19d24f7c0cb0cfd) (w 0x7c1f04b9d8196 0x2e86063867a973f 0x49a5d1c5030a9d 0x35c3eb4ba5818e))))) (q (q (q (q (w 0x273606b89cc974f 0x2ea625684af0e21 0x19ea5d5c24710ad 0x13ec23f4bad8196) (w 0x2e3e02b8b8e975f 0x2b8a5d8c0cb10f9 0x1dac5ac4bb389ee 0x2ed625a86fc96b3)) (q (w 0xb825dbc4f71715 0x21841454bb989ae 0x24444218a1c90c3 0x2a3c5c743ab8756) (w 0x28760cf86329087 0x21c25c7c03716d9 0xd9404f80530036 0x1cf21b2c34506d2))) (q (q (w 0x19821b4c67f0342 0x101c1b24bbb80ae 0xeae21f83aa977b 0xeaa5dfcae30b05) (w 0x1f541d5c0d707e6 0x21261f988489783 0xeea5e1c2091359 0xc3394bc58702)) (q (w 0x2f265a7828e978f 0x1f1a5e5c04f014d 0x5ea4dbc9b70ad2 0x1364474417b83fe) (w 0x1e54355885a83ff 0x31606282868d57 0x1cfa143c26b1795 0x1ed435548e995e2)))) (q (q (q (w 0xf0c1328ba28d57 0xf0e09e844a84cb 0x2e8e26c82430a69 0x1f9252dca5b0511) (w 0x20464e0881109de 0x2f2e13882730ec1 0x293a5e6c3991545 0x1d2a465c0871196)) (q (w 0x35c42e4a4f896a 0x261c277873c90bb 0x90c2cf49879392 0x121a5e7c31f05b6) (w 0x2f2c4884bd19036 0x2f2e3a387610f06 0x27320c4c1970311 0x8fc3fb419786aa))) (q (q (w 0x2f4e2188ad6939b 0x184414e8555092d 0x155631686290bde 0x23b2308c3f30fa9) (w 0x2eba1eec4f907ba 0x15c4214baf942a 0x14d610185349087 0x19ea5eac4f50901)) (q (w 0x206c4274bd780ae 0x27264e48580909f 0x2ba25ecc4fb0a9d 0xabc1524ae98252) (w 0x2f760be82a497b7 0x193a5efc1af03f5 0x12fc3e7464f8186 0x1984252865897c3)))))) (q (q (q (q (q (w 0x2a761588a9c97c7 0x26f207bc03301ed 0x2a432d4be5834e 0x394074800d0172) (w 0xf8c06d802e801b 0x8c44ab40a987ca 0x36e21f89728173 0x83c16d4be787e6)) (q (w 0x29861738a6097d3 0x925f5c34115ad 0x8a2012c69f0406 0x2af25f6c20911f6) (w 0x20d43624bef912a 0x15c032800897e3 0x2fd6064812697e7 0x1b225fbc43f07d1))) (q (q (w 0xf242a64bf980ae 0xb6c5d1859897f7 0x15ac270857c97fb 0x85443b85e097ff) (w 0x2d560658b548bc3 0x7ea4b6c96d07d1 0x30060c2819510ee 0x28121eec3dd0ab9)) (q (w 0x15d44ed4c03816a 0x1fec173875a93b7 0x239450e4c058f1a 0xb7a50ec8711692) (w 0xbcc3bb41018202 0x10fc1f785ec980f 0x30260b5833487df 0xcd4196816b1129)))) (q (q (q (w 0x7de02881f69817 0x3036218834110b1 0xfa2607c5210a8d 0x2f40934c11805e) (w 0x305601281229827 0x19845d2c0651749 0x5a42148c1780ae 0xb9c39d86fd0f12)) (q (w 0x30663f882f105e6 0x306e0d981a10cc1 0x21c03082130b85 0x11cc3304213921e) (w 0xa222e1c0210186 0xc4c448435186a2 0x26ea60ec335065e 0x170e15782890b86))) (q (q (w 0xa2a1a8c3510fc5 0x9641964c1f8196 0x1e2418787f29843 0x1bf2611c56f0ad2) (w 0x2d5c39d82f5121a 0x4545dc8a9696af 0x4561458289061a 0x2a5e5ab8bbf0fe1)) (q (w 0x1fb25dcc4330df9 0x160454b84ef096e 0x1fba54bcb570fe2 0xd461a88a970abe) (w 0x526069814901c9 0xbc30481c71461 0x39c01d83e706ae 0x35c0a681490992))))) (q (q (q (q (w 0xb04262871c8293 0x5361a882c50fde 0x1894072812b07c9 0x34c33885b30cca) (w 0x2a5e06b87d08257 0x23aa5abc4dd0cf1 0x1f8c475c3c50802 0xb0438e84bf1276)) (q (w 0x5343f682c50fde 0x1cea1adc35106b6 0x1f8a586c2e9161a 0x2edc56b47e39602) (w 0x1f8c23b8b0d0f12 0x2c4c2c0876b0dfa 0x1f8e42885810ed6 0x19e4611837d0fe5))) (q (q (w 0x199c40f84170afa 0xff43f187f10ab6 0xb0c36d835b0fb6 0x13741a882c50fde) (w 0x308c4b187f286fb 0x1084580c57d0cf2 0x13745804b0d89ba 0x216c54b811a9603)) (q (w 0x18c3c482fd05f6 0x1c743dd87990d6a 0x16cc33288150582 0x1f6c1fe855b0ce2) (w 0x1fbc16186db06b6 0x170c3b88351058a 0x163c262844485fb 0x19f440a82fb05fe)))) (q (q (q (w 0x15a41fe855b0cca 0x93402d821685f7 0x29345fa858f045e 0x2240b382f9030a) (w 0xbdc5f782db106a 0x1fcc2b482fb0f12 0x18bc2f9865305fa 0x107420c85a106ee)) (q (w 0x135c58686fd1602 0x1ad41be8ad7099a 0x9fc3dd87990d6e 0x199433e82c10e3a) (w 0x199c40f86710bbe 0xd6c3ed83fd0ab6 0xb143f782c30db6 0x13742e1877106a2))) (q (q (w 0x1f4202dc7e30fe2 0x156c332862501b6 0x1b6c1ad87db07fa 0xd4416287ef0586) (w 0x2f3a10bc5c30ee2 0x56c34f81030896 0x1bf40648bf5024a 0xd6c3ed86b70842)) (q (w 0x85c3f98399072a 0x1a7c528850c824b 0xe5441a8bf5107e 0x41417b82150732) (w 0x85c3f9827f0d6e 0x15ac2d085f30ade 0x4942be856d0f32 0xff42ad8667103e))))))) (q (q (q (q (q (q (w 0xb143f782c30db6 0x13741ad87db06a2 0x8be1bf87bb0fe2 0x1cec2ce85030a69) (w 0x1bf451482f50872 0x308c3c48063045e 0x1fcc092857d0ade 0x137402d8379042e)) (q (w 0x19bc31d8667103e 0xff43f187f10ab6 0xb0c36d835b0fb6 0x16e1a882c50fde) (w 0x5c2092c439105d 0x152c29c807d0106 0xe9210bc2630662 0x14e2117c5690772))) (q (q (w 0x98c10b854b0616 0x110c39d822f0fda 0x1fcc33c82f5141a 0x116c3c483ad024a) (w 0x53c21082ed1452 0x19f43cc86b50dfa 0x156c337863b0cca 0x1f6c1fe87e30fe2)) (q (w 0x1fbc16186db06b6 0x170c3b88351058a 0x4961bf837900b6 0x16c1318c1b11f9) (w 0x2d0c3ed4217824a 0x2382126c7f306b6 0xe2c1c7832916fe 0x1e241bc823d0a8e)))) (q (q (q (w 0x249c53982ff0a2a 0x199433e86b7049a 0xd6c3ed83fd0ab6 0xb143f782c30db6) (w 0x16c2e1877106a2 0x1f8c3f887f3024a 0x93626287ec847b 0x1c7416287ef047a)) (q (w 0x2ff211ec3510582 0xbac3f842fb861e 0x59c46542fd8fc6 0x1cea1bbc83702b6) (w 0xddc3c482fd042e 0x49411e814d0fda 0x259c56b41258d6e 0xc942a3414d824a))) (q (q (w 0x16c56b8523029a 0x1f420a6c351024a 0x5343f982ff1322 0xff42ad86650cfa) (w 0xb0c36d835b0fb6 0x1dc41a882c50fde 0x1c7412687890b86 0xd4416287ef0582)) (q (w 0x49c55a87f2829b 0x1fb417d84e70132 0x238439d826f13ca 0x3fc1048237041e) (w 0xc9416e82db15ae 0xff416086b70652 0xb143f7835b0fb6 0x1fc41a882c30db6))))) (q (q (q (q (w 0x4940a681050fc6 0x26cc20e8678841f 0x156c332867d09ca 0x85c2a387ec842f) (w 0x163c21e84430a2a 0x22543f98089124e 0xcc417c8c23061e 0x1ad426681190d3e)) (q (w 0x199433e87990d6e 0xff43f187f10ab6 0xb0c36d835b0fb6 0x1dc41a882c50fde) (w 0x83c0a6805b0b86 0x16720a6c12515ae 0x83e031830f09b2 0xbe419289410a95))) (q (q (w 0x82411782db0fda 0x19e4221873b0706 0x1fcc2b482f5087a 0x10e41d68ad7041e) (w 0xbb4514845b0f12 0x53437e814f0842 0x19f431d805b024a 0x1fc42ad86650cde)) (q (w 0x1dc43cc86b50fc6 0xd6c3ed83fd0b86 0xb0c36d82c50fde 0x54c2d6405b86a2) (w 0x2cd430a841d08b6 0x111432a843d0886 0x5362ba885e824b 0x83e2b684190af9)))) (q (q (q (w 0x16ba10bc17f05b5 0x140c5be422f89a2 0x93621988ec847b 0xa7405b80b10b4d) (w 0x2764138811b01ce 0x80c087822884df 0x198217dc69f004a 0xbcc3f842fd80ca)) (q (w 0x14ec11e85e086a3 0x2b5a1adc0570cc2 0xb6c08c824300b2 0xbc41ad873a8487) (w 0xbbc4c3435b8fe2 0x1d5c42886fd0b02 0xb2c605437780b6 0xbcc1bb87f086fb))) (q (q (w 0xe0e02d87570a76 0x16c3ab837706b5 0xd6e1c186fd0a76 0x1fc439d84331145) (w 0xb9417382e30dfa 0x16c3ab835b0f12 0xdde1c186fc86b7 0x58c0b088951051)) (q (w 0x16c17887568707 0x116e1368894874b 0xe9426cc8510fe1 0x1adc1c183a58e76) (w 0x20dc52544e586ee 0x1f413681670792 0x282416844e78d6e 0x1a7c197805b0382)))))) (q (q (q (q (q (w 0x139c44a808701fe 0xddc35b835b09ca 0x139412c824289cb 0x1adc1bb84e7112a) (w 0xcbc22d83348487 0x1a7c44a8c2088b7 0x2b5a272c45b02ce 0x94101810f11ba)) (q (w 0x1fc408c82f10e76 0x1d5c34f815b10a2 0x139e35b837700b6 0x1b6c1fd8b5b0fa1) (w 0x90c3d5805b0eae 0xddc27388370fe6 0xc243b882f90d6e 0xb3c26487ee8a6b))) (q (q (w 0x1c7412187ab0a6a 0x1adc1bb84e506b6 0x90c41483a48487 0x1fc2121c37709ce) (w 0xb9c3c4435b85e2 0x1fc402d87570486 0xb9437e437790a2 0x1d5c121878906ee)) (q (w 0x1945f6424380b6 0x1adc218866115ae 0x31c5dd437780ae 0x1d5c2c18350874b) (w 0xd461d286fd00b6 0xd4439d858306b5 0x1bf21a8c05b0eae 0x1e2417282e709b2)))) (q (q (q (w 0xd4602d875706a2 0x1cec37e80bb1775 0xb9c17882f30f12 0x289205dc05b0eae) (w 0x98444a435b8572 0x921d2c335065e 0xb2c0fd44d9821a 0x26bc39d44e780a2)) (q (w 0x16c17787568a6b 0x10d621a86fd0a6a 0x2a7a29ac4091691 0x305c0b3869f112a) (w 0xbc439d456b8d6e 0x1d5c17387890ad6 0x2bec21a87f100b6 0x16c3ab84350fe2))) (q (q (w 0x15ae0d48b60886b 0x10d612184351001 0x14ca17ec05705f9 0x79412584d500c6) (w 0x80c17d832d059a 0x59c34f890f112a 0xbf460a81270262 0x1e2439d835b00ae)) (q (w 0xbcc17382f10dfa 0xd4402d87570d6e 0x160c3f884350fde 0xddc39d41318486) (w 0xe94088802483cb 0xbc437e87890e76 0x1d5c35b82f305ce 0x4c21a8c13100b6))))) (q (q (q (q (w 0xd6e1a887f10866 0x1bf417788550e75 0x1fc402d875706b6 0x174450d435186a2) (w 0x2ecc2c0435b91fe 0xbcc17787f10e76 0x10d6098805b0eae 0x1cec1bb84f50ef1)) (q (w 0xb9c17882cd0f12 0x10cc21887f115ae 0x16c3ab84350dfa 0xd461a881310486) (w 0x200221acac505a1 0x90c58087f109e6 0x199c40f8131082e 0xd443f783fd0ab6))) (q (q (w 0xd46098839515ae 0xbc437e81e50f11 0x16043f882f305ce 0x4c402d875706a2) (w 0xd46187896283cb 0x2b5a299cbb90261 0xb9439d87891786 0x1d5c299810505de)) (q (w 0x14ce098842f00b6 0x1de21bbc3770261 0xe5456b84f50486 0x1e24178873b06ee) (w 0x4c417986fd05ce 0x16c3ab85330fe2 0x2b5c10482230352 0x243c3308377072a)))) (q (q (q (w 0x1cec02b82fd02b2 0xbc405d86fd0f12 0x14cc3f882f305ce 0x4c402d87570d6e) (w 0x2c7a05dc1e50db6 0x3062098c977119e 0x1f6c02d8757115a 0x2064488405b8176)) (q (w 0x79613483308177 0x90e2cd886305b9 0x225217ec2b70e9d 0xb2c605832f04ce) (w 0x14ce5e586ce86ef 0x1ab21e6c3cd0e3d 0xab22b6c8151222 0x24c401980350612))) (q (q (w 0x1a6c040807f00f2 0x1a6c1578a68855b 0x168417386968b43 0x190a2e1c2ad0d82) (w 0x142c32145df89e6 0xb94428865e8be7 0x1a5c2e180070006 0x27e2156c2ad0b42)) (q (w 0x1dac2ef45a18186 0xfc435645c38b02 0x1c00185df8cf6 0xbcc32f4655915a) (w 0xcc0b680f3017a 0xfb401880070006 0x195634b86550d82 0x3de06182c301ed)))))))) (q (q (q (q (q (q (q (w 0xc4ba83ed0caa 0x1c00185df000e 0xbcc2c186c08bbf 0x198654d86428cab) (w 0xcc05e816301e5 0x10bc330469b8062 0xbbc32a86c10d26 0xc34d865f05e6)) (q (w 0x190a32ac697000e 0x10bc48f866191ae 0x17ca34dc0790006 0x1a4c34d858709ee) (w 0xc44d82ef030a 0x156c33885e5000e 0x17ce08282ad0bbe 0x12dc35b8a270d75))) (q (q (w 0xd448086b3094a 0x3dc32a469b806e 0x19562cd865681ef 0xe6432184f700d9) (w 0x1aec251805a8d6b 0x190c35984ef0942 0x16042c1842f0b86 0x257a2e1c037006a)) (q (w 0x4141768931061e 0x1b6e040807f00f2 0x1a8c24f835500b5 0x1a6c16081bd1186) (w 0xc145828f100a 0x189401b8035000e 0xab42ef855b0cca 0xb04259868e86ab)))) (q (q (q (w 0xd4250805b0516 0x10c4321869b806e 0x1b0436d865f06aa 0x2f1c001867b0b86) (w 0x1b0a1aac00701ee 0xc33d8355151a 0x177c2ad86650c4a 0x3dc5e382ad01ae)) (q (w 0x35c4254355800e 0x177c2ad86650b87 0x112c2cd46db855a 0x199440a88cd05f2) (w 0x1fc15685df0ab6 0xd5434b86db0cae 0xc33d80f7178e 0x2dc4fb4355800e))) (q (q (w 0xd561aa86ac8dfb 0x19ec36186db0d59 0x1c07b8bc70006 0x18c416a80aa8d87) (w 0x5cc045800f12ae 0xa7407380e50462 0x1ab406b812b119a 0x9c444d86c30b12)) (q (w 0xc35380270d2e 0x16cc2f28665102a 0x3dc5e3855b0ce2 0x2b415685df000e) (w 0x2814064865e8157 0x2b415680070006 0xc33d80ab0d5a 0x2f1c2ad86710b66))))) (q (q (q (q (w 0xd542ef800701ee 0x3de06d82ac8157 0x19520b9c15316e5 0x10e417c80070006) (w 0x9c4558869685ab 0x123c34786bb053a 0xc25984ab17c6 0x122c1568035000e)) (q (w 0x3dc554865686ab 0x189406b83e50872 0x177c5e3855b0cca 0x1c001867b055a) (w 0x18c601b8ac8891f 0xab435086a716ed 0x73431886b68cab 0x17640e741cd855a))) (q (q (w 0x19540e6835506ae 0x123c488829f04f6 0x1104402881506ba 0x1564055841107ca) (w 0x156c332862501ae 0x19ec15685df178e 0x24320e6c0070006 0x233434b81cf8582)) (q (w 0x199440a82d5055a 0x53c32f85df0ab6 0xba13dc003000e 0x244414e82310392) (w 0x87c53f42d581ae 0x24c403186430422 0xb5413c828f0d36 0x9ec347826f0d2e)))) (q (q (q (w 0x51c0a9814f0cbe 0xf9422081cd01d2 0x1e435086a7100a 0xd7406b808100fe) (w 0x2ac20880f70cae 0x189433885b30ab2 0x2f1c2ad8665102a 0xc15685df0cf6)) (q (w 0xb9c05c41cd800e 0x9c446686c1053a 0x54c064869710a2 0x281409580e50cbe) (w 0x35c07b81cd015a 0xc33d86a7004e 0x16cc3328625102a 0x1c5e3855b0ce2))) (q (q (w 0x2c9a05cc2ad0bbe 0x2e435640f7836a 0x1a3a095cac10173 0x58c46382cb0992) (w 0xc4179865f017a 0x1c001829100fe 0x2ac05c84090d46 0x736156812b0d2e)) (q (w 0x10cc60986b5108d 0x84603c800302c6 0x17cc4a583b51391 0xbbc17286931262) (w 0x1fc03c82110cbe 0x1c001867b0102 0x2ac05c84090d46 0x1a5c2ad866f0c76)))))) (q (q (q (q (q (w 0x73436085df0256 0x2e62ef855a8157 0x24e426289c30d75 0xe3c1e8412b8d1e) (w 0x5b4161864e839b 0x18942ef83e48423 0x2f1c06b80b90cca 0x1c01880ab0422)) (q (w 0x52210fc6ad055a 0x9c48080ad0966 0x189440a85df0d42 0x2e433885b30cca) (w 0x1c0558211178e 0x21e434786ad055a 0x522137c031006a 0x177c35080270952))) (q (q (w 0x16cc3328625102a 0x257a013c2ad0ce2 0x10041e2846b064e 0x138c01f86bb0d46) (w 0x424145857d01d2 0x1acc01380ad0216 0x1a4c43c826f0d1e 0x16cc2ef803505ea)) (q (w 0x35c10f84390ce2 0xc41088bc70d5a 0x2ac05c8667103e 0x1e40408931055a) (w 0x1c32f82ed00fe 0x17fc31a40278006 0x4bc118833f060e 0x15a42098911053a)))) (q (q (q (w 0x197c17680270aa6 0x199440a844f0006 0x8445e380d70172 0xab400380310156) (w 0x4aa013c21f0d5a 0x87c21c890d0582 0x2ac013842902d2 0x9c45686c0804f)) (q (w 0xb9434b40278156 0xcc0b2407f804e 0x242409040818062 0xb9c46086c08173) (w 0x1a5c055807f0cbe 0x1c001886d004e 0x1a1c202888280ff 0x2b40188033016a))) (q (q (w 0x101405e80808063 0xcbc12d82d08067 0x1a4c17c80818662 0x15640b4800305e2) (w 0xcc5e3856d0522 0x177c2ad8665000e 0x9c405588c10d82 0xce15680270d2e)) (q (w 0x614215806b0cc1 0xbbc44d86c10d26 0xcc32f803105e6 0x2ac03c80070006) (w 0x1a5c2ad86710bca 0x1fc15685df004e 0x1e27685448007 0xd425a849f0d6d))))) (q (q (q (q (w 0x282435f4027806e 0x9e01386a30006 0xb34001855f0d7d 0x9c34780030d7e) (w 0x9e24585388007 0x16a018c52700b5 0x127c02d40338932 0xde24d805a806b)) (q (w 0x79a03cc49d00b5 0x122c300407f8916 0x4260ed805a8157 0x16a085c52f00b5) (w 0x14b402d412b8a42 0x526298805a825f 0x16a0b2c52900b5 0x75402d41db83ba))) (q (q (w 0x7660ec805a83ab 0x24ea0eec92100b5 0x25c402d41e78916 0x87e4ee805a8423) (w 0x16a118c8f500b5 0x267402d426f93ce 0xab648d805a84f7 0x16a183ca3700b5)) (q (w 0x23c402d433f9142 0xe3e29b805a86ab 0x16a15ec2bd00b5 0x291c02d43b5946a) (w 0x1046507805a87a3 0x16a209c91300b5 0x2c5402d442b93fe 0x1266250805a891f)))) (q (q (q (w 0x2b9224dc95900b5 0x241c02d449d8916 0x1286579805a893f 0x16a0efc1df00b5) (w 0x122c0f14247848e 0x14862458aaa83c7 0x16a293ca9100b5 0x1c5402d4529972e)) (q (w 0x14be477805a8a5b 0x2ed2298cbab00b5 0x122c4cc45378916 0x15b62d2805a8a73) (w 0x2e8a02dcc0f00b5 0xc004448b8916 0x169616083348013 0x110e22185d308ad))) (q (q (w 0x76375801d0ee5 0x21a1a6c34d0735 0x8b4405820300be 0x3fc088890f072e) (w 0xc1c5839500ca 0xc413894c80bf 0x271a10ec21d0406 0x1dac4e3438b872a)) (q (w 0x24bc0bf84848737 0x8741e145d38a1a 0x18c4e383910ba6 0x16641cd859b111a) (w 0x78210ec30f12c6 0xbcc3ac43918472 0x174e17a873c8787 0x20222ecc2f10eb1))))))) (q (q (q (q (q (q (w 0xc04345df8006 0x17ce0018894810f 0xea22ffc0031055 0xc47043a98006) (w 0x184e00186128c03 0x22d2129c00304a5 0xc41b46318006 0x190e00188bc8c6b)) (q (w 0x24fa11dc0030475 0xc4bb464f8006 0x198600188d08cab 0x243a343c00311f5) (w 0xc4d1468f8006 0x1a6e00189aa8d2f 0x8c2135c00304d5 0xc50042318006))) (q (q (w 0x1a8e00189a48d43 0x1a7a156c0030559 0xc542469f8006 0xed600183b48d4f) (w 0x23ca356c003100d 0xc52a46b38006 0x1ade0018ad28d6b 0x224235dc00314dd)) (q (w 0xc1bd46bf8006 0x1b060018a6686f7 0x2c7a215c0030855 0xc44f46c38006) (w 0x1c5600188648db7 0x14a238ec00316d9 0xc14345298006 0x1cee0018c0a850f)))) (q (q (q (w 0x2fca3a7c0031485 0xc01247578006 0x1dc6001883e804b 0x20f23bcc00317dd) (w 0xc5f647898006 0x1eae0018c148f33 0xbea109c0030425 0xc1be42fb8006)) (q (w 0xe0e001838286fb 0x139222dc00308b5 0xc1d244e58006 0x136600184d8874b) (w 0xdda098c0030261 0xc60e43778006 0x87610e878a8007 0x14323ddc2f30fed))) (q (q (w 0x27bc14781b90442 0x88600287bb0eb2 0x1bfa3e8c509138d 0x3142ec42218442) (w 0x1a7c101873d0a1a 0x1fdc4e38399024e 0x8841c580c709ae 0x10bc4e3422189ae)) (q (w 0x88426b839a8bb3 0x1fd441d86dc8443 0x6e40d9850c8fb7 0x1f8e00289ef051e) (w 0x1bfc063838b00b9 0x1f8c3ac85f30f76 0xe2e110839b05b6 0x1de23f1c0c71359))))) (q (q (q (q (w 0x1aa43e9405d80ba 0x19f43fb8abd05f2 0x10a43ee857d0cee 0x15a44d6805d082e) (w 0x13743fb87e30ff2 0x10cc063805c8fc7 0x1fb645687dc80bb 0xe2c3f1805d1359)) (q (w 0x69441a405d8442 0x1cf428682f10eb2 0x1fdc33f89ad00ae 0xeac3e9422189ae) (w 0xe2e3f68ac50ee6 0x164c11984bd0151 0x2054312867d0d5e 0x21fc1f8843f0cca))) (q (q (w 0x1d623f1c4a50fa6 0x1b743ed87e31582 0x88440887ed0716 0x2af43bc82f90112) (w 0x1fe426b8ac50ee6 0x8743c5805d0736 0xda410a850c8443 0x1cf21b4c2890372)) (q (w 0xbcc17886ff00ae 0xda43ac867f0717 0x26b21b4c7f700ba 0x1fda1cdc20700ae) (w 0x14321c5c67f0716 0x6e6454828f0372 0x2652286c5d30fed 0x32437f850d1036)))) (q (q (q (w 0x1d644c082c10372 0x1741b4867f0716 0x17610e878b0442 0x1a3a0dcc25b1259) (w 0x8761d2873b02ba 0x8e409980a1010d 0xb9c3ac40a1865e 0x7cc0ec80868267)) (q (w 0x90e187824286d3 0x21a1c5c0d71125 0x3fc35f450d81ba 0x166a2e9c32b05ba) (w 0x105c451473b8c86 0xcd4136864e8fb7 0x1b0a3f1c2b7065e 0x1fbe3f1832d0622))) (q (q (w 0xc52982370d65 0x70618482db0382 0x2e8211bc5f305b9 0xd6401a46b380ae) (w 0x1fce2048a1c8fe3 0x1b0c0b583110c61 0x12c32786308623 0x3e602580f88c63)) (q (w 0x2b8a400c8110b01 0x201e2c08583157a 0x29ea0e0c2b50381 0x1202404c67b1676) (w 0x165a405c4851352 0x13e424048198062 0x1836454860c904f 0x1e1458c82e90df1)))))) (q (q (q (q (q (w 0x1dac54d84ef1716 0x16042c18ae309e6 0x18023f0c7e110a2 0x1fbe3f7882b82ba) (w 0x8416284730379 0x1cda239c27d12fe 0x2eb4145482f85ea 0x243437c4837914a)) (q (w 0x1cda41ec7e105ea 0x20de162883d106e 0x1a3c10d80ff0f55 0xb2c491483d8d0e) (w 0x212e5b48534907f 0x127a42fc2cb0f79 0x42415a89290c9e 0x1cdc17887e0893f))) (q (q (w 0x218e0b582308e6f 0x190a432caa715ad 0x1ade35b832d02d6 0x1c62436c16b1709) (w 0x21e641b87df098a 0x220e39b8b370ea5 0x2322448c19d1239 0x1f82449c19d03aa)) (q (w 0x220c41a482f905e 0x20bc37c87370ea6 0x20dc4be87de9107 0x20de44187370ea6) (w 0x20dc16088911011 0x1d4c41786f90192 0xac414647378e6e 0x82427a822a905f)))) (q (q (q (w 0x20de5eb87368457 0x1d4a441c2e70fc1 0x224639b8883126a 0xbea44ac46f0cb5) (w 0x1cda44fc737047a 0x8245e9423d847a 0x6a40328ba50446 0x1cdc02b825b0cf6)) (q (w 0x43c2b5867a9143 0x1cdc02b869f004a 0x9644887851142 0x9437c82f30fc1) (w 0x1d4c16088088ad7 0x16943a9456b8ad6 0x81c44b809705e6 0x15ac00281b90336))) (q (q (w 0x1be439b825b0fc2 0xbb43c24097804a 0x9437c87e1012e 0x25e12d8816804b) (w 0x1b0c0eb80ed0545 0x974127808681db 0x98c16186b68373 0x1a7c3478abe849f)) (q (w 0x1a1c111425d82b6 0x2fe16180be8ad7 0x49c41b81b704b9 0x1cdc02b8ba10eae) (w 0x20261ac85308d6f 0x13d435086870449 0x1cdc35b8bd30412 0x1a1c25d87d88d0f))))) (q (q (q (q (w 0xbcc37c80250e32 0x1a1e3f082e70f0a 0x1ade5d28a9f0d3d 0x1a1c3a9802510f1) (w 0x32417686f88d0f 0x1acc3c247d98ea6 0x1f8417982e70df2 0x12d438c46b38e6e)) (q (w 0x1f7c50487a7004a 0x9425987188f4f 0x8f43ee40258f4e 0x220c3ec423d8d0e) (w 0x8f445947198fc2 0x98c3598753175a 0x1e1434387dd0e6e 0x18343a9423d8e32))) (q (q (w 0x2f4c5d2867a8c1b 0x1e1402b889f0826 0x9417982e70df2 0x1cdc34387dd04c6) (w 0x1cdc11e860d0fc2 0x8f656e8742804b 0xcc1c784d508fd 0xd361a681be8c1b)) (q (w 0x2ba233dca0906b1 0xf8c3da40418082 0x1ace5b488ea8d0f 0x9237cc4b10f42) (w 0x1e8237cc6f913fa 0x1b5442587198962 0x9a441f46f98df2 0x18d4173877e8e6f)))) (q (q (q (w 0x53c47686f30f8e 0x274422c8417028e 0x1b5401283a1073a 0x1cdc36a83fd0f96) (w 0x19bc31d86b3004a 0x27ec4db46b38df2 0x12c40e187a10d66 0x1994324867d092e)) (q (w 0x1c4c1d1839f0df2 0x12ac3df44978966 0x1ed224bc4970c93 0x12943db46b387e2) (w 0x1cc224bc4970de7 0x13e427e87c705e2 0x11bc3db864910d6 0x9224bc719092e))) (q (q (w 0xfcc3da4649915a 0x1c662ae87c28df3 0xb3c3e14737892e 0x125c3e1881d092e) (w 0x125c20187c28ea7 0x19743e147378e6e 0x15541f44785892e 0xe841d1839f01ae)) (q (w 0xae43b381c90f6a 0x1be438986d510de 0x9424b87c30daa 0x1e821d1c7370f0a) (w 0x1e1438983a3096a 0x27cc01243a38ea6 0x10362068024892f 0x71426085ab066d)))))))))) (q (q (q (q (q (q (w 0xa741b080b1016e 0x16cc2f785d501ce 0x35c1f4862d0c52 0xe841cf839d07ee) (w 0x9c43c9836f0d4a 0x28243d0803f0ece 0x20ec36a865d0e26 0x7162af82b90f6a)) (q (w 0x252219bc3f50f69 0x18ec5b189b905f2 0xd86332866f0cfa 0x156c33286250d0d) (w 0x1f0c1cec3a1073e 0x7143e18337038a 0x155625b87be866f 0x1e840e287c3093e))) (q (q (w 0x127e3db83a3066e 0x1efc15683610f95 0x1cc412d86b3096e 0xe8c19b87a105c6) (w 0x1f0c45680250f6e 0x20fc36a45ab838a 0x1f2c42289fd0386 0x12dc3df82ad04d2)) (q (w 0xcdc3d083a10b56 0x22b401287b70746 0x7143e1849f0ece 0x16ae134837c893f) (w 0x12dc3db45d58aaa 0x27f2314c1c50f86 0x1efc15687cb06c2 0xcdc3d083a30c52)))) (q (q (q (w 0x940e287c307fa 0x9a42aa4361915a 0x1dfc2ea86d506c2 0x7143e187b7093e) (w 0xcdc3c487a086c3 0x14141a1436186c2 0x127e279886a8687 0x1f0c1b084bf0e25)) (q (w 0x2efc24f87b7038a 0x1a7a1b0c3370f42 0x198224fc63514a2 0x922aac08300f6) (w 0x5a401244018802 0x100e201802482d3 0x92213c4270049 0x10b40124405880a))) (q (q (w 0x10a62148024885b 0x921dec3bd0049 0xf040124425884a 0x111e22380248783) (w 0x9222ec45d0049 0xf1c01243c5878a 0x117e22f8024878f 0x921e5c3cb0049)) (q (w 0x5b4012446188c2 0x57e0af802482db 0x920b7c16f0049 0x118c012446d88da) (w 0x119e233802488c7 0x92234c4690049 0x11ac012446588ca 0x11262278448804b))))) (q (q (q (q (w 0xf3a225c44f0895 0x113c21b43cf889e 0x5c62278170886f 0xa227c4091735) (w 0xb2c4364003856a 0x175609a8a2e88d7 0x1fba143c07b050d 0xb2c0764629856e)) (q (w 0x18d60b2854c81db 0x1e5a343c0870c02 0x131425b87131206 0x1c4c3c487968d4b) (w 0x1aae1f886aa8d67 0x1d403980710d49 0x1d341b9837106de 0x160427787bf06c2))) (q (q (w 0x1f0a277c76b15ae 0xd843a684ef120a 0x13be584858086c3 0x1aca352c3c50a9d) (w 0x1f0c3d084c5096e 0x1cc03881c5066e 0xdcc1b8836f00ea 0x1c4c16387c28d67)) (q (w 0x1c743d084c70986 0x1e82163c6b30e9a 0x12dc25c87c31412 0x27c2163c2c70f6e) (w 0xb1c3df46b38806 0x1d9c29387128df3 0x18ac1f480d70992 0x7743e589b70d06)))) (q (q (q (w 0x12c41b083a1073e 0x1ed436a87a106b2 0x100c20284010f86 0x1f0a1cfc6f907da) (w 0xe861cf855d097a 0x1a0e1e0842508c5 0xe863d083a10f6d 0x1f2c2b488bf136d)) (q (w 0x8ec2a2859d09ba 0x105c56b88810256 0xe841e28463004a 0x1f1c37c839f0d06) (w 0xd86379823b86c2 0x1d341b089f10f85 0x8ee1cf823b0746 0xd86264871d0f41))) (q (q (w 0x1a0c1a288e715ad 0xe8611d86f9073e 0xd8456381af0e25 0xe843d083370e9a) (w 0xe7c11d86f90e32 0x1be41cf868315ae 0x190425881d48477 0xa3406580c31456)) (q (w 0xcdc3a681af06ba 0xcdc160874c86c3 0x1324389433786c2 0x239c4324337866e) (w 0x1f0c201871886c3 0x2d043d08337073f 0x180444043378df2 0x5b407a846d0282)))))) (q (q (w 0xe861e280c30586 0x4dc56b842508d9 0x100411d804f010e 0x13c5f5836c809f) (w 0xf142008165009f 0x153412b804e8477 0x13e1e284010476 0xf14027812b10d1)) (w 0x12943df87130f42 0x1edc16384bf097a 0x27c39f066e 0x0))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,14499438098204019703812),(1,12282306720),(3,1085498367852454096),(4,1327236),(6,562192998731489951296422596241069988585494),(14,100063074762780),(15,125357748953229),(18,999917878492004448),(19,1144045712696524903),(20,1582191373794627758048966672064521),(23,3763460089245669244944),(24,140203907735654),(25,15973531750),(26,13288915046),(27,15973269606),(32,46528334626506629496075075208148549636),(33,7969822190145161535621),(39,786511),(41,756688309946753156),(42,900803498022609028),(43,102815948365981),(44,132507124736176),(45,1085497268340392038),(46,131957301051450),(47,66800715541046731430125701),(49,17114292394),(51,819754649326493750),(59,14942214005766452543494),(60,130855172620390),(63,819750800901554279),(64,74960411398609118300471448),(66,12550676639),(67,11678236816),(70,12986944728738331500553),(71,12986944728738331762705),(73,9335137999113048883240),(74,918828891447042180),(75,104465752760489),(78,60453080143750191348121732),(80,855785096149786775),(82,1085498367919399057),(84,6936836652629889282319551539036176),(85,100067035111527),(92,8228238751057801617556),(93,36573253062146761549037593),(95,99517413400709),(98,125906229371013),(104,1396146123604959251),(108,973047167450103448657668915204),(109,103367843486943064868970521),(111,10805772439),(112,12215107735),(118,6752301057431852818585),(123,1058471819668267181),(124,65288783422205408773849233),(128,855786744947392668),(132,100616656707686),(133,131407411535974),(138,71637009133337703737630892),(140,15772115119),(141,84628386437713650757320721),(146,2157848765640867851681687906879208198322726471376042139654),(149,132507192090726),(151,140203773485158),(152,102816619536537),(153,1080962875004944443),(156,102816619503773),(162,67102393593621030745907350),(164,140203772993638),(166,1720444882952609847),(168,106389051217824415410790417),(170,193132549993065123368197554182),(171,237708063293524588113074192390),(172,6899798442230055862412),(175,10805829728),(176,8892235962171398496401),(178,132507191599206),(180,10805813344),(182,10805780576),(183,10805715040),(184,5940563246247708852321),(185,871594416043372474616028250129),(189,562195986046418829164042496053483441258531),(192,100067035119783),(196,119989614136321549866778630),(203,124825391300854247319855129),(211,99516875636776),(220,97318390276254),(221,1139539363417735222),(224,12550856873),(226,16710754357),(230,1080978822956974221),(231,12148088989),(232,788225053888372872),(234,92919941062758),(236,96218610196582),(237,100616522457190),(238,140203907399782),(239,842273747377504358),(240,819750800968704162),(241,7010605022307299950695),(242,132503903215776),(243,109962438058087),(248,84628386370159656615223316),(251,7416419872882549883033),(254,52175768967025015422452630625523744794),(255,131403183644839),(258,1720444884831944751),(261,1396185707433091110),(263,1711436585126076507),(264,71938096822548198619160678),(265,56221470858230813909303453),(267,104466155348131),(268,1080978822957408400),(270,102816686645401),(271,130854165962854),(272,1139542663025786938),(277,8671001141774105477260),(279,1878068122272751666),(280,100615582777446),(283,12550619280),(286,139654956302380),(287,132507057823868),(288,136901748514982),(289,17114292380),(291,891812793053126758),(294,139104396026013),(295,1148550408278745241),(297,132503030833310),(302,6899861496473666691212),(306,132504909881489),(309,132503030800542),(311,891812793053102182),(314,14647012061241271173124),(315,11363649242107258019859),(317,124826276897700420455694423),(318,16711590052),(323,72845455382632515522142348),(337,100617059377302),(340,101167352037535),(341,7010591510957521100953),(342,140203907424358),(345,16711630906),(350,136901479964774),(351,16711606425),(356,16711590041),(362,51509349584585833890109376881471201296),(363,9335169522662313795704),(381,8707705472689861042333),(382,102816619430041),(387,140203907080294),(392,100616656658585),(397,63473212966840620113051787593081520194),(414,1459208065542299652),(415,140203907334246),(417,139103590523081),(420,125907571605637),(422,39216850780089671264076974348221784204),(424,140203639267515),(426,132506923090022),(427,179227241021511),(428,1638599),(429,2292152473388247436163924824924185),(432,132506520723652),(434,8449581673792694190232),(435,936859236700561541),(436,55617081717385395382124646),(443,102815679905945),(445,102816686612637),(446,102816149741721),(448,12986944728738331992096),(449,8892235969869053665433),(453,11437553330685313736729),(455,1144046262452535398),(456,819752450236145826),(459,61963942288379895728021637),(461,12550774947),(462,8120893519),(464,72846008852526314814644320),(466,102816686645408),(467,104465886945446),(468,122607426191521),(469,4685909891718998056985),(472,2292174757820739162940200003551238),(474,140203907416166),(477,12396716465226405969936),(478,114912724066400),(480,132505178579040),(481,1080962875004944413),(482,132505178546272),(483,114912455172192),(485,132505178087520),(486,1080973873006903399),(487,941364485729419361),(488,1031417234541813862),(494,139104932995301),(503,11474446827631376261193),(511,109961364316249),(512,14564270176),(513,16711884896),(514,14563876960),(518,136903761928288),(519,1031426580591648813),(520,842268249416818790),(521,1085496715363328102),(522,15385134048311526514714),(530,14832738400),(531,16980353120),(532,14832345184),(533,824251650810118246),(534,139103053258848),(538,74960300731655474724012184),(539,1135028615823720545),(541,12618009845614873600070),(545,945892580172179104599559045151),(546,13503521126143666995246),(547,140202699120736),(548,17047478369),(549,14966571105),(550,17047478430),(551,120959769190533),(557,132503702012064),(558,122610379268192),(559,122609573568608),(560,121510061940832),(561,999920078052524128),(562,8191345279406278180960),(563,999920078052130912),(564,999920077515260000),(565,972870438513442961),(566,990910679237263456),(569,75264044810566526836211864),(570,15053020601789300105250),(577,1085493417432424617),(581,131957435752551),(583,108863933407334),(587,16711606368),(588,1148547110884655206),(589,140203504681062),(590,109962437910629),(591,140203907309725),(592,828762947690102886),(620,842268248879898773),(623,139103926198300),(626,132503702012061),(627,905320293467455641),(631,2072805),(639,139104395829405),(643,1139541005369638956),(646,824254399589310608),(649,824258248953847960),(653,2576145827663652890332513010057222),(655,100617059377288),(656,136352864460841),(659,108863933456486),(660,1062975419429871718),(662,1022598318963727440927959474201),(663,132506923352166),(664,8449586175741980377190),(665,93698614028683279421915194),(666,1031434828875374745),(667,702618171617910812),(668,1080995318114664551),(682,102815747006621),(683,188574432247858),(693,6899861499772402901132),(694,140203907137638),(706,819754096617021494),(720,125906229469337),(721,837701420219310103),(722,99517614858400),(723,1582191373794258791636246970105860),(724,14794766178158820032578),(725,132503701889177),(726,15089787958356128956422),(727,229256362475570),(728,28253823064),(729,3547417),(730,12482969658),(731,3350793),(732,14351918195407746891782),(733,14462598659850004201478),(734,14610172612439680614406),(735,193137688850243785514731831302),(736,14499618279578013556770),(737,124826276785102732720005145),(738,38387896287281850746650674),(739,3219733),(741,2048741264040418498981349084528648),(742,84931208228988104170799129),(743,3514649),(744,2892057),(745,7010605022306360361117),(746,101167351996575),(747,3252517),(748,1139542662825353328),(749,3547433),(750,3219755),(751,11476967556),(752,8707642418445713186928),(754,3547445),(755,314463368523481624088825462792),(756,3449143),(759,3547447),(760,3547451),(761,12819325072),(762,3219773),(766,855779048298905753),(767,1148519071861817501),(768,16174686366),(769,3219805),(770,3252549),(773,3252551),(774,9372026979262391681126),(776,1116958684795838489),(777,131403519107230),(778,277332120402588647808542720046),(779,14610298737421724516418),(780,125907840114852),(781,3481969),(782,15053020595190753755202),(785,263409273004556988532299159350387844598478189591920646),(786,3383639),(787,3449175),(788,132503433388185),(789,3514711),(791,14499618272979467206722),(792,100616656593033),(793,13355991172),(794,1085481871218172006),(796,1085498365838729361),(797,3514721),(798,12148121769),(801,17114325136),(803,3416421),(804,2072672),(805,92369849450536),(807,12819292304),(808,104464947290257),(810,842273747243368601),(811,139648849444990),(812,125355198283876),(813,227057339220018),(814,2039977),(815,89070911914012),(816,842268799239692432),(817,10872717398),(820,13909281931324297969696),(821,100066430844982),(825,89070643478552),(826,138549337817212),(828,4686036011203349413976),(829,2040007),(830,3383679),(831,131952268050544),(835,1085481870009958502),(837,1085464278830760076),(839,11879686302),(841,94568872706092),(843,101167352094880),(845,132503433552032),(847,11678261405),(848,15369347237),(849,136901479997600),(850,1085497266058690656),(851,12282306717),(852,14093884498192760496190),(853,2454434034649952562366072590942224),(854,12148088997),(855,1396149973036736550),(857,16711589984),(858,855785096082735261),(859,8117423179177351422085),(861,140200082014365),(863,11879653534),(864,12148031637),(865,11678261401),(877,101167217844372),(890,128656551936028),(894,11363649242107861999621),(906,15369412756),(910,15369576629),(921,12282405017),(925,17114579088),(935,13221798050),(939,102815948316813),(948,16980484301),(949,2072781),(950,131956697792553),(952,15369412773),(956,130307900006544),(960,128656552181818),(964,15369576617),(966,12483231802),(972,8707921651519288746124),(977,128657692524572),(981,8117409660680814149772),(988,1117014211945234460),(989,1135039055009325085),(990,855785096082595993),(992,855784546326782105),(994,1067479014090604588),(996,138554170245244),(998,139653681873022),(1000,8855504637150501380208),(1005,139104395567197),(1009,132503433379993),(1014,139104327958624),(1016,13423132774),(1017,125907571646617),(1024,16979460196),(1025,83571004678233),(1026,12618009843414642122777),(1027,16980099259),(1028,8449586176841492004966),(1029,16980418724),(1030,1396146124611698710),(1031,102258474131485),(1032,139104126632036),(1033,8892393594206475813009),(1034,3383607),(1036,140203907596390),(1037,15906676909),(1039,3416445),(1040,132506520494244),(1041,132506520559789),(1042,136902620020776),(1043,139104396026020),(1044,132503903248544),(1045,132503030735001),(1046,1396149973036736534),(1047,824258248953856148),(1048,104466155413667),(1049,106390084249006641569333277),(1050,12148048029),(1052,1085471975143628953),(1053,2039961),(1054,990894734238392477),(1056,1139547061073256568),(1057,74961518225767689847283832),(1058,572008833682432038),(1059,16980476061),(1060,106390158035981836828803097),(1061,1031434826929086567),(1062,12349513881),(1063,125905692557461),(1064,2072733),(1065,1139505823681314840),(1066,2072749),(1067,15369707684),(1068,990902432094724249),(1069,2150158270771006118235229424582662),(1070,217903743338447538825491324948),(1071,855780697566322841),(1072,139102785044661),(1073,100616119722086),(1074,132506856497353),(1075,314473645795076575262272897056),(1076,132507124760745),(1077,15839568073),(1079,16711753912),(1080,15369576612),(1081,16980418733),(1082,98966919217204),(1083,97318121373740),(1085,7416419867933875028104),(1086,136350314561656),(1087,206716306989143),(1088,132505983910064),(1090,16980517037),(1091,855785096552505513),(1092,8412471988114417819676),(1093,138550947717149),(1094,17114292378),(1095,101167217844387),(1097,1085467027341336678),(1098,1860053723226349618),(1100,140203907702967),(1101,1387138925356941332),(1102,101167217877161),(1105,139104395952301),(1106,101167217877155),(1107,139103590260905),(1108,99517413482644),(1109,139104865886328),(1111,99517413482653),(1112,8892362069009352695944),(1115,102816686727318),(1116,16711753897),(1117,828759099802149000),(1121,1031445275444060308),(1122,7416311779893550694536),(1126,11437373172956055117849),(1127,102816619552941),(1129,15369576557),(1130,12148048025),(1132,1148550410090700969),(1133,1720444882952634419),(1135,129205166956698),(1137,206718655995932),(1138,15369314437),(1139,132506923606212),(1140,1117023015084687404),(1147,4605276767211846636697727248446603419751333892),(1148,170436516528135),(1150,8707786537483153735837),(1153,15369412777),(1154,2039989),(1156,14966800539),(1157,72542559723346664550039696),(1158,12349513885),(1160,11437373172956055093273),(1162,11363649243207575085076),(1163,16711876777),(1164,1085493417432490157),(1166,99517145055380),(1170,1396220899052937266),(1171,1720444885033271358),(1173,842268249215500451),(1174,6899875012220888047756),(1177,1085471976150343840),(1179,1697908742471475222),(1182,1026915284315185189),(1185,1720506462113882234),(1186,132505111232623),(1187,96768365953177),(1191,1400671167065022486),(1192,1072082673599152034199323746312),(1193,1139541009127276584),(1194,614075690177405898767266480280),(1195,311984466277949301900057903110),(1197,828759099801927719),(1198,74960116241694540334104728),(1200,102265051390005),(1202,1062946280693907493),(1203,140203907702974),(1204,129205368479917),(1205,3137913),(1206,846828064673706452040186118166),(1207,131956697145385),(1209,12617996333166656675865),(1212,1117018063994421300),(1213,12215083159),(1215,16711590036),(1216,1121528261026644020),(1217,17114316895),(1218,9150400301162933714972),(1219,139104126631980),(1220,100617462030484),(1221,8892362062961031872645),(1222,14093884491596093177915),(1223,14130750952647586144329),(1225,1265563178243907606),(1226,1117024664285413488),(1227,101167352037528),(1229,128656552132660),(1231,1261056275853246471),(1232,2039991),(1235,139103993372892),(1238,12550750364),(1240,128656552034344),(1242,1860125193092489266),(1245,12282405012),(1246,12282405028),(1247,118479416146543790589607942),(1248,139104127590512),(1250,9335119953372283437108),(1251,131957100478576),(1253,139104396026052),(1254,1135037413594202224),(1255,6715371517390891737128),(1257,1031423832014233644),(1258,125906229436460),(1259,125906430894124),(1261,1720444884026351671),(1263,250093812170447533423001124868),(1264,4685909891718796730393),(1265,1860053723763269682),(1268,132503500595360),(1269,14093884496544365551703),(1270,14499438109751106387972),(1271,1080963427244089456),(1272,16711876789),(1274,9298014799894762520700),(1277,16980517093),(1278,206716306989081),(1281,8377615653206264646237710774190130),(1282,84628386433217747979804692),(1283,905325790689525818),(1284,2040009),(1285,12349472831),(1288,1085498367919104169),(1289,101166412464273),(1290,15705350341),(1291,8117387135535851692180),(1292,12618469214426132832278),(1293,84628386370166254490329113),(1295,1720444884026638427),(1296,2576170576490284032236265043787782),(1297,106389641527148872540430368),(1300,106390084249006641569308697),(1302,1022658462838767802048319635460),(1304,973114565064546966433114931204),(1305,132507057365116),(1308,125906430894243),(1309,16980517099),(1310,900820542533476504),(1311,129757741424809),(1312,1144016570403504253),(1314,132506520723629),(1316,7416419876731041906841),(1319,900818888433238057),(1320,17114734767),(1323,1080963427713982576),(1324,9408839381174296338594),(1325,1144015472569950334),(1326,125907571744937),(1327,138550546104379),(1328,138550008307765),(1329,8117346603139205382289),(1330,6789194547778630516869),(1333,815240603197677592),(1334,1135006623242428540),(1336,2474709016915526179426884984913945),(1337,1720444885033402462),(1338,1540300898059354179),(1339,828761848245461125),(1340,7047493993659207155852),(1341,101167217803397),(1342,12148088995),(1344,842274297670394025),(1345,102816686727334),(1347,756674562896945192),(1348,16980467941),(1349,16711737528),(1351,1116981778567045240),(1353,1117018613012013176),(1354,13577312605488510410769),(1356,65288783480757152201777297),(1357,16980467885),(1358,824258248953725061),(1360,628940037776913478527738871934),(1361,136355146989688),(1362,128656552067116),(1366,84628054328766330044620822),(1367,12986944728738331598869),(1369,12819316891),(1371,74960226931168380869386389),(1372,14094172729670302965847),(1373,12282405021),(1374,130307900031163),(1376,1482905),(1377,1860056471669530677),(1378,12550856874),(1379,132506923606180),(1381,837769594638090293),(1382,102262634881053),(1383,972891882211819653),(1384,941353488532947089),(1386,102262634881069),(1387,1917132),(1388,905319193217540233),(1389,1144052855360962613),(1391,1031432627436093468),(1392,139099495530524),(1393,16980459741),(1395,819750800968704165),(1397,16980516908),(1398,131954818097193),(1399,990910678767403141),(1400,1117023015085121656),(1402,132505983852689),(1403,140203907735756),(1404,56523960545025250742829084),(1406,125357748330537),(1407,16980459693),(1409,1116978477884440629),(1410,1144053409278304382),(1411,16175112356),(1413,16980418761),(1415,16980345005),(1416,131956697792633),(1419,9150314730021503279224),(1421,1117025214645706872),(1422,1117025214644813868),(1424,129757741424773),(1425,102262970974261),(1426,9150670558927722512504),(1428,8892402629993502482569),(1429,1053963820920447028),(1430,1116992224464142376),(1431,1117018613817319544),(1432,1540282755513507847),(1433,7379400247656378327068),(1436,544987237864628246),(1438,12618144970096973111318),(1439,132507057823948),(1440,16175112393),(1442,1116981778298609784),(1443,1031443075414147208),(1445,27649843288),(1446,1144046809993166948),(1447,125906229436456),(1448,1117002666804568105),(1449,55617266184826682098384924),(1450,12148121733),(1451,8744328716818601181272),(1452,139104395624500),(1454,614084756788930541569180901496),(1455,14130669884555758592073),(1456,6899870508621260685452),(1458,6383334648561112678428),(1459,1080973873946353718),(1460,1630311),(1461,9372085532657234575486),(1463,1720444883154198590),(1464,139102986543277),(1466,1085493418237755565),(1468,277332120255001184419984195630),(1469,102262634897459),(1472,125906430894120),(1473,1116992225001382008),(1475,101167216820264),(1476,2072817),(1478,1067479017849200692),(1479,125907571892405),(1480,125357748330599),(1481,828761847439261720),(1482,729669461498568728),(1484,1031445275443667077),(1486,1135006622772535420),(1487,8412706208290255831181),(1490,990887036516016261),(1491,1134975279509479447),(1492,109962437992551),(1495,132506856497357),(1496,1116992224263053432),(1502,9187509983536232071320),(1504,74958086829587016817500185),(1506,58492846981491014088465040423315046416),(1508,125906229297192),(1510,1117023015420403832),(1512,125907236135076),(1514,129207985610916),(1516,1085493418237993136),(1517,104465887043750),(1518,855785096552423587),(1519,8449437547608025669768),(1520,125352446443561),(1522,100617461006376),(1523,12618144956902162227225),(1524,129205368479907),(1525,15705120965),(1528,815241702708314136),(1530,990891434562527372),(1531,103367843486943064869093398),(1532,6899816456628497383448),(1533,1085498365570318481),(1535,1711436585059000412),(1536,55616823314320984616902693),(1537,84628386433217749590450201),(1538,1135043458022932600),(1539,1135007165279805469),(1540,101166882168977),(1542,112713432015001),(1544,56826565858344053000761761258908336144),(1551,12349513861)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2442906,get4 s2442906 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2442906 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1cc03886ab0739 0xdcc1b8836f00ea 0xb143a6404f809e 0x157c02787c3038a) (w 0x92027c04f0f86 0x1672038c3c702de 0x9a412a83a90a72 0xb042c0832d065e)) (q (w 0x1d631487e280e7 0x1b3a066c1050199 0x716105829d0b46 0x1c4211dc16f0c9d) (w 0x13c2de42578986 0xcde0278616858f 0x1da1b7c04f0b71 0x13c2dd4077809e))) (q (q (w 0xdce02785ac86e3 0x18ba1cec04f0c39 0x13c2d4439f809e 0xea6027885a8747) (w 0x55a29cc04f137d 0x13c4ab4157809e 0x169e02785a68b47 0xa22d4c04f1405)) (q (w 0x13c0aa4029809e 0x16b602785be82ab 0x28822dcc04f13bd 0x13c09245bb809e) (w 0x22e0458156809f 0x6ea092c4030ab9 0x39a0abc5831536 0x9b419845bd802a)))) (q (q (q (w 0x4ac00345bf82de 0x13fc5b58846800f 0x185e1fc8be089ff 0xffc1a283610fa5) (w 0x185c1fc80e3098a 0x5bc0af868686c3 0x156a30ec3c50c2f 0x12fc5a6436186c2)) (q (w 0x1eca314c4c50ff2 0x3d2314c6290992 0xa32317c0c30586 0x1d3a320c0c30ee2) (w 0x13b426d868382fe 0x13b60958ac711ce 0xe94196816f0be5 0x9ae135854c8d0f))) (q (q (w 0x1aae0af816f010d 0x153a36ac2530a95 0xd6401946f384be 0xcbc0af86be8df3) (w 0xa389c2c1065a 0xcca38cc64f02de 0x4f422547318d7e 0xcbc04286be8e6f)) (q (w 0x2202042c2c1065a 0xc34198474d84d2 0xc1c225474f82b6 0x17cc16d43079032) (w 0x1d9e213857e8ea7 0x21c23bfc2c114b5 0x59410843d187a2 0x1e4e17987fe8f0b))))) (q (q (q (q (w 0x195a3cbc4310f99 0x2a8434f830b0d6e 0x21a35bc79700ae 0x8b4101838d014e) (w 0x195c01083970032 0x15c034812301fe 0x20f435b84d90f9a 0x12bc01b40198f2e)) (q (w 0x1fe426a811915ce 0x6a4392879909e2 0x824032856b158a 0x6602b80190cae) (w 0x29e0c780b71135 0x2b6c3c880190e09 0x662bb82e705e6 0x63e15a81091505))) (q (q (w 0xe363a2890d0dd5 0xe5e32f81b314f5 0x22e072808b01cd 0xad413487190659) (w 0xe5e452839689b3 0xcca047c43f011d 0x24422a456b82da 0xd4c24a80788123)) (q (w 0x145414c83e30386 0x189433e859311b6 0xa6621f83f1102a 0xa6614c866510fd) (w 0x1c8c24aca6d0511 0x14420480fa8d6f 0x1e462d587588e33 0x1c243a585350ea9)))) (q (q (q (w 0x223c36047978d96 0x1d623d0c2c10516 0x1b2c3cb85ab095a 0x2e023d3cb690f42) (w 0x1c24363871b0586 0x16843c347a78f4e 0x1e9c3a3870d0d9e 0x1b2c3c887088b43)) (q (w 0xbfc25285a08f23 0x2e2436e45a18532 0x16043b580928f4f 0x217c40786ec8127) (w 0x1c34367878b04d2 0xbe42d084ab100e 0x27aa2d0c29905fe 0x1b62248c5510922))) (q (q (w 0xf8a3dac5ab13f6 0x19f4312843f0922 0xa5614a83e48f6f 0x2ce22d0c4b30b41) (w 0x10fc1f885a101ae 0x35c49b89fc8b43 0x1f0e21f83f10f7f 0xe0422a841f02a9)) (q (w 0x145c28d83b1083f 0x25bc45187388763 0x141c2408517897e 0x1e9a283c4c5097e) (w 0x62c2c389c511aa 0x131425f81850a0e 0xa5c50c80788a0f 0x170430447a78386)))))) (q (q (q (q (q (w 0x196c1ab817709a2 0x1e9c0f7862507c6 0x176c2d085150b16 0x199431282950ce2) (w 0x23c26484bf0532 0x19bc31d843f011a 0x141a0bbc3f10ab6 0xe7c1d98455082e)) (q (w 0xa5c1ab81ef0c12 0x15cc2b883e507c6 0x23c046817713d6 0x1f0c2d08299087e) (w 0x18ec33885db0cfa 0x19943128a750cde 0x2a426483f10ab6 0x156c33286250992))) (q (q (w 0xa64180843f07e2 0x2abc44d41778b42 0x2460488456852f 0xfc421f827b0cc9) (w 0xd260d8834884f7 0xa642d0858b04f5 0x107a13dc3f10ab6 0xd7e01785bb06be)) (q (w 0xece20b88110b0d 0xfc404884bd0986 0x2a5423e83b2883f 0xe7c1c08385070e) (w 0x24420f83570c12 0x15cc2b883e306be 0x2cc413d89eb0aa2 0x191c31d861b14ea)))) (q (q (q (w 0x19bc33686250cfa 0xfc42ad86650cce 0xa641808303087e 0x1b1a13dc7c30b42) (w 0xa241afc2c30582 0x1b243ed8456870b 0x9a41988195028e 0x21c436c41958f6a)) (q (w 0x1b7426184b70da6 0x61436586c7032a 0x221449e419587e2 0x21c438d438793f6) (w 0x1c7c26184b70e22 0xe1e0c28709070e 0xece13d81851015 0x203436180cf10f5))) (q (q (w 0x1440fb81c303b2 0xecc3aa81850f52 0xb2c40a84c3096e 0x6141c28195070e) (w 0x1f0c0bb866f0c76 0xfc42ad866505f2 0x10fc14c85a104f6 0x61c06c864c8767)) (q (w 0x21dc265880d0326 0x7dc2738c010386 0x1460c287ad00a2 0xd7458882210901) (w 0x16ac1d9879100a2 0xe1c1658b31102a 0xbfc0c28385032a 0x1f0c0bb866f0c76))))) (q (q (q (q (w 0x19943128a7505f2 0x168413d83f10ab6 0xda2028c43f0532 0xb2c13488390ca2) (w 0x12dc503877c81b3 0x1b3c06c878b0986 0x9ec0c280510e1a 0x168414c82ff05f2)) (q (w 0x2b5a028c1770f86 0x36c36540d9872a 0x108431286e910b2 0x13742ad86790cca) (w 0x1443ae83f110d6 0x105c5ab4177868a 0x1d741f8817710d6 0xb2c1bd417780a2))) (q (q (w 0x138c2748622830f 0x64e5ff86790122 0x11645fb80d702a9 0x183c28e83bb06ae) (w 0xdcc28d83a90c3e 0x21620cac43f06de 0xa7406b86cb17d6 0xa54266851d0f4e)) (q (w 0x1d2418086150a2a 0x107437484a5096e 0x64c20b84210832 0x19f440f863b13d6) (w 0x199c33788150c4a 0x10fc1f8855b0cca 0x15a414c83010606 0x1d741ae81770eaa)))) (q (q (q (w 0x5de3a4869500a2 0xea20c9c2550d85 0x41c26783af082a 0x20cc0a8867908aa) (w 0x15a421f83f10842 0x2444b98154820f 0xc0c21f83f108ae 0xa720a8c2990602)) (q (w 0xea406b851d0f4e 0x1d24180830302aa 0x7de28a82950d2a 0x61e0c384c90e11) (w 0x1d1c0fb81530d96 0x1ba421f881505fe 0x41c0a8841d0832 0xa6418183010cce))) (q (q (w 0x18ec2b4867d13d6 0x156c33286250cde 0x1a540bb874b07e2 0x7de028875d0e92) (w 0x61c36580d70019 0x14e41d485c709a2 0x10fc0fb8459076e 0x19c42d982ff0e8e)) (q (w 0x54420e84190dd2 0xc0c1808667020e 0x15a433e89eb0532 0x1994312866f0c76) (w 0x5dc3a583f10ab6 0x1443ae87490d2a 0x5de2618758801b 0x1c7a0c3c9730dc1))))))) (q (q (q (q (q (q (w 0xa6417c80850992 0xbfc261878b0986 0xb0c3de41f78532 0x9ec3df86e084f7) (w 0x1c0c16e80ff0c02 0x10fc1f88a730f1e 0xa6417f805105f2 0xda648686e484f7)) (q (w 0xdbe1f885b10d01 0x10742588b790cb5 0x162c18081510832 0x2cc453a866f0c76) (w 0x156c3328625052a 0x5461f8843f0532 0x9ec29d8051030e 0x189416181f706de))) (q (q (w 0xfc421f855b0cca 0x9ee26486e483ef 0xa221b7c1f71219 0x132413d837b96a6) (w 0x69a0fbc1f706de 0x1adc1b7c28905ea 0x41c539438583d2 0x19f431d8a751662)) (q (w 0x1994333866f0c4a 0x7dc264836e820f 0xe1e264872286df 0x7dc028838506de) (w 0x10fc083855a86df 0x53c556410787e2 0xb04370872301ae 0x19c42d981070586)))) (q (q (q (w 0xc0418183f10ab6 0xdbc0fb80510532 0xc0c246802e820f 0x41c1f181f78602) (w 0x1894337863b0122 0x10fc006855b0cca 0x1b821b7c29907e2 0xdbc53983859582)) (q (w 0x14421f8457029e 0x19bc31d86650cfa 0xdbe00683f10ab6 0x2b40618a050dc1) (w 0x12cc0b98c10875f 0xb04370872301ae 0x10841d7828b0586 0x18942d9863b06de))) (q (q (w 0x156c33286710cde 0xc04181843f07e2 0x3408380510532 0xfa414a82d486df) (w 0x18942d9863b02e6 0x19c433780d7102a 0x1c8c2ad86e10cca 0x1c0c48681cf0586)) (q (w 0x7dc1f442d587e2 0x189421f80d702e6 0xd5c3058336875f 0x16bc24883b389a2) (w 0x7dc048841d0832 0x199c2b4800d020e 0xa5453a866f0c76 0x19f453982990c4a))))) (q (q (q (q (w 0x10fc1f8855b0cca 0x3140d28672876f 0xeec25f86d88777 0xd7c16186c517e2) (w 0x16cc31d8a73075e 0x1994338866f0cfa 0xdbc16a83f10ab6 0xc0c028800d020e)) (q (w 0x18021d7c43f0532 0x18945fb43bb81fe 0x35c4fe83b70cca 0xb541d7884d1726) (w 0xa64181843f07e2 0xdbc006810700a2 0x14421f8186820f 0xfc42ad86650c4a))) (q (q (w 0x1b145fc8b94830f 0xbc42e182d58d9e 0x156c332829905fe 0x41c1f8818705e6) (w 0x10ec1c0819486df 0xc0c21f81f702aa 0x9720cac6250602 0x19cc1b38ba500ca)) (q (w 0xeb417886c900ae 0x8e40ec895483ef 0x51c09080ff010e 0x9fc03c81f708b2) (w 0xd4c1f141f78a2a 0xbe42ac81f68473 0x1b3c36280890472 0x654048841705fe)))) (q (q (q (w 0x19f40c38a7305e6 0x26d4148881511f2 0x18ec14c827100a2 0xdbc3e186d30cde) (w 0x41c2ad86650c4a 0x16ba0fbc3f1087e 0x9c433381f70f6e 0x61c2ad86650ad2)) (q (w 0x5420fbc10707e2 0x10fc53981f70986 0xbcc2ad86650cfa 0x54608383f1030e) (w 0x162c32d87b70765 0x7de1658932830f 0x12ac25987f70e46 0x15c41cf423985f2))) (q (q (w 0x61c1ab89eb0c12 0xb2c19741878cfa 0xd9e263872304bb 0xd9c3fb81f7070d) (w 0x2440aa845686cf 0x2a4511844486df 0x108c2dd837513d6 0x55430186530702)) (q (w 0xc041b7853900ee 0x1b2054c43f0606 0x556606844f13ea 0x2240aa83670f61) (w 0x19f431282f90152 0xbfc028878f136a 0x4141b78417024e 0x199440a88f901c6)))))) (q (q (q (q (q (w 0x19bc31d829104e2 0xc0c18081070ab6 0x2f41f8843f0532 0x8e40a840a982a2) (w 0x12020aac0510532 0x6440c587e90f8a 0x6143fb81f70e46 0xb2c262872283ef)) (q (w 0x1c0c14b81f7065e 0xbe421f81550152 0x19bc31d86710bca 0x54408383f10ab6) (w 0x27aa054c0510532 0x10fc1dc83b10b76 0xb2c0ec81f282ab 0x1f142a441f784b2))) (q (q (w 0x1c8c0c8818b0fd2 0x9640c2816503ee 0x12c43d8418b8fee 0x1c8c1658a4903ef) (w 0x1fdc12c818b0966 0xeb414b818502aa 0xe0422c87030836 0x51c0b186c308ae)) (q (w 0x19f41808303087e 0x18ec33885e5136a 0x199440a88f90cde 0xa4413883f10ab6) (w 0xa640a880e3020e 0x1e2a054c0a900a2 0x62e37f873d107a 0x16d4372883d0e0d)))) (q (q (q (w 0x8e6198818b098a 0x6140838b071279 0x20843c342978eae 0xbfc395870d0322) (w 0x41c054829905e2 0xa5c0934191830a 0xbc411c8191017a 0xdbc12e82ff082e)) (q (w 0x18ec148881511f2 0xbcc18183010cde 0x156c33280e30152 0xfc421f810704e2) (w 0x64614c82f902a2 0xa5e4448a450de1 0x8e40c886e704f6 0xdbc20b82f104ba))) (q (q (w 0x19bc31d815101c6 0x23e405482f3087e 0x156c3328291102a 0xc0c180810704e2) (w 0xfc414c82f905fe 0x23c3d381ee8323 0x654259808d811a 0x189414c827b0dca)) (q (w 0x19c42ed8051136a 0x205447c866f0c76 0x544071829104e2 0x2a4539851505e6) (w 0x156c332867d087e 0xa62047c3f1020e 0x19c42ed8625011a 0x29cc28a866f0c76))))) (q (q (q (q (w 0x199433e843f0152 0x23625983f10ab6 0x23e404684c90329 0x19bc31d8291102a) (w 0x19f453982f30532 0x1444da815101c6 0x10fc33280a904e2 0x23608383f10ab6)) (q (w 0x1c3402b8ba50c95 0x644047808d0e0e 0x105c17f82f904ba 0x2a4179836f05e2) (w 0x205447c815101c6 0x18ec14882710cca 0xc04083855b0cde 0xfc421f82990606))) (q (q (w 0x1bc429a86fa811b 0x8445b484b1094a 0x1bfc12c851505f2 0x80c0a3845902aa) (w 0x106417886e70d86 0x205447c836f083a 0xc04337863b0522 0x38c33e8a730606)) (q (w 0x1442ad8665136a 0x58c376843f04e2 0xa6417f8151011a 0x41c1f880a905e6) (w 0x9ec14b808e8323 0x58c37386ff0322 0x2340a3845902aa 0xdbc20e841905e2)))) (q (q (q (w 0x54407180a905e6 0x19f44da863b11f2 0x156c332866f102a 0xc04028810704e2) (w 0xfc421f82990606 0x131437f408d8522 0x141437a408f9682 0x5561e285448153)) (q (w 0x8ba0c8c4bf0df5 0x132437841958ae2 0x23e0c8808f03df 0xddc21c814d0dd9) (w 0x109c202816d08ce 0x238c332867d011a 0x256a0c8c08f0dca 0xbe42f986af0096))) (q (q (w 0xbc4373825b0bfa 0x258440a816d0596 0x64438188e30cca 0x23e046808f0dca) (w 0x23e0478ac10dd1 0x26b20c8c3970dcd 0x234324422f82fe 0x1b94160837a8473)) (q (w 0x1c740f7425d897e 0x97437d89030dca 0x3a40a3832e84bb 0x7a42d382d1007a) (w 0x16cc37782910ab2 0x205441682f9101a 0x1b1447186710cca 0xf44378403d8dd2)))))))) (q (q (q (q (q (q (q (w 0x12dc25584c30df6 0x51c0f2827b8dfe 0x1b9440681c305f2 0x22c05880b7007a) (w 0x1a2433885b30602 0x2054374882d0606 0xfe412e88e30cca 0x23404786c501ae)) (q (w 0x20340e1827a852f 0x2c405b803d0dca 0xc0c34483010116 0x199440a86e9105a) (w 0x19c42d9808d04ba 0x1b1406b83f911c6 0x7445b2427b811e 0x1c0c17886e703ea))) (q (q (w 0x16fc0af80870c92 0xe413d826903ca 0xf4372829701d2 0x70c04580b1016e) (w 0x203417c83030602 0x16cc12e86e9105a 0x238c3328671102a 0x23c36280d707f2)) (q (w 0x11a201cc08d0d12 0xf62f983cb089a 0x5a413481e50e9e 0xf4198408f8852) (w 0xf621481690e9e 0x3fc09080c9156d 0x10a40b4803d0c02 0x2d2a01ec08f09ca)))) (q (q (q (w 0x14cc367881507f2 0x2e4233408f8522 0x2de2148405017a 0x23c0648ab30241) (w 0x5a405b842905f2 0xa442c4808d007a 0x12d4019408f8ab2 0xf142a083590efa)) (q (w 0x324090813d08d2 0xcc438682d10c02 0x2dc04781e5065e 0x23401e842902d2) (w 0xf62ac82910b12 0x23e36582e70dc1 0x2de20083c508d9 0x2ea05cc3bb0241))) (q (q (w 0x3ca05dc27107f2 0x15fa023c0c1008e 0xf1c04340c1930e 0x9760cf887083a3) (w 0x3ec07982b701c1 0xf8410c807b013e 0x866173878681c3 0x9ee215804b0461)) (q (w 0x3d214bc44b0b3d 0x1b0c15d846b0a1a 0xc0c980ec8533 0x2f417787008007) (w 0x21f43ad819b0e7e 0xc01081e9165a 0xc4415d80fb0ace 0x1f9a076c40b0c62))))) (q (q (q (q (w 0x9ec0768a93094e 0x85c00140ed8006 0x1b0c07842178612 0xa6213dc2bb0546) (w 0x21f401084091502 0x1ebc00182bb042e 0xc4438c421781da 0x3b607687af0576)) (q (w 0x2d140cd82e30e7d 0xc596875b01da 0xafc10b878d03d2 0x85e17286fe81db) (w 0x22ec35f83130555 0xa6600182bb02fa 0x1afc0fc82a10655 0x24010827b01ba))) (q (q (w 0x147c36180030576 0x2992001c6310532 0x684004427b808a 0x3b439042998366) (w 0xad4084899681db 0x20ba150c72101da 0xad415442a39762 0xaae17887fa8553)) (q (w 0x1c8413484ad0fe9 0xbac3c642bb8542 0x1c8415486be857f 0x1f9c1a4887c8553) (w 0x1fd415481d30946 0x1ebc150872104d2 0x3b428941d38576 0x10e401242a98e42)))) (q (q (q (w 0x1c8415482a28577 0x26343fe42a3965a 0x2c8a154c2f9062a 0x1d6c39083a70612) (w 0xc2456a43118546 0x10cc0b38a6286cf 0x3f40cd81fc86df 0x184093836f151e)) (q (w 0xb9438087b902ce 0x1a142f883670e7e 0xbe43fd87f50552 0xc543fe85750c9e) (w 0x1d6c184878d04e6 0xe9c3fd88ab01fb 0x1c840e982a10622 0xc243c6419b8546))) (q (q (w 0x1d6a0fec2e70656 0x1ad458142739646 0x1d6c15a82730612 0xcac06f82a684e7) (w 0x75c15a827301fa 0x3b415081d30336 0x1a7c0fe40df8e42 0xa1a076c2f30e02)) (q (w 0x3b43fd40fd8792 0x1d6c0eb82b51156 0x1c840e9819b01be 0x2ec448e40df8546) (w 0xb044478b2d01db 0x1c7439c419b8e42 0x10342ae41d3897e 0x9ce0a1844a83fb)))))) (q (q (q (q (q (w 0xa1e16684030ac9 0x27c2150c9870b01 0x1a4a151c2c510c2 0x19ec0ee42a98196) (w 0xd9e0e4880c8623 0x1cba1b7c2ed0e55 0x197439f43758982 0xe5e504873e8703)) (q (w 0x12d41d7c5310ab9 0xe0438389a10763 0x1cfc1cb83590e5e 0x1c1c1cb83750e72) (w 0x135424043758702 0xe06019838f048e 0x20d21c7c2f30dcd 0x112c52c43978ee2))) (q (q (w 0xb7416d80ff02fe 0xf8434182da82ff 0xdd40e981a68767 0xede25e873883a7) (w 0x74c1dcc72f06ea 0xaa44c441d393a6 0x1a4a158c2b1111e 0x1b0414743bb983e)) (q (w 0x10365d78aa48817 0x297a20ac18f0e0d 0x9fc17286e710a2 0x1c1c08483a68837) (w 0xe9e1ba84c50956 0x103220fc2e70e55 0x129420a440d89da 0x103220ac375097e)))) (q (q (q (w 0xdd409c87070966 0xe3c20a87390e7a 0x2da09cc3a7083e 0x1d021c7c1690852) (w 0x4e61d381390542 0x1caa1d3c16d016d 0x11a2206c3090836 0x103409c44158796)) (q (w 0x1b241b087068273 0xabc1ba884d0562 0xdba158c1390e4e 0x1c9c55d86e70612) (w 0x28c2a543618272 0x14ec30089870d36 0x1282189c64f0626 0x1d04189873d0956))) (q (q (w 0x21344dd82a906c2 0x199433e858f0a2a 0xdd417c82af0562 0x1d0c184872b0aea) (w 0xac609c8727062a 0x26ec4de817d0551 0xac45ed81390e4e 0x180209cc1390e4e)) (q (w 0x28419642a982be 0xcbc154832c8143 0xac630083308553 0x2032189c49f0e55) (w 0x297c189436181ae 0xdbe1fa87348627 0x9fc17983130dcd 0xdbc1ba43138aee))))) (q (q (q (q (w 0x1b9c01e874286df 0x9fc179831314be 0xf609c872906ea 0x2c1a189c7410e6a) (w 0xedc189872713a6 0xf43a0431386ea 0x14ec0608312807b 0x165c13985988183)) (q (w 0xede261873c8627 0xa5a060c3750182 0xeea206c59f027a 0xeee38382c1111e) (w 0x1b220dc6431215 0x46456c4017802e 0x2a94173872b02b2 0x1b409384330e82))) (q (q (w 0x303402388c5009a 0x1c9c05e81630812 0x13241ba40478586 0x107e16581598e0e) (w 0x1cbc20f890d0e4d 0xc3c2e944238812 0x1d0c173872b02b2 0x4e43948735011a)) (q (w 0x1d0420f842306ea 0x101439780c10866 0x5a0acc1630812 0x47419584310132) (w 0x205441682f90242 0x5e09c87290cca 0x1cbc1a383410129 0x2f406083e1023e)))) (q (q (q (w 0xdd400b887e812b 0x5c1458726802f 0x1cd44bd80950852 0x3d406780fb0272) (w 0x5e0b180bd02b2 0x3bc023841f0e5d 0xd4c4b64047802e 0x70c0e48499025e)) (q (w 0x1894416880d05f2 0x2343328743102a 0x4e4394887f07e2 0x3cc067873506ea) (w 0x10a42188aa5008e 0x1c1c0ac80bd02c6 0x5c16187270596 0x11e09c8a16802f))) (q (q (w 0x3cc026806d024d 0x1cbc1a08347008e 0x58c00b80c107c2 0xa3a00bc159017a) (w 0x1c9c023c0c903a6 0x2563c48738809b 0xcf400a801101d5 0x563c487068023)) (q (w 0x1774000818902f5 0x1abc0968371058e 0x26640a8271101a 0x2da077c4d313c5) (w 0x1c1c1e286170e9a 0x12f425f873d0e5e 0x3d61ba84b7094a 0x109c07dc61d016d))))))) (q (q (q (q (q (q (w 0x11b422381d0823f 0xa5a096c6ab08ce 0x106a041c083062e 0x1674225807b026e) (w 0x165a039c08300e6 0x2a9426a86490896 0x20e18c85810ed6 0x135404180730935)) (q (w 0x1604324876b154a 0xa5414e40738a76 0xdda041c8150c4a 0x1cc15041598326) (w 0x1cc11c874280e7 0x1cd409c872906ea 0x2a941a8872a80e7 0x21443b586e705ca))) (q (q (w 0x192404687430b02 0x1cd409c872906ea 0x52039c0730e4e 0x1c9c01e873d098a) (w 0xdd407a87390e3a 0x1c1a00ac0730e6a 0x1cf426284b7012a 0x1cd40398727007a)) (q (w 0x134373403d86ea 0x16cc56086c9140a 0x4e439480150ce2 0x13601e827f0e6a) (w 0xdd400a887f0e69 0x7a40d3891c812b 0x11e023803c81eb 0xf9c30484b306ad)))) (q (q (q (w 0x11042d3829d13da 0x1b9c51480af0166 0x3d4383811b008e 0x2b456086c901ae) (w 0x205431285b30c76 0x1994338866f009a 0x541f8803d012a 0xd7439a80730e82)) (q (w 0x4e4394872d0d22 0x1324397401586ea 0x1c9c1dd8375002a 0xa82023c2f3007b) (w 0x1cbc02387410986 0x11e3738375002a 0x1662026cbe90d25 0x3043974095861e))) (q (q (w 0x541dc40c1802a 0x1341a788e682f7 0x11c0608431154a 0x5ec01e8a610e56) (w 0x543978375076e 0x124c0bc8474809b 0x8cc1b9865b032a 0x22406985690b1e)) (q (w 0x17cc357829b0e86 0x11dc02682f9061e 0x199c40a867d02f6 0x2984395855b0cca) (w 0x5c364803d04e2 0x1ca4348874106de 0x5439783750272 0x1dd200ac073008e))))) (q (q (q (q (w 0x343a8401781be 0x1dd201ec745001b 0x11e17c83090756 0x1b5a026c96b13d5) (w 0x1dc4240407382a2 0x29605283ce8183 0x203a069c43d143d 0xe437b413985ca)) (q (w 0x137a0bcc6eb02a3 0x5ee00a85831536 0xc4a0c4c2eb0029 0x7a41bd419389aa) (w 0x69e5458034832b 0x16ba038c0710e75 0x81431141d184f2 0x99400a41d38122))) (q (q (w 0x94e129868a8473 0x52132ca090e95 0x101c3a5429584c6 0x101c52783108543) (w 0xb1e2ae865d0e12 0xb1e16384c70eb1 0xb1e163865d0e11 0xd0632e84c70e11)) (q (w 0xa862ae82c70541 0xc0c29c85a71461 0xd061a08264858f 0x20221a3c6970029) (w 0x1574132835d096a 0xd4632e89a10e12 0xd443aa84a704c9 0x1e3405c833086a3)))) (q (q (q (w 0x2cac1d589e105f2 0x2b40a3814f0dd2 0x35c4c980e701d2 0x19ec2978751087e) (w 0x1d142ae83ed0806 0xb3c365803f1342 0xd4432e87090abe 0xa843af83410eb2)) (q (w 0xdc205cc2650ab2 0x1d42073c2050122 0x99605c875b07f2 0x164c2a9818707c5) (w 0x19f431289eb01a6 0x12f43a54187887e 0x1e2438443418eaa 0x1104094845886a3))) (q (q (w 0xdbe165856a8253 0x1fa0a2c145010d 0x1f404f807f9176 0x153402c83cf15a2) (w 0x27e0d5801480b3 0x1ec20d5c46f0b89 0x13043f443719412 0xc443b6437186e2)) (q (w 0x1f9c1bac1c91412 0xdd42b687f486ef 0x7240e183770976 0x1c6200807086eb) (w 0x3a422988d30a79 0x18ac03883f307d2 0x17ac2f6861b0b9e 0xc3c3c682790536)))))) (q (q (q (q (q (w 0x166c06b85150b2a 0x1fd426387d50f5e 0xdc01a83530ada 0x7ac0f683750386) (w 0x35c1f540718392 0x233438e875a83d7 0x10e40f5862d0bde 0x1f543d7803506a6)) (q (w 0x7242b687f5098e 0x1c603881c306ea 0xb9c3ad81b50311 0x1c0442888710ff6) (w 0x3a408d85a3029e 0xb431685b312a2 0x1ebc2c481ed038e 0xfcc038829301ae))) (q (q (w 0x15b43fa84c70faa 0x20140e183750392 0x7243ea803506a6 0xe5455140718386) (w 0x1c44358401025a 0x1ebc01b8149025e 0x7242b687f5098e 0x1d6a038c1c306ea)) (q (w 0x30345c7870105e6 0xd455183430ff6 0x1ebc03886df025e 0xdc2b687f5098e) (w 0x1c60e481c306ea 0x3a637884c70dfd 0x70c01a867b00e1 0x68c00a40718392)))) (q (q (q (w 0x68e17880148313 0x6d64208af10ff6 0x1c7443581c78eb6 0x28520f5c4c70f5e) (w 0x1fd458d847f06aa 0x7ae0e481c303d6 0x1fea149c84110d5 0x1fd417883439156)) (q (w 0xdd60f587e70976 0x12ec3fa82f50685 0xe3a1a1c1eb0fce 0x139416186df1782) (w 0x3fc1584377857e 0xbfc3c682dd0222 0xbfe3fe837705f2 0xbfc3fd8a3b05ad))) (q (q (w 0x1fd403883430e02 0x1f9c26087af0976 0xbfe1ba875b03d6 0x153a1a1c5830ff5) (w 0x2a8c30083bf0732 0x26c043437781fe 0xddc09581190a9a 0xdde07f8601024e)) (q (w 0xb644c282850305 0x1394082833106ee 0x2c921bbc0ff0c02 0xddc34f81650232) (w 0xbac3c680ff0c02 0x48c26b8bcc8233 0x9b41e481670a9e 0x46415f823705c2))))) (q (q (q (q (w 0xd0a08cc75b0686 0xbfc08c870105ea 0x1fd40e481c306ea 0x1f9c26087af0976) (w 0x24ac43e411983d6 0x540e18b8316aa 0x145d8828e85c3 0xcc40a1832285ff)) (q (w 0xfcc1e286ab004a 0x1b7c06b85e707da 0x229414782c3015a 0x1e343fe82630522) (w 0x21f40c182010faa 0x540e18b8305fe 0x13043d7811905c2 0x7ac3f384bb0fea))) (q (q (w 0x1e320c1c07103da 0x1a0417386a90d0e 0x1f5413889110bd2 0x5c20f6c2631416) (w 0x4d416b83c50146 0x1404196805b0a9e 0x27a40f687fb1146 0x98c14880e305a2)) (q (w 0xe0c3c6405b8eb6 0x54179870105ce 0x16c36f88ab0ff6 0x46400a81830eb6) (w 0x12ec26087f50f5e 0x7a43fe81eb0fce 0x201202dc0710392 0x16a038c7950aae)))) (q (q (q (w 0x70c3f8405b9412 0x16e02d81198392 0x1f4c3d2835510c9 0x16c26284c90386) (w 0x16c25f87cf0392 0x7ae50a89ca8307 0x2d043fb89c110d5 0x7aa0f6c05b098a)) (q (w 0x1ec41ac80790256 0x13240e181ed15da 0x4620f6c1c900b6 0xb9c02e41199682) (w 0x21ac38e875904c7 0x13140f6811915da 0x70c2b6411980b6 0x16c08c896f0392))) (q (q (w 0xb5e04680b683db 0xb5c212835515ad 0x1fac04683c50c2e 0x4644b78afd03da) (w 0x70c02d84bf0306 0x80c3a9405b8392 0x5208cc1670d3e 0xf441ac418389fa)) (q (w 0x520e1c1090a4e 0x229400a40f781ee 0xb5e5d78ad683db 0xcb2170c6390029) (w 0x25a457f42ff8c9e 0x214a1aac0150687 0x2294535437585ca 0xd0a1bbc9bb055e))))))))) (q (q (q (q (q (q (q (q (w 0xdd436743438612 0xd0e1bb86cb0686 0x135c56282e90d9d 0x21443628ae30b02) (w 0xd0e2c18343002a 0x521bac3970d89 0x2343eb437790e6 0x516101814486f7)) (q (w 0x521c1c2c30c81 0x13d43e8439797a2 0x121c1c18b8c876f 0x35c37b43b9868a) (w 0x99436543bb8d8a 0x88e111801484cb 0xf4617882ef0e05 0x520acc15906f9))) (q (q (w 0x295c48e42038406 0xcaa1beca7d13de 0xbc400a88770232 0xfae17887f687cf) (w 0x1463b980510fa5 0x20d20e7c1cf0eb1 0xb9c3fb441b94ae 0x21443c582c10eb2)) (q (w 0x15c2f0867e883f 0xb043ac81a30847 0xb4c02e88470fee 0x17421141a3883e) (w 0xb9c3c5441f85a6 0x1fdc20d81328847 0xf9c3ac413390a2 0x4cc3c5890d061e)))) (q (q (q (w 0x4ce0d188510fee 0xbc400a841f0845 0x1fdc35380508347 0x1fd409987f90346) (w 0x10b42c140518cba 0x73c0d187f700a2 0x5444e875880a3 0x14437f82e905ca)) (q (w 0x85a099c2c10f16 0x1d620d1c78b00a2 0x2592099c1a30266 0x5443b82830412) (w 0x27f433882ef0bca 0x1d642ec8271016a 0x1fb4110837d0b0e 0x1dcc16980510dfe))) (q (q (w 0x19743fa81330382 0x1fdc1be83c28347 0x14602886ff0346 0x14436e81590265) (w 0x169c163829e80a3 0xc240f141338236 0x68e130801482b3 0x520e7c25f0029)) (q (w 0x6cc00a41b7836e 0x6860d080148367 0x520d4c1a90029 0x13c400a41e38a06) (w 0x8861168014842f 0x52112c2250029 0x142400a422d8a16 0x1a6034801484bf))))) (q (q (q (q (w 0x52114c2290029 0x8540364227844e 0x6f610a81bc80db 0x5212dc25b0029) (w 0x19400a4207840e 0x98610a850e80cb 0x52141c2150a21 0x13dc00a42d389ea)) (q (w 0x826104801486fb 0x52128c2510029 0x80400a421b8436 0x18603080148403) (w 0x521e1c8b10029 0x233c00a43e79152 0x107e47e80148837 0x52211c9690029))) (q (q (w 0x195400a4427925a 0x10b645180148857 0x5221dc68f0029 0x246400a44418bfa) (w 0x114e4148014889f 0x5222bc6a10029 0x20c400a446b8d46 0x1236345801488eb)) (q (w 0x52248c8af0029 0x28cc00a44939036 0x15e02b80148933 0x520b0c1610029) (w 0x208400a449b8c32 0x132e4c58014894f 0x52267c8a70029 0x2d7400a44d19706)))) (q (q (q (w 0x7fe10a81fe89a7 0x52241c4830029 0x2d8400a44e797aa 0x13d65ba801489e3) (w 0x5227bcb0f0029 0x84c00a44fd8f32 0x14063d580148427 0x5202fc05f0029)) (q (w 0x20400a43a5874a 0x140e50880148103 0x52282c8230029 0xbec00a44138826) (w 0x4c6098801485f7 0x452283ca9b0029 0x104400a4115842a 0x142642780148823))) (q (q (w 0x52285ca3f0029 0x93c00a4097812e 0x11ce10a8472849f 0x520dcc1b90029) (w 0x2d5400a439b8736 0x2fe05f80148a1b 0x5210ec21d0029 0x2c8400a422b8456)) (q (w 0x144637980148a1f 0x52289c6870029 0x18f400a451b96e2 0x147e36a80148a3b) (w 0x5fa293c21514bd 0x2e3400a417f842a 0x9ee13d8014842b 0x52129c2530029)))))) (q (q (q (q (q (w 0x210c00a42998532 0x46608c80148a63 0x52299c8550029 0xedc00a4145828a) (w 0xee61dc8014876f 0xa3a00ac1570029 0x55e1f380090366 0x14d6286839b0011)) (q (w 0x102a29ec2ed0f19 0x12d43d8440b8532 0x243608aee8a8b 0x154e0618a6a8aa3) (w 0x1bc2205c4910815 0xdf456b45378a6e 0x155e1f3800886fb 0x53c42485d11409))) (q (q (w 0x9f614c827c8acb 0x722b3c0510e3d 0xc3c591456b85e6 0x28243d445718ab2) (w 0x1c6a188c311096a 0x2512188c3110cba 0xd7424e43c98792 0x19741ae835903ba)) (q (w 0x1fe03f81f883bb 0x15120fcc4b50e35 0x2eba24ec35d05e2 0x27ec24e89b112ce) (w 0xa544b383b503f2 0xb340ee835d064a 0x2cfc2a341f98abe 0x2bdc0fc81dd0622)))) (q (q (q (w 0x153c1c4847e893b 0x7e4188849d09f6 0xbac39141dd83ba 0x77448282a083f3) (w 0xc4c1e5854c83bb 0x166418c86430c02 0x1b4c1b082a08627 0x114a1b0c2cf058a)) (q (w 0xf743d8857105c6 0x14dc24f869f0f1a 0x173c2548c030622 0x15643d283610bda) (w 0xb3c369812514a2 0x1d940e482c50542 0xc4c01881dd0572 0x2092150ca090abe))) (q (q (w 0x7760ee82a11412 0x26c2150c189094d 0x9f405c431183c6 0xd8617382eb0627) (w 0x20021c4cb890dc1 0x5bc22d43dd8a76 0xbc405c445b8be6 0x127e2a28722893b)) (q (w 0x129e39284b50f65 0xcc227dc3f714e1 0x15c617c82b30232 0x15ce2af82cd0125) (w 0x278437282950ae1 0x1c8c17982f10756 0x1c9409287170ae6 0x1c2c41d86c703ba))))) (q (q (q (q (w 0xb1405c82cd0572 0x9c400e45718abe 0x151c4a184528ae7 0x1bc217dc29505f6) (w 0x15c437d8a090982 0x35c01f85ca8b17 0xbcc3704593816a 0x300c0f887a48b3f)) (q (w 0x2d448a85e30b9e 0x1686177853283e3 0x49441d81f10b3e 0x157c16280b90ae2) (w 0xbbc57587e883e3 0xb1405c81f105e6 0x141c0dd41f18abe 0xbcc1778777085a))) (q (q (w 0xae416280b903e2 0x6ee2c58a090abe 0xa820f8c2f30a89 0x2e415c826f05de) (w 0xb345048359058a 0x7c22c5c1bb0abe 0x2e42c582ef06ee 0x157c5048571058a)) (q (w 0x14dc1d741f18376 0x6ec504835903e2 0x15c42af82cd0572 0xbc40c182fa8377) (w 0xd9c2f4868103e3 0x15a44f082b3075e 0xb1405c82b9024a 0x28241ac81bb0ae2)))) (q (q (q (w 0xbee06b855f059a 0xae417d8545075d 0xd640dd824d0ae2 0xbee2af82cd1412) (w 0x1e921bbc5591645 0x15c415c82fb0762 0x157c1668a0906b2 0x9bc17882a085f7)) (q (w 0x77417d87ff094e 0x93415c82c50172 0xb3450483590376 0x7c40e2426f8abe) (w 0xebc0e483ef16be 0x1b4c370843f0ad2 0x77413786e30dae 0x4142b98571024a))) (q (q (w 0x14ec15c82c50172 0x28241ac81bb049a 0x742af82cd1076 0x157c15c81bb020a) (w 0xdc42b841258a76 0x6ec4288125824a 0x157c16280b905e2 0x2b5c2188500838b)) (q (w 0x184129820905b2 0x4643a784530be6 0xb1405c82e70566 0x6ec0e282950abe) (w 0x10cc2164125824a 0x4960dd81c5024a 0x28520ddc42315ad 0x2f620e2c47f0256))))))) (q (q (q (q (q (q (w 0xbbc57541c98782 0x643ff84ff0e0a 0x1dfc25f872483bb 0x3140d2865683e3) (w 0x1c92062c705106a 0x1ff43af877f0c52 0x1d7a0eec1dd024a 0x6241cb424d8032)) (q (w 0x84c24882d084a7 0xa540f481250bfe 0x2062109c031012a 0x19bc31d8a290872) (w 0xab40f783fd0ab6 0x84c1428a7883df 0x190c18b832700c2 0x1aec168833f0632))) (q (q (w 0x12cc018809503de 0x7740718125052a 0x49a0eec29103d2 0x12fc38041ef80d2) (w 0x84e25d86ff024a 0x1c42137c8630855 0x15c26942858972 0x2b5c10b84fc8543)) (q (w 0x21f4032811d00be 0x58c02b82a1162e 0xa8609286df0f1a 0x574101830b0201) (w 0x4064b082f10d86 0x114a00cc1510031 0x620aec2f10202 0x404215801d061e)))) (q (q (q (w 0x1c0429d896105e2 0x660ae812505e6 0xbcc10b81e30de9 0x23dc073410185e2) (w 0x199433e8443073e 0xff44fe866f0c76 0x11120aec33704ea 0x16b432980990396)) (q (w 0x39c04880770002 0x2dbc21e80d3046a 0x19f41fe844302ba 0xfec2e680ea8003) (w 0x24612d851280ef 0x3a204cc3590701 0x197437281251412 0x3a61ac824681a7))) (q (q (w 0x49454583d50c19 0x1dc44de415d8ac6 0x5460a887048397 0x5960b282030421) (w 0xb5a061c0c302ad 0xb4c37a421189da 0x2754284423584be 0x197c11a850e84eb)) (q (w 0x68c11242ad84a6 0xf9a16bc2070ea6 0x143c243865f07b6 0x1bb4175823513aa) (w 0x8d612189610dd2 0xbc4156839b15bd 0x1baa121c6e912c2 0x1bdc3b88039137a))))) (q (q (q (q (w 0x1c1406987010486 0x116c1544039846a 0xe45448702846b 0x137c05485868487) (w 0xe612180390e06 0x2dc37884b1067d 0x1bd421283150d56 0x294406987011132)) (q (w 0xcfc492856c8153 0x238c33288150952 0x34c38080a90dd6 0x1bac13c80390df6) (w 0x12a419f42438152 0xab601c86fb061e 0x90e15682430dd9 0x1674156c4a50061))) (q (q (w 0xe437d80d30e02 0x23643a6812c85f7 0xed2096c401078a 0xfe41f4812d1666) (w 0xbec21c86f70776 0x1994312836f0d8a 0x1c0405486eb11c6 0x90c372826901a6)) (q (w 0x101416580f8825b 0x9e414d80cf0776 0xc5c32186ed0d56 0x1b9409682f9061e) (w 0x205405486eb0486 0x34c38088e30cca 0x3e616081948153 0x1c0c51d87a30b05)))) (q (q (q (w 0xb040ee86e4825b 0x1ba412781910d8a 0x2a409682eb0b12 0x7420cac0d30e02) (w 0x226418386eb08de 0x1bec47186670dea 0x2a406987010072 0x1bb20e8c12d0ade)) (q (w 0x114a04ac1d1012a 0xa5c3b5813707a2 0x254054830f0b3a 0x1bb4173812c812b) (w 0xabc0c84095812a 0x4b40ca82eb0dd6 0x103444641958dd2 0x2540ca86ed061e))) (q (q (w 0x34c38082ad0152 0x5e204ac0390df6 0x1ba41758191055e 0x1c14069870105ce) (w 0x542054c12d012a 0x5460698701012a 0x26ec5ee80210379 0x1bac18482af137a)) (q (w 0xbc437480f902a2 0x4b405486ed0072 0xe410986fa8043 0x1bb418481788323) (w 0x1c0404a87050152 0x4042a4417981a6 0x75c0b880270146 0x108c4998a830baa)))))) (q (q (q (q (q (w 0x13640c782b50006 0x1ba40bc81510dd6 0x1bb40c886e501f2 0xa5404a812d0152) (w 0x1aac22940218042 0x8425b86fe812b 0x34c38080390df6 0xb2c16187088043)) (q (w 0x1c3416087468073 0xbd413e40a3901e 0x34e48287fc8153 0x8207cc40b0041) (w 0x7c4069410182d2 0x20d401040d38fd6 0x160c5448b04825b 0x324010415181a6))) (q (q (w 0x31606280d282d3 0x1ffc06282f50a69 0x3140828a4102a2 0x8f2062c1510ffe) (w 0x1e4c062875f05de 0x932069c0c50ebe 0x8442887ff018a 0x10a401040c581a6)) (q (w 0x42608481a681a7 0xbbc0a8c8510041 0x64602b802082f3 0xdf20cac2cd0121) (w 0x2f401041a7845a 0x15e02b8008817b 0x1ec20e8c1890011 0x12b438841d7895a)))) (q (q (q (w 0x84e1a2825283e3 0x8b638883f50e2d 0x159c0ae8a0903e1 0x11cc4e741f1824a) (w 0x53c1f9841710ce 0x1b1c3248583087e 0x214401085750592 0xb140f8871704fa)) (q (w 0x29ec32541f1818a 0x7e211eca39169e 0x9f20f8c27d03e2 0x64c13041f985d6) (w 0x7e439185810ed6 0xb144f8823d0806 0x1e340f8827d024a 0x8bc32541938ab2))) (q (q (w 0xa2c48682890196 0xa3a0c9c2c50326 0xbac386830f02fe 0xbd401087230192) (w 0x17c0f740c98e46 0x1a7c57c89b10c96 0x81c104888d020a 0x28a202fc0630406)) (q (w 0xc3c02f80211306 0x27f4337863b07fa 0x17e0c987210d8e 0x1c340ab82ed02d1) (w 0x17e39180c900be 0xabc38581070e2d 0x3262f982de80c7 0x9fc02f80630189))))) (q (q (q (q (w 0x159a02fc1930e42 0x41e3908063824a 0xbcc38685350e11 0x13c20bfc2ed05ea) (w 0x6a411141ef8352 0x95419541a98372 0x2e43ad41b98596 0x7e60b6894683e3)) (q (w 0x8be25284b30e35 0x139415080e305a1 0xbcc17380210f1a 0x8f613f812505e2) (w 0x1ec2121c2cd0e61 0x130c39187e90f12 0xcaa126c4c5096e 0x32c331424f84b6))) (q (q (w 0x80c355808084a7 0xa6e07183fe852f 0xab615b80430461 0x1324164c6490f61) (w 0x15a4026887e85f7 0x131425f8800809b 0xc2e04687ce860f 0xab432c43378ede)) (q (w 0x2f12156c40902c6 0x182c0a581290c42 0x2fdc0b98357005e 0xb9c182402f887e) (w 0x514330414b8bf6 0x4640ef80890892 0x35417387870b5a 0x1b64178802f019e)))) (q (q (q (w 0x1ac43d480c5055a 0x81417c876f0f9e 0x16cc31d821f0d52 0x145401086250cfa) (w 0x1dbc33286710cde 0x10fc43f804d05e6 0x15a43e783f1011a 0x12cc26483070fd2)) (q (w 0x13606284bf098a 0x1f9436c8075066d 0x22606284bf098a 0x26ec4de80cb0379) (w 0x28a420b87e90a2e 0x1f3c250843f1092 0xabc55d8021029e 0x25e425f84b3066e))) (q (q (w 0x38c2ac81e9009a 0x27f4337863b07fa 0xa52026c0c50112 0x84044c88105ea) (w 0xf1430e838f016e 0x1343f286490fd2 0x12fc25984c90f52 0x584327404d898a)) (q (w 0x1dda06ac2950f82 0x1320a2c7d7011a 0x58657684b30422 0x2d043ac82f1076d) (w 0x1340b0886b0e3a 0x20444e64161898a 0x1a0dec86b02e7 0x7ac1a5812b014a)))))))) (q (q (q (q (q (q (q (w 0x1ec417d89cb09f2 0x1340b081bd15da 0x132425984bf098a 0x12d45d487ac800f) (w 0x13043f3404d83d2 0x2963b681250f5e 0x1c05281251635 0x6f60c084da82c3)) (q (w 0x1e320efc1c50df1 0x7ae01082e70a62 0x5840ef421185e6 0x1c05281250a42) (w 0x1ebc26387f482c3 0xab6169850e83bf 0x7a40ae82b90131 0x2940b0804d03be))) (q (q (w 0x115c4384099800e 0x586504809882bb 0x2dc01080890ff5 0x18741e2838f023e) (w 0x2af433e8ab88113 0xe542be8aa30cee 0x47e26e8569082e 0x15543bc860117f5)) (q (w 0x4643c6430589ae 0x840f882e70422 0x20542d981328233 0x2bc18186370c7e) (w 0x15941d58a290166 0x108421f83f301ae 0x1c0b088aa815f 0x12ec14987e68167)))) (q (q (q (w 0x26400380b30fea 0xbc40f840b382c2 0x23a443887710423 0x1f9c43580b30ff6) (w 0x1c04c87f50976 0x2c6c435429382c2 0xcfe55d8020860f 0x4ac26b83051359)) (q (w 0x1a7c1948634860b 0xefc1cc890d17ea 0x1e3408f83050506 0x2c7417a802105d6) (w 0x1f5458e82110ff6 0x31404c8293060e 0x58400380b30ff6 0x11f401485bc823f))) (q (q (w 0x11c4068829d0266 0x18b420e839d0bde 0xbc2be820f06e6 0x18dc32286770236) (w 0xc0418180830b92 0x1dd402d83ab01ae 0xbd401082111576 0x1e741ae84eb031a)) (q (w 0x1f9c29d85690d7a 0x1fec04c8293060e 0xfcc062843f0166 0xa60b080070faa) (w 0x106420e84cd0751 0x11540948aa302a6 0x15241d683bf08b2 0x164410289eb0a2a))))) (q (q (q (q (w 0x189431386370d02 0x10fc2b486bd0f3a 0xd3420f402f87e6 0x28a40108abb00d2) (w 0x152428a81870c6e 0x123c551837f077e 0x35c1a987750a5e 0x1e741ae83e507c6)) (q (w 0xbc1f9843f060e 0x7a43ea8029052a 0x2cc3fd8099018a 0x58400386df0526) (w 0xa840104029823e 0x1dd402d884505e6 0x58416182b703e2 0xbe07180c5000e))) (q (q (w 0x1dd4150805b1089 0x58404c80c501aa 0xa400c80e3000e 0xa4c06287d5087e) (w 0x58400380b30ff6 0x2fc0f680088033 0x1fec017801903e2 0x10fc01482930166)) (q (w 0x3140b080070faa 0xa456082108033 0x1c05987fb0032 0xe0c0e3401982c2) (w 0x1fd425d87e710d6 0x2240b080070132 0x26400c800702c2 0xd945c781c68053)))) (q (q (q (w 0x1fd425d87e710d6 0x6420081e90112 0x58400380290132 0xa615581f08033) (w 0x12bc3f383070fe9 0x2640b080190952 0x8ec1544007800e 0x163a00cc2af0d36)) (q (w 0xbe42f983250792 0x2260938020805f 0x7e204cc97b01e5 0x67432c40b384d2) (w 0x34610484da817f 0x1a6206ac0ab044d 0xae015802d101a 0x21c2016c379175d))) (q (q (w 0xed2079c1df165e 0x3cc183811f8a42 0x47c00340f3800e 0x6d443540079682) (w 0x3cc0f8800703be 0x2f6c05082a6800f 0x49445540a1855e 0x47e217851a81e7)) (q (w 0x49e3ce81250f35 0x4a636f81250db9 0x15e01080c700ad 0x4ce35e81250d71) (w 0x1eb20b0c20905bd 0x7320c3c7af024a 0x2bf4052409b8136 0x6760928980814b)))))) (q (q (q (q (q (w 0x25e20dac0511329 0x32c54e41c78172 0x77e13e84d0839b 0x5ca0fcc34103e1) (w 0x49458e417388ee 0x8ee0018a3c844f 0x1a92149c1cf09e9 0xc0f3429d84d2)) (q (w 0xa9e02883cc8543 0xb5a0c5c2950315 0xfdc2c942a98312 0xc1620483a085af) (w 0x39a045c99f0115 0xc7406240e78886 0xc762ca80c4860f 0x312018c0310189))) (q (q (w 0x14ac06243418a46 0xc5618a80c4869b 0x312187c30f0189 0xc5c06241498292) (w 0xc6618c80c4862f 0x312190c3210189 0x4bc062431f863e 0xd4e22380c4825f)) (q (w 0x3121abc59d0189 0x166c062436f8b32 0x3162cb80c486e3 0x9a1bcc5890899) (w 0x162419140278b12 0x43e08780208647 0x8207fc0ff0041 0x44c0104117822e)))) (q (q (q (w 0x44608880208227 0x821bec4310041 0x10cc010406980d2 0x58e0b1802086ff) (w 0x820b3c1670041 0x31c010410d821a 0x1960328020818f 0x82030c0610041)) (q (w 0x484010415b82b6 0x48e09180208243 0x1aa010c11d0041 0x41421b406b820a) (w 0x4160828170823b 0x147a0b8c34d06dd 0x9cc0624381842e 0x18945f3427386de))) (q (q (w 0xe3e18383568707 0xb7a1cbc1690515 0x34c1f0439d81fe 0x644004439f817a) (w 0x48c10d82de8743 0xebe03080888437 0x1d521d8c0610245 0xcd21dac1f1094a)) (q (w 0x156a1dbc2cb02c6 0xb8c0f843bb8cd2 0xafc3fd43bf8f1a 0x4b608e812c857f) (w 0xcc09683c506b1 0x4b62a68b8902fa 0x85c15f88030775 0x44416f8ad7024a))))) (q (q (q (q (w 0x51c23082c3023a 0x151c20b8331065a 0x9145c4854d075a 0x4760c0812d03c2) (w 0xdba096c3c506d9 0xc541b8417d862a 0x940a0862e8303 0x18042a1840502da)) (q (w 0x1520a0c16d066a 0x7862a681fb0796 0x9aa0fdc395167d 0x3141b7845d0286) (w 0x50e1e28868818b 0x91618c8317010d 0x912135c1010669 0x924013807f0096))) (q (q (w 0x1fe26a80d88097 0x14ba124c4b30e45 0x2400d812d06b2 0xf5c1e9821f051a) (w 0x36403f82af07b2 0x36629780d88037 0x14a08ec3910239 0xf5c0968053860a)) (q (w 0x9408e8af5000a 0xf1430e81430802 0xe5406c803706b2 0xdaa002c01b00fe) (w 0x100457a802500a6 0x29dc0f0401b878a 0xb0413481af17be 0x14e0928520806f)))) (q (q (q (w 0x126416082351115 0x1406980530e46 0xdc5c840d98c92 0x3640cd8679045a) (w 0x137420b812500a6 0x50201bc00500fe 0x2b5a01bc0370586 0x2b3c00d4053842e)) (q (w 0x153412c86ab16d2 0x6e2008143078a 0xe54324888b00a5 0x3661b7830f01a6) (w 0x1603f801b0009 0x140f882f1044d 0x6e09286490ff6 0x89c00d80370421))) (q (q (w 0x6e32481250ff6 0x192415f830f1579 0x4941ca8aa3044e 0x314391401b8036) (w 0x135406982f50c92 0x14c32483950506 0xe54029407f872a 0x1fa029c0d305ea)) (q (w 0x6e0fd801b15fa 0x14fc00d83c51101 0xdc3ae401b81b2 0x34c24c801b05de) (w 0x1d7200dc64900a6 0x6c24c800505de 0x6e06980530c92 0x55416083870f61))))))) (q (q (q (w 0xbbc445875d046a 0x1f2409580d30036 0x192409287fb084a 0x1fe26487b0806f) (w 0x942a583790639 0x7c04440c58036 0x3661bf8586803f 0xe7a067c0cf1679)) (q (w 0x2e7c044401f803e 0x6440328674823b 0x2e720a0c089025b 0x80c16d4143911e) (w 0x786172878e82ab 0xcca0fdc4c30f61 0xc41b7422d862a 0xb8c399875c84b3))) (q (q (w 0xb0e41d87fa8507 0x8c40b581a30655 0x1e2182c315056e 0x1eba03cc12f037a) (w 0x2c440da87e70972 0xc5e25f8722837b 0x9621b5c345089d 0x110c0e9436d848a)) (w 0x199433e866f0c76 0x3a7 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,11402871254802262893046871084547227924856892986066398350491585606808813572),(1,12282306713),(2,8892398118149215920224),(3,136354810757161),(4,1327236),(6,6641399890215078125620),(8,802269773511268712308472545305),(10,139100435169324),(11,136347495350312),(12,132503433551968),(13,132507057758304),(14,100063074762780),(15,4624934148539240101460451114352668),(16,720660612707876892),(18,999917878492004448),(19,1076488965479981159),(20,1135043457619787821),(21,170436516552711),(22,16175112397),(23,945859035211113719407527846010),(24,132507191197798),(25,15973531750),(26,13288915046),(27,8892326007222219571245),(28,101715093651496),(30,6715425560590312808500),(32,46528334626506629496075075208148549636),(33,7969822190145161535621),(35,614075992593089521590314131481),(37,4848075308944131897461614602035303),(38,131954817949737),(39,263409273149520001425987293320215844521810597800779782),(40,16107511920),(41,1085497817156264032),(42,900803498022609028),(43,102814336778268),(44,4888650034391832615484623940280417),(45,3691323431),(46,131957301051450),(47,76169152746272812272721960),(48,79724055724060),(49,16711024680),(50,77524495597596),(51,819754649326493750),(52,112709404557340),(53,918813498284212253),(54,918813498284212269),(56,302086991847196984601066487833),(57,5608382222087343235096),(58,16174735513),(59,279803768724151286813908172808),(60,71335294218790557849731174),(63,1135017065582633001),(64,74960411398609117427990572),(65,1022566885453503855631052095510),(66,104466155479209),(67,11678236816),(68,990879888884989980),(69,5679312400108075778818017776025620),(70,572023679639806007),(71,1135006072344895512),(72,842274296730222636),(73,139104395526184),(74,1085471975478657068),(75,104465752727596),(76,65288709594693968510222472),(77,131955422724237),(78,60453080143750191348121732),(79,125905424130092),(80,12752183477),(81,837771239409123357),(82,15302459433),(83,11363442076524398977029),(84,136901345386525),(85,100067035111527),(87,21104029974472660134309260254442102790),(89,132502493798496),(91,1085488469965537376),(92,16711581748),(93,4464503913093844607001),(94,10268876828),(95,8412530542063916187748),(96,15839568053),(97,12147957804),(98,4888607949267085675261728170164320),(99,10000310300),(100,102815746965648),(102,810731505810702365),(103,12618253059788175581271),(104,1071986469458370604),(105,14831845404),(106,584362711161498060632718368812),(108,16980475932),(109,103367843486943064868970521),(111,136351723749416),(112,594277717746996138682736648340),(115,65139920545477648263511426641215291398),(116,900819992307867750),(118,9150400305012231389304),(119,227056601096242),(121,16980516984),(122,99517144924204),(123,1058471819668267052),(124,12147064860),(125,1085488469965062240),(126,8892235959972576501900),(127,102815008776220),(128,10805313564),(130,5940563244048148340765),(131,92367030714408),(132,1121497474567315558),(133,131407411535974),(134,88521089130524),(135,88521089064988),(136,121506840666140),(137,85222151528476),(138,71637009133337703737630765),(139,121506437898268),(140,74961518194216101491343388),(141,84628386437713650757320721),(142,68916889258313776574398492),(143,16980221996),(144,990879889287708700),(145,990879889287643164),(146,2040049),(147,8053981251),(148,83570937692184),(149,132507192090726),(150,9298001263803823915036),(151,131407411134566),(152,102816619372588),(153,8053981191),(156,12482682909),(160,623988277619713404033701347356),(161,9297987774998195118204),(162,9297978738109106298977),(164,131403384602726),(165,119688268111623182579253278),(166,1720444882952609847),(168,2072604),(170,104466155429932),(171,12147916844),(172,842274297670336615),(173,10805829660),(174,15369576492),(175,10805829728),(176,1058450378587324460),(177,10805780508),(178,596744529811860000707575595052),(179,10805714972),(180,12147925020),(182,10805780576),(183,10805715040),(184,132503903264894),(185,130307496837232),(187,1080962874736189492),(188,16978976813),(189,16978903068),(190,15973408894),(191,92367365668893),(192,14899667070),(193,132507057823788),(195,109959216758856),(196,125905155678252),(197,8117364591142791118876),(199,102816619503718),(200,102815276302364),(201,136901345738792),(202,1121499122894635052),(203,124825391300854247319855129),(205,136351589531688),(206,136901613715508),(208,99516876611628),(209,11879456812),(211,16980484140),(212,6272654180269088088108),(213,38387896287281850947977266),(217,99516876365868),(218,136355549839472),(219,125905155432492),(220,855780147810533529),(221,112162938249260),(222,136355549839560),(224,12550856873),(225,125906363687014),(226,1085498917675376742),(227,125356406538292),(228,1085493418036428896),(229,15369429173),(230,100617462030469),(231,132503030800428),(232,125905155424300),(233,34438048593005913104278377149184980470786064662534),(234,92919941062758),(235,1135017065582567527),(236,96218610196582),(237,100616522457190),(238,4888372713153348899902964938121241),(239,99516876259372),(240,1135009369000681501),(241,132507057627180),(242,132503903215776),(243,109962438058087),(245,614084756309148540469307080732),(246,101167217795116),(247,6899870506420291018796),(248,12080578612),(251,1135017065582633063),(252,125357748813876),(253,1135017065582633073),(254,16711753824),(255,131403116503085),(256,96218744381484),(257,102816082649132),(258,1720444884831944751),(259,102815814148140),(260,129205167022124),(261,1396185707433091110),(263,1711436585126076507),(264,98964436090925),(265,125907571597356),(266,1067479017848209452),(267,132507057872940),(268,1026922978011283509),(269,544751048161878524514095431708),(270,102816686481452),(271,130854165962854),(272,1062946280089681964),(273,792727003912568876),(274,1062946280492531756),(275,132507056930860),(276,1062946280492335148),(277,8671001141773501300780),(278,828762948562583678),(279,125355600846951),(280,100615582777446),(282,132503702012000),(283,12550619280),(284,132504909652012),(285,109963445133481),(286,8892150391027551633461),(287,132507057823868),(288,136901748514982),(289,1121500772162601118),(290,12818972798),(291,891812793053126758),(292,1134999473396588647),(294,138546787590257),(295,855785095612858412),(296,11879702572),(297,99516675170390),(299,900812292571930664),(300,132503902863462),(301,11879653420),(302,125907571646627),(303,130307497500716),(304,8855504637150434525229),(305,1080994211086336053),(306,98966247776308),(309,101166881701916),(311,842273745900716076),(313,15972941921),(314,125906229305388),(315,11363649242107258019859),(317,6789194545578533494828),(318,16711589932),(321,9297983256002384322605),(322,900812292034961448),(323,16711491680),(329,1085493418237698092),(330,16174686252),(331,5030508055444540202212075552636972),(332,12148056108),(333,109959283679257),(334,1085497266058633312),(336,900820541056688231),(337,16980582581),(339,131954818023527),(340,1062975418691510316),(341,1135043453592707117),(342,129207985283116),(344,132503903142046),(345,16711630906),(349,972891879459520607),(350,136901479964774),(351,1135043458022441005),(353,138548733771896),(355,421971237815191811144269818851914223239172),(356,109959485063240),(361,130307900350508),(362,5608481266640972120088),(363,250090184765695795595082702873),(368,1085498365838499884),(381,900788103315980329),(382,102816619430041),(383,101167352119440),(386,824242852904878124),(387,105015911309438),(389,8412287321291396751415),(391,12819325054),(392,8892398125293825785896),(393,16710533164),(394,12819292286),(395,1134999473396588645),(396,12819095678),(397,63473212966840620113051787593081520194),(398,131406606360702),(399,105015911243902),(400,105015911112830),(401,7047494005754975993983),(411,8412535022570846322785),(414,1459208065542299652),(415,12282404892),(416,132507192090750),(417,139100503080984),(419,101167351988268),(420,125907571646597),(422,132507191599230),(424,1031434827666456616),(425,122606217838688),(426,139100973129772),(427,130856783429758),(428,1638599),(429,2292152473388247436163924824924185),(431,101716972601368),(432,16711131195),(434,8449581673792694190232),(435,11437445226701668032534),(436,828761848513101852),(437,1085493417768034348),(438,132500815855718),(439,15973466238),(440,14899724414),(441,1841997538375368710),(442,1031423830670934040),(443,136901680930869),(444,14966571135),(445,9297731038480131956791),(446,14832738332),(447,16980353052),(448,8892402629445894258732),(449,15237582615368918556697),(450,138550612819992),(452,132501352710168),(453,11437553330685313736729),(454,828762390618603548),(455,1071978769655718014),(459,12349513756),(461,12550692908),(462,855786744947400732),(463,972885281919991836),(464,102813195927580),(465,1806001730732261442),(466,102816686538796),(467,1085488469965480032),(468,262470491963644309505084358662),(469,4685909891718998056985),(471,8117288049746173591580),(472,8117288053044708474908),(473,8117540274417870086292),(474,125356406005812),(475,96768365895708),(476,8449514099454297669676),(477,4464548965585007542304),(478,114912724066400),(479,102266661961773),(481,8892362069009083990060),(482,132505178546272),(483,114912455172192),(485,132505178087520),(487,941364485729419361),(494,16980516964),(501,1135039055009325101),(511,109961364316249),(512,14564270176),(513,16711884896),(514,14563876960),(519,1031426580591648813),(520,842266049990410284),(521,1085496715362746412),(522,8892330563602297790560),(525,102816619552812),(529,129205368479788),(530,14832738400),(531,6899875010021461950508),(538,74960300731655474724012184),(541,11879563308),(544,855776848671612972),(549,14966571105),(553,132503903141932),(555,15369281580),(559,122609573568608),(561,999920078052524128),(562,8191345279406278180960),(563,999920078052130912),(564,999920077515260000),(565,136901479890988),(566,990910679237263456),(570,104466155331628),(577,1085493417432391724),(581,131957435752551),(582,1085464278629187628),(585,15906676780),(586,1135008273315209340),(587,16711606368),(588,132507056963628),(589,125907840041004),(590,136901278277677),(591,1135017068535447655),(613,8892362054713486647340),(615,139103590228012),(620,132503433453664),(627,129207985537068),(630,132506923606118),(631,2072805),(632,6899870506421901688876),(635,16980344876),(637,302088503041441555527154155545),(641,1085498367919071276),(642,132506520559660),(643,16980467756),(644,125905088454700),(645,129757741391916),(646,12147793964),(647,129757741097004),(648,1085497266528395308),(649,842274297199984684),(654,12148088876),(655,8892402629995650072620),(659,138550545178669),(660,1062975419429871718),(662,1022598318963727440927959474201),(663,132506923352166),(665,2072620),(666,12550840364),(668,14462819345579271913478),(670,102262970974237),(674,1135017065582485545),(680,990910678767673506),(681,99516675170328),(683,99515735506988),(691,16107044904),(693,819723859174801461),(706,819754096617021494),(720,16978976797),(722,99517614858400),(724,1022658160791780352323805003826),(727,229256362475570),(729,3547417),(731,3350793),(732,30529029805961730265759748),(734,84628054310743134770888709),(735,132503903019104),(747,3252517),(751,11476967556),(754,3547445),(759,3547447),(761,12819325072),(762,3219773),(768,16174686366),(770,3252549),(776,1116958684795838489),(777,131403519107230),(782,1085478021920243808),(786,3383639),(793,13355991172),(797,3514721),(803,3416421),(804,2072672),(805,92369849450536),(807,12819292304),(812,125355198283876),(813,227057339220018),(814,2039977),(817,10872717398),(821,100066430844982),(826,138549337817212),(828,4686036011203349413976),(829,2040007),(830,3383679),(831,131952268050544),(853,11678261344),(854,12148088997),(857,16711589984),(863,11879653534),(865,11678261401),(877,101167217844372),(894,11363649242107861999621),(905,104465752727648),(906,15369412756),(910,15369576629),(921,12282405017),(923,14966546529),(934,132505983910057),(947,16980476000),(948,16980484301),(949,2072781),(952,15369412773),(960,128656552181818),(962,72844791187259170500190310),(966,12483231802),(971,59848469349190228232175640),(976,1482921),(977,128657692524572),(989,1135039055009325085),(996,138554170245244),(1017,125907571646617),(1024,16979460196),(1033,8892393594206475813009),(1034,3383607),(1039,3416445),(1043,139104396026020),(1045,132503030735001),(1053,2039961),(1056,1139547061073256568),(1060,106390158035981836828803097),(1061,1031434826929086567),(1067,15369707684),(1070,217903743338447538825491324948),(1077,15839568073),(1079,16711753912),(1080,15369576612),(1082,98966919217204),(1086,136350314561656),(1087,206716306989143),(1091,855785096552505513),(1095,101167217844387),(1097,1085467027341336678),(1098,1860053723226349618),(1101,1387138925356941332),(1115,102816686727318),(1116,16711753897),(1121,1031445275444060308),(1135,129205166956698),(1138,15369314437),(1140,1117023015084687404),(1154,2039989),(1156,14966800539),(1160,11437373172956055093273),(1163,16711876777),(1171,1720444885033271358),(1177,1085471976150343840),(1191,1400671167065022486),(1193,1139541009127276584),(1198,74960116241694540334104728),(1207,131956697145385),(1215,16711590036),(1223,14130750952647586144329),(1229,128656552132660),(1232,2039991),(1235,139103993372892),(1240,128656552034344),(1245,12282405012),(1246,12282405028),(1251,131957100478576),(1253,139104396026052),(1259,125906430894124),(1261,1720444884026351671),(1264,4685909891718796730393),(1269,14093884496544365551703),(1278,206716306989081),(1284,2040009),(1285,12349472831),(1289,101166412464273),(1290,15705350341),(1293,84628386370166254490329113),(1297,106389641527148872540430368),(1302,1022658462838767802048319635460),(1326,125907571744937),(1337,1720444885033402462),(1341,101167217803397),(1342,12148088995),(1344,842274297670394025),(1345,102816686727334),(1347,756674562896945192),(1353,1117018613012013176),(1356,65288783480757152201777297),(1361,136355146989688),(1376,1482905),(1377,1860056471669530677),(1379,132506923606180),(1381,837769594638090293),(1382,102262634881053),(1386,102262634881069),(1387,1917132),(1392,139099495530524),(1393,16980459741),(1398,131954818097193),(1406,125357748330537),(1411,16175112356),(1413,16980418761),(1425,102262970974261),(1428,8892402629993502482569),(1440,16175112393),(1443,1031443075414147208),(1447,125906229436456),(1448,1117002666804568105),(1451,8744328716818601181272),(1452,139104395624500),(1459,1080973873946353718),(1460,1630311),(1469,102262634897459),(1475,101167216820264),(1476,2072817),(1484,1031445275443667077),(1491,1134975279509479447),(1492,109962437992551),(1496,1116992224263053432),(1502,9187509983536232071320),(1508,125906229297192),(1522,100617461006376),(1533,1085498365570318481),(1535,1711436585059000412),(1537,84628386433217749590450201),(1538,1135043458022932600),(1539,1135007165279805469),(1540,101166882168977)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2442906 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0xe1e35f835306e1 0xe461da884b0e11 0x62410a850f10e9 0x12cc0f843958772) (w 0xf06258874a8773 0xe461dc81f10722 0x17cc3a2838b0e8d 0xf2c3a886cb0c9e)) (q (w 0x10e42338469080a 0x1d521dcc2f9124e 0x12f41c98399090e 0xb7c06385df00da) (w 0x1d1c07f81210246 0x16fc300829505d6 0xe4e08081f10662 0x199440a867d0771))) (q (q (w 0x1c2405982650ab6 0x4040f883930992 0x85c0f1899a8727 0x17cc17687468733) (w 0x19243ae83cb0662 0x1d2c25881f08773 0x4ae095899a8793 0xee21e4c4010792)) (q (w 0x119c01280d30a82 0x1aac292899a804b 0xed2012c3c9004a 0x7c44c7874b1682) (w 0x10e42c6812b0ea2 0x19243ae8569004a 0x3fc16e40258a2a 0x22403286588257)))) (q (q (q (w 0x55618f8154876b 0x1962095c3210255 0x2fa0d9c1b30342 0x242409140bf835a) (w 0xa8c05487e8835b 0x1e1a054c2c5072e 0x5bc50942a385d6 0xa8e18782a28643)) (q (w 0xcb419782510d55 0xee60b3808684a3 0xbfa0d9c1b30511 0xd1c0ad81670876) (w 0x28618a80a085ff 0xc42a683cb06d9 0x6ce17a81b2868f 0x8de11b80ff010d))) (q (q (w 0x1c6a0d9c1b3072d 0x1a404443c992de 0x4bc56b43cd86fa 0x3fc08082b0825f) (w 0xdbc25980308563 0x11a4029854a87a3 0x100415d808280a7 0x156c3328815053e)) (q (w 0x18743e783f901ae 0x16c57e896f078a 0x8bc157876f0e36 0x2a43f381b30582) (w 0xabc3b7830b053f 0xaee05487e70366 0x25bc15d822f04b1 0x1f9c0d982c10e36))))) (q (q (q (q (w 0xaec0ee82a30152 0x1dbc38d896f053e 0x1f9c0d982af0582 0x2b0436c41b38152) (w 0x31423641b38366 0x1f9c16083c8818b 0x2fc1e442598152 0x2a43f382590512)) (q (w 0x6cc1ee87e88153 0x180460440a98152 0x160c08a8580817f 0x6ce0bc8532822b) (w 0xdc212cc0a90eaa 0x914198429f861e 0xaee187836e8547 0x10ea0a4c1490d55))) (q (q (w 0xc2e1b8833106a6 0xe6c32c43c9861e 0x221e9c089018e 0x2241cd83d580ca) (w 0x34c08183b087b3 0xf4e03083d28207 0x34c20280bd003d 0x86e07f821a803f)) (q (w 0x8641e9c3d30be5 0x1fa408080a90eaa 0x19621edc0d304b2 0xed61da83dd818e) (w 0xf6c069810108ea 0x96c15a832a87b7 0xf96056812087c7 0x2a43aa83db0431)))) (q (q (q (w 0x10ea1edc2590fd2 0xfa619783e78632 0x10ec56b80ff02c1 0x58619883b506fa) (w 0x56c1dac155010d 0xc3c0dd43ef82ce 0xc3c23a83dd079a 0x1fa405487550432)) (q (w 0x55410c43dd84b2 0xf740b3815b010e 0x2a43aa82590fd2 0xbf419b87e687bb) (w 0xbf61ee83db1076 0xf6c17c83ab0f9d 0x81c1ce433787ba 0x58619881610876))) (q (q (w 0x1b6423583370edd 0x2d5a19bc16105fa 0x8243f3822907fa 0xdf456b833700c2) (w 0xf4c2f98325082e 0xe9417e86d902c2 0xf741ed82590fd2 0x1fa405487550432)) (q (w 0xe0c31b416184b2 0x1f3c3d4843f1446 0xae420387e50ede 0x196217ec3ed024a) (w 0xbf421a81ef084e 0x43c08682230766 0x80c19682df0222 0xf741ed80a90be6)))))) (q (q (q (q (q (w 0x10ec0b186d9028e 0x5840b3815b010e 0x1d5412c87e90432 0xbc43aa41618152) (w 0x58412c87e90152 0xaec0a483c882c3 0x85c0f18ad68293 0xa9618382a48433)) (q (w 0xc5415a88870d55 0x6061a9818085fb 0xad417e822d0d7e 0x1d541798160860f) (w 0x2a612c87e90152 0xdb20b0c14f06b5 0xc7c0b8425997f6 0x294142856682e3))) (q (q (w 0x3e40f840a58152 0xc7e32486e0850b 0x16ba19bc9530ecd 0x140a140c2810af2) (w 0x4ac1da435b8062 0x9f406186de8257 0xe7615b82fe8187 0xed6092829512b9)) (q (w 0xd4c21d81030545 0x34c20183c908ce 0xd8c04c41038202 0x7c1cf846d0242) (w 0x34c0808405017a 0x2041f38334803f 0x3e4081801f05a2 0x60421d401f8202)))) (q (q (q (w 0x40400f83150662 0x282426387b0803f 0x20609282f10fee 0x20404cc2f10e45) (w 0x7c0f882ab003e 0xd64123828e8103 0xa3c011806c8303 0x11b41f083c7077a)) (q (w 0x12a40c040238802 0x22435987210046 0x34c04081690142 0x7e0548101003e) (w 0xc3c0aa86ab0615 0x20635583308047 0x1acc0f882f3003d 0x52625481488143))) (q (q (w 0x2b320c0c2d70fad 0x1acc0f8801f0292 0xbbc05480a10e46 0x28600f86b303e2) (w 0x14f20a4c2f303e1 0x2843fd801f0046 0xadc18a832e8047 0x2dec48842a382da)) (q (w 0x8a16bc2f9061e 0x7c05087fb05ea 0x8e09c8746803f 0x7c050c4bf0151) (w 0xd8e17987088617 0x1e3a1dec2eb0e8d 0x16143b043c985c6 0xcc21e9c30f062a))))) (q (q (q (q (w 0xd340be43db8202 0xf7625b80a882fb 0xf2c17083811361 0xb861a98245063a) (w 0xd3428f83810621 0xcc41a986ab08be 0xf742b3829505c2 0x14c117803085c3)) (q (w 0x14e122816f0796 0x14c1ab834d0101 0xf742b3829505c2 0xd1a029c01f0616) (w 0x159c3008081894a 0x1c32117c353096e 0x2a411782eb053e 0x14e00f80530616))) (q (q (w 0x7c02980a10e45 0xccc16586de803f 0x1b7a029c6bf0486 0x14c0b6822f850e) (w 0xc5417e80528487 0x10141658a9880a7 0x14c122822f02de 0x7c121801f06a6)) (q (w 0xa1c3ea405386a6 0x11b417680d2845f 0xfdc14387af078e 0x14c00f83ed045e) (w 0xc3c3c6824502de 0xb5c06b894e8487 0x90c1178287002e 0x14c21c801f03d2)))) (q (q (q (w 0x8be14b82da80a7 0x1afc04b814907b5 0x90e00f805306a6 0xbac3c680850421) (w 0x14e029801f0486 0x1e3416082e703e1 0x7c1228321061e 0x90c02983708487)) (q (w 0x90e0ea8bb080a7 0xb5e06989090761 0xb5c17582f10e8d 0xb04122816f061e) (w 0xbb405142d7803e 0xc3c0f482d70147 0x91400f8321003e 0xb8625b805085af))) (q (q (w 0x34c234430b8152 0x14c0b7830b0796 0xb5e16b8245003e 0xc84051c1e90145) (w 0xb5c122830f003e 0xc2e1c383da85af 0x156416582f5045d 0x242188c0850616)) (q (w 0x246185831105ea 0x24417a80a304a1 0xb5c029801f0616 0xbf41c3822c80a7) (w 0x7c16b8053056a 0x24614387fa80a7 0x14c00f80a905c2 0x7c05480910102))))))) (q (q (q (q (q (q (w 0xf6a051c32500a6 0x204028422d84b6 0x946293878e8103 0x4e2040c4b70101) (w 0x1d740488559045e 0xb0416580a30616 0xc2c177801f00a6 0x7c160875d0146)) (q (w 0x1afc04040a380a6 0x7c02980910632 0x4e43ae40818152 0x96c04b83db0a26) (w 0x204051801f00a6 0x25e080832e8123 0x25c17787130eb9 0x14c05180810122))) (q (q (w 0x7e00f8307003e 0x156405484b70369 0x7e324801e80a7 0x16043b584d504c1) (w 0x24617781f08103 0x25e3ba81250ee5 0x9ca051c3cd1545 0x19443e41b58102)) (q (w 0x9860b486da845f 0x3c609f813501e1 0xefa09fc2f50eb9 0x2a2139c36f061e) (w 0x2fc12242d7894a 0x3cc3fa40bf8632 0xbf617887b085c3 0x1d2a183c0990e11)))) (q (q (q (w 0x20ac197430b8986 0x1c8205fc0bf065a 0x5e40f841938326 0xdc409b83b88623) (w 0x5c618781710662 0xcbc19681370c25 0x4de18782bb06e2 0x7c401482cd15aa)) (q (w 0x204139431d8622 0x26418e8721024a 0x2a2040c1f1063a 0xfaa04cc0810952) (w 0x9a40b84273824a 0x2a42528098863b 0x98616082608133 0x6763fa819d0abd))) (q (q (w 0xcb419a81670489 0x1e3418780848643 0x9140ad832e810b 0xc8413386bf064b) (w 0x21417481930582 0x9fc0ce40858326 0x2642548084833b 0x17c1b440858152)) (q (w 0x7360e686748133 0x2121a3c30f07a1 0x1c82042c0a9094a 0xe3a1a9c2cb059e) (w 0x9ca0ffc44b03fe 0x7c40a882ab0976 0x7c417780810152 0x1c8c18e82508103))))) (q (q (q (q (w 0x5e4040805305e2 0xbbc0548081097e 0x1d7418e83bc84a3 0x8da139c25102a2) (w 0xc3c0dc832b04ce 0xee20dcc2eb0e8e 0x58c0dc423782b6 0x1c2413980528373)) (q (w 0x2a425f808104a2 0x35c3a842738102 0xdc65c4805286df 0x9cc128813f0102) (w 0x4fe26287588103 0x7c0dacb890369 0x9ce130808084a3 0xbd41c3c2c10929))) (q (q (w 0x9ce12882730102 0xda21c7cac10101 0x1c8c1c7805f05ea 0x20400f825104e6) (w 0x1fec09287f684a3 0x6d600f81b504e7 0x49401882bb057d 0x6740da8577010a)) (q (w 0x2a412884bf0102 0x5444bf87fa8103 0x12ec054408582d2 0x2061288081033b) (w 0x1fec12d82cd0641 0x96c1db41b58e46 0xc414a825884a3 0xafe040853284b3)))) (q (q (q (w 0xcb21b4ca0b10b9 0xfb41b48777062a 0x96c16685610fae 0x6d4391814f016a) (w 0x6d63fd883b0dc2 0x2040da84bb04e5 0xafc3ae80a9003e 0x1c8c24c835a836b)) (q (w 0xd6c25b87f686b7 0xafc0da80a9094a 0x6d405484bf0102 0x11040aa86c2836b) (w 0x3d2011c023061e 0xafc39182c10286 0xfa20a1c081036a 0x50a0aac32102c6))) (q (q (w 0x9f415f87fb097e 0x50e04080a9036a 0xd4c36382cd0dbd 0xc8412d86c6836b) (w 0xb9c386415582aa 0xcc40d1812a857f 0xb9c3868353861e 0x204165803902c6)) (q (w 0xb9c16a435b8286 0xfbc1e681ba86d3 0xda417386cf061e 0x50c040835b0d96) (w 0x1b2a0aac08102aa 0xbb40a141bb85e6 0x20417987090046 0x50c0aa81bb0286)))))) (q (q (q (q (q (w 0x50c11e87f48047 0xadc05484bb03d2 0x5560f88023059e 0x2a40aa84bb0251) (w 0x4dc59141558046 0x12fc0a181f102aa 0xc82011c0230152 0xae406f4137852a)) (q (w 0x59c0be808682ab 0xa540ddc33102b6 0xd4a1adc315059f 0x204173878d07de) (w 0xc9421d43538286 0x21f2190c3210346 0x12f43be4325818e 0x914386806101fa))) (q (q (w 0x3f614a8331061e 0x78c1c081710f01 0x21c1a682950a96 0x11641d6816702b6) (w 0x21c1a683570872 0x51c0ad8167064e 0x18ec2b382e701fa 0x3f61fe855b0cde)) (q (w 0x68c14a812b0f15 0x4ac18a83308257 0x5f41f7878a8257 0x4ac0ad8167010e) (w 0x3f40f482d105ce 0xb7a07ec55901c6 0x12dc07e412b821e 0x8c1a980a90102)))) (q (q (q (w 0x14a07ec01f0286 0x2041a980fd026e 0x51e166870a81fb 0x3f60a182f301f9) (w 0x12f43a5889504b1 0x156c33282790ade 0x1d1c0f8874504ca 0x4dc38482b502e2)) (q (w 0x5f63ac80e3052a 0x77416883d30375 0xa5409b817d03d2 0x7c407180b90eb2) (w 0x8c0548081096e 0x7c0a180fd03e2 0xeb41cc851082fb 0x7c407182650776))) (q (q (w 0x53c0a1842101fa 0x20400f802302fa 0x3f40f8870900a6 0x2a407e81f1097e) (w 0x3f60b480f48047 0x5f604080f90045 0x154a0d1cac10045 0x68c36380f5111e)) (q (w 0x12fc011835f0102 0x20401180a90186 0x6ee13e819a8347 0x2e1c02fc2c100bd) (w 0x8c0a18577003e 0x7e0d180e30102 0x20a0d1c30f0a79 0x11d43c6408381ae))))) (q (q (q (q (w 0x55c13e8bb105da 0x8c0a1817d0346 0x77c4de40238102 0x7c25f80228103) (w 0x3fc300401f8152 0x19fa011c33105ba 0x54413940ff818e 0x7c417781f105e2)) (q (w 0x5f61bd801c8287 0x68e54082371265 0x1ec20efc2d70285 0x2e243eb4259897a) (w 0x7c2b382dd811a 0x1c8c0c783c886a7 0x50c1a98b89003a 0x9621a9c1df0ace))) (q (q (w 0x2a401b864901f6 0x50c2b381df06a6 0x77e32487f6806f 0xbc40a180a1006d) (w 0x1d645ac875c806f 0xf21abc03706a7 0xd7e0a1801f006e 0x68a1b4ca81046d)) (q (w 0x1c241af8309056a 0xd5c17587470eb2 0x50c05484bf006e 0xf143a683a68347) (w 0x7921afc1f9038e 0x7c0fc81c7005e 0x1d1c33e8101046a 0x9942ad82eb0cca)))) (q (q (q (w 0x15a401b875906be 0x68c0a1801f06ae 0xbd41a982ef005f 0xde560802f805e) (w 0x4d4191807d0209 0x1f62d2832d022a 0x17ca079c0f304e5 0x41619a832d02ce)) (q (w 0x45601781250335 0xfcc21f80830755 0x16e00f805b0faa 0x189430880db0fa9) (w 0x16f2041c01f0cee 0x11c423e833d0076 0x46c1b983a90c0e 0xeac06b83010606))) (q (q (w 0x172432287d507e6 0x63400f84c100b6 0x15f4107841d0152 0x5a44dd80970106) (w 0x4cc093802f022a 0x13ac09280370252 0x7c07985690152 0xe5a01bc0f305ea)) (q (w 0xdc3fa803b858a 0xba402e405b805e 0x16c01b82730b02 0x5f201bc05b05ea) (w 0xbc0a881691376 0x1b3202dc01f006e 0x26ec560808380e6 0xbc00f803702d2)))))))) (q (q (q (q (q (q (q (w 0xa2c0b4802e812f 0x26206dc02f0582 0x25c07180db097e 0x2a4017805b0aee) (w 0xb7400f405b806e 0x2e243998776812f 0xbc01b8389012e 0x9a4160807c812f)) (q (w 0x38c00f8291070e 0x224c0e6877680fb 0xdc03e82d71712 0x1f604b802f00b6) (w 0x1f425f80930e45 0x16c17a80370152 0x2a425f856680b7 0x9ca01bc03700b6))) (q (q (w 0xde202dc0370c92 0x100405b846302be 0x7c1e2829d000a 0x192412c8037005e) (w 0xc5c01b80a900b6 0x16c05480370c92 0x1052002c03703be 0x9a4135405b86f2)) (q (w 0xf94045407d8582 0xbe418083030562 0x34c05b408b8202 0xdc17a80938202) (w 0xc3402d4097800a 0xbac3c680230be6 0x1400f810101a6 0x16e00282f5006e)))) (q (q (q (w 0xd6414784a5048d 0xbc00c807d02d2 0x25c02d80370152 0x1fd2002c00505ea) (w 0x1401780370d66 0x51a002c00500a6 0x5e43fd401982aa 0xbe0428a0903e2)) (q (w 0x84201bc03b03e1 0x2a425d802f0336 0xbc401b403b800a 0x244017c02f0076) (w 0x1405484bb0336 0x21bc1628090806f 0x249a017c037005e 0x14ec0de40378a72))) (q (q (w 0x92a01dc005005e 0x9540ec820d0216 0x14ec32e80a480b7 0xf74002803b005e) (w 0x29ec3354005800a 0xbe1608a7d00ce 0xee043820305bd 0x96400284990539)) (q (w 0x1c8c32487fb0152 0x19e2b3864900c6 0x11a41e585f30f05 0xbe449380bb0872) (w 0x34c116810105ce 0x19f400f800505e6 0x21426c856a810b 0x21614d855b0cca))))) (q (q (q (q (w 0xb54048c3af0be5 0x34c11681010d9e 0x21400282f305ce 0x1e12042c0670ace) (w 0x1d1c17c8095052e 0x1d441ac838b0a5a 0x205400281cf003e 0x2540cb8750812b)) (q (w 0xa6c2ad86650e96 0x1364002851d0e8a 0x14042851d0d96 0x3ea042c56700c6) (w 0x21414e801b094a 0x13ea042c5670152 0x11bc138801f0ad2 0x7c436f87d50152))) (q (q (w 0x17cc11c8aa2812b 0x8b4173878d0826 0x140c3809505e6 0x89c14e409583e2) (w 0x21400b819b012a 0x159c002806700c6 0x14d2042c5670166 0x12f40544095800a)) (q (w 0x25e04281070e22 0x1aa05dc2f30125 0x804111822503c6 0x24355816f0342) (w 0x14340498295016e 0x2dc00d854e816f 0x1414a80bb0e12 0x25c1e28067010a)))) (q (q (q (w 0x108c4d8401b8ace 0x6e1ee801a80cf 0x222042c3d50111 0x6540c88325045e) (w 0xb9c06981010f1a 0x6ec00281f105e6 0x19d204bc0050036 0x2ee0c880b7818e)) (q (w 0x2b5a06dc00509ed 0x19243fd40f3879a 0x192432e87fa81f7 0x1fea00dc0970036) (w 0x31c32540978292 0x34c0808191010a 0x1c8c17382f30e1a 0x21600d8005066e))) (q (q (w 0x214384817f01f1 0x6c00283370e46 0x2161e689c68037 0x154a085c00501f1) (w 0x1b2c4dd82af03da 0xbb429a86ce822b 0x50e050801a826b 0x19243d881810eed)) (q (w 0x6e18f801b0152 0x2404d81910359 0x4742368467018e 0x100c00d80d30202) (w 0x50c07d8125092e 0x50c07d81fd000a 0x50c00280fb0626 0x19fa08ec2f30037)))))) (q (q (q (q (q (w 0x21f20a3c0c70736 0x2540f8415f8736 0x50c29e8143023a 0x15c1ec40958036) (w 0x34c00d82e70f1a 0x42c0f88101000a 0x52200dc143012a 0x17cc22940579582)) (q (w 0x50c02b80fa812b 0x7c2085c01b1076 0xf640a180fb1646 0x2b0408580d3017a) (w 0x1400d816d1076 0x224032815e8037 0x47610d843a8217 0x1b82073c43d01cd))) (q (q (w 0x20ec08c41438586 0x104c5514119800a 0x46441d837d0fea 0xb9c3c6819d0252) (w 0x50c00280c303e2 0x17d407383a28233 0x2ffc17b84e90bf2 0x6c00280a90cf2)) (q (w 0x462073c01f0ad2 0x24419541198142 0x52612887208123 0x1b4a0afc0051076) (w 0x1b7c094886f0972 0x46405481b502be 0x14128871682bf 0x5be00f801b011a)))) (q (q (q (w 0x4640b782510e15 0x59208cc15f000a 0x56c0b380870be6 0x7c039801a82cb) (w 0x1ce0af81190d9a 0x1cc06dc37f01b5 0x466002839c80e7 0x56c0b3841b010d)) (q (w 0x1b3c184842301e6 0x144dd86cb05ce 0x5a404782d481e7 0x464370800501e6) (w 0x1ce06d8073011f 0x8942468065037d 0x2a8c11382090736 0x1fd417382950f1a))) (q (q (w 0xf3441d81e9095e 0x7c40028163017a 0x1406181430292 0x1cc16b80731076) (w 0x1b5c21f81aa81e7 0x30c0f8812904e2 0x7c2b480a9000a 0x1b8436684a50036)) (q (w 0x36c03980a901e6 0x10ea039c0db011e 0x1e341d2810502b6 0x38c00282d105ce) (w 0x23e039827f03d2 0xb1a079c00507b1 0x17bc05382770236 0x27ac34285e50b66))))) (q (q (q (q (w 0x2a41f983ab01ae 0x1f4c00d801f0ad2 0x49400280d10a2a 0x4940028084814f) (w 0x80c0958228810b 0x59c21d85f3010e 0x29c04240d182b6 0x1e3402e80d1028e)) (q (w 0x67400e813305ce 0x1cc002808f024a 0x1f5a047c005050a 0x82416d82f90756) (w 0x6c00f81410f46 0x1405d40a7800a 0x130420387b08177 0x88c16f81110766))) (q (q (w 0x10ec2f980870406 0x2ec053815b02ce 0x1fec054878d025a 0x1f5a053c777000a) (w 0x1ddc05380bb93c2 0x1cc047801f0036 0xcc402387d4811f 0x11e039801b003e)) (q (w 0x1a4053c1ef0011 0xc9c043805b1546 0x414023815b02ce 0x2c8c002825b0822) (w 0x140dd81f10e42 0x1c5c45c87a4808f 0x15f433b84b90706 0x7c2b480f3082e)))) (q (q (q (w 0x2a427180730036 0x1a61ef855c80b7 0xcac166839b0c95 0x7c1d582f9023a) (w 0x198a079c0050036 0x1a407987170822 0x1cc002805b018e 0x1a629d80a480b7)) (q (w 0x101c0348411014d 0x43c08882230766 0x21c10182df021a 0x56c0b3843b0be6) (w 0x11c1bb800500b6 0x1404781bb03e2 0xc940b280a2808f 0x2c8c14a84130822))) (q (q (w 0x11c0318567020e 0x1404781bb03e2 0x16e25180a8808f 0x8a403081170191) (w 0x42c05182170412 0x89c0684069852a 0x2c8c0c8832500d2 0x16c031856700d3)) (q (w 0x23c0dd81f1008e 0x96c0824047800a 0x643858acb000a 0x6ec0f880470eea) (w 0x2200cc005011e 0x8418682d90352 0x96c21382cd0656 0x7bc33a4047800a))))))) (q (q (q (q (q (q (w 0x11c0ad8167010e 0x96c0968427016e 0x2ec1594047800a 0x1ddc3fd8723008e) (w 0x6c00f808f0032 0x155c168401980e6 0x11e044809100ca 0x11c068821900b9)) (q (w 0xdf44d840478316 0x11e2b38413008e 0x19e45ff84e90001 0x19942b483fd000a) (w 0x19bc31d8667103e 0x7c00d89fd05ce 0x2c444d40018152 0xff433c800108f6))) (q (q (w 0x19c42f282710dfa 0x2a400f801b13fa 0x16e451685a88003 0x1bf4332889b0162) (w 0x27f433885e504e2 0x16e054801f0036 0x15a402d84790cb5 0x6c4fe82710cca)) (q (w 0x106420e80a9003e 0x600d83dd0002 0xac00084b70039 0x2a44fe8665102a) (w 0x13a000c0730036 0x276c105814d0466 0x199433e881507fa 0x6c4fe866f0c76)))) (q (q (q (w 0x2ffc073801d803e 0x207c332867d07fa 0x27f4337863b0cce 0x72015c01b0152) (w 0x19f413c89db01de 0x7c00d89fd0cca 0x3c00980ea803b 0x6640ba865a801f)) (q (w 0x2a4002833d08fa 0x54c22880368027 0x11f201bc01b003e 0x4c01b8011001e) (w 0x18142eb83a308e2 0xbdc2fb85f90bea 0x19f42b483fd000a 0x191c33885b30cca))) (q (q (w 0x107400f89fd0cce 0x6c0158419003a 0x3e05484bd07ba 0x11c1e680f51335) (w 0x462b3841301a2 0x443a380f50e19 0x5a41b780e48023 0xc6c2288011015a)) (q (w 0x7400784dd09c2 0x140158419083a 0x15a41fe855901c6 0x19c42d986650cfa) (w 0x7c00d80a913fa 0x1cc050800107ba 0x3f434a400f85ae 0xb043a240118d1a))))) (q (q (q (q (w 0x3c009c38d0e16 0x1405080010022 0x7c1bd801a8003 0x600c80010eee) (w 0xad4184836907c5 0x4615a82fe801f 0x40028be50e12 0x4600280108033)) (q (w 0x7600d8a87003d 0x102005c00b0c95 0x18142db814b00de 0xa0423e402b8c0e) (w 0x87c005802b067a 0x81418d851508e2 0x15ec00e8a73124e 0xff414884b7097a))) (q (q (w 0x16cc332867d0ad2 0x106433386470ce2 0x6c03989fd083a 0x400880a9003e) (w 0x740e9400b8032 0x4425e801b003e 0xf742be8bff09d2 0xff405480010016)) (q (w 0x27f4333881f0ad2 0x2e00f801b00e6 0x1a3400782e70d39 0x6400080050016) (w 0x2a425f80a9094a 0x400887228017 0x2e05484bf0016 0x21bc09281090149)))) (q (q (q (w 0x6606f81550023 0x18c251800b0002 0x2a4005800101be 0xb7c0898228803b) (w 0x28c14a8325040e 0x3fa015c0d10fea 0x494120808503b6 0xc2421180d10056)) (q (w 0x89c02e4037800a 0x12ec3c68005006e 0x1404081f105ce 0x74054800b0002) (w 0xc24211802a806f 0x7425480368057 0x75c15e401d8152 0x1c8a01bc2b910de))) (q (q (w 0x1fec13980370976 0x2a4000800b003a 0x7c01e801a8003 0x606d80008017) (w 0x7c00d808d0f29 0x1c3a00ec0010ec6 0x2b0c3bd818f097e 0x46436889fd0cca)) (q (w 0x2a419d801b003e 0x400e833f0e92 0x1c200ec0a9094a 0xcec19c879f0ad2) (w 0x9c4368801f0036 0x1413e80b90ec6 0x4615c8010806f 0x20ec0a880370946)))))) (q (q (q (q (q (w 0x400e879d024e 0x223c12940018152 0x1c5c00282c101ea 0xbe017870a803b) (w 0x6c017808d0039 0x2a425f800b003e 0x108442487508017 0x53c0028be50eba)) (q (w 0x27f4337863b0002 0x2c050801f0036 0x76002800b022a 0x745f28b5900a5) (w 0x7605080050016 0x16cc07282f3174d 0x53c1fe89fd0ce2 0x1ddc00080b50036))) (q (q (w 0x7c041800105e6 0xbe00e83710036 0x1e3c05484a5031d 0xc5c00082f305ca) (w 0xde054800105e6 0x4e418481c100cd 0x47c05080050002 0x740178005006e)) (q (w 0x417987d6803b 0x301c00f801b011a 0x2e00583710002 0xc25f8be50e11) (w 0x4e2017c0050152 0xbc00080050262 0x1f52005c00b003a 0x6c00086bd015e)))) (q (q (q (w 0x2c061827d0336 0x2a8a00ec01f000a 0xbe416d811f0412 0x1f544f083ab0f1a) (w 0x7c00d801d0ff6 0x1413e87750186 0xbcc000401d8016 0x300c1c185c8805f)) (q (w 0x7c000801b0fae 0x7e00285328037 0x6a01bc2f30ff5 0x50a00dc00105e6) (w 0x2c000801b05e6 0x2b5c002811e8037 0x1400d80418a0e 0x6e005801d03e2))) (q (q (w 0x6c60380050029 0x2c000801d03e2 0x660058018802b 0xbcc031886f03ad) (w 0x37c0aa8019003e 0x1404081f10002 0xc241aa40198016 0x4e4000401b800a)) (q (w 0x2c002808103e2 0x1fec00d801d802a 0x2040f8800105e6 0x60058015000a) (w 0x72008c0150022 0x4400c81e902b2 0x600a80010572 0x9f405c802f0f3d))))) (q (q (q (q (w 0x4005879d000a 0x11dc000c0050082 0x45a08566800b 0x142c28287088017) (w 0x1c22008c0010306 0x9843a840158132 0x56071808d002a 0x6606983930e95)) (q (w 0x35c296808b0e19 0x6403e87170716 0x16cc00a80d306b2 0x156c3328671102a) (w 0x2e2b3800b0536 0xcc1368bfb06b1 0x2c00ac03106da 0x4417a85670026))) (q (q (w 0x224c076400b8ace 0x2c0f88721035e 0xd42005c0010ace 0x4618580010e3a) (w 0x400881691791 0x147412b40138016 0x4417a80010e3a 0x272005c00b0026)) (q (w 0xb04438828d0486 0x7c439088e5035e 0x2e00080e30016 0x24c1ac80250065) (w 0x1d140168015001a 0x151a008c13f0002 0x40c18295038a 0x4409f82f50027)))) (q (q (q (w 0x6638a80008023 0xaa4004401b82d2 0x9d4000401d8a1e 0x4400d82f502ae) (w 0xbd40ab400b8016 0x2ec40d285088023 0x6c00882f50002 0x2005c00b03e2)) (q (w 0xbec3914011958e 0x43d081450e3a 0x5426287f6803f 0x1d743d08723003e) (w 0x7c2005c00b0ff6 0x384232400d801a 0x34c09083d91212 0x7e0b68405017a))) (q (q (w 0x200ec01d0001 0x5dc3a5402588ae 0xc62408000805f 0x410a850f03a2) (w 0xd640ea80348083 0x43f988e50012 0xde409e88de808f 0x38417584650e8e)) (q (w 0x420288c302da 0xd2c4cd83590a5e 0xe7c4618b990012 0x420280bd01a6) (w 0x1043a2800d05ea 0xbd416581b8801b 0x1c2400a813e809f 0x10400681f1009e))))))))) (q (q (q (q (q (q (q (w 0x3e2006c00b0d96 0x2020cac1026a 0x10456082f506ea 0x1d72006c00d0016) (w 0x2e005800d070a 0x1d2a006c1c30001 0x2d0400040418992 0x3438481f10082)) (q (w 0x3438481f1027e 0x2d3c00040418016 0xcfa029c9bd009f 0x415789d705ea) (w 0x1761a2800080b7 0x2032c4890001 0xd3c000406788fe 0x1c612f800080df))) (q (q (w 0x2039c1b10001 0x1214000407d833e 0x21627980008107 0x2043c2d30001) (w 0x2394000408b8786 0x2464d38000811f 0x2049c9cb0001 0x21040004099881e)) (q (w 0x28611f8000813b 0x2052c86b0001 0x285400040a79616 0x2b642b80008153) (w 0x2058cb470001 0x2ef400040b78996 0x30e1b280008177 0x2064ca5d0001)))) (q (q (q (w 0x139c00040d18906 0x386149800081b7 0x2072c7710001 0x230c00040e78a52) (w 0x3b6438800081d7 0x2077c8270001 0xd2400040f39096 0x3e6115800081eb)) (q (w 0x1e5a07ec4ed0001 0x2c1c00040ff800a 0x3060608000820b 0x2083c25d0001) (w 0x13bc00041099526 0x3de07b80008217 0x2086c1890001 0x126c00041118926))) (q (q (w 0x45628780008227 0x208bc8e90001 0x27c0004119899e 0x46e0db8000813f) (w 0x208ec2130001 0x72c000411f8392 0x4a63f98000824f 0x2095c15d0001)) (q (w 0x5cc0004007800e 0x4c61568000825b 0x2002016c02d0001 0xe540004005800a) (w 0x61b580008267 0x16e005805b0081 0x14c03f80a10149 0x1fe12687f680a7))))) (q (q (q (q (w 0x10402d87fb00a6 0x13c144400b8016 0x13e03880648083 0x2e00589050171) (w 0x14e06d80a90105 0x95a02dc06f0011 0x9402940a195da 0x36e03f87fa804b)) (q (w 0x4d600582f10049 0x19d209cc37b0ff5 0x8d4168808f00fa 0x9fc09c82e30f1e) (w 0x4d401281050eee 0x9609a80db0016 0x159a06dc10d0011 0x7a050caed0142))) (q (q (w 0x101405e80d301d6 0x14e04f8052803f 0x19d209cc2ef0179 0x13a098c1310736) (w 0x1e3c09887c90152 0xdec009801f05ca 0x46c33a40138016 0x4e3bb8013021a)) (q (w 0x3a200fc10500fd 0x101402380d301d6 0x4c09c801f05de 0x4d43bb87fb06f6) (w 0x2b5a009c00b004a 0x18cc123401f810e 0x9608d810d013e 0x23c01a81d50011)))) (q (q (q (w 0x3b419082d106b2 0x2c009827f05e6 0xc8201ac00b05e2 0x9fc04f82d105e6) (w 0xbc401a800b0026 0x2201ac5770016 0xbc4005404780e6 0x1941eb84f6809f)) (q (w 0x2d403b4065834e 0x1ce20b837f029e 0x226c27b80b506fd 0x1d9450d817a80ef) (w 0x17942d980770e16 0x46401e89fd0ce2 0x1b4a03bc1a7014a 0x46403b86c70992))) (q (q (w 0xa640c281a7014a 0x1de0d3876700ca 0x13dc01f807305c1 0x3ec39087af03e2) (w 0x19414c80770dbe 0xd40d38119014a 0xc404280a8807f 0x21d2032c0130106)) (q (w 0x5e403e86ad011e 0x1de0bc874480e7 0x4c01f807300c9 0x4c07780a080cb) (w 0x1d42032c06501da 0x1ce03b808d02f2 0x1940728013007e 0x1960428ad6807f)))))) (q (q (q (q (q (w 0xfe009803f0c91 0xc203bc09d0149 0x1c390407d813a 0x1c084807c800f) (w 0xfe01f8013000f 0x1fa03ec24d0259 0xd401f8015802a 0x1963b48064807f)) (q (w 0x1fea01fc10b007d 0x1e01a803f000e 0x4ac05282f100f9 0xfe178812a806b) (w 0xd4003835901cd 0x19d203ec1110016 0x21c3e4407f821a 0x3f456b407180e2))) (q (q (w 0x1ec426387f7005a 0x3403e82f10e46 0xb60058035000e 0x2c8a015c02b1645) (w 0xb43fd800b003a 0x1fec178802d022e 0x2200ec00b005a 0x2e24017402d822a)) (q (w 0x19400380a5024e 0x742998179003a 0x36420b8160805f 0x15dc0d384f701f6) (w 0x1ebc0f887f502f2 0x5c03b81271712 0xa4400e8343005e 0x1940604007800e)))) (q (q (q (w 0x763b48ad6802f 0x19ec32e82470159 0x1c4d080070aba 0x2c179839c800f) (w 0x2c1788013000e 0x1e3c172839c805f 0x2c003802f04de 0x33c45b40358026)) (q (w 0xa0c332878f0c4a 0x1c3eb82b710fe 0xf2c13680c480ef 0x76c54183c880fb) (w 0x1dc20280430cea 0xbc118816b006a 0x1c00982b70016 0xd603d807c8027))) (q (q (w 0x4e009802f0ff5 0xb2012c02501d9 0x58c1e68191003e 0x1e0200fc007017a) (w 0x58c1e6805300f2 0x1e02016c007017a 0xd64016402f810e 0x58c1e6801f005e)) (q (w 0x1c17382f3017a 0x7e0058013004a 0x1c408a807f0061 0x54027801f803e) (w 0x13c3fd40158026 0xf2200ac01f002a 0xc14003401f85e2 0xb6a012c0150026))))) (q (q (q (q (w 0xa9445b80dd03fe 0xb618a8007056e 0xb41e4804f0049 0x4c00a800b004a) (w 0x5400980070546 0x1922009c5330017 0x4c0038ac100e6 0x4bc01940158016)) (q (w 0x1c09483590ed6 0x29c00540258016 0x15fc03c8ae2805b 0xb41ac80650016) (w 0x560058015004a 0x2c2c380910039 0xf5c04980a0803b 0x54006800b003a))) (q (q (w 0x5c005400d805a 0x4c188800a802b 0x1c41d8015001a 0x56c2f9803a800f) (w 0xd4229400b82ce 0x11c076400d812a 0x122c16f4013820e 0x12cc38440158e6e)) (q (w 0x761788017800e 0x7c2012c0130256 0x1fea012c025007e 0x1c00980250492) (w 0x9625980068027 0x8a016c01b0025 0x8e0b8830f0652 0x2fa017c0f30491)))) (q (q (q (w 0x12bc00340238046 0xd6166824e8067 0x2c408380490011 0x265b484070176) (w 0xb441d8007005a 0xee0648012805b 0x159a000c2f50001 0x1a01fc0070966)) (q (w 0x401f80438956 0x11d443e4001805a 0x14f418782f50a1a 0xfe35e879d015e) (w 0xfc3ba82f50101 0x43ea86df0e42 0x601d8013005a 0x4e3fd803b0491))) (q (q (w 0x3fa000c0070002 0x2da4071835d05e6 0xee000802d000e 0xec0f482f3002d) (w 0x15c0008ac1005a 0x201dc001005a 0x1c01d87fb005e 0x400480068003)) (q (w 0x21a000c0011076 0x264cd80a505ea 0x2a8a017c2f50239 0xee00380f70966) (w 0x3ac06680f506c5 0xbcc004403f8802 0x4016803f084a 0x240f480c28013))))))) (q (q (q (q (q (q (w 0x1c5b480010802 0x32c017864a8013 0x24064802d0032 0xb401785508033) (w 0xbe00084010012 0xbc21282f50075 0x4004805d005a 0xbcc09940098032)) (q (w 0x2b04004802d05ea 0x7f400380130012 0x2e2402840018002 0x608580008013) (w 0x184055805503e9 0x27c110806f044a 0x9a4000821901a2 0xf40f84013800e))) (q (q (w 0x1ec425880068033 0x4028801305e2 0x14400c80130556 0x86404f8030805b) (w 0x64028802d05de 0x2c08784f0805b 0x3e2005c09f046e 0xc942f980a300c2)) (q (w 0x96c00581910662 0x1fec1788b23013e 0xbcc0fd402f8086 0xb401780370002) (w 0xdf4036402d8032 0x4ec02281210042 0xcbc35f826701e2 0x58c05e82cb076e)))) (q (q (q (w 0x512010c02d04a2 0x8400c803705e6 0xb600081e68043 0x1a43fa402f800e) (w 0xbc3fd81f105e2 0x10c0198720806f 0xbc04b4033806e 0x62010c0210066)) (q (w 0xf0200cc0210366 0x2ca2010c0070002 0x440378055004e 0x27c068808b0432) (w 0x12c417e4027800e 0x9a411d8027005f 0xc01082b500a2 0x640f480df0002))) (q (q (w 0x12ac06f4027800e 0x9c003801903d2 0xc60868030804f 0x1c00081e703e1) (w 0x1c013802c8067 0x1fec10c802a805b 0xcc01687fb05e6 0x1fd200cc0270032)) (q (w 0x9c000801903ce 0xb41554019800e 0x6601380330032 0x6400380011751) (w 0x12ac0044019804e 0x6400081e7000e 0x12b41704009800e 0x6400080090f5e))))) (q (q (q (q (w 0x41504009800e 0x4c3884019800e 0x1eb43b282f303ba 0x43a587b10da6) (w 0x4dc00982d0804f 0x2425880268057 0x16c0334027800e 0xd6c3fb82630062)) (q (w 0xb600480270042 0x3844098113079d 0x86400082b5013e 0x1c000802703ce) (w 0x9e01680210f76 0x743ac831d0131 0x7601380090eba 0x74000802f004d))) (q (q (w 0xbbc010401d800e 0x12a00ec027003a 0x9a419980590682 0x9e00380010596) (w 0x5e0b18759002e 0x18411080b701b5 0xa541988319048a 0x282016c1630432)) (q (w 0xb6000802d00a2 0x5c0168023003d 0x5e00b802d07d6 0x7e1a380390439) (w 0x9c02c834d0d85 0x1c00082cb04d2 0x1d1c17a801e8047 0x5c3ae875905da)))) (q (q (q (w 0x1c8c1a381e0803f 0x7c00b802305e6 0x7c3dd8009003a 0x6400e8009002e) (w 0xbc40154017803a 0x1fec3fa81f10012 0x7c43fd82f3002e 0xb3c3fa4019802e)) (q (w 0x5c00c8009062a 0x5c0f887fb05e2 0x5c3fd81f105e6 0x1d4011823c8033) (w 0x1fec0f887f50032 0x160028009002e 0x96c04f83d50441 0x12ac002401788ea))) (q (q (w 0x45c00b4005800e 0x30140028009061e 0x260028029000a 0xbcc00484b50e41) (w 0x1fec0f880010f5e 0x7c40d98007000a 0x193c0094005800a 0x3841e58251045a)) (q (w 0x1c8c18482be8013 0x40400483db076a 0x159c14a80050c92 0x192400081f68027) (w 0x12c43d24017800e 0x5a00cc0070002 0x14010801305e6 0x1d12009c0070956)))))) (q (q (q (q (q (w 0xffc3a586cb032e 0x199417880070002 0x5e00083ff0ab6 0x136400b84b10591) (w 0xc1c00380050002 0x6400285670c92 0x4e00384ab0026 0xf2c0f9806b01a9)) (q (w 0xb2c04f827b023e 0x86407080090006 0xafa001c007052a 0xc0b68405001a) (w 0x8400187230ace 0xe02186490ace 0xa004c391000d 0x1c8a001c00905e2))) (q (q (w 0x159c32480030166 0x1c00280130956 0x7aa001c0070966 0x7c417982f101a6) (w 0x402004c003000a 0x7c4002800905e6 0xc00280fb0006 0x1c4400580348007)) (q (w 0xacc34285ef06ce 0x35c4f089eb05f2 0x436987a50756 0x1c28c80030172) (w 0x5ec0eb8569095a 0xc09282a716ce 0x75a002c0070002 0x2e400282f30a66)))) (q (q (q (w 0x40018125054e 0x5440eb4005800e 0x49415380b905e2 0x1c00280010006) (w 0xc05c800505de 0x4940268062800b 0x2600380010006 0xc05c800f06ed)) (q (w 0xd840ac82b28017 0x240eb82f30016 0x400282b90a66 0x1600380030172) (w 0x24178817903ad 0xc05c8001000a 0xe844844005800e 0x26c0448123018e))) (q (q (w 0x404069846708da 0xbcc24f400b8002 0x245c32480b90002 0x49400284030016) (w 0xa005c0070006 0x1c8a005c00b093a 0x1a006c003050e 0x1924000800d0a8a)) (q (w 0xc41d80050016 0xaec00a829e800b 0x4941b082b3061e 0x127c0038003000a) (w 0xc299865d0002 0x14081400b800e 0x2e4178800b0006 0x2b8439140058006))))) (q (q (q (w 0x1ec2005c0030cba 0x22006c00102a2 0x14006800b098e 0xc05c82f3000b) (w 0x42d0849e8013 0x14001865d0172 0x104001c0070012 0x16001857700be)) (q (w 0x2b5a004cac10005 0x2e0088269023e 0xa006c7a10005 0x2e240fb400f8036) (w 0x2a008c0010ace 0x159c00187110d5a 0x1c00284b10002 0x4402180070966))) (q (q (w 0x9400384ab000e 0x45a8400b8012 0xc13e80070016 0x1600782f5000a) (w 0x34085849f000d 0x64a002c001000a 0x43d7800d096a 0x1acc003800b0006)) (w 0x480050006 0x0 0x0 0x0)))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H1_R1.H3 := by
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
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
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
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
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
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z441 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z451 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z465 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z655 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z671 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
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
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z769 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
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
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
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
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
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
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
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
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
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
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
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
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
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
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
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
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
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
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2714 := (m.upC 52 0 [54, 60, 36] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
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
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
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
  have Z3158 := (m.sepC 61 (by decide))
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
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
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3896 := (m.pairC 2 1 11 0 (by decide))
  have Z3897 := (m.pairC 2 0 13 0 (by decide))
  have Z3898 := (m.pairC 2 1 13 0 (by decide))
  have Z3899 := (m.pairC 2 0 19 0 (by decide))
  have Z3900 := (m.pairC 2 1 19 0 (by decide))
  have Z3901 := (m.pairC 2 0 21 0 (by decide))
  have Z3902 := (m.pairC 2 1 21 0 (by decide))
  have Z3903 := (m.pairC 2 0 25 0 (by decide))
  have Z3904 := (m.pairC 2 1 25 0 (by decide))
  have Z3905 := (m.pairC 2 0 26 0 (by decide))
  have Z3906 := (m.pairC 2 1 26 0 (by decide))
  have Z3907 := (m.pairC 2 0 28 0 (by decide))
  have Z3908 := (m.pairC 2 1 28 0 (by decide))
  have Z3913 := (m.pairC 2 1 32 0 (by decide))
  have Z3916 := (m.pairC 2 1 35 0 (by decide))
  have Z3917 := (m.pairC 2 0 38 0 (by decide))
  have Z3919 := (m.pairC 2 1 38 0 (by decide))
  have Z3920 := (m.pairC 2 1 38 1 (by decide))
  have Z3923 := (m.pairC 2 0 42 0 (by decide))
  have Z3924 := (m.pairC 2 1 42 0 (by decide))
  have Z3926 := (m.pairC 2 1 47 0 (by decide))
  have Z3927 := (m.pairC 2 0 49 0 (by decide))
  have Z3928 := (m.pairC 2 1 49 0 (by decide))
  have Z3929 := (m.pairC 2 0 50 0 (by decide))
  have Z3930 := (m.pairC 2 1 50 0 (by decide))
  have Z3931 := (m.pairC 2 0 55 0 (by decide))
  have Z3932 := (m.pairC 2 1 55 0 (by decide))
  have Z3933 := (m.pairC 2 0 59 0 (by decide))
  have Z3934 := (m.pairC 2 1 59 0 (by decide))
  have Z3936 := (m.pairC 2 1 61 0 (by decide))
  have Z3938 := (m.pairC 2 1 62 0 (by decide))
  have Z3939 := (m.pairC 11 0 13 0 (by decide))
  have Z3940 := (m.pairC 11 0 19 0 (by decide))
  have Z3941 := (m.pairC 11 0 21 0 (by decide))
  have Z3942 := (m.pairC 11 0 25 0 (by decide))
  have Z3943 := (m.pairC 11 0 26 0 (by decide))
  have Z3944 := (m.pairC 11 0 28 0 (by decide))
  have Z3946 := (m.pairC 11 0 32 0 (by decide))
  have Z3948 := (m.pairC 11 0 35 0 (by decide))
  have Z3949 := (m.pairC 11 0 38 0 (by decide))
  have Z3952 := (m.pairC 11 0 42 0 (by decide))
  have Z3954 := (m.pairC 11 0 49 0 (by decide))
  have Z3955 := (m.pairC 11 0 50 0 (by decide))
  have Z3956 := (m.pairC 11 0 55 0 (by decide))
  have Z3957 := (m.pairC 11 0 59 0 (by decide))
  have Z3958 := (m.pairC 11 0 61 0 (by decide))
  have Z3959 := (m.pairC 11 0 62 0 (by decide))
  have Z3960 := (m.pairC 13 0 19 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
  have Z3962 := (m.pairC 13 0 25 0 (by decide))
  have Z3963 := (m.pairC 13 0 26 0 (by decide))
  have Z3964 := (m.pairC 13 0 28 0 (by decide))
  have Z3966 := (m.pairC 13 0 32 0 (by decide))
  have Z3968 := (m.pairC 13 0 35 0 (by decide))
  have Z3969 := (m.pairC 13 0 38 0 (by decide))
  have Z3970 := (m.pairC 13 0 38 1 (by decide))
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
  have Z3982 := (m.pairC 19 0 26 0 (by decide))
  have Z3983 := (m.pairC 19 0 28 0 (by decide))
  have Z3985 := (m.pairC 19 0 32 0 (by decide))
  have Z3987 := (m.pairC 19 0 35 0 (by decide))
  have Z3988 := (m.pairC 19 0 38 0 (by decide))
  have Z3989 := (m.pairC 19 0 38 1 (by decide))
  have Z3991 := (m.pairC 19 0 42 0 (by decide))
  have Z3992 := (m.pairC 19 0 47 0 (by decide))
  have Z3993 := (m.pairC 19 0 49 0 (by decide))
  have Z3994 := (m.pairC 19 0 50 0 (by decide))
  have Z3995 := (m.pairC 19 0 55 0 (by decide))
  have Z3996 := (m.pairC 19 0 59 0 (by decide))
  have Z3997 := (m.pairC 19 0 61 0 (by decide))
  have Z3998 := (m.pairC 19 0 62 0 (by decide))
  have Z3999 := (m.pairC 21 0 25 0 (by decide))
  have Z4000 := (m.pairC 21 0 26 0 (by decide))
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
  have Z4003 := (m.pairC 21 0 32 0 (by decide))
  have Z4005 := (m.pairC 21 0 35 0 (by decide))
  have Z4006 := (m.pairC 21 0 38 0 (by decide))
  have Z4007 := (m.pairC 21 0 38 1 (by decide))
  have Z4009 := (m.pairC 21 0 42 0 (by decide))
  have Z4010 := (m.pairC 21 0 47 0 (by decide))
  have Z4011 := (m.pairC 21 0 49 0 (by decide))
  have Z4012 := (m.pairC 21 0 50 0 (by decide))
  have Z4013 := (m.pairC 21 0 55 0 (by decide))
  have Z4014 := (m.pairC 21 0 59 0 (by decide))
  have Z4015 := (m.pairC 21 0 61 0 (by decide))
  have Z4016 := (m.pairC 21 0 62 0 (by decide))
  have Z4017 := (m.pairC 25 0 26 0 (by decide))
  have Z4018 := (m.pairC 25 0 28 0 (by decide))
  have Z4020 := (m.pairC 25 0 32 0 (by decide))
  have Z4022 := (m.pairC 25 0 35 0 (by decide))
  have Z4023 := (m.pairC 25 0 38 0 (by decide))
  have Z4024 := (m.pairC 25 0 38 1 (by decide))
  have Z4026 := (m.pairC 25 0 42 0 (by decide))
  have Z4027 := (m.pairC 25 0 47 0 (by decide))
  have Z4028 := (m.pairC 25 0 49 0 (by decide))
  have Z4029 := (m.pairC 25 0 50 0 (by decide))
  have Z4030 := (m.pairC 25 0 55 0 (by decide))
  have Z4031 := (m.pairC 25 0 59 0 (by decide))
  have Z4032 := (m.pairC 25 0 61 0 (by decide))
  have Z4033 := (m.pairC 25 0 62 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4038 := (m.pairC 26 0 35 0 (by decide))
  have Z4039 := (m.pairC 26 0 38 0 (by decide))
  have Z4040 := (m.pairC 26 0 38 1 (by decide))
  have Z4042 := (m.pairC 26 0 42 0 (by decide))
  have Z4043 := (m.pairC 26 0 47 0 (by decide))
  have Z4044 := (m.pairC 26 0 49 0 (by decide))
  have Z4045 := (m.pairC 26 0 50 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 59 0 (by decide))
  have Z4048 := (m.pairC 26 0 61 0 (by decide))
  have Z4049 := (m.pairC 26 0 62 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4053 := (m.pairC 28 0 35 0 (by decide))
  have Z4054 := (m.pairC 28 0 38 0 (by decide))
  have Z4055 := (m.pairC 28 0 38 1 (by decide))
  have Z4057 := (m.pairC 28 0 42 0 (by decide))
  have Z4058 := (m.pairC 28 0 47 0 (by decide))
  have Z4059 := (m.pairC 28 0 49 0 (by decide))
  have Z4060 := (m.pairC 28 0 50 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 59 0 (by decide))
  have Z4063 := (m.pairC 28 0 61 0 (by decide))
  have Z4064 := (m.pairC 28 0 62 0 (by decide))
  have Z4081 := (m.pairC 32 0 38 0 (by decide))
  have Z4087 := (m.pairC 32 0 42 0 (by decide))
  have Z4091 := (m.pairC 32 0 49 0 (by decide))
  have Z4093 := (m.pairC 32 0 50 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4103 := (m.pairC 35 0 38 0 (by decide))
  have Z4104 := (m.pairC 35 0 38 1 (by decide))
  have Z4106 := (m.pairC 35 0 42 0 (by decide))
  have Z4107 := (m.pairC 35 0 47 0 (by decide))
  have Z4108 := (m.pairC 35 0 49 0 (by decide))
  have Z4109 := (m.pairC 35 0 50 0 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4116 := (m.pairC 38 0 42 0 (by decide))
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
  have Z4141 := (m.pairC 42 0 49 0 (by decide))
  have Z4142 := (m.pairC 42 0 50 0 (by decide))
  have Z4143 := (m.pairC 42 0 55 0 (by decide))
  have Z4144 := (m.pairC 42 0 59 0 (by decide))
  have Z4145 := (m.pairC 42 0 61 0 (by decide))
  have Z4147 := (m.pairC 47 0 49 0 (by decide))
  have Z4148 := (m.pairC 47 0 50 0 (by decide))
  have Z4149 := (m.pairC 47 0 55 0 (by decide))
  have Z4150 := (m.pairC 47 0 59 0 (by decide))
  have Z4151 := (m.pairC 47 0 61 0 (by decide))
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
  intro h28 h30 h52 h58 h59 h64 h73 h96 h105 h107 h109 h128
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u73 := negOk (f:=f) (i:=73) (fun eq => h73 ((cell (p:=z) (x:=8) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u105 := posOk (f:=f) (i:=105) ((cell (p:=z) (x:=40) (s:=1) (by decide) (by decide)).mpr h105)
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u94 := (R u30 Z1500 30)
  have u32 := (R u96 Z1606 96)
  have u37 := Z1871
  have u101 := Z1872
  have u41 := (R u105 Z2064 105)
  have u116 := (R u52 Z2647 52)
  have u57 := Z2912
  have u121 := Z2913
  have u122 := (R u121 (R u105 Z2933 105) 121)
  have u123 := (R u121 (R u105 Z2937 105) 121)
  have u125 := (R u121 (R u105 Z2940 105) 121)
  have u113 := (R u121 (R u105 Z2942 105) 121)
  have u89 := (R u121 (R u105 Z2944 105) 121)
  have u5 := Z3893
  have u69 := Z3894
  have u97 := (R u105 (R u101 (R u65 Z1703 65) 101) 105)
  have u106 := (R (R (R u105 (R (R Z2112 u73 73) u97 97) 105) u107 107) u109 109)
  have u42 := (R u106 Z2117 106)
  have good : Claims4 f s2442906 := ⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z1050,(R u106 Z2260 106),Z3613⟩,⟨(R u71 Z328 71),(R u30 Z1293 30),(R (R (R Z2589 u113 113) u116 116) u122 122),Z3883⟩,⟨(R (R (R Z647 u69 69) u73 73) u109 109),Z1571,Z2794,Z3977⟩,⟨(R u65 Z849 65),(R u37 Z1907 37),(R (R (R (R Z3206 u94 94) u122 122) u125 125) u128 128),Z4055⟩⟩,⟨⟨(R u65 Z69 65),Z1109,Z2345,Z3691⟩,⟨(R u71 Z368 71),Z1384,(R (R Z2646 u113 113) u123 123),Z3913⟩,⟨(R Z701 u94 94),Z1595,Z2833,Z3996⟩,⟨Z895,(R u37 (R u7 Z1973 7) 37),Z3318,Z4103⟩⟩,⟨⟨Z164,(R u71 Z1169 71),Z2389,Z3767⟩,⟨(R u106 Z481 106),(R u96 Z1431 96),(R u52 Z2663 52),Z3936⟩,⟨(R u71 Z749 71),(R u106 Z1749 106),Z2895,Z4015⟩,⟨Z916,Z2051,Z3388,Z4125⟩⟩,⟨⟨Z287,(R u96 Z1222 96),Z2476,Z3840⟩,⟨(R (R Z545 u73 73) u107 107),(R (R (R Z1498 u89 89) u94 94) u125 125),Z2758,Z3958⟩,⟨Z795,Z1840,(R (R (R Z3101 u122 122) u123 123) u128 128),Z4034⟩,⟨Z964,(R (R u106 Z2169 106) u122 122),Z3564,Z4151⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u69 69) u73 73) u97 97),Z1058,(R u106 Z2264 106),Z3644⟩,⟨Z334,(R (R (R Z1336 u89 89) u94 94) u122 122),(R (R Z2593 u116 116) u122 122),Z3897⟩,⟨(R u30 Z664 30),(R u96 Z1580 96),Z2798,Z3981⟩,⟨Z873,(R u101 Z1932 101),Z3211,Z4060⟩⟩,⟨⟨(R u7 (R u1 Z89 1) 7),(R Z1126 u94 94),(R u106 Z2368 106),Z3721⟩,⟨(R u1 Z395 1),(R (R Z1391 u89 89) u123 123),(R u52 Z2651 52),Z3920⟩,⟨(R u7 Z713 7),(R u96 Z1649 96),Z2839,Z4000⟩,⟨Z902,(R u101 (R u71 Z1999 71) 101),Z3324,Z4108⟩⟩,⟨⟨Z183,(R u71 Z1175 71),(R (R Z2429 u107 107) u109 109),Z3784⟩,⟨(R u106 Z485 106),Z1436,(R u52 Z2667 52),Z3941⟩,⟨Z759,Z1754,(R Z2908 u116 116),Z4020⟩,⟨Z926,Z2056,Z3432,Z4129⟩⟩,⟨⟨Z293,(R u96 Z1226 96),(R Z2485 u128 128),Z3860⟩,⟨(R Z571 u28 28),(R u30 Z1508 30),Z2770,Z3962⟩,⟨(R u96 Z800 96),(R Z1868 u116 116),(R u57 Z3106 57),Z4040⟩,⟨Z970,(R Z2195 u59 59),Z3575,Z4156⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z1072 u69 69),(R Z2274 u107 107),Z3656⟩,⟨(R u7 Z343 7),Z1341,Z2606,Z3901⟩,⟨Z682,(R u96 Z1584 96),Z2804,Z3987⟩,⟨Z879,(R u101 Z1937 101),(R (R Z3234 u59 59) u64 64),Z4064⟩⟩,⟨⟨(R u71 (R u65 Z115 65) 71),(R u7 Z1146 7),(R u106 Z2373 106),Z3743⟩,⟨Z443,Z1422,(R u52 Z2655 52),Z3927⟩,⟨(R u71 Z733 71),(R (R u96 (R Z1656 u94 94) 96) u128 128),Z2850,Z4006⟩,⟨Z906,Z2025,Z3333,Z4112⟩⟩,⟨⟨Z187,(R u96 Z1210 96),Z2439,Z3823⟩,⟨Z496,Z1444,(R u37 Z2712 37),Z3946⟩,⟨Z773,(R Z1761 u97 97),(R u57 Z2923 57),(R Z4026 u107 107)⟩,⟨Z944,Z2060,Z3439,(R Z4142 u107 107)⟩⟩,⟨⟨(R u7 Z306 7),(R u57 Z1239 57),(R u57 Z2493 57),Z3864⟩,⟨Z593,(R u30 Z1518 30),Z2783,Z3968⟩,⟨Z806,(R u37 Z1879 37),(R u57 Z3116 57),Z4045⟩,⟨Z1017,Z2229,Z3596,Z4160⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z1103,Z2332,Z3666⟩,⟨(R u71 Z363 71),(R (R Z1363 u28 28) u59 59),(R (R (R Z2641 u113 113) u116 116) u123 123),Z3905⟩,⟨Z693,(R u96 Z1589 96),Z2811,Z3992⟩,⟨Z885,(R u101 Z1941 101),(R (R (R Z3259 u123 123) u125 125) u128 128),Z4093⟩⟩,⟨⟨Z141,(R u71 Z1161 71),Z2382,Z3760⟩,⟨(R Z465 u42 42),(R u96 Z1427 96),(R u52 Z2659 52),Z3931⟩,⟨(R u71 Z742 71),(R u37 (R u1 Z1672 1) 37),Z2858,Z4011⟩,⟨Z910,Z2031,Z3382,Z4121⟩⟩,⟨⟨Z192,(R u96 Z1217 96),(R Z2460 u64 64),Z3830⟩,⟨Z509,Z1487,(R u101 Z2742 101),Z3954⟩,⟨Z785,(R (R Z1813 u97 97) u107 107),Z3052,Z4030⟩,⟨Z950,(R u106 (R u105 Z2150 105) 106),Z3505,Z4147⟩⟩,⟨⟨(R u71 Z319 71),(R u57 Z1248 57),(R u52 Z2545 52),Z3874⟩,⟨Z597,Z1553,Z2790,Z3973⟩,⟨(R u1 Z827 1),(R u101 Z1892 101),(R u30 Z3168 30),Z4049⟩,⟨(R Z1021 u116 116),Z2233,Z3602,Z4164⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z1051,(R u106 Z2261 106),Z3620⟩,⟨(R u71 Z330 71),(R (R Z1312 u28 28) u58 58),(R (R Z2590 u113 113) u116 116),Z3885⟩,⟨(R (R (R Z651 u69 69) u73 73) u109 109),Z1572,Z2795,Z3978⟩,⟨(R (R Z859 u89 89) u113 113),(R u37 Z1908 37),(R (R (R (R Z3207 u94 94) u122 122) u125 125) u128 128),(R Z4057 u107 107)⟩⟩,⟨⟨(R u65 Z71 65),(R Z1123 u94 94),(R Z2354 u42 42),Z3696⟩,⟨(R u71 Z369 71),(R Z1388 u89 89),(R u52 Z2648 52),Z3916⟩,⟨(R Z702 u94 94),Z1605,Z2834,Z3997⟩,⟨Z897,(R u37 (R u7 Z1974 7) 37),Z3319,Z4104⟩⟩,⟨⟨Z178,(R u71 Z1171 71),Z2392,Z3774⟩,⟨(R u106 Z482 106),(R u96 Z1432 96),(R u52 Z2664 52),Z3938⟩,⟨(R u71 Z751 71),Z1750,Z2901,Z4016⟩,⟨Z917,Z2053,Z3390,Z4126⟩⟩,⟨⟨Z288,(R u96 Z1223 96),(R Z2482 u128 128),Z3854⟩,⟨Z546,(R u30 Z1505 30),Z2764,Z3959⟩,⟨(R u96 Z796 96),Z1857,(R (R (R Z3102 u116 116) u122 122) u123 123),Z4036⟩,⟨Z966,(R (R Z2191 u41 41) u59 59),Z3569,Z4153⟩⟩⟩,⟨⟨⟨Z35,Z1060,(R u106 Z2265 106),Z3645⟩,⟨(R u7 Z339 7),(R (R (R Z1337 u89 89) u94 94) u122 122),Z2594,Z3898⟩,⟨(R u30 Z671 30),(R u96 Z1581 96),Z2799,Z3982⟩,⟨Z875,(R u101 Z1933 101),Z3226,Z4061⟩⟩,⟨⟨(R u7 (R u1 Z99 1) 7),(R Z1127 u94 94),Z2369,Z3722⟩,⟨(R Z410 u41 41),(R Z1392 u123 123),(R u52 Z2652 52),(R Z3923 u107 107)⟩,⟨(R u7 Z714 7),(R u96 (R Z1653 u94 94) 96),Z2841,Z4001⟩,⟨Z903,(R u101 (R u71 Z2000 71) 101),Z3327,Z4109⟩⟩,⟨⟨Z184,Z1177,(R (R Z2430 u107 107) u109 109),Z3789⟩,⟨(R u106 Z486 106),(R u96 Z1437 96),(R u52 Z2670 52),Z3942⟩,⟨Z765,(R u106 Z1755 106),(R Z2909 u128 128),Z4022⟩,⟨Z932,Z2057,Z3433,Z4130⟩⟩,⟨⟨(R Z295 u69 69),Z1227,(R Z2486 u128 128),Z3861⟩,⟨(R Z572 u28 28),(R u30 Z1509 30),Z2771,Z3963⟩,⟨(R u96 Z801 96),(R Z1869 u116 116),(R u57 Z3110 57),(R Z4042 u107 107)⟩,⟨(R u52 Z977 52),(R (R Z2196 u41 41) u59 59),Z3577,Z4157⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z1075 u69 69),(R u37 Z2290 37),Z3661⟩,⟨(R u7 Z344 7),Z1352,Z2607,Z3902⟩,⟨Z683,(R u96 Z1585 96),Z2805,Z3988⟩,⟨Z881,(R u101 Z1938 101),(R (R Z3236 u59 59) u64 64),Z4081⟩⟩,⟨⟨(R u71 (R u65 Z125 65) 71),(R u7 Z1148 7),(R u106 Z2374 106),Z3756⟩,⟨Z451,Z1424,(R u52 Z2656 52),Z3928⟩,⟨(R u71 Z736 71),(R (R u96 Z1657 96) u128 128),Z2853,Z4007⟩,⟨Z907,Z2026,Z3339,Z4113⟩⟩,⟨⟨Z188,Z1212,Z2444,Z3824⟩,⟨Z499,Z1447,(R u37 Z2714 37),Z3948⟩,⟨Z776,Z1765,(R u57 Z2925 57),Z4027⟩,⟨Z945,(R u106 (R u105 Z2144 105) 106),Z3469,(R Z4143 u107 107)⟩⟩,⟨⟨(R u7 Z315 7),(R u57 Z1242 57),(R u57 Z2497 57),Z3866⟩,⟨Z594,(R u30 Z1519 30),Z2784,Z3969⟩,⟨(R u1 Z814 1),(R u37 Z1880 37),(R u57 Z3117 57),Z4046⟩,⟨(R Z1018 u116 116),Z2230,Z3598,Z4161⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z1105,Z2333,Z3668⟩,⟨(R u71 Z364 71),(R (R Z1364 u28 28) u59 59),(R (R (R Z2642 u113 113) u116 116) u123 123),Z3906⟩,⟨Z696,Z1590,Z2815,Z3993⟩,⟨Z891,Z1957,(R (R (R Z3260 u123 123) u125 125) u128 128),Z4095⟩⟩,⟨⟨Z155,(R u71 Z1163 71),Z2383,Z3762⟩,⟨Z477,Z1428,(R u52 Z2660 52),Z3932⟩,⟨(R u71 Z745 71),(R u37 (R u1 Z1678 1) 37),Z2859,Z4012⟩,⟨Z912,Z2034,Z3384,Z4122⟩⟩,⟨⟨Z247,(R u96 Z1219 96),(R Z2461 u64 64),Z3833⟩,⟨Z512,(R (R (R Z1495 u89 89) u94 94) u125 125),(R (R Z2748 u113 113) u125 125),Z3955⟩,⟨(R u96 Z787 96),(R (R Z1817 u97 97) u107 107),(R (R (R (R Z3075 u28 28) u58 58) u59 59) u64 64),Z4031⟩,⟨Z952,(R u106 (R u105 Z2152 105) 106),Z3515,Z4148⟩⟩,⟨⟨(R u71 Z320 71),(R u57 Z1250 57),(R u52 Z2554 52),Z3875⟩,⟨Z598,Z1564,Z2791,Z3974⟩,⟨Z833,(R u101 Z1896 101),(R u30 Z3178 30),Z4051⟩,⟨(R Z1022 u116 116),Z2241,Z3609,Z4165⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z1053,(R u106 Z2262 106),Z3635⟩,⟨(R u71 Z331 71),Z1328,(R (R (R Z2591 u113 113) u116 116) u122 122),Z3886⟩,⟨Z652,(R Z1574 u32 32),Z2796,Z3979⟩,⟨Z864,(R u37 Z1910 37),(R (R (R Z3208 u94 94) u125 125) u128 128),Z4058⟩⟩,⟨⟨Z87,(R Z1124 u94 94),(R u106 Z2366 106),Z3716⟩,⟨(R u71 Z370 71),(R (R Z1389 u89 89) u123 123),(R u52 Z2649 52),Z3917⟩,⟨(R Z703 u94 94),(R u96 Z1637 96),Z2836,Z3998⟩,⟨Z899,(R u101 (R u71 Z1988 71) 101),Z3321,(R Z4106 u107 107)⟩⟩,⟨⟨Z181,(R u71 Z1172 71),Z2406,Z3775⟩,⟨Z483,(R u96 Z1433 96),(R u52 Z2665 52),Z3939⟩,⟨Z754,(R u106 Z1752 106),(R (R Z2906 u116 116) u128 128),Z4017⟩,⟨Z919,Z2054,Z3401,Z4127⟩⟩,⟨⟨Z290,Z1224,Z2483,Z3858⟩,⟨(R Z569 u28 28),(R u30 Z1506 30),Z2767,Z3960⟩,⟨Z797,(R Z1865 u116 116),(R (R (R Z3103 u116 116) u123 123) u128 128),Z4038⟩,⟨Z967,(R (R Z2193 u41 41) u59 59),Z3570,Z4154⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z1064,Z2266,Z3649⟩,⟨(R u7 Z341 7),(R (R Z1338 u89 89) u122 122),(R u52 Z2600 52),Z3899⟩,⟨Z679,(R u96 Z1582 96),Z2801,Z3983⟩,⟨Z877,(R u101 Z1934 101),(R (R Z3232 u59 59) u64 64),Z4062⟩⟩,⟨⟨(R u7 (R u1 Z100 1) 7),(R Z1128 u94 94),Z2371,Z3724⟩,⟨Z440,(R (R Z1393 u89 89) u123 123),(R u52 Z2653 52),(R Z3924 u107 107)⟩,⟨(R u7 Z722 7),(R (R u96 (R Z1654 u94 94) 96) u128 128),Z2843,Z4003⟩,⟨Z904,Z2011,Z3328,Z4110⟩⟩,⟨⟨Z185,Z1183,(R (R Z2434 u107 107) u109 109),Z3794⟩,⟨(R Z487 u73 73),(R u96 Z1438 96),Z2700,Z3943⟩,⟨Z769,(R u106 Z1756 106),(R (R Z2910 u116 116) u128 128),Z4023⟩,⟨Z935,Z2058,Z3434,Z4131⟩⟩,⟨⟨(R Z296 u69 69),(R u96 Z1228 96),(R Z2487 u128 128),Z3862⟩,⟨Z577,(R u30 Z1510 30),Z2780,Z3964⟩,⟨(R u96 Z803 96),(R Z1870 u116 116),(R u57 Z3111 57),Z4043⟩,⟨(R u52 Z980 52),Z2223,Z3578,Z4158⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z1076,(R Z2299 u41 41),Z3663⟩,⟨(R u71 Z361 71),Z1353,Z2613,Z3903⟩,⟨Z685,(R u96 Z1586 96),Z2806,Z3989⟩,⟨Z882,(R u101 Z1939 101),Z3257,(R Z4087 u107 107)⟩⟩,⟨⟨(R u71 (R u65 Z126 65) 71),(R u7 Z1149 7),Z2375,Z3757⟩,⟨Z452,(R u96 Z1425 96),(R u52 Z2657 52),Z3929⟩,⟨(R u71 Z739 71),(R (R u96 (R Z1658 u94 94) 96) u128 128),Z2855,(R Z4009 u107 107)⟩,⟨Z908,Z2028,Z3341,(R Z4116 u107 107)⟩⟩,⟨⟨Z189,(R u96 Z1213 96),(R Z2456 u64 64),Z3825⟩,⟨Z500,(R u30 Z1450 30),(R u101 Z2729 101),Z3949⟩,⟨(R Z779 u32 32),Z1773,(R u57 Z2927 57),Z4028⟩,⟨Z947,(R u106 (R u105 Z2145 105) 106),Z3477,(R Z4144 u107 107)⟩⟩,⟨⟨(R u7 Z316 7),(R u57 Z1244 57),Z2511,Z3868⟩,⟨Z595,(R u30 Z1520 30),Z2786,Z3970⟩,⟨(R u1 Z819 1),(R u37 Z1885 37),(R u57 Z3118 57),Z4047⟩,⟨(R Z1019 u116 116),Z2231,Z3599,Z4162⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z1106,Z2343,Z3670⟩,⟨(R u71 Z366 71),(R (R Z1365 u28 28) u59 59),(R (R Z2643 u113 113) u116 116),Z3907⟩,⟨(R Z699 u94 94),Z1592,Z2817,Z3994⟩,⟨Z892,(R u37 (R u7 Z1962 7) 37),(R (R Z3262 u123 123) u128 128),Z4097⟩⟩,⟨⟨Z158,(R u71 Z1165 71),Z2385,Z3763⟩,⟨(R u106 Z479 106),Z1429,(R u52 Z2661 52),Z3933⟩,⟨(R u71 Z746 71),(R Z1734 u42 42),(R Z2883 u64 64),Z4013⟩,⟨Z913,Z2048,Z3385,Z4123⟩⟩,⟨⟨Z284,Z1220,Z2463,Z3835⟩,⟨Z525,(R (R (R Z1496 u89 89) u94 94) u125 125),Z2753,Z3956⟩,⟨(R u96 Z790 96),Z1818,(R (R (R (R Z3099 u116 116) u122 122) u123 123) u128 128),Z4032⟩,⟨Z958,(R u106 Z2154 106),Z3519,Z4149⟩⟩,⟨⟨(R u71 Z321 71),(R u57 Z1251 57),(R Z2566 u58 58),Z3880⟩,⟨Z599,Z1565,Z2792,Z3975⟩,⟨(R u65 Z840 65),(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u109 109),(R (R Z3179 u58 58) u64 64),Z4053⟩,⟨Z1023,Z2242,Z3610,Z4166⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z1054,(R u106 Z2263 106),Z3641⟩,⟨(R u71 (R Z333 u69 69) 71),(R (R Z1335 u89 89) u94 94),(R (R Z2592 u113 113) u122 122),Z3896⟩,⟨(R u30 Z655 30),(R Z1577 u32 32),Z2797,Z3980⟩,⟨Z869,(R u37 Z1913 37),(R (R (R Z3209 u94 94) u122 122) u125 125),Z4059⟩⟩,⟨⟨Z88,Z1125,(R u106 Z2367 106),Z3719⟩,⟨Z386,(R (R Z1390 u89 89) u123 123),(R u52 Z2650 52),Z3919⟩,⟨(R Z704 u94 94),(R u96 Z1638 96),Z2837,Z3999⟩,⟨Z901,(R u101 (R u71 Z1997 71) 101),Z3322,Z4107⟩⟩,⟨⟨Z182,(R u71 Z1174 71),Z2418,Z3776⟩,⟨(R u106 Z484 106),Z1435,(R u52 Z2666 52),Z3940⟩,⟨Z758,(R u106 Z1753 106),(R (R Z2907 u116 116) u128 128),Z4018⟩,⟨Z922,Z2055,Z3413,Z4128⟩⟩,⟨⟨Z291,(R u96 Z1225 96),(R Z2484 u128 128),Z3859⟩,⟨(R Z570 u28 28),(R u30 Z1507 30),Z2768,Z3961⟩,⟨(R u96 Z798 96),(R Z1867 u116 116),(R (R (R Z3104 u116 116) u122 122) u128 128),Z4039⟩,⟨Z969,(R (R Z2194 u41 41) u59 59),Z3572,Z4155⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z1067,Z2269,Z3651⟩,⟨(R u7 Z342 7),(R (R (R Z1339 u89 89) u94 94) u122 122),(R u52 Z2604 52),Z3900⟩,⟨Z680,(R u96 Z1583 96),Z2802,Z3985⟩,⟨Z878,(R u101 Z1935 101),(R (R Z3233 u59 59) u64 64),Z4063⟩⟩,⟨⟨(R u7 (R u1 Z101 1) 7),(R u7 Z1145 7),(R u106 Z2372 106),Z3735⟩,⟨Z441,(R u96 Z1421 96),(R u52 Z2654 52),Z3926⟩,⟨(R u7 Z725 7),(R (R u96 (R Z1655 u94 94) 96) u128 128),Z2845,Z4005⟩,⟨Z905,Z2022,Z3331,Z4111⟩⟩,⟨⟨Z186,Z1209,Z2435,Z3820⟩,⟨Z493,(R u96 Z1439 96),(R u37 Z2703 37),Z3944⟩,⟨Z771,(R u106 Z1758 106),(R (R Z2911 u116 116) u128 128),Z4024⟩,⟨Z940,Z2059,Z3437,(R Z4141 u107 107)⟩⟩,⟨⟨(R u7 Z304 7),Z1231,(R u57 Z2490 57),Z3863⟩,⟨Z580,(R u30 Z1517 30),Z2781,Z3966⟩,⟨(R u96 Z804 96),(R u37 Z1873 37),(R u57 Z3112 57),Z4044⟩,⟨(R Z991 u28 28),Z2228,Z3579,Z4159⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z1099,Z2329,Z3665⟩,⟨(R u71 Z362 71),Z1358,(R Z2620 u59 59),Z3904⟩,⟨Z687,(R u96 Z1588 96),Z2808,(R Z3991 u107 107)⟩,⟨Z884,(R u101 Z1940 101),(R (R (R Z3258 u123 123) u125 125) u128 128),Z4091⟩⟩,⟨⟨(R u71 (R u65 Z127 65) 71),(R u71 Z1158 71),(R Z2379 u109 109),Z3758⟩,⟨Z454,(R u96 Z1426 96),(R u52 Z2658 52),Z3930⟩,⟨(R u71 Z740 71),(R u37 (R u1 Z1666 1) 37),Z2856,Z4010⟩,⟨Z909,Z2029,Z3359,Z4120⟩⟩,⟨⟨Z191,Z1215,(R Z2458 u64 64),Z3829⟩,⟨Z503,Z1473,(R u101 Z2736 101),(R Z3952 u107 107)⟩,⟨(R Z782 u32 32),Z1788,(R (R (R u57 (R Z2929 u41 41) 57) u58 58) u59 59),Z4029⟩,⟨Z948,(R u106 (R u105 Z2148 105) 106),Z3491,(R Z4145 u107 107)⟩⟩,⟨⟨(R u7 (R Z317 u5 5) 7),(R u57 Z1245 57),Z2541,Z3873⟩,⟨Z596,(R (R u30 Z1521 30) u32 32),Z2788,(R Z3972 u107 107)⟩,⟨(R u1 Z821 1),(R u37 (R Z1888 u5 5) 37),Z3158,Z4048⟩,⟨(R Z1020 u116 116),Z2232,Z3601,Z4163⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z1108,Z2344,Z3689⟩,⟨(R u71 Z367 71),(R (R Z1366 u28 28) u59 59),(R (R (R Z2644 u113 113) u116 116) u123 123),Z3908⟩,⟨Z700,Z1594,Z2829,Z3995⟩,⟨Z894,(R u37 (R u7 Z1971 7) 37),(R (R Z3263 u123 123) u125 125),Z4099⟩⟩,⟨⟨Z161,(R u71 Z1167 71),Z2388,Z3764⟩,⟨Z480,Z1430,(R u52 Z2662 52),Z3934⟩,⟨(R u71 Z748 71),(R Z1737 u42 42),Z2889,Z4014⟩,⟨Z914,Z2049,Z3386,Z4124⟩⟩,⟨⟨Z285,Z1221,Z2470,Z3837⟩,⟨(R (R Z541 u73 73) u107 107),(R (R Z1497 u94 94) u125 125),Z2755,Z3957⟩,⟨(R u96 Z794 96),(R u52 Z1824 52),(R (R (R (R Z3100 u116 116) u122 122) u123 123) u128 128),Z4033⟩,⟨Z961,(R u106 Z2156 106),Z3534,Z4150⟩⟩,⟨⟨(R u71 Z327 71),Z1288,(R (R (R Z2588 u113 113) u116 116) u122 122),Z3881⟩,⟨Z628,Z1566,Z2793,Z3976⟩,⟨(R u65 Z843 65),Z1905,(R (R (R Z3205 u122 122) u125 125) u128 128),Z4054⟩,⟨(R Z1047 u5 5),Z2243,Z3612,Z4167⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
