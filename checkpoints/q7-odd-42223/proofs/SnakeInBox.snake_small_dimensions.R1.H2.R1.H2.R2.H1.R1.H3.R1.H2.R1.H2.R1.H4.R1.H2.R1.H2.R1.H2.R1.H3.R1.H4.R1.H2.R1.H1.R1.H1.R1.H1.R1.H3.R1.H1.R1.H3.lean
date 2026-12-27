import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1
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
private def s2481078 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 3260675) (lf 155653) (lf 155653)) (lf 3422871587) (lf 69823350956091) (lf 69825364451415)) (node (node (lf 148437157003280) (lf 3342673) (lf 148437157003280) (lf 148437157003280)) (lf 127005875364007) (lf 15436677319) (lf 9003056068993060733092)) (node (node (lf 10256777044239291965458) (lf 1490998) (lf 10256777044239291965458) (lf 10256777044239291965458)) (lf 103915460059301) (lf 14027399313) (lf 1639370194860736556)) (node (lf 8117414157133615939724) (lf 3557179428) (lf 53332287234073) (lf 2056419))) (node (node (node (lf 1122437) (lf 3211543) (lf 1122437) (lf 1122437)) (lf 24741763391493) (lf 1581121) (lf 1144037465621479638)) (node (node (lf 14026940557) (lf 3309933) (lf 14026940557) (lf 14026940557)) (lf 97318121824421) (lf 8560262142083443769540) (lf 9076870068535266164902)) (node (node (lf 48380189523976) (lf 139651399532616) (lf 48380189523976) (lf 48380189523976)) (lf 7449600047) (lf 14698569875) (lf 16040943847)) (node (lf 10671579287) (lf 16510279830) (lf 1008925627905540248) (lf 7986798647))) (node (node (node (lf 9740061028098951421956) (lf 3309863) (lf 9740061028098951421956) (lf 9740061028098951421956)) (lf 125906229436579) (lf 1153027620096835744) (lf 123709890896033)) (node (node (lf 10403111059) (lf 117657945423896) (lf 10403111059) (lf 10403111059)) (lf 58827831861283) (lf 6241787981) (lf 15638257865)) (node (node (lf 10404369013426501156891) (lf 1867876) (lf 10404369013426501156891) (lf 10404369013426501156891)) (lf 35737416572945) (lf 52232641470487) (lf 17248936113)) (node (lf 53330676293661) (lf 137451571470490) (lf 14967070875) (lf 17114816699))) (node (node (node (lf 24740957921293) (lf 3195205) (lf 24740957921293) (lf 24740957921293)) (lf 56628003282983) (lf 112713432342661) (lf 15772459235)) (node (node (lf 14295670941) (lf 116559507521576) (lf 14295670941) (lf 14295670941)) (lf 33538393350187) (lf 15906611405) (lf 4501501009324950700074)) (node (lf 51131384602653) (lf 12953460905) (lf 48934106603593) (lf 974931)) (node (lf 106113677893777) (lf 11658617006051033448476) (lf 121510733455517) (lf 9445881521099734106334)))) (node (node (node (node (lf 1204357) (lf 3178761) (lf 1204357) (lf 1204357)) (lf 11476983971) (lf 69823350956079) (lf 12913153249393756520478)) (node (node (lf 11678236816) (lf 3178845) (lf 11678236816) (lf 11678236816)) (lf 1384489) (lf 48933166964805) (lf 61029808365639)) (node (node (lf 118208171548823) (lf 116561118134336) (lf 118208171548823) (lf 118208171548823)) (lf 8707709976289488486564) (lf 5839167571) (lf 15906676941)) (node (lf 4228128799) (lf 134153036538020) (lf 119311441764553) (lf 16443547861))) (node (node (node (lf 13221601413) (lf 3195163) (lf 13221601413) (lf 13221601413)) (lf 55528088969221) (lf 35738221944865) (lf 1843297)) (node (node (lf 11879587985) (lf 3244399) (lf 11879587985) (lf 11879587985)) (lf 128104984289445) (lf 8560262142083443769480) (lf 57731273498697)) (node (node (lf 10268893321) (lf 126458065109076) (lf 10268893321) (lf 10268893321)) (lf 16040468655) (lf 414379549934633028) (lf 16040911023)) (node (lf 1318945) (lf 34638710399027) (lf 6241869907) (lf 17114783927))) (node (node (node (lf 92919001325701) (lf 3244337) (lf 92919001325701) (lf 92919001325701)) (lf 99517145063557) (lf 46734412161093) (lf 9445746397716005191840)) (node (node (lf 14295441555) (lf 92369446043676) (lf 14295441555) (lf 14295441555)) (lf 102816082665643) (lf 7315497029) (lf 15638241449)) (node (lf 120407194837147) (lf 106114751783085) (lf 4353854988144777773078) (lf 17248919729)) (node (lf 53330676293649) (lf 35738222026805) (lf 1810525) (lf 2089087))) (node (node (node (lf 9887797121270329483268) (lf 3260743) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 10846928735012546469922) (lf 125908377247941) (lf 15772442787)) (node (node (lf 954862087250788484) (lf 105564659515436) (lf 954862087250788484) (lf 954862087250788484)) (lf 59926672416805) (lf 44535388905489) (lf 15906726059)) (node (lf 3394471143134332141580) (lf 3959857203) (lf 6510288983) (lf 1007667)) (node (lf 123705863905425) (lf 103916399665325) (lf 121510330736797) (lf 1153061708850118878)))) (node (node (node (node (lf 1089541) (lf 3178765) (lf 1089541) (lf 1089541)) (lf 1351717) (lf 69823216705591) (lf 140202833862875)) (node (node (lf 2214731785) (lf 3211615) (lf 2214731785) (lf 2214731785)) (lf 26940786663433) (lf 57729796874249) (lf 4353900032388126785574)) (node (node (lf 118209782210711) (lf 126456722931776) (lf 118209782210711) (lf 118209782210711)) (lf 8707709976289488437388) (lf 5839151123) (lf 1067481769849749676)) (node (lf 6375596059) (lf 34638307581975) (lf 119311441666201) (lf 1040503))) (node (node (node (lf 1122313) (lf 3178785) (lf 1122313) (lf 1122313)) (lf 55528894275589) (lf 292768064666468384) (lf 436900847076180000)) (node (node (lf 1204243) (lf 3252619) (lf 1204243) (lf 1204243)) (lf 1044928033423917192) (lf 876635) (lf 57731273269289)) (node (node (lf 119307280507017) (lf 125358687682646) (lf 119307280507017) (lf 119307280507017)) (lf 1071953480082866342) (lf 50583441154116) (lf 1144045712696983726)) (node (lf 35736342749209) (lf 34638576115739) (lf 6107586587) (lf 2056315))) (node (node (node (lf 110511187435657) (lf 3244349) (lf 110511187435657) (lf 110511187435657)) (lf 125906229502117) (lf 55530236715013) (lf 1859683)) (node (node (lf 10537345157) (lf 109961632350236) (lf 10537345157) (lf 10537345157)) (lf 129205167038635) (lf 3984911095072614285324) (lf 1925227)) (node (lf 102815008776339) (lf 12953460911) (lf 9076798002144061571270) (lf 1153052362330144976)) (node (lf 106113677910173) (lf 33539064504349) (lf 53332555767885) (lf 69826438225983))) (node (node (node (lf 95118293082253) (lf 3244363) (lf 95118293082253) (lf 95118293082253)) (lf 100616656707747) (lf 1026937276964839556) (lf 486445941139456068)) (node (node (lf 47830433718291) (lf 102266661453876) (lf 47830433718291) (lf 47830433718291)) (lf 59927477723173) (lf 1513262256791060496) (lf 15772442795)) (node (lf 121506840682651) (lf 3691405347) (lf 5973401625) (lf 549504032302579762)) (node (lf 8264866511433774596240) (lf 106115557138589) (lf 1008927826794610844) (lf 141304358772929)))) (node (node (node (node (lf 2483134469) (lf 3244303) (lf 2483134469) (lf 2483134469)) (lf 29140078338083) (lf 69823216672799) (lf 140202833862815)) (node (node (lf 5436088337) (lf 3342687) (lf 5436088337) (lf 5436088337)) (lf 468400752277372964) (lf 3837319128084159954952) (lf 9076870068535266394310)) (node (node (lf 18143619768329) (lf 123158724870216) (lf 18143619768329) (lf 18143619768329)) (lf 7449485359) (lf 14698586323) (lf 69826438324271)) (node (lf 3468267126628559306774) (lf 531454995955236886) (lf 123709622395033) (lf 8523800679))) (node (node (node (lf 22541666230281) (lf 3309861) (lf 22541666230281) (lf 22541666230281)) (lf 99517145063587) (lf 141300197728433) (lf 123710025212065)) (node (node (lf 5570256915) (lf 98966247473176) (lf 5570256915) (lf 5570256915)) (lf 32438747504683) (lf 1925339) (lf 7047028777)) (node (node (lf 32437673631771) (lf 125359358771296) (lf 32437673631771) (lf 32437673631771)) (lf 35737416622121) (lf 14564368581) (lf 16040960177)) (node (lf 35736342732825) (lf 4501275802401721630746) (lf 16846135515) (lf 8255266875))) (node (node (node (lf 900803498022609028) (lf 3244351) (lf 900803498022609028) (lf 900803498022609028)) (lf 1368103) (lf 11953940561512800755716) (lf 7181492323)) (node (node (lf 14295441541) (lf 1277980) (lf 14295441541) (lf 14295441541)) (lf 1053937981860438178) (lf 14027432077) (lf 7449960547)) (node (lf 981886983952621714) (lf 106114751766673) (lf 9076798002144061472918) (lf 1153052362061512880)) (node (lf 123708011454623) (lf 35738221912093) (lf 12839366271999406604316) (lf 572024230268092478))) (node (node (node (lf 112710479093893) (lf 3178833) (lf 112710479093893) (lf 112710479093893)) (lf 127005875314855) (lf 179227241021511) (lf 486445941139210276)) (node (node (lf 47832446984211) (lf 1474612) (lf 47832446984211) (lf 47832446984211)) (lf 3984712917445207425036) (lf 123709085556881) (lf 59930565189677)) (node (lf 121508719730843) (lf 1482805) (lf 5973385289) (lf 2007251)) (node (lf 2617548835) (lf 851282596235411612) (lf 53332690034719) (lf 3187075))))) (node (node (node (node (node (lf 286725) (lf 3285391) (lf 286725) (lf 286725)) (lf 3615787041520735256611) (lf 35738356211759) (lf 52232909938719)) (node (node (lf 1302673) (lf 3227987) (lf 1302673) (lf 1302673)) (lf 819750800968704162) (lf 15436792007) (lf 9003074083391570215076)) (node (node (lf 100615582834835) (lf 109963645616186) (lf 100615582834835) (lf 100615582834835)) (lf 130303739125925) (lf 15101206673) (lf 15906726117)) (node (lf 1302559) (lf 32988906012708) (lf 6510288921) (lf 2056403))) (node (node (node (lf 11074084997) (lf 3227927) (lf 11074084997) (lf 11074084997)) (lf 55528357437477) (lf 35738356260913) (lf 1008928926708973726)) (node (node (lf 10805715081) (lf 3342701) (lf 10805715081) (lf 10805715081)) (lf 92919941079177) (lf 7969930299079227113608) (lf 9076870067985174806694)) (node (node (lf 396334361072549896) (lf 117661971955796) (lf 396334361072549896) (lf 396334361072549896)) (lf 4058562945784431853606) (lf 981902380739747986) (lf 17114718443)) (node (lf 14966579355) (lf 135252212498582) (lf 1008925627771322520) (lf 7986667575))) (node (node (node (lf 9740205143287027277828) (lf 3195179) (lf 9740205143287027277828) (lf 9740205143287027277828)) (lf 99517413531813) (lf 140750441808032) (lf 123709622460577)) (node (node (lf 14161240211) (lf 123155503644696) (lf 14161240211) (lf 14161240211)) (lf 10994736874783114616866) (lf 7315529805) (lf 15638257833)) (node (node (lf 10404369013426501148690) (lf 139653278580836) (lf 10404369013426501148690) (lf 10404369013426501148690)) (lf 11215841098488869093392) (lf 47834326425623) (lf 16040730801)) (node (lf 35736342700049) (lf 1126003273486385306) (lf 14698569883) (lf 16846250171))) (node (node (node (lf 24740957888517) (lf 3227973) (lf 24740957888517) (lf 24740957888517)) (lf 56628540153895) (lf 125908377215173) (lf 15369789603)) (node (node (lf 14295670917) (lf 117659019165736) (lf 14295670917) (lf 14295670917)) (lf 59926403964965) (lf 8707854109071898083468) (lf 16040960235)) (node (lf 270233571774644236) (lf 11879653521) (lf 5973401685) (lf 974899)) (node (lf 123705863938193) (lf 106115557187765) (lf 123709890928845) (lf 1153061709118619886)))) (node (node (node (node (lf 1335429) (lf 3211529) (lf 1335429) (lf 1335429)) (lf 15235080355) (lf 69823350956063) (lf 12913288357932669026334)) (node (node (lf 1187857) (lf 3244381) (lf 1187857) (lf 1187857)) (lf 26940786663461) (lf 40136939708425) (lf 61029808136231)) (node (node (lf 118209782161559) (lf 117660629778496) (lf 118209782161559) (lf 118209782161559)) (lf 8707655931444491223180) (lf 6107603027) (lf 15906676909)) (node (lf 6375612447) (lf 1499191) (lf 119311441764505) (lf 16443547829))) (node (node (node (lf 1351813) (lf 3244315) (lf 1351813) (lf 1351813)) (lf 29140078338053) (lf 292768064666468384) (lf 53332690051105)) (node (node (lf 14027071633) (lf 3285391) (lf 14027071633) (lf 14027071633)) (lf 792726454291169416) (lf 8560262142083443753096) (lf 57731273498665)) (node (node (lf 14563877015) (lf 1736788) (lf 14563877015) (lf 14563877015)) (lf 11745452199) (lf 50583441154130) (lf 17114718383)) (node (lf 18144022470681) (lf 34638710399019) (lf 8255152219) (lf 16577781975))) (node (node (node (lf 110511187370117) (lf 3309873) (lf 110511187370117) (lf 110511187370117)) (lf 125906229469349) (lf 55530505183301) (lf 9445746397716005126304)) (node (node (lf 12147990675) (lf 98966515908636) (lf 12147990675) (lf 12147990675)) (lf 129204361732267) (lf 7315628109) (lf 128108474212521)) (node (lf 102814874558611) (lf 11879702701) (lf 4353827965996922093590) (lf 15906513073)) (node (lf 87045020344130017658339344) (lf 35738222026797) (lf 53332555817045) (lf 69827243663455))) (node (node (node (lf 86321394720901) (lf 3342663) (lf 86321394720901) (lf 86321394720901)) (lf 10847144907794660253730) (lf 125907840311429) (lf 1053968771944571042)) (node (node (lf 1237015) (lf 109962706092076) (lf 1237015) (lf 1237015)) (lf 33538393350157) (lf 53331750395921) (lf 16040943843)) (node (lf 414364153214640140) (lf 3557187619) (lf 53332287348761) (lf 811091)) (node (lf 123708011454617) (lf 103916399665309) (lf 1008927827197329564) (lf 1148555360443678942)))) (node (node (node (node (lf 872488965) (lf 3195149) (lf 872488965) (lf 872488965)) (lf 24741763391523) (lf 69823216705583) (lf 123710025195679)) (node (node (lf 3288473609) (lf 3244383) (lf 3288473609) (lf 3288473609)) (lf 57727649128487) (lf 3837319128084159971396) (lf 4353927054535982366758)) (node (node (lf 819742003801809042) (lf 1572928) (lf 819742003801809042) (lf 819742003801809042)) (lf 1433647) (lf 6107586579) (lf 1957999)) (node (lf 4228112407) (lf 279253416822489110) (lf 123709622493385) (lf 974951))) (node (node (node (lf 22541666164741) (lf 3178789) (lf 22541666164741) (lf 22541666164741)) (lf 88255274378863047984037892) (lf 35738289045536) (lf 436900846807679008)) (node (node (lf 1812127763) (lf 3187075) (lf 1812127763) (lf 1812127763)) (lf 1044931881915957384) (lf 181426532859980) (lf 7047258185)) (node (node (lf 10805780617) (lf 126458199326806) (lf 10805780617) (lf 10805780617)) (lf 1450033) (lf 121510330785989) (lf 16040960233)) (node (lf 53328528793625) (lf 4501284810151336230954) (lf 4501428942933745877018) (lf 8523833451))) (node (node (node (lf 110512261177481) (lf 3277117) (lf 110512261177481) (lf 110512261177481)) (lf 125905692565637) (lf 55531042086981) (lf 6913040483)) (node (node (lf 12147990681) (lf 116558702215196) (lf 12147990681) (lf 12147990681)) (lf 102816082649251) (lf 14027432133) (lf 7449976939)) (node (lf 120409073901723) (lf 106114751766697) (lf 8191327264458147414166) (lf 1153052362330144944)) (node (lf 123705863954589) (lf 33539064438813) (lf 53332555767837) (lf 572024230805094494))) (node (node (node (lf 112710479126669) (lf 3260747) (lf 112710479126669) (lf 112710479126669)) (lf 127004935774371) (lf 1630279) (lf 486445941139456036)) (node (node (lf 30238650343447) (lf 109963242962996) (lf 30238650343447) (lf 30238650343447)) (lf 59926403915789) (lf 123709085556937) (lf 16846250155)) (node (lf 10537361549) (lf 3691405331) (lf 53332287332425) (lf 2023669)) (node (lf 8265006124671624773784) (lf 106115557073053) (lf 1826911) (lf 17248821441)))) (node (node (node (node (lf 4630618117) (lf 3260687) (lf 4630618117) (lf 4630618117)) (lf 55528357404707) (lf 96111964126363120197550110) (lf 140202699612375)) (node (node (lf 5436219409) (lf 3178861) (lf 5436219409) (lf 5436219409)) (lf 468396903785332744) (lf 114912455614661) (lf 9076870068535266394278)) (node (node (lf 48930482233367) (lf 125357748158536) (lf 48930482233367) (lf 48930482233367)) (lf 7449468971) (lf 14295916691) (lf 69826438291503)) (node (lf 10805829787) (lf 531458844581478422) (lf 1008925627905638600) (lf 8523800663))) (node (node (node (lf 40133852274697) (lf 3211559) (lf 40133852274697) (lf 40133852274697)) (lf 125905424130211) (lf 106115489988768) (lf 123710025179345)) (node (node (lf 369322658980085779) (lf 100065759117336) (lf 369322658980085779) (lf 369322658980085779)) (lf 58827026571307) (lf 15705260236) (lf 15638257893)) (node (node (lf 32437539397651) (lf 126458870415456) (lf 32437539397651) (lf 32437539397651)) (lf 35737416605737) (lf 14832804037) (lf 17248936169)) (node (lf 53328528777241) (lf 4501284809600976371738) (lf 14832853147) (lf 8255135803))) (node (node (node (lf 900812294115631236) (lf 3277119) (lf 900812294115631236) (lf 900812294115631236)) (lf 30239321546787) (lf 11953940565911115702276) (lf 6913024035)) (node (node (lf 14295670937) (lf 139648446742556) (lf 14295670937) (lf 14295670937)) (lf 1053944579064430763) (lf 14832738501) (lf 8255299691)) (node (lf 1286173) (lf 12953460909) (lf 9076798001593970114710) (lf 1153051262549885104)) (node (lf 88521223381137) (lf 33538661785629) (lf 12839352759550854397980) (lf 572022031244836926))) (node (node (node (lf 112711552966797) (lf 3211601) (lf 112711552966797) (lf 112711552966797)) (lf 100617059360931) (lf 179227241136199) (lf 9003074085041039229124)) (node (node (lf 47832447049751) (lf 139650057355316) (lf 47832447049751) (lf 47832447049751)) (lf 3984766962290204688396) (lf 14027432081) (lf 59930162339885)) (node (lf 10805813389) (lf 33538661834789) (lf 48933972287513) (lf 2056439)) (node (lf 2885984291) (lf 35738356244535) (lf 69825498701911) (lf 3195139))))) (node (node (node (node (node (lf 286739) (lf 3326211) (lf 286739) (lf 286739)) (lf 11208532131) (lf 35738356211743) (lf 69825364451359)) (node (node (lf 1433745) (lf 3277139) (lf 1433745) (lf 1433745)) (lf 1035923583082487970) (lf 1646665) (lf 9003074085041038983332)) (node (node (lf 118207768879251) (lf 1523770) (lf 118207768879251) (lf 118207768879251)) (lf 130303739125901) (lf 1008921229187940496) (lf 15906726061)) (node (lf 2214846491) (lf 4026966052) (lf 5973286937) (lf 1859795))) (node (node (node (lf 13221568645) (lf 3277079) (lf 13221568645) (lf 13221568645)) (lf 29139809902597) (lf 35738356260897) (lf 1144037465621479582)) (node (node (lf 11879456905) (lf 3162479) (lf 11879456905) (lf 11879456905)) (lf 97318121824393) (lf 8560226109437932765320) (lf 1908841)) (node (node (lf 48380659310600) (lf 123159530176596) (lf 48380659310600) (lf 48380659310600)) (lf 11879702699) (lf 1744981) (lf 16040943791)) (node (lf 14966579351) (lf 135252212498582) (lf 1794139) (lf 17114783975))) (node (node (node (lf 9740205152083120300036) (lf 3309867) (lf 9740205152083120300036) (lf 9740205152083120300036)) (lf 95119098552453) (lf 1153027620096835744) (lf 9445746397716005191888)) (node (node (lf 10537345171) (lf 1245208) (lf 10537345171) (lf 10537345171)) (lf 10994736881380318601250) (lf 5436448781) (lf 128108608430249)) (node (node (lf 87421711769747) (lf 1884262) (lf 87421711769747) (lf 87421711769747)) (lf 11215908654132681342992) (lf 52232641372183) (lf 17248919785)) (node (lf 53328528744465) (lf 137451504222362) (lf 16846119067) (lf 16846119099))) (node (node (node (lf 42334217805837) (lf 3211591) (lf 42334217805837) (lf 42334217805837)) (lf 56628540137507) (lf 117111478853765) (lf 15772475619)) (node (node (lf 810733705035399300) (lf 126455112319016) (lf 810733705035399300) (lf 810733705035399300)) (lf 33538393350181) (lf 1712209) (lf 15906726115)) (node (lf 414348759850500108) (lf 12953460881) (lf 48934106603545) (lf 1007715)) (node (lf 123708011454621) (lf 106115557187757) (lf 123709890928797) (lf 1153061709118619870)))) (node (node (node (node (lf 1335443) (lf 3227913) (lf 1335443) (lf 1335443)) (lf 15235113123) (lf 34638576148527) (lf 12913288357382577635358)) (node (node (lf 1140957193) (lf 3277149) (lf 1140957193) (lf 1140957193)) (lf 22542605918217) (lf 44535120453641) (lf 4353927054535982596166)) (node (node (lf 100615985488019) (lf 123158187999296) (lf 100615985488019) (lf 100615985488019)) (lf 8707709976289488486540) (lf 5704933395) (lf 15906480301)) (node (lf 2080595991) (lf 34638307680279) (lf 123709622509769) (lf 16443416757))) (node (node (node (lf 1613957) (lf 3277083) (lf 1613957) (lf 1613957)) (lf 55528894341157) (lf 35738289143856) (lf 436900847076180048)) (node (node (lf 14027202705) (lf 3309935) (lf 14027202705) (lf 14027202705)) (lf 1044931881915957412) (lf 745549) (lf 7047274569)) (node (node (lf 88520954929289) (lf 139652204838996) (lf 88520954929289) (lf 88520954929289)) (lf 16040452267) (lf 48384216547396) (lf 140203773485287)) (node (lf 35736342749213) (lf 67624193466427) (lf 6241869851) (lf 16577781943))) (node (node (node (lf 110512261111941) (lf 3178813) (lf 110512261111941) (lf 110512261111941)) (lf 125905424130181) (lf 55531042054213) (lf 9445746397715736690848)) (node (node (lf 14295474323) (lf 102265050841116) (lf 14295474323) (lf 14295474323)) (lf 102815948431523) (lf 6241755149) (lf 15638012073)) (node (lf 120407060603027) (lf 106114751783081) (lf 4353854988144777674774) (lf 17248886993)) (node (lf 87046200935750735069642768) (lf 35738222026781) (lf 53332555816989) (lf 69827243663423))) (node (node (node (lf 95117487743109) (lf 3162443) (lf 95117487743109) (lf 95117487743109)) (lf 10847144912193109418018) (lf 125908377182341) (lf 1876069)) (node (node (lf 17044108140563) (lf 1409068) (lf 17044108140563) (lf 17044108140563)) (lf 59927477755949) (lf 53331750363153) (lf 16846282987)) (node (lf 10805813403) (lf 3557187603) (lf 5973401673) (lf 811059)) (node (lf 123708011454609) (lf 103916399599773) (lf 1008927827197264028) (lf 17249067233)))) (node (node (node (node (lf 2483101701) (lf 3162383) (lf 2483101701) (lf 2483101701)) (lf 29139809902627) (lf 69823216705567) (lf 140202833862871)) (node (node (lf 5435957257) (lf 3277151) (lf 5435957257) (lf 5435957257)) (lf 26940786647049) (lf 3837319124235667931144) (lf 131407277777063)) (node (node (lf 963857191877664914) (lf 116561655005256) (lf 963857191877664914) (lf 963857191877664914)) (lf 3288719399) (lf 12470404365078758055954) (lf 69826438324327)) (node (lf 6375596055) (lf 531458844581576742) (lf 123709622493337) (lf 974935))) (node (node (node (lf 40133852209157) (lf 3195173) (lf 40133852209157) (lf 40133852209157)) (lf 88255274414894044026257412) (lf 35738154827808) (lf 436899747296051232)) (node (node (lf 3422740499) (lf 3219847) (lf 3422740499) (lf 3422740499)) (lf 1044931881915941000) (lf 1794253) (lf 7047258153)) (node (node (lf 972865490711134344) (lf 1753174) (lf 972865490711134344) (lf 972865490711134344)) (lf 26941189365801) (lf 14832804051) (lf 17248936173)) (node (lf 53330676293663) (lf 4501284810151336230938) (lf 14967087323) (lf 8523833435))) (node (node (node (lf 110512261243017) (lf 3326269) (lf 110512261243017) (lf 110512261243017)) (lf 125906229436549) (lf 55531042021381) (lf 7181475939)) (node (node (lf 14295474329) (lf 117658213859356) (lf 14295474329) (lf 14295474329)) (lf 129205167022243) (lf 14832771277) (lf 7315742819)) (node (lf 120409073868947) (lf 97318390276241) (lf 9076798002144061571222) (lf 1071986469257216176)) (node (lf 106113677910169) (lf 35738221977645) (lf 53332555702301) (lf 572024230805094462))) (node (node (node (lf 112711552868493) (lf 3293515) (lf 112711552868493) (lf 112711552868493)) (lf 100617059377319) (lf 56630687899719) (lf 468429893160960036)) (node (node (lf 47830836387863) (lf 116560312827956) (lf 47830836387863) (lf 47830836387863)) (lf 2213825486369090469900) (lf 14027432137) (lf 9224444023324234498218)) (node (lf 14832345243) (lf 3959840803) (lf 6510288981) (lf 2056437)) (node (lf 8265006124671490523280) (lf 103915996946589) (lf 53332690034775) (lf 141304291655872)))) (node (node (node (node (lf 4630814725) (lf 3293455) (lf 4630814725) (lf 4630814725)) (lf 55528894275619) (lf 96114251527134608856825886) (lf 122610245099679)) (node (node (lf 2951695242168969035784) (lf 3195245) (lf 2951695242168969035784) (lf 2951695242168969035784)) (lf 468400752277372936) (lf 114912455598217) (lf 8781695141208057757862)) (node (node (lf 17593863946248) (lf 126457259802696) (lf 17593863946248) (lf 17593863946248)) (lf 4228243495) (lf 14698602707) (lf 1648378493627318318)) (node (lf 10805829783) (lf 12282282134) (lf 1008925627905638552) (lf 8523800631))) (node (node (node (lf 40134926016521) (lf 3227943) (lf 40134926016521) (lf 40134926016521)) (lf 99517413499043) (lf 140750441906352) (lf 123710025113761)) (node (node (lf 1237139) (lf 109961363914776) (lf 1237139) (lf 1237139)) (lf 32438613270563) (lf 1679437) (lf 128108608659657)) (node (node (lf 50031738724379) (lf 1835104) (lf 50031738724379) (lf 50031738724379)) (lf 26941055115281) (lf 9003002018649834406084) (lf 16040927409)) (node (lf 35736342732817) (lf 103366643761306) (lf 14967070931) (lf 17114816747))) (node (node (node (lf 900812294652502148) (lf 3350935) (lf 900812294652502148) (lf 900812294652502148)) (lf 56627600613411) (lf 117111747322053) (lf 7181459491)) (node (node (lf 12147990661) (lf 98967321215016) (lf 12147990661) (lf 12147990661)) (lf 1053944579064422562) (lf 15906480325) (lf 7449960491)) (node (lf 18143888236557) (lf 11879686289) (lf 1777753) (lf 1007735)) (node (lf 106113677893785) (lf 11658630518499585720348) (lf 123709890978005) (lf 4686022498755334094910))) (node (node (node (lf 918828892453707908) (lf 3244369) (lf 918828892453707908) (lf 918828892453707908)) (lf 127005338427555) (lf 127008023060679) (lf 9003074085041039229092)) (node (node (lf 10256632915856673923090) (lf 116560447045686) (lf 10256632915856673923090) (lf 10256632915856673923090)) (lf 3984766962290204639244) (lf 15101206729) (lf 1639370194860933196)) (node (lf 14832345229) (lf 32988906012708) (lf 5973385241) (lf 2023651)) (node (lf 6644080675) (lf 35738356244527) (lf 53332690001951) (lf 3227907))))) (node (node (node (node (node (lf 141839281831940) (lf 3350935) (lf 141839281831940) (lf 141839281831940)) (lf 11476967587) (lf 69823350956087) (lf 69825364418591)) (node (node (lf 1433759) (lf 3342675) (lf 1433759) (lf 1433759)) (lf 1035927981531652258) (lf 44535120453701) (lf 1892455)) (node (node (lf 100615985504407) (lf 109964048269376) (lf 100615985504407) (lf 100615985504407)) (lf 6936768500368374268044) (lf 1728595) (lf 130307900350637)) (node (lf 2214846487) (lf 12685058213) (lf 123709622509781) (lf 1126035163149254866))) (node (node (node (lf 1155205) (lf 3326231) (lf 1155205) (lf 1155205)) (lf 55528894308389) (lf 35738356162593) (lf 1144036915530088606)) (node (node (lf 14026940553) (lf 3211631) (lf 14026940553) (lf 14026940553)) (lf 128104447402121) (lf 8560262138234951729288) (lf 7047274597)) (node (node (lf 10805780631) (lf 125358553464916) (lf 10805780631) (lf 10805780631)) (lf 11879702695) (lf 51132995625029) (lf 17114718439)) (node (lf 999887088878043286) (lf 1531963) (lf 6376104027) (lf 17114783959))) (node (node (node (lf 92918464454789) (lf 3178801) (lf 92918464454789) (lf 92918464454789)) (lf 125905692598437) (lf 1613893) (lf 8302034753247350751392)) (node (node (lf 12147957907) (lf 139648178307096) (lf 12147957907) (lf 12147957907)) (lf 96218878664867) (lf 6241755205) (lf 15638241481)) (node (node (lf 102815008792731) (lf 2080894) (lf 102815008792731) (lf 102815008792731)) (lf 97318524526761) (lf 4353854988144777773126) (lf 15906709681)) (node (lf 53330676293657) (lf 1548349) (lf 9224371956933029675162) (lf 1144052309766652090))) (node (node (node (lf 9887797112474236461060) (lf 3227975) (lf 9887797112474236461060) (lf 9887797112474236461060)) (lf 56628540203047) (lf 125907571875973) (lf 15504007331)) (node (node (lf 954848893111255172) (lf 1376296) (lf 954848893111255172) (lf 954848893111255172)) (lf 26941055082509) (lf 53331750395977) (lf 16846266603)) (node (lf 414364153214640154) (lf 3691421747) (lf 53332287348809) (lf 1007699)) (node (lf 106113677861009) (lf 106115557187741) (lf 123709890863261) (lf 1153061709118554334)))) (node (node (node (node (lf 10872832132) (lf 3326217) (lf 10872832132) (lf 10872832132)) (lf 1017906985415508131) (lf 34638576148511) (lf 123710025195735)) (node (node (lf 5435957261) (lf 3162463) (lf 5435957261) (lf 5435957261)) (lf 57727112241189) (lf 44535120437257) (lf 4353927054535982596134)) (node (node (lf 118209782145171) (lf 125357211287616) (lf 118209782145171) (lf 118209782145171)) (lf 8707709974640019669132) (lf 6107619411) (lf 130307497500845)) (node (lf 4228112411) (lf 30239992635415) (lf 123709622509721) (lf 2023543))) (node (node (node (lf 13221798021) (lf 3326235) (lf 13221798021) (lf 13221798021)) (lf 55528357404677) (lf 35738289143840) (lf 3579091739248066953248)) (node (node (lf 7674638256168252833928) (lf 3342703) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 8560081976655523119240) (lf 876621) (lf 7047274537)) (node (node (lf 119307817394327) (lf 123159664394326) (lf 119307817394327) (lf 119307817394327)) (lf 16040452263) (lf 50583239802948) (lf 140203773452463)) (node (lf 53328528793629) (lf 67624059232283) (lf 6376087579) (lf 16577650871))) (node (node (node (lf 92919001391241) (lf 3195197) (lf 92919001391241) (lf 92919001391241)) (lf 99517413499013) (lf 46734143692805) (lf 9445746396616225063072)) (node (node (lf 14295670931) (lf 105563585773596) (lf 14295670931) (lf 14295670931)) (lf 129204227498147) (lf 7315496973) (lf 1049465172316979368)) (node (lf 120409073885339) (lf 11879702697) (lf 122609976631447) (lf 15638077617)) (node (lf 88521357631641) (lf 33539064504365) (lf 51133398294557) (lf 69827243532351))) (node (node (node (lf 112709673787525) (lf 3195211) (lf 112709673787525) (lf 112709673787525)) (lf 96218610196643) (lf 954875284611965060) (lf 55531981545509)) (node (node (lf 30238247673875) (lf 100067638165556) (lf 30238247673875) (lf 30238247673875)) (lf 33538124849165) (lf 1513254010118275088) (lf 16040943787)) (node (lf 88521223397517) (lf 3959873587) (lf 48934106505241) (lf 679987)) (node (lf 7084274890716363292816) (lf 106115557138605) (lf 995415378645057692) (lf 17249067201)))) (node (node (node (node (lf 4630585349) (lf 3211535) (lf 4630585349) (lf 4630585349)) (lf 55528088969251) (lf 69823216672815) (lf 123710025162911)) (node (node (lf 3288604689) (lf 3318163) (lf 3288604689) (lf 3288604689)) (lf 216195324652584968) (lf 3837319128084159971336) (lf 135805189808295)) (node (node (lf 1253401) (lf 117661166649416) (lf 1253401) (lf 1253401)) (lf 4228259887) (lf 14430150867) (lf 61030076833839)) (node (lf 6375858207) (lf 531458844581576726) (lf 119311307448473) (lf 974903))) (node (node (node (lf 40134925950981) (lf 3227941) (lf 40134925950981) (lf 40134925950981)) (lf 95119098552483) (lf 106115557105825) (lf 123710025212113)) (node (node (lf 5570224147) (lf 92369177608216) (lf 5570224147) (lf 5570224147)) (lf 1400875) (lf 1925325) (lf 57731139051561)) (node (node (lf 1269787) (lf 139652339056726) (lf 1269787) (lf 1269787)) (lf 35737416622125) (lf 14295916741) (lf 16040960209)) (node (lf 18143888220177) (lf 4501284810151336165402) (lf 14832853203) (lf 8523833403))) (node (node (node (lf 756688309946753156) (lf 3211583) (lf 756688309946753156) (lf 756688309946753156)) (lf 6641602578041397330052) (lf 11953868503918762827780) (lf 6778806307)) (node (node (lf 12147957893) (lf 126454307012636) (lf 12147957893) (lf 12147957893)) (lf 837765199746654370) (lf 15906513101) (lf 7315742763)) (node (lf 981871590655615122) (lf 11879686313) (lf 9076770979996205891734) (lf 1153052362329948336)) (node (lf 123705863954585) (lf 35738221977629) (lf 51132995575837) (lf 572024230804963390))) (node (node (node (lf 95118293049477) (lf 3342667) (lf 95118293049477) (lf 95118293049477)) (lf 127005338443943) (lf 179226167279687) (lf 486444291670442020)) (node (node (lf 47832447000599) (lf 117659824472116) (lf 47832447000599) (lf 47832447000599)) (lf 3984766962290204688420) (lf 15101206733) (lf 1941613)) (node (lf 121506572230797) (lf 3959840787) (lf 53332287332377) (lf 2007267)) (node (lf 1335331) (lf 864795044787617948) (lf 69825498701915) (lf 3162371)))) (node (node (node (node (lf 306264566675865605) (lf 3326223) (lf 306264566675865605) (lf 306264566675865605)) (lf 29140078370853) (lf 96114251522628260181950494) (lf 140202699579551)) (node (node (lf 10805715085) (lf 3244397) (lf 10805715085) (lf 10805715085)) (lf 468400752277356552) (lf 119310502109321) (lf 9076843046387410583718)) (node (node (lf 48380659310614) (lf 1638472) (lf 48380659310614) (lf 48380659310614)) (lf 7449468967) (lf 14430134419) (lf 1648386740300103726)) (node (lf 14966595743) (lf 16510279846) (lf 977398781112287384) (lf 7986798679))) (node (node (node (lf 40134926082057) (lf 3260711) (lf 40134926082057) (lf 40134926082057)) (lf 125905692565667) (lf 140750441906336) (lf 141302345474257)) (node (node (lf 1269907) (lf 116558433779736) (lf 1269907) (lf 1269907)) (lf 58827831877675) (lf 5436448837) (lf 128108608659625)) (node (node (lf 10404368998033204142098) (lf 126459138850916) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 35737416605713) (lf 1761367) (lf 17248936145)) (node (lf 53328528777233) (lf 137451571470506) (lf 16846151899) (lf 17114816731))) (node (node (node (lf 1155085) (lf 3178821) (lf 1155085) (lf 1155085)) (lf 30239724216359) (lf 125907840344261) (lf 15504023779)) (node (node (lf 14295474309) (lf 109962437656616) (lf 14295474309) (lf 14295474309)) (lf 1417261) (lf 13758931085) (lf 7181459499)) (node (lf 51129505521691) (lf 106114751733905) (lf 53332287348821) (lf 974947)) (node (lf 123705863938201) (lf 11658630518499585654812) (lf 123709890977949) (lf 141304358887647))) (node (node (node (lf 253969) (lf 3260753) (lf 253969) (lf 253969)) (lf 127005875298467) (lf 14362935495) (lf 8707908163813707907236)) (node (node (lf 10256777031044749778962) (lf 117659958689846) (lf 10256777031044749778962) (lf 10256777031044749778962)) (lf 97318390292645) (lf 123709085524113) (lf 13429720636300764741676)) (node (lf 14832607389) (lf 4026966066) (lf 6510288969) (lf 2023635)) (node (lf 2886000675) (lf 35738356244511) (lf 69825498701855) (lf 3252619))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x24924a4c4630a79 0x23024a5c9230ad2 0x18c24a6c5690b06 0xe5a4a7c5cd0bea) (w 0x10144a8c5490ede 0x152a4a9c0fb0bfa 0x25563d180f70ad6 0x98c347876d0729)) (q (w 0x2566103800e92af 0x256e36182790565 0x8e44aec249001d 0x78c0e9808892bf) (w 0x2054459884692c3 0x20121a1c0810686 0x10b2402c007100e 0x22c443849638666))) (q (q (w 0x259600384b30ffa 0xd9c1bf496788a6 0x25ae1b4837c92d3 0x1c3fec7ff0ff9) (w 0x1fec45a88168fff 0x1d6a4b6c0070102 0x1b241b182b5014e 0x25c6111867292df)) (q (w 0x14843c349738ca6 0x25de0e0842e92eb 0xb724bcc1c7085d 0x25ee188830d040e) (w 0xdf24bec36906fd 0x1c2c33e497f844e 0x255e3d089569303 0x260e38582510cf9)))) (q (q (q (w 0xe524c2c4470a59 0x7b4044498784c6 0x824143498983b2 0x2636116837c9317) (w 0xdf24c7c071015d 0x201c40f4991843e 0x207e43588078102 0xe624c9c0710621)) (q (w 0x1db41cc499586de 0xf024cbc7a10d1e 0x22cc4044999828e 0x266e0408045102a) (w 0x24724cec0310245 0x7a4044499f8d5e 0x268e28b85509343 0x1a3a4d2c571122d))) (q (q (w 0x145c2aa49a784c6 0x26ae2f987d29353 0x18c24d6c1b90869 0x30408949af8bf6) (w 0x70431849b18342 0x145c2ab49b38ba6 0x205c45a886e936b 0x1f5a4dbc0810966)) (q (w 0x68c0ab49b98822 0x20fe455883e9377 0xac24dec3610eb1 0x24aa4dfc6cb0496) (w 0xd843a949c18f1a 0x27162ba85309387 0x19d24e3c0c9001d 0x12a24e4c6530d4e))))) (q (q (q (q (w 0x22d442149cb89fa 0x27162e989c49087 0x273612386cb055d 0x23a61ab836111d1) (w 0x273e1a982430555 0x1552414c8b51051 0x142429649d18f4e 0x271a4eac56313a7)) (q (w 0x134c23849d78cc6 0x24124ecc4a9094e 0x8e41c449db87a6 0x277e1a6808893bb) (w 0x27861a682750565 0xe724f1c2710739 0xd9c1ca49e584ea 0x1f8a4f4c79713cf))) (q (q (w 0xd9c1c049eb8f52 0x27be47482b493db 0xaba4f8c2710745 0x118c34049f384de) (w 0xad24fbc78913eb 0xf024fcc3530486 0x27f61d089fb8ef6 0x27fe23e87ab0aad)) (q (w 0x21a2500c7c10789 0x280e41288699156 0xad2502c7a90741 0x19ea503c24306ae) (w 0x8ec1584a098cbe 0xd5c12382b49417 0x283e1ea88ec941b 0xad2508c2750111)))) (q (q (q (w 0xb12509c2b3040a 0x285617a82fd0dae 0x22250bc6510ce9 0x66c1e04347868e) (w 0x286e2fd87d69433 0xf0a50ec7c1128d 0x1e0c2aa4a1f859a 0x18543d387e49443)) (q (w 0x28960a381a69447 0x12ca513c3e90781 0x198c33e4a2990de 0x28b623e855a9457) (w 0x19ea517c7af0741 0xb241df4a3188c6 0x28cc4cc80889467 0x1e742088396946b))) (q (q (w 0x1d8c3b487d6946f 0x28ee3db83b29473 0x1f663ed875d0fb1 0xdfc3edc76f0a59) (w 0x125404a8492947b 0x29062848548947f 0x290e36986d90ce1 0x291604980910865)) (q (w 0x7ce0f9808303e9 0x11f44ff87850d3d 0x291e45a87fa83eb 0xdf2524c6530ce5) (w 0x155a525c3690792 0x12ca526c10b08fa 0x2223fcc7f910da 0x222194c0a90652)))))) (q (q (q (q (q (w 0x14f2527c36506a2 0x1e043f14a5188ba 0x12c23284a694a7 0x1c0c330867a88cb) (w 0x295e1a7808894ab 0x22252cc21106f9 0x14742a84a5b820e 0x199434c4a5d8c1e)) (q (w 0x11b43404a5f8e42 0x1a02530c789049a 0x298e32f84630d7a 0x222532c4690a79) (w 0x93415840a98152 0x206c455885a94cf 0x29a6040841f10b7 0x1e2c535c3e30711))) (q (q (w 0x79c1af844294db 0x2fc2dd815694df 0x98c358829a94e3 0x1aac131829894e7) (w 0x29de29b846e94eb 0x1a7a4c3c7a1130d 0x197c3d5847d0d7a 0x26860eb89a094f3)) (q (w 0x1a0426e802508dd 0x93453dc2b10cfa 0xda44c84a7d94c2 0x1d943394a7f879e) (w 0x2a0e23386809503 0x2a1601f85850241 0x2a1e195820905b9 0x1dd422e85890a79)))) (q (q (q (w 0x10341ca4a898f06 0x1ec1884a8b84be 0x12cc4018872951b 0x10b2439c88d1007) (w 0x88414f4a8f8796 0x2a4e23486829523 0x138a54ac271073d 0x1d6a230c461004e)) (q (w 0x4b41554a978d9a 0x2a662f9864a825b 0x19f254dc4810ab5 0x42c1d04a9d8d7e) (w 0x1dd4365867c953f 0xfc0924aa18f02 0x2a8a552c57b1547 0x11342984aa78376))) (q (q (w 0x2aae22689d29553 0x2aa2556c5f30c5d 0x1dac2964aaf8ae6 0x174c5574ab18cea) (w 0x15dc0e3811e9567 0x2ade12c8298956b 0x10ba55cc6530ce1 0x21c42594abb8372)) (q (w 0x2af61e68aba90e3 0xa7a55fc10f0745 0x3ac1d04ac1807e 0x2b1635d867c9587) (w 0x14aa563c24b0711 0x70421a4ac98a12 0x21e445988149597 0x14f2566c4ef0102))))) (q (q (q (q (w 0x1e0c3ba864f09a6 0x2b4619d8434959f 0x202569c6530d19 0x16045534817902e) (w 0x2b5e1f7838895ab 0x18d256cc7130ead 0xd240444adb8376 0x11d43484add86b2)) (q (w 0x3dc3d1839695bf 0x2b8e12c829c95c3 0x14aa572c25d0d21 0x2ba61c08ae78ede) (w 0x27b2575c44d1571 0x3bc4b64aed844e 0x1e2c5634aef81e6 0x2bc63b3852a958f))) (q (q (w 0x2bce32c865b12c9 0x1dcc57ac3eb0711 0x2be6226852c95ef 0xe7a57dc5090ac2) (w 0x3ac08f4afd8ef6 0x2c063e183c095ff 0x125a581c3fb085d 0x1dfc29e4b0589da)) (q (w 0x2c261b38398960f 0x2c2e1b483c906fd 0x12ca586c2590749 0x2b9c1bf487790ee) (w 0x840998058961f 0x147431241338146 0x1a62312c5570ab2 0x2032588c7a50e4e)))) (q (q (q (w 0x3bc090480d9162 0x1ddc35e86989627 0x1541594b158ee6 0x2c6607b8120962f) (w 0x151a431c8b110c5 0x1fdc0034b1b8ed6 0x17d42a34b1d9166 0xb341074b1f8a1e)) (q (w 0x8dc16683069643 0x2c9637782d89647 0x1552593c7af0f0d 0x110a594c0eb0be6) (w 0x197c5884b2b86c2 0x299e0268a66965b 0x17ae2f884b50bd5 0x152a2f8c6c70cf5))) (q (q (w 0x1ddc33f4b2f8a12 0xf9c1e046858d0a 0x1fa43bd87e69663 0x142423a854a8fcf) (w 0x277e1af89de8fd3 0x87c599c36706f9 0x267e4cf88de966b 0x267c35c86ad11c9)) (q (w 0x267e22384a091cb 0x12824d5c7131355 0x154259bc4db09aa 0x1f5259cc5b70b6a) (w 0x1b8c25d4b3b8e26 0x1d643ad8b3d89c2 0x2d0613a839e967f 0xe841cf81071421))))))) (q (q (q (q (q (q (w 0x91c32f867e9687 0x14242b185288cff 0x2d1e23e8550968b 0x18542c68a210fc9) (w 0xc42544a218f4e 0x2d2e1b3897e9693 0x2d3639187050ead 0x11022f7c15b0bdd)) (q (w 0x1c9c3ac4b4f8352 0x1c343ab4b518d82 0x263e280898e96a7 0x2d563ca879711fd) (w 0x2d5e2ba8563125d 0xaba5acc367130d 0x15f44614b5b8422 0x8444f648c38aea))) (q (q (w 0x1c9c5298b1096bb 0x2d7e2a2869094a7 0x20240dc8ab1035 0x2d8620e885b90b6) (w 0x2d8e3d5847d0ab1 0x156241ac8b51069 0x1a122a9c5530efe 0x20c22acc70b048e)) (q (w 0x72c418c8151166 0x3ac54241cb8102 0x18b4243854696cb 0x20c6418808096cf) (w 0x2da63038601136d 0x1d5a5b5c70b0d09 0xefa26ac4d509c2 0xfb45b6c7c305a2)))) (q (q (q (w 0x2dc6085855296df 0xe825b9c57d15d1 0x23025bac7af0222 0x191a5bbc5630afa) (w 0x229a5bcc59909fa 0x12cc38e886f116a 0x1c3fe882a90df 0x1444c747fd827e)) (q (w 0x2dee3e183be931f 0x2225bec2cd077d 0xe025bfc35d0696 0x226c37f4b818eda) (w 0x1bfe259886d1166 0x8cc3fb88b31065 0x43c1d047f7800e 0x2e0e3b6867290db))) (q (q (w 0x19e25c2c663041d 0x17cc3f54b87889a 0x2e2e16783089713 0x12525c6c2630535) (w 0x11c1554b8f889a 0x1fee3fd80069723 0x2e4e3be87730d05 0x106a5cac0f70731)) (q (w 0x1f043f5441b90b6 0x291c410485b8f52 0x2e5e07f8a47800e 0x152240dc81b0101) (w 0x1a625ccc50901ee 0x2e763d58b9b88fa 0x2e7e3f886150c91 0x29c25d0c6530d1d))))) (q (q (q (q (w 0xcb4592417582ea 0x252e5ab894a94e3 0x298a4c5c32b1315 0x1e2c4c14a638f12) (w 0x26fe02a89be9307 0x28da506c6c91419 0x1a9c5244a3786de 0x11962cb84649493)) (q (w 0x7d233fc6bf0cfd 0x178c56741f58f56 0x2c962be8124959f 0x25ca5abc5651731) (w 0x158c56449738d56 0x2a9e2b98aa69733 0x2d9a4a9c7a312a5 0x20040034b678ace))) (q (q (w 0x200640c8080800f 0x20240ac8150101 0x21d42594081903a 0x206644285148967) (w 0x145240ec8870a29 0x22cc44745159106 0x220e45988a490eb 0x204a40ac8b31029)) (q (w 0x22d44274813916a 0x218645a8860909f 0x1fea442c8b51139 0x22d451447fb916a) (w 0x219e4588866910f 0x20da411c8b11045 0x22c441e48379162 0x14564588514907b)))) (q (q (q (w 0x1a43fc8ab10fd 0x225c04040079156 0x12ce44b84b28103 0x209a407c85d101d) (w 0x2174417482790ba 0x215642e8854905f 0x2d5a42ec02d14ed 0xfb451a488f8f46)) (q (w 0x227638284ba912f 0x1a82452c155001d 0xe5a34ec69d0efa 0x1e2434146a186ce) (w 0x22c632b87709157 0x21dc4018819100a 0x2ba459c5f70bf6 0x51c1de48b5808e))) (q (q (w 0x1f1445283c09453 0xdac1b687fe914b 0x53c3e28b30946b 0x25263c4894894ef) (w 0x2cc60288501015d 0x2e8e3c486610f0d 0x154c2aa87ab0901 0x160c2bf88bc974b)) (q (w 0x15b42c288c0974f 0x2ea44d288bc9753 0x55430785c6934b 0x1dd41e04ba98f8a) (w 0x2eb65b684ba9757 0x2ebe1668b7b0975 0x1eb41df82cd0509 0x2ec61ce83a10ef6)))))) (q (q (q (q (q (w 0x2ec25d9c3530875 0x10ec1a48add020e 0xe7a1a4c3e51766 0x8dc138820f0efa) (w 0xd541a34bb1859a 0x2ed64038898868f 0x193a4c9c3ed1325 0xeca5dbc5030fda)) (q (w 0x97c15c83950eba 0x1e741ca4bb986de 0x19f426e846e9777 0x207c23d4bbd8d02) (w 0x96c109829a977f 0x97c19a829c9783 0x113c2984bc395de 0x2f1e12d8aee978b))) (q (q (w 0x2ee25e4c2b912d9 0x17cc3f24bb9881a 0x97c5e34bcb911e 0xdc110801e978f) (w 0xe525e6c063089e 0xdbc51b8bcf978e 0x2a3a5e8c4110f3a 0x1e142a84a8f8676)) (q (w 0x2f5623e869917a7 0x5660c080cb02b1 0x1c725ebc23d0711 0x1b745ecc081115a) (w 0x1edc3ea83bb0636 0x2f76286852a97b7 0x2f7e28680ef0175 0x80a5f0c0330535)))) (q (q (q (w 0x2bba5f1c2bd0cb6 0x2f96092811f0072 0xe45f3c1c50249 0x17dc2ff89b697d3) (w 0xb0c09f83ba97d7 0x20440d8845105a 0xe041128bd097db 0x2ac25f7c36f17d2)) (q (w 0x1a425f8c6b7089a 0x98c3558bf38ca6 0x219c23c4bf58f42 0x1e6c50d4bf79002) (w 0x13b42738bea9437 0x172c2e8887697f3 0x2ff6226867497f7 0x286a5ffc4470ce9))) (q (q (w 0x174c2954c018f6e 0x1262602c5771807 0x2f408a4c07889a 0x302e07581209813) (w 0x303614e82590746 0x303e3db84011435 0x304627787f910f1 0x304e32986ab0ce5)) (q (w 0x3056204840b1001 0xe1260bc5ff0201 0x1c4c34c4c19843e 0x14246024c1b88e6) (w 0x307e2bd8bf0983b 0x308612c80eb0749 0x2af2611c13b0771 0xc40924c258802))))) (q (q (q (q (w 0x194412c869a984f 0x19ea614c6730532 0x17c2615c45f0d7a 0x10543eb45f188be) (w 0x142c2e5852a985b 0x30c641e826c985f 0x3a619c00b01d1 0x3a61ac2410196)) (q (w 0x13bc3194c378cc6 0x30ee14586749873 0x116261ec7130d35 0x1434295852d0ba2) (w 0x218640b88610ff6 0x14343b8866f0a59 0x30fe10b82290ff6 0x31063db85ff1859))) (q (q (w 0x9b42e88659110d 0x143414e87710a56 0x1fec35c803f068a 0x205c43088471082) (w 0x15f461788150102 0x218605987fc908f 0x310e0c4818b0fad 0x14ac29684c708b1)) (q (w 0x205c42f87fb0a1a 0x6546164c45902a 0x16bc4304c2d8f6e 0x291e523810090c3) (w 0x402623c5090a1a 0x194c5ed4c498bf6 0x14340598c450ee2 0x2094080800506ee)))) (q (q (q (w 0x10cc01983391036 0x303c55a8aa5024a 0x312e20087b7038e 0x313628585a70a55) (w 0x313e0d88195023d 0x31461a081c30865 0x1edc6218c2d023d 0x314e4488608985b)) (q (w 0x315619c83fd0859 0x315e0d883ff085d 0x2b843eb8c4d0c11 0x221a62cc7b70822) (w 0xee42e785d70dbe 0x143409d852b0ee2 0x175c32e88868dbf 0x16ca32ec52b0ee2))) (q (q (w 0x142c09e85cf189a 0x31760b0852a98b7 0x317e1ba83770ff5 0x3186208898717b5) (w 0x1dc42298655110d 0x142868c450a5a 0x1a2423c4c63902e 0x17ec2a387710fa6)) (q (w 0x30bc63181010a12 0x2004433881b104a 0x317e3db881718be 0x20ec4488c5904d9) (w 0x31963fd883a98c7 0x494633c03317a1 0x314461681c71896 0x131c2ec4c4b8802)))))))) (q (q (q (q (q (q (q (w 0x182428489d50a56 0x205440d8889112a 0x22342ec4c69989a 0x14ac263888d9006) (w 0x14b2635c50913aa 0xa7a636c52b098e 0x2752637c033003a 0xdd43ff4c7188b2)) (q (w 0x1954306877101e2 0x221c27784590c66 0x31ce617852d18da 0x143408083fb179d) (w 0x221a5e7c76f0a12 0x2f3c6368c730f72 0x217c43c8895104a 0x205440b881b1002))) (q (q (w 0x10ca639c1c7185e 0x31de19c8c7587fa 0x31e61ba88b108b1 0x21dc3fc880510be) (w 0x1ee416083ba98f7 0x1ffc44382c186ea 0x31f6277887d10f6 0x2254277860d0c65)) (q (w 0x31dc40a881b10f2 0x71c2be8aa518ef 0x7ec0ff829898ff 0xee409080330ff6) (w 0x20a4412813f0202 0xff421288171036 0x14c20fdc1b907f6 0x18c2640c4c1097e)))) (q (q (q (w 0x196c3484c838bf2 0x321e2e58630990b 0x1f52644c03f0535 0x10045474c8b8632) (w 0xa6400a829c991b 0x2236636888c991f 0x205a648cc4d0a56 0x221c21983410672)) (q (w 0x14ac63686d90c56 0x324e1bb850d0ee2 0x325611e8a8d0975 0x4924bbc3cd12ed) (w 0x326601c8c978386 0xa6264dc7ff1829 0x89464d4c9d961a 0x47a64dc36b06da))) (q (q (w 0x32860d98c9f8326 0x32c651c0dd001d 0x329e10b8672994b 0x32a620c8417102d) (w 0x1102655c1c70869 0x13f43254cad8666 0x32c63ca8a40995f 0xcd43ea831f0531)) (q (w 0x492659c7b70826 0xa7a65ac039036e 0xf344d64cb7867a 0x32ee1bb87fe9973) (w 0x3b62be80ed023d 0x24d448087a70741 0x32f607580f501e6 0xa7265fc40f072d))))) (q (q (q (q (w 0xfc5428cc19842 0x331603d84e29987 0x31fc663c7ef1225 0x1e443ca8c6d128e) (w 0x15f463fcc2f0ec2 0x332e0198c729993 0x10cc552812507fa 0x2fa40e38c4b156a)) (q (w 0x85c65d8c3e999b 0x23b41ad843a999f 0x195433986f919a3 0x334e558845310ee) (w 0x205c6698229199d 0x334e3db88071002 0x11f41c487770d31 0x84401f891f0d82))) (q (q (w 0x251414c829d0f56 0x1c4c38d831f126a 0x334c20987d51802 0x244c3f789470f6e) (w 0x30bc5f48cc9199a 0x30fc4484cd38afa 0xa6464886090ede 0x31a418f871918d6)) (q (w 0x10043eb87d5189a 0x32e464c87910f6e 0x1fcc3f68913128e 0x30fe2be8cd3127a) (w 0xed263ac1c718e9 0xc7c14e4cd386de 0x30fe61f88c499ab 0x31fe2be8be918fd)))) (q (q (q (w 0x236466bc1bb023d 0xfc65980cb18be 0x90414f88ed001e 0xe24015821104a2) (w 0x15f45f4878b17a2 0xa7c1108cd099b3 0x1fbc4a38cd90066 0x15f463f8ccd1226)) (q (w 0x224c0fb87fe98ff 0x1824647850d001e 0xc7c64880dd0196 0x3134634871918d6) (w 0x100446c87d70faa 0x32e464c87910f6e 0x1fcc3f68913128e 0x23142be8c7f127a))) (q (q (w 0x49261fcc3f1282 0xce46258aa51996 0x312e5f481c7156a 0x3324625843b1225) (w 0x31ae199857d17d2 0x100463fcc690fad 0xce43c887b7184a 0x1fb448989471932)) (q (w 0x332e2be893d0fe6 0x332a666c33b11d9 0x9444764c6b98d6 0x23146358c3e99a3) (w 0x4dc08881a6987f 0x30041dd85f3126a 0xc4c20980890fae 0x211c48082b700e2)))))) (q (q (q (q (q (w 0x1edc5f783090622 0x251c3858be90f22 0x1fcc3f78941127a 0x85411388d906b6) (w 0x23b44898211044a 0x29fc585838107a2 0x30fc47c836912fa 0x10ca423c8c50afa)) (q (w 0x30b25f7c3ff0362 0x130463e4c2d8f22 0x63431886330066 0x313c0768aa5024a) (w 0x6cc6178ca1156a 0x1fb43f7893d1226 0x1fc2be8c2d128e 0x1cac1408330987f))) (q (q (w 0x251c4808945056e 0x1e443cb87930776 0x211a3aec7630eba 0x24ac48288c5187e) (w 0x30fe3c58940908f 0x31ae49e87ed128d 0x10d421681c70802 0x332c6648c4a98fb)) (q (w 0xf1c63e857d1932 0x311c1098cb29897 0x4940198bd118be 0x32d46028aa7023e) (w 0x236447681bb0f22 0xfc41f7893d128e 0x312c48987f30fde 0x15f41e3897d11f2)))) (q (q (q (w 0x47c65e89469897 0xfc446c81ab185a 0x15f41e3897d11f2 0x31f462b891298fb) (w 0x241442383c71896 0x24f2423c8c51256 0x251a625c7ed1956 0xf2c19d8c4b191a)) (q (w 0x328658588f89897 0x312c655c8ed1306 0x1abc4a2865f0d4a 0x24d2625c6b51282) (w 0x1f5460087131736 0x317c48084130f5a 0x47c092803317a2 0x2e6e5f487b7123e))) (q (q (w 0x19ec33e802f1869 0x2f463c5843b0e92 0x30043898b9d1269 0x2e6a61ac7b70faa) (w 0x2f445cdc8d90376 0x251c32f87f3127a 0x8546224bd18fde 0x2fa41c0822518bf)) (q (w 0xfc45cd4cbd86d2 0x104c65e88f917a2 0x197c3f9893d186a 0x1fbc4a3891f1282) (w 0x251c3c88c35082a 0x244c3f987ef127a 0x247c4a2865f1896 0x1ad435c86af1282))))) (q (q (q (q (w 0x15f448288470d4a 0x21da423c8c51256 0x1d9c3dc87bb18da 0xcc114829e9737) (w 0x71c6178c7697a3 0x1e043f08615127a 0x247c360847d0d32 0x251c39389351932)) (q (w 0x24f430a87e6986b 0x1c9c61a8aa5038e 0x31b44a38935128a 0x1d843c887950f26) (w 0x31d261ac57d0f1e 0x4940198c730672 0x32640e38ab5154a 0x194c1ba87709897))) (q (q (w 0x290407884790ffe 0x185449a85090a8e 0x247c27e864b0be6 0x21ac5cd8ccf183e) (w 0x307e4038801102e 0x1844044807102b1 0xfc6034c738c32 0x301e27284fd123e)) (q (w 0xf1c46c8c7311d9 0xff462a8cb9151e 0x115460f83130672 0x192c30a893513aa) (w 0x326458588f9180e 0x30d4625893d128e 0x2b0260fc9050afa 0x3c0fb8c45046a)))) (q (q (q (w 0x231416f80dd0196 0x20ce40a883311f2 0xbdc17a84cf00cd 0x3112267c213057a) (w 0x133e3d484cf1986 0xf2c54783fb1202 0x32e446c883311da 0x326440a88111616)) (q (w 0x11ba419c8c50afa 0x198c6228683090a 0x32c546800f03ee 0xc44013878b1256) (w 0x1972560c94104a2 0x47c1d887ff179e 0x2af462d81630162 0x236407383cd0372))) (q (q (w 0xc4402f80271582 0xcec476870b04a2 0x2c2c47c88330666 0x209440b88011282) (w 0x32644038b9b1036 0x17e49588c50afa 0x17640fd84af17d9 0x14c4110876f0a16)) (q (w 0x31bc14f852d13aa 0x201c5cd88151112 0x6e400080031932 0x7ee2be8033024a) (w 0x1a0c1d8c6c708dd 0x3c54686631306 0x23b4065870b04a2 0x23640fd83330676))))))) (q (q (q (q (q (q (w 0x4401981250372 0x23e44a0878b00be 0x24ac462857d1616 0x240426788ec80bf) (w 0x10b446c83fb07ea 0x204458588f91972 0xf1c2be8c99102a 0x2f3c1ba865c899f)) (q (w 0x316c552811f188a 0x23b41fa88d90372 0x2c2c47c84cf0676 0x2e6c40d8825102e) (w 0x133e2be8c99100e 0x6e447683f511b1 0xcc0fd81250676 0x2c2c47c805f099e))) (q (q (w 0x17e49588c50afa 0x11bc0fdc6630d05 0x37427e84f7001e 0x944639864b0196) (w 0xf1c46c88ed0e16 0xff462a8cb9151e 0x1e2c02f83130672 0x312c49e8c1f1282)) (q (w 0x30d458588f9128e 0x231448288470afa 0x319c080405f9256 0x2ad46078c93024a) (w 0x206c6348825038e 0x31343ea8c251932 0x15f43db84010fae 0x192c27e891e899f)))) (q (q (q (w 0xa7449e803f1067 0x133c19c831f18ea 0x10043eb87d50be6 0x241461a805f0f6e) (w 0x17e4958847118a 0x2d44280875d0111 0x1a42267c793128a 0x219c329875d88ee)) (q (w 0x13bc5a8887d128a 0x192a444c91f09ca 0x24f46038ac18c2a 0x2ac422988890c66) (w 0x222649a857d154a 0x260c06580dd186d 0x133c44489410d8e 0x3d40c682950522))) (q (q (w 0x251c47688d9123e 0x2a9408f81250666 0x2fbc6168a8f157a 0x60c62783ff0362) (w 0x2c2c47c8c9900be 0x211c462857d120a 0x3304091405f9256 0xa460e188008307)) (q (w 0x133e2218b75149d 0x22261ca8bc7072d 0x2f3e109825b0531 0x2fb65778a851889) (w 0x22525f7c43f1225 0x320430684ef10fe 0x2a9c28486350c62 0x30bc60285d30376))))) (q (q (q (q (w 0x2a14419487f996a 0xe8452780eb034a 0x2a42419c7a90886 0x2f3c3ff8a918066) (w 0x2f345e08aee979f 0x163448f803f150a 0x182c4478935173e 0x201c44a8b9b18b6)) (q (w 0x20cc4808bb91036 0x23b465a887f127a 0xf1c1f883ef11b2 0x251c489857d17de) (w 0x21fe39389449067 0x23b41e3835b0889 0x2e7e47c8a7f12fa 0x2e7c4198c7d087d))) (q (q (w 0x3162419c913118a 0x2254092813f0376 0x205c40d80331052 0x28dc0778c6115de) (w 0x96c3db87d7189a 0xdbc208839504be 0x13f424c891e9773 0x26432587fb18de)) (q (w 0x49449e8c63012e 0x97c5dc803917d2 0xe5407785f304b6 0x104451b89870fae) (w 0x47a5dcc7b706de 0x14240ae8bef8202 0xaf432e82f50772 0x316c36f87ff0426)))) (q (q (q (w 0x32d44008823102e 0xdd465d415d8afa 0x15f465a880102ba 0xddc636896482bb) (w 0x84c1d987190ede 0x104c65982b90faa 0x2754637815d0f6e 0xccc5278b75126a)) (q (w 0x23644768c5b0886 0x10fc1e383f107de 0x1e442be8bb91202 0x244c2be8c2d0f6e) (w 0x17c4898833173e 0x211c462892b120a 0x13f454c854680bf 0x14243ca8c4b127a))) (q (q (w 0x2c44239847d126a 0x32ac646857d128e 0x3d408f415d8cbe 0x2c4461689468cbb) (w 0x6c432e893508fa 0x57632f857d02ba 0x151c32ec5f30fcd 0x11f449a85090f2a)) (q (w 0x15f43938b1108e6 0x3c0868a4e8dbf 0x95412084430742 0x24d44ea84470d02) (w 0x1e2c32f87ad099e 0x96453c8934899f 0xdbc208839515c2 0x24042678b9e9067)))))) (q (q (q (q (q (w 0x1b7c4a387911066 0x25140ae89130cbe 0x1ae43578941123e 0x211c02f86a50d6a) (w 0x17e49588c5120a 0x28b20aeca45192d 0x14743c344cf8f56 0x211e02f88e68dbf)) (q (w 0x28b632f86bd0cf9 0x125a54cc657194d 0x161448a4b9f807e 0x301e01f84949773) (w 0x307e1a081c30869 0x2282616c7190fa9 0x212c1a24c358966 0x316620883ba9897))) (q (q (w 0x261a630c4110fa9 0x4040914c6386de 0x31661b78c5898cf 0x31be22a82291561) (w 0x2b5e3c5825115ad 0x1eb4333827f0d35 0x205a63ac6c118e7 0x10242164c779086)) (q (w 0xe4414e4c7d8672 0x21c432b87fe9927 0x1c8c3de87e0992f 0x32ae3b58690994f) (w 0x32ce54281871549 0x32e61b780f3197d 0x19c2545c36f1515 0x8d414d4cbb8caa)))) (q (q (q (w 0xc7c18c8298997b 0x33062868770997f 0xdd44584cc386ee 0x61c0ca86309163) (w 0x1c9639287569993 0x14b2665c65512e1 0x197c4c14ccf8a1a 0x103c206880099b3)) (q (w 0x30062088c00881b 0x1dc2560c7f11581 0x15945644cdb8db2 0x274e2b289d299bb) (w 0x2a9266fc255001d 0x198c4c14ce18372 0x19c43b5852899c7 0x339e1288b6a99cb))) (q (q (w 0x1112674c32f0505 0x2bba675c35b07de 0xa741108ced867a 0x98c5398bc10732) (w 0x33be01f86b10f42 0x1e6c2a38c1b0fa5 0x1e6c2fd87d29837 0x33ce1f9844099e3)) (q (w 0x1e743eb4cf586b6 0x98c14e4cf7880e 0x33ee30a89a299f3 0x2d4e1ae84fb16a5) (w 0x1fea67ec0f70735 0x25b267fc37106e6 0x2002680c0f501e2 0x83a681c8710c06))))) (q (q (q (q (w 0x14444b24d0585aa 0x1be46654d078a1e 0xe841408a5a9997 0x1da43ea4a5b873e) (w 0x342e1e8837e9a13 0x12aa686c0330249 0x6740894d0f89fa 0x207e40f84768227)) (q (w 0x344608f8b290c61 0x1a3c3468261103d 0x344e1138674903f 0x11dc68ac86710e1) (w 0x346612c839e9a2f 0x63c0348813102d 0x344a68dc16702d6 0x128a5c0c2271702))) (q (q (w 0xfa41c44d13888e 0xd8c52b4d1d8486 0x347e10482d894af 0x3a690c14b0781) (w 0xe02691cd2116fa 0xcac68f4d258462 0x349e27a84e29a3f 0x34a63fd886508ed)) (q (w 0x1d84284850d0d22 0x34b60da842e9a57 0xf9c0ab4d2f880a 0x1a7a698c3c5077e) (w 0x1f443194d338cbe 0x34de0e384329a6b 0x1a3269cc5fb0c59 0xbc2374d3b88ea)))) (q (q (q (w 0x1dbc3b088889a7b 0x304e1138c129a7f 0x15ac570876f0a91 0x1ed43e94d4181ee) (w 0x35163b5868c9a87 0x351e01883330555 0x344a6a4c0eb0aa5 0x26da689c6750062)) (q (w 0x145c29e4d4b8f6a 0x353e05a80fc9a9b 0x354614e80310269 0x352a6a9c5090a8d) (w 0x20440334d4b8f66 0x34f433d4d55902a 0x18965ba86249a7b 0xa7a6abc5f30c65))) (q (q (w 0xf5c2174d59843e 0x1eb413f83a49ab7 0x8401582b09abb 0x358620589b69abf) (w 0xdf26b1c44d1701 0x28d41bf4d659706 0x26da6b4c8011acf 0x10d22fac5fd0bea)) (q (w 0x35b61a08d6b8392 0x34bc20181c9136d 0x10ea6b7c42d086a 0x198c1434d718352) (w 0x1e744f34d738cbe 0x324c09149e7880e 0x1e8407b87e89927 0x35d63b7854a8fd3))))))))) (q (q (q (q (q (q (q (q (w 0x11d42a5876f0731 0x35de3d080f70ade 0x25b26bcc2110d01 0x15326bdc25f04b6) (w 0x7e41be4d7d88ea 0x360665585469aff 0x360e04a80910c65 0x1f82518c7891461)) (q (w 0x2cb26c2c6150fda 0x6a408f4b2d8d76 0x29e46748b9c9b0f 0x7440444d898cbe) (w 0x36361ab8a8c9b17 0x363e39086650d35 0x2e726c8c3610559 0x362a6c9c7210cca))) (q (q (w 0x1aec66c4d8b83c2 0x365610e87fe99b3 0x365e1be876d0ce9 0x9e46ccc7ad073d) (w 0xc6418a868e9b37 0x11342bc8a3c9b3b 0x368641e88009b3f 0x29a26d1c1070269)) (q (w 0x11f467d4da58126 0x15d42e98b0e99f7 0x1f8a6d4c3d71b4f 0x217c22b4dab8e5e) (w 0x15e45584dad963a 0x1eb452d4daf889a 0x36ae3d28daa94b7 0x42c3d7858b1369)))) (q (q (q (w 0x325e32a8c969b63 0x21c440c87b30ee1 0x17342fb86309b67 0x26361ed898c9b6b) (w 0x1dac3384db786ce 0xdb41c04db98a5a 0x1c145c54dbb844e 0x36fe1e983b49b7b)) (q (w 0x37063c582410711 0x1b7e3df87a70dbd 0x4926e1c7c50975 0x1f4a6e2c03f0b02) (w 0x1e6c2fd868d0eca 0x8ec0074dc788ea 0xf5c4894dc9849a 0xab405282b09b97))) (q (q (w 0x1ade35b8d629b9b 0x4d2238c02508e1 0x16c09a4d638042 0x199439086a280b7) (w 0x37463df87e49b9f 0x68408a4dd38c22 0x375e0e38dc49bab 0xad26ecc0530569)) (q (w 0x4341d04ddb80aa 0x1f5a6eec089021b 0x33c0074ddf8bfe 0x378e22a899a9bc3) (w 0x27d26f2c87909dd 0x93415a49f58496 0x1f526f4c04d1bcf 0x37ae3cc84090e36))))) (q (q (q (q (w 0x11f45ce89ab0aa1 0x37b613c839e9357 0x1ffa060c0c11ba9 0xf3c4764dd58432) (w 0x1c40c04def91f2 0x13423384a49be3 0x32ae655854a9be7 0xad26fac0bd0741)) (q (w 0x3045004df7848a 0x17a42f084ba9403 0x17a629187868bc3 0x11ba6fcc7c10fc5) (w 0x1d9c2a34dfb805a 0x25926fec5fb1436 0x12626ffc44b08a2 0x194c56f4e0189da))) (q (q (w 0x18ca701c6a915bf 0x72431a4e0589da 0x43c2ad4e0789da 0xafc3704e098a3e) (w 0x2fce3548bf29c17 0x383633382730d35 0x383e1af80470569 0x38466e680590561)) (q (w 0x27825bacb750111 0xab2709c08500b2 0x9d41a68e130046 0x1afc6994e1393c2) (w 0x3856066800e9a67 0x1b2c5334e1781be 0x17ec2fb8d1694cf 0x38663d780c09a2f)))) (q (q (q (w 0x37625c8c35f1721 0x1eb46994e1b86be 0x1dcc33e4d3384f2 0x35142a54e1d8efa) (w 0x3400488a49a8b 0x138c0b88156914b 0xbfc18183c1015e 0x2401780230602)) (q (w 0x1aa4339417180da 0x8c433a43018ca6 0x98c6bb430388a2 0x318e1fd8c629c3f) (w 0x388607b856b19ad 0x2ef2711c2d10785 0x2ff2712c7730efa 0x2fea5fec6530d52))) (q (q (w 0x8241424e27900e 0x343e2cc8d0e9c53 0x5dc1dd82b70619 0x8fc5c54177826e) (w 0x34844ac83be9717 0x1f0c6e149598ef6 0x364e3608d929a43 0x2afa6e1c7af1c11)) (q (w 0x147c5d44abf8f5e 0x32c62b18cb09753 0x30aa2f8c7090be1 0x197c5624c2b8cbe) (w 0x36163d38d84958b 0x37a2704c7a91681 0x1b2c6f94de98d96 0x2bae3548aea9be7)))))) (q (q (q (q (q (w 0x2f7a5c5c7071715 0xdd45f14bdf86e6 0x342e1b48d0a97c7 0x294a6c4c6bd1b11) (w 0x1c346c64a538f4a 0x1fa62b087e89b1b 0x29324fac6cb13e9 0x299c53e4a4d8b22)) (q (w 0x2276386889c94cf 0xe1253ec3ed1a45 0x1e7c6a24d2387ae 0x316e3dd8c5a9a8b) (w 0x33f264ac3f51929 0x1e8c6a04cfd8f46 0x25463d189509a83 0x20ca6fec79b1bf9))) (q (q (w 0x1dac69548338f3a 0x26ae3d589aa9a57 0x27d2682c6691a09 0x1ebc52649f58f16) (w 0x1c1439086f4949b 0x96461e4e2b85a2 0x1e841318398987b 0x8dc5904e2d86ce)) (q (w 0x28e44c34b218cce 0x8f4127800e9c5f 0x73641881cc849f 0x1c24418c7030975) (w 0x27ac6d582829c63 0x1a7434c87810cce 0x8543ff4dab8f4a 0xfc0914e33844a)))) (q (q (q (w 0x206c41281009c6b 0x2dee3748b7a9c6f 0x1f1471cc14f0781 0x38f6381867c9c77) (w 0x1a0c33e84db0761 0x136e04088ac8763 0x71471fc0390245 0x1f5c19087d29c83)) (q (w 0x391603b83109c87 0x36e2723c22d0709 0x1acc724c44d0af2 0x393644e830c9c97) (w 0x393e3ac84d70ea5 0x2ea68bcd170d19 0x2e0c1c040bb81e2 0x19f4365846e9ca3))) (q (q (w 0x1e143bc85190d06 0x53c3e28a1e9ca7 0x10445dd4a1f87da 0x2c1601e8b049777) (w 0x231272ac70f0975 0x1c1c72a4e57838e 0x395672b84328e0f 0x2a4e11f870f1525)) (q (w 0x395e11f8707061d 0xc1c37b82110ce5 0x9cc5904e59861a 0xfb403d8bae9643) (w 0x131c4374baf943e 0x30c66188c149cb7 0x2ebc1868a2916fd 0x287c44e83ed059a))))) (q (q (q (q (w 0x28a659487d6943f 0x2ca63b6875f0729 0xe4a052c0a500ad 0x2ada1c9c39b0ec6) (w 0xdbc5dd439b8666 0xdcc0778398975f 0xcdc19f88169777 0x92c6c84e5d910e)) (q (w 0x8445244e5f8d92 0x398e1318bae9cc3 0x18c2732c2df0e21 0x268a6b8c5fb1ae2) (w 0x150c3484e678b16 0x9161228e448a87 0x201a722c2630725 0x2f4c3514e698392))) (q (q (w 0x39ae51a837c97a7 0x30546b5c33f1ad5 0x25de1fd89769cdb 0xa72737c7af153d) (w 0x1ebc1cf4e7184c2 0x39d608183a29ce7 0x49273bc0eb0a99 0x8241414e798376)) (q (w 0x39f632b82029cf7 0x3a73fc5fb1365 0x36841364e818a36 0x36861138e5084db) (w 0x10ea741c5fb1481 0x38641ce4e8583ba 0x35ec1cc4e19873e 0x3a2623a85469d0f)))) (q (q (q (w 0x21aa745c48b0241 0x3ac1ce4e8d900a 0x21541ef4e8f84b2 0x3a4e22384a49d23) (w 0x14b41c084471af1 0x23623b0c7610ec6 0x18ca2f0c92b0bc2 0x38aa260c6310982)) (q (w 0x1f0c4a288ed0cca 0x3a5638588ec9af3 0x3a5e36084fd0941 0x24c2051c0a300ad) (w 0x3a6648b89230d6e 0x250411387630701 0x3a762c489489d37 0x38ae33287c31c55))) (q (q (w 0xaca74fc5bf0f0d 0x3842750c0a7015a 0x299e32f8dc914ce 0x299a751c02d0a79) (w 0x372c46c4a678d7e 0x94c23586849d4b 0x283c489446b8e1e 0x197c3858a309d4f)) (q (w 0x3a7628b8e9c9d53 0x1bcc1074eab8bca 0x91c32f89808de7 0x18d42d3860c9303) (w 0x3abe3de84ba9d5b 0x1a6a758c57b15f1 0x8141414eb38e4e 0x3ade12c839c9d6b))))))) (q (q (q (q (q (q (w 0x48a75cc3171ad1 0x1adc4954ebb8326 0x239c48f86b79282 0x3afe39580889d7b) (w 0x3b063f287e30c3e 0x1e1a761c791128d 0x1b045884ec58f82 0xe8407581229623)) (q (w 0x1e3c480891f007e 0x11f45964ec78f2e 0x24d2765c9231d93 0x3b0c4a28ec71d92) (w 0x71c2c187950f26 0x24f448988e71d36 0x3b2613f839e9d8f 0x1d4423984e5092d))) (q (q (w 0x3b3639386bb165a 0x298c5a880230149 0x8405e80e48047 0x145c30a8eab13a2) (w 0x12ac25080230906 0x8e23184fd0d8e 0x24a2052c9230b26 0x2942c680231d96)) (q (w 0x2cb449940238fda 0x1c9c3f340a588fe 0x8c0528615128a 0x164c67d40238fda) (w 0x1e3c4958945126a 0x3a6a4e8c7950f26 0x3b0c08b83790046 0x8e3ca87931d8e)))) (q (q (q (w 0x294a5a8c7951269 0x2d444a286c108fa 0x3b0c76387ed0f26 0x2960528e9894a7) (w 0x36143df8e311d99 0x247c39386b9007e 0x149405287ed128a 0x294c75e87930f2a)) (q (w 0x3b1c01185251d86 0x2962c68b468047 0x161448f857d13a1 0x239c0118ec71d86) (w 0xd942808b3e8047 0x1c9c3608daa93a3 0x1a12529c7ef08fa 0x1e1a59fc4690e1e))) (q (q (w 0x1c9c4f54b478cc6 0x8c48089450fde 0x27ae76187970f26 0x18b25a8c4690975) (w 0x29fc4764cfb89de 0x37c066800f1526 0x1dd43c089050976 0x27ac3de87bf0f82)) (q (w 0x246a549ce9b1d86 0x247a6d5c6b90d6a 0x160c73c803f14a6 0x8c49e893511b2) (w 0x3b0c54989450f2a 0x1d82529c92b0f26 0x1e4c4a2857d0d76 0x294c4f587810eea))))) (q (q (q (q (w 0x288c49a47619d36 0x294e3f8879513d7 0x282408886950749 0x13e426b84d30112) (w 0x1a561e888d889af 0x135c56085e706fe 0x18543f3872f1312 0x251449a89050976)) (q (w 0x1f043de87bf1202 0x3b0c3f88a530eea 0x1e3c3c987950f2e 0x161c56744d78ec6) (w 0x1d8c0528ebc8ec7 0x1ef439784bb1312 0x288c6e987e70f06 0x1e544a289350c2a))) (q (q (w 0x135c76187f10f26 0x8e3b080230f1e 0x239a052c33315c5 0x2d4434040238046) (w 0x1cbe32f878689af 0x24043c78ded0045 0x1e4c4a240238f2e 0xf2448240238046)) (q (w 0x15f45dc43c99226 0x14602880888ec3 0x1d8e49185671229 0x1d8c2af8573122d) (w 0x26261388a0a8ec7 0x1d4a505c27f0d3d 0x76c4c740ad815a 0x295c4ad498f86ba)))) (q (q (q (w 0x76e0ed808894a7 0x1262549c45f0d01 0x7540444ac189ca 0x94c4554acf83ce) (w 0x186c3f54ae388da 0x263c44b4bb98f7e 0x8e01188c4931f 0x1d526f6ce951589)) (q (w 0xb43404e79814e 0x2a7e54f89349d33 0x8e01187950f1e 0x1e3e47683f311b1) (w 0x8e3cb80231201 0x10274dc0d9001d 0x3a755c495147e 0x3b0e0678ebd81c6))) (q (q (w 0xe92505c6671415 0x3a763c7ad0502 0x3b360628ecb81a2 0x3b3e721886f0fa5) (w 0x238c4708e7f1191 0x39fe4d988d89193 0xf2447c4ed18bf6 0x3b560da86309da7)) (q (w 0x239a507ca0f11f1 0x35740074ccd999a 0x42c06280d11daf 0x241276cc5250b36) (w 0x3544954edb9616 0x303c4824ed99db2 0xcec14c4c0f926a 0x305419c84329dbb)))))) (q (q (q (q (q (w 0x7045684edf9002 0x3b8e6d488d89dc3 0x89c4a087891bd9 0x24ac6918ad10422) (w 0x3b8c47388d90382 0x37b676c88f91d4a 0x30bc63687b310e1 0x3b6628484251436)) (q (w 0x354a772c36d01f9 0x2d41bf4ee78bf6 0x102c6964ee981fa 0x11e45018ee89a5b) (w 0x280e2fd8ee71962 0x283c775ca1f1d99 0x280c49a4eed8792 0x3bb44a38d2d1256))) (q (q (w 0x1214343838b022e 0x15746f685970b22 0x195436986729ddb 0x36a450188d49ddf) (w 0xd045664a039a5a 0x70421a84c10c66 0x280c49188d30bf6 0x232669688c918fa)) (q (w 0x232446d8da91259 0xe2c08b8eed1d4a 0x164424286870aba 0x1dc2464cded0b2e) (w 0x286c36c840b1a9e 0x221a469c7b319e2 0x236e31884c10b96 0x72476c8c7d17ed)))) (q (q (q (w 0x209c46988db036a 0x11e4432886b10ce 0x17ec2848ee71962 0x23ec46e88f711ea) (w 0x12142c885971192 0x15741c581171bda 0xdb41bf48278d0e 0x234e71983849193)) (q (w 0x23ee0d681bd1001 0x10bc501c3411829 0x24f26a7c8fb086a 0xdfa413c913104e) (w 0x1da41bf4ded8ede 0x38160df8e049db3 0x234c76c8e431001 0x31dc1614ed99192))) (q (q (w 0xed41dc865507fa 0x366c4134c778ee2 0x3bb62fd8934904f 0x3a778c0eb1961) (w 0x3bd60638ef381ae 0x3bde21781c111b1 0x209c77ccd5d1de9 0x24d4741892a904f)) (q (w 0x3bee2fd8cb09d07 0x337a413c12b104d 0xcac1424cdf8482 0x10b277ec3a5077e) (w 0xefa77fc3d50676 0x3052780c3a50412 0xd046084f039046 0x3c1621984c10c66))))) (q (q (q (q (w 0x10bc38d81c91035 0x208c7368d2d0fb2 0xf546968ee9104a 0x3c1e6368d4a9cdb) (w 0x21ba784c1b50392 0x1304782833908ea 0xf647704f058866 0x1c6c7848f049dc3)) (q (w 0x286c3ec87b30f6a 0x3b62782c5090bf6 0x234c5014ed99c0a 0xf5c4648acb085e) (w 0x23dc46a8a038382 0x235c23a88d09e13 0x3bf67808efc91af 0x102c14f80910399))) (q (q (w 0x3bfc10f8ad118fa 0x2e62048c3d50676 0x209407e4f0b8ba6 0xcec10f8c9c81fb) (w 0x42c3d788ed193b 0x3c3e6a587709e1b 0x3c34788ceeb1db5 0x3c36413859111ca)) (q (w 0x39b4789ceeb11d9 0x24d46078e830bf6 0x14941c58117128a 0x1302607c9470aba) (w 0x102c6f689b7084a 0x151c58287150e36 0x11d46e38dfd163e 0x39b649a891f0bf6)))) (q (q (q (w 0x251278acd83053d 0x303c49585971cda 0x165c472855d104e 0x209c7868c0f1256) (w 0x208c7744c0f928e 0x23e460788e69cdb 0x236476c891e981f 0x162c7848d2d0bf6)) (q (w 0x1574771892b0b2e 0x23e4752894711ce 0xd040e64c0f981e 0x24f276cc42d085e) (w 0x2640e54c0f981e 0x303e60789129dd3 0x38a2784c0eb1481 0xefc1cf8e298656))) (q (q (w 0x3c5e3d789349e1b 0x34c46c4a9f953e 0x2e642e988d89e33 0x3c7654f8f1b81a6) (w 0x36c4954f1f981e 0x24f46078f1f1e43 0x37ac38a8bea981f 0x28441ce4f1f8faa)) (q (w 0x3c8e20089049423 0x166a77bcea51ded 0x76a792c5251cde 0x278c76641cf839e) (w 0x23e2607cc0f03b7 0x303a793c8d91b52 0x3c9c49a85fb1de2 0x3a607cf250b22)))))))) (q (q (q (q (q (q (q (w 0x13046b04ef193c6 0x1c6c6fe8b1f1c0a 0x1ab40e08dc70e2a 0x23cc46588f708ea) (w 0x1f4c38a88769ac3 0x23546a588071b6a 0x34b421784090982 0x23540e083d71c0a)) (q (w 0x37b42a44dfd922e 0x3c9623a891e9bdb 0x37f41bf876f0a8e 0x3544a28d611d4a) (w 0x1574737859b1dda 0x165c4954827904e 0x33c2413cc0f104e 0x209c4894c0f8e2a))) (q (q (w 0x1dac75b8690904f 0x36c2cd4d618a8e 0x3ade4138a2f1bfb 0x15740698e7f1255) (w 0x3adc5178eed0b2e 0x233a75bc12b104e 0x242428480d31806 0x28bc4858dfd0b2e)) (q (w 0x4ac75b88270aba 0x1fec41d82688257 0x25c19b81cc904f 0x24f241dc42f085a) (w 0xd1c155412b8256 0x4ac4a34237846e 0x37f656888e68257 0x3ade1138a4b1209)))) (q (q (q (w 0x321a793c8e71282 0x39b460a4c878bee 0x39b620583410846 0x1ecc438886318e1) (w 0x89c112868b0fa6 0x11d42fd829f053a 0x31c62e585d10d5e 0x360c7838c0f136d)) (q (w 0x39b42e885cb18e2 0x3c1420584091732 0x3b9c2fd8cb10a12 0xd044004c0f91ce) (w 0x23b45078c1898e3 0x359a736cecd143e 0xd046918c15044a 0x23640e0842f086a))) (q (q (w 0x15a449a4d679d4a 0x3ca604d86329e0b 0x36b2795c3d915a1 0x303c49a4f2d8992) (w 0x3062607c94b1256 0x3b4449a4f2f87aa 0x252c49588f901a6 0xe2c08b8e6f181e)) (q (w 0x359e6b388f8981f 0x3cc623186c70941 0x35406d8d6711cd 0x3c52607c913181e) (w 0x253c4db4d67867a 0x174c564494f8982 0x34c06d88cf1212 0x31f46a748cf8ad2))))) (q (q (q (q (w 0x234e46488d29a9f 0x24f2799c3d71a9e 0x280c47c4c0f981e 0x3cd61f488ec9407) (w 0x23e279bcca11209 0x280e50188d91cda 0x3cda736c0d511b1 0x42c76b4a039406)) (q (w 0x3a0c0758ef89daf 0x36c4a28ed71296 0x303c50180c701ae 0x170c2914a0391ce) (w 0x280e50189128a47 0x1522607cd830539 0x280c49e4ed78326 0x189608586249407))) (q (q (w 0x358277cc5010951 0x157c4d94d619cee 0x42c4f88eca9e6f 0x3c08183a09d97) (w 0x262425384671e73 0x358279dc0550d96 0x3be279ec4750bf6 0x1ab479e4ef98d9a)) (q (w 0x235c3568d609e7b 0x31476548d791a2 0x1ab423a8d609d97 0x23e4771892a9e7f) (w 0x3b8c0648e9a9dc7 0x1ebc0858ecb13e2 0x3ac7414ecb9406 0x3d040ed8a029e83)))) (q (q (q (w 0x252a0edc0d51d96 0x76e76581db01aa 0x3bc606c80c91de1 0x3b8c77880eb1bd9) (w 0x24d42fd88f91d4a 0x280c76581db1e0a 0x246a0edc93d1226 0x37b63b189311e7a)) (q (w 0x3b2e12c895f0555 0x2b7e1d1825915bd 0x41c7018a571d95 0x245256fc0c715be) (w 0x34c56f88d11e6e 0x1a946f689350bf6 0x2bec48e4adf8d92 0x24fc4998ecb9252))) (q (q (w 0xe82499c6c915be 0x3b8e52b8adf820e 0x24cc771895f0569 0x120431281db018e) (w 0x3bca499c12b1406 0x2cbc0758f0593e2 0x2464497894b08ea 0x1894499893b124a)) (q (w 0x4ac50181db018e 0x35c5de49338902 0x235a7a0c24b0d92 0x17ec48a8f3701a6) (w 0x3d0e3b188d79e7a 0x3d047a18ecb127d 0x1ebc3b9877d1e2e 0x280c0ed8933127a)))))) (q (q (q (q (q (w 0x3b2e0858f049267 0x3b8c4ec82490569 0x120c124cf3b0d9a 0x280c0ed80c71d96) (w 0x3a771c9330256 0x27644c48f0588ce 0x1b344ecc0c7094e 0x3b8c3d7848301ae)) (q (w 0x4ac50181db1266 0x34c55988d49267 0x36c6cd893291ab 0x24fa499c1db1406) (w 0x13c5a1493f9bda 0x1a9c23a8b8e9bdb 0x246449789391296 0x24ca48cc93b124a))) (q (q (w 0x3d02492ca031bda 0x24be3b9877d00aa 0x235649188d5122d 0x235c49480d31da1) (w 0x246449f876311aa 0x1ebc02a8031125e 0x280c49981db124a 0x76c50180db1b36)) (q (w 0x3cfc12489068ec7 0x3b2c241890b0bf6 0x244448689090aea 0x280c0ed80c70ec6) (w 0x233c48542498256 0x24340ed82490f5e 0x1ebc31242498ec6 0x241c2408f3d1216)))) (q (q (q (w 0x4ac488824900aa 0x243448485751406 0x36c5018d9b0ec6 0x3b72095c94703b6) (w 0xd0464741db84c6 0x1f3434742499036 0x115433a46258ee2 0x23b41e589048ec7)) (q (w 0x233e04b8f288797 0x208441282490ff5 0xdcc0ca871b01fe 0x38bc722895706e2) (w 0x9262038263130e 0x38bc7228b2916bd 0x33a246ac2630d5e 0x235e34f8699040a))) (q (q (w 0x19d407c845512cd 0x1da43b287b3072e 0x24263ec87d50c02 0x2d14485c4cb0cf1) (w 0x12fc294490d88a6 0x246635c891e9223 0x24963188ee90c59 0x38ca497c1b51cd1)) (q (w 0x24ce574852b0a1a 0x24e619d83d90859 0x24ee1a081bd0865 0x1c0249fc2631c05) (w 0x2724229894b986a 0x4400749679492 0x17cc3898bd29407 0x9643b48a390faa))))) (q (q (q (q (w 0x2d163d58393072e 0x2d125afcaed1281 0x11f45b18b4581d6 0x19d43698dfe96c7) (w 0xdc41b98b830faa 0x1d8a5c7c7690eda 0x1f2c68b47638452 0xcfc2194bd38f66)) (q (w 0x259c674c1c9186b 0x2f4c3ea8f1f0e2a 0x17dc4e4844d08a6 0xd0a5e9c6530d4e) (w 0x34241ca4d178136 0x38be18a83191bdb 0x592734c2631741 0x6fc0a18635011e))) (q (q (w 0x14ac41588010a1a 0x3522047c5d31266 0x1abc349899708e6 0x388c25d416584c6) (w 0x25d425d41bf8296 0x154a415c00f1a42 0x143407f49338212 0x130c4a54d498a12)) (q (w 0x323664689049c47 0x2d164ff847d1689 0x2e3a765c0db11f1 0x15a43184b8f8516) (w 0x97c5ec4ed18bf6 0xe5c1ca893b01f6 0x22bc27588069dbb 0x1a82275c71d10de)))) (q (q (q (w 0x11d46c04a299452 0x25a22b3c5670d62 0x92206ac0d51d4a 0x92620386af11aa) (w 0x17443158d4b0fad 0x10bc19b833f161e 0x23561ea8d2d085a 0x36060e083d9085d)) (q (w 0x2d6a70ec2471c39 0x10b459982590666 0x206a5adc40713ce 0x35243ea8825063e) (w 0x18d2771c52b0ece 0x3ba60e484330136 0x3ca62e8886f0fb1 0x10cc31a83191a2d))) (q (q (w 0x3b562ff8ed49a2f 0x3b541ca8ee3072d 0x3b8e20385751dd2 0x2b4a79dc1f904d5) (w 0x23544764ad38d4e 0x34c47c48d5880e 0x3b8a7a1c8d91e7b 0x2b9e2e9811715ce)) (q (w 0x3bda46ac8d51e85 0x23547a184071e22 0x2b9a46ac5751202 0x235648088d50aea) (w 0x244a573c77516f9 0x2356495812b11aa 0x235409580d51201 0x4ae46a80db11f2))))))) (q (q (q (q (q (q (w 0x290a40ec8051039 0x8b459948d58d66 0xc6462181cc9dc7 0x24f277bc42f012e) (w 0x219423c412b8256 0x10d44698c709e23 0x1fec6b5881698e3 0xf46bd4d6b8432)) (q (w 0x3d1e06c89d69e8b 0x35ba095c12b128d 0x311a6b7cd2f1cba 0x1ad46d04e5d842a) (w 0x160c46188be9e93 0x242e263890a9187 0x3d2e3da85f70fad 0x1f547a6c6d310e1))) (q (q (w 0x1fc6248d829e9f 0x1fec4058821008a 0xdb457c852d08aa 0x221a624c76f06d6) (w 0x202c3b88f518f66 0x2be429680450cde 0x1d9c6ef8c4695f3 0x2ad45928a4515f2)) (q (w 0xe0410e8d25038e 0x360c3e787709ea7 0x311c2968af90cde 0xe0410e8f530816) (w 0x2ad45928c491a4a 0x3b9c60b466f838e 0x1164247848b0c66 0x1fec58e882110be)))) (q (q (q (w 0xdac1b6852d002e 0xc5457747cf8ede 0x31243e7482183f2 0x2ad421a8407052a) (w 0x2c944bc837f070a 0x546b44af9838e 0x351c2194c178126 0x345c3ea4d47824a)) (q (w 0x28d460a8f4e9ea7 0x31247a480390066 0xe042e887690f9e 0x49455a89ed16e6) (w 0x3d4a3e7cc2f038e 0x31262958ed50ece 0x3a544c94f49838e 0x2a327a7c941112e))) (q (q (w 0x25047a78d210e1e 0xa547a485d10cde 0xf541e38e550666 0x84461781c7024a) (w 0x25410a899a9e93 0x14c431a8c47091e 0x317a7a7c0150a56 0x541138039007e)) (q (w 0x404284877098bf 0x20dc119800503fa 0x102c60a8d4b1046 0x1b2c54941fd8812) (w 0x247c3c087751a42 0x7f4045803b112e 0x317c473866f1282 0x102c2048f4f0ba2))))) (q (q (q (q (w 0x30bc55a83d51e92 0x1f3c00a837b0422 0x20820fec1c7024a 0x101c1ca8e55148a) (w 0x1f3c1bd801503fa 0x230c0e38ab5024a 0x3a9475383c9127a 0x2c3a0fec12b118a)) (q (w 0x23142bb8af90ba2 0x24ac09581fd127a 0x8ce229853083fb 0x4fa1bdc06102c5) (w 0xaba337c50b0a1a 0x11623e7c2590062 0x4042fd89d30982 0x20862bb8c45000a))) (q (q (w 0x20de44b835d1325 0x14543b849938f02 0x360c0914a93946a 0x311622a8a3495f3) (w 0x220272ac85107bd 0x123c2778045101e 0x18d409280951902 0x1a3a7a4c5770a62)) (q (w 0x220467d4f4f863a 0x244a67dc80717d6 0x267c29441fd83fa 0x1f643698e22933f) (w 0x29245e982ed0c66 0x3d225e9c42f190e 0x3d4e4e28125002e 0x14c27aac5770249)))) (q (q (q (w 0xdbc5f74f578aee 0x1b64661813f17b6 0x17ec6438beb1e3e 0x206c41688011046) (w 0x1f540e385770bfe 0x20543d98c2c97b7 0x13bc43d8879110e 0xf8442a887697df)) (q (w 0x21563db87b30f6a 0x322e42a8c8b0685 0x19dc22a899b0249 0x3c7e61382ae8cef) (w 0x24463b3891110a9 0x3d5e5f784bf1ead 0x345c7ab803f1ea9 0x321c21789110faa))) (q (q (w 0x71c31a8ed51dd2 0x123c5f749118aee 0x2714640812517df 0x244476a86351dd2) (w 0x24460e38577190e 0x345e2e88beb1e51 0x19cc2ff86b30ced 0x345c3d986550fae)) (q (w 0x40404a8f028cef 0x18d42fd811f024a 0x71c2bb8bdd0c62 0x1dc268bc40b080e) (w 0x4c6aa4ee9816a 0x208601988208027 0x4942988c8117dd 0x1bc468f4bef8aee)))))) (q (q (q (q (q (w 0x320650f8ca48de3 0x1ecc3da888d15e1 0x35563eb888d8ece 0x3c0e48885d110a9) (w 0x2f6a794c4c30c69 0x214c48883e10ba2 0x3c0c3eb85ff1036 0x25e469b83410672)) (q (w 0x2f6c2e9891097b7 0xcec69b4bdb91ce 0x7f44628bdb11ce 0x35b46a54bdb8256) (w 0x1dec5864f5590aa 0x390444b829701d6 0x214c40d808b0072 0x13ba586c42307c2))) (q (q (w 0x260a7abc5d11b8a 0x3a5412886c71326 0x4024c9c8ed1282 0x149c55a8771016a) (w 0x264c35a86550cea 0x375c319891f0bf6 0x201c41188811eae 0x2c346b68c15136e)) (q (w 0x24142e885cb1eaa 0x23b446c8d171202 0x10242058401080e 0x13ba05ac1c70aee) (w 0x208c44081011c6a 0x102c2038c15100e 0x174c68b48818812 0xefa05ac8e7016a)))) (q (q (q (w 0x131469082f9056e 0x17ec44084bd0986 0x15dc5ee86350c62 0xa7a17cc33b038e) (w 0x492262c03f0d72 0x71c2bb8ab51042 0x208435a8cca9043 0x218c41182f917f6)) (q (w 0x10242058c15100e 0xbe62038401120a 0xe94410c7ad1289 0xa7c07582590d5e) (w 0xbe401c8e41052e 0x240421a83c7098a 0xcec0e38577080e 0x2f6c46280b511ce))) (q (q (w 0x2d609581fd11f2 0x17fc64580930249 0x174478187d70866 0xa24488842f0ba6) (w 0xa5e46281c70aee 0x321c76a8bef0c69 0x251217cc1c70aee 0x2f4c33b427384e6)) (q (w 0xbb417c8ac71282 0x33a42198c87066e 0x15dc0e3842f078e 0xa5e1448297118a) (w 0x1ebc1d080eb1569 0x2bdc015895885f3 0x3ac73f83a107d6 0xbe449a8e830bf6))))) (q (q (q (q (w 0x23142bb8901120a 0xa5c20384010cef 0x4ac0fe88f9016a 0xa5e385875a816b) (w 0xfa61f482510711 0xfd41c480cb049d 0x108429280b49103 0xa423740b58f92)) (q (w 0x100429286769223 0x4ac4624677880e 0x4ac33b49598842 0x236233bc4210f92) (w 0x32c4ee89939946 0x742984b0d91b2 0x25663e4895897a7 0x34dc5edc2950249))) (q (q (w 0x19dc05a81c70aee 0x17fc6454bef92b2 0x174c2e888550fae 0x10cc0928a451892) (w 0x10cc17281c70aee 0x25645f781c7085e 0x108429281fd0cee 0x11205ac0b50f92)) (q (w 0x2d447c46779012 0x1f24210852503fa 0x7f61208a2a816b 0x21565d78c3d0fa9) (w 0xd0a4acc1c3102d 0x2d449e4a2b8632 0x2fbe3b983a0816b 0xe7c1df8209001d)))) (q (q (q (w 0xe243b9877501ae 0x3cd44824c3d818e 0x16c428681429893 0x11d43e88692990f) (w 0x3512645cf3f0d5a 0x3cfc35684750fa2 0x14242b08e889947 0x272e36689ca8ac3)) (q (w 0xcfc2184ce98906 0x15e455589408863 0x1f2e3e5868c9557 0x3bd2555caab1269) (w 0x345e3d7810b13e2 0x247c2cc80551395 0x10c269bc6870906 0x14a2218c3d9037a))) (q (q (w 0x2d273fc5d708a6 0x1bdc5244e839a6e 0x15436589d89dab 0x199c77949d98b32) (w 0x2cbc3038ee49e07 0x14241c58d610ee2 0x1d943e58d609dcb 0x209441f82688f97)) (q (w 0x3b945f98deb06d6 0x11d4284838b0ee2 0x9d44d0483f8ca6 0x42409a4d61826a) (w 0xc9c52b89a11dcb 0x1542cc82b1056a 0x1eac5ea42b18d9a 0x2f566af8e109343)))))))))) (q (q (q (q (q (w 0x2226afc2710559 0x37663668a571bb2 0x295c6ec82750559 0xd400f4f558d9a) (w 0x3b6200fc063045e 0x3d5e63e842f0316 0x6fe0df87c30975 0xe127acc5df0bce)) (q (w 0x326e60f837f1936 0x12ea7adc01d1469 0xa7271ccd211c72 0x25840c04f5d807e) (w 0x236406589929ebf 0xa460d882909ec3 0x29d27b1cb9d123d 0x25627b2c33b0446))) (q (q (w 0x308409149598362 0x3da67ab87d69ecf 0x23647b5ca1f1ec1 0x23140488f129edb) (w 0xe02048c8d90c52 0x34345928a3518be 0x326c64c8425182a 0x102420580910afa)) (q (w 0x3ac59740919e66 0x313c62689b69937 0x328c7478c8a9edf 0x3a3e0dc811e9947) (w 0x356a7b8ccff072d 0x1d9c7834d5b8372 0xe147ad837e9e0f 0x3dd60de84349ee7)))) (q (q (q (w 0x14ba7bbc1110111 0xcac73d452f8ed6 0x282e3d68a0a9cf7 0x3b4a5dcc7a71771) (w 0x1e2c0fe4ed38842 0x230e31488c283fb 0x3aa2350c0230d41 0x1ea47624ea98d76)) (q (w 0x260635d89809d8b 0x380a0dfc3ed037d 0x14c77c4e038f3e 0x15863cf85609df3) (w 0x3d621f4c78b07d1 0x12d47294f5987da 0x2c260118b089ca7 0x3b9a49fc7a3127d))) (q (q (w 0x1aac7344ee78f36 0x39a63d48ec08d57 0x4a397c7ad0e5d 0x1e7c2b34013811a) (w 0x7e228801e811b 0x2d8a0bbc17902ed 0x20c0b841798f3a 0x159e0118a2882e3)) (q (w 0x35aa514c3d718e1 0x1eb47644b6387aa 0x35ae3d48b4298e3 0x1aaa760c55f1dcd) (w 0x1e2439746ab8f42 0x2e1e3598b868e5f 0x5c20b2c7a102c9 0x8ac5b14171896a))))) (q (q (q (q (w 0x63451c839696c7 0x1da41cb4ec98322 0x3402773c1871886 0x3a3c65a8299042e) (w 0x30c2914f798aca 0xfc01c8bf68187 0x148e2b28b2f0246 0x34263ce8d0915c1)) (q (w 0x43c7bdc02b001d 0x3df6517838913ba 0x6360c680b31c6d 0x3dfe49a810b1189) (w 0x2ff414f81bd0085 0x1d8c111833b1e56 0x93a7c0c6af0ca6 0x247a7c1cc3d018e))) (q (q (w 0x2ff448f4b7996f2 0x23b479a8f829f0b 0x85c28589669f0f 0x1f543ff87151162) (w 0x3e1c48284011986 0x194c40687631f02 0x1e4435789411a9e 0x20347c08f8692cf)) (q (w 0x1edc48289411a9e 0x2de24b3cf1912ce 0x1f4c34685f308ea 0x173c4db86590e2a) (w 0x158c6368b990b92 0x6f473789350a12 0x24e4795840b0352 0x2de63c886af016a)))) (q (q (w 0xedc2bc815f0a61 0x1a0c161891f088e 0x7f433188450d8e 0x1c540c5808103ee) (w 0x1f5c49d842f001e 0x100406380d70faa 0x3a541f48251120a 0x1e4463e8b7911da)) (w 0xafc9670f16 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(3,220454363217924),(9,2804112281281264459785),(15,3726571090403085459461),(17,974901),(40,905319193217540233),(45,534850549461091679044652630148),(47,8117522257818525302825),(64,222654191878160),(70,31133418946813199529615398),(71,16118715083659572337251583732801060893),(72,4564005188783550655984458378158121),(81,756693258285949060),(82,797228950245154824),(84,97318457319582),(86,9445804952208547651729),(90,1008876143438897217),(93,3210102791484442091539),(96,117658147291287),(97,117661972979867),(106,959372284014288949),(118,382823562593116179),(126,14757638469841804517394),(134,135252212441235),(137,819743653069250706),(149,1144037463540572278),(150,53198971810228306418278551),(153,13423091849),(172,4462669911486872444990746554245260),(174,396352505497460753),(175,2040764575523264364392748098319380277895602200),(178,67103352950386161659338793),(184,5071117445933608440931238286598277),(186,14832353435),(187,39216708723984610932953954258514305074),(188,571995401502796123194444464183),(193,4989925879988007526604292569112584),(198,3173083200348500451344),(223,8043699253277296402579),(229,19344510362924130330935312),(230,29015916919841163728584720),(231,95668317429913),(237,31435871632023758079074340),(249,1008911880453062808),(250,70126220906306276448059542),(253,9003074083389556687011),(254,1062977070777671843),(281,454914145805574221),(283,6383334649110935617672),(290,71333560125763489614766213),(292,38387748668272371189489688),(295,99517413499026),(310,30829600855720030204313616),(313,92919941062758),(328,1783461189653897241),(331,9445777926760881848493),(344,8302003217601444216985),(352,481919248948813850),(380,7932924163758934728729),(384,486445391383437348),(385,3837377684774920298501),(404,131403519107230),(417,1807988108998335512592),(419,97318390276254),(420,7121285486199130292377),(445,2213811968422510280721),(457,34088551759894),(461,797228950245154852),(472,604186074244249558057103949956),(484,105565599014965),(485,102266124640317),(500,125906632220845),(518,1783460091014864912),(525,19345137664825822487494672),(536,292768063659679761),(560,8707854109071898124421),(562,8560248627436069265541),(565,1044961021390069893),(568,1026937276964839561),(601,222658218901580),(608,436900846807654432),(610,328789163828871193),(615,8523395679382683590806),(618,1153052361323290800),(619,604185469892033728732838142116),(621,201763470950416),(629,274854729019146898384798203934),(650,14647120165776485146642),(657,19608181959034339802322495421376831510),(663,54432000286788),(673,292185285143130405016711774231),(681,999917878962077846),(684,1044961020786090153),(688,463922444504834121),(691,4990007617582793217391283436707893),(752,128657692196892),(756,619044377583625478490983923858),(757,123160135106716),(759,995415378645057565),(760,1099004218328064201),(762,32040113316027771239383056),(786,2576158204948905274243567503949862),(814,140754603065439),(823,10404346509172259651611),(827,14314997682363089100804),(831,8707903660212067082409),(834,1062977070777794724),(842,85766001090613),(846,1071984270166769830),(848,34088551882774),(853,495452590638030889),(859,1026937268172398633),(879,1148552060566462679),(888,124806113878183),(889,9261323995170582331555),(895,4021867644610805334060),(899,130307497607341),(914,9445795944457926213807),(919,9224412494277075681463),(942,807172572763133262769930436646),(944,116561655046169),(945,3837377684775725506565),(967,106115556016156),(997,3711995431417057027354405940944966),(999,8560081976655387877385),(1004,69826371108926),(1005,48384216432691),(1011,140754603065566),(1012,3800421139085892444185),(1019,30224768984008544149979140),(1020,213862125879372),(1021,216056316706820),(1022,27202085455049552476389380),(1023,218255339962372),(1024,217706389553168),(1025,220459195646028),(1026,224852409729028),(1027,224853215133712),(1030,3252489),(1031,3350793),(1033,3219725),(1034,213858098855952),(1035,215507366297616),(1036,14757800630218742456338),(1037,220455168622608),(1038,27204004159657835187290116),(1039,19608344260406572436241149817239355408),(1040,16577388646),(1041,3252503),(1043,16322195845417702990692356),(1044,3219739),(1045,609140252437497739804618801284),(1047,3350811),(1048,130307497607372),(1049,69823915596823941863628825),(1050,3219749),(1051,9224434989182783619229),(1053,237704134875028256363372576792),(1054,3252519),(1055,1121881779741562319139091856642441628468996286798377582616),(1057,3219755),(1059,8117522257819062239384),(1063,3219773),(1066,40878466961410817424006835169797824567),(1069,1148548761762881719),(1070,116012168577221),(1072,28713242729567838944813060),(1073,3252549),(1075,3252551),(1076,3285319),(1078,135254360121491),(1079,4095654622005155168302),(1080,217710416576588),(1081,191871893323852),(1082,3187039),(1083,224307486343244),(1087,17114718310),(1088,134152566710429),(1089,3187055),(1090,3219821),(1091,216061149134924),(1092,292172589650920822259486687236),(1094,4686026990258857091100),(1095,423386199433338905),(1099,1126002722790940816),(1102,15906586797),(1106,120409141239955),(1109,8707894651364685938852),(1112,4501537034272000925731),(1113,1416263397510015110796392331549878651709440004),(1114,62870636635070970534658181),(1121,116558433886297),(1124,4026966035),(1127,436900846807425041),(1129,218257085079593),(1130,499958389288804420),(1131,609136625549358428175966994597),(1133,118780872923781789647544352),(1138,126457260343401),(1140,97318120980524),(1149,1783461189653897245),(1156,172883050740097145406961799039123047350306),(1157,468429892825489444),(1158,3837377678728411848740),(1160,954875284611965069),(1164,13422633001),(1170,1967626492090138448963675242070040),(1175,1842025578270933025),(1177,8191327264457341788313),(1180,292768063659778077),(1181,292768063391244305),(1183,3800484190580187258921),(1188,8449599696438547857609),(1189,490950639540076588),(1190,117657945514073),(1191,17614238570641016491630231957488771088),(1192,3468384250457521315862),(1193,3579064714899979952159),(1194,3579060208551909056537),(1195,4058752127206357917737),(1196,1765446791144415257),(1197,1040432131049070728),(1198,815244452360896658),(1199,99517145063570),(1200,123706736386205),(1201,97311141642300),(1202,3911115109376611991556),(1203,310367928393794444929359174548215082328088),(1204,4026982453),(1205,32989308690468),(1206,1697253593662491852804),(1207,9445795941156773986449),(1208,3984965149814423920681),(1209,486445391383207977),(1210,9224480056518695936147),(1211,436884901942714397),(1212,436884902144081945),(1213,584378427639960483573290868876),(1214,4027015221),(1215,454896551270432809),(1216,1099005318040756393),(1217,1044961022799421613),(1218,108307801612370),(1219,463904850171019305),(1220,8560320675132556468360),(1221,126456052408487),(1222,454892702778368029),(1223,9224277363195825594521),(1224,270245118056177705),(1225,99516675145756),(1226,531457195314036758),(1227,4058752127205888016406),(1228,1126003273486295197),(1229,21762362033678585266511876),(1230,617041529609068566),(1231,4706053881015717925476176705003602),(1232,71939646596774211337511113),(1233,9076798002144061595846),(1234,117661167190105),(1235,35667370430758769427669033),(1236,9076798002144061595798),(1237,38552297673995191534375228919312760950),(1238,292766964349378585),(1239,4685909894469522219040),(1240,100065961246871),(1241,3579091737048842248221),(1242,9076770979996407218326),(1243,3911115109377417396240),(1244,4686022498754260066359),(1245,1004422574141300882),(1246,9445804950007913652393),(1247,8449514108801221181593),(1248,16443154516),(1249,9445804952208547520681),(1250,53332018757661),(1251,117108861247620),(1252,56631627382820),(1253,8302007721203017785480),(1254,69218419556783805007446152),(1255,7121258459103539544200),(1256,77379812740001846319915153),(1257,47834460618777),(1258,5839167556),(1259,1031449123533037700),(1260,38053715446451370972888648343258079364),(1261,102258675392541),(1262,1098981675319500963),(1263,106114751733918),(1264,8560158545546373832840),(1265,100616656674966),(1266,100617059377302),(1267,571992890495377446),(1268,34088551882790),(1269,1153061709118447702),(1270,3691421732),(1271,8560050448707338371116),(1272,1107986124989816982),(1273,70124191579785292424700040),(1274,8449626716386239094953),(1275,8560320698775009566884),(1276,8560158544446727987336),(1277,135802304028826),(1278,846779546565034134),(1279,8523368657784919367830),(1280,9408803350727875559575),(1281,10872832005),(1282,17114259606),(1283,1044934630963486856),(1284,9003074085041173471428),(1285,1044962120432017571),(1286,125905692598408),(1287,98967589756989),(1288,824251651145777296),(1289,1044931881915932808),(1290,6044306632224107511002792215199756),(1291,1022374296796299300),(1292,1126003273486311583),(1293,572024229395619902),(1294,16845856894),(1295,102815948365981),(1296,9445881507353758081174),(1297,1153061709118447831),(1298,8191196629828961018006),(1299,1126002723327942810),(1300,19647000130797662296588317),(1301,4095397884937202024464),(1302,9003074084491283210404),(1303,14429905046),(1304,8707908163813708046537),(1305,1126003273486426285),(1306,218256615301124),(1307,69822948237334),(1308,69825297104947),(1309,4685752250888431747114),(1310,396363501016678453),(1311,3837319124235667931153),(1312,4353854988144777797654),(1313,499958389490360388),(1314,35738288791561),(1315,25993897523213369436422148),(1316,59380540940324),(1317,35738087759908),(1318,8523364151435908800665),(1319,12953460894),(1320,73752592536779443454714057),(1321,1040432130579218568),(1322,1099007517265797316),(1323,11879653534),(1324,90713736257586),(1325,127005875183760),(1326,9076811514592278274246),(1327,1108014716520554694),(1328,8560320698775009304709),(1329,1040457422299799716),(1330,73752924596188818204934349),(1331,604184563086857917589934506130),(1332,38083487868852574695440400),(1333,1098984424501321892),(1334,1031430430090764452),(1335,1153027618821578897),(1336,131403183644834),(1337,3800358072196287201288),(1338,3800484172986323378212),(1339,120409476784285),(1340,1040457422434017446),(1341,4949482416688578056022602984767652),(1342,1126002722790940804),(1343,32439150157865),(1344,554002134774620196),(1345,73753035317191153861034117),(1346,40134926082070),(1347,128655344099495),(1348,9261256435132012273865),(1349,531457195314110505),(1350,71334187369106840803901597),(1351,292768064599334953),(1352,3837138964855463813125),(1353,65965414036981566971374739240761049092),(1354,135252212523171),(1355,9445795929614049476777),(1356,486445941138989091),(1357,74357424408490929508909206),(1358,73753182900152593737392292),(1359,12282175574),(1360,9261328500421825994916),(1361,396356902134743065),(1362,382846103252631577),(1363,3579051196402905620505),(1364,454914145805574217),(1365,125358687559753),(1366,8227684756621756071968),(1367,454916894853079113),(1368,3837377679278167588900),(1369,454916894383218717),(1370,436895897461399574),(1371,752158315597078564),(1372,486445941273698372),(1373,292768064666312729),(1374,292768064599203865),(1375,118209782268051),(1376,7711207445555250233352),(1377,16510279703),(1378,1099008066954502308),(1379,125906699329705),(1380,50583441170517),(1381,436884902009765917),(1382,2988714853098133372944),(1383,106114550341785),(1384,292766964148150304),(1385,531485236082286662),(1386,436889298781052953),(1387,125907034874029),(1388,1153051260939010159),(1389,3579082729849251667993),(1390,106114751766686),(1391,135252212441241),(1392,391847256133091353),(1393,8707894651364685750405),(1394,35667149065323534627446819),(1395,1103485275349557411),(1396,414379549934395428),(1397,486445391383535689),(1398,55529028624425),(1399,16624427273292065200537604),(1400,67626139844693),(1401,3800475185030400983044),(1402,1098981125563646109),(1403,1112491924445757597),(1404,29319919509874975954878481),(1405,55531176370249),(1406,16845824166),(1407,83019033739289),(1408,129205234262170),(1409,292766965087789088),(1410,31435650374687562276347921),(1411,9113790571682373214404),(1412,30240126844950),(1413,4362559541),(1414,1098981675319500828),(1415,414379549934452789),(1416,1148544913740734662),(1417,396347005456244744),(1418,9039976579837957054662),(1419,8560194570494699421849),(1420,396364599655604232),(1421,4353877509441516658758),(1422,213857293451268),(1423,4353868500592994476102),(1424,1040434329870999715),(1425,56826413396899792099238028),(1426,46731391868936),(1427,9224471039423098273975),(1428,54429986775078),(1429,140750441750688),(1430,140203236565190),(1431,4353827965997123420182),(1432,7416383839136856023180),(1433,32989040255012),(1434,270246217769132073),(1435,8560284664479895593158),(1436,9076793500193768792262),(1437,1076430138118160446),(1438,131407546130650),(1439,8560320691627646886052),(1440,135252212572329),(1441,1107986124989735056),(1442,4685771473528018494301199630057527),(1443,9224480056518897189027),(1444,8560262142083443769353),(1445,454896551404675113),(1446,9445881512850846253229),(1447,1153027620096835617),(1448,1053968221517553861),(1449,1153052360249286801),(1450,14362787959),(1451,4353854987594887520281),(1452,463904850171043881),(1453,574455260362381546575653953589),(1454,11073413173),(1455,125348016988201),(1456,38083524784860919274651664),(1457,240180014621494573192085487634),(1458,83018027180057),(1459,292183169190877664491053064261),(1460,38387305910397901178519568),(1461,1044961020786090148),(1462,129205234262189),(1463,129205167038621),(1464,8191327264457341984921),(1465,414377898519330841),(1466,118209782333584),(1467,117657945448533),(1469,130307900014779),(1470,1126003273486409891),(1471,11879686302),(1472,468429891147571241),(1473,486445941139071012),(1474,1031417784297619619),(1475,486444290798067748),(1476,1148555360443678815),(1477,8671001142324062691491),(1478,3837386668332527419400),(1479,1416257950665893943867420244810596830855634983),(1480,7121204412059384684677),(1481,1112518865702125732),(1482,4353823444802960932889),(1483,25993159635432724009992196),(1484,6174728277),(1485,1837536273838547003),(1486,8781695141208057897161),(1487,31435318297265438485454873),(1488,4353927054535982620710),(1489,9224480051571094888658),(1490,8191327264458147430550),(1491,109961364119641),(1492,8302025745498272915603),(1493,134702792401050),(1494,981896881570799789),(1495,69822948237350),(1496,842273747243442339),(1497,869298093786734752),(1498,192967377928208),(1499,9408852908468805566609),(1500,140203706245335),(1501,531454995149824019),(1502,604184865318429938479321612420),(1503,3763523139640452431888),(1504,3837170490052855488520),(1505,17281079589159103469449283220818427908),(1506,414379549934559237),(1507,16624242828369326241873924),(1508,146090526637718666236546646020),(1509,633902378359595103555808583705),(1510,3136275280045185146885),(1511,982955825293259964260374749202),(1512,3837377657284981891077),(1513,414379549934264325),(1514,8560190063046580011160),(1515,1098981675319533731),(1516,4095654622002202001424),(1517,3246847655897093898265),(1518,50583441154067),(1519,382836206641291283),(1520,3837107435809445978117),(1521,3800295016303744548899),(1522,217894071341531750593244372996),(1523,436897544044421128),(1524,436897545118228497),(1525,38387305919409498479771664),(1526,136127570000470023078824874437287006568452),(1527,16443170966),(1528,3726638666390681493540),(1529,4353895527687310065702),(1530,463926291654434857),(1531,3763460089245669244944),(1532,38387305919409498815537198),(1533,1837526928593756245),(1534,463926292661215268),(1535,887266307975430180),(1536,572010484828954679),(1537,436897548071485469),(1538,436895898602283033),(1539,31435318265738591692202009),(1540,117658348617879),(1541,83019033681928),(1542,609121811521973575024938000392),(1543,257520848090868980952139612177),(1544,3911115112128210075664),(1545,486445391383273513),(1546,1783495275789672464),(1547,18135842869792923824930825),(1548,32988905971753),(1549,40878466961410817424006821977403351122),(1550,436896998315237401),(1551,292766963879583761),(1552,135252211458071),(1553,36874451373274903599095827),(1554,571992890763616281),(1555,75322452344857),(1556,40878588658345829868817308748528033828),(1557,9003074084491283243209),(1558,4686022498755132506159),(1559,53332421574741),(1560,2576118579079145463128063090114576),(1561,954862087989035154),(1562,292768063659704337),(1563,125909316288644),(1564,831925026319285443900576366608),(1565,31435797993673398038110247),(1566,6936818045462571679897),(1567,16443154532),(1568,572022030372134943),(1569,572024230804463647),(1570,14647169704821623529523),(1571,25692736069540179337207812),(1572,103915996004396),(1573,14905257468874591666192),(1574,52232909946965),(1575,427890347474149401),(1576,292768063391211537),(1577,14462679751585358856222),(1578,292766965087723561),(1579,292766965087592473),(1580,4686022466316049661978),(1581,409875950307074077),(1582,3247009808025278226461),(1583,1785062510947989906970636508667913),(1584,4686022498755333808183),(1585,463906499706937385),(1586,162180246945796),(1587,5638727773255976118991888419274760),(1588,237713202778018648455519633424),(1589,17248010336),(1590,48384216547405),(1591,3837377679278167367685),(1592,15503646883),(1593,1071984270166646947),(1594,1071983718397567139),(1595,11145265866102550199589576959313884792795395473424),(1596,53836208575439373411277148594419032068),(1597,166077403320514069659184104464944715677700),(1598,571992890830872617),(1599,172883715516334503724400243934403955490832),(1600,102816485318813),(1601,3579082731499056005151),(1602,4353900032386247475235),(1603,10404346509174138716187),(1604,3837251552646923583513),(1605,3711995429905346278447517048234022),(1606,837739354041720873),(1607,468400752277372933),(1608,32040076422540174180368412),(1609,2109588495269298967992738181750792),(1610,584378428746742609997659922589),(1611,3726688208735562776580),(1612,396352504088174609),(1613,5571448183400665096262),(1614,609121813219146096746908983337),(1615,396351403972616217),(1616,12080128059),(1617,453124442127117465630800420927),(1618,12148031645),(1619,1153061708850094302),(1620,1765480877145907216),(1621,292185285143085369019565654038),(1622,1153027620096704561),(1623,9445746397716005068960),(1624,51682885672982),(1625,382846103252623385),(1626,396339309143334929),(1627,3837125451857222836232),(1628,531457195313979417),(1629,486447590608248900),(1630,48518931464351934650942240337627774980),(1631,499956736397221924),(1632,4501537032622934736915),(1633,4501537032622934810643),(1634,71334740861516989100040349),(1635,17249067072),(1636,436899747295649815),(1637,481942341511651369),(1638,94569274810417),(1639,48384216432659),(1640,125906229436460),(1641,4501284810151336271898),(1642,4095645585116200509448),(1643,436897544312922134),(1644,127008962420909),(1645,4501537039771236974642),(1646,50583374045209),(1647,125906229436562),(1648,3136275291040301424665),(1649,1044961019779457187),(1650,32644834507276465109377092),(1651,1044961020786155693),(1652,69521536635569527590297736),(1653,1153027619627049120),(1654,1115653860228999157785186401443844),(1655,255037713018363356992864854041),(1656,572024230268117079),(1657,9445602257236007321757),(1658,1153027619090071709),(1659,572024229194113079),(1660,3837386668332997222408),(1661,21103644608691702721597055422102224912),(1662,391847256132993049),(1663,216057726263300),(1664,26295833830209098598187012),(1665,119687567279481713177509904),(1666,1058448727910678691),(1667,3911101602428839280644),(1668,4685968438514153873433),(1669,3959857181),(1670,396339309344661509),(1671,8560302670631463493768),(1672,4990007617582793082266803685818393),(1673,4381515518200931344485162485579785),(1674,179777265418316),(1675,968374537346687129),(1676,16510279719),(1677,15287663570654990599896766018247327748),(1678,1098981125563719849),(1679,128654404575399),(1680,16845996219),(1681,35737684967453),(1682,55528894382085),(1683,8707854107422362206348),(1684,3173164278886158188548),(1685,257522661147534504764931063812),(1686,572010483352567839),(1687,436884902009823263),(1688,75565907375628004613144722),(1689,1040457421293019305),(1690,38387490386846387553165344),(1691,8301998696408556560456),(1692,4685909894469522219088),(1693,35667370430758769427931209),(1694,4949492321115697447297210518143141),(1695,25087498400989216531152900),(1696,3579091736497542848537),(1697,572022031244836955),(1698,33249297426088779860983830),(1699,418473909750900948708884742169),(1700,10256772556582583205911),(1701,4686026979260921790480),(1702,9003002018649968648388),(1703,14610393299268795703325),(1704,534838459649448147600464486438),(1705,4353854988144777797702),(1706,314472436832363470286454505500),(1707,1004356049123803168),(1708,3837161484503136673800),(1709,292768064196550681),(1710,127005875265686),(1711,8560113505701406736547),(1712,557138306424949844814251344008),(1713,972865490711134341),(1714,3984965149811873849380),(1715,257520848090868979302872154129),(1716,2213848004916177666052),(1717,1148518521636069520),(1718,436884902009708561),(1719,262472608100382515613655293997),(1720,477901681171504598113200046167),(1721,1031449121452834983),(1722,4353827965996116631574),(1723,3800421132487614578713),(1724,129205166456876),(1725,16624242828372074685399044),(1726,35667112131297494144983062),(1727,270245118056128547),(1728,436884902143959069),(1729,436900846807162889),(1730,1148555359906701527),(1731,88516591820822),(1732,69823915659915026832359586),(1733,106114550341789),(1734,7564011842069960360093),(1735,1108014716520554662),(1736,1044941227764793508),(1737,129208120172745),(1738,14647169687227289714692),(1739,3837377668281373466660),(1740,15503646886),(1741,15503646889),(1742,4353900032388126613551),(1743,454910296508039221),(1744,486445941139087401),(1745,7969817686545936883848),(1746,311979932621640293555389054985),(1747,436895897126084637),(1748,436895897461628957),(1749,125357748199465),(1750,25390246441303525124358148),(1751,468429892288585764),(1752,968391031162069145),(1753,544517586435451098012144985773925164531730),(1754,4685909893919765954589),(1755,454893802491322397),(1756,3984965149813753159748),(1757,55528894308371),(1758,8670816488142069334179),(1759,36874525160251198638628890),(1760,125906699329699),(1761,999917328065290387),(1762,436889298781077529),(1763,38387453524891685003911241),(1764,125905424130194),(1765,105557210341405),(1766,1044928033423917201),(1767,1108014716453175462),(1768,1153061708849987803),(1769,1153061708850012379),(1770,14646953510047129419780),(1771,436889300391763993),(1772,905319193955827870),(1773,8560194570494699405465),(1774,1107986125325230224),(1775,4686022498754461417503),(1776,117110136389764),(1777,2048733841538707838398477398835209),(1778,1747441190741540880),(1779,8560320671284265549957),(1780,1031434827398979717),(1781,572024229798092847),(1782,4686004479955556556838),(1783,98967589724219),(1784,66497856833787026402918545),(1785,8449545644995675234437),(1786,16510279827),(1787,8560081978854747472005),(1788,1153061708850118843),(1789,116561924391109),(1790,756640475553046560),(1791,32040260867454665727688722),(1792,31435650374687562141933576),(1793,463926292795432998),(1794,3579091737048036646929),(1795,3579082729848782200849),(1796,140200014897321),(1797,36876296268389996135145517),(1798,9076870068535265927331),(1799,8560158537849054044293),(1800,70125076996477583451422852),(1801,70125077104573321095487640),(1802,117108861280388),(1803,14295515293),(1804,100616455282840),(1805,8560194579840548241553),(1806,9113754549483296104617),(1807,3800421132487614603289),(1808,436896996301971481),(1809,490950639540117548),(1810,74659729681894429093560452),(1811,32040113307019470459617296),(1812,126455314186407),(1813,129208119943341),(1814,463901001746030614),(1815,4686004453566807679023),(1816,15906676954),(1817,1787958191875989522),(1818,3246955742287815188502),(1819,25993897577256564964868112),(1820,1053954475608727709),(1821,120409141239965),(1822,9003069581441411858596),(1823,3246811622151467221009),(1824,3579064689608527888401),(1825,572024230804963375),(1826,463904850170945558),(1827,55529364168749),(1828,486445941139349577),(1829,59380406591561),(1830,8043627189635944628364),(1831,1153052362061488304),(1832,486445941139087396),(1833,71335072952453208495915140),(1834,14610109570293113913372),(1835,69219046800125506727731340),(1836,465518653890705165458709717090),(1837,33551602663467881345884206),(1838,1724210330679367463498384385695748),(1839,1031430429688012966),(1840,90716957892709),(1841,572013781484757033),(1842,1067481769849749549),(1843,9076798001594171441305),(1844,9445881521097653280912),(1845,1787962040971984900),(1846,14295441436),(1847,14429905049),(1848,3837386664484639416328),(1849,14429905062),(1850,1107986124788408467),(1851,5571448186699267104838),(1852,8781713156152967176329),(1853,100067035119783),(1854,3726467505962992566307),(1855,3726638666391285768221),(1856,117112149655684),(1857,4340854125160834533993302421209153),(1858,869298093987963033),(1859,2393460521748304015173008079585284),(1860,35667112131297494145056841),(1861,3246955758782972633110),(1862,179772432990212),(1863,396352503282868246),(1864,15089724916209562255388),(1865,8560226109437932273733),(1866,15906676780),(1867,8523409190730717511876),(1868,9003056068993060470917),(1869,117108861247634),(1870,1031445275377049801),(1871,9076897086833958805714),(1872,1044950023857815697),(1873,9003002018649834406021),(1874,105563585749045),(1875,105564659490869),(1876,1040457422299799725),(1877,5354813653491273922465216791248900),(1878,7099155351487940967603626408411166),(1879,140204578652364),(1880,454910297112125465),(1881,9408947490659057287334),(1882,819750800968704165),(1883,837725060390625321),(1884,19042795506936974946729988),(1885,3246910701343672049672),(1886,117110136389778),(1887,140203772854416),(1888,572010484829167686),(1889,14295670946),(1890,9408938480159858057399),(1891,127005875363990),(1892,4686004453566807531547),(1893,14295441460),(1894,10872922265),(1895,314473646569893875051563532364),(1896,572010485164728352),(1897,102266661511229),(1898,130299040931876),(1899,35666780062882019517390879),(1900,1947272272896231480638395224653848),(1901,12482781237),(1902,160631722375312454514075570146427657330717),(1903,119688341907599528437202960),(1904,436884901003075613),(1905,454896551404675117),(1906,7969961801734012739720),(1907,4686004453566807547935),(1908,4501537032622733189139),(1909,102815948316825),(1910,117656267792479),(1911,499958389490360356),(1912,959367337286508694),(1913,99516675203218),(1914,12148031641),(1915,172883715516371644342692574816658753028120),(1916,972888033719558289),(1917,572010484829167638),(1918,619044377066945490596765434006),(1919,292768064196681769),(1920,75566940370778135083638934),(1921,1040456320640295058),(1922,1031434828808208530),(1923,38387933068170108386656272),(1924,5571448186699267104853),(1925,53332153114653),(1926,75566940559929869457612968),(1927,2576158203134741682473742811512848),(1928,215511124738119),(1929,102814874542124),(1930,257520848090868980952139595793),(1931,16577388630),(1932,12147957788),(1933,815235651703857237),(1934,824258247879565397),(1935,574457377200226675854711980057),(1936,12147957844),(1937,102263104741439),(1938,109958075703367),(1939,1026922980896677941),(1940,4021827107815978278944),(1941,292758717542432797),(1942,32946327961800136819097604),(1943,35737685041193),(1944,8449581680390435315910),(1945,571992890361061405),(1946,103916399665196),(1947,3579091736499086434333),(1948,1107986124519972996),(1949,10847144907794660253733),(1950,10537345076),(1951,55312710142893124768948297),(1952,604183958513321706072055292057),(1953,10268082204),(1954,180755869978493892209957478404),(1955,125909316837529),(1956,29319845709392280750858244),(1957,572022030372397118),(1958,1783486482649661516),(1959,35667370430758769427734575),(1960,1769984480800096332),(1961,240188176162224694735036194841),(1962,905324141758152862),(1963,2576103732865691508687271683653656),(1964,8302030231502895423635),(1965,1787966988774432805),(1966,3837251556495415623705),(1967,68010194767487721274556556),(1968,12148031516),(1969,8781695141208057897032),(1970,3800484178484351311913),(1971,74355689810968881773355016),(1972,21103969179240050875516140370232836120),(1973,842272647731716124),(1974,102816485318684),(1975,2150170653194045607514320832503824),(1976,14499672300780288917508),(1977,218257689116725),(1978,292766964349378577),(1979,968374536876777616),(1980,1159776238856907082423080977553989075227320324),(1981,11074289810),(1982,9002979485256521261225),(1983,100615448084504),(1985,6936818045462571753625),(1986,900776557101621284)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2481078,get4 s2481078 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2481078 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x352c49a85d71731 0x3cac20581bd1cde 0x24141f488ed1272 0x259c63e815f0f6e) (w 0x3e0c476415f9e32 0xf1c1e683d9120a 0x3a0a0afc15f1e32 0x239c3c88d171556)) (q (w 0x31c61b8f408587 0x345c06b848313b2 0x1494161878b11ce 0xb0e3438791016a) (w 0xede35686a71235 0x57e462815f0585 0x88c19d8d190531 0x40c13f8ef28587))) (q (q (w 0x25143d683a1073e 0x3d124b3c8c50f5b 0x1f2c41f49d9806e 0x30c23e5c4750046) (w 0x1f44346483f8812 0x3f600380fc9557 0x343a512c1071449 0x2de6363804b08ce)) (q (w 0x1547378d9b19d1 0xbc0074c318b32 0x2b1433d8a0b005f 0x3dd2674c65f0d76) (w 0x9ec1ce4d178682 0x3d160eb8da29d07 0x3d1e3658f4713ed 0x125271ec6611c79)))) (q (q (q (w 0x1c346624f7588a2 0x3a8c70a4cc589ee 0x3a8e7518de09c2b 0x23b26bacd7515c1) (w 0x1e7442a4f81849e 0x35d607b8d7490ab 0x2d427c1c6590d19 0x1f143c34f878f8a)) (q (w 0x3e2e384867a9f13 0x3e3640a887909e1 0x3d7e164807b1ebd 0x2bd63c5824b15e9) (w 0x2b827c7c7090d09 0x2cc08f4f9186de 0x29c01080569f27 0x3e5623184a70942))) (q (q (w 0x37962608de50c65 0x14f422ec45d0975 0x35062fd8d409f2f 0x3b0a572c47715c9) (w 0x1b2c12586810cc6 0x26ba7ccc4630f12 0x1304277456b8ad6 0x99457749af8c66)) (q (w 0x99e1ca839704ce 0x3e6e4a28d9b11cd 0x24040afc15f12cd 0x3e76203892b12cf) (w 0x1acc48e8d9b11bd 0x3b3a46fc6a70d6a 0x251248ec88718a6 0x39bc6cd89350f96))))) (q (q (q (q (w 0x23e404888e70af2 0x231448288df123e 0xe12629cf9d0802 0x2aac79f4f9f844e) (w 0x24a42b6865308ea 0x23847378d9b1246 0x245447a88df1f3e 0x3e743c88c53117e)) (q (w 0x3a9246fc4071202 0x231447c89299dd6 0x3e7446f8ed3141e 0x281a46fc9410842) (w 0x1ad40484a0780aa 0x23e44828c3111ce 0x2aae20389010802 0x23d46188f9f11c1))) (q (q (w 0x23142038aab11fa 0x283a46fcf9d11be 0x237c76988f91252 0x250421088c51f3a) (w 0x4ac05a88be91bf 0x23f63c887c90842 0x366c4a248df91be 0x2aae0af88f89253)) (q (w 0x247c7998c3111cd 0x250455583d71b3e 0x2312629c8c511fa 0x23e46298fa19e32) (w 0x3e9678988d89f47 0x158c3e54fa79dfe 0x366c49a891f128a 0x1f2e4738e6f1862)))) (q (q (q (w 0x1f2c7d4c6a71251 0x23f47d18fa711ce 0x1f2e62988c511be 0x24143db8ef70fa9) (w 0x1f2c7a183c9085a 0x237c47e86290842 0x250462988c50f22 0x2bac1748bfc8f97)) (q (w 0x3bde366875898a7 0x10b421981610a61 0xa542618b869f47 0x11ec24984951f1a) (w 0x353c0d6886715f6 0x15e449d86b5085e 0x24041248339089a 0x2e626a7c791085a))) (q (q (w 0x3eb649a8fab8b92 0x1c727d7c1790c8e 0x17cc3eb87d90f66 0x166427e88ad1f5e) (w 0x6a40d6891f0102 0x18a463e842f1a9e 0x240412489451276 0x2e3c1c94d4f8f22)) (q (w 0x201c0ca8605072e 0x1f5c521871d115e 0x18163c886b50faa 0x1da43b28c3b0729) (w 0x11347d183390c0a 0x1e4435a893b0af2 0x1ffc22a8a428c0b 0x22b407c8a990e3a)))))) (q (q (q (q (q (w 0x1d540408b2f0dee 0x219c199833908f2 0x181c62e8edf0866 0x17cc4d089350a12) (w 0x24ec3ea87d70e26 0x2514302891f0d82 0x2422457c7910d6a 0x7d414589351dba)) (q (w 0x3ac12c825b0866 0x1ecc1cb839518ba 0x1b0445787690ece 0x1ad44a28605123e) (w 0x137c18841f58f22 0x235c25d889d16fe 0x183c30b87851d2e 0x1eac0bc8b4508fa))) (q (q (w 0x1b040fa8563126a 0x181448f859909fa 0xf1c1e689051af2 0x23b412489451a9e) (w 0x1e4414489391202 0x10bc7738ed882f3 0x3ada0fac79118fa 0x5e446c8f3d1f4e)) (q (w 0x24020bcc8c511fa 0x284c4ae428b8f96 0x1b3402a82b1018e 0xccc629891f1a6e) (w 0x142467f87708c0b 0x1954521860908aa 0x1f5c302871d0962 0x19c2302c6290f22)))) (q (q (q (w 0x1d946a584530df6 0x182430287d48c13 0x20440b8895115a 0x23e419b81ad1036) (w 0x10c44b4842d085e 0xd0a302c79107b2 0x10bc0de81ad1c5e 0x3a457c791085a)) (q (w 0x35c0638d1d15ce 0x24ee1eb88f89213 0xf1c1e689051212 0x239c30288ed115e) (w 0x22be4ea89348c0b 0x272c687847d088e 0x251448f859900aa 0x1a9435386b311ce))) (q (q (w 0x25a479e46058c0a 0x34c507490991b2 0x3b4a4aec8d905be 0x257447680d31dd6) (w 0x23f4302890911b2 0x237c3e58179118a 0x3b9c41d41798516 0x2502145c791085e)) (q (w 0x281a0bcc92b02f2 0x117c7c746058d9a 0x20ee11583848f97 0x247c4a285631945) (w 0x39bc6188d9b126a 0x23f420387911202 0x40c6b048df918a 0x262452b800f0566))))) (q (q (q (q (w 0x16645bc80551e8a 0x92c15849098d92 0x7344468c428563 0x7363c8842f0c52) (w 0x23ec5558f731479 0x10bc19f8337039a 0x242448f8579085a 0x237c462817911fa)) (q (w 0xccc12582b4839b 0xa2c4b48fa311f2 0x343c22388df0c52 0x23f40bc86c900aa) (w 0x1b245ad428b918a 0x1540e6890102f2 0xac447c48fb918a 0xa2c2b1893511f6))) (q (q (w 0x2404462817911fa 0x31c61b428b839a 0x23e43c58f4101ae 0x734480828b12d2) (w 0x279a0e6c8c502f2 0x273448088f904b2 0xd5c02a89090c0a 0x2dac2238a3c8517)) (q (w 0x247c2bc86c9048e 0xac41f488f88563 0x1f546218a2a8563 0x25c15889050f6e) (w 0x23b4145842d085e 0x23f414488df039a 0x7363c888c502f2 0x10b47ce8c1911f1)))) (q (q (q (w 0xa2e0e688e70676 0x23642008eeb1209 0x296441b42b1918a 0x1edc0af890511f2) (w 0x3da44808a390f62 0x236415881f51eae 0x239c3c888fd0c52 0x23b40bc8e95039a)) (q (w 0x9244b3415f8516 0x7d63c88cd9128a 0x7d447c8f3302bd 0x734473828b11da) (w 0x34f433e415f82f2 0x7d626f8910839b 0x91c1ab831116d6 0x239c50786c90e16))) (q (q (w 0xf1c5864249878e 0x31a2145c8e70f16 0x1f5c4a28c4f1bd6 0x2d431484010f6e) (w 0x2a92158c7910afa 0x1b1c02f89030352 0x32943318ce30762 0x326415888cd01ba)) (q (w 0x45c3858cd904a2 0xf2c3c5857d0a4a 0x137e46c8f6b04a3 0x23b241bc4251549) (w 0x17c469044df89be 0x7f47b048cd8f02 0x38ec71848df8d8e 0x31a246fc8d911be))))))) (q (q (q (q (q (q (w 0x22343ea87d7063e 0xa7421981b10386 0x247c35c803f106e 0x94426f833b11be) (w 0xf1c2be80b50c52 0xfa447642518f22 0x9441e683d9120a 0x236457a88e684a3)) (q (w 0xf2c6718f6089bf 0x20dc36488e6906f 0x347447644df89be 0xf341ec890511ce) (w 0x9463c5825109be 0x348444b81e31be1 0x52c2968447198a 0xe0400785c90ede))) (q (q (w 0x15f4108825315d2 0x2ea226fca1f078e 0x3c0df89350b92 0x119c22f89d50a62) (w 0x287c3638b6b088e 0x1f5c66a8c68912f 0x2440d884290faa 0x247c35c803f154a)) (q (w 0x326444684df112e 0x2d431488d911f2 0x283c76987910afa 0x38ec0df442984a2) (w 0x2dac233845f001e 0x6fe4658a1f0d8e 0x91c0df88971d49 0x24ec214824911ce)))) (q (q (q (w 0x10841288ed3141e 0x1e442be80b50a4a 0x1b4c64841bf878e 0x39443ea87d70a4e) (w 0x2445c0888d15d2 0x250447c86b5044e 0x1e442be80b50c52 0x2eb2048ced3037e)) (q (w 0x3d6471d83bd1ebe 0xd5c122800f0296 0x38ec44e4245943e 0x239c47c8ea5048a) (w 0x1e4405a8421141e 0x24ec7698091078e 0x2472122cf6b0123 0x19543298c970176))) (q (q (w 0x2ee774876d0ed6 0x2362128cc4f1455 0x1dd41c44245848a 0xf1c1de83c1040e) (w 0x2472214c0911ec2 0xc7c38c839301ee 0x31a226fc7d50e36 0x1434774415d82ba)) (q (w 0x20fc3ff811f0ca6 0x305420387910afa 0x1dc428589b68a4f 0x195c54c82010df6) (w 0x102421286090a4e 0xa646658c6f0816 0x1ad4111829f0072 0x182619d87910afa))))) (q (q (q (q (w 0x35543ea8cbf18d1 0x1824219888d0362 0xcec111829f0072 0x15f405a86290d6a) (w 0x9c470c46098f22 0x247c37d8e4a8e33 0x2bc634805309be 0x18a4446808b0a06)) (q (w 0x137e3c8857d189a 0xc4c63481c31869 0x33dc62784df0112 0x223438c8901080e) (w 0x295c7b0816d02e6 0x2504476860911ce 0x18a408b8429028e 0x2440df857d016a))) (q (q (w 0x91646c82450f22 0xaac15686cd00b1 0x83a189c00b04e2 0x14c057442984de) (w 0x18267b0809089bf 0x12ec167817d061d 0x8f42ef85e7113a 0xb1c0bd830682fb)) (q (w 0x17c0e9896116fe 0x239c304823d02fa 0xf1c05a8525022e 0x1e4412283cb0122) (w 0x2ebc18f815c82f7 0x1c462783131202 0x36f425d85df0302 0x2d431481171ec2)))) (q (q (q (w 0x15f420087d70faa 0x36341ab89050f6e 0x1e44048817b0486 0x57612283cb078e) (w 0x25847b0826f1a8d 0x5ec121815d0352 0x10041e58091016a 0x1e442be8245120a)) (q (w 0x24046cd82b082bb 0xeec044836f0116 0x5cc18382b7058e 0x36f425d8149026e) (w 0x241420087b71ec2 0x5ec6c683570122 0x57412283cb078e 0x114c45187008293))) (q (q (w 0x2e0c3688675100a 0x5dc25d876d06ea 0x53405882df0bce 0x13dc5ff84e282ef) (w 0xb2c1dd84bb0eda 0x5bc4b0830d056e 0x1ad4637817700be 0x514473889d16fe)) (q (w 0x8441278243029a 0x1edc0ae81370292 0xf2c4a089050802 0x15f405a8525022e) (w 0x2440df83c70f22 0x26aa0a2c8d9048a 0x3de436089350b1a 0xb341d28259050a)))))) (q (q (q (q (q (w 0x3c1c3c087830592 0x289c4fd83bd1202 0x101c20584090846 0x3a3c07583c7016a) (w 0xf3448283d911da 0x32640dc8d0d0122 0x247c0df89410d6a 0x1e442be88e719c2)) (q (w 0x3bbc7b74149828a 0x114c64c87d50fae 0x1e442be86b51562 0x1ed44a58672829b) (w 0x114c0a687650f66 0x10cc14a83391562 0x15f40dc812507b2 0x6fc0a289410d6a))) (q (q (w 0x2dfc0a984ba829b 0x576013831108c2 0x114c3ff8c470175 0x22746dc8a990b4a) (w 0x337471b40bb8dee 0x2ec0ae85c917ba 0x4dc5b680bf01ce 0x102460a81491e0e)) (q (w 0x13f40a684070816 0x343464c86b5123e 0x149408b88e719c2 0x56c1e380b50c52) (w 0x1e442be81b91d1e 0x6fc4a083cd120a 0x2ee0a283d911da 0x101c4808bef1a39)))) (q (q (q (w 0x1f5412887d68293 0x115433b415d8f22 0x14b463687f9089a 0x5743b387b30f6a) (w 0xa240a48433148a 0x3ac0dc81250122 0xf34482857d1d1e 0xf6447681bf1282)) (q (w 0x9744104091828a 0x3c1c12c8527074a 0x102421182991202 0x53410884070816) (w 0x2ec6868c990d6a 0x6fc4a0809111ce 0x51474780eb0372 0x223463f40918afa))) (q (q (w 0x314c6f140bb8f22 0xaf451d41458126 0x2cc0a1414986ea 0x346c03485cf02c6) (w 0x2054408881b105a 0x31b4643816680d3 0x343403441438bae 0x20b40a18e8f15a2)) (q (w 0x10d409280931036 0x6e4217840b0812 0x1162034c57d0122 0x274c6458017028a) (w 0xe744a2893504b2 0x239c1a18d9b145e 0x218c416814300d2 0x24c4808c151036))))) (q (q (q (q (w 0x3ac203840b0812 0x3a3c2178435024a 0x2443c8857d0372 0x50e64b867480d3) (w 0xe9c0348f6d11d9 0x5360488dfc828b 0xbec10986dd0589 0x7fc50a417785fa)) (q (w 0x1ad411182f50532 0x5de0bb86d30dfa 0x6c09089d51c6d 0x5dc03380130002) (w 0x2b943fd40138afa 0x1abc71b8a91150a 0x1c743b5850d0a12 0x1f4c00984af18da))) (q (q (w 0x1e442be888d18d2 0x22b442188851026 0xa444ac88670102 0x24405a862911ce) (w 0x101c1d380690f22 0x109c0e184090816 0x2a52009c145029a 0x24047b0823915ee)) (q (w 0xe9c009806911b2 0x3d6c1c24013880e 0x10d40498b248037 0x7400d8d690522) (w 0x23e41c2837f147a 0x4c034c57d0122 0x2ea009c40b0812 0x18a47b688ed066e)))) (q (q (q (w 0x6c42168097016a 0x15f4009842f0372 0x5720a2c0910f22 0x1a419c8337111a) (w 0x25c0dc81b1028a 0x18a4009842d085e 0x1e442be8091016a 0x2ea034cf230027)) (q (w 0x24143db87d50632 0x25c00980b50c52 0x10bc0d881b9085a 0x2443c8857d00d2) (w 0x1a63f68a228027 0x2bba048c5f3111d 0x1bbc68f40b59cfa 0xbdc00c80668177))) (q (q (w 0x1e2c5de401985f6 0x51657f8a0480cf 0x354a0a6c5c11375 0x43c517415d8f2a) (w 0x5ee52b84de82ef 0x1f943f186191d7d 0x288454d417d8fda 0x6fe30a877b0f06)) (q (w 0x1f9c325872b12c1 0x18540e9c4f70bce 0x65c65841ff8fda 0x62464f423d8326) (w 0x9460cb8ed6848b 0x27aa137c7c11209 0xb3e13782b18fda 0x168c2408aff0aad)))))))) (q (q (q (q (q (q (q (w 0x19f4342878508be 0x92c3648e31158a 0x250425a81170f16 0xa1c78f42f58f4e) (w 0xccc39587270cc6 0x12ec21a8bb90dbe 0x1e2c12586c91c7a 0x71c29282f51282)) (q (w 0x124472442f5927a 0x1be4306863309de 0x26dc1a1889510f2 0x30bc049881b102a) (w 0x71c0098435024a 0x8ce2e8823285ef 0x100c49e82f505ee 0xbd647c8289080a))) (q (q (w 0xe441c682950169 0x49468682b71282 0x23b41df83e9156a 0x10d46b6833b1e6a) (w 0x24f40e3840311ce 0x241448082f511f2 0x2d649a82cf04de 0x71c17acaff145d)) (q (w 0x59a17bc935127a 0xbdc05a42fd8ba6 0x24f205ac57d059e 0xc3e49a82f780d2) (w 0xd0c3648c531281 0x3d5421a82b5123e 0x295c4af808b008e 0x43c7bb8945001e)))) (q (q (q (w 0x366c54a8e090222 0xc4e3d38289145e 0xcec476889d12f5 0x12ec03984350666) (w 0x1f8c042861b0e46 0x11863d38e690fca 0x82c18486df1139 0x1e9c1d28d5d1c52)) (q (w 0x93c06e800f15fe 0xc1c3828a868923 0x1cd45dc43078622 0x36f410484bb0612) (w 0xc1c03b807b001e 0x12be57f83a4860f 0x32c3d3824f060e 0xe9c199833b11da))) (q (q (w 0x239c1fd8901126a 0x7cc2f58846849f 0xfd4127846083e7 0x10d419d88ed03e6) (w 0x108408b831311ce 0x18a448089350a4a 0xffc1fd830f038e 0x23e405a83a707fa)) (q (w 0x11c27d80ae849f 0x3ddc0d48a5700de 0xc4c088810f001e 0x1e9c5178a951c12) (w 0x1c9c57f81be808f 0x1be30a87ed0fce 0x7cc0ad8c951ec1 0xcec476889d00de))))) (q (q (q (q (w 0x108408b84350666 0x239c3df87bd0a4a 0x43e2f3893c80df 0x71c42381bf91b2) (w 0x11c03781a90372 0xffc1fe8525022e 0x24043df87bd0976 0x24d412783a707f6)) (q (w 0x2f8a023c0b511f2 0x14aa037c21304ba 0x15f402340b58a16 0x7ce06e8a7c808f) (w 0x93e1fd826f1795 0x3d82183c5f303a5 0xc1c658430f840e 0xc3c7b08d050976))) (q (q (w 0xfac71d83bf1316 0x241413780f702b6 0x240412787a507f6 0x93c74788d8849f) (w 0x240407b85650fda 0x3dc55a893c849f 0x17a2127c24f1202 0xe94142820b001a)) (q (w 0x167c0bd8cb101d6 0x12ec2f38073176e 0x374c2f987230e4e 0x78c28187e50fc6) (w 0x5f43f680850106 0xc1e3d4853f0a4a 0xc3e2548f251289 0x1fac39d873f0e4e)))) (q (q (q (w 0x17cc23980310fca 0x2b0c6588b2f0246 0xc1c49e859d038e 0x159429f8525022e) (w 0xc4e12787a90f2a 0x1f942f98ac30a91 0xfd63d487ed07d7 0x23641fa8c051279)) (q (w 0x1e542b285090626 0x3c241d04313849e 0x1e543f681d30be6 0x1ef43df84bb0f52) (w 0xfd6561811e83a7 0x15940e9893d038e 0xc4e189824f0f52 0xc4c46c8ac31d1d))) (q (q (w 0xc4e12787a90aca 0x1c4c3938ba11289 0x137e3d48ac288c3 0x17cc5204527849e) (w 0xc3a2f4c7950fca 0x1cfc39384730062 0x1fac59781230e76 0x24f42ce85f3038e)) (q (w 0x149c2f487ed1962 0x149408b83130eea 0x1ea43ca85650a7e 0x11e02388f9049e) (w 0x3d82127c5c900bd 0x2402187c15b041a 0x5c296431387f6 0x141c2f4c1250a4f)))))) (q (q (q (q (q (w 0x7dc3c38bdf0ff6 0xf04538830f026e 0x241440b83bf03e6 0x24041fd8403080a) (w 0x221c23b8f82861f 0x13bc43e887b10ce 0x239c3578183007e 0x18cc2e5830f1efa)) (q (w 0x1e4c04584bd0c62 0x1c8c4a280890976 0x24f42be87270e56 0x187c30d85f31446) (w 0x1e9c3f187130fca 0x109421183c7126a 0x1d9c2f487fa861f 0x1be453886e103ee))) (q (q (w 0x213c32a83e105be 0x22c2e58817136e 0x2245ef84c10c62 0xf0415b832d026e) (w 0x100c2028905077e 0x15f421283c707f6 0x346423044bd8e26 0x1c9c4a287930d4e)) (q (w 0x250425e85e99202 0x17cc30f830f0f16 0x288c3f287e3127a 0x24d43d388f9008e) (w 0x149c577430f82b6 0x2243c3808b0a0e 0x4940fb82d3041a 0xf040a38f61023e)))) (q (q (q (w 0xfec2018905077e 0x12f60ad857d1202 0x3c04106854f0f0d 0x1e9c3f58f61077e) (w 0x2ec257420d82b6 0x1e9c1df81f3041a 0x2dfc0658490841b 0x3df43d387eb0c3e)) (q (w 0x147c3358786895f 0x1c8c41b8491001a 0x12bc393873b0e82 0x56c3d3820d0796) (w 0xf1c25e83c71efa 0x8362be87a7084a 0x1a9c3598f631289 0x8bc33944918d4a))) (q (q (w 0x195437c87fb095f 0x22404589b7102e 0x7dc16682d311da 0x18c42e584911ec2) (w 0x17cc30a893d0982 0x1ddc0ad87a70fd6 0x51c1df878b1282 0x15f41e0813717be)) (q (w 0x133c48f44919202 0x4944e48035128a 0x7dc3fd822f08aa 0x21341f082df14e2) (w 0x2240458815102e 0x2f7c24887df065a 0xf0409b81471362 0x100c2028905077e))))) (q (q (q (q (w 0xf1c08b890107f6 0x1de40ad857d084a 0xc3c106878b1282 0x4de47c8047126a) (w 0x1fac30a82f91279 0xbe609b89350f4e 0xe2c3c585e91281 0x83409b82f907c3)) (q (w 0x1e9c47c8047061e 0x2545da4137926a 0x30bc4d986350c1a 0x23641e682ce841b) (w 0x49217cc047026e 0x4c2018405041a 0x2402106c5d30afa 0xbe449e820d05ea))) (q (q (w 0x11c212813711b2 0x236209bc57d126a 0xf2c106c3cd1102 0xbd63ba87c104de) (w 0x4de47c8047026e 0x240417cc0f7023d 0x3b12248c565061f 0x30406183a50de2)) (q (w 0x1ea41df83c103e6 0x45c183849083e7 0x159417c44bd884a 0xf0406083a085f3) (w 0xe468045279202 0x343435a85230306 0x194c4a28d9b11ce 0xea41fe88b10ee2)))) (q (q (q (w 0x149c0c1c905075a 0x1e2c4a082f91202 0xf1c08b84bd0ee6 0x142429f84250846) (w 0xbe62b28795047a 0x3ac07b8a051201 0x159417c88d91d1e 0x7cc44083ca85f3)) (q (w 0xf1c29281170922 0x301446c853f084a 0x7ce28482f9127a 0x251425487e9123d) (w 0x1fac393873b0e7e 0x17cc23980310fca 0x3dc44789550246 0x167449e85650a12))) (q (q (w 0xea629f8525022e 0x266431183e10fd5 0x24040c187731c76 0x1dcc3c589410752) (w 0x24f460288d903e6 0xf1c3ca823d05f2 0x23e402384250846 0x4dc2b285090a7e)) (q (w 0x11e02388f905ea 0x4de3068c6d1871 0x239c27c83551169 0x1dc62f8e390112) (w 0xb44164814712c2 0xf0453e89ed164a 0xf1c2128ea7077e 0x100c2be842106fe))))))) (q (q (q (q (q (q (w 0x24140238367080a 0x239a0c1c90107f6 0x38e41088c5f1b1a 0xefc16889ed164a) (w 0x71c1bf83c71d4e 0x15f42108183127a 0x24141b384050806 0x60e480804707f6)) (q (w 0xd9c0c18ea506fd 0x60e02384211202 0x9140f9cda51649 0xdfc21a8369062e) (w 0x4c158893d038e 0x8f61c5857d008e 0xac63d4842507e9 0x17642d384df1961))) (q (q (w 0x107c18b8435038e 0x31b400d88591116 0xdfc5878369147a 0x1424128838b0026) (w 0x8f4023857d0046 0x60c2be815b0562 0xda418b81f28037 0x6e4009837f135a)) (q (w 0x15f4011850904a2 0x6c75288d9047a 0x11c21081830716 0x60e4c089448037) (w 0x1f041378ed312f9 0x6e02383790036 0x2dfc27d81711519 0xb240448e3b113a)))) (q (q (q (w 0x11e1e08147077e 0x266a0b8c22d1ac9 0x38da0f9c0930676 0x3a4a11ec11f17d2) (w 0x6c4a342518062 0xb3c49e401b8026 0xac600d842f038e 0x24f2167c01b12f1)) (q (w 0x25e449e42f58fda 0xd5600d842e85f3 0x4fc33785ad0a55 0x201c4148b9b076a) (w 0x3bc18a81c312b2 0xe5465c842f085a 0x1e5c2be801b072e 0x7fc75743a986de))) (q (q (w 0x7fe3d38a231ba6 0xac615883a91201 0xea6657859f0c91 0x6c40e181c718d1) (w 0xe4c217842d062a 0x3dc2b2801b1962 0x5620d8c2b11202 0x56625a85e700e6)) (q (w 0x7fa0e1c2430711 0x6c17c81ff8fda 0x74e0e983068563 0x140c2ef8b4d0975) (w 0x74a0acc15900be 0xac449a857d022e 0x6c0d888d905f2 0x1c2436387508363))))) (q (q (q (q (w 0xac654a8f6083a7 0x240217cc1950c15 0x1b74101430792d2 0xc8a1d6caf30d1e) (w 0x1f0451143e18572 0x6c40dc8354883f 0xd56575891e8363 0x1ea40be44919282)) (q (w 0x12f62808a9682fb 0x24f40d8877500d1 0xb3c49e4069859e 0x1dcc3f687e489bf) (w 0x1524610868e89f3 0x1f8c2f987130ee6 0x13ee3ba87730fca 0xea2291cc3f11f1))) (q (q (w 0x17cc5cc85c91b0e 0x15f4292811716ae 0x2d5448080f70fda 0xea626f8069126a) (w 0x6c2034c0691269 0x194c27d44df8a46 0x1a9c1d487ed0a12 0x137c3ca81b10afa)) (q (w 0x2c4448f44fb80d2 0x1ddc6a98afb08e6 0x1c9c3f085f30f2a 0x25143b987750fda) (w 0x1a42be81b109f6 0x137e167893d09be 0x8c2be877307d5 0x137c3f680690a12)))) (q (q (q (w 0x24f40d887750752 0x16f43134069859e 0xb3e2df86268363 0x1a41d4c013128d) (w 0x14c4128812480d3 0x137e447890087d7 0xf1c1df82070711 0x23e4034815b1ec2)) (q (w 0x1854447893489f7 0x13ec48084f90be6 0x13e430a85268a9f 0xf1c08b854f0716) (w 0x13e627d877300d2 0x247c36287271c19 0xbb45248b87128a 0x3294476894105ca))) (q (q (w 0x10cc27d878b0ee6 0x1a449e81c70036 0x71c2198ccd09f2 0x320427c801b127a) (w 0x11c25d44f991f2 0xf1c5b78e3b14fa 0x1a427c84211d4e 0x6c6288888808f)) (q (w 0x13ee11289ec89f3 0x24d2293c7070d05 0xdbc00d8ae103fe 0x7fe02389051202) (w 0x6c2a7ca450249 0xa241a1459d838e 0xe5418a8cb905be 0x16b63cb890506de)))))) (q (q (q (q (q (w 0x16b44738d0d09f1 0x24f40e384330b3a 0x24043cb836f03fe 0xf2c2be801b120a) (w 0xac20ffc069008e 0x3b4c0ff87a902b6 0x562158c069008e 0x5f404181e306ba)) (q (w 0x45c15888e70fda 0x7fc1e583c70a4a 0x56602380691da6 0x1ea47b08aff13e1) (w 0x225443c813682fb 0x8f440d88150a1a 0x4de2be8c2f1b8a 0x21ec3ff82c111b5))) (q (q (w 0x174431984ef10fa 0x4dc0768cc9189e 0x34346288013031a 0x371400d84330672) (w 0x4e2be81c7023e 0x201c42f8b9b18f1 0x3d46808c6d102a 0x4c284879513a6)) (q (w 0x34346288dc5023e 0x6c2be84330672 0x71c0be88e7038e 0x56c2be8159127a) (w 0x1a476981ff0716 0x24d2009c047120a 0x3a3c3f680f7083e 0x4c48088d90afa)))) (q (q (q (w 0x24f42e98f52808f 0x6e42be8289008e 0x24f2023c01311b2 0x301423089351b0a) (w 0x3a3c69f8bc701ee 0x250435a8c6f196a 0x1e5c02388e707d2 0x23e42be801b1202)) (q (w 0x3a9446c83d911da 0x51400980690842 0x4c2be88d90372 0x24141e688d88037) (w 0x4e03480130036 0xf2c482820d00d1 0x4c3ba87c11da6 0xcdc0f9401380d2))) (q (q (w 0x4e00983a88037 0xc02023c2311b29 0x4e40cc4069845a 0x8ec15640ed8bfa) (w 0x5165a88f8a826f 0x56607585f30a99 0x1b34123846316d5 0x63607b893482fb)) (q (w 0x24aa0f1c7090eb5 0x46c35041f38026 0x136c38f411b885e 0x836263867083ff) (w 0x3aea11ec4cd05f5 0x1ab434842b18312 0x1a82160c79508ea 0x10940e542fb832a))))) (q (q (q (q (w 0x92c36482b48397 0xd760ce81148603 0x13121d4ccdf14c5 0xfec54743cb8446) (w 0x15cc3598ab087d3 0x39dc1d2441f889a 0x1b2414b44618f52 0x151c07d8bf6852f)) (q (w 0x12e438844cd8a92 0x1e9475944db896a 0xecc18d87d489f3 0xb541df431b8826) (w 0x7041ec843485ab 0x8b41e7837c8ae7 0x6443eb459d86d2 0x28ca0c8c415076a))) (q (q (w 0x1ea41cf44158eea 0x16fe2fd854c8b5b 0xf022ecc7c31f0d 0x1ac47ae45e7817e) (w 0xdbc65c8e868bd3 0x2fdc01c81208c13 0x2b84131825f032e 0x14242a5888f0732)) (q (w 0x3cb433a460b81ee 0x84411689ee8cd7 0xec0e281228cdf 0x1a862f98d7c8cef) (w 0x3cea36fc7b718c1 0xf5472346f1851a 0x1a5634a88f88e23 0x44e09380bd0225)))) (q (q (q (w 0x3fa093c773160d 0x3fe1cc83950326 0x2f2202dcd6300b5 0xed451d81390276) (w 0xdc24b41398f6e 0x26dc40b84e70ff6 0x4142ab4037960a 0x1edc3b841058a3e)) (q (w 0x4aa28fc02306d2 0x14742a88a5d0c36 0x197c54e412b8046 0xc8407c80368e33) (w 0x196c32c8b290732 0x2c7c34985fd0eda 0x98c23a808d0582 0xa7a01bc6b90f2a))) (q (q (w 0x71401c86350136 0xbb417884c4811b 0xe1460b81248bfb 0x356c21a840b0812) (w 0x1e1429344098372 0x1c1c0fd45278f12 0x1c9e5e08bc28e0f 0x149e28c85370a4d)) (q (w 0xbfe17f832505b1 0x80a192c5d315b5 0x1f7e32b825b057a 0x30b23f4c7a70fc5) (w 0x20543fc860d082e 0x12fc22c885f10ea 0x123c04a80f3002e 0x30bc5788631064a))))))))) (q (q (q (q (q (q (q (q (w 0x1e5c092811f138a 0x2efa22cc5d30afa 0x6ac08f47ed862a 0x6dc71f41ab81e6) (w 0x20de09d8bde9027 0x3ae241fc7b71371 0x10d40c98093002a 0x71c08f8125085e)) (q (w 0x8c5494843870a 0x4de1388136909b 0x35aa427c0491bcd 0x21c242fc7ef14de) (w 0x741c24875808e 0x2b3c09789e49103 0x10261eb8408825f 0x47a0afc01302bd))) (q (q (w 0x19c2446c0f30366 0x2be244bca49003a 0x1cfc3f548ad838a 0x1fb414d48cb8fca) (w 0x1fb601f84c514e6 0xa6a46fc03f1719 0x1d4247dc2990126 0x1aec4a248fd8e06)) (q (w 0x240e4ad89448d77 0x1cc2240c6870901 0x1a1c24147318d0e 0x197e32f89448907) (w 0x2512332c6651289 0x1a7c4a246998d32 0x1a6e34d89448d3f 0x251234ec69d1289)))) (q (q (q (w 0x1a1c14346a38d46 0xa163438284850f 0x2512484c6871315 0x1af44a246c18d82) (w 0x1b3e34386ce8d7b 0x2512362c6c51289 0x1b0c4a246bf8d7e 0x1eae3d589448d87)) (q (w 0x25123d2c7a51289 0x9e44a246978d2e 0x199e333894484f3 0x2512390c7211289) (w 0x1ca44a2472d8e5a 0x11f623e89448e53 0x251213fc27f1289 0xa044a2427784ee))) (q (q (w 0x9f613e89448503 0x2512488c9ff1289 0x298c4a2491d94f2 0x256658a894492ab) (w 0x239233fc67f1289 0x20cc4a248e58d0e 0x256e61489449067 0x25124aecc731289)) (q (w 0x28b44a2496198ea 0x25e6615894492cf 0x25124bdca5b1289 0x2cb44a249819836) (w 0x262e56289449313 0x25124cccd8f1289 0x36244a249a19b26 0x26c66ae8944935b))))) (q (q (q (q (w 0x25124dccb9d1289 0x373c4a249bb99b2 0x27ae52689449397 0x25124d5c9ab1289) (w 0x133c4a249ef9642 0x27fe7158944899f 0x2512503ca671289 0x1a1c7144a159d52)) (q (w 0x282e50589449443 0x2512397c72f1289 0x294c4a24a099412 0x289e63889449447) (w 0x2512515cec71289 0x1a1c77e48d791ae 0x1a1e3438f0c945b 0x2512517cd331289))) (q (q (w 0x38344a24a3d9e06 0x29366748944948b 0x2512529ca5f1289 0x13e44a2485590aa) (w 0xea61d4894489f3 0x251238cc7191289 0x17cc3ee49459b32 0x118632e84608fbb)) (q (w 0x1b0c41082790d3d 0x29662c48f948cbb 0x15420edc6af03b5 0x310c3184a5b8b12) (w 0xf3c1bf4a5d8bfe 0x1c9c0904a5f86d2 0x3062393ccb5007e 0x11dc6424a6387b6)))) (q (q (q (w 0x29be1118b8694cf 0xa0a09cc3d30271 0x286421d4a79864e 0x1eac3c34a8f8112) (w 0xb9414e4a918a2e 0xb4c2144a938536 0x10f40ea8adc8853 0x6740544a97887e)) (q (w 0x482054c43f064e 0x3dc51b4a9b81e2 0xe0e1e88382953b 0x277c555c1070739) (w 0x2b161ed8e46956b 0x240c1d180311815 0x10ba1d1c2791042 0x37e21ffc3ff035a))) (q (q (w 0x11fc34f4adb8f52 0xe0e1b4838295cb 0x28dc13580ef18c9 0x6dc5774ae7975e) (w 0x4d20dbc1250242 0x13c09a4af3959e 0x4e60a4813895eb 0x82e3be820b073d)) (q (w 0x244257bc407085d 0x1b0c34e4af98b12 0x1c4c12c868b160f 0x35d4684839308e6) (w 0x2c3607b8797080e 0x412588c87f0fc1 0x31742164b1588fa 0x7545274b218866)))))) (q (q (q (q (q (w 0x33c1d44b2d887a 0x16e083805a968b 0x3d1c11d824d138d 0x2d56190871e969b) (w 0x3ad20f3c1e712f5 0x1c4c3514b57864e 0x1f9c240887e96b7 0x1b0c6c84b6b8aa2)) (q (w 0x27da5b7c23904e6 0xa141cf4b798d8e 0xa7401c8800970f 0x2a1c1854b8d979e) (w 0x2e6e3668dda971f 0xcc25cec1031409 0xe541d98259056e 0x66c4fe433186de))) (q (q (w 0xfbc21e43b3833a 0x4b44f24ba986a6 0x2fd2096cacf04ea 0xd12539ca730916) (w 0xa4604b88490522 0x2a5a424c41110a9 0x21d437f485587ca 0x21d61228dde8dff)) (q (w 0x286c6c18e430835 0x5443a8a470bf6 0xe144b4876906d6 0x342c0dd837f024a) (w 0x23242c1802319ae 0x18c404d85f490eb 0x15b4744409b8c6a 0x2a5e2c28b9e8beb)))) (q (q (q (w 0x2a5a58bc361162d 0x11f434f4a978d72 0xd842204b9f8f56 0x164e2c9893c976b) (w 0x24f20f2c1e51279 0x165449e47f18fe2 0x1fce3f9893c8b2b 0x24f20efc1df1279)) (q (w 0x13cc49e45e58bca 0x178e2f1893c89e7 0x24f227bc4f71279 0x184449e46158c2a) (w 0x184e309893c8c23 0x24f230cc6191279 0x18dc49e46178c2e 0x18e631c893c8c6f))) (q (q (w 0x24f227ec4fd1279 0x18f449e44ff89fe 0x140e281893c8c7b 0x24f2321c6431279) (w 0x18ec49e46418c82 0x18fe31f893c8c77 0x24f22ccc5991279 0x163c49e458d8b1a)) (q (w 0x161e2c3893c8b1f 0x24f20f5c1eb1279 0x177c49e45dd8bba 0x183e307893c8bbf) (w 0x24f20ecc1d91279 0x7b449e41d783ae 0x7a60f4893c83db 0x24f2327c64f1279))))) (q (q (q (q (w 0x192449e46458c8a 0x192e325893c8c93 0x24f2323c6471279 0x18a42f5464d8c9a) (w 0x188631486208bd7 0x1412311c6290c45 0x18a42d045058c52 0x17b631485ec8b43)) (q (w 0x168a0f8c62903e1 0x18a42cd45a38c52 0x18a631487f48b37 0x3b8a2acc6c90ab1) (w 0x13d40e947f587aa 0x20fe3ce883e83a7 0x2c5236fc79d0dbd 0x1b3458b493d8b22))) (q (q (w 0x5ee041817a962b 0x16fa2c0c5810ced 0x1e7c74445bf8f36 0xffe1e683fe8cef) (w 0x5123cdc79d1d91 0x86c3ef4145896a 0x1ac635888de8fbf 0x3b9a46fc79f0be9)) (q (w 0x1edc0c84b178312 0x72e0c481ca8323 0x133218dc7b70635 0x1e6479f44cd8f46) (w 0x99e3d08266976f 0x4e222cc1bb08b1 0x141d64bbf87a6 0x16640f5864e875b)))) (q (q (q (w 0x293c39487589787 0x67c0f68bc98112 0x12ea5e5c6450c9e 0x2f3e25484a709a6) (w 0x329a5fbc4fd0eb5 0x19125ffc7a70c2a 0x296a055c6490156 0x197c5184c0b88fa)) (q (w 0x178c3224c178d7a 0x11742504c1b89ee 0x164c307847d1342 0x13fc2544c2189fa) (w 0x164430b808900a2 0x11f42c684a09853 0x30b63648ce29857 0x170e2e185c50f0d))) (q (q (w 0x191a2dec5bd1d3d 0x13fc2514c318c26 0x1db41c782c0986b 0x2cb6596843e871f) (w 0x11fa072c15b01c9 0x30e65178279157e 0x30ee004800d04ad 0x2e5a61fc4f70c9d)) (q (w 0x2ebc51b8c0104b6 0x30062ee84ba972f 0x218c4384c4d8bc6 0x302a628c457189f) (w 0x2c42605c7ab0a2e 0x1c8447e4b118f4a 0x3176434889491fb 0x59a630c8210f0d))))))) (q (q (q (q (q (q (w 0x1b046104c658276 0x145c3d5847d14b6 0x14642ee894894b7 0x1e2471e84d69843) (w 0x7b40ec8bc889af 0x2cdc2384bc98fe6 0x2f24615864f0952 0x13f4360858d08fa)) (q (w 0x2ce40eb8c3098d3 0x117c13e84bb00a2 0x30ac48e89ad0952 0x13f44d087ab08fa) (w 0x16a13ec6c10b32 0x295425d405b8106 0x1e242318c210be2 0xa046144c2b8cbe))) (q (q (w 0x42c48e847d0aa6 0xba13ec27d0b32 0x1bd44ff8c3b040e 0x38f452a87030f86) (w 0x1c722a9c65f0e42 0xf9421e471d9152 0x14e02982ae93ff 0x110a5fbc6cd17ed)) (q (w 0x21428246438c86 0x88419a8cec9853 0xfc35885e91782 0x140c3264c3184c6) (w 0x31ce27e84a898e3 0x1e2c35f89bf14f5 0x176a4dfc65f0496 0x101c08d487390e6)))) (q (q (q (w 0x7640f680888237 0x31d65bf875694f7 0x98c35780f7132d 0x31fe2c6864498f3) (w 0x2ce63d5847d1671 0x355a640c6150aa1 0x4f44b24c8589ca 0x277417f413d8276)) (q (w 0x1dd43e183bd14d6 0x10fc4ef8a190336 0x3e42a542ff887a 0x8bc22886749433) (w 0x15b42fd8bb69917 0x2aee1ec8aba9923 0x193264acd13053d 0x18d264cc1d90c2e))) (q (q (w 0x2adc4e54c9f9822 0x328e3088b10956f 0x10fc21e83b3149d 0x134c3a84ca587c6) (w 0x370477a44d38cf6 0x32be3568d3a994f 0x365a662c4030859 0x2592666c22d07aa)) (q (w 0x4f40b44cd58436 0x26620b4c2f30436 0x335266cc6c304f2 0xe7a66ac6fb0df2) (w 0x290c0ff4ce184f2 0x1a3451f8195063e 0x11342b08b2f1c06 0x33aa521c4750ca6))))) (q (q (q (q (w 0x92c71e4ce38fe6 0x190e3f9864299d3 0x33b63d78b4116e9 0x248267bc6cb13ed) (w 0x16643274d0180aa 0x342627e8d0583be 0xc425f0c22917c1 0x1d8a036c35900da)) (q (w 0x2221acc4550a5e 0x1fea297c3c102a2 0x3dc41ca80ef04b6 0x219c5334d0f99fe) (w 0x3dc079880115de 0x344e27b846e94cf 0x10f24e1c7f31385 0x346e1b08d198fe6))) (q (q (w 0x3b0a67cc34119f1 0x233a68ec78d17ae 0x7ac2214d338bf6 0x34cc6074d378fe6) (w 0x2a4c1a24c0f8bf6 0x396c24c4d3b853a 0x11e4433871c9a7b 0x1f643b387b30a8e)) (q (w 0x34fe2fd85691436 0x34f204cc0990c59 0x1a743528d3f1b06 0x18b412c871308e6) (w 0x1d9c2a3868b09d6 0x3ec51c8395063e 0x1ed43ec87b312a2 0x17ec3cb85691436)))) (q (q (q (w 0x104001826a9a7b 0x2104263849913b2 0x2042668d4b1012 0x1a943168d3d102a) (w 0x11cc345869d09d6 0xe542a38259063e 0x1d9c3da87b30e26 0x1f6451c80fb01f2)) (q (w 0x15a43cb89511436 0x283a001cd410bf6 0x1a24678426b8516 0x150c312428b8eca) (w 0x1dac1458546898f 0x131c1cc44eb8bf6 0x1dbc1c68548898f 0x15a46998f14871b))) (q (q (w 0x2f043fd45438bf6 0xa5614a83450442 0x133204cc0990c61 0x264284852916ce) (w 0x13362cb8948868b 0x1abc275838d098d 0x17ec2b4879704c6 0xd3456744c78006)) (q (w 0x151e35d8754869b 0x3c3a312c3610875 0x264316828b097e 0x174c0ae83450a52) (w 0xe3420b84190a12 0x1e5c2b485fb0006 0x36c71088c48517 0xa2e47c828b1256)))))) (q (q (q (q (q (w 0x1a2646c80e11255 0x1b6636c8d1508f1 0xa2c4ecc68911f1 0x23e41458fa09437) (w 0xa2e2fd8a1b111e 0x1a2c4f686f10241 0x2043b3884119e2 0x22b458485490a9a)) (q (w 0x10642fd88c501ee 0x1e5c2b48003082e 0x13ac36c468b8516 0x239a36cc7cd0ee2) (w 0xf9c378c4c70c4a 0x23640ee8411120a 0x101c489892b1e16 0x2192456c68b0006))) (q (q (w 0x1b6423c8cf11ea2 0x1ecc66d8cf08db3 0x239c35c8c0e9437 0x172c36c89b70c4a) (w 0x286c2fd815d0ba2 0x22b41a285690a12 0x23641c883e703ba 0x24144958f0b1962)) (q (w 0x104420385fb1226 0x15a400184170832 0x1a2c14583670f2e 0x101c378891282bb) (w 0x1e244c543458006 0x89c10f89411d2a 0x27b4108862511ce 0x244c0ae828b068a)))) (q (q (q (w 0xab20aec003080e 0xd161a886c304ee 0x87c4a08e950a8d 0x1ca41a288e7044e) (w 0x16fa1a2c3510422 0x247c23a82c10722 0x131c27588e71736 0x27b41088351068a)) (q (w 0x6a4567863309ca 0xa2c3cb85690bf6 0xc20389130d16 0x5741e3837e8007) (w 0xe14583670006 0x57628880f90a91 0x1a62145c4fd0ea1 0x13dc23f81cd0ee6))) (q (q (w 0x1aec385875109fa 0x54c1de41cd8cbe 0xd165e4864a82a7 0x21da263c7f31769) (w 0x9645d744eb9d22 0x16fe2088ae08a8f 0x164c345c4fd0c9d 0x192427e859e8db3)) (q (w 0x1c8425d46f18c96 0x2e7a087c10f0bbe 0x25a2456c66704e6 0xcdc4004b6787ae) (w 0x75c0444bb5867e 0x130c2494c0f83d2 0x1e9c6404d338992 0x29a2640c5870a2e))))) (q (q (q (q (w 0x3a6c4954d3d848a 0xb043b5854a9a7f 0x1e4c7bf891f08ea 0x166c69b4d4181d6) (w 0x351e73784391de2 0x4c415582591a81 0x24a42ae81171a8e 0x4c621c8b9b0872)) (q (w 0x189221cc0c7001d 0x3892097c131025e 0x32443f941319d32 0x251c7bf891f1a8f) (w 0x1540278d6b073a 0x24a408b8ab50556 0x9c3a688b49a9f 0x277c044800f056a))) (q (q (w 0x9c408181070252 0x9e6a78275159e 0x2ef44918d9f1261 0x1df43b983c70192) (w 0x2d0c21d800f11ee 0x13c15382a519da 0x121401381351ac6 0x353c13a8acf04e2)) (q (w 0x33b448b474d825e 0x245a45ac055009e 0x42c04484831df2 0x24a445a81351b46) (w 0x4bc6a78275159e 0x1d346b18438916b 0x9c409788b5004e 0x9e6a78275159e)))) (q (q (q (w 0x1d360138d471251 0x24544688f0b1a6d 0x1d3400780c9018a 0x4d46b18055054a) (w 0x353c13a8acf04e2 0x3502152c027025e 0x17cc2e4864709fe 0x158c5208efb1732)) (q (w 0x13fe0758793022e 0x96427f8b9b1229 0x2b3c0448929004e 0x9d4152810713be) (w 0x3c06c812f1a9e 0x353c152810304e2 0x11d42b68caa89ff 0x277c15a86a509fe))) (q (q (w 0xa9407581070252 0x1e4c6a78259004e 0x1e4c65540279252 0xa962b684750d5a) (w 0x24b47128a431285 0xa9c0078b430192 0x281409a8d63009e 0x1ab42b682a501d6)) (q (w 0x2b3c1388259090a 0x1e4c0978d4f04ea 0x4d2152c0271252 0x2e6a153ca051a02) (w 0xa94153810713be 0x353c13a8acf004e 0xa96152891f025e 0xa9e0858af519d9)))))))) (q (q (q (q (q (q (q (w 0x9c15287ef126d 0x353c13a8acf054e 0xd340964027825e 0x1dcc3be8130825b) (w 0x4c62c78934825f 0x9e013812d1655 0x4b601382a30739 0x24a2151c9e515e5)) (q (w 0xaa469b42a59922 0x247c49a82a5004e 0xa9649484811b62 0x24ac152885f128d) (w 0x2ad450942a58d9a 0x271a153c027040a 0x24ac15380270056 0x3c2c49a42a5854a))) (q (q (w 0xa841528d37054f 0x2362154ce6f004e 0xaa615482711d9a 0x149469b86cd0b35) (w 0x2aac4ef82b3054a 0x3e144a0434d8552 0x24a4152823b0422 0x277c15986cd004e)) (q (w 0x40c7bd82a91556 0xa8e013834d0546 0x1ebc55f89f11ef5 0x9c15482a30216) (w 0x9c094812c804f 0x4dc5558a56804f 0x57c48a412984e2 0xa240648249025b)))) (q (q (q (w 0x24840638027120e 0x124094800f1ad6 0x2814490404f809e 0x23cc1ea80c9025a) (w 0x9c48380c70206 0x1a940278a0d11d6 0x4de35686a71236 0x38c43a486131ba1)) (q (w 0x4b43428da91242 0x364097802d122a 0x23cc1ea80d111a2 0x93442780d714ae) (w 0x28344758137001e 0x241c48d8129009e 0x9c35286ad0d4e 0x4b60248df6809f))) (q (q (w 0x2e3a097ce75001d 0x4de25b84dd00ea 0x12ea057c503015d 0x213c007424989c2) (w 0x1542cc8c72849b 0xa960af892a8547 0x326a154c387194d 0x7a461a813508e6)) (q (w 0x13e209ac08900a2 0x1a8a1a6c6a50d5e 0xd5c5cd44ff88fe 0xa8e36682a28b37) (w 0x171a2e1c5c30b8d 0x1bcc3c341a18342 0x38644fd46698cd2 0x1d261f2839f0de7))))) (q (q (q (q (w 0x146c28b835d0741 0x14040bd474d8efe 0x1fcc53d844282f7 0x12ac2c48482909f) (w 0x22d65008a0490bf 0x4e2468c6cb0569 0x4e6031806106de 0x14242af85fb1301)) (q (w 0x23ae2f184ba8abf 0x23ce3c689dd1d85 0x22b2483c66319ed 0x1b045cf48ad8d8a) (w 0x3b0a490c27f0cce 0x24de3bf892d952a 0xdac1b688811e59 0x22061be8d971aca))) (q (q (w 0x35fa4a1ce950d09 0x271e464882706d6 0x1a34348831f04d1 0xc8418c842c93e3) (w 0x28162c38d4c9403 0x9e2500ca010e3d 0x2b6a521c2591742 0x29ec3254ab58e46)) (q (w 0x1324261849895b7 0x2bd63f98bf695e7 0x2225a1c1d9149d 0x2a421e4b8f833a) (w 0xe243b98df48153 0x30d60f5843e9743 0x166404289850269 0x2d0c21e41358a12)))) (q (q (q (w 0x32224c2c7f3087e 0x293c2204b438d72 0x3226654888898e7 0x193264dc3731981) (w 0x269a660c4fd0b32 0xe224d3c7970d5e 0x2443784d018f16 0x1bc643f87ea8123)) (q (w 0x1a026a0c5f311bd 0x2bba6a3c65f0d76 0x320a6a6c0350076 0x4c0bc4c838366) (w 0x234602a88d082f3 0x5e22b80170249 0x3cc3cd85ff0331 0x153e0e0854e88af))) (q (q (w 0x27b26a7c405072d 0x2f4e5ee87fb17a6 0xef236dc6db19b5 0x164c6104cdb9a3e) (w 0x2ffe17a8bfe9843 0x32226aac7ab0acd 0x1af45044c898ff6 0x68c3114d5788c6)) (q (w 0x34345f245c18b82 0xe6447d8a6697cb 0x1fec67f8321042e 0x2eec23b88651a1e) (w 0x1e5c13186ab17ea 0x160c6868d5d8d6a 0xe341cc4d618376 0x106422b438d99fa)))))) (q (q (q (q (q (w 0x6140a044578366 0x2f7c41783af1f26 0x3d220c2c96510ee 0xd9c22c8aed1a4a) (w 0xb521d7c1bb0ba6 0x1edc42442d58f86 0x27b41728968905f 0x33f63d78b469093)) (q (w 0x2cc2d7822b0ff9 0x5243eb8c4106fa 0xd9c0118a37076a 0x241a059c7b7079e) (w 0x258427f45af8476 0x13fe333827f1042 0x344a056c0ad0a09 0xc74134496189fa))) (q (q (w 0xbc417484349a27 0x194c35986710cea 0x35961908f4e9ac7 0x6d43c98817085a) (w 0x172c2944d6b8392 0x1fec28989d91aeb 0x358c0e08d6b110e 0xba417886f90df6)) (q (w 0x19c4116822f0436 0x194c359857f0cea 0x152c0ca85f485e3 0x210428880810a27) (w 0x1a3418f89f1104e 0x1b6a413c79308ea 0x205c3fd8cff0a22 0x2c7c41389531ade)))) (q (q (q (w 0x15fc23a868d063e 0xb9452449538f26 0x72440b4d6385da 0x121c4f84d6b836a) (w 0x35fe0cb84050c66 0x13b42d3c5a70c65 0x305438f4d859c0e 0x8045f94d899152)) (q (w 0x16ac2d484870ee2 0x17e46bf86310c66 0x1e4c359857f0ca6 0x2fcc10089f08b57) (w 0x18cc2d484870ee2 0x1f443e684070c62 0x362441e85ab03fe 0x1acc6c284b10ca6))) (q (q (w 0x10ba2d5c57f0f26 0xbc42d584331ac6 0x1f362fb8d428bf3 0x8061008cff04d1) (w 0x18d26a1c71113b1 0x11346a145a78b4e 0x121c3464d4385e2 0x36162b98d429aff)) (q (w 0x17e431987d10c19 0x2fcc701868f090e 0x350c0e08f2b05e2 0xcfc19b88071132) (w 0x1acc3c9857f1b0a 0x2e40b145f98ca6 0x18cc243868d0db6 0x1ffc4a984070c1a))))) (q (q (q (q (w 0x292410d82e704d2 0xf6422589b70df2 0x17e410088071132 0x205c6a181c11e56) (w 0xcdc19f8801107a 0x15fc17884511b0a 0x2e632986b30f26 0x194c2d385ab1afd)) (q (w 0x8063c986b30afe 0x2d522d5c2e702c5 0x292437c8887114e 0x18cc243868d0b56) (w 0x2e46968197031e 0xbc422586530402 0x1e4c359857f1e56 0xcdc6a183d90382))) (q (q (w 0x2e66a18d811b0a 0x221a0c7c6b31915 0x2302100c6f90df6 0x2382178c8bf0b0e) (w 0x121e47188b71b62 0x22e460a822d1cd5 0x268c30a892d118e 0x22fc46082f10f5e)) (q (w 0x2daa243c487153e 0x231c3d3861505ea 0x230417884070a2e 0x251a178c8bb117e) (w 0x17e648085ab880e 0x18542a8878305ed 0x23da17bc58f0f4e 0x248c47f87f501b6)))) (q (q (q (w 0x121c17885f905ee 0x2bfc4da42f18902 0x12042c389010f5e 0x161405c84851256) (w 0x161c4d142f78b56 0x1e9c30a81f3090f 0x2e4242848105ee 0x10bc19f82f1126a)) (q (w 0x1214568818f086a 0x10d2178c0b90ca6 0x2eda178c2f118a6 0x11844a382f78fa2) (w 0x11d42b687931202 0xbdc48044618e26 0x2e423082f5128e 0x96432984750d1a))) (q (q (w 0x10bc178856d1c06 0x1f5a178c7930d66 0x1c7c30187b50816 0x29247c686f90402) (w 0x194c3c986b30d1a 0x220c43d833708ea 0x2e422584f110f2 0x340c287867685ef)) (q (w 0x112c405880d0402 0x3d44db44618df2 0x11d433b854d0a1e 0x229c30182008bf3) (w 0x17e45b48a0103fe 0x125c37c84610082 0x1acc3468a491ac6 0x11d42b686530f26))))))) (q (q (q (q (w 0x114422583370676 0x152a17bc9c905ee 0x20343ff804101e2 0x10468188de8083) (w 0x11d42b687931a0e 0x3ec40040418896 0x17d42a685110ffe 0x118623a856d0f26)) (q (w 0x1ffc1cb84051001 0xe5e3b785110a82 0xe5c36d838f0a95 0x1e4c346804108c2) (w 0x15b4701882708ea 0x21ea020c6b30ca6 0x13c40cb81951ee2 0x10424b8f8d08c2))) (q (q (w 0x11d42b6844b104e 0x194c35987931c06 0x8bc10d82e90ce2 0x1acc19d833705ee) (w 0x3e32020c0b90ca6 0x235437d8d070a26 0x1acc34686710926 0x11d42b686530f26)) (q (w 0x1a3418f821b0172 0x11d435987930ca6 0x15b43598a3f1c06 0x2722174c9c908ea) (w 0x116a174c2e9045e 0xf9448242f7989e 0xe5e6858904871f 0x116e04c8e4319f5)))) (w 0x23b220ac3e50829 0xd6c476446187ca 0x30e413c8a068927 0x92f)))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,69825498636343),(3,220454363217924),(9,5704785945),(11,802211744924353257518410235929),(12,5435953191798937713921564965306384),(13,21763063050494030152540164),(15,3726571090403085459461),(17,974901),(19,106115154387097),(23,108312969625746),(27,31133418919791601765507113),(32,255046176679795873351557554192),(35,1787984580960362514),(39,7379521881134630510695),(40,905319193217540233),(41,70125113921492577663877265),(45,65289373781070560779034777),(47,8117522257818525302825),(51,574473397570472579474476269700),(52,3984960646213118894125),(54,71333744647247421903085701),(55,463903200232415267),(64,222654191878160),(70,257520848017082000808675057681),(71,16118715083659572337251583732801060893),(72,348485701837885661893755951842530741903385),(76,436900847076179985),(77,2150175606163239298660135277543456),(81,756693258285949060),(82,797228950245154824),(84,1153027620096762007),(85,9445732885817342435424),(86,633897239908289924001361887329),(87,6493974569610130817120),(89,314466088717274252339990339612),(90,50583642505301),(92,3800484196077745479725),(93,131403183644839),(96,117658147291287),(97,117661972979867),(106,959372284014288949),(114,810731505609375773),(118,240186664045602386627245875222),(126,16321753078515690612342788),(127,688330328327437770552456183826),(130,9076770979995400216723),(134,135252212441235),(135,1076481817513345120),(137,12215132311),(141,38386678585976561416445977),(147,1112510068736827588),(148,8560320675132556468377),(149,609132695986992818824632541237),(150,8560081978854747611269),(151,9076622334267246190724),(152,119307280056406),(153,13423091849),(154,4077155565633162622898745828368469),(155,507614962566603457268829946001),(156,314455510542565648039336452109),(158,32039338390617948640468996),(161,257522056869060610790890029060),(162,73753109117679898526916813),(164,4685752250888431706147),(166,122606016749714),(169,986391685037899935),(172,8227927965295285297222),(174,4353854988144777551891),(175,954832945695694908),(178,67103352950386161659338793),(180,1215534909826863055775326001372958301314326532),(184,3984965149811873849389),(186,14832353435),(187,14429905043),(188,1026937271796539457),(189,905316444572622988),(190,1031441426146500777),(193,1099004214770999398),(194,1371640124388807816211158581604380441424633860),(198,117651435364375),(199,454917443333496837),(200,4686004452467564494879),(208,75566055071195379098968215),(213,396347005858979865),(216,1144036915261628574),(219,217894071341500222646603808772),(223,121509792972828),(225,1098981675319533737),(229,19042832368891128747065360),(230,633897239649954443823321759840),(231,95668317429913),(233,1153052361860161737),(235,88521357598816),(236,106113677910112),(237,3800322043399536713764),(239,88521223381088),(241,9445777926760882086064),(242,106113677893728),(243,869295344202227814),(244,88520954880096),(245,106113677860960),(246,106113677795424),(248,5940563246247708852321),(249,14227611673),(250,116561655931021),(253,9003074083389556687011),(254,1062977070777671843),(255,4649079464410648657936),(256,1769974583719051309),(261,15235211427),(262,3984965149814424313933),(281,454916894584643661),(283,6383334649110935617672),(286,32644428570802857571622954),(290,48382739734553),(292,130307833176282),(294,70126146939160705130242194),(295,7822257244754672328745),(296,8560226109437931724809),(307,31132127499067310207008772),(309,8449383440633104236572),(310,30829600855720030204313616),(311,17114816570),(313,92919941062758),(315,96218610196582),(316,100616656707686),(318,574473397164594652662899458144),(319,100616522457190),(320,100617059360870),(322,783718705347706983),(323,819750800901554279),(325,9445804952208547586144),(328,14610042008051426533401),(330,534974393573084163096935488125231522005008),(331,9445764404414980137129),(337,905332388095271008),(338,116556755902524),(339,117654254428189),(340,125906229436569),(344,396351403905458184),(352,463924643527991334),(353,74355689883060562886500393),(359,1144052309028421790),(362,129205234262179),(372,31133566489232894897692717),(376,255046176163251007742227619872),(378,17249067104),(379,32040223973972566092587012),(380,12913288357932669026327),(381,427876053152079903),(382,3579051189255476060186),(383,9445602263834016784553),(384,1031423832282701960),(385,3837377684774920298501),(387,12214304821),(391,819703516531785753),(393,100059920719931),(397,4686004452467564494895),(402,3579064713801474744345),(404,131403519107230),(408,4827649293457932159909066738982967),(417,1807988108998335512592),(418,633895426002997624247709122656),(419,97318390276254),(420,7121285486199130292377),(422,1148542160934346793),(426,900779306015039573),(428,3837377681477190623237),(430,963858841145106578),(445,2213811968422510280721),(449,32439150084125),(454,292182262275129489041381335062),(455,106115557072954),(457,34088551759894),(459,12482682909),(461,797228950245154852),(465,6752301057427691470873),(468,8449568162992671047782),(470,160631057720752219636014487183603987144708),(471,29319624348471643982766105),(472,604186074244249558057103949956),(473,846779546565091487),(475,125357748199527),(484,105565599014965),(485,3726571092053426774041),(496,33247747701406211737231398),(500,292766415063457833),(501,4706034071859358017217975279681561),(506,1107986119552925721),(511,35738087579677),(516,4685869347227119624217),(518,1783460091014864912),(522,1103488024128643245),(525,19345137664825822487494672),(527,454916894383218724),(532,8338770590665645785251),(536,292768063659679761),(540,99516675203204),(555,572010482681241625),(556,30226724546072329909936153),(557,172883715516359265245601222197226005659678),(558,1053962173867958469),(560,106115557187628),(562,8560248627436069265541),(565,1044961021390069893),(568,1026937276964839561),(574,118210990497894),(576,13423403111),(577,14362927207),(579,9076798001594171441248),(584,1026930673451851861),(585,12953460780),(587,73752924506098680762400870),(599,3984965149814423920645),(601,222658218901580),(606,9445795925764081000593),(608,436900846807654432),(610,328789163828871193),(611,869298093518225504),(614,8449599694789079015577),(615,8191322758109136601190),(617,633899053370824349284533289165),(618,1153052361323290800),(619,8560320698775345209508),(621,130307430506668),(623,819706815067103257),(629,262470491963635310554046103580),(633,114912724066400),(635,14027432032),(636,1148545463496261734),(637,30240126869509),(638,14027399264),(639,1071974371340607590),(641,14026940512),(642,941364485729419361),(650,14647120165776485146642),(655,572011034249224245),(657,16442490932),(659,1031441426817589412),(663,9224218816400736805008),(673,38387232132428803246161937),(675,91817744228407),(679,29319698045379792953614353),(681,604185772123488610947104571494),(684,125907236135081),(687,4990047234985534171455083749498965),(688,463922444504834121),(691,4990007617582793217391283436707893),(693,4685909894469454659609),(697,436884901204434973),(704,436889297707253777),(707,119311441764448),(710,119311441666144),(711,119311441272928),(713,119311307448416),(714,119311307055200),(716,119310501748832),(717,905318644200013977),(718,55529297059885),(720,977398780306587745),(721,977397680794959969),(723,436899197540237344),(725,139642339319863),(726,17114259622),(727,1031441426146468003),(734,1108019663920160987),(735,4685864840329091760153),(736,122609909063777),(737,619044377583625480690409890002),(748,1130529414847176891),(750,121510733455456),(751,121510732996704),(752,128657692196892),(753,121510330736736),(754,121510330343520),(755,137451571470483),(756,3800358068347996520473),(757,121510263226465),(758,995415378107793505),(759,995415378645057565),(760,1099004218328064201),(764,160630891546948053393114602613965475487760),(766,4021719004379605180441),(770,905323042515001497),(772,2393470426779775550215495604109316),(773,2393542236975084184354286167466009),(775,122610245099616),(776,140202699612256),(777,122610244640864),(778,140202699579488),(779,122609976205408),(780,140202699120736),(784,1144036915530088545),(785,1004422578033639521),(786,106115489931424),(788,141304291393633),(795,122610379268192),(796,122610378874976),(797,122610110832736),(798,122609573568608),(799,141302076940384),(800,121510061940832),(801,977396031057952864),(802,9445732885817342951520),(803,8191345279406278180960),(804,9445732885817342558304),(805,9445732885816805687392),(806,9445732883617782431840),(807,9445723876418527690848),(814,1017922379719188582),(815,15369789542),(818,15772442726),(819,15235047526),(820,74357940975869036800016547),(821,18112841063261768259643119004723331076),(823,70123933149690484916396069),(831,8707894634869326946406),(834,1062977070777794724),(835,75566940370778135083679847),(836,12147392540),(837,9445723876418057928800),(842,98966515982395),(843,135803042062438),(844,9076870068534930620518),(845,9076870068534930358374),(846,1071984267951915110),(847,9076843043636752203878),(848,67401968339036117913903126),(849,9076870065234516426854),(853,495452590638030889),(856,3800358072196287201305),(859,1026937268172398633),(861,15638241382),(862,128108474212454),(863,128108473950310),(864,15638012006),(865,15637749862),(866,128106594902118),(871,1049464070926041191),(876,9445723874768790487136),(879,69826370822199),(888,1148555360443547750),(889,9113538351959083630744),(895,269902968419188923580549472274),(899,73752924587170621149184163),(904,55529699713069),(908,9003074083387744747622),(910,1783486482448433198),(912,16040943718),(914,9445795944457926213807),(915,2109588498291613503518512035078148),(916,16040452198),(918,140203773485158),(919,9224403478281526370406),(920,1144045712696524903),(932,7121285486199130341528),(934,959382731388887192),(942,807172572763133262769930436646),(944,116561655046169),(945,3837377684775725506565),(967,106115556016156),(973,571991241227755547),(978,17114783846),(981,16577650790),(982,100617461899366),(997,1044961021390299300),(998,572022031244861531),(999,8560081976655387877385),(1004,69826371108926),(1005,48384216432691),(1006,8227819881105265115198),(1007,30527553908795554704728099),(1011,140754603065566),(1012,1153061709118554327),(1014,17281708413190526589696146536373886992),(1016,141304358510688),(1017,17248559200),(1018,454899300183744557),(1019,30224768984008544149979140),(1020,213862125879372),(1021,216056316706820),(1022,27202085455049552476389380),(1023,218255339962372),(1024,217706389553168),(1025,220459195646028),(1026,224852409729028),(1027,224853215133712),(1031,3350793),(1033,3246811620502199779345),(1034,213858098855952),(1035,215507366297616),(1036,14757800630218742456338),(1037,220455168622608),(1038,27204004159657835187290116),(1039,19608344260406572436241149817239355408),(1040,16577388646),(1041,3252503),(1044,3219739),(1045,609140252437497739804618801284),(1047,74357498213433237096063031),(1048,130307497607372),(1049,69218419336068383220621337),(1050,3219749),(1051,3136212235147154759699),(1053,32988905971717),(1054,3252519),(1055,69825297080375),(1057,3579064702805016485913),(1059,8117522257819062239384),(1060,30240126935085),(1062,8052418699641302172941567645597700),(1063,106114684665952),(1066,1153027620029702297),(1069,1148548761762881719),(1070,116012168577221),(1071,574468561203061794159583101031),(1072,28713242729567838944813060),(1073,3252549),(1075,3252551),(1076,3285319),(1078,135254360121491),(1079,4095654622005155168302),(1080,217710416576588),(1081,3911128627875431415836),(1082,38386973729378141007487001),(1083,224307486343244),(1087,17114718310),(1088,31435797930625203016474660),(1090,3219821),(1091,216061149134924),(1092,292172589650920822259486687236),(1094,436897546057801753),(1095,423386199433338905),(1099,3984965150914137309189),(1102,15906586797),(1106,120409141239955),(1109,8707894651364685938852),(1110,968384432145981542),(1111,14361993284),(1112,4501537034272000925731),(1113,1416263397510015110796392331549878651709440004),(1114,9408803350728748122264),(1121,116558433886297),(1124,4026966035),(1125,1148555360443547857),(1126,1130537662258159803),(1127,436900846807425041),(1128,8449514106052442095769),(1129,218257085079593),(1131,609136625364764877852272533606),(1133,118780872923781789647544352),(1135,463922444504809545),(1138,109962437927015),(1140,97318120980524),(1141,1053963823471042656),(1145,117110606307497),(1149,468396903785332753),(1150,9445791439210440949862),(1153,824255500174557286),(1155,8449568162991865888931),(1156,100067035111527),(1157,468429892825489444),(1158,3837377678728411848740),(1160,7969961829224621981798),(1164,13422633001),(1166,1031442525658071142),(1168,968384433085505638),(1170,1967626492090138448963675242070040),(1172,12282306662),(1174,1108002618603905193),(1175,1842025578270933025),(1177,8191327264457341788313),(1179,959382731389051049),(1180,292768063659778077),(1181,98960409075741),(1182,9076766468696171503718),(1183,3800484190580187258921),(1185,1044961020786016300),(1186,12282282086),(1188,8449599696438547857609),(1189,490950639540076588),(1190,117657945514073),(1191,17614238570641016491630231957488771088),(1192,3468384250457521315862),(1194,1031441426146426982),(1195,4058752127206357917737),(1196,9039976578736566354022),(1197,40878588658308655252281199112474664996),(1198,1071984266945257574),(1199,99517145063570),(1200,954878033189175392),(1201,97311141642300),(1202,3911115109376611991556),(1203,9003074083389892231270),(1204,4026982453),(1205,32989308690468),(1206,1697253593662491852804),(1207,9445795941156773986449),(1208,3984965149814423920681),(1209,486445391383207977),(1210,9224480056518695936147),(1211,436884901942714397),(1212,9003074083390160969830),(1213,100615582777446),(1214,4027015221),(1215,454896551270432809),(1216,40878466949001495932560044426695204946),(1217,1044961022799421613),(1218,12953550944),(1219,463904850171019305),(1220,140203102093414),(1221,1099008066819752038),(1222,454892702778368029),(1223,9224277363195825594521),(1224,270245118056177705),(1225,99516675145756),(1226,531457195314036758),(1227,4058752127205888016406),(1228,1108014716520022118),(1229,21762362033678585266511876),(1230,617041529609068566),(1231,4706053881015717925476176705003602),(1232,129207046316134),(1234,117661167190105),(1235,495452590436704297),(1236,9076798002144061595798),(1237,38552196237188070074352586211772514406),(1238,69218936178212807294337126),(1239,101553347939365898644881424),(1240,100616253915238),(1241,3579091737048842248221),(1242,9076770979996407218326),(1243,3911115109377417396240),(1244,8781695138458540515430),(1245,125906229502054),(1246,9445804950007913652393),(1247,69218825407669225529745510),(1248,16443154516),(1249,8781713156154108223584),(1250,53332018757661),(1251,18135879781295469954916356),(1252,56631627382820),(1253,1108014714238320742),(1254,69218419556783805007446152),(1255,7121258459103539544200),(1256,77379812740001846319915153),(1257,47834460618777),(1258,5839167556),(1259,1031449123533037700),(1260,5637570588),(1261,102258675392541),(1262,1098981675319500963),(1263,106114751733918),(1264,8560158545546373832840),(1265,100616656674966),(1266,100617059377302),(1267,571992890495377446),(1268,34088551882790),(1269,7933045818130055766118),(1270,3691421732),(1271,842268249416818790),(1272,5963320608758734235036160794886178),(1273,70124191579785292424700040),(1274,8449626716386239094953),(1275,8560320698775009566884),(1276,8560158544446727987336),(1277,135802304028826),(1278,846779546565034134),(1279,1153027620029726893),(1281,10872832005),(1282,9003002018100078477408),(1284,9003074085041038983270),(1285,1044943977483362406),(1286,125905692598408),(1287,98967589756989),(1288,824251651145777296),(1289,1044931881915932808),(1290,1031441426146500710),(1291,1022374296796299300),(1292,35666558697446785790959635),(1293,38387748686304364032835634),(1294,16845856894),(1295,102815948365981),(1296,94019519832167),(1297,824251651145662566),(1298,67102282895142189979115673),(1299,12282257510),(1300,19647000130797662296588317),(1301,100617059221606),(1302,619044375517414482605505691751),(1303,1031433178601300070),(1304,8707908163813708046537),(1305,1126003273486426285),(1306,218256615301124),(1307,69822948237334),(1308,69825297104947),(1309,4685752250888431747114),(1310,1022416631484268646),(1312,4353854988144777797654),(1313,55314591999032214910992485),(1314,9076870068531105128550),(1315,25993897523213369436422148),(1316,59380540940324),(1317,35738087759908),(1318,73753182891128349166551142),(1319,12953460894),(1320,73752592536779443454714057),(1321,1108014716520284262),(1322,1099007517265797316),(1323,11879653534),(1324,574473397164648714003390202008),(1325,968391031362732128),(1326,38387896309796549945917471),(1327,3959857197),(1328,8560320698775009304709),(1329,29140078370845),(1330,73752924596188818204934349),(1331,160630559239894627827267003932194306654212),(1332,38083487868852574695440400),(1333,1098984424501321892),(1334,1031430430090764452),(1335,3984951630217771065385),(1336,131403183644834),(1337,31133566426180300218638372),(1338,3800484172986323378212),(1339,120409476784285),(1340,819752450236145826),(1341,106114550341728),(1342,1126002722790940804),(1343,32439150157865),(1344,554002134774620196),(1345,73753035317191153861034117),(1346,40134926082070),(1347,128655344099495),(1348,9261256435132012273865),(1349,531457195314110505),(1350,71334187369106840803901597),(1351,75564985015906321401495696),(1352,9224471039423098298470),(1353,3837197511650619736072),(1354,135252212523171),(1355,360328107062009881),(1356,486445941138989091),(1357,396364597642289160),(1358,572004985391734809),(1359,12282175574),(1360,9261328500421825994916),(1361,396356902134743065),(1362,382846103252631577),(1363,3579051196402905620505),(1364,454914145805574217),(1365,100616455315609),(1366,8227684756621756071968),(1367,454916894853079113),(1368,3837377679278167588900),(1369,454916894383218717),(1370,1153061708111503543),(1371,609137531025688538342926655524),(1372,486445941273698372),(1373,292768063659679769),(1374,292768064599203865),(1375,118209782268051),(1376,7711207445555250233352),(1377,16510279703),(1378,55528894341149),(1379,125906699329705),(1380,50583441170517),(1381,436884902009765917),(1382,2988714853098133372944),(1383,106114550341785),(1384,292766964148150304),(1385,531485236082286662),(1386,436889298781052953),(1387,125907034874029),(1388,1153051260939010159),(1389,77379443800611274406346848),(1390,106114751766686),(1391,135252212441241),(1392,391847256133091353),(1393,8707894651364685750405),(1394,74357498213481072429416550),(1395,2576118577265461549768844085764100),(1396,414379549934395428),(1397,486445391383535689),(1398,55529028624425),(1399,16624427273292065200537604),(1400,67626139844693),(1401,4021858630813608386568),(1402,8707768532430694457440),(1403,571992890830938144),(1404,7933059333877948137574),(1405,55531176370249),(1406,16845824166),(1408,129205234262170),(1409,292766965087789088),(1410,31435650374687562276347921),(1411,1071965574308085862),(1412,30240126844950),(1413,4362559541),(1414,51081801748077405184385049),(1415,414379549934452789),(1416,1153061709118423142),(1417,396347005456244744),(1418,905329639316308121),(1419,572022027553349663),(1420,396364599655604232),(1421,4353877509441516658758),(1422,213857293451268),(1423,4353868500592994476102),(1424,26599504347345280200736797),(1425,56826413396899792099238028),(1426,46731391868936),(1427,9224471039423098273975),(1428,54429986775078),(1429,140750441750688),(1430,140750441906329),(1431,4353827965997123420182),(1432,7416383839136856023180),(1433,32989040255012),(1434,270246217769132073),(1435,8560284664479895593158),(1436,8154447287659701805158),(1437,1076430138118160446),(1438,131407546130650),(1439,8560320691627646886052),(1440,135252212572329),(1441,328785315336847385),(1442,1031441426146566246),(1443,9224480056518897189027),(1444,8560262142083443769353),(1445,454896551404675113),(1446,1031441426146467993),(1447,1153027620096835617),(1448,1053968221517553861),(1449,1153052360249286801),(1451,819752450236145829),(1452,463904850171043881),(1453,9076816006643677257830),(1454,11073413173),(1455,125348016988201),(1456,38083524784860919274651664),(1457,240180014621494573192085487634),(1458,83018027180057),(1459,35737819324445),(1462,129205234262189),(1463,869294245227552870),(1464,8191327264457341984921),(1465,414377898519330841),(1466,118209782333584),(1467,117657945448533),(1468,1031448573777617060),(1469,130307900014779),(1470,1126003273486409891),(1471,11879686302),(1472,468429891147571241),(1473,486445941139071012),(1474,1031417784297619619),(1475,9076622338665695428711),(1476,1148555360443678815),(1477,8671001142324062691491),(1478,17281079596588255268336518619606491154),(1479,95668317380752),(1480,7121204412059384684677),(1481,1112518865702125732),(1482,4353823444802960932889),(1483,2576106197865068673442598728384516),(1484,6174728277),(1485,905320293467455641),(1486,140200014717075),(1487,8560307181928007909478),(1488,846777347407642771),(1489,9224480051571094888658),(1490,8191327264458147430550),(1491,109961364119641),(1492,1153027619627049129),(1493,134702792401050),(1494,981896881570799789),(1495,69822948237350),(1496,842273747243442339),(1497,869298093786734752),(1498,1783461189855322142),(1499,55313042184286451540877385),(1500,140203706245335),(1501,531454995149824019),(1502,604184865318429938479321612420),(1503,314455510505631621996639027204),(1504,3837170490052855488520),(1505,77379369959587935748825184),(1506,414379549934559237),(1507,16624242828369326241873924),(1508,8560226105037402456160),(1509,633895425929192633554361434208),(1510,3136275280045185146885),(1511,70730720718609487465332872),(1512,3837377657284981891077),(1513,118780356374410379116584994),(1514,8560190063046580011160),(1515,1098981675319533731),(1516,4095654622002202001424),(1517,3246847655897093898265),(1518,50583441154067),(1519,382836206641291283),(1520,3837377653436489867269),(1521,3800295016303744548899),(1522,26598397380558075023589401),(1523,436897544044421128),(1524,436897545118228497),(1525,38387305919409498479771664),(1526,136127570000470023078824874437287006568452),(1527,16443170966),(1528,3726638666390681493540),(1529,4353895527687310065702),(1530,463926291654434857),(1531,9445795925764081000544),(1532,38387305919409498815537198),(1533,1837526928593756245),(1534,463926292661215268),(1535,140203504885856),(1536,1053963823135424608),(1537,436897548071485469),(1538,436895898602283033),(1539,31435318265738591692202009),(1540,117658348617879),(1541,999917329072070758),(1542,609121811521973575024938000392),(1543,95668317397088),(1544,3911115112128210075664),(1545,486445391383273513),(1547,1062975420436652134),(1548,32988905971753),(1549,9445732883618118344800),(1550,436896998315237401),(1551,292766963879583761),(1552,1031444725486919776),(1553,36874451373274903599095827),(1554,571992890763616281),(1555,75322452344857),(1556,941364485729673313),(1557,70126147119328882097700960),(1558,1031423832081375395),(1559,53332421574741),(1560,257522660704686531363129729047),(1561,954862087989035154),(1562,1153027620096647264),(1563,125909316288644),(1564,8449509606301105283174),(1565,810742502202318995),(1566,6936818045462571679897),(1567,9445723876418326364256),(1568,572022030372134943),(1569,572024230804463647),(1570,14647169704821623529523),(1571,25692736069540179337207812),(1572,103915996004396),(1573,14905257468874591666192),(1574,128657693253728),(1576,32039855012065095822385156),(1578,292766965087723561),(1579,292766965087592473),(1580,4686022466316049661978),(1581,409875950307074077),(1582,2875719),(1583,1785062510947989906970636508667913),(1584,9224471039422762508390),(1585,463906499706937385),(1586,3394471157977940467731),(1587,5638727773255976118991888419274760),(1588,633894216818887559941291032672),(1589,17248010336),(1590,48384216547405),(1591,3837377679278167367685),(1592,9445732883614561083488),(1593,1153027620096704670),(1594,9445804952206936744094),(1595,11145265866102550199589576959313884792795395473424),(1596,4058747614810167648281),(1597,166077403320514069659184104464944715677700),(1598,571992890830872617),(1599,77379443800615123703898208),(1600,1148536116775272544),(1601,3579082731499055996953),(1602,1004417622379003936),(1603,10404346509174138716187),(1604,21103887893607287786381126137806979076),(1606,837739354041720873),(1607,468400752277372933),(1608,6752080344761731047497),(1609,2109588495269298967992738181750792),(1610,35893375125102029574022451082675167268),(1611,3726688208735562776580),(1612,77379222417164391754752096),(1613,4501537032622934777875),(1614,609121813219146096746908983337),(1615,2150175606163313090140031286509584),(1616,12080128059),(1617,9445881521097921052768),(1618,1153027620029784245),(1619,125906699329689),(1620,1765480877145907216),(1621,292185285143085369019565654038),(1622,1153027620096704561),(1623,4353927053985891147849),(1624,51682885672982),(1625,382846103252623385),(1626,396339309143334929),(1627,3837125451857222836232),(1628,531457195313979417),(1629,486447590608248900),(1630,48518931464351934650942240337627774980),(1631,499956736397221924),(1632,9445732875368223940704),(1633,4501537032622934810643),(1634,292766964819296303),(1635,17249067072),(1636,436899747295649815),(1637,481942341511651369),(1638,3837377668281709010989),(1639,48384216432659),(1640,125906229436460),(1641,4501284810151336271898),(1642,32946955232150242298314756),(1643,436897544312922134),(1644,1108014713231712358),(1645,8633923006041897099418),(1646,50583374045209),(1647,125906229436562),(1648,135252212523110),(1649,869294245495963744),(1650,32644834507276465109377092),(1651,1044961020786155693),(1652,9003069581441411489961),(1653,1153027619627049120),(1654,118209782292624),(1655,255037713018363356992864854041),(1656,572024230268117079),(1657,9445602257236007321757),(1658,1153027619090071709),(1659,8449626716386238996644),(1660,31435871632023757810442248),(1662,75566866768464819942514851),(1663,216057726263300),(1664,125906699329700),(1666,77379369959587933332906080),(1668,9445723868168767873120),(1669,3959857181),(1670,396339309344661509),(1671,118781315487992128087465988),(1672,4990007617582793082266803685818393),(1673,10846969271807239315490),(1674,179777265418316),(1675,292766963879616529),(1676,106115489988704),(1677,106115489931360),(1678,117110606307501),(1679,128654404575399),(1680,16845996219),(1681,35737684967453),(1682,55528894382085),(1683,8707854107422362206348),(1684,3173164278886158188548),(1685,257522661147534504764931063812),(1687,436884902009823263),(1688,75565907375628004613144722),(1689,4021858630813608386630),(1690,38387490386846387553165344),(1691,106114684493920),(1692,4685909894469522219088),(1693,6166110030383342991776328167063560),(1694,311987488592498342872114995216),(1695,89070710702164),(1696,1004359347591594057),(1698,33249297426088779860983830),(1699,1099004216314462310),(1700,10256772556582583205911),(1701,4686026979260921790480),(1702,22064925556999366723690505),(1703,4353724365611158724630),(1704,534838459649448147600464486438),(1705,4353854988144777797702),(1706,4381532852078945077348800592797749),(1707,9003074083390697840742),(1708,3837161484503136673800),(1709,292768064196550681),(1710,255046176642897876106415906820),(1711,8560113505701406736547),(1712,2089338282383681990406944527196185),(1713,463926291050405933),(1714,4353900032388126728239),(1715,257520848090868979302872154129),(1716,2213848004916177666052),(1717,1765464384605634593),(1718,436884902009708561),(1719,262472608100382515613655293997),(1720,477901681171504598113200046167),(1721,1031449121452834983),(1722,3579078226249960276036),(1723,3800421132487614578713),(1724,129205166456876),(1725,16624242828372074685399044),(1726,35667112131297494144983062),(1728,436884902143959069),(1729,436900846807162889),(1731,88516591820822),(1733,106114550341789),(1736,1044941227764793508),(1739,3837377668281373466660),(1742,4353900032388126613551),(1743,454910296508039221),(1744,486445941139087401),(1745,7969817686545936883848),(1747,436895897126084637),(1748,436895897461628957),(1749,125357748199465),(1750,25390246441303525124358148),(1751,468429892288585764),(1752,968391031162069145),(1753,544517586435451098012144985773925164531730),(1754,4685909893919765954589),(1755,454893802491322397),(1757,55528894308371),(1759,36874525160251198638628890),(1760,125906699329699),(1761,999917328065290387),(1763,38387453524891685003911241),(1764,125905424130194),(1765,105557210341405),(1766,1044928033423917201),(1770,14646953510047129419780),(1771,436889300391763993),(1772,905319193955827870),(1773,8560194570494699405465),(1774,1107986125325230224),(1776,117110136389764),(1778,117269383594356077916061712),(1780,1031434827398979717),(1782,4686004479955556556838),(1783,98967589724219),(1785,8449545644995675234437),(1786,16510279827),(1789,116561924391109),(1790,756640475553046560),(1791,32040260867454665727688722),(1792,31435650374687562141933576),(1793,463926292795432998),(1794,3579091737048036646929),(1797,36876296268389996135145517),(1799,8560158537849054044293),(1800,70125076996477583451422852),(1801,70125077104573321095487640),(1802,73752592536779443454361757),(1803,14295515293),(1804,100616455282840),(1805,8560194579840548241553),(1806,9113754549483296104617),(1807,3800421132487614603289),(1808,436896996301971481),(1809,490950639540117548),(1811,32040113307019470459617296),(1814,463901001746030614),(1815,4686004453566807679023),(1816,15906676954),(1817,1787958191875989522),(1818,3246955742287815188502),(1819,25993897577256564964868112),(1822,1099007517265797284),(1824,3579064689608527888401),(1825,572024230804963375),(1826,463904850170945558),(1827,55529364168749),(1829,59380406591561),(1830,8043627189635944628364),(1831,1153052362061488304),(1833,71335072952453208495915140),(1834,14610109570293113913372),(1835,69219046800125506727731340),(1836,465518653890705165458709717090),(1838,1724210330679367463498384385695748),(1839,1031430429688012966),(1840,90716957892709),(1841,572013781484757033),(1842,1067481769849749549),(1843,9076798001594171441305),(1846,14295441436),(1847,14429905049),(1848,3837386664484639416328),(1849,14429905062),(1850,1107986124788408467),(1852,8781713156152967176329),(1853,100067035119783),(1854,3726467505962992566307),(1855,3726638666391285768221),(1856,117112149655684),(1857,100617059328150),(1858,869298093987963033),(1861,3246955758782972633110),(1862,179772432990212),(1866,15906676780),(1869,117108861247634),(1870,1031445275377049801),(1872,1044950023857815697),(1873,73752592536779443454517410),(1874,105563585749045),(1875,105564659490869),(1877,5354813653491273922465216791248900),(1878,7099155351487940967603626408411166),(1880,454910297112125465),(1882,819750800968704165),(1886,117110136389778),(1888,572010484829167686),(1889,14295670946),(1893,14295441460),(1895,314473646569893875051563532364),(1896,572010485164728352),(1897,102266661511229),(1898,130299040931876),(1901,12482781237),(1904,436884901003075613),(1905,454896551404675117),(1906,7969961801734012739720),(1910,117656267792479),(1913,99516675203218),(1914,12148031641),(1915,9445804936813304217769),(1917,572010484829167638),(1919,292768064196681769),(1922,1031434828808208530),(1925,53332153114653),(1928,215511124738119),(1929,102814874542124),(1931,16577388630),(1932,12147957788),(1933,815235651703857237),(1934,824258247879565397),(1936,12147957844),(1939,1026922980896677941),(1940,4021827107815978278944),(1941,292758717542432797),(1943,35737685041193),(1944,8449581680390435315910),(1945,571992890361061405),(1946,103916399665196),(1947,3579091736499086434333),(1948,1107986124519972996),(1950,10537345076),(1953,10268082204),(1957,572022030372397118),(1958,1783486482649661516),(1961,240188176162224694735036194841),(1962,905324141758152862),(1968,12148031516),(1970,3800484178484351311913),(1971,74355689810968881773355016),(1976,14499672300780288917508),(1978,31435797948640151952490501),(1979,968374536876777616),(1983,100615448084504),(1984,99516876472364),(1988,9076897086833690296507),(1992,391847256401567769),(1995,604185469449262325870014120137),(1996,1031441426146566313),(1997,12281757736),(1999,55529364168745),(2002,102814605213724),(2004,100616656199781),(2005,14831771733),(2006,14832812117)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2481078 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1d72278c2111285 0x209432d825d10d2 0x205a080c101148e 0x28ea289ce430132) (w 0x19322a0c36f0822 0xbd432245f5981e 0x61c4a8460389fa 0x1fc422141878316)) (q (w 0x6fc25d418b83d6 0x19de5098286837f 0x14147508085014e 0x23b236dc7591c9e) (w 0x199c007475d848e 0x209e4c188ec901b 0x252211fc23f11d9 0x164c61548698a32))) (q (q (w 0x192c3098a4e90f7 0x220e3f98bc90eb6 0x48244cc4fd1785 0x24d22b2c0f70aca) (w 0x1a9448f865f173e 0x229e13186b904b2 0x250245cc3650ea9 0x3cf2453c6b5114e)) (q (w 0x101c59088d913da 0x24ac48985090ac6 0x251c00187f310f6 0x229c149828f118a) (w 0x197c12c86a509f2 0x43c682428f84c6 0x57c7538ea5039a 0x43e49584fd1226)))) (q (q (q (w 0x43c44c85c91591 0x1932087c92b0a7e 0x16645e488990b6a 0x177c68241cd89fa) (w 0x244c0af83d911b2 0x17c447684bb039a 0x43c47c85231306 0x13f449588fd0ac6)) (q (w 0x23144a3800310f6 0x229c35a828f0cbe 0x197c12c86a509f2 0x14fc048410f84c6) (w 0x6fa048c92b022e 0xa3e46c81bf8bbe 0x244c5e48fab0121 0x21ec27e892b0026))) (q (q (w 0x13e445389470006 0x98c32f82590d4a 0x4c4894091821e 0x1fcc43d892b0527) (w 0x43c04889470006 0x229c352825909f2 0x1ae448f82630cbe 0xd6c1f284408123)) (q (w 0xf9635a8940821f 0x2c5c0cc40918122 0x17fc20c8cc90f36 0x1b2c1238dda8333) (w 0x13e63648e1c848f 0xaee38b82bb0dc1 0x2b4a2fac4fd0be9 0x3a543ad47178f26))))) (q (q (q (q (w 0x241a3cdc3330676 0x146c740847f1b92 0x1ebc243487b8a2e 0x22ee2c98948914f) (w 0x1af612a86bd1505 0x26e2460c78d1521 0x185458848c78d82 0x2d4c47648d585ea)) (q (w 0x134e38484d291c7 0x15e458748ff8d76 0x8b41ea8880920f 0x2f224a4c6a70172) (w 0x32c24a8c4fd0d82 0xdbc3b849539586 0x1f5412c8b5a9307 0x1c4c6f649a3975e))) (q (q (w 0x1eac34f89b904b2 0x323c6944a0188fa 0x2fa44034a078bd2 0x1aac4a04a3f90d6) (w 0x3a7452a88ea9507 0x24d436384631842 0x24ac569c789123e 0x26da57fc5850afa)) (q (w 0x32d42958c6d0b9e 0x23640f284429623 0x281c19983171622 0x255c4cb869301e6) (w 0x1dac32d86591776 0x4c48989a70fe6 0x2a0c57f87971256 0x2bfe3578263118a)))) (q (q (q (w 0x2e4c1c784691759 0x244c2ab88ed1d2a 0x101c0758c310c1e 0x24144ab899702ca) (w 0x2a0c13186af1cc6 0x145c46286b10422 0x120464089470b0e 0x2bfc5698935090a)) (q (w 0x2046254ad39506 0xc5c0798dd715ff 0x1de42ab89349623 0x2e4c45586830b46) (w 0x3a545888e01088e 0xfc3588c310422 0xc5c51f8477090a 0x194432d8473140e))) (q (q (w 0x1a4c4ab80eb01e6 0x1e5c5dd8997134e 0x160c54182630d5e 0x155e4628c7915a6) (w 0x155c503cca711f1 0x300c7904a3f9506 0x23e448983f111b2 0x28fc4d3876b0aae)) (q (w 0x2412588c96915a7 0x77456786950592 0x1dc6908a7c8d2b 0x24ac04788d9151a) (w 0x24142f981650b16 0x398c3e98417126a 0x1fbc4a380030f9a 0xc4418486950882)))))) (q (q (q (q (q (w 0x244c51f835b06f2 0x265c0c987970aae 0x255c4d3876504c6 0x1c2c58883c70d5e) (w 0x2bfa1adc8ed1506 0x1a5614c88fb062e 0x64c34a821106b5 0x1abc4ab8263132e)) (q (w 0xd6c10f8ad286b7 0x2d8453f8a3e8d2b 0xd6c1e389970326 0xa6418b88fb1622) (w 0x1abc4ab82630d2a 0x13442ea83dc8e17 0x21dc5fc848b1092 0x1f3473187d308ee))) (q (q (w 0x214c435870b0006 0xbb4175881b100e 0x1a5414c88fb062e 0x1a4c588835b1526) (w 0x98c4cb81930f2e 0x19643b286af12ae 0x3ab431942eb934e 0x6637e801886b7)) (q (w 0x183431684cb0479 0xd6c2128019095a 0x20441628043091a 0x225442288a11012) (w 0x6640d8081102a 0xf41ad8c5d08ed 0x640e4823d812a 0xcec2b98c8f053a)))) (q (q (q (w 0x8f611e8cf88033 0x11dc000848d1979 0x20e4435835b01fe 0x2044038895104a) (w 0x3fe131823d1036 0xa6464788350469 0x98c07f84271ad6 0xdfa07fc403080e)) (q (w 0x108c14e4235884a 0xd6c23b848d12d2 0x206c403889510d6 0x98c3578235047a) (w 0x8d620184070326 0x45c11a801901fd 0x1e5c34986ab0aae 0x1db413189970326))) (q (q (w 0x101c4d386590cb6 0x255c175840307f6 0x360c40040198d5e 0x3fe647829d0ffe) (w 0xd0421388151bc9 0xdc07c854501fe 0x196c17584030032 0x269c34989570326)) (q (w 0x98c3578797132e 0x247c74e892a8033 0x1abc4ab4037926a 0x27b41088b7881ff) (w 0x248c48b80db11ee 0x194435585751262 0x15a44d385570afe 0x1c1c47642358032))))) (q (q (q (q (w 0xb163d38946847b 0x11cc2ba892b136a 0x1abc4cb869301d6 0x5942f987d304c6) (w 0x1e5c00c855d046a 0x1a4a00cc9a70eca 0x16ac07f423588ea 0x267a07fc01905ea)) (q (w 0x13f444c86c70b92 0x142411a891f0b32 0x1e6a175c7f30ac6 0xc4489829d01fe) (w 0x1b1c49584a905d6 0x13f435589411e62 0x24d411a891f0b32 0x155c13186af0f2e))) (q (q (w 0x1d6a07fc4830032 0x23b211ac4fd0d8e 0x251a175c1eb19c6 0x1d942f986150fa6) (w 0x163c3cb89a702ca 0x3fe2ab801901fe 0x33ca0b2cbaf128d 0xcf40ff434195ba)) (q (w 0xf763f8891286b7 0x3542212cecb1255 0x247c0c585990666 0x1abc0f589350ac2) (w 0xe6407584250be6 0xf743f386150f2e 0x3fc3898c6304c6 0x318c489818b86de)))) (q (q (q (w 0x12361318baf128e 0x1234256c3d112d1 0x23b41a088d8891b 0x62c3f38a7f0c32) (w 0x123448981eb07ba 0x251c07f871318c6 0x23120c5c263175e 0xf743f38615031a)) (q (w 0x3fc389818b128e 0x98c1cc8baf18c6 0x5920c5c36f0f2e 0x1c24367416584c6) (w 0x1d6449587571512 0x12ec2e485d309ca 0x1ef43188633149e 0x1f9c3f485f30c3e))) (q (q (w 0x6ec49a8bb90fde 0x59446280f70b06 0xe6407f87130512 0x1e5c0c5836f04c6) (w 0x324a0c6cc631226 0x331a1a0c039119e 0x34ec1dc43dd98c6 0x1b74277813f007e)) (q (w 0x21e441484b10f72 0x205440b81ff1096 0x18cc26083410102 0x4fe131840f06de) (w 0xa7414d884b0529 0x71408c8081102e 0xf743f385f3027e 0x3fc3898bbb0b06))))))) (q (q (q (q (q (q (w 0xe645d78a8b18c6 0x62c1b78987081e 0x6343cb86af04c6 0x98c5d78947118a) (w 0x224c30680988103 0x352441288231036 0x4fe5cc8c2f0a56 0x63604084ad0849)) (q (w 0x174c09fc575027d 0x62c0408117031a 0xdbc1cc8987081e 0x1e5c1318a8b175e) (w 0x63663189128317 0x29fc47687ef19e9 0x23640ee80d311f2 0x2040b2818b031a))) (q (q (w 0x22b4232800e8103 0x1eac49e847d0d8a 0x62e0cb82fa82cb 0x63618f832113d1) (w 0x2ca0ffc2c911d9 0x740c240b38822 0x1d9c3d9852d18da 0x61600183ae803b)) (q (w 0x1fea14acbcd0e4d 0x11e443285650066 0x182c597837106e6 0xac440042c981ee) (w 0x391419e83350ffe 0x30c42f48bc10442 0xbee131803f0d62 0x223c3e881970839)))) (q (q (q (w 0x1db41b7869108ee 0xc8442b88650026 0x2bbc19e8b8c8683 0xc841a0839901e6) (w 0x98c5dd82210ff6 0x3dc23b43218426 0xc8459483930d22 0x88410987fb10ca)) (q (w 0xd02109c2631776 0x299c722839919fe 0xa6c47d8cbf0066 0x3fc2be82fb0426) (w 0x1e5c13186af1776 0x9846b283e08427 0x32da110ccbf066a 0x14425240398072))) (q (q (w 0xc861f788ec80a3 0x23b21a0c3ed11d9 0x90c476437187e6 0xd5e1ab88ec8487) (w 0x23b2129c25311d9 0x1c1447643738e1a 0xebe16f83f88733 0x23b21dcc2df07ed)) (q (w 0xc2447643118622 0xf7638788ec8613 0x23b203ac07511d9 0xc34476407b80f6) (w 0xc2e18588ec861b 0xb5a16dc2df05b5 0xb7c16c42d785be 0x95e16f825685b3))))) (q (q (q (q (w 0x23b21a9c35311d9 0x1dc47642cd859a 0xb4616888ec80ef 0x23b203ec2df00f9) (w 0xb1c476434b8696 0xc1618288ec858f 0x23b2165c2cb11d9 0x273c476407180e2)) (q (w 0xfb64e688ec87c3 0x23b21f7c9f911d9 0x28cc47643f3941a 0xfe65b688ec87ef) (w 0x29c2212cb7f11d9 0x2c8c476446585be 0xd261a488ec891b 0x23b2260cbb111d9))) (q (q (w 0x2ecc47644ef95ba 0x155e5d688ec8a8b 0x23b22b0cad711d9 0x33ac476456599ce) (w 0x196e67a88ec8b57 0x23b2349c2df1a3d 0x2df447646959cae 0x1b1672c88ec8d57)) (q (w 0x23b236ecb8b11d9 0x227447646fd9c9a 0x11ae23588ec8e0b 0x23b2383ca1f11d9) (w 0x2cfc47641838306 0x1c3616f8ea68e17 0x23b2387c98f11d9 0xb7c5074237846e)))) (q (q (q (w 0x181630288ec8ecf 0x23b205dc2df0175 0x1564476417d82fa 0x70e0e188ec8ab3) (w 0x136a14bc29711d9 0x105447644db85be 0x1e6e50a88ec882b 0x23b23d3c9bb11d9)) (q (w 0x2f5c47647e993de 0x149e29388ec9023 0x30ea33fc67f11d9 0x2ea4476482585be) (w 0xd1e1a388ec9053 0x23b241acc2d11d9 0x1b4476483990aa 0x211657188ec80db))) (q (q (w 0x23b2424cd1d11d9 0x31d4476484b93fe 0x9ae16f826a90a7 0x23b242ac2df1bdd) (w 0x166c4764137826e 0xb7e16f8cda8b37 0x23b23a4c74911d9 0x4b4476438f871e)) (q (w 0x43e08788ec825b 0x23b2123c24711d9 0x1aac74044f989f2 0x215e3c18f3501c6) (w 0x2ac243cc1bb0ad5 0x3cd41c4488f88aa 0x225666481009127 0x2e1a44ec6c91c79)))))) (q (q (q (q (q (w 0x19dc15948a1801a 0x7ce0f988c48567 0x2cb233bc0fb1a9d 0xac4eb48ed87c6) (w 0x23de74a89430cf6 0x240248bc5390d01 0x384c427492386ce 0x78a498c3610d92)) (q (w 0x3c408f41e389ee 0x35741318be081e3 0xd841d149578d6a 0x8f611f823c931f) (w 0x2bfa4cbcc290ea9 0x79c1a4499f919e 0x131418a8afe934f 0x2bba4dac4ed1686))) (q (q (w 0x2c4c17d49bb842a 0xeb44a542fb807e 0x142c55884c917c6 0x2a641ba825d042e) (w 0xeb632987631162 0x1c6c13084130645 0x293a15cc3350572 0x1fcc44c43239932)) (q (w 0x4d609a80888ec7 0x22c610a836b06f9 0x26ba4e6c3391ce1 0x35ac40b842f032e) (w 0x21f44048043139a 0x22c43ff8b1d0ff6 0x15d400986af1ada 0x26be27b885290fb)))) (q (q (q (w 0x2be2123c353048d 0x1fa476149cd8a2e 0x275e74a898a939f 0x155c1a380750621) (w 0x7fc0aa81510112 0x216a03ac3bf0782 0x2d1c0a682850e56 0x22d41e2851710da)) (q (w 0xefa0a6c5ad1442 0x1e240fd82cd0bb2 0x29ec087415188c2 0x89c1c141558fe6) (w 0x3e444824347920a 0x23621c1c8c5126a 0x254434541e583ca 0x204476145578b26))) (q (q (w 0x17662ba8c2e8b5b 0x1a2e13d82c71709 0x4d2436c5e511b1 0x22d62cc80551b46) (w 0x197c3978a6110f5 0x27ca397ca2f0d7e 0x8544f6423b8476 0x266e4cd812090f7)) (q (w 0x27be46c8e811c29 0xefa0efc1df11b1 0x24024f9c8d907ce 0x390c38e49f9804e) (w 0x11f40958bce8e3b 0x15436689a10f56 0x328c4a3412b8b22 0x34c55988d893ff))))) (q (q (q (q (w 0x283e5278d36941b 0x236250ac4751955 0xc49a40e181c2 0x8b45998900943f) (w 0x1d946b287d89467 0x1f664928e430e36 0x249647c8d5911cd 0x6fa51fc7f31225)) (q (w 0x1f445ac41bf82b6 0x660cc80190fb2 0x24023ecca1f1201 0x34240df8f27156a) (w 0xbd45998d2311b2 0x299e292815f128e 0x2c3a538c44d1b2d 0xfc58c4a7d87b6))) (q (q (w 0x195437c86729507 0x114c22a8c7a9513 0x7ac2224a8d889a 0x29ec32087249527) (w 0x2ad61118bfc8e4b 0x243e4878179124d 0x16ce09e86010b65 0x2a32300c22f19a9)) (q (w 0x14a473f83590b66 0x11fa294c5090f6e 0x15e455445b38f56 0xe841408b8e924f) (w 0xafc4b24a8d873e 0x7c3ff42bd857a 0x31fa554c37706ea 0xb2c37a4ad38c1e)))) (q (q (q (w 0xcc620883308597 0x24ac49a84df1189 0x2b760f9891295af 0x2b8e0ff8a7b087d) (w 0x29963c485e314c9 0x268a587c27117a9 0x268e3bf87850f6e 0x2932588c3e31309)) (q (w 0x27ac3bc851d1c62 0x247c410847d127a 0x1ae44958013118a 0x27ac52c4b198d5e) (w 0x2c6428b891908fa 0x250435786a50512 0x28024f5c9350d6a 0x1a9448f865f0f22))) (q (q (w 0x24d435784070d72 0x28064a389eb1202 0x145c57c80eb0725 0x24d4500890f1236) (w 0x27ac4808091080e 0x1ad435786b90842 0xf647a14393928e 0x4c0af87a7118a)) (q (w 0x1abc1bc8b451256 0x279c47c490f9232 0xf944a38091121e 0x282c782490f9202) (w 0x40c59784730942 0x3eac323491b81d6 0x13f448d8a2b181e 0x157c2f985990ac6)))))))) (q (q (q (q (q (q (q (w 0x197c41087911302 0x4c46285090ac6 0x34c1ec88d88c8f 0x236248dc7a701a7) (w 0x1d9c38749819276 0x246c32387b11302 0x247c0af8013118a 0x57c462891b1da6)) (q (w 0x1ae4352892b0026 0x3e2448246478d5e 0x23e428c8a4b0e1f 0x355c4aa8e310422) (w 0x247c3c4865f1042 0x243c32386af0d72 0x3b0a48dc9470726 0x2d1448c49818482))) (q (q (w 0x243c32386af1236 0x349a1c9c9470726 0xe4c4a0464780f6 0x73425d43938d6a) (w 0x23f432f878b0be2 0x27420e6c7f309fa 0x12a432780571672 0x1fcc23e858d04fa)) (q (w 0x137a13ec4fd12a2 0x184c0d882cf18c2 0x1e2c357865f0be6 0x24020d8c93507ca) (w 0x16dc2dc8c610592 0x24d425d81b10c96 0x9f40e688c516ee 0x17c44a884fd11fa)))) (q (q (q (w 0x1ae435282890d7a 0x1abc32f89470f22 0x1fcc49583e50f16 0x1a720d8c6b9123e) (w 0xd4419587550936 0xb3e28088b88593 0xb2416b83e30a5d 0xb2639082cf0dea)) (q (w 0x1d54527810d14f1 0x1dec4cc8a530936 0x3c25d87210592 0x209c14481fd1412) (w 0x197c3c585f10d7a 0x197c3c585f11062 0xb26410855e821b 0xb2449a847d1b85))) (q (q (w 0x208463085bd0f62 0x26b450f42c98a42 0x1af400782c91202 0x2d1a164c78b0cbe) (w 0x24143d5851d119a 0x2440018baf126a 0xb6c5c240918d5e 0x257413f8a6b0e52)) (q (w 0xb2412080911202 0x209c3c582891256 0x12e435286af0cbe 0x1a940d8891f021a) (w 0x1abc1f286b9128e 0xdc42498e848123 0x6c622f8646821b 0xf02164ca7711b1))))) (q (q (q (q (w 0x117c271877502e6 0x38c425d84f50be2 0x25642398ec082e7 0x26843908553126a) (w 0x1a9414482c902e6 0x174c46c86af0cbe 0x5ce35c85c9123e 0x1b444d08eed1d9d)) (q (w 0xb5e1088380859f 0x1ca42c88d8b00bd 0x1e444dc851d1356 0x142450d8ece8657) (w 0x12ec19589350bf6 0x29fc74a82cf0362 0x197c48287b706d2 0xf9c0b941b18f22))) (q (q (w 0x172c46c891f0362 0x1a942e485d30ba2 0x13c20b9c6af0d72 0x27145318ae9088e) (w 0x43446241b18aea 0x4364a1821116e6 0x15d4167c4470a61 0x43410f8ae88657)) (q (w 0x6c446c85750656 0x2441f286a502e6 0x24447c892b128e 0x1d6c5318492821b) (w 0x6fc46c8e3102e7 0x6c63f984fd11fa 0x16340dfcb991269 0x6c42da864d0657)))) (q (q (q (w 0x172448c895109fa 0x6c63f986af0d4a 0x13f40b98a631d29 0x1e412b41738fe6) (w 0x26c422f87cb1a4e 0x196c56b84bb1c62 0xdc62f98627034a 0x29dc24dca7f1209)) (q (w 0x23641b888831d2a 0x23f4325858d02e6 0x254427e88990c9e 0x6c448f87f30512) (w 0xf94048810d1256 0x23e435286b90d5e 0x2461c989130122 0x25544c08a5f11f1))) (q (q (w 0x197c4108f89120a 0x2ce2086c5190f12 0xc49a80370b12 0x38c4610810d1202) (w 0x149432f8a311d2a 0xf94048891f128e 0xde35286b90d5e 0x3ad2048c1ed015d)) (q (w 0x1922086cb57132e 0x140c04486130a72 0x29ec5a885dd1106 0x1e2450487290e42) (w 0xf8c5bd41738fe6 0xdc624e87548363 0x27da1c9c7f30aad 0x129224ec6630482)))))) (q (q (q (q (q (w 0x183c32644df90be 0x1be470544f18b1a 0x14863f98c688a03 0x308a056c0ad0ea1) (w 0x26dc3ff82bf06ee 0x1ea40a643779002 0x38cc47d414d8f82 0x107620e8b6110b2)) (q (w 0x155e1b087f31525 0xd0a2e5c615128d 0x13945a446138126 0x17cc07586330246) (w 0x1b04605847d1222 0x2992323c5890a2e 0x295425d81450f0a 0x30842c984630d8e))) (q (q (w 0x36b433a465b8f12 0x12fc26186788deb 0x2ca42578cfe8987 0x1b0c09644af872a) (w 0x28f4463478586ae 0x1ae414c47b1927a 0x262446a847e8f83 0xd061a088d890b3)) (q (w 0xc2a42fcdd51769 0x11cc02848839212 0x333438b891f088e 0x3a028c6a70172) (w 0x239c0358129173a 0x236448f887d1662 0x1ae00988c51b52 0x9360948b9d0499)))) (q (q (q (w 0x65c534831d0f81 0x239c77f833b043e 0x1444a0806b049a 0x73c51280890116) (w 0x1c4c395873b0e82 0x216c3f288cb0de2 0x36a446c838b0f52 0x20ec00988c50be6)) (q (w 0x28744a383d51192 0x217c6624051920a 0x62c035cb3316c6 0x57c46480511202) (w 0x2c2c49583d51076 0x23146d488d91e26 0x2c2c482892b0026 0x36a47d2405191f2))) (q (q (w 0x3b6c4958013118a 0x254c54f418b91f2 0x34bc03541cf8f52 0x73c480406b87aa) (w 0x57c464894700d6 0x23140c583d51076 0x14449588f90026 0x2ac4622887080a3)) (q (w 0x3b92035cc2f0702 0x1a6a0afc9df03aa 0x62e35d86610e42 0x5163c484b70289) (w 0xe820e7c1bb02d5 0x4f2054c39f0152 0x59e0b3816b00c6 0xf243838e1703e5))))) (q (q (q (q (w 0xf5c46c83d50842 0x23641ea8f12849b 0x93421083c907ae 0xc763838e16849b) (w 0xbd43018c1b1801 0x247c49a861517fe 0xbd62ae85850ae2 0x49412282270c25)) (q (w 0x356c18b8385158a 0x291a122c1b9049a 0x24c1c2811d0462 0xdb418b840b0686) (w 0x46c1bf842f06d6 0x93417a89471e66 0x160c0dc80131256 0x10d438882450ae2))) (q (q (w 0x24e4a081b9049a 0xcfc19b83671a79 0x10d46ad837f14be 0x210a08dc1b9049a) (w 0x241208ec583049a 0x2364009892b063a 0x1552049cb0b0126 0x9163d781110c2e)) (q (w 0x24e04987111281 0x16142c1865b123d 0xbd604980131256 0x20ea1e4c611128d) (w 0x2e244a343d5849a 0x2364204811a87af 0xa243fb411b85ea 0x541b58859029a)))) (q (q (q (w 0x241413789010cb6 0x210c1c2837f024a 0x46c4648d0b16ce 0x23640dc8409128e) (w 0x1e243368117049a 0xbd4009892b0126 0x4c18e892a802b 0x35a208dc0151db6)) (q (w 0x1dbc4e38ae1080a 0x28546a2854b063e 0xf5435682f5049a 0x47432d891f0046) (w 0x46c009892b0126 0x10ac6b28d68829b 0xe141bf885f0eda 0x1ab40a6811901ea))) (q (q (w 0x8c1ea824d1192 0x196c48f803b0236 0x4c4958093023a 0x25a467e89008233) (w 0x1e2428b85871c2a 0xfc08c414d8bca 0x53449a8475092a 0x5417a824d0d5a)) (q (w 0x24c08e865b123e 0x240208cc0131256 0x4c495872f161a 0xc7679788e684df) (w 0x251c0a6893504de 0xbd4126811910b2 0x47432d811b002a 0x466009892b0126))))))) (q (q (q (q (q (q (w 0x348408eca5f1209 0x24c22384690232 0x466009892b0236 0x84447386c90d01) (w 0x385c1c28f2f0cc6 0x24ac0498789049a 0x46408d80150026 0xce41fe842a802b)) (q (w 0x28bc29f847e8127 0x3dc1c64119953e 0xa845ab411b8ae2 0x5e60bc892a829b) (w 0x24f2137c585123d 0x208466c42a18f56 0xe3674a84f885eb 0x1f2a1eac3e3158d))) (q (q (w 0x9c70943fd8d8e 0x102e3c68ea28813 0x12f2215c7751199 0xd5c14b436386c6) (w 0x12f62bd8bc4852f 0x23f227cc6c919d1 0xf8c17f454b8d76 0x5763d1815c85ff)) (q (w 0x2bd201bc34d006d 0x92c468434d86c2 0x4a636481288bcb 0x1af2027c04f11c9) (w 0x8fc34546038cbe 0x184e3c58b468c23 0xc9230ac7c512e9 0xdd43ef43258aee)))) (q (q (q (w 0x16162c28aa28c2f 0x17d2345c50b1ae9 0x197c47f45f58b32 0xaee32c82ba8d7b) (w 0x19da0a8c23f02a1 0x208454646598f46 0x14063dc85008cef 0x73a290ca5b0a41)) (q (w 0x1e7458b41cf8ba6 0x1c1e2c1888c8de3 0x32ba2a9c6bb0aa5 0xcfc02047118f3e) (w 0x125e08c84968083 0x61a1adc31906b5 0x9c49841878312 0x1cbe3c488f68313))) (q (q (w 0xd1239dc79f1429 0x1eac3d843458fe6 0x1e7e2bb8bf08e83 0x38ba3d8c01510e9) (w 0x1e443e947b9882e 0x1f2e3c589168f83 0x46a3e9c57d14f9 0x15b45db411b8f46)) (q (w 0x1fde32988968fbf 0x182a09cc3d30271 0x1ae43f6460b8f46 0x9ae13589d68f47) (w 0x144a0ccc79d0331 0x15ec17d451394ba 0x15ee2c489a885f7 0x251a3d4c7a9128d))))) (q (q (q (q (w 0x1efc4a347bd8f7a 0x1e963d289468f7f 0x251a3f6c7ef128d 0x1c8c4a347ef90fe) (w 0x1cae39589468e47 0x251a30fc61f128d 0x1cb44a3461b8c36 0x1fc63f889468e5b)) (q (w 0x251a30cc619128d 0x1f8c4a347e78fce 0x1f963f289468fc7 0x251a3f0c7e1128d) (w 0x1f2431347eb8fd6 0x1cc63e487308c4f 0x1f1a310c7c90c41 0x1f2431447c78f92))) (q (q (w 0x52e0a588d88c53 0x23620b7c16f11b1 0x53c46c4147828e 0x1e603c88d8829f) (w 0x236203dc07b11b1 0x32c46c407380e6 0x33606688d88197 0x2362062c0c511b1)) (q (w 0xf9c46c43f187e2 0x7760ee88d887cf 0x23620f0c1e111b1 0x5b446c417f82fe) (w 0x37606e88d882db 0x236206fc0df11b1 0x1dc46c40d181a2 0x1c603888d880ef)))) (q (q (q (w 0x23620e8c1d111b1 0x60446c45df8bbe 0x55e0ad81568303 0x17aa03ec15b00f9) (w 0x56c07345eb82b6 0xebe0ad83ae81cf 0x17b20f7c15b03dd 0x56c0f845ed82b6)) (q (w 0x56e0ad83b883e3 0x1c421dcc6cf0fdd 0x1f2638987ef0ca6 0x18ec3ab83b90eb5) (w 0x1cac3f143b98b26 0x210e1cc88528c77 0x69a42cca571ded 0x1864044485b828e))) (q (q (w 0x21d600580e690bf 0x11fa43ec2591775 0x1cb43f086a30b96 0xd45f346658cca) (w 0x1aaa01ac2f7136e 0x15bc24a42f78682 0x1b04145449588ea 0x17cc07584ce8517)) (q (w 0x1cb63ed83808adf 0x2e923edc5910905 0x161c16285cb0af6 0x2aac11b487f8a2e) (w 0x1f5a11bc27100aa 0xeee3db83bb10c2 0x205c4db82011975 0x28605085048faf)))))) (q (q (q (q (q (w 0x21861b081dd0889 0x1754032844b09a1 0x1dcc34f40658df6 0x199c3c3469f8eee) (w 0x128423884a8911b 0x21c16c815288e3 0x6940d041538972 0x225e1118ab08343)) (q (w 0x14d44464899889a 0x1e943f148b98f1a 0x232e3f787ed118f 0x1efc466c7bd0975) (w 0x247a46ac8cb11a3 0x36c46289410796 0xccc47383f10bd6 0x1f9c3ba86190712))) (q (q (w 0x124c527814d0fc6 0x1aec36088d509aa 0x5363f787ed0f4a 0x11fc27a84e10ea1) (w 0x1efc3de861f0976 0x199c3f187e70d32 0x1fb43d28a4f14f2 0x23443f148d98fde)) (q (w 0x1fbc0a688d909aa 0x11020a6c7a50fda 0x190422148d987e2 0x10f41f885ed11ef) (w 0xc8421e45ed8eb2 0x2142828b451cca 0x1e342ee888d0506 0x16dc25c87590ea6)))) (q (q (q (w 0xfc421e45ed8bda 0x23dc2f685eb11fb 0x2a0c49a45eb8eb2 0x17b64d288c5123e) (w 0x24044828a9d1269 0xf8c1df48ff918a 0x13f436084aa921f 0x245e1f889849223)) (q (w 0x3ce248dc7a90fc9 0x16dc26d80d70c26 0x3182498c7a90b72 0x283a49ec78b0cbe) (w 0x283c08381eb034e 0x138478c85ef0b76 0x254e39587e6928f 0x1fcc221884f0c72))) (q (q (w 0x24676811492b3 0xe747aa82ab00b2 0x213c0f681d904ea 0x26261b087f30886) (w 0x265e36182790559 0x1d6415a850300b1 0x23444ff84ba9343 0x1fcc4de49a998d6)) (q (w 0x17ba4d5c6cd09fa 0x155e2ab83f101b6 0x90a46cc1e511b1 0x19a4dec24b1cca) (w 0x31c02480db186e 0x244a4f3c2b51736 0x3fc48049eb82f2 0x16d425d49ff91ce))))) (q (q (q (q (w 0x177456e4a018c9a 0x282637184e10976 0xd52500c55d1401 0x250438285b50bea) (w 0x24ac0bc872b0fde 0x3a5450487350dee 0xd5650480db1226 0xd54504c3211309)) (q (w 0x1ccc4de89e686ab 0x1fba505c7390dc6 0x28561c5871313fe 0x244c50dc3d90549) (w 0x28562928a15143f 0x240250fc525143d 0x17bc50a8a1f1262 0x1b8c1aa8e651416))) (q (q (w 0x1b8c147852509c2 0x19342c781be9263 0x23640f585ef0b6a 0x1cd42e485251262) (w 0x24c627087370e72 0x13844988c011255 0x138460049318dc6 0x256250ac6e31417)) (q (w 0xe744ff47398e72 0x1c4c398832f1cbe 0x25d43d588fe943f 0x1e2c50f865f127a) (w 0xd5473280bd0e72 0x24c425d85b70b72 0x289658884e10dc6 0x1cc450082cf1a8d)))) (q (q (q (w 0x1e2c39b85c914f6 0x289407382551256 0x285439a84bb0bbe 0x13841aa8e651262) (w 0x452167c7390dc6 0x3fc50f89011ce6 0xcbc3948e5f11ce 0x289439c82cf010e)) (q (w 0x13841aa8e650e26 0x2312167c9310dc6 0xb3c56e42938526 0x3a52167c931142a) (w 0xd560bc82a507b2 0x1b9c3c6853518c1 0xcc239aca0b0dca 0x276c3ce89050f6e))) (q (q (w 0x1774043886d1a62 0xa0a198c2cf1202 0x1b0c0a683311172 0x1b9c52989cb0e8e) (w 0x1cd450586e90732 0xa0e548847e829b 0x1b94373878d0d82 0x17aa198c14d1416)) (q (w 0x223475e45eb94f2 0x1cde3c6847f0a2e 0x244439cc0db00ad 0x2744005888d0a66) (w 0x1cdc4d585930bd6 0x13840a683310d36 0x1e342ee87f3059e 0x1cd450586e50dce))))))))) (q (q (q (q (q (q (q (q (w 0x274439c84a8829b 0x17743f984fd0b26 0x24042f688e68663 0x1cd4005833101b6) (w 0x1d62198c6970f56 0xb3c1988a7911ee 0x19e2198c7350fe6 0x239c37b8941006e)) (q (w 0x83c4888211088e 0x38c06d800f00ae 0x1a7423f859313a2 0x17743f982cf0662) (w 0x282c37486e50e06 0x3af201bc14d0f56 0x2e0c2df405796de 0x250448289350446))) (q (q (w 0x240447386f7118a 0xdc35280db121e 0x5343d587a500ae 0x1ba41cc86e70e06) (w 0xde06787351416 0x1e2c6a380251341 0x26f473289e7056a 0x17bc32084b90b56)) (q (w 0xd844d588d90eb2 0xdc3f982cf09c2 0x351c0168bbc80af 0xe1c32f878b029b) (w 0x16ac22285ef09b6 0x13843a5864111b2 0x167a198c7f3006e 0x16e44ba864d0f56)))) (q (q (q (w 0x1e2c2f780e70b6a 0x1c0c270828f0cbe 0x2f2401b82550552 0x197c0a687f30662) (w 0x247a073c0370f16 0x536473894114de 0xcc43ac849301ce 0xdc49582cf0dee)) (q (w 0x22f202bc0570fe6 0x23fa073c7610af2 0x12ec2dc85b7127a 0x26a44dc8b11039a) (w 0xb3c27087030cbe 0x17bc48b42a98d82 0x1d6424982a909b6 0xb3c27084fd0d82))) (q (q (w 0x247a154c0370fe6 0x1bdc198c9411c96 0x24ac15480570d76 0x1bdc2484037806e) (w 0x1ab448f4057806e 0x844d042a9806e 0xd84364824b0602 0x367460644458fe6)) (q (w 0x4844808e370f5e 0xfc17d8cb3196a 0x14ac49a876b11ce 0x247c2ef8bdd1732) (w 0x1e642e488c51c62 0x15c74a82a9088a 0xdc167852501ce 0x25044b9870480af))))) (q (q (q (q (w 0x2622154c6f71c62 0x104466942fb8422 0x112c09e82fb1202 0x24144ed86710f6e) (w 0x7c368821b1622 0x1c141db86531492 0x250448f84bb11ce 0x138437b88c51c62)) (q (w 0x24ac2ee886d0552 0x279a02bc03700ae 0x136c4de82a98d92 0x13841b085570972) (w 0x25cc4a042fb85d6 0xdc37b8e31076f 0x15c17d88e705d6 0x24147318900888b))) (q (q (w 0x16d42ee89470923 0x23b417d88e7088a 0x15e01b87f300ae 0x1bdc17dc3b711cd) (w 0x11141cc84ba888b 0xb3c4d5803709c2 0x2412222c65b0bba 0x241c49545339cc6)) (q (w 0x29ea2abc5c90bba 0x167e3f9863912a6 0x121a2d5c7a90fc5 0x28622dbc5cb058a) (w 0x20f43ff82690a22 0xc7c38f822f1152 0x11d43888a4903f2 0x16dc49a856d1c06)))) (q (q (q (w 0x231c24086530f26 0x1b8c63586f7123e 0x138473286d10dce 0x9a62ee87051282) (w 0xc7e2e582c50fc1 0x25c433c848b1635 0x1f8412c85f30536 0x15b44b987a50cca)) (q (w 0x88c18f89350f2a 0x1c144a086e70dc6 0x9a46d5891f0976 0x31ac27086f70bba) (w 0x15e42268ce484d3 0x247c4a0892b0d66 0x1bdc2e482690a23 0x177c1ed855684d3))) (q (q (w 0xb3c48f8e3111f2 0x24aa2abc2691d2a 0x15b61348e310bba 0x17242dc831f037d) (w 0x12ec2b6855718d6 0x9a6134870309c2 0xbea2abc4e11061 0x9a437b86c10d9a)) (q (w 0xbee12483990aae 0x239c42c86190fcd 0x15b613484fd18d6 0xe644a082230531) (w 0x1e9434d825907ca 0x31ac3ac83330dca 0x15b41db826909fa 0x92417d83990dee)))))) (q (q (q (q (q (w 0x3eac49542498aae 0x92612485dd126a 0x138412488d1063d 0xbee59e824998d6) (w 0x24ac2e48ac91269 0x167c278864d0aba 0x16d42ee84fd1226 0x7cc635826905f6)) (q (w 0xbec2da85dd0bea 0x31ac13482490e56 0x29ec27881be8493 0xbee2e484fd04d3) (w 0xcb468583c51209 0x16e416788f905f6 0x34aa167c5df0b76 0x6a4092852b051a))) (q (q (w 0x29242788c6f042e 0x1b043638941037e 0x239c27e84850d4a 0xd44134428d8afa) (w 0xb3c4d5828d0eb2 0x231427e86f70b92 0x9a62ee892b0526 0x144447c8a7d1d29)) (q (w 0x24ac073829300ae 0x92437b85c904d2 0x23e2134c5df0bba 0x9242e4805714fa) (w 0x244c74a891f0af2 0x17242888e951436 0x177c2ee82490dee 0xa340f58cc0851b)))) (q (q (q (w 0xd542da892b1226 0x9a412485dd0bbe 0x17742ef8355147e 0x39bc48042698492) (w 0x101c136428d9696 0x24e414c8c43059f 0xcec63e8ad11a2e 0x23e402b891307b2)) (q (w 0x25c43b68765131a 0x239c11189731532 0x1acc38282490f22 0x14444368941123e) (w 0x172437b82691c62 0x2c1c2d9899885f7 0x83c76143e58d86 0x2924108806911f2))) (q (q (w 0x23121f2c91f07ca 0x2c9c06d8901036e 0x1224245871b0a2e 0x2fcc3478671126a) (w 0x1e4435986531c06 0x1bc440b41b78f1a 0x10b42178431066e 0x10c61ec8407095e)) (q (w 0x1fdc47c821b036d 0x240417a80691492 0x244c1f282590862 0x1a648f86b30f22) (w 0x15c47c83db02e1 0x1acc43682fb00d2 0x1bdc2e4891f0a22 0x38c44a087050492))))) (q (q (q (q (w 0x1ba437286e30dce 0x15e27082690976 0x2e0c01b838111f1 0x88c35a86f712e6) (w 0x1b8c02b89ab11ce 0x38c44a084e10976 0xb3a01bc2690e0a 0x31f449c82991532)) (q (w 0x292421a81bd035a 0xf6435a82230676 0x23e43fa890080d3 0x6b606d82f502e3) (w 0x111c0d686a71571 0x138425d80550956 0x239c366859309fa 0x244c0bc886d00d2))) (q (q (w 0x1c147188941006e 0x15c37b824904d2 0x10d4173816a80af 0x24020b5c3d91492) (w 0x6e40b582f515ee 0x1a44738057118a 0x244c0bc886d07b2 0x12ec3828941006e)) (q (w 0x138412482691c62 0x1d5201bc5c90dee 0x258c01b87530c7e 0x1b0c17a8901080e) (w 0x178c2ee84bb0e42 0x1a676588c480af 0xcec21a81b91e66 0x15e436805711ce)))) (q (q (q (w 0x23e20b5caab141d 0x208406d8901166a 0x6de1468eca835b 0x23140d689cb08fe) (w 0x247c14c8259098a 0x23120dec2230d6a 0x11cc23f8a97036e 0x61c6bd41b7923e)) (q (w 0x126454d812308a2 0x269407b803f1686 0x6b44808935118a 0x1ad448f88210f56) (w 0x34dc46241878446 0x61c4e582591686 0xcf43ab84e5036e 0x247c11181bd0666))) (q (q (w 0x15c48987f30516 0x178c2ee84bb0e42 0x1b0c4e14187806e 0x15c489818711ce) (w 0x177425d8721006e 0x2c4448940578bc6 0xf6c4ed83d911f2 0x1d5a02bc86d00ae)) (q (w 0x1ef43f141878646 0x1c8402b8c6b0f4a 0x15e2f185dd0976 0x6b61458927123d) (w 0x24ac01b85c918d6 0x1fcc0d641b780ae 0x17240db81791226 0x15c495866d006e))))))) (q (q (q (q (q (q (w 0x247c29081be835b 0x1fbc0bc8913124e 0x172402b892b035a 0x14a478b40578cda) (w 0x329412e839f120a 0x1cc44ff868f065e 0x194c35387930e26 0x19b429281791226)) (q (w 0x24120d6cbdd11ce 0x974652896518b6 0xccc53a82991202 0x2f7447c81ad0eae) (w 0x1be437d8455158a 0x244c35389731392 0x88c336852502f2 0x1c4c26a41ad91ce))) (q (q (w 0x326425d89ff149e 0x24d40f584f11cde 0x15742be8563118a 0x244c3f9834d035a) (w 0x19b401b85c902f2 0xa3c29284fd00ae 0x172c4a985f4835b 0x15f42b188c5126a)) (q (w 0x2d44b241b798d6 0x332c14c86fb04ba 0x239c111897306b2 0x1d443ab86cd0666) (w 0x1a9c5ee8c6b09fa 0xdc0d681b700ae 0x2cdc23840b58b92 0xcec4ac8912836f)))) (q (q (q (w 0x1cf44738223192a 0x11cc19581b70d9a 0x6b405a87130e2e 0x194c353866d0b92) (w 0x2d629284fd00ae 0x23e453f89f31209 0x1c8c0bc8913122e 0x239c33686ed0dde)) (q (w 0x24141f38b00835b 0x23e45278a7f0346 0x79448b87570c9a 0xcec64a41a38fe6) (w 0x68a0dec22309fa 0x68e4738525035a 0x194c35381bd1226 0x6b636688e709fa))) (q (q (w 0x77c63585cb0c99 0x6f64898add02f2 0x1b340d684830346 0x6b629284fd0cda) (w 0x120c0de834d0345 0x19b401b81ad036e 0x12e42f784fd00ae 0xcac29280b5096e)) (q (w 0x1c9422140b58b92 0xdc64a81a38666 0x164c27e86530d4e 0x24ac2f185dd0976) (w 0x1fcc4738223016a 0x247c0d6c0570906 0x6f653188e6836f 0x24ac35b80b5123d))))) (q (q (q (q (w 0x239c33681bd10da 0x6b42c98186837b 0x61e3f9803709fa 0x1c4c0c386b1123d) (w 0x239c111890113fe 0xa7a0dfc8c500ae 0x178c2ee84bb0346 0x247c55a803f1256)) (q (w 0x88c35a87f3006e 0x68e462805711ce 0x6f447c89c1164d 0x61c25d86ed0dd6) (w 0x145c2f185dd037e 0x68c05a81ad1256 0x293c56c89fe830f 0x16640db8c991cde))) (q (q (w 0x1fcc01b848509fa 0x2e920d1c057030e 0x145c31b8a4f0212 0x1c4c49a87510ea6) (w 0xdc48089ff127e 0x1b3c48f88e70fe6 0x283a0d6c5950cda 0x16540d6805b80b6)) (q (w 0x68c48f8ab51256 0x61c0f588e700ae 0x16e0f5805a830f 0x16a0d1cafb1269) (w 0x1fcc595405b804e 0x37ea0dbc1eb035b 0x93450341bd8a76 0x6fe0bc82a5078e)))) (q (q (q (w 0x24a448041df81b6 0x2312146c40704d3 0xb9e0dc82cf81b6 0x5a11cc2391abd) (w 0x8e476142f58df6 0x101c19989010d9a 0x384173842f086a 0xbee1e388f285cf)) (q (w 0x3532173c17905ce 0x3b0c092811f03ee 0xcae17d842e8647 0xf9646281b901c1) (w 0x5e406d81790656 0xbc462481c28657 0x101c200828d084e 0x5e43c6832b0846))) (q (q (w 0x70e173891f1282 0xbec21a81df07c9 0x21220e1c1790386 0x6e42c242e79892) (w 0x1b5438042f181c2 0x5e00b86790cea 0xbee32984831929 0x2942195c6ab1d85)) (q (w 0x164c3c18d210bc6 0x309479582e687cb 0x5e446280e10372 0x70e0ef81c311ce) (w 0x10cc1ec854f0685 0xbc446241df838e 0x1fd41a142e781b6 0x24041b386590f72)))))) (q (q (q (q (q (w 0x10b419980971206 0x1541268791085e 0x1acc48f812b126a 0x1a9c2108015118a) (w 0xa3447c86b511ce 0x4ae35a86a711ce 0x3e7a200c76d0605 0x181c1a14423849a)) (q (w 0x34fa020c0410fbe 0x247c440822d046e 0x24a43298d9d0082 0x10bc21680970192) (w 0x108c4738a9f0f22 0x4ac4b489010a4a 0x23e400a88c5049a 0x3242608d3e8083))) (q (q (w 0x25e2928881045a 0x25c3ef87d10e21 0x2a7c020828d0ca6 0x25a4480842311ce) (w 0x231465089050256 0x250447c824d002a 0x271a020c1790386 0x194c70187110e36)) (q (w 0x7841f3843a812f 0xd7c075884f19ae 0x231467683a11682 0x346a095c7af004e) (w 0x8745238d690b02 0xc6c0c8878f06fa 0x24141cb859d06d2 0x232404b89350256)))) (q (q (q (w 0xe2c01388c504de 0x121414480411226 0x8c4a086530606 0xd9c1344097860e) (w 0x11da04bc09706fe 0x240432986910006 0x247c6ec8f5504ee 0x74421d41c384b2)) (q (w 0x8c36682ad0386 0x1e3c1a98211123e 0x52c00741c3845a 0x3c0a583c0846f) (w 0x1de3c780770d56 0x10ec53d87b10385 0x1d2413a886b118a 0xe3c4808805004e))) (q (q (w 0xda41b3836d120a 0x8c410e835306fe 0x25c1c28913045a 0x240204bc9410082) (w 0xa36013827793da 0x2d02213c3e311e5 0xef2218c2750de6 0x3340b6800f05a6)) (q (w 0x21404381f101be 0x84436182b482db 0x156c4f680590902 0x287400189350af6) (w 0xde4072851b0bce 0x24040ce819f03a2 0x2240cd89fb0766 0x1b0a238c43b02da))))) (q (q (q (q (w 0x8415a82ab1212 0x66c1de84710056 0x10ec0b680890766 0xe2c14386c28337) (w 0x14f47aa85a08557 0x27f43b987af02ea 0xaac480874d0742 0x6a42c1811f01d6)) (q (w 0x383c5c8816d118a 0x20c005802d0056 0xdcc5ae8310805b 0x34843e1890105b2) (w 0x179c05e89fd077a 0xb4072800d017e 0x5b40cd809f03c2 0x55a016c43b06f2))) (q (q (w 0xb4c1de83bf0f8a 0x32469f8acf03aa 0x10ec68c802d03ba 0x23cc47c83611256) (w 0x2b0c66b402d9256 0x241205ec027118a 0x372c1ed83d1134e 0x3963f88442817f)) (q (w 0x234c400808b12f5 0xda401181910636 0x2fe01388e7017e 0x2fc3f681e70885) (w 0x2fe4d389050926 0x55e3f787ed0fc5 0xd940b6c7ed0885 0x94c1ee806c82eb)))) (q (q (q (w 0x1a6418f847e80db 0x24141fd89128323 0x11dc38b419b8706 0x79e189890483ab) (w 0x172c3f242ab885e 0x2a2c30b8be48627 0x4f43dd8dbe8707 0x139c03243dd92ca)) (q (w 0x11ec582891e80cb 0x343c4328935139a 0x3dc075839104c6 0x247c4ab8af887f7) (w 0x3dc49a851701d6 0x1e8c7ba8d7a88e3 0x3bc07980f70536 0x6ec07040f3807e))) (q (q (w 0x23e45e3829d17b6 0xfc07982270452 0x1aaa114c8e708e2 0x24040f38407143a) (w 0x1b1c231856488e3 0xcac506892a88f7 0xf1c12688f90913 0x122679a8488895f)) (q (w 0x15fc21a88cf0685 0x135606f800e8983 0x13040e0834108e2 0x162c73381050be6) (w 0x2874257848900a2 0x2a7c48081e7080a 0x25040208935058a 0xe740ac87ea88e3)))))))) (q (q (q (q (q (q (q (w 0x23e20acc7a915fa 0x2874257848912d2 0x1c4c0ac890103ce 0x380c23a82590e2e) (w 0x2e4336804108e2 0x359424284810afe 0x56635387930ca6 0x11c650e8f350655)) (q (w 0x79c244c7a91259 0x7cc00a88f908e2 0x239c05c8159118a 0x1020acc66d0082) (w 0x24b43be87a913ea 0x292417a89c8895f 0x2bbc00d812285eb 0x218c17a821b045e))) (q (q (w 0x6e009833f176a 0x160c00d857301c1 0x3e644a0401b838e 0x101420184710036) (w 0x12bc48081e7080e 0x23140f9801511f2 0x20b4643401b923e 0xcfc40d82fd0a56)) (q (w 0x2c0c21a84050806 0x24ac0e085d3085e 0x240217ac0db1e32 0x24ac2ba82f51e3a) (w 0x180472542f581b6 0x173c558852d0a1a 0x15e4493844d0d66 0x2e6c154891f1282)))) (q (q (q (w 0x257c06d892b1e32 0x142409842a9818e 0x11342e4852d0c92 0x2ef2098c579124e) (w 0x25042918c370d92 0x75c2fa891f0262 0xaa452b834f0c32 0x24ac06b837918d6)) (q (w 0x4c6063895f01b6 0x75e2c786191265 0x286c06982f50261 0x2402069cf1901b6) (w 0x1e543cb8131953e 0x244c1b082a885eb 0x1efc3f140d381a6 0xafc3708715058a))) (q (q (w 0x1d143b58965120a 0x2f7437b8e310e66 0x7ec617852b15e2 0x27142238449089e) (w 0x1e2c1208a6d0d76 0x35c063800f03ee 0x244c2e98b99126a 0x36c49585751dc2)) (q (w 0xaa678c80d311ce 0x2ef217ec6b91131 0x148c61b82410552 0xde448f82fd1282) (w 0x239c06b80c7001e 0x36c495857501a6 0xd3e2b48d388553 0x1f92201ca5d08b5))))) (q (q (q (q (w 0x1fcc326445b8f7a 0x41c42d44af83d6 0x13060a383c0820f 0x28741fb43418682) (w 0xd0650e834089c3 0xe7a238c40708e1 0x1ea41d044f18176 0x14a60f080888a47)) (q (w 0x10fc0e884ef0879 0x153e3d480a88a7b 0x2e522abce4f11a9 0x51c04445658f2e) (w 0xb142e045698782 0x15b650e87e70fc6 0x13bc04481e10881 0xd061f884e10682))) (q (q (w 0x13860a381e518e5 0x15ce38980ff0fdd 0xa742c0c7b915fd 0x1864507459f9af6) (w 0x10fa2d9c7ed0fce 0x16e63f683f103ba 0x246a080c101099d 0x9945f144cf8792)) (q (w 0x16fe0a783c08b77 0x53c0c083050779 0x26e405d83be860b 0x170623e87770d3e) (w 0x1ffc0d4824f17b9 0x85462f8801164a 0x160c08b8be9044a 0x297472e424f8a4a)))) (q (q (q (w 0x174c6028ae915e2 0x160c66b8023030a 0x179e12689688b9f 0x2dc22f5c4930881) (w 0x96439d45ed8b96 0x1ea4291839f01d6 0x181e085887e8a47 0x109430bc6190be9)) (q (w 0x2d0453d434b8696 0x10c453d46378f52 0x18fe01384610a8a 0x19063f686c10aad) (w 0x16aa31dca1d0c75 0x238c25d464d943a 0x89c35a8a708cb3 0x1994533891e8ccb))) (q (q (w 0x9341138e6d1256 0x23e2332c9411226 0x19947a1467981c2 0x2adc25d466591ce) (w 0x30fc2e583c908fe 0x1a463d28c6b0c92 0xa6412c8a170d45 0x1fbc348858f08fe)) (q (w 0x2ad422680570f4a 0x1a4611186b5123e 0x166427e80b50c9d 0x24aa348cc6b0d22) (w 0x5446246979cda 0x24ac070869d91f2 0x199633289130526 0x276234fc33312b5)))))) (q (q (q (q (q (w 0x1a8e46280150026 0xc7a30bc0870c2d 0x1c141dc46a58f06 0xee630c83c9084a) (w 0xc7a212c8430cb1 0x7ba32cc7bd0e46 0x17740d086490156 0x306c32c84bb0f7e)) (q (w 0x172c43f85170b0e 0x11741b984e28157 0x27c21287230976 0x13f40cf81ef0792) (w 0x13c41e2409f8db2 0x10963d48a1d0c9a 0x266414584dd1cc9 0x1e943f786c11222))) (q (q (w 0x138e1e4864489bb 0x4d2124c2490e0a 0x4d62b187950e56 0x1372278c24910a5) (w 0x96417dc03105f6 0x88c19d8299053e 0x13f430b813509e2 0x24d457d891f0b32)) (q (w 0x1f9209ac9410d6a 0x13762e582c5143a 0x1c1425d8109135d 0xc7c3c187bf0aaa) (w 0x19642c785cb058a 0x2dc42fa84808213 0x1c4c39587ef13fe 0x44a278c58f0b96)))) (q (q (q (w 0xcec34885550216 0x13c418f81090f06 0x4d416285cb0b1e 0x31ac49589131282) (w 0x244c4958013118a 0x25045a588f88227 0x19344b58904826b 0x313436c431f98d6)) (q (w 0x1cac3e48c0f123e 0xc7c278cc6b0e46 0x4d44808607126a 0x199447c893b044e) (w 0x36c4a089130226 0x3cd442441358226 0xf24475809e863f 0x306c6008644813f))) (q (q (w 0x27e2c984fd013e 0x178c61f88e303dd 0x1f9c46886190772 0x4d408986650fc6) (w 0x21241e382aa83df 0xaae46281b9063e 0xa2c36086f712b5 0xf2c48f81db0f4a)) (q (w 0x88c35a89010ae6 0x31ac4a088c50676 0x4d4089869d0556 0x7ba0edc6651226) (w 0x247a0edc1db0f52 0x76c39187c9013e 0x44c33280ab126a 0x27e6358941026a))))) (q (q (q (q (w 0x164c27e82fb053d 0xf2c14c891f04b2 0x88c35a88c50156 0x27c635833b1282) (w 0x19944898113026a 0x9e4583409f91ce 0x4d611689ec8227 0x2fda0edc7a91681)) (q (w 0xd5c2cc84fd0492 0x7bc57d891e83df 0x22d454f4249926a 0x92449542ab981e) (w 0x31ac4958013118a 0x7a60f48c708493 0x1fbc044848103ad 0x7bc08481e90e56))) (q (q (w 0x924635858f0b96 0x23144a0809f1226 0x426489892b0026 0x75e47c87671dc5) (w 0x44a0b8c0d302e1 0x12145fe87c908fe 0x185c2418a228227 0x44c48f80550546)) (q (w 0x24d447c822d18d6 0x39d451e865c8227 0x113423f82e904f2 0xaac48f41e9890a) (w 0x1ea408981db03d2 0xbd449a856302e2 0x44e4a08913013e 0x44c29f8a9f02e1)))) (q (q (q (w 0x24ac489809f1282 0x24ac00988c50212 0x179c47c41099226 0x36c08441139226) (w 0x13c43268eda82e3 0x25044808a9f18d6 0x5c408988f90212 0x1912089c8c51226)) (q (w 0xa2c42c80370c32 0x5c627e8c6b0fde 0x7a61c5847103cd 0x42408980150cf1) (w 0x1a843d241ef9226 0x66c50e87e30fce 0x31ac08b891f0f92 0x24d407b85710f2e))) (q (q (w 0x120c4ce84a88337 0x164c36684fd02e2 0x24d42b880f70336 0x7bc0dc8c6b0156) (w 0x45c4a08109013e 0x2402055c9130226 0x2ac47c81718912 0x244c04f8113002a)) (q (w 0x29ec220409f8212 0x426190854e8157 0x16ca089c5e3187d 0x27c47388c50ae6) (w 0x7943c784408337 0x110c56f84ee83df 0x231448081eb0f52 0x66e0cd809f0fe2))))))) (w 0x16cc30c87430c95 0x7ac2218187141e 0x1fc44a0819b118a 0x19b813e))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(1,69825498636343),(3,220454363217924),(9,5704785945),(10,4362510361),(11,4059176649362115634484861586243761985324056601),(12,11601985131855335637184769679861059513225297756184),(13,51082724152840583100506175),(14,172883881101906699988429178998710203547673),(15,3726571090403085459461),(17,974901),(19,106115154387097),(22,869298094726258772),(23,108312969625746),(26,1182075624587606485546049188262887233419460633),(27,15906611296),(28,3837125451857222901777),(32,15301861441),(35,1787984580960362514),(39,900820541056557159),(40,116560312934465),(41,70125113921492577663877265),(43,995351599520677933),(45,7969894265883154653280),(47,8117522257818525302825),(50,3726679194389281349661),(51,574473397570472579474476269700),(52,14294614040),(53,2150192940044204434018775521992740),(54,69218567207305833075482668),(55,463903200232415267),(56,79724055724060),(57,112709673787420),(58,619041353202865438335719071788),(59,9224241334396658221084),(60,112709405286428),(61,112709404557340),(62,918811848412078109),(64,56628808704041),(70,257520848017082000808675057681),(71,16118715083659572337251583732801060893),(72,7121235925710293500000),(73,2398346977998631411744),(75,8412476475774549327925),(76,436900847076179985),(77,2150175606163239298660135277543456),(79,125357211500640),(80,941364485729394785),(81,756693258285949060),(82,797228950245154824),(84,1153056757490614455),(85,9445602263833278529632),(86,77380034168492422027870305),(87,6493974569610130817120),(89,38386973706857394091696156),(90,8154366159636503633965),(92,3800484196077745479725),(93,131403116503085),(94,74356059173763793182982173),(95,58337422993843657013297181),(96,117658147291287),(97,117661972979867),(98,10268860444),(101,12147908636),(102,14295392284),(104,10268745756),(105,99517144965165),(106,959372284014288949),(110,12147793948),(111,14295277596),(112,14295670812),(114,869291495844200544),(115,954873082366599253),(118,240186664045602386627245875222),(120,396364598112100371),(121,17282012686473387006223721306368696336),(126,16321753078515690612342788),(127,60480052191273),(128,1361016941573597111065029525869399548913951057230396801028),(130,9076770979995400216723),(131,67102282895142189979082780),(132,9445602261084834611244),(134,39549320097733549837842482221934747745),(135,1153027620029595692),(137,9445705860370549440608),(140,8449509606301105332326),(141,423386197419933721),(142,12482682925),(147,1112510068736827588),(148,1031424931324518553),(149,7932969249239809204312),(150,8560081976654650449964),(151,9076622334267246190724),(152,10268360758),(153,13423091849),(154,55529028624429),(155,507614962566603453970093580332),(156,38385682434772233886081037),(158,32039338390617948640468996),(159,311990209745625224853730820119),(161,257522056869060610790890029060),(162,1044961022799683789),(163,102815008776220),(164,4685752250888431706147),(165,102814740275228),(166,8412616109903254822957),(167,120409073868828),(168,71335072925421716334993452),(169,8080520683829939396653),(170,869297544097431596),(171,1126035159725883494),(172,31133566534268890970054696),(173,864795044786577437),(174,423386749323370515),(175,65289927228433716745543816),(178,7933059328927998353510),(179,2150163221926110022612908849233949),(180,1215534909826863055775326001372958301314326532),(181,869295344537772128),(182,106114684551294),(183,88521089064988),(184,959366237774659638),(185,591806673962089726149930041440),(186,106113610686590),(187,14429905043),(188,125358553686081),(189,905316444572622988),(190,1031441426146467884),(191,14832607260),(192,8117414157133414498332),(193,1099004214502015020),(194,38386973823950984403197977),(195,8154330167673459834925),(196,8449509611799603126368),(197,1108014716318695526),(198,61026586763311),(199,454917443333496837),(200,42540367076656659825509152104693678176),(204,4685909894469521956895),(205,1026913082473709592),(208,9224362949183414722711),(209,117654522863689),(213,396347005858979865),(214,106114214789216),(216,1067482317256614069),(219,106114214731872),(222,121509726716101),(223,116558501240897),(225,443760277518343758674583069845262558339100),(229,19042832368891128747065360),(230,574473396648049796948838629472),(231,3579051189255274700812),(232,106113677910044),(233,1153052361860161737),(234,12027772588649265938504),(235,810703462626418733),(236,106113677910112),(237,100617059377278),(238,106113677860892),(239,16118674461888172013969395020776841241),(240,106113677795356),(241,9445777926760680521824),(242,106113677393948),(243,102266795728959),(244,7859128162671179259948),(245,106113677860960),(246,106113677795424),(247,9445602257230838988828),(248,5940563244048148340765),(249,14228324417),(250,116561655931021),(253,9003074083389556687011),(254,1062977070777671843),(255,102816082649132),(256,1769974583719051309),(261,15235211427),(262,3984965149814424313933),(265,3800412115392084123673),(272,2393581855892524151776322548736036),(276,35394103090108855724064149988968685584),(281,454916894584643661),(282,9445795941158921568352),(283,842262201163087900),(284,8560113508450655608995),(285,70126146939164004134969480),(286,9003042552144851132460),(287,125905155678252),(289,99517145063468),(290,7969961829223414095968),(291,8449514115398290841644),(294,4362575925),(295,3772768372338461291498327674961945),(296,8560226109437931724809),(297,125905155432492),(299,6641584561993418833965),(307,31132127499067310207008772),(308,11342233654),(309,604183956225429970747971141660),(310,30829600855720030204313616),(311,13422501913),(313,92919941062758),(315,12214247460),(316,100616656707686),(318,4706086069572359507212711395901536),(319,100616522457190),(320,100617059360870),(321,75566866754952920877817958),(322,783718705347706983),(323,819750800901554279),(326,869287647083143204),(327,128657692295196),(328,14610042008051426533401),(329,12886147157),(330,2109588501919055090187249205354521),(331,1153047412648255532),(336,968384431072108646),(337,905332388095271008),(338,116556755902524),(339,117654254428189),(340,900819441544863789),(344,396351403905458184),(345,70124412945220525681082471),(348,4685936897922592776233),(349,4501492001575671291949),(350,27203635112165480195047428),(352,463924643527991334),(353,74355689883060562886500393),(354,16577650814),(355,96218744381484),(356,120409476784156),(357,75566645439072129009442860),(358,102815814148140),(359,14295670808),(360,129205167022124),(362,129205234262179),(363,11073396786),(364,1053937981793255469),(365,1053944579064422445),(367,8633923006041561448493),(371,959366231331708969),(373,869294244153262124),(376,7859128167069359874073),(379,1126002722118926364),(380,12913288357932669026327),(382,3726638666390681526313),(383,1153027620029767849),(384,1031423832282701960),(385,3837377684774920298501),(386,586850077621869738736597958684),(387,12214304821),(388,8707709976289287110700),(389,8707655929794820931628),(390,8707709976289286914092),(391,819703516531785753),(392,8707709976288884260908),(393,9445859000900492705888),(397,4686004452467564494895),(398,92363339243565),(400,106115557138476),(401,527417163875865309062518538265),(402,436895898468065305),(404,131403519107230),(405,9224331406942049574956),(408,125357748224085),(416,77378373740821363644792860),(417,1807988108998335512592),(418,70125888882923499357519968),(419,837725059585220637),(420,7121285486198257819692),(421,77378668843675153561550892),(422,1062960025931423840),(423,572010485164728400),(425,106114751733804),(426,1067469668442710045),(427,11879653420),(428,3837377681477190623237),(429,38085258972453684080091166),(430,963858841145106578),(433,1153051260469190801),(440,71939794175218854493814921),(441,15906480172),(443,1360467971391342600104274465262375585578090500),(445,2213811968422510280721),(449,2393574423717377751886566114197529),(454,135805055344684),(455,106115556130860),(457,8117526769666704064608),(459,12482682909),(460,15906725932),(461,797228950245154852),(465,6752301057427691470873),(468,8449568162992671047782),(470,20273120517575859696745923714935496739),(471,851282596234371101),(472,604186074244249558057103949956),(473,846779546565091487),(475,1026880095580954665),(477,172883049766430054412681297710583233306628),(484,122610244370528),(485,3726571092053426774041),(490,1031430430090764457),(491,1126035162745782367),(494,17613812560802411215031221455461433348),(496,7121258456904314716204),(498,9261364520422752084064),(499,106115557187612),(500,292766415063457833),(501,4706034071859358017217975279681561),(502,69218419556781605782618156),(503,8560158544446459281452),(504,106115557138460),(505,125905423892524),(506,1107986119552925721),(507,1126003273486426156),(508,129205234262060),(509,2375189994202629604357840425687670670489690116),(510,125907840344228),(511,35738087579677),(512,3837377671029682757637),(513,21103969179243074370800930443997315144),(516,8560190076241860485289),(517,8117540287063797440674),(518,1783460091014864912),(522,1103488024128643116),(525,19345137664825822487494672),(526,171519594190328402101925363156717838516242),(527,454916894383218724),(529,55529699713065),(530,9445575239485258448941),(531,959372836052836521),(532,8338770590665645785251),(533,138004078862523),(536,6936818045462169067672),(540,99516675203204),(546,71637009232424592725155936),(555,572010482681241625),(556,30226724546072329909936153),(557,1153056760309465214),(558,1053962173867958469),(560,106115557187628),(562,131403116462125),(565,1044961021389742124),(573,1031441426146566188),(574,118210990497894),(576,13423403111),(577,14362927207),(579,9076798001594171441248),(580,959367338091946110),(582,56826413396897592673140780),(584,837769594772709417),(585,12953460780),(586,31435871731112847029248008),(587,9003042542248374116454),(589,102258138521641),(590,8560320691627378516131),(598,32439284441117),(599,8191327260608715497568),(601,222658218901580),(606,414377899861417989),(608,1126003273486295068),(609,468429892020183076),(610,328789163828871193),(611,869298093518225504),(614,8449599694789079015577),(615,9445858986054938247264),(617,77380255538428507475165389),(618,117108861190172),(619,8560320698775345209508),(621,130307430506541),(622,1153039714657222752),(623,70125556787483128968052839),(624,77378373745328263753629724),(625,77379370009135778993520736),(629,262470491963635310554046103580),(631,106114751643692),(633,114912724066400),(635,14027432032),(636,1099007517064077481),(637,30240126869509),(638,14027399264),(639,1071974371340607590),(640,4058765636908144353325),(641,14026940512),(642,941364485729419361),(648,1026937276695674972),(649,970583378696047932070993559640),(650,14647120165776485146642),(655,572011034249224245),(656,8412683682045311631456),(657,55313005295306851551469641),(659,1031441426817515564),(660,869290396399943708),(663,9224218816400736805008),(665,837739356591939625),(670,1153027620095754268),(672,571990141984759850),(673,38387232132428803246161937),(674,869298093518225452),(675,91817744228407),(677,1153050712592744550),(679,1153027620096893054),(681,73753145997634154232348774),(683,77380034150456581161992294),(684,125907236102188),(687,4990047234985534171455083749498965),(688,125907034873900),(690,391843407506751513),(691,4990007617582793217391283436707893),(692,9224218816400736780316),(693,4685909894469454659609),(694,9445804925265344708705),(695,7933045818124619472919),(697,131400095686697),(701,9076798001594171465878),(704,314472435651596187740347285520),(706,40134926139417),(707,119311441764448),(710,119311441666144),(711,119311441272928),(713,119311307448416),(714,119311307055200),(716,119310501748832),(717,905316444841123884),(718,55529297059885),(719,1416257950665143408047516895960226247460585476),(720,977398780306587745),(721,977397680794959969),(723,436899197540237344),(725,1153058959533727870),(726,1098995419684708396),(727,1031441426146468003),(731,968391031161602144),(732,869294244153507868),(733,3800295021801772449827),(734,1108019663920160987),(735,1126020315983863836),(736,5071209061657797985248592377200685),(737,619044377583625480690409890002),(741,122609975935072),(743,314466089565797450434673319940),(748,6510305365),(750,121510733455456),(751,121510732496924),(752,128657692196892),(753,121510330736736),(754,8449514108801690968217),(755,4362526773),(756,3800358068347996520473),(757,1153027620096704556),(758,65289927250955012343316576),(759,995415378645057565),(760,1099004218328064201),(764,160630891546948053393114602613965475487760),(766,4021719004379605180441),(768,4021845121112090124306),(769,9003042542797995417702),(770,905323042246434860),(772,2393470426779775550215495604109316),(773,217903744187074328510515716121),(775,122610245099616),(776,1031424931727171628),(777,9224480048271284674723),(778,9076897086833690108051),(779,9445638276685834993760),(780,122606217838688),(781,122610245099646),(783,122609976205438),(784,1004422578033385569),(785,1004422578033639521),(786,106115489931424),(787,1004422578033639551),(788,141300130111585),(795,7121267464103233831008),(796,122610378874976),(797,1153056757087854718),(798,122609573568608),(799,7121285486198861332524),(800,8781555508725532311654),(801,977396031057952864),(802,9445732885817342951520),(803,532378599608658535335627849753),(804,9445732885817342558304),(805,9445732885816805687392),(806,1153052359041409150),(807,9445723876418527690848),(812,1153050711652548704),(813,125908377215072),(815,15369789542),(819,15235047526),(820,74357940975869036800016547),(821,18112841063261768259643119004723331076),(823,70123933149690484916396069),(827,100616119648358),(831,8707894634869057962028),(834,1062977070777794724),(835,75566940370778135083679847),(836,12147392540),(837,436899197540278340),(841,128654337433645),(842,69219046800123856990339116),(843,10268344348),(844,9076870068534930620518),(845,9076870068534930358374),(847,40878588658329509370252511807982084132),(849,10201079836),(850,9445804940662265593952),(853,1126003273486327852),(856,3800358072196287201305),(861,15638241382),(862,9445831974905622143078),(863,128108473950310),(864,15638012006),(865,15637749862),(866,465518653779889573236220641324),(871,1049464070926041191),(876,9445723874768790487136),(877,5192886188118604524571224812871777),(878,8671001142324062609452),(879,69826370822199),(890,17282012711235513112838129719435214852),(894,8043627189635743055916),(895,269902968419188923580549472274),(898,15906586668),(899,53330005188633),(901,8560320691627646812204),(902,105557210341421),(903,9076897086833690296378),(904,495452590436966473),(908,9003074083387744747622),(910,980486899010330981967573336158),(913,16040943742),(915,2109588498291613503518512035078148),(916,16040452198),(917,16040452222),(918,396363501016621092),(919,8560320691627042742316),(920,1076488965479981159),(928,8781618563518697775206),(932,7121285486198660464684),(934,959382731388887192),(942,125905424130092),(945,990902431893364832),(947,98960409075757),(962,761192458591453228),(967,106115556016156),(973,1031441426145919020),(975,30528955996465789567008793),(978,16576921702),(979,125906228920364),(980,16577388670),(981,16577650790),(982,100617461899366),(984,4685909876874986889241),(990,16846250110),(991,16846119038),(992,69827176546398),(995,1130532163961700479),(996,1076429586952806473),(997,70126147164367078200615076),(998,572022031244861531),(999,8560081976655387877385),(1001,3394583744670962262041),(1003,2109620689871344523604470488350736),(1004,117659959025761),(1005,977391633413906535),(1006,8227819881105265115198),(1007,6752080344761529720905),(1008,9445859000902036996222),(1009,1153058960071049342),(1010,1153058960070918270),(1011,140753462083710),(1012,842266049990410284),(1013,1126035162746568830),(1014,17248559230),(1015,16040050790),(1016,141300197212256),(1017,17248559200),(1020,213862125879372),(1021,216056316706820),(1022,27202085455049552476389380),(1023,218255339962372),(1024,217706389553168),(1025,220459195646028),(1026,224852409729028),(1027,224853215133712),(1030,124804368728166),(1031,3350793),(1032,1098981675319451692),(1033,3246811620502199779345),(1034,213858098855952),(1035,215507366297616),(1036,14757800630218742456338),(1037,220455168622608),(1038,27204004159657835187290116),(1039,19608344260406572436241149817239355408),(1040,16577388646),(1041,3252503),(1042,810740302977589293),(1043,1044961022799421484),(1044,1153027619627016236),(1045,609140252437497739804618801284),(1047,74357498213433237096063031),(1049,69218419336068383220621337),(1050,1031423831812890668),(1051,3136212235147154759699),(1052,1153027620029538348),(1053,32988905971717),(1054,3252519),(1055,69825297080375),(1058,8707894651364685422636),(1059,8117522257819062239384),(1060,117110606307372),(1061,1153027620029726764),(1062,8052418699641302172941567645597700),(1063,106114684665952),(1065,9445804952206936621100),(1066,98960140623917),(1067,959382731657486380),(1070,116012168577221),(1071,1004398384079945824),(1072,9445602263832808595484),(1073,3252549),(1075,3252551),(1076,8449599698088016650441),(1078,121510329843740),(1079,4095654622005155168302),(1080,217710416576588),(1081,3911128627875431415836),(1082,954852741401952285),(1083,224307486343244),(1084,4685909894469454635033),(1085,30240126869539),(1086,752166012648103955),(1088,31435797930625203016474660),(1089,584362711161498060632718368812),(1090,3219821),(1091,216061149134924),(1092,292172589650920822259486687236),(1095,3837377679278167326725),(1097,1098981125563645996),(1098,10779734354278186541230661527931663916847421603844),(1099,31435797948646748888342569),(1102,1099007517063979172),(1104,9076622338665695305831),(1106,120409141239955),(1107,8191322759758202986592),(1109,8707894651364685938852),(1110,968384432145981542),(1111,14361993284),(1112,32988905938979),(1113,1416263397510015110796392331549878651709440004),(1117,8449599694789079015520),(1120,9224389968582357196902),(1121,116558433886297),(1124,4026966035),(1125,137451906515046),(1126,138003340689534),(1127,436900846807425041),(1128,16845996158),(1130,112163139076198),(1131,609136625364764877852272533606),(1132,9445602259984987193372),(1133,118780872923781789647544352),(1135,463922444504809545),(1138,109962437927015),(1140,97318120980524),(1142,1153027620029767833),(1149,468396903785332753),(1150,1153027619627073564),(1156,100067035111527),(1157,468429892825489444),(1158,3837377678728411848740),(1163,106115019571228),(1164,13422633001),(1165,1153058958459986046),(1166,1031442525658071142),(1168,968384433085505638),(1169,12214247475),(1170,6641584528450663063560),(1172,12282306662),(1175,1842025578270933025),(1179,959382731389051049),(1181,98960409075741),(1182,9224403476630446973030),(1185,1044961020786016300),(1186,12282282086),(1188,31133566534274938283925549),(1189,490950639540076588),(1190,117657945514073),(1191,17614238570641016491630231957488771088),(1192,905329638778912864),(1194,1031441426146426982),(1195,31133566484728744641896473),(1198,1071984266945257574),(1199,99517145063570),(1200,954878033189175392),(1202,3911115109376611991556),(1203,9003074083389892231270),(1204,4026982453),(1206,1697253593662491852804),(1207,9445795941156773986449),(1208,3984965149814423920681),(1209,486445391383207977),(1211,436884901942714397),(1212,9003074083390160969830),(1213,100615582777446),(1214,4027015221),(1215,454896551270432809),(1216,125908377051301),(1217,4501537032622733484087),(1218,12953550944),(1219,463904850171019305),(1221,1099008066819752038),(1223,7121267464099274096665),(1224,270245118056177705),(1225,99516675145756),(1226,531457195314036758),(1227,824255500174786662),(1229,1785030322391126892282810053296132),(1230,617041529609068566),(1231,240188780625039931406190739486),(1233,522470543092505875709088456759),(1234,117661167190105),(1235,7121285486197787639852),(1236,1053954471447281760),(1237,1071967225186164832),(1238,69218936178212807294337126),(1240,100616253915238),(1241,3579091737048842248221),(1242,1967594299905833852116760302698521),(1243,3911115109377417396240),(1244,8781695138458540515430),(1245,1115663763749165848855449471942660),(1247,69218825407669225529745510),(1248,16443154516),(1250,53332018757661),(1252,56631627382820),(1254,968391031363125350),(1255,7859155248047731818540),(1257,47834460618777),(1258,5839167556),(1259,1099004214166470700),(1261,102258675392541),(1262,1098981675319500963),(1263,106114751733918),(1264,8560158545546373832840),(1265,100616656674966),(1266,100617059377302),(1268,34088551882790),(1269,125358554218623),(1270,3691421732),(1271,73752592536779440232890396),(1272,5963320608758734235036160794886178),(1275,8560320698775009566884),(1276,106114214731830),(1277,135802304028826),(1279,100066833317991),(1281,10872832005),(1282,9003002018100078477408),(1284,106115019571244),(1286,6678410460957692829769),(1287,106113476534368),(1288,824251651145777296),(1289,1044931881915932808),(1293,954832944353353757),(1294,16845856894),(1296,94019519832167),(1299,12282257510),(1300,19647000130797662296588317),(1301,100617059221606),(1302,619044375517414482605505691751),(1303,1031433178601300070),(1305,819710661545599021),(1306,218256615301124),(1307,69822948237334),(1308,69825297104947),(1309,4685752250888431747114),(1312,4353854988144777797654),(1313,55314591999032214910992485),(1314,9076870068531105128550),(1315,25993897523213369436422148),(1316,59380540940324),(1318,73753182891128349166551142),(1319,12953460894),(1321,1108014716520284262),(1323,11879653534),(1326,38387896309796549945917471),(1327,3959857197),(1328,8560320698775009304709),(1329,29140078370845),(1330,8449581680390569566304),(1337,31133566426180300218638372),(1338,3800484172986323378212),(1341,106114550341728),(1343,32439150157865),(1344,554002134774620196),(1346,40134926082070),(1347,128655344099495),(1348,481942341511651364),(1349,531457195314110505),(1351,75564985015906321401495696),(1352,9224471039423098298470),(1354,135252212523171),(1355,360328107062009881),(1356,486445941138989091),(1359,12282175574),(1360,9261328500421825994916),(1362,382846103252631577),(1363,3579051196402905620505),(1364,982954919263027582836742004761),(1365,100616455315609),(1366,8227684756621756071968),(1367,454916894853079113),(1368,3837377679278167588900),(1369,454916894383218717),(1373,292768063659679769),(1374,292768064599203865),(1375,118209782268051),(1376,7711207445555250233352),(1377,16510279703),(1378,55528894341149),(1379,125906699329705),(1381,436884902009765917),(1382,2988714853098133372944),(1383,106114550341785),(1385,77379370009135229238321248),(1386,436889298781052953),(1389,77379443800611274406346848),(1390,14228652184),(1391,135252212441241),(1392,391847256133091353),(1393,77378373745328264827371564),(1394,74357498213481072429416550),(1395,2576118577265461549768844085764100),(1396,414379549934395428),(1397,486445391383535689),(1398,55529028624425),(1399,16624427273292065200537604),(1400,67626139844693),(1401,4021858630813608386568),(1406,16845824166),(1408,129205234262170),(1412,30240126844950),(1415,70125077059529627502141592),(1416,106115422920800),(1417,396347005456244744),(1418,905329639316308121),(1422,213857293451268),(1423,4353868500592994476102),(1427,9224471039423098273975),(1429,140750441750688),(1430,140750441906329),(1431,4353827965997123420182),(1434,270246217769132073),(1435,8560284664479895593158),(1437,1076430138118160446),(1441,328785315336847385),(1442,1031441426146566246),(1443,9224480056518897189027),(1446,1031441426146467993),(1447,1153027620096835617),(1448,1053968221517553861),(1452,463904850171043881),(1455,125348016988201),(1458,83018027180057),(1463,869294245227552870),(1465,414377898519330841),(1466,118209782333584),(1468,1031448573777617060),(1469,130307900014779),(1472,468429891147571241),(1473,486445941139071012),(1483,2576106197865068673442598728384516),(1484,6174728277),(1485,905320293467455641),(1487,8560307181928007909478),(1488,846777347407642771),(1489,9224480051571094888658),(1491,109961364119641),(1493,134702792401050),(1495,69822948237350),(1501,531454995149824019),(1502,604184865318429938479321612420),(1503,314455510505631621996639027204),(1509,633895425929192633554361434208),(1510,3136275280045185146885),(1512,3837377657284981891077),(1513,118780356374410379116584994),(1516,4095654622002202001424),(1517,3246847655897093898265),(1518,50583441154067),(1519,382836206641291283),(1524,436897545118228497),(1525,38387305919409498479771664),(1526,136127570000470023078824874437287006568452),(1527,16443170966),(1530,463926291654434857),(1533,1837526928593756245),(1534,463926292661215268),(1538,436895898602283033),(1539,31435318265738591692202009),(1540,117658348617879),(1541,999917329072070758),(1544,3911115112128210075664),(1545,486445391383273513),(1547,1062975420436652134),(1548,32988905971753),(1550,436896998315237401),(1551,292766963879583761),(1552,1031444725486919776),(1555,75322452344857),(1559,53332421574741),(1561,954862087989035154),(1562,1153027620096647264),(1563,125909316288644),(1564,8449509606301105283174),(1566,6936818045462571679897),(1568,572022030372134943),(1571,25692736069540179337207812),(1572,103915996004396),(1576,32039855012065095822385156),(1578,292766965087723561),(1579,292766965087592473),(1580,4686022466316049661978),(1581,409875950307074077),(1586,3394471157977940467731),(1587,5638727773255976118991888419274760),(1589,17248010336),(1590,48384216547405),(1591,3837377679278167367685),(1595,11145265866102550199589576959313884792795395473424),(1601,3579082731499055996953),(1602,1004417622379003936),(1604,21103887893607287786381126137806979076),(1606,837739354041720873),(1608,6752080344761731047497),(1611,3726688208735562776580),(1612,77379222417164391754752096),(1613,4501537032622934777875),(1614,609121813219146096746908983337),(1615,2150175606163313090140031286509584),(1618,1153027620029784245),(1619,125906699329689),(1620,1765480877145907216),(1622,1153027620096704561),(1624,51682885672982),(1625,382846103252623385),(1626,396339309143334929),(1628,531457195313979417),(1631,499956736397221924),(1633,4501537032622934810643),(1637,481942341511651369),(1639,48384216432659),(1640,125906229436460),(1643,436897544312922134),(1646,50583374045209),(1647,125906229436562),(1648,135252212523110),(1650,32644834507276465109377092),(1654,118209782292624),(1655,255037713018363356992864854041),(1656,572024230268117079),(1659,8449626716386238996644),(1662,75566866768464819942514851),(1664,125906699329700),(1669,3959857181),(1670,396339309344661509),(1672,4990007617582793082266803685818393),(1673,10846969271807239315490),(1674,179777265418316),(1677,106115489931360),(1680,16845996219),(1682,55528894382085),(1683,8707854107422362206348),(1685,257522661147534504764931063812),(1687,436884902009823263),(1689,4021858630813608386630),(1690,38387490386846387553165344),(1691,106114684493920),(1695,89070710702164),(1696,1004359347591594057),(1701,4686026979260921790480),(1705,4353854988144777797702),(1706,4381532852078945077348800592797749),(1712,2089338282383681990406944527196185),(1713,463926291050405933),(1715,257520848090868979302872154129),(1716,2213848004916177666052),(1717,1765464384605634593),(1718,436884902009708561),(1719,262472608100382515613655293997),(1720,477901681171504598113200046167),(1721,1031449121452834983),(1723,3800421132487614578713),(1724,129205166456876),(1725,16624242828372074685399044),(1726,35667112131297494144983062),(1728,436884902143959069),(1731,88516591820822),(1736,1044941227764793508),(1742,4353900032388126613551),(1743,454910296508039221),(1744,486445941139087401),(1747,436895897126084637),(1750,25390246441303525124358148),(1751,468429892288585764),(1752,968391031162069145),(1753,544517586435451098012144985773925164531730),(1754,4685909893919765954589),(1755,454893802491322397),(1757,55528894308371),(1759,36874525160251198638628890),(1760,125906699329699),(1763,38387453524891685003911241),(1764,125905424130194),(1765,105557210341405),(1766,1044928033423917201),(1774,1107986125325230224),(1776,117110136389764),(1780,1031434827398979717),(1785,8449545644995675234437),(1786,16510279827),(1790,756640475553046560),(1791,32040260867454665727688722),(1792,31435650374687562141933576),(1794,3579091737048036646929),(1800,70125076996477583451422852),(1804,100616455282840),(1805,8560194579840548241553),(1807,3800421132487614603289),(1808,436896996301971481),(1809,490950639540117548),(1811,32040113307019470459617296),(1814,463901001746030614),(1816,15906676954),(1817,1787958191875989522),(1818,3246955742287815188502),(1822,1099007517265797284),(1824,3579064689608527888401),(1825,572024230804963375),(1827,55529364168749),(1829,59380406591561),(1833,71335072952453208495915140),(1834,14610109570293113913372),(1839,1031430429688012966),(1840,90716957892709),(1846,14295441436),(1847,14429905049),(1852,8781713156152967176329),(1853,100067035119783),(1854,3726467505962992566307),(1856,117112149655684),(1857,100617059328150),(1861,3246955758782972633110),(1862,179772432990212),(1866,15906676780),(1869,117108861247634),(1870,1031445275377049801),(1877,5354813653491273922465216791248900),(1880,454910297112125465),(1888,572010484829167686),(1889,14295670946),(1893,14295441460),(1896,572010485164728352),(1898,130299040931876),(1904,436884901003075613),(1913,99516675203218),(1914,12148031641),(1917,572010484829167638),(1919,292768064196681769),(1925,53332153114653),(1928,215511124738119),(1932,12147957788),(1933,815235651703857237),(1936,12147957844),(1940,4021827107815978278944),(1943,35737685041193),(1944,8449581680390435315910),(1945,571992890361061405),(1946,103916399665196),(1947,3579091736499086434333),(1953,10268082204),(1957,572022030372397118),(1958,1783486482649661516),(1961,240188176162224694735036194841),(1962,905324141758152862),(1968,12148031516),(1970,3800484178484351311913),(1971,74355689810968881773355016),(1976,14499672300780288917508),(1979,968374536876777616),(1983,100615448084504),(1984,99516876472364),(1988,9076897086833690296507),(1995,604185469449262325870014120137),(1996,1031441426146566313),(1997,12281757736),(2004,100616656199781),(2006,14832812117)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2481078 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x212a055c3f70155 0x9645a142498fe2 0x241468686088517 0x110c12488130352) (w 0x15c407b815d03de 0x18642e584ef126a 0x1e5c47387f10be6 0x15cc3f342499202)) (q (w 0x1fc448082490557 0x9260cd88e7013e 0xe5c1c78a1d0155 0x186427781ef1a16) (w 0x1fc4124810911f2 0xda41c040ab813e 0x2ac48d8a1d120a 0x92408488f9044e))) (q (q (w 0x239c4a0809f0fe2 0x8046ff8f108157 0x1dac28789710cea 0x15342a4825b04c6) (w 0x88c07b815d0236 0x1ad43ca85711996 0x1bdc2238d268237 0x12ec48f8a6300e6)) (q (w 0x23e404483b71392 0x18ec0ab87230f92 0x1fc450e864d194a 0x1ea41e486190446) (w 0x24d40c3811b1202 0x66c47385f30b96 0x1ce04f89410156 0x29040048de11255)))) (q (q (q (w 0x213c13d80eb022a 0x29fc47c839f0742 0x1ea45278073120a 0x15c43ca811b1202) (w 0x17cc30c85cb126a 0x239c4a08117013e 0x2402039c0ab0336 0x57647387f10556)) (q (w 0x61c39584f715b5 0x1f9c3df87bd0976 0x2ac039815d1236 0x1ce04f87f11282) (w 0x1102055c72b1355 0xc4a0aec1e507ce 0x18046d7419b858a 0x24ac4a0891f0662))) (q (q (w 0x1fc40f58b2a83df 0x277c6c384428493 0x96e2b887f10c32 0x29ea155c7f11655) (w 0xba63f382ab0e56 0x96e3f880f704b6 0x96c49a85cb05d1 0x1fc44808249118a)) (q (w 0xaaa124c09f00e6 0x27c03982490c6e 0x27e028891280e7 0xbdc7b0424980e6) (w 0x3c6c49a425b943a 0x26cc2f987eb058a 0x24042b98a1d04b6 0x3c6212dc0730aea))))) (q (q (q (q (w 0x240412d890512ee 0x4fc7b8425b80e6 0x6d44978d6b17f6 0x97c19d87970866) (w 0x2fec5578042827f 0x359c40a88071012 0x4fc20287eb0be6 0x241412f8a1d18de)) (q (w 0x332c14f82990f4a 0xcec1118f6507d2 0x15d435a857304b6 0x24ac0398add1202) (w 0x92448988e71282 0x4fe0638f808087 0x26a124cf351879 0xdd473e890d0dae))) (q (q (w 0x24d412c82171532 0x205c737839f0ff6 0xffc04984351ada 0x2f741248905079a) (w 0x3c642e981c106b2 0x1ad42ba87a9027e 0x14435a8add0586 0x1ea449580731282)) (q (w 0x10e47380431226 0x194432987a50f0d 0x250421188f88127 0x244c02188c501b6) (w 0x3cc091404391ce 0x31da04dc6b5007e 0x4fe3af876b0276 0x23e408b80e115b9)))) (q (q (q (w 0x9260218913002a 0x240442489771891 0xcaa12dc91315ba 0x4fc3fd429f943a) (w 0x2a045c18a990ce6 0xf3462a83ff102e 0x3d9c5a1413f8d6a 0x175479442ab807e)) (q (w 0x5e09f82ab002e 0x201c5ed88631146 0x10d460f8c551002 0xa7c48283cd07fe) (w 0x160c0e38d0d0026 0x23e403989410d6a 0x5a09fc7a9002a 0x160c0e38d0d0026))) (q (q (w 0x218c4518bdb0d6a 0x315c62a8801100e 0xf1c6248435183e 0x160c12d87a9027e) (w 0x71c08b8add1282 0x244c00a88f900e6 0x92477082490086 0x5e47380731226)) (q (w 0x10e2ba85d315d1 0x32d46178a89193d 0x114c2e98aa70376 0x1ad42c182231562) (w 0x1814559891e827f 0x250449580511e32 0x5c462891300e6 0x23142f38eca8493)))))) (q (q (q (q (q (w 0x9e43c2812e84b7 0x14fc3d487ef09fe 0x6d41a1412f953e 0x10bc21683190392) (w 0x56632981590e22 0x247c44082110b35 0x93409786a702b2 0x240454f80db11f2)) (q (w 0x2314124852504b6 0x5c14480731282 0x1c1c0ef412f9226 0x215c04986a71b3a) (w 0x10bc2198a1d139e 0x1e5c0f48abd120a 0x160c3c681c70512 0x3840b8801511f2))) (q (q (w 0x54009892b11f2 0x1cc4a08913025e 0x114c6724013802e 0x80c1d583948127) (w 0x194c1b3821d04ca 0x115411889c8825f 0x25240eb826882b3 0x5c602888f90a4a)) (q (w 0x1cc00989131e32 0x10ba0dac0171282 0x6d435141c98036 0x1c1c4cd41b59226) (w 0x25020ebcaef0b06 0x4c00b807302e2 0x12ac3ed84a482e3 0x123c577812283bf)))) (q (q (q (w 0x13940ef41e98436 0x1a9c67284470c6a 0x111c0ef42038aea 0x174c31a853109ca) (w 0x28741eb41df8aea 0x360449a81e71e6e 0xcdc19f8acc8463 0x1d0467082308493)) (q (w 0x174c10187a50fde 0x80e02a86cd0382 0x10d421784050491 0x1e9467089010c6a) (w 0x15d410186fb03be 0x15406d892b0ba6 0x1b3424283d90382 0x5c00981b502e2))) (q (q (w 0x7220efc94100e6 0x7261ec81c1090a 0x1e943f78a451d85 0x1b34149892b0392) (w 0x6d4009801703be 0x247a0e4c07302e2 0x72428841df8172 0x6d403985d30a4a)) (q (w 0x33820b8c1711e42 0x13942d342038f4a 0x10d419987551ade 0x1be448f89010afe) (w 0x80c0b886f70df6 0x5c0ef86c30fde 0x6d400983d90382 0x5c60e480731282))))) (q (q (q (q (w 0x1f5c544845103d1 0x18c431985cd1ade 0x287420287eb0be6 0x231449481e71202) (w 0xcdc19f80651b02 0x1acc1ec81c11596 0x1fbc05c87a50afe 0x25040b8891f0172)) (q (w 0x1cc0da8013002e 0x369c44040138392 0x4e0098912802f 0x11430680950c5d) (w 0x5b204ac80b1122 0x3b543a940b986c2 0x2e6c15982110e56 0x9c1b087ed0d9a))) (q (q (w 0x5b64a0801300aa 0x5c62218adf149d 0xbb44738a751201 0x248c1168a4906fa) (w 0x5c20dac94111f2 0x7743f681b50f52 0x2220b8c01302da 0x1ea4567817515be)) (q (w 0x6d431d83ae836b 0x5b447341c9965a 0x1cc1ed801682db 0x23e44a082230d4e) (w 0x1cac0da4017890a 0x1ea43f681c883bf 0x5c400b816c8393 0x5c62dc8012802f)))) (q (q (q (w 0x6bc20780fb01d9 0x12ea076c29906b6 0x293c3de875709ea 0xb1430d861f0fc6) (w 0x24143f380ed126a 0x15cc4b986f70df2 0x88c35380ff04c6 0x1efc31140ed8fda)) (q (w 0x77c3f187e7010e 0x3ee3d48e6f036a 0x1fb447680ed1202 0x1cc4a0817102da) (w 0x110a00bc0170026 0xf1c51940ed86a2 0x24020b6c02710c2 0x9c3f6816d1b6e))) (q (q (w 0x2cb20b6c8e711f2 0x24143f681c907ce 0x27245398a7f1202 0x23e40b68223123e) (w 0x5b600b80131282 0x16e448f8ab31e41 0x25040b6801700e6 0x1fb407d40178026)) (q (w 0x5b60068c3281f7 0x11043f2819f0a51 0x1fb450e83e70c76 0x10f40cf832882e3) (w 0xf9c3f187e5087e 0xaec1bb419f943a 0x316c0b38af100c2 0x6ec2e981cf08a6))))))) (q (q (q (q (q (q (w 0x80404a406187a6 0x271462d812508aa 0x6ec2e98ab31c42 0x15a4169846482cf) (w 0x27ec0f083bf0ada 0x28741f381710882 0x130452741718fda 0x2b141f38171035f)) (q (w 0x77e2ce8905143a 0x23e20f4c36102e1 0x4c039894103be 0x1cac61382b283bf) (w 0x48a101c6cd0ea6 0x1a341ee848b0722 0x1e8432985010d1e 0x99a091c6a906de))) (q (q (w 0x1f9a118c36f081a 0x1ffc1184249955a 0x277c0e8843e84b7 0x99647383f111fa) (w 0x18c524821b00c1 0x174c0e781670a62 0x1e4c2c18cb907a6 0x1b3461382b480c3)) (q (w 0x8c4276824880c7 0x319409187ff0e26 0x96a091c3d30376 0x47c09280ef0076) (w 0x86c1178063123e 0xd840dd8a490422 0x16ec09141678b06 0x5a400f85831392)))) (q (q (q (w 0x1be437d83d30376 0x7dc6ff4123803e 0x38c08f800f01de 0x4f40b14169819e) (w 0x5a44e4821b05e6 0x247c00f81230b9a 0x1bdc37d86f90406 0xe2c030892b02ce)) (q (w 0x160c47383610376 0x1fb413283d3118a 0x48e7308f5480c3 0x2acc0b1cec31255) (w 0x1bdc0914167923e 0x674044816706c6 0x2a541d081db0886 0x48e1b087ed0f52))) (q (q (w 0x240403082ff1209 0x1fb413288e70246 0x77c00b801300e6 0x32e448240619282) (w 0x1be4199835b02e2 0x1a9c46289730532 0x98c07f82230f26 0xfc43f6854f1202)) (q (w 0x24043d483f48247 0x6ec2c187930706 0x24042b9856c82cf 0x287465283e30782) (w 0x48c4628167120a 0x5c0ef80610fda 0x5e00980731282 0x55a030ca1d0fc5))))) (q (q (q (q (w 0x14a2091c905143a 0xd842ab416783a2 0x5a63f687ef0d86 0x24d20b8c013002e) (w 0x67607580f7139a 0x19020b8c17111cd 0x5340e7c6c10d3e 0x1ad411182890f4a)) (q (w 0x5c3f780131282 0x5360ef8f2102e2 0x1b043a884f511a9 0xaa40edc7ef0fda) (w 0x77c039814d0dee 0x73a0a6c0170026 0x73e3f786b50f4a 0xccc19e8b4f0135))) (q (q (w 0x80e2a789010796 0x73c48f85830fda 0x5c4111814d118a 0x5c009894100e6) (w 0x8c63cb83828437 0xe7a124c8c51282 0x92412dc9010516 0x247c10d83f10376)) (q (w 0x250411181df039e 0x1fb43f78061120a 0x231403985830f4a 0x5c400b8013029a) (w 0x160c1118202839f 0x6ec118825a8407 0x76c48f820307e2 0x23142c181cf0dee)))) (q (q (q (w 0x1fbc0308905029a 0x1e9400980730fda 0x5c411181df002e 0x1e3c29e40179282) (w 0x1fbc2498640829b 0x239c1a9843c82e3 0x39520edc78f039f 0x11540efc369146a)) (q (w 0x80e5c083850702 0x10840ed86b5044e 0x25043f6892b11f2 0x19aa0edc0170026) (w 0x343456a876d06d6 0x86e6dd8da10702 0x2ba448f82111735 0x15d42e989c5089a))) (q (q (w 0x23e4473835311ce 0x92611380428463 0x252118c8f90462 0x2f4c09281ab0bb2) (w 0x27141c0844d043a 0xd9c6928cdd0376 0x2f204ac5770ba6 0x25448081ab8f52)) (q (w 0x15dc009894111ce 0x8c4462824900e6 0x25040ed88f91256 0x25600b801300e6) (w 0x76e4b483c70879 0x2c22022c07f0089 0x1fe57781210f9e 0x5c00987ed0299)))))) (q (q (q (q (q (w 0x11843f681ce829b 0x23e400b8013072e 0x20e41a341cf829a 0x8c63f688c511f2) (w 0x8c42c181bb0435 0x5340e786b5044e 0x250404a852511f2 0x25600b801300e6)) (q (w 0x4c47387ed1051 0x2cb20a6c017012a 0x73e3f688c50642 0x35c19088110871) (w 0x5c0e780948463 0x2bbc30441cf8026 0xfc10b8b131c02 0x31bc545844d0f3e))) (q (q (w 0x182c4ab8170842f 0x160c35a8217123e 0x2404344836f0f2e 0x96e3f68341120a) (w 0x307448f8d6102e1 0x8a408f4171954e 0x160c35a828917d2 0x96e1c5825a8453)) (q (w 0x6ec0b882291255 0x1fb4084417184b6 0x5340e781711202 0x4c0398941012a) (w 0x124c21e4013802e 0x1ce23087ed002f 0x206204ac16f0779 0x1fb459641099036)))) (q (q (q (w 0x1efc30d87e4829b 0x6bc220416f858a 0x6be199815c82e3 0x22cc3ff871d0f99) (w 0x250432a8657192e 0x10448941cf8026 0x9c47342298026 0x8b414688e684b7)) (q (w 0x2502132c2291282 0x1be40354135826a 0x8b42ba8a490df6 0x59c312428b8d4e) (w 0x215448282938862 0x24044738097078e 0x9940098229026a 0x2402132c9410d4e))) (q (q (w 0x4d613281351f36 0x293c14c82591555 0x24141f3843b0666 0x8a4480826583ba) (w 0x8b453f86b515da 0x9746d6429f9282 0x22046b1829917a2 0x304c37d86b5045a)) (q (w 0xac451c42a99b76 0xcd44c88beb1ad2 0x131401f85fd031e 0x23142c180390552) (w 0x1ad43298ccb0516 0x4c4e48c130df6 0x63e14f8941045a 0xd9c43d84fb1911))))) (q (q (q (q (w 0x8cc035428b8f22 0xdac5e886f480d7 0xe0437d82ed0eda 0x1ad44408dbb1b42) (w 0x23142c1806b045a 0x8b435a8ccb053e 0x3d2c100406b9282 0x9b420d88171532)) (q (w 0x2d0c15583350366 0x2404410806b098a 0x160c6dd80390516 0x1ad4020822d118a) (w 0x4c3c8894114fe 0xb62035c29f031e 0xd4458083bd02da 0xf1c482815d09c2))) (q (q (w 0x14941c0838506d2 0xf9c4c2415d8fe6 0x244c0b6ca7f120a 0x4c020813500d6) (w 0x219438a81d480d7 0x4d664d87fb12ca 0x24e2e886fb0125 0x1b82035c06b11f1)) (q (w 0x13b404e418f8e2a 0x59a04ec1c50076 0x391c4a041c58862 0x2312035c06b07b6) (w 0x2dc08f41d58f62 0x200c55487711032 0x1402100c65310e2 0x4ec1bd422d8e2a)))) (q (q (q (w 0x1dc418d8515136e 0x1edc4a088711552 0x19411683d30026 0x1ac47c413b9922) (w 0xf6c59a890080d7 0x30bc68a422d91ce 0x15d45fe8bf508ee 0x1b7c7a5886e84db)) (q (w 0x3dfa14fc4111516 0x1aa154c0eb1df6 0x502159c8c51e32 0x20b45ef8c9b0f6e) (w 0x2a24447880312ca 0xad600987911282 0x330c51b82bd0775 0xaf63db836f0822))) (q (q (w 0x2594416814117bd 0x268c2b741419006 0xb0e208883f146e 0x31041108cc312d9) (w 0xad2110c7b700de 0x160c009809308ae 0x2bf41df42b59282 0x239c01c8221120a)) (q (w 0xe244ee8205040e 0xe411042058f22 0x2a5434388e7120a 0x240410287730eea) (w 0x194c1f8888f056a 0x1e442c186a7185e 0x3d840fb89410026 0x22c0eb420580d6)))))))) (q (q (q (q (q (q (q (w 0x1ecc15d8a8f15d6 0x24140a084290df2 0x160c0498457057a 0x1a9c00987910ca6) (w 0x75e47381f71282 0x1dd40eb8a951201 0xe241b087770ee6 0x844111822f11ce)) (q (w 0xfc47b08c2f040a 0xacc2c1806b0452 0x21f448041d79282 0x3b0449a8921173e) (w 0x221c4b2886508f2 0x114c3608c2f1996 0xbf4558891f08aa 0x199c47382230d6a))) (q (q (w 0x1ac7b081f716de 0xacc2c187911282 0x1a24009822903ae 0x11f416141d780d6) (w 0x174c2ba8f52840b 0x14944f542218376 0x284c21c422f8026 0x2acc48f86cd00aa)) (q (w 0xace4a0836101ae 0x12c39f880d1371 0x241425384a111da 0xa7c2c882a108fa) (w 0xc13689350d82 0x12e00987911282 0x100c04c87b51821 0x39bc49a85fb069e)))) (q (q (q (w 0x14c4223804b1202 0x1ad448f80931996 0xacc4738ab30446 0x4c3c8894100d6) (w 0x8bc0eb85d30aea 0xa24110404b918a 0x24c09f88e68127 0x12e4a081d70096)) (q (w 0x1ac02582cf1255 0x239c04089048127 0x260a09fc3e30133 0x194100422f8f6e) (w 0x18c156891f0d86 0x96415f80cf12be 0x24143db8baf0a82 0x36d4495842713b6))) (q (q (w 0x4c3c889410006 0x18e1b081bb0b06 0xd8436682391bc1 0x4ec48f406581c6) (w 0x109c4828c4100ca 0x194c6da892b1202 0x160c00987911282 0x58a031c0630376)) (q (w 0x75c114806316de 0x18e049806b0096 0x272437d8ad518a1 0x19635a8ccb12e6) (w 0x3c42ea8c510285 0x343403240f190f2 0x6ec2c180131b6a 0x247a032c9410446))))) (q (q (q (q (w 0xc04d89350c8e 0x26e00989410b06 0x121432380f11269 0x25046da86b51a1a) (w 0x3c62c180130376 0x208407882ab123d 0xe4665809b1202 0x239c11180650d6a)) (q (w 0x160c0dd80631256 0x12c0eb89410126 0x239c35a88968073 0x250448f844d0af2) (w 0x25040db81870ec6 0xe40208913118a 0x1ac4628f210026 0x1c4c3ee86448097))) (q (q (w 0x13f44d580b50b1a 0x20dc3b8850b03de 0xdbc2088ae1126a 0x4c3db87f30f22) (w 0x250435386530a4a 0x6a4075899c80c7 0x213c22189e513c2 0x1fcc1b0857d0d9a)) (q (w 0x24e042884e80cb 0x247c0498ced0345 0x2504031890100ca 0x23640258b11120a) (w 0x244c03587f306c2 0x18e01c80130082 0xd843f989510885 0xcc4171854080cb)))) (q (q (q (w 0x1acc2be80131562 0x9a44a0891f089a 0x2414025806300ca 0x1fcc1b088d913b6) (w 0x4c02089131622 0x189a031c03900d6 0x191422e81d9140a 0x164c26d86e30db2)) (q (w 0x13f44d5834d088a 0xe43f9806b0026 0x26e077881c8127 0x28dc0a48dbf0b62) (w 0xdbc2088ae1045e 0x12ea05ac7b70f22 0x3c08982710cd2 0x33c30781ed12be))) (q (q (w 0x161c3d7848719da 0x3c649b80e30fe6 0x452089c0390359 0x76453d89e5019e) (w 0x2d448080f10226 0x25043298481003e 0x23644ed8905022e 0x12c58887f306c2)) (q (w 0x27044958093123e 0x104489806b00c6 0x102a00fc0390026 0x2b8449a85870a2e) (w 0x12c1b7841100ae 0x18c4958b11120a 0x244c00f8b6f1282 0x1ac01c80130082)))))) (q (q (q (q (q (w 0x26141c3899680af 0xd8400f80571202 0x4c020891300d6 0x330c4b2401f8072) (w 0x24143db83ad18b6 0x240437d8ca5122e 0x1ac32982131492 0x88c02089130fe6)) (q (w 0x1e44665857d18de 0x250435a804b0026 0x15e01c801f11ce 0x240407588210741) (w 0x24d42f9811b1962 0x13f429086c1068a 0x4c0208913030e 0x250401c801f11ce))) (q (q (w 0x247a02bc0570096 0x12c2be805705fa 0x15e4a0801f11ce 0x3fc3898ed50ead) (w 0x2c9a031c9410446 0x82c13d811515fa 0x1d34205800d1d06 0x29ec52780631202)) (q (w 0x13f42c986d903b2 0x239c4a081870fe6 0x27040258117003e 0x10448980571256) (w 0x3603580390026 0x281438987111269 0x1bdc22383330ea6 0x1b3c52489c90796)))) (q (q (q (w 0x1fcc329800d123e 0x239c111804b030e 0x24ac4e08941003e 0x4c020891300ae) (w 0x482006c06b0072 0xcf401f822301e6 0x18e4a086b50796 0x96403189451201)) (q (w 0x9bc48f803f0536 0x15c495800d0726 0x61c47382230d6a 0x104489804b003e) (w 0x3600989410072 0x1fcc0f2886d0db1 0xe61968730803f 0x12e04481ff0779))) (q (q (w 0x4a02bce1b19d9 0x19bc146406393d6 0x250448f80550d9a 0x1ae009817900c6) (w 0x30bc10e801d0269 0x6141bf83810466 0xc3c88653118a 0x25042ba80131a4a)) (q (w 0x326c023409386ce 0x50400e88510caa 0x30bc161821d07be 0x115c23e89ed0466) (w 0x24d448f818506fe 0x1e440358093118a 0x3494001800d02f2 0xd9c4a085750026))))) (q (q (q (q (w 0x1e3c0ee843a808f 0x2acc006891300d7 0x392c4a040939282 0xf7c3fe8c58816b) (w 0x23146cf8457003a 0xc243ff82b710a2 0x1bdc48980930f1e 0x333c108821d016a)) (q (w 0x1134559841f0d16 0x25041b38d25008e 0x4c0bc88e90aea 0x27e44894047801a) (w 0x1ecc3db84ea8127 0x3a32078c00d0026 0x1dc410e81c30a1a 0x25c07881df0702))) (q (q (w 0x30bc0ac86530d4e 0x884480898f0466 0x25040498913118a 0x4c0bc85750f22) (w 0x1f02079c047001a 0x1ebc38a85510be6 0x141c49a84810dfe 0xe8c6d7823301e2)) (q (w 0x2d46cf8eb113a6 0x24c2d18901118a 0x1134559868b199e 0x11c07984850d66) (w 0x25040bc800d11d2 0x11e47385750026 0x24e48f860511f1 0x2ebc7b082f71209)))) (q (q (q (w 0x3ce00680130442 0x240411c8ba1001d 0x9641c4877501e6 0x90c6c883ef0042) (w 0x247c47c86cd0642 0x23a40498913118a 0x283447c4093801a 0x1641f040f39282)) (q (w 0xc44184820900e2 0x90c37b8f6101ba 0x23e405a8ab30642 0x24c24280f31226) (w 0x239c006894111d2 0x24ac0098179008e 0x24e1908848808f 0x346c31f83970f1d))) (q (q (w 0x2d6006809311f2 0x23e43f9849303b5 0x2d4480800d0126 0x4c020891311ce) (w 0x37606684d4816b 0x3e5a03bcd2100ed 0x3ce3ba87830f8a 0xc0c18a8a350521)) (q (w 0x342628b430b0a 0x250435a82270eda 0x247c4a082270702 0xfda089c8c5016a) (w 0x11840aa841507ca 0x344a080b5068e 0x7e089801f0226 0x23e2089c00d0125))))))) (q (q (q (q (q (q (w 0x3400f80938126 0x2a14077859e803f 0x342c08bd1007e 0x250435a80130f22) (w 0x7c0f5810e822b 0x25041a3800d0fe6 0x2d605a801f1d96 0x8a405a8e6d003d)) (q (w 0x2d63e180f2803f 0x239a031c01f00c5 0x7ac4b483c70a8a 0x34031825b1202) (w 0x1d8c48f40f391f2 0x1ad403182271b5e 0x2d7c098410f9282 0x23e408785c91732))) (q (q (w 0x18c00682eb01e6 0xc24571890481e7 0xf1c1e886f70422 0x367c35983311b5e) (w 0x23e448f84930fe6 0x43e0318941001a 0xe3a08dcd1b00c5 0x23e4473811b1a16)) (q (w 0xe9208dc00d00c6 0xfdc19781318ef6 0x1fcc27e875702aa 0x47c48080eb0926) (w 0xe1437b838f02c2 0x36845768d0b072e 0x3408788f9044e 0x250435a857d00c6)))) (q (q (q (w 0x43e07988c50236 0x43c47c822715d1 0x2504462857d0236 0x3450440f381e6) (w 0x24aa031c0f300c6 0x1102031c063003e 0x1e3c3f9849303ca 0x244c006806301e7)) (q (w 0x7e009801f02f2 0x602031c07b00ed 0x1de03184ef028e 0x89c35a800d0405) (w 0xb347b0410f9282 0x1e3c03b411b8d8a 0x2dd413d839e80ef 0x1c5440f41358f5e))) (q (q (w 0x2504124801e8277 0x7c57680468287 0x3d0c29289011282 0x194464d4147918a) (w 0x97c6bd8b9f1a96 0x325c08d415984b2 0x247c36081591776 0x30bc5f4811512ae)) (q (w 0x24d43c780630466 0x31bc00684930006 0x43c47c84570d6a 0x11c3c889410aea) (w 0x4c2928179003e 0x85c102891e822b 0x51c08a89050922 0x25042ba86b5126a))))) (q (q (q (q (w 0x4c48080030f22 0x45600f8525008e 0x241420a8acf0875 0x2f744628b970462) (w 0x174c0cc849318de 0x23e419080130aea 0x149402386b50286 0x46e0068941003e)) (q (w 0x139423e86c104a1 0x358448f8125138a 0x46c55381bb064a 0x15d44808003126a) (w 0x7c02381150026 0x1aa08ac5251282 0x46e006806b8926 0x19dc3298a210d89))) (q (q (w 0x18c3a4843b03c2 0x149402386b50512 0x124c3c78941003e 0x289c7b04147801a) (w 0x4540bc810f11f2 0x4c00f8525008e 0x35c438a8bfa821f 0x4c00f857519e2)) (q (w 0x2a1409d887682b3 0x291c1198c2f17d2 0xeb4661880502b2 0x1edc620810f0ca6) (w 0x23146378147120a 0x11c35a84930236 0x250400f85750a4a 0x4541c580130f22)))) (q (q (q (w 0x8c2087c00d0f1e 0x3446282a917de 0x43c0a188f90026 0x45400f8525008e) (w 0x17fc07581008237 0x47c28389350be6 0x301443c891f0c62 0xe2c08d8aa70376)) (q (w 0x31bc2e98bdd022a 0x149402386b5021e 0x4c3c8801f0aea 0x14940bc89131282) (w 0x231434b80478026 0x43e023892a8203 0x2240ff80950619 0x1e3c0e881e109de))) (q (q (w 0x2d62e480b4812b 0x3447387e901b9 0x21346998f4c822b 0x195c0fc84730ce6) (w 0x247c573855b0d66 0x63407580ef0be6 0x28dc41f82051e96 0x1edc20886df175e)) (q (w 0x11c3d58115120a 0x24d428b85830f22 0x7c1b38d250006 0x240408988f90026) (w 0x4560808941021e 0x1e3c031848d01b9 0x26a08dc00d06a6 0x28dc117812f1e96)))))) (q (q (q (q (q (w 0x11c00f80130822 0x241204dc9410ca6 0x1a9c04b809b0236 0xc3c888e7022a) (w 0x4c00f83671a4a 0x43c480811311f2 0x23ea04dc1011282 0x36ec1458e4107f6)) (q (w 0x349404d86b5044e 0x240408988f906ce 0x25043c88583021e 0x26e080801f0026) (w 0x44e3c781c50a89 0x18c408ac1a90a89 0x7c00680130bee 0x7c2c1898e8237))) (q (q (w 0x4ee2008d24825f 0x6000803318cd 0xcc5e882b1133d 0x7c35a8583001a) (w 0x132c10640339282 0x344c002884c8287 0x20f434787d519e2 0x176c439888b0e2a)) (q (w 0x1a9c28f85a90286 0x1e441c5812f0ca6 0x24141b48d250f6e 0x7c08b88e70226) (w 0x24ac07088f90026 0x2504006809b008e 0x2dc74541438202 0x70c28f867113e2)))) (q (q (q (w 0xe8c1c086530d4e 0x144c38088b3000a 0x221c44d884110ce 0xe2c3fc84b310e2) (w 0xda469287b706a6 0x250408b8113120a 0x38447c81430236 0x160c47380471256)) (q (w 0x4c3c8801f0202 0x16006878f0136 0x1e3c71181150c69 0x34080801f0b06) (w 0x15ec0888f54816f 0x112c316891f0be6 0x29243388211097e 0x1ebc08d8005016e))) (q (q (w 0xd4c0a18d71126a 0x3ea42c180471256 0x7c009800d0f1e 0x26c473812f0ca6) (w 0xe7a002c9410202 0x4bc00287151486 0x35c449a87af1f52 0x250447383530286)) (q (w 0x26c2c187910f1e 0x4c00f8101001a 0x374166830c800b 0x1e3c031809500ee) (w 0x147c69281ce812b 0x11c00f801306d2 0x25205bc9411b76 0x16a405b89050e0a))))) (q (q (q (q (w 0x17243c885a50f6a 0x1411386b51216 0x11c49580e111f2 0x2de4a08013001a) (w 0x17fc31580011099 0x19cc36987c119e2 0x222c32a87b31046 0x160c02385db10e6)) (q (w 0x89c35a890b1b76 0x64a08013003e 0xcc3b88a35113d 0x390c3298c130e02) (w 0x17dc7a585a9016e 0x242c00084b10f6a 0x4043c8838b0842 0x89c35a8013003e))) (q (q (w 0x24ac07088f9000a 0x2504006809b008e 0xc5c262891e8003 0x32fc49a87d51816) (w 0x144c4db85f30bf6 0x11c495879114ba 0x1ad42c18013011a 0xce443801f1282)) (q (w 0x25043b480f112fd 0x147c20981088137 0x1f546788095120a 0x178433986f70da6) (w 0x297401986d10caa 0x36ec3c884210136 0x4c1138001011a 0x24ac07088f90b06)))) (q (q (q (w 0x1ad4080800d008e 0xce00f8941000a 0x247c01f844b0931 0xd3c2f989351816) (w 0x160c00984c30c5a 0x1ad4023892b003e 0x390c5ec40959282 0x1ed42fb87cd1906)) (q (w 0x1e4404a80330962 0x4c1138001011a 0x24ac07088f90b06 0x1435a8101008e) (w 0x1ffa019c01f1282 0x97440f88010276 0x1c543478cf104c2 0x4c04d8a5d1296))) (q (q (w 0x194c6dd801f001a 0x144a04ac9411826 0x1ed42fb8701110a 0x272426480950962) (w 0x404680331826 0x23e400286b5044e 0x1e442c1892b01c2 0x7c00680131282)) (q (w 0x60808421008e 0x1600f8ed10025 0x1262000c0010451 0x244a019cc41136a) (w 0x11c006892b0126 0x17a45ed8b42811b 0x388c26586348127 0x4c6da800d1296))))))))) (q (q (q (q (q (q (q (q (w 0x7c2c180010376 0x26e26c80a0812b 0x23e419089c10b59 0x18d2050c047001a) (w 0x2542ea8671097e 0xec65489e8812b 0x674157891f04b2 0x25201dc0310d86)) (q (w 0x1a9c3b88db30f66 0x239c3c8803b0ca6 0x1ffc108812515da 0x11c6da8e21103a) (w 0xe0410e80070ff6 0x3bc4a083671a4a 0x6ec2c18013023e 0x239c1a98001003e))) (q (q (w 0x2504006890115da 0x752003c08d118a 0x4c003803b9b96 0x1e0468001003e) (w 0x22c38a871b129d 0x7c452185fb01ea 0x1d2449a86a70766 0x3409589290a8a)) (q (w 0x1e4466b83c70376 0xf4448288c51282 0x4009801f03aa 0x1ad4113821a8117) (w 0x23140dd808b11ce 0x7c4a08001008e 0x22c2c188c48117 0x4c003803b003e)))) (q (q (q (w 0x24ac0468001003e 0xee7658007808e 0xb61e8802d1209 0x59448f86b3012e) (w 0x4c00080471282 0x4c00f8003126a 0x162c6aa408b91ce 0x1edc20889350a2e)) (q (w 0x340458461120a 0x22e009801f0006 0x239c04b83c70059 0x4023808b0d4e) (w 0x1c48080131282 0x240401d8b5f0076 0x26c474d402d9226 0x239a01dc10b0192))) (q (q (w 0x400689a7068e 0xb405080271282 0x2d41fb4047800e 0xd240d48acf000a) (w 0x247c1a3859708c2 0x3449a8c9111ce 0x9c00f80130002 0x11c0508e6f1282)) (q (w 0x43c114802d000e 0x402080128003 0x2352002c66d0003 0x432f86bb028a) (w 0x124c0b98752800f 0x43f986bb1d2a 0x51452989a8801b 0x43d2865f0d76))))) (q (q (q (q (w 0x20bc69089048027 0x7e46086bb028a 0x9cc29b81bd0815 0x255470884690f96) (w 0x1afc530824b0d02 0xb6000865f0f12 0xc49a87ab003d 0x7e00089010cbe)) (q (w 0x10600086bb1c79 0x111c29c8ac11795 0x1fcc4c58681006e 0xfc32f87890d76) (w 0x9bc47389190002 0xb400f8b45123e 0x200fc001022e 0x170a00fc01f1302))) (q (q (w 0x1efc1e485dd0a32 0x1a016c0010f12 0x200fc8f9003e 0x2aec07040478f4e) (w 0x2404489808b880e 0x146c1d4408d808e 0x1a64548878708fe 0x1aec3f7814511a2)) (q (w 0x43d2865f0f12 0x23e400f808d012b 0x2363cd8000803f 0x1fb40a68061075d) (w 0x1a6a04bc7a50fde 0x1fbc4eb8145021a 0x197c3c486bb1d2a 0x2050c0010f4a)))) (q (q (q (w 0x20bc48240b5994e 0x7e00f8068816f 0x1e24034c5191f11 0x1efc26740ef8002) (w 0x32452640f18fe2 0x1e243cd8e9508fe 0x1ca416d40f58002 0x4263c480008203)) (q (w 0x2086c96f0001 0x118c000410f8d96 0x44e22f80008223 0x208ac78b0001) (w 0x1b24000411b8496 0x4be74a80008257 0x209dc8270001 0x198c00041438cc2))) (q (q (w 0x5663428000828f 0x20b0c6830001 0x19ec00041638cfa 0x5e6236800082cb) (w 0x20c2c4690001 0x119c00041878e12 0x67636380008333 0x20d1c2410001)) (q (w 0x1a0400041b784aa 0x70e1f68000837b 0x20e2c3f30001 0x2b1c00041cf9542) (w 0x76e455800083af 0x20efcba30001 0x20cc00041ef9286 0x7fe2f8800083f3)))))) (q (q (q (q (q (w 0x2100cde90001 0x37cc00042039b92 0x8266e08000840b 0x2105c9f70001) (w 0x38c4000420d8dba 0x86e7298000842f 0x210ec3b10001 0x11ac00042219cbe)) (q (w 0x89e74e80008447 0x2114cb510001 0x3cc4000422f977a 0x7f60fe80008467) (w 0x2120ccdf0001 0x3e6400042438856 0x5f60be80008493 0x2125c5590001))) (q (q (w 0x74c00041fb83f6 0x94614b800083a7 0x212ac3010001 0x262c000425b92f2) (w 0x8f611e800084bb 0x212fc6bb0001 0x26b40004269923a 0x9ee4aa800084db)) (q (w 0x2145c00508b1 0x149c000428d92ce 0xa5e68080008523 0x214fc65f0001) (w 0x28bc00042a18e32 0xac65bc80008557 0x2159cc390001 0x20d400042b5969a)))) (q (q (q (w 0xaee4df8000856f 0x215ec5530001 0x13e400042c3899a 0xb4e2a58000859f) (w 0x216cc4d70001 0x308400042e399ee 0xbae269800085d3 0x2135c26b0001)) (q (w 0x179400042ed982e 0xbd62d7800085e7 0x2094c1290001 0x60c00042f7968e) (w 0xbee30180008307 0x217ec4970001 0x22ec00042ff8ac2 0x8fe11f80008603))) (q (q (w 0x2181c6950001 0x1af4000430d8e16 0xc5642280008627 0x211ac2350001) (w 0x19fc0004317871a 0xc6e66880008633 0x2123c2470001 0x1d74000431f90d2)) (q (w 0x94e1298000864b 0x2194c6110001 0x184c000423b8476 0x6260c480008657) (w 0x2198c7cb0001 0x1cbc00041e383c6 0xd064eb8000867f 0x21a1c3d50001))))) (q (q (q (q (w 0x5440004345913a 0xd1e24e800082a3 0x20e6c1cd0001 0x62c00041198232) (w 0x9f613e80008317 0x20b9c1730001 0x196c000434999fa 0xd6e532800086b3)) (q (w 0x20a2c1450001 0x145f6436387fa 0x16002803486eb 0x201ac93d0001) (w 0x1b4000437b88f6 0x19e033800080db 0x21c1cc370001 0xbec6f040019ae6))) (q (q (w 0xe3612f8109068e 0x208414f8abf15c9 0x37741b280ae8723 0x1f41c8828114f6) (w 0x97c410800f00ba 0x5e40db81bc815f 0x10408042818212 0x68c13f895d041e)) (q (w 0x231456a8b11015e 0x97c17f8929053e 0xe3414080db123e 0xa7c084825f028a) (w 0x23e449488e701c2 0x1a416d40af803e 0x83c02082d90e52 0x4240d1827f12ba)))) (q (q (q (w 0x11c12f8821053e 0xd46908c8c8083 0xa0417e8e8111ce 0x11c0a2838d0082) (w 0x244c14f810904be 0x7c47c80af012a 0xd63e282f6803f 0x602020c3e71149)) (q (w 0xdfa034c3e7029e 0x3484548409587b6 0x24d43d5882f120a 0xa7c0a281090006) (w 0xf1c4c2400384be 0x240400180af860e 0x5444154003803e 0x97c0a2812f1af2))) (q (q (w 0x244a080c29f0212 0xc462820f802a 0x179c4894281803e 0xe00f80031202) (w 0x4c4d4865908fd 0x4e14f814518d6 0x232a16dc6b9180d 0x5448982170f7e)) (q (w 0x11fa17ec2ed118a 0x1f8434c82170c36 0x97c18988d1015a 0x1e9414f87ed0fde) (w 0x244a17ec2fd015b 0x231400f8015000e 0x3bc10b40078502 0xa7c4738a7f120a))))))) (q (q (q (q (q (q (w 0x23417689291042 0x111c0194281800e 0x4040b28211120a 0xfc084825f0682) (w 0x208414f83150d72 0x1c49488e7174e 0xa04011812f123e 0x12ea011c01f002a)) (q (w 0x5140778033857a 0x3be53f890504be 0xa7c494802311ce 0xde400388210212) (w 0x7c00a8913003e 0x11cc16d4023918a 0x8c00689128203 0xba011c01f002a))) (q (q (w 0xa060b2895d104a 0xde4410829f01dd 0x8c084892911ce 0x8e462801f000e) (w 0x97c0b9828104b9 0x2b2077c109053e 0x1e1a0b9c10905da 0x94c74084bb0f7e)) (q (w 0x42414f827b047e 0x2b41cc83731042 0x424003802302e6 0x7c00a8913001a) (w 0x7c01182fc801b 0xde407741738212 0x5cc07882171252 0x3400f8023000e)))) (q (q (q (w 0x231400f80151226 0x1c01d80f4800f 0x9fc0818d3e801b 0x2084292839f0742) (w 0x462001c003000e 0x62a00ac007056a 0xb6425d825704fe 0x145c2aa80d90b7a)) (q (w 0x208400381090216 0x97c14f8145002a 0x97c0a280328047 0x282019c109053e) (w 0xee0848183011a 0x3a6a009c25f0025 0x42428c8615006a 0xee001803a806b))) (q (q (w 0xc01d808d0025 0x1c04b8e6c8027 0x4c001801f06f2 0x42415a82828077) (w 0x23614f8699000e 0x97c04680350065 0x1e94003829f0fde 0x23441414033943a)) (q (w 0x1fbc12f81450d32 0xd63d28109053e 0xd2019c3790065 0x79c77f88e7056a) (w 0xec00f89130066 0x4e0098003000e 0x4a019c02b04ad 0x162c011400d801a))))) (q (q (q (q (w 0xcc13d4007800e 0x257434c800708fe 0x1e9414f87ef04be 0x3400f8379002a) (w 0xa82001c0030026 0x235c1464007864a 0x1eac14f86c108fa 0x118470d852e801b)) (q (w 0xcb4543800f064a 0xa44dc8269115a 0xc64188830903ea 0xa7c361832506a6) (w 0xc22009c4b90006 0x9a446b8e7b0926 0x5614f86c108fa 0x23144738aa7123d))) (q (q (w 0x7d4188401f9256 0xb5c019c1ef0047 0x155201ac25f0926 0x75201dc61d0342) (w 0x87c1c0408d87b6 0x240404bc8e706ce 0xf1c0ea878e8143 0x7840e8804a81df)) (q (w 0x2402025c14f060a 0x28436180b7816e 0x844021892a81eb 0x97c24980330b7e) (w 0x1f1400980150006 0x4e47c87ab08c2 0x1eac14f825f105d 0x2da00ac8f111de)))) (q (q (q (w 0x2de3d5829f04be 0xd623080030069 0x4e3ec8013016d 0xb24085c3db1b4d) (w 0x46600188f91256 0x2404482810b0165 0x51600180151256 0x4c08cc7d90232)) (q (w 0x32009c119025e 0xb4425d4007800e 0xd4c18c83090226 0x1dd4355826d064a) (w 0xd2003c461000e 0x1c48088f906ce 0x1c143ec80b70026 0x27465440078026))) (q (q (w 0x168c48f87fb0ace 0x1de422385c1199e 0xa840ac801d0eea 0x86411582e505de) (w 0x27b461786c30422 0x42c4b480a107ce 0x24ac462890111f2 0xc46187ab000e)) (q (w 0x7407a8014803b 0x563d58007053e 0x7741f38625012d 0x24ac48088f90216) (w 0x51400a80070006 0x1f640098217000e 0x4540eb800c800f 0x111c08088e6801b)))))) (q (q (q (q (q (w 0x9740b2811b11ae 0x247c08a829f04be 0x14fc14583f1001a 0x24ac2ba89010f56) (w 0x46c150400d8006 0x31c0174013822a 0x97c12e81fd02ca 0x344628115053e)) (q (w 0x1474387400d800e 0xa7c12f8217105e 0x3448087ab022a 0x27a003c7d9000e) (w 0xc56e400d8006 0x244a00ec007002b 0xc003801d037e 0xdd420b8888800f))) (q (q (w 0x13ec4f68be9042a 0x15d41b3879108ae 0xbe001892a803b 0x1d4a01ac00702d1) (w 0x97c3f6812f0926 0x74c46a40978fde 0x56205bc7ef0fda 0x29fc09140f58226)) (q (w 0x1e9447c88e7012e 0x2b201ac035000e 0xd400380b7022a 0x58201ac00d000f) (w 0x9cc7794097888e 0x5400182bb018e 0xd200ac035000e 0x3c6456e4047808e)))) (q (q (q (w 0xd600380350006 0x11c4738ee11225 0x1e01a8015000e 0x561f385df0095) (w 0xd60f283e7098d 0x244c023c24d0549 0xf3c4b4404b91f2 0x4660f281ac8203)) (q (w 0xa7c3f78c6b0321 0xbac46841238f4a 0x1dd414f87ef18d6 0x4bc3ad41238246) (w 0x5163f984fd0926 0xdcc1cc80150975 0x3c1668302802b 0x1e3c0688069018a))) (q (q (w 0x2c13e406980c6 0x1fcc2f540c584da 0x59622789d481a3 0x12c00380af11f1) (w 0x1b0406240af8006 0xce0978032818b 0x844001825f0926 0x74c16989a882d3)) (q (w 0x97c635812309fa 0x1c05781238fde 0x5ce1f881d6815f 0xd84033802504a9) (w 0x1b0c0de800300ca 0x19608a811b053e 0x5cc489826b0549 0xc08a811b0512))))) (q (q (q (q (w 0x1941aa891282e7 0x1c001801302e6 0x97c0e64013815e 0x5ce1f8829680cb) (w 0x5ce0b981a31ec1 0xc49580c5115d 0x19c0088726818b 0x111c062891f1232)) (q (w 0x24044738115037a 0x2314001892b0afa 0x31612f829f0276 0x7e448283e31149) (w 0x7fc27e82d30976 0x1fcc14f8901022a 0x247c48c82948307 0x68c0db800f0306))) (q (q (w 0xa7c12f813b018a 0x5cc2be890111ce 0x31646280031256 0x175c57984e909a1) (w 0xafc09e803d0892 0xed409c8149177e 0x10443db8bcd1476 0x24144ed857906de)) (q (w 0x194588891f1232 0x240447380031256 0x31478c81150462 0x4ec50d8f18807b) (w 0xf44898add04be 0x1c001829f0026 0x1e0038123015e 0x93c4dc84131675)))) (q (q (q (w 0x157c62089350702 0x239c48283690f6e 0x208414f88f9118a 0x24ac3608791000e) (w 0x1c49482c90027 0x8942e7403d8006 0x23e446288e716e6 0x2be49580658ba6)) (q (w 0x344948003007a 0x8fc11b403d800e 0x88c12d81591756 0x1c141fc84bb0226) (w 0x90c1df40c58d82 0x24d44dc82690176 0x87c1c087690abe 0xbc47c88e7018a))) (q (q (w 0x1b04410829f07ce 0x562017c00d1252 0x4a05dc19904a6 0x1c494803d005e) (w 0x1c49480af0006 0x80c6e640138006 0xe041e38168805f 0x24141b4897d14be)) (q (w 0x4c164803d91f2 0x18c18840af801a 0x84410f83330e0a 0xe9412c8b43053a) (w 0xfc54280c581d6 0x231448f88e70d72 0x208449483e711f2 0x2bc0068013000e)))))))) (q (q (q (q (q (w 0xf60068013007a 0x11fc5ba82b3005d 0x9e436182ab0812 0x4c01e801f005f) (w 0x360018007001a 0x5c45d581ff1a41 0x79414f87f309c2 0x297c0a2401387ce)) (q (w 0x4c47c89050d82 0x52c0744013801a 0x1dc0c083110056 0xfe425d828f00f6) (w 0xb241f381e5002a 0x1fcc65684c4802b 0x22fc4708015043e 0xf9c0f288f5122a))) (q (q (w 0xfc0628120802b 0x231448f88e70d72 0xb2400a80e711f2 0x2084001892907ce) (w 0xe043c78168802b 0xda401788e714fe 0x4c00a88f9120a 0x7cc489800d000e)) (q (w 0x298c0a240138006 0x23e449488e70d82 0x56009800d000e 0x4840758a2b02a9) (w 0xfc685890514c6 0x231448f88e701ce 0x54017892b11f2 0x4c0068003000e)))) (q (q (q (w 0x3600181f31226 0x2dc056877502ad 0x1c00681231042 0xe82006c00315ba) (w 0x2084001892b0552 0x4e0068007022e 0x4c4bd8083141d 0x25ea009c00d000e)) (q (w 0x340ee801302ea 0x42c4954013800e 0xc47c80bf002b 0x1fcc24984428057) (w 0x239c531802f83d6 0x1c013802b11f2 0x12a006c013001a 0x2cba009c00d0006))) (q (q (w 0x27c091402b85f2 0x360098003001a 0x34001817315b9 0xf615289128027) (w 0x4e0068f190025 0x1394360847d07d5 0x337431a891f126a 0x15f42e981bb154e)) (q (w 0x17a025c0031256 0x2c444a8827d1f5a 0x1b0447380031256 0x239c025811505f6) (w 0x482025c8c51252 0x12c48f803f1586 0x24ac46288e70afa 0x2b7449488210006))))) (q (q (q (q (w 0x4c003800d0006 0xe003800d0f5a 0x1e1c380970a59 0x15a40a5806d01d1) (w 0x3623083f70782 0x3c13a877d1bb9 0x804156820b1c36 0xbd40878353064a)) (q (w 0x12e17a80dc8027 0x23bc46e808111e1 0x8fc158405f8006 0x12ea036c0dd028e) (w 0x3341c182d503fe 0xf9c16480df01ba 0x239c0368a7f120a 0x384084804b11f2))) (q (q (w 0x43c1b980f48097 0x12c495406d864a 0x12ec121800c8097 0x12c29282c907f2) (w 0x1a4c1e1407787ce 0x10a42b4835f00a6 0x12e408783e7028e 0xaba029c14f0f8a)) (q (w 0x3c4ef804d05be 0x43c1f3805302a6 0x80c0a780410972 0x11458940418082) (w 0x2fec4b28141101e 0x2dec0ac40458ba2 0x8ac0228531088e 0xe9c4f68c2f0432)))) (q (q (q (w 0x12ea022c6d107ce 0x23e4480804506c6 0xa242ba8485118a 0x23e2020c041021e) (w 0x106020821104ee 0x2314480821311cd 0x1dc02580030082 0x1161f382928083)) (q (w 0x1363c0877503fd 0xb540a58a0312c9 0x348425d83c10da2 0x95a029c2c907ce) (w 0x349c1df8079040e 0x14c10b824306c6 0x31b461785c9088e 0xdac1b68ae90e5a))) (q (q (w 0x239c10f83810ede 0x104164804511f2 0x1dc1f3804b0aea 0x70c19683708083) (w 0x4bc184890905ba 0xc192810f0496 0x127c01d40538972 0x24d42e481c30112)) (q (w 0x14c448482c700e2 0xc24188821b13a6 0x4bc18b8447039e 0xc00583250496) (w 0xd4c2ba878f00a6 0x17 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,124806784991399),(1,102),(2,144295842289561567779240803102436039573529),(3,604186074133402438430079230034),(5,298120754191101812216969646405137799020569),(6,5071127349454144147957663706480668),(9,7859218305040524845100),(10,954816450873630749),(11,140750441906220),(12,11601985131855335637184769679861059513225297756184),(13,51082724152840583100506175),(14,38386973823950984403296281),(15,7822320299547502059549),(17,584371778990724007074964209708),(19,106115154387097),(21,58156280691382996546322218572942319686),(22,9076816018191703588960),(23,106113140523052),(25,70125519857959036362457132),(26,869297543761887260),(27,15906611296),(28,1076488965278654567),(30,116561118486588),(32,60755643721119664482033692),(33,436895896656183325),(34,7121285486198861791260),(35,116556755902517),(37,110513871290396),(38,16846004425),(39,900820541056557159),(40,116560312934465),(43,70125630542929827496009892),(45,7969894265883154653280),(47,837769598330011700),(48,1153056760510505086),(49,869297541882413084),(50,54407860673284048130056221),(51,70126036420842893163659396),(52,66498041364278158012284956),(53,106113140097052),(54,112713432113196),(55,463903200232415267),(56,79724055724060),(57,106115422470188),(58,619041353202865438335719071788),(62,918811848412078109),(63,2587126029899132569121839824201979019992891396),(64,56628808704041),(69,64381978187826576906100761),(70,5608382208890250829853),(71,16118715083659572337251583732801060893),(72,7121235925710293500000),(73,31133086810818989466583065),(74,29140413947933),(76,102265856516151),(77,114912388030561),(78,3578997139462407987212),(79,116561118920801),(80,100066832850989),(81,756693258285949060),(82,797228950245154824),(84,1153056757490614455),(85,7416460408577932116064),(89,38386973706857394091696156),(90,12617949337),(92,106114214789246),(93,1062977068898230316),(94,74356059173763793182982173),(96,117658147291287),(97,117661972979867),(101,12147908636),(104,869298092913721388),(105,99517144965165),(106,959372284014288949),(110,14295515164),(111,14295277596),(112,14295670812),(114,869291495844200544),(115,954873082366599253),(118,140750441799840),(119,58337644350282688748757036),(120,986394433548173408),(121,106109314891804),(125,869295343665135713),(126,16321753078515690612342788),(127,60480052191273),(128,32439284441133),(130,9076770979995400216723),(131,67102282895142189979082780),(132,2007253),(133,436895896656257053),(134,1153051258321666193),(135,15638012073),(136,14295834821),(138,2007221),(140,106114214264860),(141,12148088997),(142,12482682925),(147,1112510068736827588),(148,100616656674969),(149,1908905),(150,8560081976654650449964),(151,1941548),(152,138000991568022),(153,13423091849),(154,118209782243472),(155,507614962566603453970093580332),(159,7121294492298537394231),(161,1925347),(162,1044945627421343788),(163,1859747),(166,106115489800318),(168,8707822575626961051692),(172,129757942939812),(173,864795044786577437),(174,3914950757861638431773952460488732),(175,65289927228433716745543816),(176,1099008066618687652),(177,1099008067021586596),(178,47834460659717),(179,106114550341660),(181,869295344537772128),(182,7120875587156192862236),(183,140752186957950),(185,12953493532),(187,14429905043),(188,14295801989),(189,905316444572622988),(190,117111478624300),(191,14832607260),(194,14295867589),(195,1941709),(196,900826040628486240),(198,61026586763311),(199,38387896264766051968630826),(205,1153058957989757024),(206,1908937),(207,9445840957363046039580),(209,12148056227),(213,58337423065914448143908893),(214,106114214789216),(215,9445602263278152982556),(216,1067482317256614069),(218,869295345074643070),(222,1099005867595432100),(225,7416383844085530689580),(226,11342512172),(228,58337423115468889397764125),(229,19042832368891128747065360),(234,5608382208890720657437),(236,106113677910112),(237,1062973771169169572),(238,106113677860892),(239,1126035162545168594),(241,1153049061714428000),(244,58337570639867037819969564),(245,106113677860960),(246,106113677795424),(248,5940563244048148340765),(249,14228324417),(250,116561655931021),(253,1099008064605159587),(254,129757942816931),(258,936859236700594309),(260,12617949347),(262,1058449278337572908),(263,12885336089),(265,3800412115392084123673),(267,1941722),(270,73753182877630196614463620),(272,106115020169382),(275,120960709206217),(276,128657491927237),(278,819747494715301917),(279,73753035303672658330419332),(281,972894631460675782),(282,1153051260469248096),(284,8560113508450655608995),(285,8560081979954259320968),(286,1098998169000501292),(287,11074297900),(288,12148056210),(290,7969961829223414095968),(291,905329639316201516),(292,117111478722729),(293,13154721836),(294,4362575925),(295,3772768372338461291498327674961945),(296,140751448383532),(298,99517614858376),(306,477900169165576248200763047964),(307,31132127499067310207008772),(311,13422501913),(322,783718705347706983),(323,819750800901554279),(325,3579055706600542281753),(328,117112149671980),(337,905332388095271008),(338,116556755902524),(339,117654254428189),(344,124259109773476),(346,117111478624409),(347,99517145047084),(348,4685936897922592776233),(352,463924643527991334),(353,990909030104375449),(354,16577650814),(356,120409476784156),(357,75566645439072129009442860),(359,134156190654633),(364,1044959372995371172),(369,1017930627264356516),(371,959366231331708969),(372,120410819076192),(376,7859128167069359874073),(377,905323042716328089),(379,1126035163149123747),(383,12953493548),(384,990909030104375392),(387,12214304821),(388,8707709976289287110700),(389,8707655929794820931628),(390,1044952225296973868),(391,819703516531785753),(392,8707709976288884260908),(395,16577273900),(397,12148056108),(398,92363339243565),(399,990912329042010313),(400,106115557138476),(401,527417163875865309062518538265),(402,11342749740),(404,100617059328044),(405,1126035160867184803),(408,8560307183028324966564),(415,1044952224692903980),(417,106115422920873),(418,134156190556324),(419,1044952225028677795),(420,9224471033375448555683),(421,77378668843675153561550892),(422,1062960025931423840),(423,572010485164728400),(425,106114751733804),(427,11879653420),(428,14295834720),(429,972894631594926176),(430,963858841145106578),(440,71939794175218854493814921),(443,1360467971391342600104274465262375585578090500),(445,117111478722604),(449,15234908292),(455,106115556130860),(461,797228950245154852),(471,851282596234371101),(484,122610244370528),(499,106115557187612),(504,106115557138460),(508,129205234262060),(516,8560190076241860485289),(517,8117540287063797440674),(526,171519594190328402101925363156717838516242),(530,9445575239485258448941),(557,1153056760309465214),(560,106115557187628),(562,131403116462125),(576,13423403111),(577,14362927207),(579,9076798001594171441248),(580,959367338091946110),(585,12953460780),(586,31435871731112847029248008),(589,102258138521641),(598,32439284441117),(599,8191327260608715497568),(606,414377899861417989),(622,1153039714657222752),(623,70125556787483128968052839),(625,77379370009135778993520736),(633,114912724066400),(635,14027432032),(637,30240126869509),(638,14027399264),(641,14026940512),(642,941364485729419361),(657,55313005295306851551469641),(665,837739356591939625),(673,38387232132428803246161937),(674,869298093518225452),(675,91817744228407),(690,391843407506751513),(693,4685909894469454659609),(694,9445804925265344708705),(697,131400095686697),(706,40134926139417),(707,119311441764448),(710,119311441666144),(711,119311441272928),(713,119311307448416),(714,119311307055200),(716,119310501748832),(720,977398780306587745),(725,1153058959533727870),(731,968391031161602144),(734,1108019663920160987),(741,122609975935072),(748,6510305365),(750,121510733455456),(752,128657692196892),(753,121510330736736),(755,4362526773),(756,3800358068347996520473),(757,1153027620096704556),(758,65289927250955012343316576),(759,995415378645057565),(764,160630891546948053393114602613965475487760),(766,4021719004379605180441),(775,122610245099616),(779,9445638276685834993760),(780,122606217838688),(784,1004422578033385569),(786,106115489931424),(788,141300130111585),(796,122610378874976),(798,122609573568608),(801,977396031057952864),(802,9445732885817342951520),(804,9445732885817342558304),(805,9445732885816805687392),(807,9445723876418527690848),(836,12147392540),(843,10268344348),(850,9445804940662265593952),(856,3800358072196287201305),(877,5192886188118604524571224812871777),(894,8043627189635743055916),(898,15906586668),(902,105557210341421),(913,16040943742),(917,16040452222),(920,1076488965479981159),(945,990902431893364832),(947,98960409075757),(967,106115556016156),(980,16577388670),(984,4685909876874986889241),(990,16846250110),(991,16846119038),(995,1130532163961700479),(1001,3394583744670962262041),(1004,117659959025761),(1007,6752080344761529720905),(1009,1153058960071049342),(1011,140753462083710),(1014,17248559230),(1016,141300197212256),(1017,17248559200),(1021,216056316706820),(1024,217706389553168),(1053,32988905971717),(1059,8117522257819062239384),(1063,106114684665952),(1065,9445804952206936621100),(1070,116012168577221),(1071,1004398384079945824),(1082,954852741401952285),(1085,30240126869539),(1089,584362711161498060632718368812),(1097,1098981125563645996),(1098,10779734354278186541230661527931663916847421603844),(1104,9076622338665695305831),(1107,8191322759758202986592),(1112,32988905938979),(1124,4026966035),(1126,138003340689534),(1127,436900846807425041),(1128,16845996158),(1133,118780872923781789647544352),(1135,463922444504809545),(1138,109962437927015),(1149,468396903785332753),(1156,100067035111527),(1163,106115019571228),(1165,1153058958459986046),(1169,12214247475),(1170,6641584528450663063560),(1181,98960409075741),(1190,117657945514073),(1200,954878033189175392),(1204,4026982453),(1218,12953550944),(1219,463904850171019305),(1225,99516675145756),(1226,531457195314036758),(1234,117661167190105),(1237,1071967225186164832),(1243,3911115109377417396240),(1245,1115663763749165848855449471942660),(1257,47834460618777),(1265,100616656674966),(1270,3691421732),(1271,73752592536779440232890396),(1279,100066833317991),(1288,824251651145777296),(1293,954832944353353757),(1294,16845856894),(1296,94019519832167),(1300,19647000130797662296588317),(1302,619044375517414482605505691751),(1315,25993897523213369436422148),(1319,12953460894),(1323,11879653534),(1327,3959857197),(1329,29140078370845),(1341,106114550341728),(1343,32439150157865),(1346,40134926082070),(1349,531457195314110505),(1355,360328107062009881),(1359,12282175574),(1362,382846103252631577),(1381,436884902009765917),(1383,106114550341785),(1385,77379370009135229238321248),(1386,436889298781052953),(1390,14228652184),(1399,16624427273292065200537604),(1406,16845824166),(1415,70125077059529627502141592),(1416,106115422920800),(1418,905329639316308121),(1422,213857293451268),(1423,4353868500592994476102),(1431,4353827965997123420182),(1434,270246217769132073),(1435,8560284664479895593158),(1452,463904850171043881),(1458,83018027180057),(1465,414377898519330841),(1484,6174728277),(1491,109961364119641),(1495,69822948237350),(1510,3136275280045185146885),(1518,50583441154067),(1524,436897545118228497),(1538,436895898602283033),(1540,117658348617879),(1548,32988905971753),(1550,436896998315237401),(1555,75322452344857),(1559,53332421574741),(1562,1153027620096647264),(1568,572022030372134943),(1571,25692736069540179337207812),(1581,409875950307074077),(1589,17248010336),(1590,48384216547405),(1602,1004417622379003936),(1608,6752080344761731047497),(1612,77379222417164391754752096),(1614,609121813219146096746908983337),(1620,1765480877145907216),(1625,382846103252623385),(1626,396339309143334929),(1643,436897544312922134),(1655,255037713018363356992864854041),(1669,3959857181),(1670,396339309344661509),(1672,4990007617582793082266803685818393),(1677,106115489931360),(1685,257522661147534504764931063812),(1687,436884902009823263),(1690,38387490386846387553165344),(1691,106114684493920),(1695,89070710702164),(1696,1004359347591594057),(1705,4353854988144777797702),(1723,3800421132487614578713),(1726,35667112131297494144983062),(1728,436884902143959069),(1752,968391031162069145),(1763,38387453524891685003911241),(1786,16510279827),(1790,756640475553046560),(1794,3579091737048036646929),(1804,100616455282840),(1807,3800421132487614603289),(1811,32040113307019470459617296),(1814,463901001746030614),(1817,1787958191875989522),(1818,3246955742287815188502),(1846,14295441436),(1847,14429905049),(1852,8781713156152967176329),(1856,117112149655684),(1857,100617059328150),(1877,5354813653491273922465216791248900),(1889,14295670946),(1904,436884901003075613),(1914,12148031641),(1925,53332153114653),(1932,12147957788),(1943,35737685041193),(1945,571992890361061405),(1979,968374536876777616)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2481078 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (w 0x1bbc48483710385 0x1c1425d830902b2 0xc9403688c50016 0xc3c7810f06a6) (w 0x2c04c89008017 0x2e00180410096 0x2c01dc11d11f1 0x59c2a2400b8082)) (q (w 0xd4c19282ad04ea 0x59a029c78f021e 0x1fb43a984410e56 0x14b41308d2a80ef) (w 0x5646208447049e 0x4bc249819d00ee 0x15d43c9878f090a 0x85411282110d5e))) (q (q (w 0x24141b483810006 0x12c46288f911ce 0x2e00580530082 0x2e00580410075) (w 0xee06581471325 0x2a020c7bf0655 0x41c527400b82e6 0x39bc16486210876)) (q (w 0x2a025c14d03ba 0x34d43f6405380d6 0x6743aa875309ca 0x1ae389812f0926) (w 0x3b203bc3e70299 0x241203cc1b50fda 0x2e412c83e7175e 0x24040ee8b150c4a)))) (q (q (q (w 0x236c654407b8016 0x1dc3e881cb0e2a 0xcd419e8905130e 0x98c59a8299079e) (w 0x239c4ff86af043e 0x45c480836700f6 0x1a5c02988f90aea 0x99203dc0030016)) (q (w 0x239c357821f14fe 0x14c47c807b004e 0x2c78c80030016 0x14e0ce81448017) (w 0x14c495821f02b9 0x23e408c88e706b2 0x84c029407b8016 0x1ea041c0031202))) (q (q (w 0x30d203dc00b122e 0x1ec3b187f302fe 0x46c02b400b8016 0x1df41714057821e) (w 0x7541ed83251a22 0x145c46281bb0b06 0x1ee11385c90b12 0xb1404bc5831a21)) (q (w 0x231447c81bb00f6 0x17242c485170016 0x2fa44dd407b844e 0x38b40c689ed09f6) (w 0x24042c188e713fe 0xa2c49540998006 0x240404c807b015b 0x2c46288f90a7e))))) (q (q (q (q (w 0x16242e4809680f7 0x23140dd8517044e 0x25e03d87af0016 0x1ebc2c180bd0015) (w 0x28b40758cd6815f 0x1f4c482838f143a 0x174c05780651a16 0x1ec3d780971256)) (q (w 0x23142c1800b11f2 0x92405640658006 0x14fc00580571202 0xe0c0d182b080af) (w 0x1ee07180cf001e 0x27fc109806b130d 0x30143b781bb1202 0x24ac005858311ce))) (q (q (w 0xe2c44a406b8006 0x47c6868bdd00d6 0x1abc03d892b0ba6 0x6ec032805711ce) (w 0x14fc46287930b06 0x15e001800b090a 0x1964b483db02f9 0x4c1ed87b10355)) (q (w 0x23e400580651202 0x196785892a8027 0x137a009c00b0026 0x17ec31984e5033a) (w 0x28b2035c0030222 0x1ac00187a9143a 0x241423080eb0062 0x342c5318cd7024a)))) (q (q (q (w 0x239c04c8f0b1256 0x23e44a681bb0026 0x15c00588c5126a 0xf04232856c8027) (w 0xd1c1f18a1d077e 0x1ee1bd819d0fda 0x21c19381f10885 0x1fb41a38285010a)) (q (w 0x24aa043c003033a 0x24d40098249183a 0x25e00588c500ae 0x1ec482836f0ac9) (w 0x24ac48087d904c6 0x239c49a800b183a 0x309c035407b8006 0x1ae60e892b0376))) (q (q (w 0x1ac3d48087073d 0x25c60e892b00f6 0x4c4628935129a 0xbca009c00b00ae) (w 0x15e2c8805502be 0xf6c035c19d067d 0x2404005811112d2 0xd9c04a824680f7)) (q (w 0x21e47c800b1202 0x89410a8d2b0a55 0x239c35782630086 0x24ac2ba85d3010e) (w 0x1214005890100f6 0x10e737800311f2 0x15c737813f1201 0xc0098043016a)))))) (q (q (q (q (q (w 0x15e088806a8087 0xc7c7408a630479 0x44408482c301b2 0x1394119406b8b2e) (w 0x2cd402b407b869e 0xad447388f91202 0x21c1e8841c810f 0x2d640c6819301f2)) (q (w 0x24044ff82631c5a 0x23e415a88e70d5e 0x72402b40878006 0x172403d80870016) (w 0xad42cb88e700d6 0x120c009800b0842 0xc47c8043126a 0x10c49a800b00ca))) (q (q (w 0x36c153892a80cb 0x2c009804300ca 0xb1422d84ba8027 0xd6c17487f10b96) (w 0x1f8a021c5930a2e 0x28c32740658dc6 0x13cc25d406b8946 0x38c0fd806500d6)) (q (w 0x3b0c3c1851b0482 0x4440848301024e 0x1fc4124859305d2 0x1ef402684ba80cb) (w 0x4c3f8816f0336 0x192c0bd885e809b 0x81453d818700fa 0x1fc400580ab069a)))) (q (q (q (w 0x1ae00984fd00a6 0x26ac03dc32f0e61 0xc08a82cf0442 0xd3401b806a810f) (w 0xd44142406b8026 0xc0ce823503fa 0x12bc2da85ee812b 0x1d8c27e819d166e)) (q (w 0x25e00985990016 0xf1204cc01306b1 0x284457e83af0182 0x2b4c4b489011a36) (w 0xdc10b832d065e 0x26ac0ec8a7b03da 0x1fcc27e81ad069a 0x2c009805307b6))) (q (q (w 0x306447340a391f2 0x2c02983db0146 0x21a005c8f90026 0x85a029c00b0026) (w 0x293c3ad803715a6 0x1fcc27e858d1932 0x2942214087833a 0x49407581a9073a)) (q (w 0x111c25280310242 0x21c241893513a6 0x4c27e87f3033a 0x239c35780830006) (w 0x264495857d00a6 0x14e00188c50026 0x98c07b89951209 0x1ea40b089010362))))) (q (q (q (q (w 0x14d400787870346 0x50c3de80e3019e 0x239c03285e30976 0x10c1248483126a) (w 0x23143c9811105d2 0x4c029800b022a 0x85c04a40438006 0x20c3d480f1073e)) (q (w 0x134241806b11ce 0x14c3f8800b118a 0xc021892b0026 0x25c04384828017) (w 0x264001800b0026 0x242402c82ae8017 0xc440bc830900e2 0x1e3c097824b064a))) (q (q (w 0x4e00183610016 0x274133841700fd 0x8ac10c82ef05ca 0xc4f6837f0422) (w 0x4c1b0891f0087 0x2c5d389230256 0x4e47c88c51202 0x1e041c180751209)) (q (w 0x58c0bc83c707a2 0x4bc125832503aa 0x4ac0098109011a 0x2424156401391f2) (w 0xc09783250612 0x4e7368012809b 0x134029c3db060d 0x4c47c812b06c2)))) (q (q (q (w 0x4c1e383068027 0x4ac019401391f2 0x24aa019c353064a 0x233c2f440138026) (w 0x38b41318aef0fa2 0x21ec27d871b16b2 0x240446289ff11ce 0x2c5d388f9123e)) (q (w 0x2b54473404d8006 0x1ae48f8065918a 0x1a5c026c0130099 0x38cc058800e80eb) (w 0x27b4097880102a2 0x1f4420c83db1c0a 0x2d644b480d9120a 0x239c2bf871b0102))) (q (q (w 0x247c495890113fe 0x1d4001800b11f2 0x39e2009c013009a 0xd140bc80590e62) (w 0xc9412581c5025e 0x472026c0030212 0x10240268045808a 0x9c47c812b06c2)) (q (w 0x23e404680130016 0x4ac1b08409009a 0x24ac0058013004e 0x2247bb81a6809b) (w 0x59c03885c50b7a 0x83419483110f8e 0x51c0a8823f0692 0x145c09784930212))))))) (q (q (q (q (q (q (w 0x1c607780dd0f5e 0x125203ac10913dd 0x2c48f8935007e 0x76c22388c50006) (w 0x37c03a8147047e 0x1d600585a1025e 0x1c6c0d984e70009 0x15ac1a786d1163e)) (q (w 0xfc23a84951b8e 0x2c48f89350bc2 0x231400185c90f32 0x2e9c473807100ea) (w 0x13447c800b11ca 0x2c03580030026 0x2d941d24005809a 0xfc10f829b04b2))) (q (q (w 0x239448f88c511ce 0x4c3d7804d0016 0x139c2fc40718006 0x150c54b871b0e2a) (w 0x87c23a85fb1b8e 0x1c446288e7126a 0x2c4728ba7123e 0x14001804d0f32)) (q (w 0x324449a400591f2 0x12046d8891f009b 0x12a038c0030016 0x2c48f404b87ce) (w 0x4c038800480eb 0x2c01940059256 0x231400e88e68027 0x149407780131202)))) (q (q (q (w 0x4ac1b08042803b 0x247c48088c51246 0x2c47c801d0142 0x11ba00ec0050aea) (w 0x942308059026e 0x92c00981c5055a 0x2c0958361064a 0x2884098800c8027)) (q (w 0x18c1fc86fd0976 0xc249878f0592 0x2e6410a8a46801b 0x17241c08bdd097a) (w 0x34482884706d2 0x2a9454281a901d6 0x1d446288e71966 0x14940058013003e))) (q (q (w 0x741c580050aea 0x234022400d91f2 0x17440c789b6803f 0x17f417087690eda) (w 0xe141c08b73066a 0x87c6598be9124a 0x7c61788e7007e 0x3448f86ad118a)) (q (w 0x142ba800b11f2 0x220a006c003003a 0x92c09782ad03ea 0x2c0958361064a) (w 0x1724034401d8006 0x1e6421081dd0032 0x24040408905022e 0x1764047401f8006))))) (q (q (q (q (w 0x2d6438d8419003e 0x24044ff88e70102 0x1494005801d11ca 0x7600188f90aea) (w 0x7448f8c91153d 0xc002800d0016 0x23ec20c8e26803b 0x87c1318b590032)) (q (w 0x27fc473871b0e2a 0x2cc48283e70c4a 0x1084480810b03ba 0x247c35681170aea) (w 0xc3cc800b11f2 0x239c025849a8033 0x7400c8027002a 0x34002852511f2))) (q (q (w 0x1d5c64287e6800b 0x11040d481670e56 0x1e3c3f6812f0926 0x140058ba7001b) (w 0x4341868504802b 0x2c095832504a2 0x24ac3f68065025e 0x2c00a8005123e)) (q (w 0x4c035800c802b 0x2e9c00280150a4a 0x404482400d8016 0x87c358401383d2) (w 0x2314480801311ce 0x2c006891f000a 0x23e2009c00311f2 0x4e006801300a6)))) (q (q (q (w 0xd84221840902cd 0x67a00ac00b0256 0x239a00cc7ed0f52 0x5400ec90514fe) (w 0x3447c87ed0032 0x239a00ac0050026 0x5447c8a63017a 0x2e9c00680130f52)) (q (w 0x17a006c0050016 0x4e0ee80b900ee 0x1e3c0ee87ed0bd5 0x2e403b801c802b) (w 0x4e009801503ba 0x2e436d872b159d 0x1fb4005812b06c2 0x12b448240158006))) (q (q (w 0x23e4009890100e6 0x239a00cc005001a 0x6200fc901166a 0x4c47c8015045a) (w 0x3407d800d000a 0xc40e24005800a 0x94422384e50932 0x1ab447387f30496)) (q (w 0x36001800500ea 0x121c1a2860f0975 0xc9445f81e30212 0x22dc2bc812b062e) (w 0x3413789a5117a 0x143f9800b0902 0x1401780030926 0x297c01a8904801b)))))) (q (q (q (q (q (w 0x3400288f911ce 0x14c00581888027 0x23e400988e7000a 0x6a4068400d801a) (w 0x23146858585071e 0x2c48f80f311f2 0x4c0b688f88027 0x298c47c4015800a)) (q (w 0x340028013002a 0x2c2c7805a8027 0xa641ed81ae802b 0x1abc10f8263166a) (w 0xe6c0b540198006 0x7400c89011a6e 0x1fcc10f86af0512 0x4c47c802f0006))) (q (q (w 0x1d5a002c005001a 0x8a40ed400d830e 0x1f9c48d87230f02 0x1dac6a087e68027) (w 0xb2a00cc0030582 0x22446884bb0286 0x4bc429850309ee 0x1c4c3f383c90c32)) (q (w 0x154200ec00301fe 0x172c162858f0d4a 0x3fc3898019126a 0x62012c00304c6) (w 0x239c49a871304c6 0x66001891f13fe 0x582013c02b1aa5 0x36c11740238046)))) (q (q (q (w 0x2c09580d70706 0x239c063811b022a 0x124c011402b800a 0x45400580e1025e) (w 0x141f8803b0636 0xbe03d80028047 0x5e0028321002d 0xd0c11085471209)) (q (w 0x24a018c00511ce 0xce00188c50376 0x2e9c131802300ea 0x8e01880030016) (w 0x5e01187f3002d 0x231401982130d11 0x2c5d38263000a 0x8e01880750006))) (q (q (w 0x1458885330005 0x240401880170046 0x8e05a8004802f 0xc0028289027d) (w 0x240400b802b0046 0x9540998442802f 0x8e002800b06c2 0x1e040cd402b8fda)) (q (w 0x12042db81f502c2 0x1fb400281150016 0x4bc24983110006 0x217402040318642) (w 0x58c0de8217030e 0x24d40008287058a 0x96436d8d770e56 0x46c095822106c2))))) (q (q (q (q (w 0x1d43f688c511ce 0x5c00281150016 0x26c3ab40018006 0xc8409784930622) (w 0xce002800b0636 0xdbc0198a8b19dd 0x24d41628061120a 0x1fb407f87130f26)) (q (w 0x231400180751c3e 0x239a000c0170002 0xc2019c0170056 0x16dc49582130636) (w 0x120403a8e1f126a 0x231400180050016 0x240401980170002 0x1409f80b48003))) (q (q (w 0xc01982890002 0x17742e340019202 0xc60b98004802f 0x9c40108177001d) (w 0x239c110836104aa 0x1d4002800115aa 0x403a88c5009a 0x162019c0030062)) (q (w 0xbc0108759014e 0x8841b0812b04aa 0x454005811b068a 0x39bc0194021800a) (w 0x403a804d0002 0xce3f6802f8006 0x6ec71a802311cd 0x2e9c01988c5123e)))) (q (q (q (w 0x1ea41d080eb0016 0x8e01780310002 0x4011802f01f5 0x293c03e80908047) (w 0x102c122835b026a 0x417f85170b0e 0x190a017c023000a 0x192432583310e9e)) (q (w 0x3a0a018c023000a 0xce427844306ba 0x4a01ac0e30009 0x186416c80e50e8e) (w 0x33c604838306ba 0x12042db8035070e 0x1fc405480f10016 0x43d480050742))) (q (q (w 0x12ea009c0030046 0x1f9c3de863d001a 0xd4439580e50b56 0x401180f10fe2) (w 0xa144508874801b 0xe7c0158013001a 0x43d480a907e2 0xc00280230fe2)) (q (w 0x4e06d8004801b 0x17401786390885 0x161c1228a4f006a 0x2c2408517114e) (w 0x1fcc000800501c2 0x2015c0030046 0xbe01187f30066 0xc410b853b03b5)))))))) (q (q (q (q (q (q (w 0x38643bf81a5002e 0x1fcc1cf8afd073a 0x8c0008985070e 0x9642f44017800a) (w 0xccc5278437002e 0x33c1c1800f005e 0xac47388c5130a 0x1448f87f30042)) (q (w 0xd4001800b0046 0x31b415c8376802f 0x48465a8c5b188e 0xfc0378bcd1966) (w 0x241447380e70f6e 0x844958075078e 0x245c4c287f31622 0x417f838b0016))) (q (q (w 0x5c01188c5000a 0x1f7a006c00d0006 0x1d3c10e864b0be6 0xe0c0338d370e8e) (w 0x1fcc49a80c7070e 0x35c0058985002a 0x454011801303d6 0x40068075000a)) (q (w 0x340f580790006 0x23e2000c0010046 0x1cc2002c001041e 0xd143a98505010a) (w 0xc941ab817d030a 0x42409782510496 0x2312005c0030256 0x44894005800a)))) (q (q (q (w 0x4314800a801b 0xc8c4f189008017 0x47c56580eb066e 0x3841a383d9123e) (w 0x2c0e385831d86 0xb9c473400b8256 0x2c1bd8013923e 0x564628005001a)) (q (w 0x544738ee101c1 0x14462800d0016 0x565878ec28017 0x5e00282b71d85) (w 0x54462808b1201 0x1408d812b002e 0x4c006800b06b2 0x140058359001a))) (q (q (w 0x12005c00115ba 0xdec002401381c2 0xbc415b88e6802b 0x1400a891f1d86) (w 0x6c6c04015801a 0x12140068013002a 0x8e448040178006 0xccc19b8ec30646)) (q (w 0xf640e0891f1596 0x14473812b002e 0x4c2c180151dc2 0x24d200bc8c5001a) (w 0x16dc24481b9061e 0x1400582490902 0xc0068013002e 0x541ec81b91bfa))))) (q (q (q (q (w 0x77a002c00d0026 0x145c1ad84bb11a2 0xba449a800b058a 0x142ae826f0ae2) (w 0x32002c8c5002e 0x45c002c00503e6 0x2c41d8eaa8017 0x562bf891e8027)) (q (w 0x148a00bce6d0009 0x179c4808a9f1922 0xad448f86ad0afe 0xc00688f911ce) (w 0x35f449a401b800a 0x65c0c989011b62 0x120448f8a291a5e 0x14001824d0382))) (q (q (w 0x10d42178339002a 0x5c0e088f9049a 0x3400d879300ae 0x23e200ac0050006) (w 0x6c00680151e5e 0xc1a00ac00501b6 0x3242928d3f0252 0x14736800d1276)) (q (w 0x23e200bc8f911ce 0x6e000800501aa 0x1ea401688cd05ed 0x542ca835b0212) (w 0xa440078901000a 0x6c1c183850422 0x5c49d88f91e66 0x3473680d90192)))) (q (q (q (w 0x39b447c8a63000a 0x1406d8005002e 0x27a00bc92b002b 0xaba00dc001002a) (w 0xc9402480291106 0x8ea010c0050006 0x12e4237873100aa 0x540018005096a)) (q (w 0xc2c25b80388047 0x5400181f508de 0x8341e3803c8053 0x8c014806d0976) (w 0x2584128875518d6 0x92c00d8021001e 0x4bc095832506ae 0x23e2010c001002a))) (q (q (w 0x540068023808e 0x4bc0ce80ba8053 0x2404635801c8057 0x8400d802911ce) (w 0x4a4096800e803b 0x86002812b06ae 0x17b2011c0150045 0x3f2014c0050b1e)) (q (w 0x2cbc464802d832a 0x142423a88b111be 0x239c48f89350af2 0x8c01488f9049a) (w 0x3c008802b0902 0x8400d838b0f26 0x5c005800d003a 0xd2c11a40118006)))))) (q (q (q (q (q (w 0x860028c6b025e 0x2324015c1650059 0x142423a88df165e 0xa448f89350af2) (w 0x23e412680210902 0x3400881f70046 0x741c587930036 0x4600180170016)) (q (w 0xa8c32285cb0905 0xc63584fd0b32 0x85c0ac401b800a 0x4c01384470b4a) (w 0x438683068027 0x295c01b8234803b 0x1463586170036 0x4400e88f88037))) (q (q (w 0x13c291891e803b 0x5c54f801b0ac6 0xc74013c0050006 0x443b388f9054a) (w 0x540068051003a 0x92c4b082508023 0xb14082401d802a 0x2402016c0050b1e)) (q (w 0x120400e802d0032 0x240118c6b0042 0xc00680510022 0x22440094019802a) (w 0x8ac58e87fb1012 0x11d41be82110432 0x24d41b386ad0af2 0x12040168901123e)))) (q (q (q (w 0x1e4c144812b0036 0xc00b82a50162 0x1d9c47c801f002a 0x3402880110032) (w 0xac5974013802a 0x142423a88df1162 0x239c48f89350af2 0x120447c8029049a)) (q (w 0x8c6358021003a 0x4405880090f26 0x4c1c5800d00a2 0x5400180170016) (w 0x239c3578c9c8013 0x23e415287a9004e 0x4c08180090ece 0x14008800d00a2))) (q (q (w 0xa004c0150006 0x14c400b40038902 0x462bc80168017 0x5a009c575002d) (w 0x174c00b40198a12 0x7600a80c28037 0x1200fc0150549 0x1664002402381ae)) (q (w 0xae0638004804f 0x56a016cf190009 0x5450d40018002 0xbe0698004802b) (w 0x5a018cef50009 0x940024007800e 0x5e0168008800b 0xac15b8023001d))))) (q (q (q (w 0x111c0fd40258012 0x6c08a80310016 0x5c004831b0026 0x454449400b825e) (w 0x6400340138636 0x37d41c48383126a 0x240401187a90052 0xc48f8011000a)) (q (w 0xf3400f8c6b0042 0x239c0058013120a 0x5c004831b022a 0x1e006812f004a) (w 0x2e003802f0011 0x138a008c01d0f0d 0x9c3a88217006e 0x4e635819d09fa))) (q (q (w 0x4c0018005123d 0xcec5658c6b0ae6 0x5400588e707b2 0xe0038017001a) (w 0x287426e80110849 0x3c1c182090002 0x2404011802b0f52 0xcec5658c6b0006)) (w 0x3400a83d911ce 0x1c0048115002e 0x16 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1.H3 := by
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
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z360 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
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
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z405 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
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
  have Z493 := (m.sepC 10 (by decide))
  have Z494 := (m.upC 10 0 [11, 8, 14] (by decide))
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
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z553 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z567 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z668 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z674 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z688 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z697 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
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
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z769 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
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
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z865 := (m.upC 17 0 [16, 19, 21] (by decide))
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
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
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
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
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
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
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1091 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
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
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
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
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1448 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1451 := (m.upC 28 0 [29, 30, 60] (by decide))
  have Z1457 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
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
  have Z1523 := (m.lowC 29 0 [28, 31, 25, 13, 61] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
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
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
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
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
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
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1931 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2024 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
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
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2225 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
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
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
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
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2506 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2640 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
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
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2714 := (m.upC 52 0 [54, 60, 36] (by decide))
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
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2772 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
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
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3227 := (m.upC 62 0 [60, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3330 := (m.bitC 1 1 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3935 := (m.pairC 2 0 61 0 (by decide))
  have Z3936 := (m.pairC 2 1 61 0 (by decide))
  have Z3940 := (m.pairC 11 0 19 0 (by decide))
  have Z3942 := (m.pairC 11 0 25 0 (by decide))
  have Z3943 := (m.pairC 11 0 26 0 (by decide))
  have Z3948 := (m.pairC 11 0 35 0 (by decide))
  have Z3951 := (m.pairC 11 0 41 0 (by decide))
  have Z3952 := (m.pairC 11 0 42 0 (by decide))
  have Z3953 := (m.pairC 11 0 47 0 (by decide))
  have Z3958 := (m.pairC 11 0 61 0 (by decide))
  have Z3959 := (m.pairC 11 0 62 0 (by decide))
  have Z3960 := (m.pairC 13 0 19 0 (by decide))
  have Z3962 := (m.pairC 13 0 25 0 (by decide))
  have Z3964 := (m.pairC 13 0 28 0 (by decide))
  have Z3965 := (m.pairC 13 0 31 0 (by decide))
  have Z3968 := (m.pairC 13 0 35 0 (by decide))
  have Z3971 := (m.pairC 13 0 41 0 (by decide))
  have Z3972 := (m.pairC 13 0 42 0 (by decide))
  have Z3975 := (m.pairC 13 0 50 0 (by decide))
  have Z3978 := (m.pairC 13 0 61 0 (by decide))
  have Z3979 := (m.pairC 13 0 62 0 (by decide))
  have Z3981 := (m.pairC 19 0 25 0 (by decide))
  have Z3987 := (m.pairC 19 0 35 0 (by decide))
  have Z3990 := (m.pairC 19 0 41 0 (by decide))
  have Z3991 := (m.pairC 19 0 42 0 (by decide))
  have Z3994 := (m.pairC 19 0 50 0 (by decide))
  have Z3997 := (m.pairC 19 0 61 0 (by decide))
  have Z4002 := (m.pairC 21 0 31 0 (by decide))
  have Z4005 := (m.pairC 21 0 35 0 (by decide))
  have Z4015 := (m.pairC 21 0 61 0 (by decide))
  have Z4017 := (m.pairC 25 0 26 0 (by decide))
  have Z4018 := (m.pairC 25 0 28 0 (by decide))
  have Z4022 := (m.pairC 25 0 35 0 (by decide))
  have Z4025 := (m.pairC 25 0 41 0 (by decide))
  have Z4026 := (m.pairC 25 0 42 0 (by decide))
  have Z4032 := (m.pairC 25 0 61 0 (by decide))
  have Z4033 := (m.pairC 25 0 62 0 (by decide))
  have Z4041 := (m.pairC 26 0 41 0 (by decide))
  have Z4042 := (m.pairC 26 0 42 0 (by decide))
  have Z4048 := (m.pairC 26 0 61 0 (by decide))
  have Z4053 := (m.pairC 28 0 35 0 (by decide))
  have Z4063 := (m.pairC 28 0 61 0 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4070 := (m.pairC 31 0 41 0 (by decide))
  have Z4071 := (m.pairC 31 0 42 0 (by decide))
  have Z4072 := (m.pairC 31 0 47 0 (by decide))
  have Z4073 := (m.pairC 31 0 49 0 (by decide))
  have Z4074 := (m.pairC 31 0 50 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4105 := (m.pairC 35 0 41 0 (by decide))
  have Z4106 := (m.pairC 35 0 42 0 (by decide))
  have Z4107 := (m.pairC 35 0 47 0 (by decide))
  have Z4108 := (m.pairC 35 0 49 0 (by decide))
  have Z4109 := (m.pairC 35 0 50 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4128 := (m.pairC 38 0 61 0 (by decide))
  have Z4129 := (m.pairC 38 1 61 0 (by decide))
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
  have Z4153 := (m.pairC 49 0 50 0 (by decide))
  have Z4156 := (m.pairC 49 0 61 0 (by decide))
  have Z4157 := (m.pairC 49 0 62 0 (by decide))
  have Z4160 := (m.pairC 50 0 61 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h28 h56 h58 h60 h62 h64 h74 h89 h92 h95 h126 h188
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u62 := negOk (f:=f) (i:=62) (fun eq => h62 ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u89 := negOk (f:=f) (i:=89) (fun eq => h89 ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u10 := (R u74 Z440 74)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u124 := (R u60 Z3052 60)
  have u206 := (R u188 Z3858 188)
  have u208 := (R u188 Z3859 188)
  have u209 := (R u188 Z3860 188)
  have u210 := (R u209 Z3861 209)
  have u212 := (R u188 Z3862 188)
  have u214 := (R u188 Z3863 188)
  have u207 := (R u208 Z3875 208)
  have u205 := (R u206 Z3881 206)
  have u191 := (R Z3883 u210 210)
  have u5 := Z3893
  have u69 := Z3894
  have u3 := (R (R Z3935 u62 62) u126 126)
  have u67 := (R (R Z3936 u62 62) u126 126)
  have u33 := (R (R Z4099 u62 62) u126 126)
  have u97 := (R (R Z4100 u62 62) u126 126)
  have u39 := (R (R Z4128 u62 62) u126 126)
  have u103 := (R (R Z4129 u62 62) u126 126)
  have u120 := (R (R (R Z4163 u56 56) u62 62) u126 126)
  have u130 := (R Z3330 u207 207)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u136 := (R Z3394 u210 210)
  have u137 := (R Z3401 u205 205)
  have u140 := (R Z3437 u213 213)
  have u142 := (R Z3452 u207 207)
  have u143 := (R Z3460 u205 205)
  have u145 := (R Z3477 u205 205)
  have u148 := (R Z3512 u211 211)
  have u150 := (R Z3528 u207 207)
  have u151 := (R Z3536 u205 205)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3616 u210 210)
  have u164 := (R Z3656 u211 211)
  have u166 := (R Z3672 u207 207)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u181 := (R Z3801 u205 205)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2481078 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3323,(R u1 Z5 1),(R u1 Z5 1)⟩,(R u1 Z825 1),Z1557,Z2394⟩,⟨⟨(R (R u7 (R (R Z317 u3 3) u5 5) 7) u39 39),Z3696,(R (R u7 (R (R Z317 u3 3) u5 5) 7) u39 39),(R (R u7 (R (R Z317 u3 3) u5 5) 7) u39 39)⟩,Z961,(R (R (R Z1814 u67 67) u97 97) u103 103),Z2591⟩,⟨⟨(R Z519 u3 3),(R (R Z4048 u62 62) u126 126),(R Z519 u3 3),(R Z519 u3 3)⟩,Z1107,(R u120 Z2056 120),(R (R Z2777 u56 56) u62 62)⟩,⟨Z702,(R (R (R (R Z1312 u10 10) u28 28) u58 58) u154 154),Z2241,(R u121 Z2939 121)⟩⟩,⟨⟨⟨(R u74 (R u65 Z63 65) 74),Z3424,(R u74 (R u65 Z63 65) 74),(R u74 (R u65 Z63 65) 74)⟩,Z876,Z1606,(R Z2429 u103 103)⟩,⟨⟨(R u71 Z364 71),Z3816,(R u71 Z364 71),(R u71 Z364 71)⟩,Z997,Z1865,Z2645⟩,⟨⟨(R (R (R Z570 u10 10) u28 28) u140 140),Z4113,(R (R (R Z570 u10 10) u28 28) u140 140),(R (R (R Z570 u10 10) u28 28) u140 140)⟩,(R u7 Z1149 7),(R u121 Z2109 121),(R u120 Z2833 120)⟩,⟨(R u71 Z742 71),(R (R (R Z1390 u89 89) u92 92) u95 95),(R Z2274 u124 124),(R u57 Z3014 57)⟩⟩,⟨⟨⟨(R Z162 u3 3),Z3505,(R Z162 u3 3),(R Z162 u3 3)⟩,Z899,(R Z1656 u95 95),Z2476⟩,⟨⟨(R u65 Z424 65),Z3952,(R u65 Z424 65),(R u65 Z424 65)⟩,Z1041,(R u37 Z1907 37),(R u120 Z2679 120)⟩,⟨⟨(R Z623 u5 5),(R (R Z4156 u62 62) u126 126),(R Z623 u5 5),(R Z623 u5 5)⟩,Z1199,Z2183,(R u120 Z2894 120)⟩,⟨Z774,(R (R Z1496 u89 89) u95 95),(R u101 Z2317 101),(R u121 Z3144 121)⟩⟩,⟨⟨⟨Z261,Z3633,Z261,Z261⟩,Z924,Z1751,(R u121 Z2519 121)⟩,⟨⟨(R u74 Z485 74),Z3990,(R u74 Z485 74),(R u74 Z485 74)⟩,Z1078,(R u101 Z1939 101),(R Z2722 u181 181)⟩,⟨Z668,(R u120 Z1226 120),Z2225,(R u57 Z2921 57)⟩,⟨Z798,(R Z1525 u62 62),Z2362,Z3258⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3351,(R u65 Z21 65),(R u65 Z21 65)⟩,(R u65 Z849 65),Z1562,(R Z2404 u39 39)⟩,⟨⟨(R (R u71 (R (R Z333 u67 67) u69 69) 71) u103 103),Z3742,(R (R u71 (R (R Z333 u67 67) u69 69) 71) u103 103),(R (R u71 (R (R Z333 u67 67) u69 69) 71) u103 103)⟩,Z970,Z1820,Z2606⟩,⟨⟨Z526,Z4070,Z526,Z526⟩,Z1124,(R u57 Z2067 57),(R u120 Z2791 120)⟩,⟨(R u7 Z713 7),(R (R Z1336 u89 89) u92 92),Z2251,(R u121 Z2980 121)⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3443,(R u65 Z68 65),(R u65 Z68 65)⟩,Z880,Z1620,Z2435⟩,⟨⟨(R u71 Z368 71),Z3821,(R u71 Z368 71),(R u71 Z368 71)⟩,Z1009,Z1869,Z2650⟩,⟨⟨(R u74 Z574 74),Z4135,(R u74 Z574 74),(R u74 Z574 74)⟩,(R u71 Z1165 71),(R (R Z2138 u58 58) u170 170),(R u120 Z2839 120)⟩,⟨Z758,Z1448,(R u37 Z2281 37),(R u121 Z3038 121)⟩⟩,⟨⟨⟨Z181,Z3547,Z181,Z181⟩,Z904,Z1723,Z2484⟩,⟨⟨(R u74 Z470 74),Z3960,(R u74 Z470 74),(R u74 Z470 74)⟩,Z1051,(R u37 Z1911 37),(R u120 Z2686 120)⟩,⟨Z629,Z1210,(R Z2193 u171 171),(R u120 Z2900 120)⟩,⟨Z778,Z1501,Z2329,Z3211⟩⟩,⟨⟨⟨(R Z270 u5 5),Z3647,(R Z270 u5 5),(R Z270 u5 5)⟩,(R Z938 u3 3),Z1755,(R u121 Z2532 121)⟩,⟨⟨(R u74 Z490 74),Z4002,(R u74 Z490 74),(R u74 Z490 74)⟩,Z1089,Z2024,(R u101 Z2736 101)⟩,⟨(R Z676 u142 142),(R u57 Z1242 57),(R u60 Z2229 60),(R u57 Z2925 57)⟩,⟨Z802,Z1531,Z2373,(R Z3262 u95 95)⟩⟩⟩,⟨⟨⟨⟨Z35,Z3372,Z35,Z35⟩,Z864,Z1566,Z2411⟩,⟨⟨(R u7 Z339 7),Z3752,(R u7 Z339 7),(R u7 Z339 7)⟩,Z976,Z1837,(R Z2618 u179 179)⟩,⟨⟨Z538,Z4074,Z538,Z538⟩,Z1128,(R u57 Z2080 57),(R Z2804 u126 126)⟩,⟨(R u7 Z720 7),Z1358,Z2258,(R u60 (R u57 Z3000 57) 60)⟩⟩,⟨⟨⟨Z141,Z3469,Z141,Z141⟩,Z884,(R (R Z1630 u64 64) u160 160),(R (R Z2458 u64 64) u176 176)⟩,⟨⟨Z387,Z3854,Z387,Z387⟩,(R Z1020 u92 92),(R u37 Z1885 37),Z2657⟩,⟨⟨Z581,Z4141,Z581,Z581⟩,(R Z1177 u95 95),(R (R (R Z2143 u10 10) u58 58) u170 170),(R Z2858 u103 103)⟩,⟨Z764,Z1459,(R u37 Z2294 37),Z3105⟩⟩,⟨⟨⟨Z185,Z3601,Z185,Z185⟩,Z908,Z1728,Z2488⟩,⟨⟨(R u74 Z477 74),Z3968,(R u74 Z477 74),(R u74 Z477 74)⟩,Z1058,(R Z1931 u166 166),Z2700⟩,⟨Z637,(R u120 Z1217 120),Z2217,(R u120 Z2906 120)⟩,⟨Z787,Z1506,Z2340,Z3231⟩⟩,⟨⟨⟨Z287,Z3665,Z287,Z287⟩,Z945,(R Z1763 u97 97),(R (R Z2562 u58 58) u178 178)⟩,⟨⟨Z497,Z4018,Z497,Z497⟩,Z1094,(R (R Z2035 u39 39) u56 56),(R u101 Z2745 101)⟩,⟨Z682,(R u57 Z1250 57),(R u60 Z2233 60),(R (R (R u57 Z2929 57) u58 58) u185 185)⟩,⟨Z806,Z1538,(R Z2381 u126 126),Z3300⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),Z3385,(R u1 Z41 1),(R u1 Z41 1)⟩,Z869,Z1572,Z2418⟩,⟨⟨(R u7 Z343 7),Z3757,(R u7 Z343 7),(R u7 Z343 7)⟩,(R (R Z992 u28 28) u148 148),(R Z1844 u164 164),Z2641⟩,⟨⟨Z551,Z4107,Z551,Z551⟩,(R u7 Z1139 7),(R u121 Z2096 121),Z2821⟩,⟨(R Z728 u143 143),(R (R Z1365 u28 28) u155 155),Z2267,(R u57 Z3010 57)⟩⟩,⟨⟨⟨Z158,Z3495,Z158,Z158⟩,Z892,Z1647,Z2465⟩,⟨⟨(R u1 Z405 1),Z3942,(R u1 Z405 1),(R u1 Z405 1)⟩,Z1025,(R u101 Z1901 101),(R u60 Z2667 60)⟩,⟨⟨Z602,Z4147,Z602,Z602⟩,Z1187,(R u74 Z2158 74),(R u120 Z2889 120)⟩,⟨Z770,(R Z1472 u157 157),(R u101 Z2310 101),(R u57 Z3123 57)⟩⟩,⟨⟨⟨(R Z189 u67 67),Z3609,(R Z189 u67 67),(R Z189 u67 67)⟩,Z917,(R Z1735 u33 33),(R u57 Z2499 57)⟩,⟨⟨(R u74 Z481 74),(R (R Z3978 u62 62) u126 126),(R u74 Z481 74),(R u74 Z481 74)⟩,(R Z1072 u69 69),(R u101 Z1935 101),(R u37 Z2712 37)⟩,⟨(R Z651 u69 69),Z1222,Z2221,(R u120 Z2910 120)⟩,⟨Z794,Z1514,(R Z2353 u62 62),(R (R Z3235 u64 64) u191 191)⟩⟩,⟨⟨⟨Z291,Z3689,Z291,Z291⟩,Z952,(R (R (R Z1788 u3 3) u33 33) u39 39),(R (R Z2567 u58 58) u178 178)⟩,⟨⟨Z509,(R (R Z4032 u62 62) u126 126),Z509,Z509⟩,(R Z1099 u150 150),Z2052,Z2760⟩,⟨Z688,Z1288,(R u60 Z2237 60),(R u121 Z2933 121)⟩,⟨(R u1 Z814 1),(R Z1551 u126 126),Z2386,Z3318⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3324,(R u1 Z6 1),(R u1 Z6 1)⟩,(R Z833 u145 145),Z1558,Z2395⟩,⟨⟨(R u71 Z320 71),Z3701,(R u71 Z320 71),(R u71 Z320 71)⟩,(R Z964 u67 67),(R (R (R Z1817 u67 67) u97 97) u103 103),Z2592⟩,⟨⟨Z522,Z4053,Z522,Z522⟩,Z1109,(R u120 Z2057 120),(R u120 Z2780 120)⟩,⟨Z705,(R (R (R Z1313 u10 10) u58 58) u154 154),(R u60 Z2242 60),(R u121 Z2940 121)⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3425,(R u65 Z64 65),(R u65 Z64 65)⟩,Z877,Z1608,(R Z2430 u103 103)⟩,⟨⟨(R u71 Z365 71),Z3817,(R u71 Z365 71),(R u71 Z365 71)⟩,Z999,Z1866,Z2646⟩,⟨⟨(R (R Z571 u28 28) u140 140),Z4132,(R (R Z571 u28 28) u140 140),(R (R Z571 u28 28) u140 140)⟩,(R Z1151 u151 151),(R Z2112 u97 97),(R u120 Z2834 120)⟩,⟨(R u71 Z746 71),(R (R Z1391 u89 89) u92 92),(R Z2275 u124 124),(R u57 Z3015 57)⟩⟩,⟨⟨⟨(R Z163 u3 3),Z3519,(R Z163 u3 3),(R Z163 u3 3)⟩,Z901,(R (R Z1657 u92 92) u95 95),Z2479⟩,⟨⟨(R u65 Z431 65),Z3953,(R u65 Z431 65),(R u65 Z431 65)⟩,(R Z1046 u5 5),(R u37 Z1908 37),(R u120 Z2680 120)⟩,⟨⟨(R Z625 u5 5),Z4157,(R Z625 u5 5),(R Z625 u5 5)⟩,(R Z1205 u56 56),Z2185,(R u120 Z2895 120)⟩,⟨Z775,(R Z1498 u89 89),(R u101 Z2320 101),(R u121 Z3149 121)⟩⟩,⟨⟨⟨Z264,Z3635,Z264,Z264⟩,Z926,Z1752,(R u121 Z2523 121)⟩,⟨⟨(R u74 Z486 74),Z3991,(R u74 Z486 74),(R u74 Z486 74)⟩,Z1083,Z1957,(R u101 Z2729 101)⟩,⟨(R (R Z673 u10 10) u142 142),(R u120 Z1227 120),(R u60 Z2226 60),(R u57 Z2922 57)⟩,⟨Z799,Z1527,Z2366,(R Z3259 u95 95)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3352,(R u65 Z22 65),(R u65 Z22 65)⟩,(R u65 Z853 65),Z1563,(R Z2406 u39 39)⟩,⟨⟨Z334,Z3745,Z334,Z334⟩,Z971,Z1822,Z2613⟩,⟨⟨Z529,Z4071,Z529,Z529⟩,Z1125,(R u57 Z2070 57),(R u120 Z2792 120)⟩,⟨(R u7 Z714 7),Z1341,Z2253,(R u121 Z2981 121)⟩⟩,⟨⟨⟨(R u74 (R u65 Z69 65) 74),Z3445,(R u74 (R u65 Z69 65) 74),(R u74 (R u65 Z69 65) 74)⟩,Z881,(R (R Z1627 u28 28) u160 160),Z2439⟩,⟨⟨(R u71 Z369 71),Z3823,(R u71 Z369 71),(R u71 Z369 71)⟩,(R Z1017 u92 92),Z1870,Z2651⟩,⟨⟨(R u74 Z576 74),(R (R Z4138 u62 62) u126 126),(R u74 Z576 74),(R u74 Z576 74)⟩,(R u71 Z1167 71),(R (R (R Z2140 u10 10) u58 58) u170 170),(R u120 Z2841 120)⟩,⟨Z759,Z1449,(R u37 Z2284 37),(R u121 Z3039 121)⟩⟩,⟨⟨⟨Z182,Z3550,Z182,Z182⟩,Z905,Z1724,Z2485⟩,⟨⟨(R u74 Z472 74),Z3962,(R u74 Z472 74),(R u74 Z472 74)⟩,Z1053,(R u37 Z1913 37),Z2689⟩,⟨Z631,(R u120 Z1212 120),(R Z2194 u171 171),(R u120 Z2901 120)⟩,⟨Z779,Z1502,Z2330,Z3225⟩⟩,⟨⟨⟨Z284,Z3651,Z284,Z284⟩,(R Z940 u3 3),Z1757,(R Z2537 u97 97)⟩,⟨⟨Z493,Z4005,Z493,Z493⟩,Z1090,Z2026,(R u101 Z2738 101)⟩,⟨(R (R Z678 u10 10) u142 142),(R u57 Z1244 57),Z2230,(R u57 Z2926 57)⟩,⟨Z803,Z1532,(R Z2378 u126 126),(R Z3263 u95 95)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z3373,(R u1 Z36 1),(R u1 Z36 1)⟩,Z865,Z1568,Z2412⟩,⟨⟨(R u7 Z340 7),Z3753,(R u7 Z340 7),(R u7 Z340 7)⟩,Z977,(R Z1839 u164 164),(R Z2619 u179 179)⟩,⟨⟨(R Z540 u67 67),(R (R Z4077 u62 62) u126 126),(R Z540 u67 67),(R Z540 u67 67)⟩,Z1129,(R u57 Z2083 57),Z2806⟩,⟨(R u7 Z722 7),(R (R Z1362 u28 28) u155 155),Z2260,(R u60 (R u57 Z3001 57) 60)⟩⟩,⟨⟨⟨Z155,Z3488,Z155,Z155⟩,Z887,(R (R (R Z1631 u28 28) u64 64) u160 160),(R (R Z2460 u64 64) u176 176)⟩,⟨⟨(R u1 Z398 1),Z3866,(R u1 Z398 1),(R u1 Z398 1)⟩,(R Z1021 u92 92),(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u39 39),(R u60 Z2661 60)⟩,⟨⟨(R u74 Z583 74),Z4142,(R u74 Z583 74),(R u74 Z583 74)⟩,Z1182,Z2148,(R u120 Z2886 120)⟩,⟨Z765,(R Z1469 u157 157),(R Z2299 u173 173),(R u57 Z3116 57)⟩⟩,⟨⟨⟨Z186,Z3602,Z186,Z186⟩,Z909,Z1729,(R u57 Z2490 57)⟩,⟨⟨(R u74 Z478 74),Z3971,(R u74 Z478 74),(R u74 Z478 74)⟩,Z1060,(R u101 Z1932 101),(R u37 Z2703 37)⟩,⟨Z641,Z1219,Z2218,(R u120 Z2907 120)⟩,⟨Z788,Z1508,Z2342,(R (R Z3232 u64 64) u191 191)⟩⟩,⟨⟨⟨Z288,Z3666,Z288,Z288⟩,Z947,Z1765,(R (R Z2563 u58 58) u178 178)⟩,⟨⟨Z499,Z4022,Z499,Z499⟩,Z1095,Z2048,(R u101 Z2746 101)⟩,⟨(R u74 Z683 74),(R u57 Z1251 57),Z2234,(R u121 Z2930 121)⟩,⟨Z807,Z1540,Z2382,(R u120 Z3310 120)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z42 1),Z3386,(R u1 Z42 1),(R u1 Z42 1)⟩,Z871,Z1574,Z2420⟩,⟨⟨(R u7 Z344 7),Z3810,(R u7 Z344 7),(R u7 Z344 7)⟩,(R (R Z994 u28 28) u148 148),Z1845,Z2642⟩,⟨⟨Z553,Z4108,Z553,Z553⟩,(R u7 Z1145 7),(R u121 Z2100 121),Z2824⟩,⟨(R u71 Z733 71),(R (R Z1366 u28 28) u155 155),(R Z2270 u124 124),(R u57 Z3011 57)⟩⟩,⟨⟨⟨Z159,Z3500,Z159,Z159⟩,Z894,(R (R Z1653 u92 92) u95 95),Z2466⟩,⟨⟨(R (R Z410 u10 10) u137 137),Z3943,(R (R Z410 u10 10) u137 137),(R (R Z410 u10 10) u137 137)⟩,Z1027,(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u103 103),(R u120 Z2674 120)⟩,⟨⟨Z605,Z4148,Z605,Z605⟩,Z1193,(R u74 Z2161 74),(R u120 Z2890 120)⟩,⟨Z771,(R Z1473 u157 157),(R u101 Z2311 101),(R u57 Z3124 57)⟩⟩,⟨⟨⟨(R Z190 u67 67),Z3610,(R Z190 u67 67),(R Z190 u67 67)⟩,Z919,(R Z1737 u33 33),(R u57 Z2503 57)⟩,⟨⟨(R u74 Z482 74),Z3979,(R u74 Z482 74),(R u74 Z482 74)⟩,(R Z1073 u69 69),(R u101 Z1936 101),(R u37 Z2714 37)⟩,⟨Z652,(R u120 Z1223 120),Z2222,(R u120 Z2911 120)⟩,⟨Z795,Z1517,(R Z2354 u62 62),(R (R Z3236 u64 64) u191 191)⟩⟩,⟨⟨⟨Z293,Z3690,Z293,Z293⟩,Z954,(R (R (R Z1791 u3 3) u33 33) u39 39),Z2588⟩,⟨⟨Z512,Z4033,Z512,Z512⟩,(R Z1100 u150 150),(R u120 Z2053 120),Z2772⟩,⟨(R u74 Z689 74),Z1293,Z2238,(R u121 Z2935 121)⟩,⟨(R u1 Z817 1),Z1554,Z2388,Z3319⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z3327,(R u1 Z15 1),(R u1 Z15 1)⟩,(R u65 Z840 65),Z1559,Z2398⟩,⟨⟨(R u71 Z321 71),Z3703,(R u71 Z321 71),(R u71 Z321 71)⟩,(R Z966 u67 67),Z1818,Z2593⟩,⟨⟨Z523,(R (R Z4063 u62 62) u126 126),Z523,Z523⟩,Z1112,(R Z2059 u103 103),(R u120 Z2783 120)⟩,⟨(R u7 Z707 7),(R (R (R (R Z1314 u10 10) u28 28) u58 58) u154 154),(R u60 Z2243 60),(R u121 Z2942 121)⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3427,(R u65 Z65 65),(R u65 Z65 65)⟩,Z878,Z1609,(R Z2432 u103 103)⟩,⟨⟨(R u71 Z366 71),Z3818,(R u71 Z366 71),(R u71 Z366 71)⟩,Z1002,Z1867,Z2647⟩,⟨⟨(R (R (R Z572 u10 10) u28 28) u140 140),Z4133,(R (R (R Z572 u10 10) u28 28) u140 140),(R (R (R Z572 u10 10) u28 28) u140 140)⟩,(R u71 Z1158 71),Z2117,(R u120 Z2836 120)⟩,⟨(R u71 Z749 71),(R (R Z1393 u89 89) u95 95),Z2276,(R u121 Z3036 121)⟩⟩,⟨⟨⟨(R Z164 u3 3),Z3524,(R Z164 u3 3),(R Z164 u3 3)⟩,Z902,(R Z1658 u92 92),Z2482⟩,⟨⟨(R u74 Z467 74),(R (R Z3958 u62 62) u126 126),(R u74 Z467 74),(R u74 Z467 74)⟩,(R Z1049 u5 5),(R u37 Z1909 37),Z2683⟩,⟨⟨Z626,(R (R Z4160 u62 62) u126 126),Z626,Z626⟩,(R Z1206 u56 56),Z2188,(R u120 Z2896 120)⟩,⟨Z776,(R (R Z1499 u89 89) u95 95),(R u101 Z2322 101),(R u121 Z3150 121)⟩⟩,⟨⟨⟨Z267,Z3644,Z267,Z267⟩,Z932,Z1753,(R u121 Z2525 121)⟩,⟨⟨(R u74 Z487 74),Z3994,(R u74 Z487 74),(R u74 Z487 74)⟩,Z1087,Z2011,(R u101 Z2732 101)⟩,⟨(R (R Z674 u10 10) u142 142),(R u120 Z1228 120),Z2227,(R u57 Z2923 57)⟩,⟨Z800,Z1528,Z2368,(R Z3260 u95 95)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3353,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u65 Z856 65),Z1564,(R Z2408 u39 39)⟩,⟨⟨(R u7 Z335 7),Z3746,(R u7 Z335 7),(R u7 Z335 7)⟩,Z973,Z1825,(R Z2615 u179 179)⟩,⟨⟨Z531,Z4072,Z531,Z531⟩,Z1126,(R u57 Z2074 57),(R u120 Z2795 120)⟩,⟨(R u7 Z716 7),Z1353,Z2254,(R u121 Z2982 121)⟩⟩,⟨⟨⟨(R u74 (R u65 Z70 65) 74),Z3446,(R u74 (R u65 Z70 65) 74),(R u74 (R u65 Z70 65) 74)⟩,Z882,(R (R (R Z1628 u28 28) u64 64) u160 160),(R (R Z2456 u64 64) u176 176)⟩,⟨⟨(R u71 Z370 71),Z3824,(R u71 Z370 71),(R u71 Z370 71)⟩,(R Z1018 u92 92),(R u37 Z1875 37),(R u60 Z2655 60)⟩,⟨⟨Z577,Z4139,Z577,Z577⟩,(R u71 Z1171 71),(R (R (R Z2141 u10 10) u58 58) u170 170),Z2843⟩,⟨Z761,Z1451,(R u37 Z2285 37),(R u121 Z3040 121)⟩⟩,⟨⟨⟨Z183,Z3598,Z183,Z183⟩,Z906,Z1726,Z2486⟩,⟨⟨(R u74 Z473 74),Z3964,(R u74 Z473 74),(R u74 Z473 74)⟩,Z1054,(R u37 Z1914 37),(R u120 Z2692 120)⟩,⟨Z632,Z1213,(R Z2195 u171 171),(R u120 Z2902 120)⟩,⟨Z780,Z1503,Z2333,Z3226⟩⟩,⟨⟨⟨Z285,Z3661,Z285,Z285⟩,(R Z943 u3 3),Z1758,Z2541⟩,⟨⟨Z494,(R (R Z4015 u62 62) u126 126),Z494,Z494⟩,Z1091,Z2029,(R u101 Z2740 101)⟩,⟨(R u74 Z679 74),(R u57 Z1245 57),(R u60 Z2231 60),(R u57 Z2927 57)⟩,⟨Z804,Z1534,(R Z2379 u126 126),(R u120 Z3298 120)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3382,(R u1 Z38 1),(R u1 Z38 1)⟩,Z866,Z1569,Z2414⟩,⟨⟨(R u7 Z341 7),Z3754,(R u7 Z341 7),(R u7 Z341 7)⟩,Z982,(R Z1842 u164 164),Z2627⟩,⟨⟨(R Z541 u67 67),Z4105,(R Z541 u67 67),(R Z541 u67 67)⟩,(R u7 Z1135 7),(R Z2086 u33 33),Z2817⟩,⟨(R u7 Z723 7),(R (R Z1363 u28 28) u155 155),Z2262,(R u60 (R u57 Z3002 57) 60)⟩⟩,⟨⟨⟨Z156,Z3489,Z156,Z156⟩,Z889,(R (R (R Z1632 u28 28) u64 64) u160 160),(R (R Z2461 u64 64) u176 176)⟩,⟨⟨(R u1 Z401 1),Z3868,(R u1 Z401 1),(R u1 Z401 1)⟩,(R Z1022 u92 92),(R u101 Z1891 101),(R u60 Z2662 60)⟩,⟨⟨(R Z597 u92 92),(R (R Z4145 u62 62) u126 126),(R Z597 u92 92),(R Z597 u92 92)⟩,Z1183,(R u74 Z2150 74),(R u120 Z2887 120)⟩,⟨Z768,(R Z1470 u157 157),(R u101 Z2304 101),(R u57 Z3117 57)⟩⟩,⟨⟨⟨Z187,Z3604,Z187,Z187⟩,Z910,Z1732,(R u57 Z2493 57)⟩,⟨⟨(R u74 Z479 74),Z3972,(R u74 Z479 74),(R u74 Z479 74)⟩,Z1067,(R u101 Z1933 101),(R u37 Z2706 37)⟩,⟨Z644,Z1220,Z2219,(R u120 Z2908 120)⟩,⟨Z790,Z1511,Z2344,(R (R Z3233 u64 64) u191 191)⟩⟩,⟨⟨⟨Z289,Z3668,Z289,Z289⟩,Z948,Z1773,(R (R Z2565 u58 58) u178 178)⟩,⟨⟨Z500,Z4025,Z500,Z500⟩,(R Z1097 u150 150),(R u120 Z2049 120),Z2748⟩,⟨(R u74 Z685 74),(R u57 Z1253 57),(R u60 Z2235 60),(R u121 Z2931 121)⟩,⟨Z810,Z1543,Z2383,(R (R Z3313 u124 124) u126 126)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),Z3388,(R u1 Z45 1),(R u1 Z45 1)⟩,Z873,Z1577,Z2421⟩,⟨⟨(R Z360 u136 136),Z3811,(R Z360 u136 136),(R Z360 u136 136)⟩,(R (R Z995 u28 28) u148 148),Z1857,Z2643⟩,⟨⟨(R (R (R Z567 u10 10) u28 28) u140 140),Z4109,(R (R (R Z567 u10 10) u28 28) u140 140),(R (R (R Z567 u10 10) u28 28) u140 140)⟩,(R u7 Z1146 7),(R u121 Z2102 121),(R (R Z2829 u39 39) u56 56)⟩,⟨(R u71 Z736 71),(R (R (R Z1388 u89 89) u92 92) u95 95),(R Z2272 u124 124),(R u57 Z3012 57)⟩⟩,⟨⟨⟨Z160,Z3501,Z160,Z160⟩,Z895,(R (R Z1654 u92 92) u95 95),Z2470⟩,⟨⟨(R u74 (R u65 Z415 65) 74),Z3948,(R u74 (R u65 Z415 65) 74),(R u74 (R u65 Z415 65) 74)⟩,Z1028,Z1905,Z2676⟩,⟨⟨Z609,(R (R Z4151 u62 62) u126 126),Z609,Z609⟩,Z1194,Z2164,(R u120 Z2892 120)⟩,⟨Z772,(R (R Z1494 u89 89) u95 95),(R u101 Z2313 101),(R u121 Z3142 121)⟩⟩,⟨⟨⟨(R Z191 u67 67),Z3613,(R Z191 u67 67),(R Z191 u67 67)⟩,Z921,Z1749,(R u57 Z2506 57)⟩,⟨⟨(R u74 Z483 74),Z3981,(R u74 Z483 74),(R u74 Z483 74)⟩,(R Z1075 u69 69),(R u101 Z1937 101),(R u37 Z2716 37)⟩,⟨Z654,(R u120 Z1224 120),Z2223,(R u57 Z2919 57)⟩,⟨Z796,(R Z1523 u62 62),Z2356,(R Z3237 u191 191)⟩⟩,⟨⟨⟨(R Z298 u69 69),Z3691,(R Z298 u69 69),(R Z298 u69 69)⟩,Z956,Z1799,Z2589⟩,⟨⟨(R Z514 u3 3),Z4041,(R Z514 u3 3),(R Z514 u3 3)⟩,(R Z1102 u150 150),(R u120 Z2054 120),(R (R Z2774 u56 56) u62 62)⟩,⟨(R u74 Z696 74),(R (R (R Z1310 u28 28) u58 58) u154 154),(R u60 Z2239 60),(R u121 Z2936 121)⟩,⟨(R u1 Z821 1),Z1555,Z2389,Z3321⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u3 3) u5 5) u33 33),Z3328,(R (R (R (R u1 Z18 1) u3 3) u5 5) u33 33),(R (R (R (R u1 Z18 1) u3 3) u5 5) u33 33)⟩,(R u65 Z843 65),Z1560,Z2401⟩,⟨⟨(R u71 Z330 71),Z3706,(R u71 Z330 71),(R u71 Z330 71)⟩,(R Z969 u67 67),Z1819,Z2594⟩,⟨⟨Z525,Z4067,Z525,Z525⟩,Z1123,Z2064,Z2786⟩,⟨(R u7 Z710 7),(R u74 Z1331 74),Z2250,(R u121 (R Z2945 u89 89) 121)⟩⟩,⟨⟨⟨(R u74 (R u65 Z66 65) 74),Z3430,(R u74 (R u65 Z66 65) 74),(R u74 (R u65 Z66 65) 74)⟩,Z879,Z1614,(R Z2434 u103 103)⟩,⟨⟨(R u71 Z367 71),Z3820,(R u71 Z367 71),(R u71 Z367 71)⟩,Z1006,Z1868,(R u60 Z2649 60)⟩,⟨⟨(R u74 Z573 74),Z4134,(R u74 Z573 74),(R u74 Z573 74)⟩,(R u71 Z1161 71),Z2122,(R u120 Z2837 120)⟩,⟨(R Z754 u95 95),Z1447,(R u37 Z2278 37),(R u121 Z3037 121)⟩⟩,⟨⟨⟨Z179,Z3545,Z179,Z179⟩,Z903,Z1712,Z2483⟩,⟨⟨(R u74 Z469 74),Z3959,(R u74 Z469 74),(R u74 Z469 74)⟩,Z1050,(R u37 Z1910 37),(R u120 Z2685 120)⟩,⟨⟨Z628,(R (R Z4167 u62 62) u126 126),Z628,Z628⟩,Z1209,(R Z2191 u171 171),(R u120 Z2898 120)⟩,⟨Z777,Z1500,Z2325,(R Z3155 u126 126)⟩⟩,⟨⟨⟨(R Z269 u5 5),Z3645,(R Z269 u5 5),(R Z269 u5 5)⟩,Z935,Z1754,(R u121 Z2529 121)⟩,⟨⟨(R u74 Z488 74),(R (R Z3997 u62 62) u126 126),(R u74 Z488 74),(R u74 Z488 74)⟩,Z1088,Z2022,(R u101 Z2734 101)⟩,⟨(R (R Z675 u10 10) u142 142),(R u57 Z1239 57),Z2228,(R u57 Z2924 57)⟩,⟨Z801,Z1529,Z2370,(R Z3261 u95 95)⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u67 67) u69 69) u97 97),Z3359,(R (R (R (R u65 Z34 65) u67 67) u69 69) u97 97),(R (R (R (R u65 Z34 65) u67 67) u69 69) u97 97)⟩,(R Z859 u89 89),Z1565,Z2409⟩,⟨⟨(R u7 Z338 7),Z3750,(R u7 Z338 7),(R u7 Z338 7)⟩,Z974,Z1831,(R Z2616 u179 179)⟩,⟨⟨Z535,Z4073,Z535,Z535⟩,Z1127,(R u57 Z2076 57),Z2798⟩,⟨(R u7 Z719 7),Z1355,Z2256,Z2999⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3449,(R u65 Z71 65),(R u65 Z71 65)⟩,Z883,(R (R (R Z1629 u28 28) u64 64) u160 160),(R Z2457 u176 176)⟩,⟨⟨Z386,Z3825,Z386,Z386⟩,Z1019,(R u37 Z1876 37),(R u60 Z2656 60)⟩,⟨⟨Z579,Z4140,Z579,Z579⟩,(R u71 Z1174 71),(R (R (R Z2142 u10 10) u58 58) u170 170),Z2850⟩,⟨Z762,Z1457,(R u37 Z2291 37),(R u121 Z3041 121)⟩⟩,⟨⟨⟨Z184,Z3599,Z184,Z184⟩,Z907,Z1727,Z2487⟩,⟨⟨(R u74 Z476 74),Z3965,(R u74 Z476 74),(R u74 Z476 74)⟩,Z1056,(R u37 Z1915 37),(R Z2697 u124 124)⟩,⟨Z635,(R u120 Z1215 120),Z2209,(R u120 Z2904 120)⟩,⟨Z785,Z1505,Z2336,Z3227⟩⟩,⟨⟨⟨Z286,Z3663,Z286,Z286⟩,Z944,(R Z1760 u97 97),Z2551⟩,⟨⟨Z496,Z4017,Z496,Z496⟩,Z1093,(R (R Z2034 u39 39) u56 56),(R u101 Z2742 101)⟩,⟨Z680,(R u57 Z1248 57),Z2232,(R u57 Z2928 57)⟩,⟨Z805,Z1537,(R Z2380 u126 126),(R u120 Z3299 120)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z3384,(R u1 Z39 1),(R u1 Z39 1)⟩,Z868,Z1571,Z2415⟩,⟨⟨(R u7 Z342 7),Z3756,(R u7 Z342 7),(R u7 Z342 7)⟩,(R (R Z991 u28 28) u148 148),(R Z1843 u164 164),Z2640⟩,⟨⟨Z546,Z4106,Z546,Z546⟩,(R u7 Z1137 7),(R u121 Z2093 121),Z2819⟩,⟨(R u7 Z725 7),(R (R Z1364 u28 28) u155 155),Z2264,(R u60 (R u57 Z3003 57) 60)⟩⟩,⟨⟨⟨Z157,Z3491,Z157,Z157⟩,Z891,Z1646,Z2463⟩,⟨⟨(R u1 Z402 1),Z3940,(R u1 Z402 1),(R u1 Z402 1)⟩,Z1023,(R u101 Z1892 101),Z2663⟩,⟨⟨Z599,Z4146,Z599,Z599⟩,Z1184,(R u74 Z2152 74),(R u120 Z2888 120)⟩,⟨Z769,(R Z1471 u157 157),(R u101 Z2307 101),(R u57 Z3118 57)⟩⟩,⟨⟨⟨(R Z188 u67 67),Z3608,(R Z188 u67 67),(R Z188 u67 67)⟩,Z911,(R Z1734 u33 33),(R u57 Z2497 57)⟩,⟨⟨(R u74 Z480 74),Z3975,(R u74 Z480 74),(R u74 Z480 74)⟩,(R Z1070 u69 69),(R u101 Z1934 101),(R u37 Z2710 37)⟩,⟨(R Z647 u69 69),(R u120 Z1221 120),Z2220,(R u120 Z2909 120)⟩,⟨Z791,Z1512,Z2347,(R (R Z3234 u64 64) u191 191)⟩⟩,⟨⟨⟨Z290,Z3670,Z290,Z290⟩,Z950,(R (R (R Z1787 u3 3) u33 33) u39 39),(R (R Z2566 u58 58) u178 178)⟩,⟨⟨Z503,Z4026,Z503,Z503⟩,(R Z1098 u150 150),(R u120 Z2051 120),Z2753⟩,⟨Z687,(R u57 Z1254 57),Z2236,(R u121 Z2932 121)⟩,⟨Z811,(R Z1550 u126 126),Z2385,Z3317⟩⟩⟩,⟨⟨⟨⟨(R (R Z61 u10 10) u130 130),Z3390,(R (R Z61 u10 10) u130 130),(R (R Z61 u10 10) u130 130)⟩,Z875,Z1579,Z2427⟩,⟨⟨(R u71 Z362 71),Z3813,(R u71 Z362 71),(R u71 Z362 71)⟩,(R (R Z996 u28 28) u148 148),Z1859,Z2644⟩,⟨⟨(R (R (R Z569 u10 10) u28 28) u140 140),(R (R Z4112 u62 62) u126 126),(R (R (R Z569 u10 10) u28 28) u140 140),(R (R (R Z569 u10 10) u28 28) u140 140)⟩,(R u7 Z1148 7),(R u121 Z2106 121),(R (R Z2830 u39 39) u56 56)⟩,⟨(R u71 Z740 71),(R (R (R Z1389 u89 89) u92 92) u95 95),(R Z2273 u124 124),(R u57 Z3013 57)⟩⟩,⟨⟨⟨Z161,Z3503,Z161,Z161⟩,Z897,(R (R Z1655 u92 92) u95 95),Z2475⟩,⟨⟨(R u74 (R u65 Z418 65) 74),Z3951,(R u74 (R u65 Z418 65) 74),(R u74 (R u65 Z418 65) 74)⟩,Z1032,(R u37 Z1906 37),Z2677⟩,⟨⟨(R Z621 u5 5),Z4153,(R Z621 u5 5),(R Z621 u5 5)⟩,Z1196,Z2170,(R u120 Z2893 120)⟩,⟨Z773,(R (R Z1495 u89 89) u95 95),(R u101 Z2316 101),(R u121 Z3143 121)⟩⟩,⟨⟨⟨Z247,Z3632,Z247,Z247⟩,Z922,Z1750,(R u121 Z2516 121)⟩,⟨⟨(R u74 Z484 74),Z3987,(R u74 Z484 74),(R u74 Z484 74)⟩,Z1076,(R u101 Z1938 101),(R u37 Z2719 37)⟩,⟨Z656,Z1225,Z2224,(R u57 Z2920 57)⟩,⟨Z797,(R Z1524 u62 62),Z2359,Z3245⟩⟩,⟨⟨⟨(R u7 Z304 7),Z3692,(R u7 Z304 7),(R u7 Z304 7)⟩,Z958,(R (R (R Z1813 u67 67) u97 97) u103 103),Z2590⟩,⟨⟨(R Z515 u3 3),Z4042,(R Z515 u3 3),(R Z515 u3 3)⟩,Z1103,Z2055,(R Z2776 u56 56)⟩,⟨(R u74 Z697 74),(R (R (R (R Z1311 u10 10) u28 28) u58 58) u154 154),(R u60 Z2240 60),(R u121 Z2937 121)⟩,⟨(R u1 Z823 1),Z1556,Z2392,Z3322⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
