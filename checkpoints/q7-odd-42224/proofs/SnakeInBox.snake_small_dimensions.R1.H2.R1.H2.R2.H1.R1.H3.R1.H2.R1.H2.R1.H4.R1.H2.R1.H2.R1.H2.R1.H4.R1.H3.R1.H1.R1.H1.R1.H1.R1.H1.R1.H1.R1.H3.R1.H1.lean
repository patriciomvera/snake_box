import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1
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
private def s2472822 : Store4 := (node (node (node (node (node (node (lf 141841429446662) (lf 117659287601196) (lf 141841429446662) (lf 141841429446662)) (lf 35737416622125) (lf 136904298930329) (lf 2072701)) (node (node (lf 47832447049751) (lf 15435874371) (lf 47832447049751) (lf 47832447049751)) (lf 136901614297257) (lf 12986944728738332016672) (lf 3293443)) (node (node (lf 1318945) (lf 139653278580836) (lf 1318945) (lf 1318945)) (lf 1441187619047604256) (lf 1941613) (lf 3342667)) (node (lf 26940786663461) (lf 778319) (lf 1153054011731607728) (lf 1105992))) (node (node (node (lf 882795696314450053) (lf 117659958689846) (lf 882795696314450053) (lf 882795696314450053)) (lf 97318390276241) (lf 1810525) (lf 1153060608667254972)) (node (node (lf 88520954929289) (lf 15435874376) (lf 88520954929289) (lf 88520954929289)) (lf 9224227824150619963546) (lf 15504023779) (lf 3195163)) (node (lf 1335331) (lf 9445602263833815416992) (lf 139104127639781) (lf 3514795)) (node (lf 32438747504683) (lf 132506252353681) (lf 1859795) (lf 2031751))) (node (node (node (lf 5167751181) (lf 123157785346106) (lf 5167751181) (lf 5167751181)) (lf 3959840803) (lf 1135030266232520916) (lf 9408965512754617893054)) (node (node (lf 120409073901723) (lf 16107823216) (lf 120409073901723) (lf 120409073901723)) (lf 69823350956079) (lf 1892455) (lf 3244331)) (node (lf 3020234789) (lf 963883583311200390) (lf 1957999) (lf 3424627)) (node (lf 1417261) (lf 121510599237829) (lf 17114783975) (lf 14362542166))) (node (node (node (lf 3288473613) (lf 131954281152576) (lf 3288473613) (lf 3288473613)) (lf 105015777091735) (lf 123710025162911) (lf 141304224555201)) (node (node (lf 4228112411) (lf 125358687682646) (lf 4228112411) (lf 4228112411)) (lf 140200686117023) (lf 6912811049) (lf 3522871)) (node (lf 56628540153895) (lf 7315529805) (lf 9372026984762365821102) (lf 3408255)) (node (lf 3288719399) (lf 8191327264458147414166) (lf 8389615723) (lf 13892911144)))) (node (node (node (node (lf 1597573) (lf 131952938975276) (lf 1597573) (lf 1597573)) (lf 35737416605713) (lf 6241869907) (lf 1711436586065690716)) (node (node (lf 100615582834835) (lf 2031683) (lf 100615582834835) (lf 100615582834835)) (lf 136902151184537) (lf 141302345474257) (lf 3514795)) (node (node (lf 6509830161) (lf 139653412798566) (lf 6509830161) (lf 6509830161)) (lf 106115691421873) (lf 68727060930661) (lf 3359063)) (node (lf 101716705222823) (lf 1827023) (lf 1007699) (lf 1736839))) (node (node (node (lf 1237127) (lf 131953610063926) (lf 1237127) (lf 1237127)) (lf 132503030833297) (lf 68725987057741) (lf 14093884496544902398014)) (node (node (lf 119307817394313) (lf 17046683720) (lf 119307817394313) (lf 119307817394313)) (lf 139101174472891) (lf 15504007331) (lf 3391773)) (node (lf 11208532131) (lf 811075) (lf 132507057823949) (lf 3457381)) (node (lf 10994736881380318601250) (lf 1728595) (lf 2023543) (lf 17046757502))) (node (node (node (lf 9961593105864873607174) (lf 16644522042) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 12550824099) (lf 53332690034775) (lf 141304359002305)) (node (node (lf 119859250970779) (lf 16913129596) (lf 119859250970779) (lf 119859250970779)) (lf 69823216705591) (lf 131407143297191) (lf 3522861)) (node (lf 95119098552483) (lf 5973286981) (lf 69826438324327) (lf 3449251)) (node (lf 11068532859376786243596) (lf 120960574963908) (lf 16577781943) (lf 16107372656))) (node (node (node (lf 11879456905) (lf 589891) (lf 11879456905) (lf 11879456905)) (lf 105015642742935) (lf 140202699579551) (lf 141303419248833)) (node (node (lf 6375858207) (lf 138552827412566) (lf 6375858207) (lf 6375858207)) (lf 140200551866543) (lf 7583899689) (lf 3350935)) (node (lf 100616656707747) (lf 100344827939109294114897932) (lf 7584210993) (lf 3539327)) (node (lf 7449600047) (lf 9076798001593970114710) (lf 8523833435) (lf 125355600674856)))) (node (node (node (node (lf 1597587) (lf 102266795671606) (lf 1597587) (lf 1597587)) (lf 62126769446929) (lf 14967087323) (lf 139105067180253)) (node (node (lf 118209782161559) (lf 17046683715) (lf 118209782161559) (lf 118209782161559)) (lf 1531963) (lf 9445746397716005191840) (lf 3211535)) (node (node (lf 123705863954585) (lf 16913465468) (lf 123705863954585) (lf 123705863954585)) (lf 141300197744817) (lf 68726792429645) (lf 3539287)) (node (lf 97318121808009) (lf 62128917192781) (lf 13651140118577370775602) (lf 15033491552))) (node (node (node (lf 92918464454789) (lf 105565599039546) (lf 92918464454789) (lf 92918464454789)) (lf 132504104607889) (lf 123709890978005) (lf 141304358985967)) (node (node (lf 972878684850667656) (lf 14362992726) (lf 972878684850667656) (lf 972878684850667656)) (lf 138551150198956) (lf 13134568224772871192612) (lf 3178789)) (node (lf 11476983971) (lf 1859779) (lf 132507057627309) (lf 3244399)) (node (lf 129205167038635) (lf 14698586323) (lf 7986798679) (lf 12483493946))) (node (node (node (lf 1695889) (lf 12885491776) (lf 1695889) (lf 1695889)) (lf 1499191) (lf 69825498701855) (lf 141304358904033)) (node (node (lf 761883) (lf 15034122336) (lf 761883) (lf 761883)) (lf 106115691405495) (lf 1108012517094375590) (lf 3424565)) (node (lf 125905692598437) (lf 1794253) (lf 132507192090855) (lf 3391869)) (node (lf 6936768500368374268044) (lf 103367511432038939215151174) (lf 141303956054201) (lf 94569274638376))) (node (node (node (lf 14027202705) (lf 1736771) (lf 14027202705) (lf 14027202705)) (lf 9076653869361651925142) (lf 9371954918370892693662) (lf 9482761497348356702400)) (node (node (lf 12819112095) (lf 131956428636256) (lf 12819112095) (lf 12819112095)) (lf 7084410014100092207262) (lf 7449960491) (lf 3473729)) (node (lf 127005875314855) (lf 14832738501) (lf 132507192107185) (lf 11275395112)) (node (lf 16040468655) (lf 136903762043093) (lf 16980599019) (lf 138549740404776)))) (node (node (node (node (lf 13221568645) (lf 12214403126) (lf 13221568645) (lf 13221568645)) (lf 106114751783081) (lf 14967070931) (lf 1153060609606910172)) (node (node (lf 118209782210711) (lf 1736776) (lf 118209782210711) (lf 118209782210711)) (lf 105016045559979) (lf 6913040483) (lf 3326223)) (node (lf 123708011454617) (lf 9445602264933595545776) (lf 110016382146554406048989228) (lf 3318163)) (node (lf 828755251310133384) (lf 62128917192721) (lf 2023603) (lf 15436144742))) (node (node (node (lf 756683911430455428) (lf 12482895930) (lf 756683911430455428) (lf 756683911430455428)) (lf 450611) (lf 139103322218709) (lf 9445881521099734106302)) (node (node (lf 6107389979) (lf 15302516836) (lf 6107389979) (lf 6107389979)) (lf 69823350956091) (lf 129757741858980) (lf 3211559)) (node (lf 1351717) (lf 125908377182341) (lf 139104127393965) (lf 3457393)) (node (lf 837765199746654370) (lf 14698569875) (lf 17114800375) (lf 1245256))) (node (node (node (lf 1695903) (lf 117660629778496) (lf 1695903) (lf 1695903)) (lf 11437512780695877238806) (lf 123710025195735) (lf 141304224751841)) (node (node (lf 2214846487) (lf 2031828) (lf 2214846487) (lf 2214846487)) (lf 106115691372719) (lf 6913040457) (lf 3359031)) (node (lf 1026915284114751620) (lf 1794243) (lf 140203907735727) (lf 3506557)) (node (lf 8707709974640019669132) (lf 122610110881991) (lf 136905708208312) (lf 11274838056))) (node (node (node (lf 14161207443) (lf 15033172035) (lf 14161207443) (lf 14161207443)) (lf 106115288719529) (lf 53332555800609) (lf 3227907)) (node (node (lf 12819095703) (lf 126459138850916) (lf 12819095703) (lf 12819095703)) (lf 35738356162593) (lf 15906726059) (lf 3195211)) (node (lf 6715398561535624495238) (lf 14832738445) (lf 1153054011731837136) (lf 12483354682)) (node (lf 12819226791) (lf 136903762043033) (lf 17114816731) (lf 105564659515436))))) (node (node (node (node (node (lf 1106053) (lf 123156845821996) (lf 1106053) (lf 1106053)) (lf 35737416622121) (lf 1117015867454570708) (lf 1711436586065690716)) (node (node (lf 1252030385236402182) (lf 15436636262) (lf 1252030385236402182) (lf 1252030385236402182)) (lf 136901614297241) (lf 12986944727638820388896) (lf 3326211)) (node (node (lf 4362346527) (lf 131956831289446) (lf 4362346527) (lf 4362346527)) (lf 1441187619047604256) (lf 68727060930667) (lf 3457357)) (node (lf 2751782949) (lf 909391) (lf 1153054011597390000) (lf 1695751))) (node (node (node (lf 188423) (lf 123157516910646) (lf 188423) (lf 188423)) (lf 132503030833321) (lf 68725987057755) (lf 2089087)) (node (node (lf 119307817394327) (lf 16107044936) (lf 119307817394327) (lf 119307817394327)) (lf 9224218816401005428890) (lf 15772459235) (lf 3244315)) (node (lf 2617548835) (lf 565315) (lf 130307900350637) (lf 3539297)) (node (lf 32438613270563) (lf 1080987069898670284) (lf 1859763) (lf 16912449543))) (node (node (node (lf 95117487743109) (lf 125356808634426) (lf 95117487743109) (lf 95117487743109)) (lf 12550856883) (lf 1135030266232520908) (lf 141304359002361)) (node (node (lf 120409073868947) (lf 2031695) (lf 120409073868947) (lf 120409073868947)) (lf 69823350956063) (lf 61029808365607) (lf 3309867)) (node (lf 6778331173) (lf 1035941177349128326) (lf 69826572574827) (lf 3228023)) (node (lf 11068262641749675245580) (lf 990910679573217476) (lf 17114783959) (lf 15033630816))) (node (node (node (lf 3288604689) (lf 16644571200) (lf 3288604689) (lf 3288604689)) (lf 101717107859607) (lf 140202833862815) (lf 141303956250849)) (node (node (lf 6375596059) (lf 126458199326806) (lf 6375596059) (lf 6375596059)) (lf 105015911309487) (lf 7584129097) (lf 3359035)) (node (lf 56628540137507) (lf 7315628109) (lf 9372022478413690945710) (lf 3441023)) (node (lf 7449485359) (lf 9076798002144061571222) (lf 8389615707) (lf 14228455464)))) (node (node (node (node (lf 1204359) (lf 16644407340) (lf 1204359) (lf 1204359)) (lf 62126769446957) (lf 6376087635) (lf 208915598770268)) (node (node (lf 118207768879251) (lf 2031811) (lf 118207768879251) (lf 118207768879251)) (lf 136901614182553) (lf 123709890896033) (lf 3547567)) (node (node (lf 6510092321) (lf 16644964464) (lf 6510092321) (lf 6510092321)) (lf 106115691421857) (lf 62129722662957) (lf 3408215)) (node (lf 97318121824393) (lf 1958095) (lf 1007667) (lf 14362001415))) (node (node (node (lf 1368199) (lf 16644489270) (lf 1368199) (lf 1368199)) (lf 106114751733905) (lf 6510321741) (lf 14093884496544365527102)) (node (node (lf 828750302635278472) (lf 1736783) (lf 828750302635278472) (lf 828750302635278472)) (lf 139100906021037) (lf 15772442787) (lf 3490077)) (node (lf 11476967587) (lf 1614019) (lf 132507057823917) (lf 3457383)) (node (lf 102816082665643) (lf 6107619411) (lf 8523800679) (lf 11275534376))) (node (node (node (lf 1187975) (lf 138550948364346) (lf 1187975) (lf 1187975)) (lf 12550824083) (lf 69825498701915) (lf 141304358969585)) (node (node (lf 270363) (lf 17046683727) (lf 270363) (lf 270363)) (lf 69823216705583) (lf 1108016365720846534) (lf 3178801)) (node (lf 125905424130211) (lf 12175328519692063703106) (lf 69826438291503) (lf 3187075)) (node (lf 130304812884139) (lf 120960776315076) (lf 16577650871) (lf 2031768))) (node (node (node (lf 14026940553) (lf 1597512) (lf 14026940553) (lf 14026940553)) (lf 135801968320663) (lf 9371954918371161194702) (lf 9482770506747171700960)) (node (node (lf 86441664369572614550798358) (lf 139652339056726) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (lf 140200551866527) (lf 1925227) (lf 3375425)) (node (lf 127004935774371) (lf 14027432133) (lf 13577312605488510795824) (lf 1245191)) (node (lf 11879702699) (lf 1777753) (lf 8523833403) (lf 126455112319016)))) (node (node (node (node (lf 1597603) (lf 105565330604086) (lf 1597603) (lf 1597603)) (lf 91882494582086001678942224) (lf 14832853203) (lf 141304224653533)) (node (node (lf 100615985488019) (lf 17047249022) (lf 100615985488019) (lf 100615985488019)) (lf 11585104751532957909034) (lf 9445746397716005126304) (lf 3244303)) (node (node (lf 123708011454623) (lf 17047683198) (lf 123708011454623) (lf 123708011454623)) (lf 141300197744801) (lf 68726792429613) (lf 3359067)) (node (lf 6789194545579406164104) (lf 53331750395921) (lf 2056439) (lf 15301640199))) (node (node (node (lf 92919001325701) (lf 12482797626) (lf 92919001325701) (lf 92919001325701)) (lf 7084346957107568115856) (lf 139103322218715) (lf 141304358887615)) (node (node (lf 972878685320454280) (lf 15033172047) (lf 972878685320454280) (lf 972878685320454280)) (lf 138551351550124) (lf 130307497681061) (lf 3195173)) (node (lf 12013854883) (lf 1613893) (lf 139104127590605) (lf 3285391)) (node (lf 102816082649251) (lf 14295916691) (lf 7986798647) (lf 12886147136))) (node (node (node (lf 1302663) (lf 12885549120) (lf 1302663) (lf 1302663)) (lf 11437260579116744491030) (lf 69825364451415) (lf 141304358904001)) (node (node (lf 761889) (lf 15302557796) (lf 761889) (lf 761889)) (lf 106115691405487) (lf 1108016365720617126) (lf 3473717)) (node (lf 125905424130181) (lf 1925325) (lf 140203907735787) (lf 3416479)) (node (lf 8707709976289488486564) (lf 103367511432038939215151126) (lf 140754200477912) (lf 100066832859176))) (node (node (node (lf 7674638256168252833928) (lf 1736899) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 9076626847213796245654) (lf 1843297) (lf 3162371)) (node (node (lf 14966595743) (lf 16644833376) (lf 14966595743) (lf 14966595743)) (lf 9371810785588751483038) (lf 7181459499) (lf 3506497)) (node (lf 127005338427555) (lf 15906480325) (lf 141303419363505) (lf 12214255623)) (node (lf 11745452199) (lf 119311441764505) (lf 16980599003) (lf 139649252048936)))) (node (node (node (node (lf 11074117765) (lf 12214460470) (lf 11074117765) (lf 11074117765)) (lf 132503030849705) (lf 14698569883) (lf 1153060609606910140)) (node (node (lf 6715326495144419672198) (lf 14362001480) (lf 6715326495144419672198) (lf 6715326495144419672198)) (lf 7010609527555859234970) (lf 7181475939) (lf 3211543)) (node (lf 123708011454609) (lf 9445602264933595545760) (lf 132507057873125) (lf 3375457)) (node (lf 828759099802173576) (lf 132506252353741) (lf 2056419) (lf 16107044871))) (node (node (node (lf 756688309476966532) (lf 13893058618) (lf 756688309476966532) (lf 756688309476966532)) (lf 483379) (lf 139103322218701) (lf 9445881521099733975230)) (node (node (lf 1270064576834289691) (lf 15435874383) (lf 1270064576834289691) (lf 1270064576834289691)) (lf 35738356211759) (lf 125909249589412) (lf 3227943)) (node (lf 2751766563) (lf 954875284410613892) (lf 9298240007368016167116) (lf 3482023)) (node (lf 1053937981860438178) (lf 121510599237843) (lf 16712130791) (lf 1245263))) (node (node (node (lf 1695919) (lf 123158187999296) (lf 1695919) (lf 1695919)) (lf 11437512784544503480342) (lf 140202833862875) (lf 141304224751809)) (node (node (lf 4228128799) (lf 16913170556) (lf 4228128799) (lf 4228128799)) (lf 106115691372703) (lf 6913040425) (lf 3408183)) (node (lf 1368103) (lf 1925339) (lf 140203773485287) (lf 3539325)) (node (lf 8707709976289488437388) (lf 122610110881943) (lf 140754200232120) (lf 13087604776))) (node (node (node (lf 12013756563) (lf 15033983072) (lf 12013756563) (lf 12013756563)) (lf 106115288719513) (lf 12986944728738600517712) (lf 3252619)) (node (node (lf 14966579351) (lf 131956697071716) (lf 14966579351) (lf 14966579351)) (lf 1441187619047604256) (lf 16846282987) (lf 3244363)) (node (lf 8486285992611741450374) (lf 15906480269) (lf 1153054011731837104) (lf 12886007872)) (node (lf 16040452263) (lf 136904298930389) (lf 17114816699) (lf 11543314476))))) (node (node (node (node (node (lf 1204357) (lf 125355869110316) (lf 1204357) (lf 1204357)) (lf 62126769446959) (lf 1794139) (lf 208915598884972)) (node (node (lf 1252047977422446598) (lf 16107044931) (lf 1252047977422446598) (lf 1252047977422446598)) (lf 106115288604825) (lf 123710025212113) (lf 3350935)) (node (node (lf 53330676293663) (lf 16644882534) (lf 53330676293663) (lf 53330676293663)) (lf 175926222913568) (lf 68726792478821) (lf 3227987)) (node (lf 3288670247) (lf 1712335) (lf 1007735) (lf 1695879))) (node (node (node (lf 319495) (lf 125356540198966) (lf 319495) (lf 319495)) (lf 106114751766673) (lf 6510321755) (lf 14093884496544902529118)) (node (node (lf 119307280507017) (lf 2031688) (lf 119307280507017) (lf 119307280507017)) (lf 9224227823600260169882) (lf 15369789603) (lf 3277083)) (node (lf 2885984291) (lf 581699) (lf 139104127639725) (lf 3228003)) (node (lf 58827831877675) (lf 1008921229322190992) (lf 1728691) (lf 16912539772))) (node (node (node (lf 112159850864772) (lf 126456320278586) (lf 112159850864772) (lf 112159850864772)) (lf 12282388643) (lf 1135030266232471756) (lf 141304359002353)) (node (node (lf 102265185853586) (lf 2031823) (lf 102265185853586) (lf 102265185853586)) (lf 34638576148527) (lf 108203214782563297027211302) (lf 3391789)) (node (lf 6778363941) (lf 8486466157489704943750) (lf 69826572574823) (lf 3252619)) (node (lf 11068532859376786292772) (lf 120960776315090) (lf 17114783927) (lf 15302066276))) (node (node (node (lf 14026940557) (lf 138551351017536) (lf 14026940557) (lf 14026940557)) (lf 105015642841255) (lf 140202699612375) (lf 141303956250817)) (node (node (lf 4228112407) (lf 131955757547606) (lf 4228112407) (lf 4228112407)) (lf 105015911309471) (lf 7584129065) (lf 3391803)) (node (lf 56628540203047) (lf 6241755149) (lf 1974385) (lf 3473791)) (node (lf 7449468971) (lf 9076770979996205891734) (lf 8389615675) (lf 117659019165736)))) (node (node (node (node (lf 1335431) (lf 138550008840236) (lf 1335431) (lf 1335431)) (lf 35737416572945) (lf 6376087579) (lf 141304224768237)) (node (node (lf 100615985504407) (lf 16912449603) (lf 100615985504407) (lf 100615985504407)) (lf 864792845495894168) (lf 141302345375905) (lf 3383707)) (node (node (lf 53330676293649) (lf 138554572243056) (lf 53330676293649) (lf 53330676293649)) (lf 106115691389105) (lf 68727060930637) (lf 3424599)) (node (lf 101716168335497) (lf 1712209) (lf 811091) (lf 14362402902))) (node (node (node (lf 1630343) (lf 138550679928886) (lf 1630343) (lf 1630343)) (lf 132504104607913) (lf 8389402717) (lf 14093884494345342271550)) (node (node (lf 972865490711134344) (lf 1736911) (lf 972865490711134344) (lf 972865490711134344)) (lf 139101174472877) (lf 1876069) (lf 3522845)) (node (lf 12013838499) (lf 1630403) (lf 139104396091597) (lf 3309933)) (node (lf 129204361732267) (lf 1522266157846519874) (lf 8523800663) (lf 11543969836))) (node (node (node (lf 1302673) (lf 139650460008506) (lf 1302673) (lf 1302673)) (lf 837769598262853778) (lf 69825498701911) (lf 141304358969569)) (node (node (lf 6241394715) (lf 17047347326) (lf 6241394715) (lf 6241394715)) (lf 69823216672815) (lf 1108016365720846502) (lf 3375413)) (node (lf 125905692565667) (lf 1695949) (lf 110620845065368920025317422) (lf 3219847)) (node (lf 103915728511141) (lf 1761367) (lf 141303956299993) (lf 16912679036))) (node (node (node (lf 11879587985) (lf 1695811) (lf 11879587985) (lf 11879587985)) (lf 7010591510958326464662) (lf 8265145767599913156766) (lf 9482770506746634698944)) (node (node (lf 10805829787) (lf 125359358771296) (lf 10805829787) (lf 10805829787)) (lf 140200551833775) (lf 7449976939) (lf 3408193)) (node (lf 100617059377319) (lf 14832771277) (lf 141303419363565) (lf 1245319)) (node (lf 11879702695) (lf 53332287348809) (lf 8255135803) (lf 131952670539816)))) (node (node (node (node (lf 873787397950718084) (lf 12214362166) (lf 873787397950718084) (lf 873787397950718084)) (lf 97318524526761) (lf 16846135515) (lf 141304224522429)) (node (node (lf 118208171532435) (lf 647240) (lf 118208171532435) (lf 118208171532435)) (lf 11585104751532957909018) (lf 9445746397715736690848) (lf 3260687)) (node (node (lf 106113677861009) (lf 139654889193596) (lf 106113677861009) (lf 106113677861009)) (lf 106115557171361) (lf 59930162339885) (lf 3244383)) (node (lf 828759099802173604) (lf 62128917192777) (lf 2023651) (lf 15301927012))) (node (node (node (lf 92919001391241) (lf 13087752250) (lf 92919001391241) (lf 92919001391241)) (lf 8855234388183685070992) (lf 139103053766869) (lf 141304358756543)) (node (node (lf 1269787) (lf 15034081376) (lf 1269787) (lf 1269787)) (lf 1564735) (lf 130307497435301) (lf 3227941)) (node (lf 12013887651) (lf 55530505183301) (lf 139104127590573) (lf 3309935)) (node (lf 129205167055019) (lf 14698602707) (lf 7986667575) (lf 1245251))) (node (node (node (lf 1433735) (lf 13893107776) (lf 1433735) (lf 1433735)) (lf 11437512784544503578662) (lf 105784551419033653416149022) (lf 141304358772929)) (node (node (lf 1279072873855795212) (lf 15436775526) (lf 1279072873855795212) (lf 1279072873855795212)) (lf 106115691405471) (lf 9076870067985174806694) (lf 3506485)) (node (lf 125905692565637) (lf 1794255) (lf 140203907735783) (lf 3441021)) (node (lf 8707655931444491223180) (lf 103367511432038939215052822) (lf 140754200477880) (lf 102265856147496))) (node (node (node (lf 10403111059) (lf 14362001475) (lf 10403111059) (lf 10403111059)) (lf 9076653869361651826838) (lf 53332690051105) (lf 3195139)) (node (node (lf 10671579287) (lf 138553498501216) (lf 10671579287) (lf 10671579287)) (lf 9371806279240076607646) (lf 16040960235) (lf 3522881)) (node (lf 127005875298467) (lf 13758931085) (lf 132507191877809) (lf 12214919222)) (node (lf 12819226795) (lf 136904298930391) (lf 16980598971) (lf 100067101294636)))) (node (node (node (node (lf 13221601413) (lf 13893025846) (lf 13221601413) (lf 13221601413)) (lf 132504104607919) (lf 16846119067) (lf 1153060609606779068)) (node (node (lf 7895918115861830975622) (lf 15033172040) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 9224227824150620029098) (lf 6778806307) (lf 3227927)) (node (lf 1008894837821472912) (lf 9445602264933595480224) (lf 139104396091627) (lf 3408225)) (node (lf 828759099802157192) (lf 123709085556881) (lf 2056403) (lf 16107233392))) (node (node (node (lf 3020038157) (lf 14228602938) (lf 3020038157) (lf 3020038157)) (lf 417827) (lf 139103053717709) (lf 9445881521099197104318)) (node (node (lf 102815008776339) (lf 15436734566) (lf 102815008776339) (lf 102815008776339)) (lf 35738356211743) (lf 1062975421309026468) (lf 3309863)) (node (lf 3020202019) (lf 1026932878448541828) (lf 9298240007368015970476) (lf 3539313)) (node (lf 1053944579064430763) (lf 119311307530437) (lf 16712130775) (lf 1695896))) (node (node (node (lf 927837191354318982) (lf 125357211287616) (lf 927837191354318982) (lf 927837191354318982)) (lf 93696104730988573316399126) (lf 123710025195679) (lf 141304224686305)) (node (node (lf 6375612447) (lf 17047388286) (lf 6375612447) (lf 6375612447)) (lf 140200686117047) (lf 7584145481) (lf 3424567)) (node (lf 30239321546787) (lf 1053962173398220994) (lf 140203773452463) (lf 3359103)) (node (lf 1433647) (lf 122609976533143) (lf 2056315) (lf 11274879016))) (node (node (node (lf 945853788618670227) (lf 15301640259) (lf 945853788618670227) (lf 945853788618670227)) (lf 136902151184567) (lf 12986944728738600517664) (lf 3260675)) (node (node (lf 14966841503) (lf 16644866148) (lf 14966841503) (lf 14966841503)) (lf 175926223028272) (lf 16040943787) (lf 3260747)) (node (lf 8486322024707295297670) (lf 1695823) (lf 1085498367919390896) (lf 1597575)) (node (lf 16040583343) (lf 123709622493337) (lf 16846250171) (lf 13892943916))))) (node (node (node (node (node (lf 1335429) (lf 126455380754476) (lf 1335429) (lf 1335429)) (lf 35737416605737) (lf 6376104027) (lf 208915598884956)) (node (node (lf 87421443301523) (lf 16107724912) (lf 87421443301523) (lf 87421443301523)) (lf 136902151184553) (lf 141302345490653) (lf 3449251)) (node (node (lf 4362346513) (lf 138553901154406) (lf 4362346513) (lf 4362346513)) (lf 106115691421881) (lf 68726792478765) (lf 3277139)) (node (lf 92919941079177) (lf 1695943) (lf 974899) (lf 1736711))) (node (node (node (lf 1122439) (lf 126456051843126) (lf 1122439) (lf 1122439)) (lf 132504104607917) (lf 8389369947) (lf 14093884496544902529086)) (node (node (lf 101715631349897) (lf 16912449608) (lf 101715631349897) (lf 101715631349897)) (lf 106115557187757) (lf 15772475619) (lf 3326235)) (node (lf 2886000675) (lf 680003) (lf 139104396091621) (lf 3424613)) (node (lf 10994736874783114616866) (lf 1080978823360118928) (lf 1126035161941164210) (lf 17046683655))) (node (node (node (lf 112161729912964) (lf 131953878499386) (lf 112161729912964) (lf 112161729912964)) (lf 12282388627) (lf 1826911) (lf 141304359002337)) (node (node (lf 119857371898002) (lf 16912449615) (lf 119857371898002) (lf 119857371898002)) (lf 34638576148511) (lf 131407143526599) (lf 3457325)) (node (lf 10773348923201055662114) (lf 5436416069) (lf 69826572574767) (lf 3342711)) (node (lf 11068532857727317475340) (lf 118761551708356) (lf 16577781975) (lf 15436284006))) (node (node (node (lf 10805715081) (lf 139650862661696) (lf 10805715081) (lf 10805715081)) (lf 100617327796375) (lf 140202699612319) (lf 141303956119745)) (node (node (lf 6375596055) (lf 16644751446) (lf 6375596055) (lf 6375596055)) (lf 140200551866551) (lf 6778593321) (lf 3522875)) (node (lf 88859811084653856798556166) (lf 7315496973) (lf 7584211053) (lf 3506559)) (node (lf 7449468967) (lf 9076798002144061472918) (lf 8523833451) (lf 123156577386536)))) (node (node (node (node (lf 1335443) (lf 139649520484396) (lf 1335443) (lf 1335443)) (lf 62126769446953) (lf 104576584825608357357961242) (lf 141304224768221)) (node (node (lf 118208171548823) (lf 16913031292) (lf 118208171548823) (lf 118208171548823)) (lf 1116994424628641944) (lf 9445746397716005191888) (lf 3162383)) (node (node (lf 106113677910169) (lf 139654083887216) (lf 106113677910169) (lf 106113677910169)) (lf 141300197744825) (lf 68727060930605) (lf 3490135)) (node (lf 101716705222821) (lf 53331750395977) (lf 679987) (lf 15033171975))) (node (node (node (lf 84122371432581) (lf 139650191573046) (lf 84122371432581) (lf 84122371432581)) (lf 132503030800529) (lf 8389369933) (lf 115457101795695841518534718)) (node (node (lf 972878685320454294) (lf 14362001487) (lf 972878685320454294) (lf 972878685320454294)) (lf 105565801365676) (lf 7315693605) (lf 3522847)) (node (lf 15235063971) (lf 1728707) (lf 139104396091565) (lf 3211631)) (node (lf 102815948431523) (lf 14430150867) (lf 8523800631) (lf 12215058486))) (node (node (node (lf 1433745) (lf 13087801408) (lf 1433745) (lf 1433745)) (lf 20669939748) (lf 53332690001951) (lf 141304358969537)) (node (node (lf 221197) (lf 14363033686) (lf 221197) (lf 221197)) (lf 69823216672799) (lf 1071983720075411622) (lf 3391797)) (node (lf 95119098552453) (lf 1679555) (lf 110621361574202983892762670) (lf 3375485)) (node (lf 130304812884133) (lf 52232641470487) (lf 141303956299961) (lf 17046896766))) (node (node (node (lf 14027071633) (lf 1695939) (lf 14027071633) (lf 14027071633)) (lf 9076653869361651925158) (lf 9371954918371161129118) (lf 9482770504547611443392)) (node (node (lf 10805829783) (lf 126458870415456) (lf 10805829783) (lf 10805829783)) (lf 140200551833759) (lf 7315742763) (lf 3440961)) (node (lf 127005338443943) (lf 15906513101) (lf 132507192107217) (lf 11274616839)) (node (lf 12819243183) (lf 123709622509781) (lf 17114833147) (lf 16644374568)))) (node (node (node (node (lf 11074084997) (lf 13087719478) (lf 11074084997) (lf 11074084997)) (lf 106114751783085) (lf 14832853147) (lf 139104127525053)) (node (node (lf 118209782145171) (lf 1695816) (lf 118209782145171) (lf 118209782145171)) (lf 11585104749883086422042) (lf 9445746396616225063072) (lf 3293455)) (node (lf 123705863905425) (lf 7121298999747529801888) (lf 68726792233005) (lf 3277151)) (node (lf 792726454291169416) (lf 53331750363153) (lf 2023635) (lf 15435874311))) (node (node (node (lf 684626317392527492) (lf 12482838586) (lf 684626317392527492) (lf 684626317392527492)) (lf 1466419) (lf 123709890928845) (lf 9445881521099734106334)) (node (node (lf 3959676955) (lf 15301640271) (lf 3959676955) (lf 3959676955)) (lf 35738356244535) (lf 129757741859012) (lf 3326245)) (node (lf 8338730055520019054755) (lf 125908377247941) (lf 130307497500845) (lf 3342703)) (node (lf 129205167022243) (lf 14430134419) (lf 13798732086115580952630) (lf 1597592))) (node (node (node (lf 1433759) (lf 14228652096) (lf 1433759) (lf 1433759)) (lf 11437512784544503578646) (lf 105785658223678075989245982) (lf 141304224751857)) (node (node (lf 1302559) (lf 16107864176) (lf 1302559) (lf 1302559)) (lf 140200686117051) (lf 7584145509) (lf 3522869)) (node (lf 774711505958748292) (lf 1925327) (lf 132507192058031) (lf 3473789)) (node (lf 8707709976289488486540) (lf 103367511432038389123694614) (lf 1153058410315055288) (lf 105564391079976))) (node (node (node (lf 12013723795) (lf 14362894422) (lf 12013723795) (lf 12013723795)) (lf 9076653868811560468630) (lf 53332690018337) (lf 3219847)) (node (node (lf 12819095707) (lf 139653010145376) (lf 12819095707) (lf 12819095707)) (lf 1581121) (lf 16846266603) (lf 3547567)) (node (lf 127005875364007) (lf 15906611405) (lf 141303419347121) (lf 12482723847)) (node (lf 16040452267) (lf 123709622509721) (lf 17114816747) (lf 102266124582956)))) (node (node (node (node (lf 13221798021) (lf 14228570166) (lf 13221798021) (lf 13221798021)) (lf 106114751766697) (lf 9224371956933029675162) (lf 1139548160517701820)) (node (node (lf 7896026205551422750854) (lf 15301640264) (lf 7896026205551422750854) (lf 7896026205551422750854)) (lf 9224227824150620029082) (lf 106993846205060452603936802) (lf 3277079)) (node (lf 1008911880453079184) (lf 9445602264933327044768) (lf 132507057873069) (lf 3490145)) (node (lf 1400875) (lf 132505178579089) (lf 2056371) (lf 2031623))) (node (node (node (lf 5167521805) (lf 117660227125306) (lf 5167521805) (lf 5167521805)) (lf 3959873587) (lf 1008927827197329612) (lf 9445881518900173848766)) (node (node (lf 120407194820755) (lf 16107044943) (lf 120407194820755) (lf 120407194820755)) (lf 69823350956087) (lf 129757741613220) (lf 3326247)) (node (lf 6778298403) (lf 56630687899719) (lf 9298226494919463764140) (lf 3359091)) (node (lf 1053944579064422562) (lf 121510330785989) (lf 16712130743) (lf 1736856))) (node (node (node (lf 1187857) (lf 126456722931776) (lf 1187857) (lf 1187857)) (lf 105015777091751) (lf 140202833862871) (lf 141304224686273)) (node (node (lf 2080595991) (lf 123159664394326) (lf 2080595991) (lf 2080595991)) (lf 140200686117039) (lf 7584145449) (lf 3506487)) (node (lf 30239724216359) (lf 6241787981) (lf 8855513644349823500462) (lf 3383707)) (node (lf 3288719403) (lf 9076798002144061571270) (lf 8523849851) (lf 11274936360))) (node (node (node (lf 1237015) (lf 15302418532) (lf 1237015) (lf 1237015)) (lf 101717107875993) (lf 12986944728738600452128) (lf 3285391)) (node (node (lf 8191210140627843104918) (lf 138553766936676) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 175926223028256) (lf 9224444023324234498218) (lf 3293515)) (node (lf 1384489) (lf 663631) (lf 9445818464107209818288) (lf 589831)) (node (lf 1450033) (lf 136903762026649) (lf 16846119099) (lf 14228488236))))))
set_option maxRecDepth 524288 in
private def p2472822 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x22a4487839509061c7c39086f305fd2a9e4668a9f15422a96553835306da2a92553c443074a0d6c552c57d0ac62a8e2dd85d895432a7c48a84210a02251c3054a9f8cae176a501c3c511b909de3d48893140620bc13b89c50b2e01f400a4a03856e280c4264a9d8bca2a6e21686068e031c041a54a99909a1d544e84a9790ce043c3e74a958db20bfa549c8f702221f3a548c28713552a3e11c825884ef09c40c68276951b10d420f49c184e609c40fc89c095170fd42eb4a898b26293a04ec1690139085e112821700b92a1e2848604950717bc54187ce8d231a440244a838bde23742c9891313f70ffc2e949358bde23342f8889311ba24d44fd859d15052a16145893e95070cdc1e44a8185161f3a53fc6ef0dba296253ec08b00f929ee0f581bc94f305c41374a778b2629d632d85d494e70e542414a71812e09ca37dc6fb069529be04883e494db0fe42ec4a6b84160c12534c09104e1299e1fc85d694cb0a0c20085d694c70ab432d862094c3024413f82708dfb08b42c140a18142064a33fc34b0cfe1bf2499c59b094624cc30c4a5f87f2266a0ecc2ab0362076252ec23b12ad28ce2508a3294b729040a98199097212ec1b980190675256e088895a94b316cc0b0825494af082c2878a558bca0adc3028a53928a0bf2528c023004a09624cec58b0b0e267249dc239127518b6316861b06e227ea527c6650ba9290e21a8a42949b10e41fd83ca8e131d7c3844a4b84860b4414f44f986ee13e41ae4a49882e031a523c11504560a1418f4a4582a60662521c3b1079129060a98339097528fe2f784a10ab61484266863909fe12e40b5816f05ae05440dc4a3d8aa2129c2654a3b88b20ed41ef4a39811a017251bc2bf05f9257e4af86e2946b25245104a33829612e2518c67b0e9d28be27d85a6945b086c02e4a2b8a36128c25b4a298b3618e24eac5ef13a9289e118821d00b9289603681f100b9288e2a2844d0c5505960b282549443177c3024a1f929218124fcc7490ea918b6310861d0a3a14b44fc462b8c5a16143154a1d8bd60a4a50dc5870b1618a250cc14311f9285e2c985d8942b07ec0f8819a891b03bc2464a138b5e0b2412b4a118b16181a355c1ab0d55283e0fc819a931319244c44a0d894a12e2505c6f906951aae171829c8d131a243554a0985d20bac02e4a0788be170c31d4a058292064a501c2b5057e0a7c2fa85fb12290b5616982d49403113431449e781da0a7c15180f113cd27fe1738270838705b4171826c8353070c0e484ef035127f62d083c493f717c44fcc5f306b927de4b8874e93eb0b7c170805c93e7066c094819c93e305b402e49ef8b72190c2e949ed8b7e17624f5c22313d305440ce49e783ea01724f2c9af0609274e01689d293c7128425b49e18a6a12e2354c7530d51277e29384b893bb1714177827093b70dcc1b8861893b305c40cc49ad880226b24ebc5ef0c3127562aa863893a70d142ec49d18bca181a1a2c5bb0b7a0d124e7c59509711236246811e939b09c42c9829e939705a4122827293930b742e2863886f707440e9837b00890b5616a805c937f05b44df82d9138f166413a49c582d2091413649c383de2706078805c937f0b6413649bd84321ab60b6819a8d171a2c35646c78e761b1a4ddc21900b926e60ce819b025205624dbc52f0c3526d61d883c4936716841e349b18b860f8a350c74d0d411b163a986c4935f1b3c376487390e600524d6c6590bb526ae32d85da93530a2c1428862934f1e24456805c934b0ecc03e47278e921c9a41ac8350ef200524d1c85d023223b24d0c22d0af5267e46888dd0c9a23624cec75d05f9266e2dd85d2933318944cbc9710e3526562de83f10bad264e1648628932301241a586910e9a1be24c7c35b08850276137827301f202724c6c5a1077a12ea4c5c3fb130926262f7861a930f16e42ea498588720f124c1c5bb0ba926064a2830492770afc49d82fc92ff1bcc4bec7210e3d25ee1ff85d892f311f44bbc7510ea61c724bac3af07c91d76313822984521d724b9c33907911b8634586e092e31d7c3ae496f894213324b6c0f500ea026a4b5c3af07c525a63b186dd8e921b72386c7490e19259e1d885a692cb03dc20f42298ebe1baa032c52b0452076c03285828daf1a2c36b4963875e0f7a4b0c5010c09257e3af874e92bb0ecc1e2495b822e0172493c2dd124d1a3634683a90e7f1cfc2c84699845a043c18f468580921a1434c4959885a11f24abc141049d25560a2824e92a704c40be4927850a0b84116805d006a249a4a8c52b0971253e11780350335253611c82549297050c12749498d0e1d520dfc1db03ae04ac0df494785fe251637689438ea61d424a0c283127f0ffc2eb493d8772169a17dc5b3040e058417d893b84aa1b66375867b8ebe1b6233cc0010cf619e2394c73b0e5124e611d824e926f08e412746f58d161bd249ac435087a0d72499c43308760d72498c10b05fd24be026804f05e124b621c861892570a1408a8929806a02aa493c19b033a04a40be49258dde08e412786878d0e1b42491c34b0e021a0e00086850d0524862f286048d9f1d4c367491f8092084c347874b0d9505960b281630cef012434886758cee19d4000491d82e2066a2c7c081089e0af41e9858f04ad246e212844908f92466424880b12160adc48bc20b05f9) (q (ReplayFast.packedGroup 6 0x4c0088738906b004c00888348e8f004c3a34a0b8026004439949d38cb6196442d4953834219da493c5bb0b7a238a449c4a1111f12ec25c83730675222e2dd88878cae174a441c5af04a921fe2e0855b099503d63ef87d90ced01d607a8075013d21ee2ce83c490ef08142818990831b056c12c807f015a063405748738ab6129c27f486f848606bc0a48169026e1654139826f011a0b8c02e80350442064a435c21f050a0c5a427c6cf0db5205e1f083e30b8e0d0a3edc4a30b4d1ede125824906b11e7611e86788f230ddc1b983c88ebf17fc3af829e8d27112c22687010cfe1a4c341849d0e5d1e3612589a48f131fa428487ec8f0b092c1d98087017a01f23c0c60b0c0a109c21785e10df51db620b85ff0eda0924151477d8b3a0f1a3bac5a507911dc611c82568edb17fc1ac875f04960a8a267c4cf0b2a134a3afc0c306b11d1e00887468ea70cac1e4474d803a01123a5c2df124d1d261c389d2802b1e7400a47418f221d0239dc7a50e751ce63b687388e671e84399472b8eea1caa392c77b0e491d1e3c488728e431e3439047198f321c62389c7950e251c3e3d4870e8e0f1dc438347058f021c123a2c5f315190d763c2835c865b00b41964345870e0d123a1c02b12a50d061c3834086870e1c1a146e98f0a1ba21aec77d06b9004e009835c801300241ae401180220d7200ac88700291d0643d80148e77223c00a47398f6e0052399c88b00291cae40b80148e4b213c00a472190ee005238cc88300291c4e43f80148e1f224c00a47078fb60052382c86b00291ba6437801486b30d6400a432d865a0052197c32f00290d3e1a7801486570cac00a43318662005235fc6e90d7d1ade37486b68d4f1ba4353434b8e320d2a024c7190091000638c80008cfb1ccc33e45b78e8a16da24fc745093d0eb63a283ac8d771d1435d46b58e8a1ad234ec7450d391bde3a68a0a8d1f1d2c34740eb8dee03aa364c6f70d9116463a485908dcb1d4c37247038e421c3a1b4c73b06d11bfe39d87388d5f1cec395440f8ebe103a2dbc7430b6d1a5e3a385b68b231d042c8449f8e4a127a207c713081d0eb638283ac8d271c1c1d643698e060da21a5c6ff069503ae35780ea80931a5c024468f8d1e0122340c6930091000634080008cfb19f400041658b6205924f8c27f13e1296e0048a5a947f170451f493b8b5e24ea2c7c5b50b1d1be61c186f88c5b0cac3164933866224ca4e9c32d13a5273612189cc8d330a1434c4ae78b822ab2546c3b11519076629281d88d57090c35541c38486070a246c06f0919284e11f8a12937b09e44de40838046020a0b3c02502cd0eb619383ac893f0ca424f454d870615322a7c3830a9d115e1c0845688ab0e0422a408580460212571c2e715c52a261438a88944b0e2c5124345865a0d1219dc32b067500e60138038806f009c01b43a7870a0e9a1d2c38507490e8e1c283a2813f00a404f409b8052026a4a9c1f312a505ee015817a8abf0e2c2af4179805605e20bec02b02f911be1c4846e867b0cac19e456187161582236c38908d911c61c4847088d70e242354341865a0d022b1c38b0ac50d0e19683428077009c01d4aa583ee2a924b6c02912d92b9632a845f09211a5634a804895c717142fd864095c300c40c949c38dca1d4c3b046e78dee1b9a371c75f0dc51cfe03689c28d63129409b46738002051c339874b0d611cbe3af873e8773021c1dc807c8df30d2c2a686f90e9a1cba56fc7550c0d2b7601a80b28133172c04c827095b7167c31d4ad9882a104431d4ad786ee0de40eb4ad5848617f40d8829c95a71eac0a187c495a30db41bb857e959f04cc2d34acd82b6066a565c5c712dd2b262958ac782a212fa17ac04f009a0bd21f3c55b0c710f861f0859707cd28a62ef86068d671d3435946958e661a52150c555145226fa14dc2a10b3e0a6a562c14310092b0e11c8a589583105420b829e957f2104426844d107d2af614283209577022c1f149e782b6279a55cc09107c52ade1c5838709a527c6138826f011a27c2368c5df0da1104e209841107bd0b6616d82d900b92ad60a281410fd12ace11c8956937708ac4dd4ab185da0bbc02e463f806a01ca31ec63f0b2618f2557c38b070a1602556c16f155715742664aa98b0a181a222c4a1099511062228351088127e625089be8da31b444fc8606954f01fc22383e2954b13f40dd4aa1835e04da54bc55509992a4e1d5844907a1280e2ef862893cf0ad412a49bf8b821554265496b8b8212a42d344f98b3a0cbc30e861b082613e23a8c5930a5a186238fc279137d18561f283e7076a11ba053c0f301de22a448980a715260fac1f688dd11d616f44b540a7814e2a5a13bc9090b6620ba078c8eb0b6a20ba053ca930f9e244c03387a90152029c0788039003217642cb83c711b903c605380a9122603c42ec8597140503c6239871f0066029c05482f7122603b407880ef0bb61d442ec866d0b32180430a82768ea3244c05380a9142e00cc17b805700ce1ea444988cd153e1d4455283770886111420983c70bb20cf42cc85bf0a5620bc15982b713ce21323a8c9130152029c2ed88a9032215dc2ec85950b7612e448484d912011c7e21080a7015211cc489805700ce040438f8a9f15422a9c48a81ff0322088c180880f0dda1d4c3a8860b0a2624044e785d88e3f) (ReplayFast.packedGroup 6 0x2a6a3bcc28b0bb51ade3ea828b0d6e1de25eac28b0ef32e6c2ed46b7977a204411c86ed0dbe212c41988390ef220c432786650cce213442388410bbe250c367824f14422f04303812308461ada3bccbbd102208e437689430d9e1b7c42588331072093c091877905760afc426864d0c9621044238bd517b3108c5ebc5e30c0d2f5637689431782048c35b860b08521bec35d84dd02cd1ade284850f0a1a051c35b87008ef31bb44a186df10961ddc41988390cf21a0c3bc884d0c9a192c420884717822e4c2f18701085214343054b938c0e18141b184230df51de637689430dd625c42ef8a030c4e2884303840709da0d8c38044758f622ef440886df10961de4144883104722f545c9820f108e198c3258841109a16bc15f847505fe1bac376867b0d9e060612a8181049d11d62d785df04722f5c12a8181049e1b3434389710eaa11d25ebc5df0db61b744a1876308eb181c23a8a0297272ef44088bd717260bf25ebcbbd102208e436f884b0dda1b3c4a1894b049e210c09c818317ae16142d98605108a14045844bd78dd619ec5de8811129a2e4e15f884d0c962e4a5eac7b117aa13844224bd59736266a3bcc7b10ef220fc1fc85bd0bb12f4e15a8101062d223e17e830516f20aec08689908ef313844228bbd02fe1de41e68341111e139c421488f8b76128455184d116aa0ffc0038129111d2f4633185da979f165c1e2499d857e29fc2a2820f133924fe2dc864f127d2f3607d809e9797250c3854449889e11244c849418b7e25025e4c42107892b6e07780f315b52f1e2df82810ba92f1628286fa9783140c5e04bc3840a21dc4c88bc18bc218124bcc9790c0d2efe0a88194977b2ef43d849f78c4a27dc5104bbd97362eee14189ec8c6b024453783e10b4a18d41384bb9885a2ede301897708f51a7634e8082976b111c4b14bb382761a0a5c1ca21057e251a56dcadb04e11fde1ca84808dbf20dc3fb8657108e2e0c3d8828b09d21f5230ac6df0dba1c0c3b18b9081330f841f286150b4a03f404c4bb196122e365c684b6973f0ebc1e24b8397062e7a5d6c5e717592e7e3fb8657173e17625d7c3af07852eb62f489909757129c2d34ba9878e00640584ba788de2e9621a83c4974717a4312439187320e425cfc5bb108a211c26e88368fef1fdc3d84b9d896e0dac2c1857903e2158a5c8c3d30b1228023fbc8370fee211c5c888451736222a5c8c7f7108e20f41ff8a9f051613843ea4b8d803e0cea3fbcb910fee2e7c3d847f78fee2e343ea4b91906e16ec26e8844971f042c23f47f7972220c45ce8811041e2e3c42087f71086252c4f2c10b13c9252e11c894a8fef2e444188b9d1022083c5c788410472042c18286ed0d9e093c3fb84df10892e862f984350c392e7e49f883c973b16fc41e89410f612e6e1ff883c9733150431b4b9584560c825c8cb9117292e5e1f885d2972b26ac5c1cb8310792e4e27488468fef04e40a08b090a6a1fda5c8c2890f612e3e32c883d07f6262e2e9859713152e3614587b097171cbc3664a7f841e0afc53f8a36971319644cc4b878a4e186c316859b096d2e1632185d697070ffc3d84b81894213425bfca8316752df61e484b50c3d2dee19c832a8b2316443aa4b79857a2dde08282fe96eb16f41f8896296e707e40fd8638945b08bc5164b718cc6174a5b7c239057e095a5b6c5a507892dae03b809e96d304cc0bc4b678862116c248477d8efa0dc443d4a3984f60b64137827102ee28e25b2c3ab12452d8e2e5809112e906de0db813696c30914123832a96bf26043054b5d8b5a11343124b5b8a12050c5acc60516af25241274b558b7613442658b5383f605e24ccc5bd07ea174a4c3c99908f50b1e3278986858b0b1c162868096a3078c37c4b4f8aa617dc31b4b4d8df6127433c4b4b84060b0417e4b498d222d1e09d86748e5b13b44c845198592189a1a5c51906961cb25a2c7a7112226425a1c79b110a26425a0c3b50b4d1cee46480130012004439d4b3f85722cf610782fc8e8f22b43a34a8d8be617c43de800915192cee293861895ef2cdc57b4b398a5e14e459a4b378a4e14cc59ac8c100260024008801495ef23ec45c852d0026002457b4b2f8a5e2cba599c8090a4e2012167c07f04e10b3616782cd0d212a363de85f10be62a32598cb27047e2052597c53511f52cb619783310b4d1ae633a86b8965714d430f40dd81b603743144b2987060e043124b27864e0ca43974b258bd60b2c2a3862696431f845904a8b8b7a2a2a591c54109992c86004801300221c1a583c2b9160d2c661568b18963f15142d58624963b2314310861d0a3a14b42f98a0a963726bc127474780121d1a58cc32106360b6c10b4b178b7e09f42ea4af590aa2bd258ac5b90b7e20ba562c14115892c4e37589710c552c4616082c30d012c3e2f582b914012c3640e8013001200443954b0b8bd62802584c4a109712c1e2f58afe960b132c26881fb0ac12c0e2f582b905fa08a457f4b0189422782500c5ad14012bfe2d585450c4d2bf603f8252906b002441a4afb81ee03f420f4af9855a14bc3104a0b8012282a57bc0110e252bd6009801100121c92579c5af02be151c12a896992d2189a578c6ed0d9e255a577c59b0c6d2bb602487350a990e461c889908d8713c40d3c0010d86069a575c6570ba92ba610382fc951b))) (q (q (ReplayFast.packedGroup 6 0x47c62e8900823f029c2dc8597067231941e340a78b721ea42de88eb119a232c3d38891162a16ec2df85a90b2e165454088f7047231640bf8c55121e31b41ff828b078e0f142ed83d7153e0dc42108c1f122a110c085835b115230dc1f6821b006a029c057811f010e1c3c0a584b90a0215dc6198b5f032a0e5c365818c823f0a2c05785b9153e245458a82390f5223342de85bf0b52164c2ca8a2d013e047c25c81950a020634518860a823f24543d4813902a2093c15981bb0d0e2a62053c0a7023d086e059821b01622fb425a848d145a047c2be804f0ac531b62dc87ce98ab16e42dd8c55121131ae1f68a7287af243c607822d07ad31a6292861a87af176c1ff83d698cf0a242ed4b47968e093a54aca95129931961ff87ce98c70a2c27087f298c325243054c5f886210dc0094c5d8b76136c4844a819502316262dc0af0162019c01c4c598b721fcc2dd890909c222a2540c5b9150216e41fd85bb1212176c3318c55121d315e466801300221c3a62ac4dd1151314e1b583a696c723641d788e68ebf0fac1f687cb11ce2d8c46c41bb8186092c007800506b61d7c0dd82a298a3091c3994c4f82e217245c04ae1829e2b82626c5210c35312e4de816d0432312c00b8194976312842658b0506a613d45d84c4b809e00dc4de4c49848605b4171826e988f16941ef4c45895205ac2664bcb8b7a2f2a04ec00f0139310e1db809707d131061cb810d090530fe1cb8480941b2fdc5c9421b833a066410d8577141a05f261ec335124530462268a010b120f425cdc27301f209ba1ebc3d70af616041b783a5009e30421ebc3d70b0630f402781fb173530f62b18353074a30460358c1087af13d42b7856307ae013c5cdca151736065261dc57b0b020dbc03783a498731f0c1fd87be986710b40858c32986f0f1c1e28371067930d6014802b04e530ce241897792ee182a618c195002e066a04ec245013900c61108031185f053c0ce4c2d8a1e2882615c5ab0582152c3134c298a0215aa613c15303392c2e1648b0a984b236c32b88d69847217c105880698433084332865b12193086430865710c9307e60788670c96218260ec6630cce218260dc8590cca239260cc8570cb6236a4e9c9d311e906ee0fa81ba982f009c015819a982b190c2ea4c1385be156431c4c11833627cc0be4c0f8c9e19944874c0d90b619944784c0b90ae199446b440f87160e2431b43d78b0616040fd84f50ac5077e08682f9052604940ef867681c325c438485df0b5a114c20783d71406038404149c7848a0cb22b9c4d1099e15cc6024341805a0d02263c98302e2131c60289c70ae6066a604c44d180f042c517c5df12f310b44bc4079848e09bc0fe863304e601e46028a2f0ac129c61238a70980b168c253826f0c661582601c3f9156f0fc43df49c7804e05c455b84d309a2166c2d184a904e609bc59680f903fa00c402e426d938e09b24c2c3af07de2612600c8c50a4214cc5054bff918a14b428e8a0a968317e42e18b4097fb0d740088013065e0cb4390845f0b860fa41ef83f701352fe60098bf897f71fd40a087d297f30044004835d049a2cb25fbc5e10a0a18125fac425089611f25f8c39508f52d3624d8b4c84eb0a14115821905b20174046827497af02442e583f312e92f162e08bf09423109c5eb458b849e162c11e8a110cf21814213842f17892fce1f983c69473172451c4bf18aba0b7c31c49d984fe27625f7cb790ced2fb605980ef01612fae13f8171033602cc05880ef145921260f1884893ab19142e089d497d304fc33a4be7849e2f9609f867897c714bc1574be18aa2129c2664a2585ba171418d831915b628925efc45f0ca218da5eec5550b8218dc07e863897ab150c2b54bcb87e2176243bc2230af51b2e36d867b12861bac10982fe8d1f0ebc1f883c484270aec15e86850d1e1b2c43b842308522f0c380821317931784283860490ef1a3c36586070c1617842f188771322145c1094bbd8b7219342e94b9b802e00da55fc21110ef143443b4a7f82be057433b49bf8e120f524cccbc90c0d261e113852b096e12e42c1815512d30dac19d433386660f0a426c5b91097155415089bf09a612a441fc1f902f120e6314899708f920de1d783f10b7a2dd44ba80fb078a104423747d58cc626623bbc161057e16bc2ef8239129a29fc0c086db0eb61da436786050c0e189c501894b12ae0d8c2a484070695060611c86f50dae1b840c082fc8e5b16bc26884cb02b615044b4894c83c7078c41b46b792e22bfa23ac5b90c9617520f1c7b108ea1f5414586b703c616e45ef46df8bc62a4c5e5860683c721345cd81e3107e20c20f1c28b177a204436f884b0eee20cc41c82bf05fa0bfc080806303fe08e42d785df130e181c5108363157e1b341278139032a063436e87631406189c06e840703c61cb255fc3630b5e177c33d8971129a280c31380dd03ce101c396498784721d3c3ad867b0dae2534423c24f02b604e40ca483f851621345cd8bbd102216bc36f884b0bbe176c2ec86650cce16ec2de8847108210b4422883f157e0e542a283ed130d1ade3d884750faa1adc1458bbd102216a42da8a6d107d1ade5de88110dd619ec23a87d50f621adc4a68bd517ba20c415f884d0b721ec41458bdf92f620f25eec6ed12861b7c425864f0cce21344208bdb8bbe) (ReplayFast.packedGroup 6 0xb3a1bec7e1112e0d3427388b8869b0d3401b88c1070a0e2c46285790cca11143f086571192192c466885500b222f4436837d0eee207414187bc869b00dc4608385071623142bc8665088a1f8432b88c90c96233442a8059117a21b41be8777103a16fc1a685d8888b23144568445195617641ff87bc888b2304462838b070a00dc2bc866510aa15f432588cd03fe16fc4e7881d02723222207c171168906460c880b28713022413943878b9629a21abc2b712610d5608686848467058412d418992862f6a0b1c23f18f9016e2268a0117a611f2028c501144100de462803702fe1404460835506ae058c45c8af70a561cec3fe8189103a014465a88cc80a3016c028838507120e2c325863d08ea160418682328313016445e87fd02fe016c0288189029221541198aaf0cc6192c45a88cd040e21b43c1837d028228843a7875b12e21bd436b8c2b05fa0c1412782c3021a08f433b434d8f7a0ffc4564163995e00da0a4c665162d00de28088c106aa1f8401b852b1462304c11188b9118a2abc3258665119a21540a48a210e9e19ec0ad85cf103a05c4167414984462abc32588cd0cca2154510874f12e2198c45a8b45117a05240b1881c82930e1c1c485bf050232e461881490dd22a6465641638bbe28843a7897118561d6c37a867b10da1e0c1be8cb70b9e2e0c5bc816300c619da0c4c35506ae0e241a6838b0bca177c41a8ae3119900de3f088c5081e23041aa8357006e232457b8657155e06244c182cf997a22f201bc2cf10aa32ac01b42cf8cca32ca02cc387071616ec222403786ae0d34300853f08ea233417b815b0a02016451085770cc61d3c45a867b059e067401b85cf103a05a437480330f79173e11c82bf110500de23a88cd0bbe0e1c02d800f006e20740be82bf0b7612843964037800a01442df85d9115a0ffc01b42cf8a0228843ad86d70e9e25c43848387071204e40948153126e1ba440e889702e216fc54c8247117a176445885ab07d6113464c833f056a0b3c1ea440f8a0223041ab834d1982232429f85cf1962103c09c814b02a61ba446280590cc6192c45a88cd14421d3c3ad89710dae24dc40e828114e232b612388b104de0ad464c440f919232c428088c500b215dc656405990aa016c02c838907162abc2078bc703fe20741788cb7198932c66588cb28b9f330c2bb8597118a173c2e68195096a0f1c4564cc78dee080410486909987330c4624cc58c7a2332661caaf03fe32cc42a8501178e029c65b881c99832d1445e835506ae32f457b4cbf8dae24e265ec4d9112d32ee1448a678b7a299a65cc2810329103e42a805b00a22abc0ff8233178e20742078cb7946e25145104cb594421d6c36b8ab2996708b45574cb18cca2312207c8cd014e17ec2074caf89ce225a656c19519570a2c3de4ca987f62fb2653cbcb0681096e12d858704a51d762ef875d167932962dd84cc994719ec4b88b6f19432a9c31441f183e21582550c16b1541327e47e890b0a12244264ec7771051326e3f3820f11e132662ef8a00992f159464584e30fd13256430885109ba217a649c5390a4a004a648c8b710fa209447c877710b9323e6478c9111f2137c47d4c9189b613944814c8f8fd21fb426b87ea9917322c646c4e509d2227a645c8fb09ce228a644c239163628da643c3f90681321617e89af1295320e30d83770c393206433864d10b531fe48988f30ca2242a63ec2c91105263e1a9898e98f710d421e8b0c98f30ecc1f9808b078a205c2088c7788de0134079803901591dd619c877486df16041b7857a85a7147431041e98c5207a431241b585a606d414e4c75851210042ed4c738a3612e2395c24b0e5507460d581d09577147430d43b7876e2aea638c901057e2092637c4290c1531b6211899098cb2e6c137813703ea0bca62ec13b0cf131662e084cf0996166c25489c9178a05e239dc5290a361cea62bc27b04e1315622f83f70921312e15a82b70c7617ec4244c4394362962550c24909520524550409b875e258c07d8c37000a026a5b7c5af16dd30f60ad8b22982714c428f873a982306c428f855109fd2f46200828b17a130362d084b697db029c2e94bdf936612da5e1ca83086a1862349cb270d252ec62dd8bb0973b14a45ce486f801a21ba177c5c505dd06de25581b696cb17ec2fb85f910692d161c3838b099d1a4e1c08692875708445e140e187560382191c323187915ce2e48572968716b460840798b9201e21c8c37f072111261c0844894ff009453f484b8b82212a59cc32716c92cde4658b44966722fc5a1486f84fe21ba07ac76f01e9270661a89c0813b003404e4adb84f2312a177c2ef15b50a862e082a0909b192c4264a3f8c9228fa570c22115c12cbe1408aa2962b194c6094af98b862f7a537c5cb14dd134e2dd84d2836f09240db4a7d876e29f2538c5cb14e12a662e58c42950330746064a458a4e278a49fc289127d28c62928b389417148459b49b7965e2cca439c5f710e521fe32f8af89077129c43f4835907620d23d4c8c514151d361ba874c868b00b41a24343805a0d0a365c8cd0012315a053c5b9014e2372246c657136d0f5e03f8101015d086e0198a45033a07b40be41bb983e176a08fc3ff0375029e2dc8c650b72047c3f980a70f9e06ee00285bd0b7e165c019828b17522fb404f411f8b72)) (q (ReplayFast.packedGroup 6 0x1fbc4798263122218b463c8a1919e531e62d58905085a23144b4c13902822c24295880a8c5b242c264c4e91149098e4d888f31226218c3f7862d04c626c448985ad11ce218c3e5866f19561f2c48985ad11ce02443f785a9013233fc3e589130b5a239c04885ab120a1e842c385a90a4e128452284b90272007c1278c510d0e09c413986ef056a05d426482fd0e6607fc63c89690af9098e4d888f31226218c3f782630c5b343467f85ab120a161c29384a1148a12e43168139049e1a1c377810b112e20d41038a5d109134363f789130b5a239c3e58cab1216244c47988d9114a0e543e585ad11ce02442d589050b0a161c2d483af14620f8c424844705722cfc37586f30dc625f414a83c50842032c23f426393621fbc1318cff999a23f2131c9130b5a239c3e5826319570fcc46c4263922616b447385ab120a16a413188d8936326c467f8cab0802342e2d485d89a1310045514cab8f9e32ac2d687c107ea2a8a67fc9b105061eac3e78cab0b5a1f041fa87b919fe266a458c7c511621efa67fc2830cc633fa67ec7cf0b5a1f024d8c9b11a1233f44a08a6719f134264d885a905061f3c2d687c11a0f2e5c3df4d05928233e667c88dc9a071ee43d58cff89d21f224d8c5a9136233fc65588eb07f234060488343013133fe4d885a919fa25ec46e89b119fa33fc1fc8aa299ff16b42d4897b119d33f63e785ad0f8233ee5e587be99f316b44674cf78286183267ac4e90f7123ae47585ab0b5a238a655c7cf0b561f1a4d8c28313621f3433687bf05061f3c2d687c10f861eac65588b10f8932ae14185ab0f8e1eac6558b09027233ce21688c49957161c280852b14421eb4571ccab0eb526c614187b30f7e0a0c3d586570f92083c3e785ad0f8216ac3e387c30ba216a41318ad30c1b042c44b4263875e128413189b1138e169c2f885f30c1a335c4f149b1878a0ce430989e28efb17bc3238636812b2d8c473845f07de26c4520873300ee02542d38b410bee1df45714cf18ab6129c26a4cef8a4a1ea257ec2b515f9287e4aa8513143d33b647385b1120933762d1817109a230c44e34a3f8a02143c25c8151101526262f78649075e28fc2508cd51312169c3d482a908ca1d1431d80f719b933ae66b8ce98bee1f6a673c46907c533962fc8ce399ae12ea670cc510b4d337e0a2820b112d271e12389c699a717dc6694cdd80f60312390c0090022004c3904cdb8a722c6e58d801100121c4a66cc00902ad335e19c833706ba0044009832a9393194c2aa89c88e33004400980090e31335621e853313ad334e2ad89c896d32c5432984a10aaa169c26689c916d1334619b8537097d26262f786490c3a262421a8c0098b3155462c4ccf8c3a320c21a87a893ff090c4ff4ccd89ce2292628c24518a1332e3228b3a9993035c2374c5f98be1faa662c029005a0f92661ca990c7618e4234855900b933062c28a86944b28944e44cbd919e16d440f4cb9805200ac1364cb38a4a2c82640ccb3190123ae4758908996b12840a884ba9967199c32788f691d716c44754cb191ba190c46d4caf8b662282614cc29161132b6094817899571b5c4ab425f8c6e18f42cd825f0999324e46a85b1119d098622f83df07c216741308a0698fb0fc45f64c5f8b661f4a5fec43d15e92b165628bfc916316142c38143049e22c43474c138b0a250c4cc4c11903216d444d4b2d89ce136c450412f878212fc25b812f0b46128c008835d00122cb2562c5b315892ff641385b511c52fe641485b511c92fae41485b312050a86150855504be133a562c5b11041026e1d7809b07c92ad655a8ac50fa12f4e2d083bf09792e1e210868e96b7168428084b8968b129c608824d0b4d2a6e0a888ac9377161454d4037806e26ea58dc03719252c6601b8c5e84eb00dc13a4ae3806e2ff256fc03717f1026601b8098957f00dc5f54ab1806e2e1a51cc037147128b601b8a2c955f00dc58c4009806e0022008c0370021085e01b821690df00dc4374013806e004a16cc03705b11cfe01b873e953300dc5584a09806e28224fac03713e927c601b89f0938300dc4e044f9806e13e2513c037144d18b601b862c926700dc499495b806e256a16ac03705a91d2e01b874a80bb00dc02e4a69902616d442c496b8bf609244b54a6189420cdc2d385fd0bfe1ea252ec2ab101528c612185f50b4e129c4f6c3c5119b10d421e87a8919301ac038819a918b161c368c6d1049d230625385fd182122f62c38a5d049e22e64058139115922d62f885f30f51098e4ba826309a122c6343842115bd22b62958b08912f161c58d8304910716142c38b5a86bf11f41af848090db2444405890b0bea14bc30f485591d21a3c46d483585720bfa3dec24304e501661408982806f231402c8037117a1ef4456881d8b761ff6145897a8c2b113430a47e1850227b23c1c28714e91cee32c85d68dd3172c1218a608cef0434108830480b301643f0457782160c1229fc33f07a100de01b84dd112d11162118abe881f048c33b405980b223121c5c6fb070b31741bec79d049d0d36286842f0c150b3e2878604826304c40bc405980b2137c01b4059806e22f402c84e5117100de46088c507160e1401b82cf10aa19942bc42cf869a22e4462803711820e141c5837d0afa15e40ff82230cae192c3fe88c9119a144c65b881d081e) (ReplayFast.packedGroup 6 0x1ad63eb837389d22142024c26304be0bb43be83f90b5201241b987ed0c96174a2a7c64b0c9a23c21b9c2ed0efa296c1fc858714be2ef432588f1121a1e6c45f8885105226ec3ad86f50dae2de41278981041a080c5a4404984c6097c52d82ed0efa0fe459787d30fe21f7464b876f0fb21f7c26085850b5212b42508bbd0fce0e542228139097212ec28083730c0a1d6c37a867716f20124102820b0d021f4435a8523028e2c840908465076a2d0466283e300ee2dec3f140498b0a18143ab86ff0eb61bd43b787df0c4616a452a82fd0ad62d9415a82bb0a820124320873508ca153c2758b20888b16142c3824f15a61a1c377875516f218142228606965f098c12f82ed0efa297c131825f14b62cbc6464981821626044dd4c1180120044009871297f706c44394b2f8c9a2cbc5f9c4e911392cbe25084e9041e161440c88a70efe21a444a8ad3027212e4280860515c31d6c37a857695a716142c3824f112e1a1c082810d0dde1d5417e86050c0e2f0415d850d18d92ade155861a94b71df417683f913dd1df63be8ac518220d0442684e917f11df63e985b50fc90bb63d7828d0b6616d43e387c1156e2a8a12fc2630b52097c3e582ed0efa024452d87cb0efa16a413f80910f4205b45978ae115a52cbe3e58cab0ef92b8601a80b095a7024413f857300ba16946734a5b9956281a502c035022e02ca3bec5a90f9633b40b8827f0f42296c046877d006a28144858aab945a247252dcced02e209fc3d085a904e62cbc6284a0784fe09cc4c28c50940b33b42d488a506822e0427188fc8efb05c413f857300ba168c555469795c20884502873285db097c52d82ed0f9623641a18bd685db097c3e58a5b01221fbc43187a104c616a434b877d12222b4c479845f07ee0f8c2ce83b5140e18dc1768a990ab6256c3d4839d09292b4e5f98a1915a52fce1e687cb012216a425088d916c60fcc1f188b1078e1194456c5f719ad1df63e580910f4216a42f788ad11e6117c1fb8a070efa0f8c176855b076a256c3d4843b18a922b62f787a10b0a161c2d48bf3143222b4127890b0d9a15544ea8cc30dc618dc15a82e708ca21245ff8293033e21cc3d4839f0af12fce3e585ef0b5212844584bb38af201c6038857a91630f3446c8b6319262fca34bc26314b60f3412f87cb0122218c3f785a911621a5c5d988f308be0fdc5b183e2976724442c2858708e619c421686070eb61b5c127895711711a5e128862309821a5c3cf88890c8e1914479890b17662fea649c8d916c60ce46704a5b84be296c1314c3591fa33343f74c05886e1ea2569c5871a1d296e3f78a5b19fd2a2e60088730f51296e3f78ced141b22941a089f9136313a448549698a6a12f2458c6230b0e23f450c88b11222220c12788c5918a31fa458ca190c8e19144798bfb121522b650c8bfa84c305d4268425f84c6097c13089b112d209822b9cc35153227c2130c261141a0a0464942618b52098402c81710502192c3f08c8709a613442ae8c0484c30a044c185a90502027413087c5182a1f340b885870c961f24660875b0dae093c4aa81390f5a065410a83410ae509860b88281178e12845c0896f14b611d403c832c84bf098c12f88ad0b5222c41fa864d15160d0c13048b187ea19344cd48ad84c6097c32688ad15a6283231ac4e70f71097e131825f1a2616a46818ceb0c6a1eac45887cc99d7344c2d48ceb0c6b0a0c1fc85d7068618d2675cd13156e16a41a187bf075e2dd466283c708ca0ce45b08cea9a0716a46818d129a2b1f6c66b4d13941a0a0c5068c938b5225ec6494ad39282324a506c7c10b621f1a2dbcbcb10ad097e12882630c46130445683cd0b6e16a412f8d151a2616142c387bb0f6a1f0c3e687c515a6093c4a48a0c9a2b16a4681c6430baa174c1418ab684bf098c45685a904be340c689c28314d9097e325855508ea27e42e983d904bd34461ca8c329a1f23141274d0d8fee33de4bf83049637149458d48ad84c633dc32588ad08e900be01780b283bf04140ef4cf78b52340c141897b11ae226427487e299e733d43e448ad86820a8213bccf50f55098e1318277122616bc415427784ee23ac078828b179623742d7881e84ef33dc3f9827719e622b407887d5121e33ee27488a899ef16bc3e9827719e622b407887d5173f2e7c414427784ee16ac2d7882699e7219c2d78812918b25244dd48ad918a20bc47b87f311d603c41fc858717da33cc32b891513761d6c36b894b126e255c4808139115a203a679c8c511d603c41fc8bed11ee1fcc336890f041e33cc67b890099e71fcc487820f0c1a04e40a08b090a6a203a5fdc20f0c192e7e2748818918b16bc41187d311d603c41fc85a90ba62e7c32b882d085a231409c814317f622b44124b9f8b5e20a440c84e90fa503c607885af0b5a2082475c7cf0b5e1eba131c5a904c623ac48987cb0b5616b413f890511ce05c4048827318a232ac4c24b2f806609fc0b8826d04e6337439f80aa930b00cc05848eb91d626144d8c3f90fc126164758969850233ea475c2810b5223ac0b88cfd165e131e64384d1099e168c139826f011207f4263426393621fbc67f89b112261fbc1318985122216ac4828cf312d223142d688e70f960fdc46c84210b5a2e7c4734cf3936231e631687ee930b236448985ad130a239a131c9b11226)))) (q (q (ReplayFast.packedGroup 6 0x1fbc1d783f3016627860198c36937702544c0c8fd11d7260448542ed812a2364024813f0c922444329890b0caa23cc3e587a10b0a16a447583f3075e10b41768101022a043c189805d0aba181c3ac897d125e22941ca847f088e19042fb8cd7078d24be2fc84650c810bb604a87cb009204fc1f984a105da194c48587a10c1a1fbc5738a5a91d70254024813f0ca6242c2d488e70b6a20ac452834109d21fbc0b88b80918b045408780a300ba05dc13646b398a21ccc0ba826e8cef0ce41e3460d812a1322176c095009204fc329890b0f960bdc4d484c90fdd0a6619c8155097904fe04a87cb122616b44738cab012a01243e589130b5e20ac13d85ad11ce024409f826384f61e841368177026b02bc078c115021e017204ac049026a03c404a825f85120b1a078c0f10b52341a078cb1705d9025604a80f1132a097c1fc87be84bf02542ed40f199fa341407841358092193c09a8c0319fa0ffc67c4135826a012209fc313015d04d63278d0b012b0a2413e88ea8093097c02487cb105616d44738cab012a012412f882b0b6a239c2d989050f96098c2d4813511e60a6409f890a8533117c3d0855515f2051c31e859d0bf617dc1f1892f0f52023c1cd805d091e07bc568413f809204fc0fcc98111f904fe02482630f96097c41585b3120a16d44738095026a23cc22f87a1027e156c2ae895b092a31541b687a916ce236209fc0490b52098c3e5825f105616cc48285b511ce025409a88f308be1e8431b863d0b3a17ec1f1892f011e01740fc896e826b098c024825f105616cc482813f1216155409a8911012a161c14c88fd0c1a26ec3ad86d7129625543f78877101518362d482630092097c41585b511ce02542d989050aaa051c2c285870a0218143ad86d712aa111640585310a3e1ea214cc5a904c6012412f882b0b6a239c04a85b3120a15540a38585085a181c3ad86d7126e04e458482538a5206b628d87a8828f17e42328636827f0124431879f1186222409a891104be20ac222814711fa330409f875b0dea19dc52a8bee828f0124431879f1186222409a891104be20ac22281390b6624142c284a1085a181c3ad86f50cee29545bc8691035a051c25c41ad8f3e2224405813d0ce9051e0248863026a244412f882b0b0a16d4473842d0c0e1d6c37a8a550f3e230c5bc86770d221acc44484450b0e1d3c33d84ad012a098c2d481c10d6a11941da8c4b07c62cf403f81470246094a09ac2630bde0254024825f105616d447385b3120a16a4306890b0aaa275431b846517fe23642f7861b13ae0ebc46684a710e606b42d381f5026a0a640dc460d812a012412f882b0b6a239c2d9890510c6098c2d4860d11fa231440581ad11b2225e1d789ec835b17bc2ad852510e62fec31c8637035a03f4178460d8092097c41585b3120a128443182630bde02542da88e70b52229408584e9072a1fbc45c880b0416225c18281390de212e437f8501180215ac2328b98812b012412f882b0b6a239c3e58cab0092025447e82630c46183463f898189c62292306c60d0092025447e85850b0e24444c08a1f10152606024825f105616cc48284730ce2098c2aa89110b6a239c04a88630b5223645b18c130dda30dc0028007130217dc5a24981878e0f141b887a90bf211940858641056a0bfa462c10b19bd183602482630c8a242c12f882b0b6624142da809511fa218c2c2858711b22d8c0858cdf101623143068849056e0bfc37586e30526067c43989ec8c1b17bc1558bfb119a187a2dbc15302961cca04ac04904be20ac2da88e70f9632ac024826304be20ac2d989050b6a16dc2d4860d11e6236425088e7075e02541e2816b1632156c266460d8092183448882630f42097c41585b3120a16d447385850b0e16a4239842d0ce2181c2aa874f0eb625bc33d86d702b624dc09c8b090a52146c3d485f908ca0ed43208afd102d1836024825f105616d447387cb13020fcc306498180922362306c04904c6191448588630b6e097c41585b3120a128445c880b0416191c47985b511ce0ebc30681390972231630983c4917305444f045b78092097c41582630c461fbc2db8911117223f444188c5129522e602485b712221fbc12f882b0b66241413186230b0a161c4c0856518fe10b4303875b0dae255c45c8936930301243f780490c591ad629b85230f5116de02488a50fde098c32289b083bf139447e404984be01240ef85b7051616a45368ac48b6f1ebc2d987c683bf012412f81df0f6626a42db8a6883bf012412f82630d6a077c4c08a678516299a4c0c1df0d6a188c63e87be8efb004439c41df8d6a192c0ef877d05162f2c4c04a5b815e02cc047803500b9295615d820505f9260646b896b91a622b627188988efb1f143dc84e30f91077e35a85a903be0a2c53641df8942190c326864b0f761ed43b587af0f9a1f0c3dc87c9088a0e5409c84bb0f7e161409c8b090a0218143ad86f50ed61ed43dd84a10b520fc41d783390d1e10843be873903be2d0445685a68efb25ac1ab81e283bf1614302875912fa1d3c37185870b5201dc12583e303c6111c52a81df08fd1ad62d482ed051625ec65e42ed8f5e16d43e0404984be098c31182ed0efa0fe40248c5f0d6a13a45f587358c962fb235accaf10310126131825f05da1df41fc86230b52012435a8c1f0ba5) (q (ReplayFast.packedGroup 6 0xc0424081ff071a152e26c857d0a4e23f2075c10b089a0cfc1ea87110e121c6c5fa89c908fa0d7c07582c3155d03ae314862b0bce152c4c880d101d51a86085844d067e1a843b487670dea1c0c4be82ff117a0f544e483268d43042c226833f156e0f5454983d11686162416182c116ba020c2a4869b0d3e1a8437b8695017610ac01f835f01aa1a2c3914ab78216113438887090dea1c6c17f88bd17ea27241af8aaf858226445d6854916b901b6036819c8ea70cbc3a942298452218c555c3ff10ad08a611488f315170ffc4684a6d971624e2114c22914da0fac54583f907fe29a460488da95530e3c23d4a8b87d6236448883f31812239a114c22914db244c13ac3ff11b908a611487ef07fe1f8a114c60107ba0fac085827507f20ffc53488d511561e1c438889909ba235c6128a6d0ffe14bc1148a7b8bea2ada13ac10b07d6230c444879f11b222941f988e7089a29b413a822990922c3c114883494db113411a42758c02202c155827494d3239c1ff88ce944b081c17e86eb0dda25c43678a1b12ad1a760d884fe864f1a745884325864a0c9c43a844d07a1287e0fe84cc92f3042c4bc4a0d840e0c124f6c6270c56177c22688e893bb11340b885c91402189415a854104de168c26649c9821230fa4c4c20d162123ae08181070d0123161558b2a917b0b0c5bb48b192e21c241928b4310e9225e103857691070dc4306477d886a10f41dd81ad0b4e0d74004801300220cc2306ca450a4e0cec00f8b08898f17d430d43dd8b920fac1ee817104fe131c3d088f310c6244c30683f311ce0d04452844d04e6242c08587f70e361c244b88b0f1092090c3de826f00fe0ad45c8427384fe05c42e484d10b4609cc5cd80a51555183626388d883e3134426784a703e1131e13f81710b92131a1eec1df07ba0ffc42b83ff11ba0ffc46883ff07d6183460488ce8c1b0ffc14185c911b62bac1f583ff0fc6233c44c88d7089a042c1078d0c8b0f2cfc4d7893887bb077c1f588f310c6244c3f788e7089a18340858a2f122222941ee880b0556161a306c8f31226077c473844d10c61fbc1f5810b11b2229451783dd04ea161e4248585857211a64988229161d0f76226879f1112230c11a427584c21bcc4be847d0fee108443642619016244417f8305056a083c56a88cd10d908d60858207060a1bac37686f312e21b3c4be89570902286c3ce83971621077e1fc8caa835b17c45d541478952098209fc29501960bfa09ac43d012b0024009877c80d317dc2fc8012809316a402480950f421f2c09f806919da24142d585b3122620ac16e827b012209c4136859f048a18ec5b9817b08d2291c02e4069827e02543e587a1009216a40348911026a244c0a381150232043c07889f511e615745e282350c7a17ec2fc87a9109206b44858a2706dd06b6223842d02022a743ac897d08fe0e544524147812a1f2c0ef8cab028e077c0d68095026a244c09f87cb0f42012413a890b0aaa161416f88a507ba296c3f743dd812a0f722c2c585063d09d604a80691222051c0ef81ad110623620a3c1df012a04d4489813f0f9601242d4827505c2051c4858cab0b0d051e3d08a27028d161e0d680950f9602cc04a87a1009204d4489827513ea1f2c01a860d0fdd09d60ef81ad012a04d4489813f0f42012418f8275121615542c2ca2707cf11a431e427583be02543e58cab027e025409a891303be01240348911035a0c7c3e587a10b0a161c057808f042e00dc40587ef0a1e255c34387550c1210842168ae511e5077e0d68095026a244c09f87cb0f4201242d488e70b6a20ac16e831f04c61fbc1f3890b04ea077a1f3c9c9144e167c04689dc84eb02542d480490f421f2c47385b5105606b409f813512260b7418f8263141a1fba131c17104e906b604a87cb009209ec41585b511ce32ac13141478aaa051c2bd836f0359098e04a80490f960bdc4d487ef114a0f7404a80691222012409a891304c60b5c42488a50f9609ec41585b516c6236417b89a90fde0f141f388bd13610f9e21086870eaa2aa2131c095114a01243e5827b105616d45b188d905ee26a43f78135122604fc2d4823504c60f7627388fc84c70f1c1e28ad919ad08d62fb83e6826b025413187ca80d304fc04a87cb009216a44588235105616d403488e70bde1e8446c8b6307e6225c2ad84a70c7218dc2d382d7026a022c1ee824d026633c209ac3f30bde2f1409a4069812a1f2c11a882b0b6a239c655809511b2025402487a10f9622c409f85ef178a03c403482f713521fbc11a882b0b6a239c47e85a9112e0d6c2ad863909ca0c1c4858bff0c3508d604a80490f421f2c458813f0bde2f14078806911fa2724475406980d2025441585b511ce012445885ef0b5223645b1898916d231e2034c095009222c42f7813f178a1f2c3d085a905ba09ec66989c9144a2abc18f82a914f601a404486b311b2335419c8a43151501a61368171046a01a4055402f805e0172458c0950f96244c131c5ad11ce32ac02480950f9616bc415827b0b5a239c04880af04f61e8408a82d9118a098a09fc095009204fc48285ab1226194c48588b11377135c47e48b1812a012409f89050b56244c2d487cb0b6620ac13d8ced05ba0244138859f0b4622c2176c17104ea066a09fc049027e194c17689ba910702543e588fd1106) (ReplayFast.packedGroup 6 0x1084212842b0c3e1bec2808bd4944b208422687bd02161cac37686cf0bea0ae440d88150ee60e140d487f50556123426f88288e5717d450683050fea083c155848d10510c0e410844d144a1fd41818827104211340858afc86070c0c23481e2860717d422682ab091a20a40858302846719ec4088aa70465076615f8ca2835b020c1928a9315ce06b401cc2bf0b7a0ebc08582ff0dd619ec5b7807f07c61a3c1e3841108de013407980ad003200e200ec01d003e0762342c4a915f106b608585bd075e1a143de872b104a050c26d8827111620a410783050dda1b3c347824f18f608dc0d6472b8b7a0ebc33b872b18f61a3a395c5f509461f6c57c872a8d0b042c342882711162e7a57eca25155e1fd409c814316022092342c8150ee6206c52e876909821a14223834316e92be612484808d0b2894557862906061fd40a185eb105226dc0f1865714f50e461c8854d0df21cdc1c98684928f042c216894695e710d466b4af18ee6205440d86c510592b9e3f7808310560afc0858a9505fe1bb43678183126d2a4e549885695c721943fc8ae30c0d2b9625085bb13962c142908b088c2b18543b84a938fc623641928ad515260afc49886eb0cf62b0c46a888b15b32264562c4e911ad03de07b80c68607083c2a28b13060524f6125893c95630afc0c08769140504ee2f582bf047229c459f858715e6150c375813b0cf61b8c593825b034e0a4a50fc3411125286e562878a923b195c55847118b32311a192c91d07fe23cc48e83ff10c624741ff87ef01060fac48e83ff07e620ac45288e7057e1134270810b03022a5438887230ed2057c19287f717ea0d7c50f8a00923b234442b87e3010623641fc83eb123a0afc40f491d903e21c445588cf1132113449886eb0de619ec384897112fa163c50d89c912390d560828354928f251c514425b8046009412d4ad58106207a569c01d06792b362dd8aea912716ec4494ac5804618545284a7f92ae1fe2538caf115d1287e31585e70df127763b1890493971344265812916a5224e2508b5509a2001c0948892938314d453d491d94fe0952408c67b12e2310a3dec2bf05722042130cc37003e0f1a041c26101061b0614183d38b7e25ea041c0831225098604188dc838716fc13f897a81af16fc04cc97b11a1020e130827f010616fc562408391e6218c041826104fe070c48885df01ae026447389c513b9035e48880d711ce11343608c0681af09fc4e0408390c6070c130808304fe17243de809911ce042c46c86c111ce11342e48171140e01fc13f80d70dd61c6c23e842107a62db413743d388fa10842e48171140e023413f82b5060207fc48e803500ba27f450f40d7889a1c244b883d30b12277204cc1710b9209fc048809914e2272c4c2832c8107098406b85cb01051d7e516819a804f009c05840eb81a20a5206bc26104fe070c1a180990107239c46c834304a2035c46188890f3e241445288490ebe020a06bc343118622243cf8905114a1d7c075807f01ad1ef6014802b00a6015465c87bd05e529b611d8a6c958b070c2ec4ab991fe22dc3c9887d0d891a76253869c955f0bfc37586ed12e21b3c50d824e84c3070c5dd82609463083c581409981220262436c7fb09ba2022130c26111e520d60d683c5086a2ff2130c863117a24142e487ef0f3e222446181c311b2042c362891104c221242f582b9106a1bac4b88b0f0c52239c5b1844715711b165ed866f94ba1d6a130c5c904c22d8c5184261889a042c13086f312fa1bb436786eb12e217d430082910f3e222446183850352202c15586c5056a2b5466788cd0cde159443646c5889a22244618a010bce17a437d835f0d830fb445241a98d821b3c3628207028228944ab82c1162208f401e81a894df241c5378aae956f15043154a9391b62a4c557c75b17b52a4e36b86f511561e1c438898894df1b5c37a8797110222ec4c44a5d8dea1b5c4c4c385169623ac17f89890609246e1af891b132127062e58d0080cf172c04880b1015e019c4e049c583121d8245ec7630fdd1a861f686a08ec7138445242618c02283452e82608e1b050c49c44818bea169a23bcbdb10190f76106868084eb11dc17f42298b4a271c53741c3838609d448981c383860ffc46881c307fe215c0e183ff04520f7446a810b0b7e09fc240454b89ba235a240c3ff07f20fac534844d113213745178c250ba90c9e0b68192838723cc43183dd07d6230c444879f120a23641f988a514d2070c03f80eb867e11341ea870d0ec603aa0e1c8d907e629a422683eb0386301c48841c391b20fcc53483dd120a22943cf8889118608a41f582510106035c42440838216113419f85eb05722c3c11d88390ed21d9c3b2842b084a1bd4373870312fa1abc180829507aa0f444e480b70b1a020a06bc10b089a0cfc3cf88c304fe09440e188bd0ed21d9c3b286f50e0625f435783d515260f444e4848106be16341c680d706020b0c19340d789ba242c19f87a10f3e2224461827f04a207fc04180d700ba00d44e285410a95271619f8acd0989020e041869b0d3e1bdc34a854903c2131245ec27f0386090c26e890b0f421e7c44488c304a203ac45e82b505860b044e282710b2a020c34f869500be01743c2873309b223f40a989de917b042c26e890b089a0cfc3158b430a821c4438486f50e36))) (q (q (ReplayFast.packedGroup 6 0xbf417f894d00c6078420741cb8dea1b5c182838507b900fe46e8019839600fc10d88f50bbe216c0418823003223cc1ff828b103a2f2c47788df023e1d3c4cc83d78b2e25ea08fc5df057e19ec4b883d70ee20f3c5014007800e047a255c9c31439123661e862687af08e415f867b12e21cbc2e784c30c4d086e0e5803f0032086c1ff828b103a2a7c47788f10733137444e439385fa0bfc52a80630567040c1df421b807e23ca0e5c03f11a1047e145821a807f0e4c01f808310260e6400c886313522f2c42c83ff10ca177c11c885107da25ec50b85950b32165c08f83c5078e30dc210837107ae0ad4164883108861b4420b8ac102720a9415981cb09710f5e226883907ae18521ccc03f072600641cc83ff0516207454f8c9489030ec45d24399807e218a1afc4a3097100fe1c9835f003200fc1458bcb07320afc4a388e9118e1e8c44688a708d30fb4192439987260d7c00c8083007e0a2c5e58821089a20b42ef881907da25e21afc083007e20ac15f8947122100fe1c98019010600fc1ff828b103a2a7c1cc8469057e042c4988a950dd61bcc012897112fa12042268a010bce17a4557812306be0fb44508a2311450d7e4b881d111620d7c4914481953e238c47284dd113511a64138829084b137440c43998e920ebc2de8b7512ea03ec5d3403f87320afc21288c311121e7c473844d021611a44988a950dd61bb433d89710d522dbc500862b0102179c2f481e7155e048c33a86790d221a8c37d80bb085600fc06a4425884a0e6415f839311121e7c3d0810b12622a5437586ed0cf61b3c5b7847780fe0ebc1e6893702460f1433a84350d36205c6648084884b0e6411c82bf07260fac1f98a1b1186222453488a5064b0afc19243bf8d221a045f4837c8733020c415439390ae020c40f82bf0726251c46d42758e9e1d6c4b886f504ea280a1c9c01911b20a2c1c983eb153e235c55188d50a8a1d2456a8857057e24c4375867b12e22dbc3158a2300fe111c1f088ce87272b5442b82bf11b200641458393153e235c55188d50a8a24c4375867b12e22dbc3158a2300fe111c467874907c10e4e42b82bf115621c43c383f9119e2264192c44d0c2a02040858931152a1bac379897112fa280431589c90bce079c48d430384721a340ec41d187060e0431541ad82a2273a07ac21503a100e61078509196d007626785c70681006600c885b0fce020c41182bf0f1e21e4459801d11ea177c3bb8ab103021d6c3b48a211452189c2768363080e1bec1c286870dde2cf45a586f8803b00e400e801910b61f9c0418823064a03d447788230fce216c4458c9b035a200c15f8303190a23b2181c8f10b761f9c29a84a115ca2c2409c814d02aa0d042c38741075e21041258480835b08e415f8a7081eb0afc3c7887911662b0c36d867b0d9e1bac4c44039803223ca00ec8d100330c940418a930072204c3eb80f5003221942ef8303047206b41e2842115c6007442e81430da100761e285bb0cee266c250866d0a562c244e5814d06821c9400e8411076d06b6041881310ca08e42ef81ad10ba050c21686d110c906b61d983b10b761dec4cd866d035a0efc66b83390ea6146c5f08129161106b61e58c0d084214ac5714019803203d401c8083064a06b2181c03906061f5a0d6c7d70606222c43085bb035a139442e430390be0a762708850846711341f68bf0835b18043eb81ad0aca137c181885e835b30842e941a98b4219ec4b8894d0c5603ce0ad85411949006654980f50072020c409832500320b2441885bd075e1f5c3478435087a2bd4079801d10ba139c428401d875e19dc0d48724803300e43eb8083064a2a4c07a85bd075e204c3478435087a2bd42f88019106217ac00e86cd1296217433b84a30fb614840d4824d025a12e20d4c08b18ee0eda00ec67b12e232843b840198d1e10d421e8af5010616f41d7881300321b34079823912ae06a400e87f881e712ac57c401d8be20f1c246886109be217c41a824b003a1c9200cc3af078e020c409867b04661dc442f807f106a1a141f1824b08de1c940798019015906a61558a7e81eb218c01cc08301ea00e209dc74f0c0d03d607a808315e20afc04180f515e208e4573832512621bac376867b0d9e250c4a58ac312ae093c55c8477027229bc584899b0a5619b207ac083027600e63e98a9315ce0c9401c87e5089a1f4c15f876f0fb21f7c0858931152a1bac37686f30cf625c4367897d16de280431580810bce17a40f38937024619e407a86fb08560e4c23f413b835a2b9c5498325010606a414e81e30bd60afc0c08769161e189c085813b152a23940b0888b11c50a762fa8239057e0e640858931152a060437586ed004a057c0b087230ed219ec3678b6f049e252c09c829d078a108421a843d09f2109429a8b1a89f31144226808510ea2d1c34d44258c5218ac23f847d0bce17a42a08383084a02041f6886907211096390869d11c50a7615585f50b4a0ec41d980f7036213e414e861f1656336a14ec3b1087a184c5e98c1081ef0a7407b82a2873308e415f8a711262200408586eb089a20445578807156a222c181c34115c906a60d68ae7064a020c410844d06061ef4085872b0dda1bc437986ff12fa2894413888b1052083c367810b0f7a17d415c881b102a1dcc1c28b1103520e643fa847f0556) (ReplayFast.packedGroup 6 0x245c3e1893b0dd611340ad8971156e25ba181c21b0f8201243f087af0f761ed43b583030f8611a43dc43038f7e196421c85d30b262cec13ac7b909ba1f2210dc7bf0fc21ebc15f86230b7a2e2444387c3106e1f243dc8343072a20d43d6820b122e24ec37686f102b61b3c37f896f126e150409c8c28835308d43d5807901021f1413a87cd04361f1c3df85bb0ba619643e1844d11161f243f087af057e1eec3da876b09020c0c1e281a90d9a1bac1c94303857e1eec3da876b087a0254253810b0566231c3b4815b164618aa13ac0810f9a01e411a87ab0f7e1f843e2821b0f8e16ec2e986590f861f0431183af198a1ebc15f87b50ed6042c49888c70dd61bb433d86cf08ee1dc210dc7e10f5e0afc10d87c304ea1f0422684d70f92195c0858585155e1ec40a287490f5909d62de85d30cae135c3e4421b8f7e076632c898a810301e411a87ab00921efc2ef80810f8a1f843d782bf013a1f0409d867b12e2047c45786270f8e056c2a085bb12dd04ee2ef86cd0e9e24dc4cc8a2102722d6a04ec5bd0275020603c823500921efc04e87af057e086c18187c70b7604ec3e08081193209d43b48a290dea0c9209dc5df075e1a3c0ec842102750c0e11a80790f7e027410d87af0bbe126423c87c1075e16f418181f088f31ebc15f80490102047c13a86eb14520c9623c82fe84371ebc2ef80490f7e1f0c39587c90cc6266c3ea85d30f8e1f042cb811f03e31d3c4cc409d8fc21eaa03cc2350f561efc3dd87b50ed60fac1fd83f10f861f043dc821b0f9a01e43d78049064901e61f883410c4616fc1408aeb013a1f2439b87c7130605c426981f100f230c439c421b8f7e0fec3e183f10f8211341f58c06810301243dd87b50ed61ebc15f8615193202043b486f50dae1b8410d423585ee05fc11a86a10f9a1b141468aa3153e1c82362c5bf110e33ca350c23502fe1eec3da876b05ee1a8414689470d8a1f0a4a3c5bf16e233ca499c6350f891df6210866f0c0d1a8611a87bb0f6a1a843d7877715461f1a350c5bf0bb208d60bf87bf05ee0fec1f887c30f821ee44a3894d051a174449987cd0b0a094422683eb00921eec3da876b0f62090c2fa86a10f8e1df430e82ab046a1eb24a6c947126625343e649478b76251a4a6ccf515d61f224a3c80d0f8d24ce3df83fb0f861eec3da876b0d8924be27287c4924f120421c865d17fe247643d892c9067188c15f8c710fa6135c40e8826901b13843dc473789ba1ee235fc5bf10191aee11f867b0dc625c40b18a1d0c4e079c27886950a9a1afc39b425b906617ac59841d18cf61b8c4b8825b03a223ac35d8b070d2b08fc2f5869502c5246e56e805c8b9316bc55842ed8b920bb23aec0490eb9001e0a980068ae717142b945b585062f2a181c049060506a602481a883b301240ec416584b605921c8c3830721113e2da844e91d3091463246df88461b7a1eec27f07b9237e0248a6c85db09e417648c780922a520c0c0490301184e0058612823f16b408f432986522d32359c5c90d6515ce13f857284c7172413148b98b323372458c4a109751dc60248770915f01244a6488d8b8624ba441c5b91709219e2e289fe828f17240a348598b72305241cc66718e90dd61ba8ad2826307cc0984835894222e2408c035032520362e48904900308443fac107060900fe461879f1112177c3a7875b12e20acc57f862711fa24142a0803e8f471374452477b8416294c6164753851626b22f0c8290bc21f223a4c52f14f515a62ef850914421d3c4b8875b0dea189c2b482fc8e57177c2848a210e9e25c4594875b0ed61ed439587ae8e83177c2848a210e9e25c4594875b0f2e2204413872b857e0ace37a86d705fa0bfc108820505651c964038d090f591a764838cb7104d173e2fa82ab14f6173c292861d08662c82314c6590f8a23ec47c869d133a20922e7c43b0a7218820e6c659123a149c3ea8933068212e425b801f06760d4c21d839b173a1d442c18a1f039a051c0ab420d92961b3433d85cf02be0afc64286290c4e08340738aec8e431f2426f87c68d5304e40a0895110190e061a98b9c81b30e0406c46a58cc61f04457882110ea10043bb89270ba51a762df8a648d2b0a4c093816681b32ac440d406381b2018a346c0c900f909ce1fb834104e51a1620b80c88c27256c05980af006a021c02e448d8cba12322f0c5bf080217622d0c4e10fdd1236293893313bd0f7665c8a0513e10d9e2e48a7886c319ec4b8848d02c5080e56b837915a207dc0df40e38a8215f205dcb3b11062912041c5390c3d00fe2e4817112dd00660418019105e219c48980a7007e1ff43f988f7119622443d380bb0eb61bd40c08b790576042c0e540bb87ba0064489803f122a020c47b842d10ce20bc46588910f4e2744303860b0bc2178c2d087f304060d841b3810b0c261bb437986a90d9e25f406a838508fe038c35180ba8c27042c5bc8931060a0aec10686950d021a941c286d50d1217a605d80d48407232c44887a70df6080c37686cf18ba24da101cb79119622443d382028bcf0a2c2ec44f996f213e2101c203111d168605387fc8407083410144f9998e223a261c9550a263182101c203166d0f7600c83dd014e00fc3fe84c2889f2de4040844f137e1baa261c3ff081e243c32b8bec881f33ec3f943dd8032244a10dc93700c7)) (q (ReplayFast.packedGroup 6 0x27740a3c4a1161212dc0a381cd803e0caa04ec02f0fde2444461879f1112083203cc02f1869018e01788d880a324143d086bf04e605c455f8a07006602440448341028e1cca017c62305ee01e40d48051005e018c145881d0bb21f842ca85a900322f444d6809d104e240c48382bf027619ec3bd88af0e4a056c0a88bbf097207fc2808cb6813b2f2c04e85e111ca0bec486409d813a03ce26e88a6813b1f842ef8425057e1adc09d4063805e014417b862300f206a40248019039a1b0403187d30fd60afc4cd84a10cb21fc42ef813b0cf625c445780f30c4d018e17b80490c4600640d4809d0aca198c3ea899b11c62204413821b120e10e4031421b857e01242ef85c902760604229867b12e21d6c45786271442181c0af84ed085e1be204ec2f70092188c00c81a9013a19644cd8903019713a4450409d85ee188c0d480cb1206243441485bb0942177c15f809d01b30d0439640cb85ee188c0d4820f0092188c17b8019019603643d28907105a16ec4cd84a1057e28dc24386eb0cf622bc3b8815b00fe13441a083af102d0366210821b146e251451440cb8c46032c48385bb094221541e683410605032e31180cb079a0d0406c85bb09420c0e58284cb139613d458440d98092036410787971102209c34e85c9146e140c2868453046b05d437640cb80921a3c10780cb104108363378a28839b01e4028802f0092188c17b80190352073432c84391282018c10687dd09ba1fb2106c4ad041a08d2031c65900c508d641482bf15861b6c3678234841b267451888490bea24b4299852109022c320e6c07900a200bc024862305ee00640d481cd0fe21b0441682bf04722b0c4ce86db121a1b3c5b885950d52093a0e6c07900a2188c17b81a9039a1b0418141cd80f2014401780490c460bdc00c81a90d82137c0e687d50d4a083410d82fb823e04ea106c0490c460bdc00c84df039a2f3c5b841cd809203644428c9c8197177c15f8a370dd625c43138567196d018e5b88593167500be02882f70c4601e40d48049003200bc03188ff01961fa4145820c8197018c03c862305ee00bc47f81a9019623e44458c8a819701e402880630092188c17b8019005e23fc32c8941104a08e46388439035213044ce8ac30c521b6c37281cd109217ac14a80cb0a5e2472065c239100a032c17d4235847210e44ab89b7123907362fa892d0a3a120457b4063805e01e402880490c460bdc00c81a9039a0a2c40e820d120e012431182f700322f44031420d88722f3c39d41cd80f2014401780490c460bdc00c81a9039a1b0410687f10fa61fac15f888b0fda08d421c86590902293443d89db196624b211ac7d1156a249448b420d85ee188c0d480490c460bdc00c8c8b0cc6266c59641cd805e01e402880490c460bdc00c81a90932073426b820d0fda1fc43e98663087208d4199892d17c61872199c43910f508d621c85cf0bea2ad449689370a0214b428e86d316421ca41d883330961083617b80490c4600640d482350726198c0a18499071620b4106843910920f142f583a911bd083641684390bea08321c9c8290717252c4278ac2846b0afc3de8829105a17d43318439041b24b41e2852d0a3a0ec458641cd8c460bdc0d48bba80c7135c486402f80f20144024862305ee00640d485df005e05fc40e8bd1039a1e4c43e88b711f223ec3f0882510662bfc3b486f50dae1b8417f893700c61dc20e6c07900a2012431182f7003200bc5e8881d039a240c3a080790c460bdc0d487e0839b012431182f700322f440d484d70fc220a415f809d046a239201cc033016500be03c80510092188c17b8019035200e43f4820d11f200bc0e688fa805f22dc43e87930c46083c017882518e2172404e8a37196e1d7447086ed09da143422981758d9e0e2a017c5bb116e21f43c980490c460bdc00c82830b6a2384017875d167a150c37586ed12e21b3c4a18a031442114c286838a805f1e5415a82b91092090c138826f011a02240ba8177005e1c4a106c7e905ee188c0d484c11776324201cc07900a2012431182f7003206a410683930cc6266c4a087eb104e1e5c45d80388727322c3ef876f0fb21fb43c487eb14421d6c1c9883305650e4e2dd8325850625ea017c95b005d083603c80510092188c17b801903520834331894109b60c0e3e982bf013a1f9411ac11f01a71bac3a782ff01a628a210dc773102a012406c85df0ef908362608c8e839b198c4cd405185ee188c03c81a9009200645dd881f041a014446d8659133623543a986230fc607344ce88d680a30afc024862305ee00642ef821b0fc60a2c5e88aa30bb2235c46a877b15fe1ffc3b08151128601444e7421b8bbe0afc024887111561e1c3bb85c9030223543ad87690b762884514862716e213b41b1840711ae1bec59e89af0709083602482f70c4606a45dd881f0032234c10688db04361f8c1458bd11546235c26b88d484370afc4a586cd0d0e19ec3778ac311aa222c59e88d6841b01245dd881f057e22ac3c3862305ee006410d80390fc62f442b488d68073177c15f8049129600e40c086cd0eb61da433d8bf7041a1dc210dc04910e222ac31182f700321ddc3f18bd109ae235a0d4c4010103012400c4079846a1eac03c80810f9a1f843d782bf0352086c3e083030f8e16ec445883513361f243d686590416) (ReplayFast.packedGroup 6 0x195c2dd888b148a28f41e08cd70be62cea0dbc24b065906ce5e3881e82770fa44b6841e823f108c070c5170a0e1c0206cc529096d034e2ff8cd68197027406587ea813b137426f87dc813716f44ba40798b5e0d82031c3b3186d00fe21086d080730fc42de809a803b188c17b802f0f96012400c8063003a242c070802f003a242c01f81390f96012431182f70032018c1fe803900a206cc13984a5097626d466b4051894631ca01cc07902fe00bc48885df003a1f2c024862305ee006403183fd0f4200e442482b900a220ac04e867b12e21aec5098a03023e01fc22388e716c6205a04ec2b901a5014601788fd00f2229400e890b0f96012431182f7003213640284039805e00744858079007e23f40a2880b044604e403180490c460bdc3e58019013a00e409d8905118203640d9c4311809036601787cb00c620ac48885df0092188c17b801907fa27f41e28597075e036209fc15b0cf622ba09dc02f020f23f4075c4d9114900e61fe827f10de00e40b68c490326165c4f040398f42256c3098038813b00bc00e890b007e23f40a2880b044604e43e580490c460bdc00c806307fa0ad415f882b04fe090c1ee8597186e27845d4826b032501e6017801d121600fc09c87ef14320504405852b1612277200ec02f00f204ec08387ef003a212415c85eb0476027441a8905027e2c1a04ec02f00c601e409d81070fde1f2c024862305ee00641fe843904e603ac252801d041a20ac42482b9024215943cf88891016246410586eb160619ec3718971164a027200ec02f020e1fbc03c87cb00c6012431182f700320ff409d843904e612944528565007e04e411e82491016082c0e8882b1276056c0db81370366158426e8905003a31120e8c3fd03cd04ee0318079007e04e401780490c460bdc3e5801912220b0442482b905860b0442482b9043605fc017891100c601e43e580490c460bdc00c83fd01d609cc252820d105604ec51f897103a22e0a106c02f109208ec15c803f02721f2c31182f704fe31440b4813711d2067c10686be8583086c017891100c601e401f81390092188c17b87cb00320b0417182c3886210dc3d484a309721ad416142e380f2086c160802f1222177c01f81390f96012431182f70032018c1fe8273094a0924171882b0ef6202c55081af120a04dc57f815b0ed21b8445742e3805e1f2c03180490c460bdc00c83fd00f209cc10d82c1122221bc161c77b10150b0601787cb056a0afc415827f04860d9c3d1890484e703ac4ae8732843700bc3f78107805e132204ec6b90d2901e601781f8807f027403c802f020e20ac11c82bf0f96018c024862305ee006401f843907fa2574075873302961234485821b101620d411e890510922c1c2f5813f8ed21bd4373813e847b17d4462421b805e01e401f80490c460bdc3e5801900c610e41fe895d01d61ccc0a5848d1216041c415820b1911027601788a50f96018c024862305ee006401f83fd11fa138c04e41d1964a0742106c4ab160d041e0178079007e012431182f70f960064083806308720ff44ae80eb0e66052c246890b03cf229410d8341189e13744824107807e018c01787cb0c460bdc0f381071215079e02480e10031041e01f8079005e23f43e580630092188c17b801907fa086c1a0827f087225743d0810709ae241435f8171140e02340f38033078a27f405985a509aa256c0fe836683cf1ccc35984a905e607f426a4107805e1f2c03c827f00c6012431182f7003200fc21c83fd0f42090c11e820c81c30ff44934079805e1f2c03180490c460bdc00c803f07fa1fbc070802f0f96018c024862305ee006401f843900f222943f785f51362197459d40eb86720f2a070c8490b0e0276493890a807f038401789110bbe0124461879f111200fc4158239126e1b443668687084e10bc33d89710dde1d544578b6f1406189c17f8a2103ce039c2768106807f018c01f80e1013a00bc48885df0f96012431182f700320ff4461879f1112086c1a08c4f120a0b0c3038421058209cc424893901d61b32139c27f00920bdc13980188583012417b801907fa0b02161c74f0eb625c437a86d718560bfc1be88ea84e70ff413942c196da0832075c9d10476177c37180ea807f038401789110bbe0124461879f111223f401f882b047224dc36886cd0d0e109c217867b12e21bbc3aa88af16de280c31382ff17ee079c0738107820e264201fc02f11fa038404e88a512221f2c024862305ee006426c80511216327c01f8a2084e71e8411ec2e505c6256c48d421b97ae172c048834302e2281a070c02f114a0ad404e82b910921f2c15f882b0dd2239c121827f06ce241419f89110092188c17b801900c6230c3cf888901c21084106c3fd179e0f72070c2c105860afc15c8a290da21d3c3ad823d0dea1b5c345837d0d462c444758675060a1a6c03080e10bd107fe26c88fc807300e4399409d805e2444461879f11121fbc04e81ff0bbe012452e875b0ed228843038a110c4e0d8c27686fb070a1a1c3778b3d15d20d2a0ffc02f0fde00bc666409d805e1f2c024862305ee006403183fd05720afc424882b00f2027421081ff04860ebc5eb8baf0b9629841a141ff805e24443f7879f1186222452e875b1442140404e87cb00c601e4024862305ee00641fe842112ba0afc41587a10682))))) (q (q (q (ReplayFast.packedGroup 6 0x22c400340bb8176001a3b6c9cb000d1d9650f80068ebb2ec400347539126001a306c60d000d1d2e566800684c7098c00347439172001a3a0ca9b000d0a8615080068e7732d400342ed85da001a39bc81d000d016602c80068e5b2304003472b9542001a394cb81000d1c9642580068e432c14003471993c6001a381cbe1000d1ba64ea80068dc3291400344d389a6001a362c9d9000d1b065ee80068d77213400346b99546001a1c0c4c107011ade4fc80068d472d5400346139472001a2e7cb09000d172e43980068b9320ec00345c79466001a2e0ca5f000d16ee4cd800682e705cc003417782ee001a0b7c16f000d05ae0b580068aaf155c003455d8aba001a2adc55b000d15462a88006895312a4003417182e2001a2b1c5c1000d15562e380068a7716ec00344d189821d0a0bdc4c102f505f6260817c899f133c00344cd899a001a265c4d1000d129e265800689431554003446b894e001a220c4a1000d105e2608562868713041a1402d9306001a015c7a1005a00ac27084e70f321e542dd8b8087af0a1c52741db8a3615e2003c00711de076c42f890510721f1a0c0c285055213c418d822b05a905d60c08b3d0eb61bb45088bc1069a05d20edc00711de241400e81db19522352092c6e312e21b5c0928938859f179416741db800e23bc333864d0c25032e087869c800f172448180070195026e2f58162800f001c48387c708e6012446a89050b961a8c165885e800f2354003884507ae10844e8875912fa1f1c23985cb120a217c276893f082e10442354007800e0f5c21085c91206201c287860b0eb225f43ad86f50c021f1c239844103b6241449f83ff082e0d0c208846f01f6026c235441787ae10842e48903127e24241a188a116ea08cc47141db8b92240c42f8c230aed001e30087c707ae11cc003885f0b961102003c5c9120618043e3800703b6054447c84e31141076e10f82a7050a0f5c239879903b6074c1bc84430356173c20b80f1149621ac3a1881105a9001e10f82a70f8e0a1430083d70b9211cc3cc83770b9e110c4c784170a76292c4828007177e1d0c3b646b5855a31a21ebc7c7120a172448183d70516032a1ebc90511aa0ffc1eb83c48d670a2c2ea46af99ee29ca20fc10b083d1aa60a88968814703c4051871e8d4b083c2bb422586420c6c11282d48d47196c32180188d430a14278469d811a02aa34ac033184d0e4e0b483928cdf0ebc1f983c48b9319bc42f869d0d2a1fac48282870b92176a34ec66f10be1994482469591aa2774337885f05961f1a337c905003a242446a842507fe1f1a315c64513ad18a62f589928c2b0c8418d82db006d184e484801d10bd178614a895f0c09173e2ff85fd0e31172e48287fd120a0074053411f8c0e047c30245c98f8e0ffc46a45b58aa215ea2d9c4e30b530a7443143b580920ed41ef8a3b08ca00622c6c049047617ac3974543885a150a1becb1d06fa17c446644f186420c6408a82d4836717ac14a8a1d016e254a072c28901ca06cc33281bb0fc622644c184e111a913163328c5887a3045419041bb8cca0b2a0d9c8d707fe0a2455188a30fda138448140e585120bdc07281b30596308454081bb1796306a0ddc2f707fe0a240dd82f5938a3262165c3ff18cd06ce14482f71816235c1168bd103660dbc2c083a5009e232401a89f313062f1c0be41b397a223445338541059633e40d942cb851208b460b8a890b722c542aa80f10e960c7a0d9c8db11ba27144f640e58512196c4c180e50366235c44c88d504a211d45278a9f045a2f442d988dd0b7a0fac60b88d1119e113419f82cb055220f42f582f5047e150431787690ece1d9436b87030d5e0f442c6884709890bd61b78c3b0b020c7c17a83a485970c6419080f103fa30ea072c3ff1521021612c825501ca0212092c2cb143a189c2788125034d058e16582c902c6287431381230d850f0e5e08a11069a26441d587f486bb295c42441d986ba004c004801106560cbc1e1408193de076404045198bd61462097c5b90c4604bc5f645a58942266c1de85a687b30f641a0429d853a161e55587b2853b161c4cd885f0bb61ecc145829d0fad00e601c83f113360d0a2c3c861183a192c040c0810f65161625289508ad325244aa455f92ce335a069c5fd01a5150e287860a84371b343a7821b049d13f622683d4898f04d430e426f8b8a09ba17ec2a9098d04d621a81348207284417e82ff02060eaa276c3f90b7a179a26ac3ff11050b2e165829303ca189a264c5c1152d12ae29b8523002112661f88340891b17d430e40298b3a0f0a013c029004d11e62e089ca81cf039c3b844778576080417e44698a52160a229c3bd1819109e311864b18f91096311873486cf0a040b883670b4613421afc52306bd107e2168a72880f142446943e98a7233ba199c2b7153a251449840d999ae0362097ccd50bde188c2938333178604ba1eec3f113dd0e4e0a5819486fb2aec66743638b3633921b0c6fb0bc62e4a1a5c145126d0cce2f78cca86070bfc36c877082770ed4232813a85f7282c57b851d11f50bce325899b0aaa133c26683d915dd09be173826e85c7276c29989e28587210415b8822858313f40fb855e85731ad440542418482068c50e426b971a12e211ec6790f3a04f4127421b895e2882106c1690e65079e2ef8a8683a3) (q (ReplayFast.packedGroup 6 0x216453a85d50cb20062168c7bb05861cdc45542c391861eec16187df05160c4c42982d1061d0c4e461801d057e029c2ec430f917e137444a42d18cca0b2c45542c389c2225215fc3ff11550a8624c85d284bf08dc11d85a70bfe212212bc4a70e4213d438c421b814e221c5bf843d086a0f0451586ca842f13744284019809200643d980490032072e00e87ce824b0a8439240ef854e085a03cc2c900f100060778001102d03be47988d101de0ffc3e140ef91e6234430a8bec800300045f987e681db0a244bd40c78442085402940a181e205b4050871e800323cc000881d0a8e216a000c0010aca207442d88f30a9e1524468400191ee072c06388410002070443c878f11e2234407780ed0592208c3e1881d10b609e41e988f281df072c0638841000224840f3850111da05441cc85ce81db08ec02485e50e9e04943ad40c7903a216c00082a70436031c168824304f2095c076811d00a603742c986aa81db03bc07689cc84af207442d81150f85031e10d882311e61f0c0e5881d10b60004153821f0d42043c07881150626153c64081ab0bbe0a6c06386870eaa2a1c51088ed0a0205440e940c7800206ac40e885b054e08e410f824f11a204e407a837b0e9a00140638a4908360f2210dc81d10b60004153821f04361a843e1421b84be207442d8001054e086c43587c28437207442d81cb0c020ad418782d705a2015447b866b10461f0c11c81cb0092207442d8001006a24ac4f5807f11da095c33d821a84bf207442d8001054e087c143831700aa23443e183ff0fe9058e11d85e500922744368874f0cf61b8c4b8816283db02244334175806a15ca06bc247071102660f68cac800323cc00088230f860a0c06b400180020264479825f02ea1f9c3e185650a9e0ad4128804910b6006416185fb102a138444e425f8f8615942a782cb11a105d63e185650a9e0a2c54585da81331f0c47981cb100623c428788b310f21e3c04c87e715661a1c3aa8a2102ea23dc12f885a8133000435e82bf014e026235ec28b0396200c478850f0472180442d86bd11da201c510875b0dae093c09c88d112f60ffc2cb89cf078a1e444c7853c90230a2c39b875d8d72321c3ae46bd91e2135c39b88d082cf11042644001902222bc11c8251100623cc00086870dde059c00e891711ee029c478854f104e1f9c52c86bb0b76321c3e1416790b6072c401881102ce23b42898239115e00043438755144220b44794167847222bc00086cd12e223cc0b387e70d7a20b647b85478a8e0b1a35ec23914b222bc0ad853b088213342a080490396189e2ef86268a8f0a243e1416791e608e445780010d0e1d543668971100e072c2ef80490c4e28842a085010a1e23c42a789a0800323cc0ad81cb009221e43c7824f12ae04e409e87e700021af440e885b050e201c0ca85df045a23c42878a210e9e25c43138aff0a8e059a40ec8f3003a029c3e1809985160262408c23910061b6c36789570fce204442d881d11e6007405388278d661f0a40ec67b0dd6200c408885b122e205e2a788f2902308e440186db0d9e255c3f38943102223cc07287c2902b158c25086389023072c2878a2111e6201e17b80a7190208d23a9c4410b4d157e35c8c870ea5153e540854f0abd03de29d84a912ce03da2afc01d11ed11e622085b9094e11e42e484cb0d4618c425d81330abd2016087805c8ffb128431b47f5822a2b72003c65f045a147400341b3848206ca04dc0490135072e0e588f2853f015414f47eb84d224aa3eac2a90d411f1e16c831e8f7b14844eb46df850a0c4401b863f811a09b2312c08d00a5072e46881cb003a274c30ac01d10b6152616587c289e30a1c01641cb91ea072c3e14235850e17520e5c8f707fe27ba0bac175057a0aec0e5875b178228441a682350785072e36b81cb070a23aa17acbcb04570a2c3e440db8c2a235c1438bcb11ca0bdc35c822b014e1f2416580db184108ae1438bcb0d72239417b85d71842307c06dca81089a16ac2ef807f11460cfc1f6822b12e207a4312854901b508ae38d89590f9204041ff80ae81b710b41f6844d145e0bd45ed86df01b604243ac8b3312fa2aa210bc22509e2043c10b41af845618fa07bc00f035e03da3dbc3af0aaa169a3d2c90b01ca1f223d0c0f10c7e0154435461587fe1f22001c0030c29060600181808147000c051422580060892350c0030d41073600181cc89e3000c27841478006051a3afc0030ebd098e001826281e3000c078479d8006296a176c00305d900de00180368f33000c5b046138006184a39fc00314591ce600187b6842f000c10b432b80060caa198c00306610d660018358865f000c197434f80060d3a2dac003102d0b6600182d88983000c39f445180062a62203c00314110b5600189f481bb000c4f8405d8006289a02ac00305a9014e001805c809705ac267402b880e235a013c45101ba11f2006c6650e41002e2ac82df0c79000e0058003001a1ce43d0805500a6012c01383ff134d009e01587a10516009a015c003001a002c383802b0e090b0626082c0800f16d4003447988f2001a3cbcaad000d16962d28006898b131400344c98992001a179c2f3000d0d9e1b3800685c70b8c00347959596001a0e8c1d1000d01e603c80068efb28f40034147828e001a3bdcc45000d1dde41a80068ee3) (ReplayFast.packedGroup 6 0x1fbc0018863003a244c2e2827f048e035c2b98171006a088445289e903fd00c6063800310c60074489827f0062091c04489290ae5031e0018863003a244c13f824502ea031a018c733006209fc019814f01961a74029403184fe00c2063c00f048a05a434b8572814309fc05081170222014c06386ac831705c435f827f0ae611442d1826d0f2e1892050c2ed014102e608b8adc80430ce40a98020812302e405b86a080cf062c0ef818b04fe019c0c5809104fe2614114418b919e070c47340dd822e02aa065c215064d02960198c2e814709fc122816902961ac41c981eb0e7e088c046826d05ca01440de401585b618fa001c003002a070c44c40178cb6175a00ac8a50007000c13180150112005c2db81fe802f09fc00a808d002e028c05280cb04c60ffc2a540cb806e19943af8269063d005e00b80a1137a03c200bc0150112000c00b803505b21f84628873301ba052c2cb8c3711b1028613f80b2802b1c7c078827f0156000c13f8187006a0b64136400384fe028406580ab0006028400a827f006a062c3e340cb800605b400a80ca80070054050800304fe20cc01b83090c7d032e0468269148e014a050c8230141005600a80cb02da03c413f86150c4a02ba065c27f0dbe065200ac27f002a0b6418880350fd6064a00ac27f002a0234052803703390056065816902da005413f838705da028c13182710b2a165c2df88a508061374055892b121600cc029873300fa02fc39e81fe85db100441a40cb84fe1b7c13680a50325005613f80150196064c05082670155032e00a827f019600da00ac0330b3200541eb8c50802b091c12280330e0a098c26e801484c7098c13f82ed006a1d0c309483587fa2362419c27f0326028401a87c6815b0f2c629804d00d602cc056895d0cde09ec04f482d822e0444029432f87660cba413c1c1055d080610482010cd5087610e828502de065218bc285045a0c5a411c21901e1207603f80b0891b184459d42fd85521efc3e4865f05fa123428e81349037151c08c831e902f1cdc3e748038cca00b23fec39b06751fd610f828702a2074c0ca84d10b9d0a7e1cc8224817b092c14f80bd00a51f9e02a831c8fbf01cc02947c380922a3a3ddc42d12ee25623c8c4390c3104ee2fc841302750a3601685c10519069e164823f034e28723c7c0e118dd118622d87248227044c23080008f0300dc18f476581721bea380c341094d1a6625088768cc7044c08d8052887f198459d42d3887e0b4a054c7010151039602783a48153199401687bf113202a427087e28153159407282b50cca08b45238699063e176c3318053015228543a6c36f074a1602398c5830c6615f2396c73f0b01198e20085db0732267c2fec01d10ad153621686d0844b0a9c1128319023601521c1c3830681146e398854c839b10cc21d865c825711042a880511456146c2fe84ff0e5a198c09581cc8b63151c08d81130b611cf60288ce283b715440ed47258ac61ff22e0c5c10ec918463088661126a007442b8a770e030a243df43618802175a15fc2bf06c106ce15f81b2823f0afc08f43c3857e0f0a081c2bf0205038615f80e08df70afc49142b3857e0aca1dfc2bf077d1bde15f891e89f30afc27c4329857e0ca21aac2bf06a91b2e15f88ea86470afc191458b857e162a1d5c2bf07551af615f888e84270afc10946ab857e2ce2162c2bf05890b3615f82cc8d430afc4c8467f857e19fa348c2bf0ded1a0615f87008ce30afc348466d857e1bea335c2bf0d0119a615f878082cb0afc0b246678736125a331c005001e055a330c61111b1197600e8af48c2317c42f98cd70b3a166c30884b68cb31b344b88b0a8c2318441e446558026336220ec44d163d106e20d841d0b4d194608c80ae8c9b170c22f8b4e8c8f25fc1ab46298872123c2b783c50b2e18da2f0c4390c3916c6029805d0aae16022d6c5e50bc10036327800c81b30d4406c421b825e086a050c285014114fe2d8853e89fb16b427e4615850a1fd20d7c115035d14662d7851884f316bc314400384f2000a097c657025d002e329800a8033197c00c447388e619b22a7c4730cd5100e2398402823b11cc08e444388e6110a21fc473087d12562398670874b11cc1d243a388e60e8a237c47308dd11b6239846c88e311cc2384001892a0002249c493000112462488000891f123c0004497892e000208bc1170001046e08d80008223044400041138226000222cc459000110ce2198000886310c40004119823200021f7c3ef00010fde1fb800089131224000448b891600021cec39d00010e861d08000890b1214000446188c20002231c4630001117622e800088b7116c000445f88be0002243c48700010e6e1cd8000886f10dc000443b887600022a4c6510001151e33480008933198c00043fd87fa000221cc43900011006200800087f7197400043f58c8e00021ccc66700010e2632a800087070fd4000437f87f600021bdc65900010c4e326800085a3198400040198c8a197400c42bf857e230a161c1510b9d0afe3dd82bf058614ec4bd88aa857f0b443ef82c307060dfc14182891036214c11c801d11960afc18988b7084a2ef445f8001041e0dec12781390b9e14042b5873d0dea1a921bdc2d10fbe1a1c37786a48627007446582d10fbe0b0c18984e5117d0c4e32585ba861f))) (q (q (ReplayFast.packedGroup 6 0x576332853b09960a8405440df8a760a242ea403b807633fa060c5df0a26182201dc62d06020bcc0b0828d122600744318185030605740ad802504a205fc188854701be212401d806f0a56089c15382250b060a3c1d081190fcd00ee42489130bbe007443181c102be030446c844108620ec44b984310bfe151c1a887390f6e0d0426780470aae15c42b78663092e124c1fe845d00761f7a060c5ff088208e412786d30d0e1b1c3aa81c50c12067c21087190b9e007c39c81a707421ff402a87b7054a0d0406084cf0aae014a0d3c5470b62160c249845d00b9057e42489130bbe101425685af1112140428385170cda127c11c824f0d9a1cbc2ff835108821c642e7826b003e1ce43db86ab11cd037e0c180df197e1d6a06fc28d12260b2411f83110602177c17981610b5e22240c2818302ba057c01283210cf61b8c5098331143a0a5406f860909de069a06fc9710bbe0074431854700de14ac113857b0a8218bc22385570cc611042b28405095a2224210849101be13cc2c683cf11ce0fbc4c340df81be177c2178326866319ec50986e3059208fc2b285df080a12b42d78889143a0a540d280df12721b4c36383270a2e07241b28608864f25c433686f90cfe127c31787170b1a0f3c22a432183061b3449c4311851a244c1808183061308e42a6430185e60d6c1468913003a218c488862d0cbe10fc46688d885e705840ad88d90c5a0b6612982d885b7143c5ac42d98e32335c38185510aaa0b1e1a084ce851b05840ad82d902ce18b416382f702c2158c0ad82d90882132c128817f051a0b6c18942ef829a01ba172c4e9114d0b6e16d82c6851b0a8414642c785b20b9417781610ac6056c22084cb0c9e0b1c14482a10f7d0bbe1b9829c8027004c004801106590b960b0815b05b2059c31642d985ca333416c42e582fe09440ad816105b21394273856311460bbc35d42d991fa058416c885d0c9e0b9446942ef85e60d02172c56302fe028c64542d991fa0b6416dc1850306279449b42d982c209440bf831319161aec1c185ba823f2f2408f42b389520cc208fc11f0bc61e3c35e42af85ee03cc610427f82a201ba138c58106de09ba0a4c2870f7e19944ca87c1089a1ee40a483d70b2a200c2d5822d0bbe188c26c87c5070209bc2c185810a0215044fb426f874a2324027806b02fb27cc0be426d847e0b2450e40bb8c2202ea134c3bd0a76110419c800d094e1e6427d87da84af110412b426789ea129a063c53b018d098e280850f0fea01ba123c07f18b504962a0812484871acc01682830b8104962208124845f089c0374229854e01ba110c42d171d086653d806e83ff10b40858b5e83df07bc31c41f3850a07fc07882df04320c620dccaa5037207cc2664215855a01ba106c37f0bad07fe18d832105c200da0f6c7910be217cc32e8a8283d7102c204847a821b112c5d14105820a043433841178aa6045c5a741df968e1a6c04241c3896a0f22038c071074906f62f88c4c832705bc0c941b3801e20aa0ccc5eb00f10606411818083170ebc1f783c482eb1524326416d8dae1bd4159880114aa0af41df4169894a09242d340ad815a125a0acc3fd090104962b184a6822f18e407e846c8137026c49c40dd8c22187206bc6110ea5032e4a1834d14220e145e0866c819317ec2a48814818f110425387210eda13d42e740b185421db2051c02d05420492044c2870bb501ce1bf85d280df1ffc3d6807310160ffc165806f17d901ce3d680890fa201cc40484e90ff5028629d80ec80e701cc40540898112202c05180a7003a1fe405082cb0ffd028e405828b12f61ffa050c66510d9022640587370ffd01ce3258665101e01be00e87f880db0ff43284043807a08fc0d940318a8e198c18f402180320df2007c7cb0fde003c485802102e201b2010c8a50fde0084007890b0062010c0ff406d8006218c00e891304fe253c2b9845118a209b4618808d0e7d010e13f806f02da01b4416804318a2099c01980aa808701bc0b6882d0006218c00e891304fe15cc0218035045e0e8434a873100e614a4023406f8146000c431801d1226171413f80d70b6e1ccc019819880db000c431801d1226171403383cd04fe01b42b98043009a00d41178269033a16dc0588403134a02ac064806f083612cc398406d80ce0f3413f85a318a2099c5208033080602c2021c00310c6007448985c504fe15cc1388035045e02242db819c8063242c0018863003a244c13f824304de01b42b98171045e229426c869511f9003e3f7800310c60074489827f0062003c12181ed04de16dc4dd8170801f00c43f7800f048e010a007c02110161fbc00188630062007448985c504fe15cc02680350142022413882b5001e23f415780dd04160074489810b06021bb44a1854311b224441d989a50bde1a145be400f801e0014256815881431fbc01880438b6e07e2018c7ef0062010a036cc510006218c00e891304fe07b4106826e80873144021800310c60074489827f0ae600d40cc40438006218c00e891318a215cc01a827f02d21ccc044806d015500c63f780330f461b12010c7ef018e045c399817511fa2364019800310c6028413f89eb029e032c018801d12260ce401080430ae6014c2d182ef0d5212520bac00310c6007448981750446088448584d7031505d613f80a4822f) (ReplayFast.packedGroup 6 0x8e41a586cd0cf6136425086e913ce133a08bc7bf0c96045c0de8166822f1efc2f780690b72192c2138116814716e413b80a282cf188c5e181c50129028e14885ef001616e432586230f7e086c63e834102ce128437486c10146133c0b782f082cf1ee426c87c480d301a4325862305e501a6325862308022fb2005c00b08961ee2005c19b089e09f4143830d08aa08d427086230c962fb42dc84c50942059c22883d90c6e002c0348178861b113c1438289061a01740b2864b098a12841f38340889f16e4527419b89ce08d20bec17d033508d62dc864b046a113a22ac44b0f89114632584a106dd113e3d5844b927e02a2217c1850fd910965ae851910410f5e428865b114d0dc602f87cc83ab01140ea43018d1e0fc42218371078d05362f883d680df053403741f583ea01ba0e0c30100dd06b60d6806e814b029403741b9838206e2041c08300dd0a7e14f806e883f1d24037440b8d3201ba077c0ef00dd03de07b806e88131e84037440783821952201c73b00dd0fa6395806e87af1ad403743d590ee01ba1e7c58500dd0efe255806e81eb03d403743bd87d201ba1afc35f00dd0eae564806e874f2704037439d8eee01ba1c9ccd100dd0e2e3a0806e8707298c0374381838226e2023c1c1008d06c60d8806e86f7070429e43798a4a01ba1b2c52300dd087e10f806e82af07040ab41d583aa01ba0ebc1d700dd0cc629b806e864314e403741d383a601ba158c1c105610c7628f806e85eb14c403742ad8a5e01ba155c53500dd073e0e7806e85330aac037414f829e01ba0aac15500dd088e111806e84570fdc24841859216036e06d822b030a1f242dc897b11ad06ae06d81850f9208ac48684d511ad036e1568c0f01da0bd44728399089a0bdc14c8bf901b61f2439b81ab0e9e228c384833f07da0f52156c0ed0f920ffc044429980061f22113c49106da0e9a0d5cc2117b6303a087c28500ae043c3ce4181835601ba074c1810fa9039e07480e68407005c3e641df8472077a0a6c1f5097a0a640a6832f078d07d62918537166904762c9811c837f056c267411d8f9604743e486110f8a0c9c11a84e50f55047608e806f0bea1ec413b87af0bde1f3c16486110b36197c3df87cb07ae1eac01c880d15660d04366813f099504762fa8a8d0be214e410187c906421eac10f811d14c61f2a08eca8d0a720ab42fa85f1002e183c1bc8ad7037e013c02b81f5023a0c72101c539055a197c113820310fd0c86308892e84ef1f2c1938b1704ed0c0615686b5098d09de3e5832706020c843d9801d0f9e09dc3e480a30f7d09de1908276864f190c32d87cf003a1eca180c7cb06022c5c3d9430186021f1419084db0f550c0600e83010f920c8426f87aa86431f2c140832110b21f3a190c7cb003a1ecc32d8b16862b0e7424b40178f960dec00b87b3003a0bce3df837f17d9005e61c82f3002e165c3df843907890bce1bd82f30f920a1c3d5831189be16ea179c3fb05aa1f3c00e87b305e60c4415487b10f960c8413e8287062a1ebc3d582c9187216ec24b838b07361f145468b3a86430b543e7801d0f661f2c61c89aa86230fec17986210a5a2a3418842d585e60b52188c5e10f7d0b561fd82d50a5a147404a845b0622123c61c87ca862314b428e809508b617bc31183fb0ade18dc05387ca85ab0fec2f782d486031f2c10d87be85e710e43df42d58f221efa0dec52d012904d62a4845f0c79037606e81bd02690b0e28085090f92144c03782230f9600742c1864b0f9d0afe216810b1866120c28885050e461c7436b89430b162f9415f42a7888e00743e784750c960a043d78333109217ec26c8724825f139c3d54065885a042c097405f8f6600743e787bf00ca1f2421283f10f720d0435b805f02cb13843d541518b0604ee295806e80bf00743e7842507e20d0435b87c10f720fac32580a70baa10b40858bc70f5e0ccc42485fb00be18ec223812f92f211f42c4871b0e1214fa032c7b90f6633d43d5812f041601bc0a8835f19a2025400e87cf06c60e5403283eb1866140426e82c280cb0ec43d9801d0f9e029c03287e107da1ebc3e0813b06660d0c424844114821ce42d3412f885a042c00e80a7060a1bb437987bf128625f430585430a0201bc16183430f720e5420f847f07d60fb422389630f8101963d9806502ca1f22032c7b3025e1d644be8064825f1ecc216860b0a121f142a1806f0a020d34085876b0f6a04bc15387ab02a22b1c3f0835f19ae1ebc3dc8405057a0eac35742a7841e0a9a0b2c01d0e6a1f3a097c01d0f9e24c4379897d00ca1cd43e44065883e1ee202fc5d1056a08e402f87b3050e0c1c16a87ab15861b6c367824f12ae04e4032806e80bf08e41f582b50f6a1efc097837f0f9a1ee41998931067e2124375844f080e19ec02f8164854f1abc3dc428d878212da112c20b0aed071621e862a81771b8421f8af3017503b605488d681bf0e64039403b80760a3406f80ed030a13a4454801d10a10616487801d0539060e480815d803a2172076c03b02ba037c0b0853b01da33ca0afc3090f99057606f88d701be058401d828d02fe13940ae88d30a76094406387bf0512321c2ec415d8bfa0a3446e40df80760a340c281830aca037c14e801d0f9e06a449b86870dde2fb42bb849881bf056c0b0803b0cca037c0ae84411265)) (q (ReplayFast.packedGroup 6 0x17f20ddc3fb00162ffc103822d0b0622941cd87a9116a001c0dd84d903de23f2103c00b0fde081c67f83fb001610fc33082e308721832103c3fb0016136c47e843f087223620f8c119157907be28e8353094609aa048c293052a068404841e988720ff40ec41e38bde0fec0f8820703c610ec1cd87510cce07bc0f441e3842e17bc103818303c61d1a0f7c55903de15fa10bc207086618aa103c1f10bde0fec0058bff08b618a446c41f1801620d416a41e9905a0b520f1c51d0bde060c0c5c00b11b1053e05980ab07b62f3207ac14f01e9062600e886281f31fbc050c00b085d022623081d0810307a428d402d851203ba015c02d07fe00ac04082891356022401683ff00560204144800b121a137435c4089805a0ffc0158081114e0a241ff89aa8103074400e808110c901e603a82a3053603e45b5402d80162b6401581d1003a002c21780791832215c14481d5005901e6005842f03a200740c5828907fe26ac01583ff0fe2022439b82af0057074400e800b0bbe01e41f583ff07f2100444c88d710ae29a41ca8289089a13743ae802b177101e60e8801d014206240f1885703a2007403c885d09ca00743eb84d70e6d01e60e8801d00f2062e3eb82170e6d01e60e8801d0bbe002c0bf818b1062137c29d86b908820a0c40980c7068201e41d781f0831705fc103800b09be14ec35c8283018e0d0410d84870315086e1d78677076e0cb41e380d302d1081e0e8801d0ef20c443eb41e381420e646334189803a002c46b886115020b2a050c1d1003a002c05081891282078c21788610f4a20a4144842d05922124077823902821b420f1c5bb0ef2074400e85db0512077e26f87d68353007410b41898142074400e8c6710ad02860e8801d001602846058189035220440eac4dd113106a600e896b18150626300800b08e60a2435c80a10fc6074400e84df181502860c480a1001607440d48829001610bc0a183088353002c300847305120f4a050c1890c02002c23984d701410626300800b08e60a245e58601001611cc0ea828903a2077c0d488fb0d72078c19c88a307da0cfc0c4824709f9078e35c800b114611341f681890a7e0ea41e3418983121c2a0d4c1d5051207442168bdb03a21d3c3ac897112fa06a4119812f113d077e00e8c1b0fca0a2426f86b883ab0a2400581d10bbe000c0c287370a8a135c21681d50a1e2f6c3a7897103522f2c21288e1109208a413141d58bbe180c39b800b030a1d3c4b881a909ba13b444d41d191ba0744489800b121e22a426e881683a3244c005840f121d072e365830482071bbc3aa8a55069a0f0c15e810281cb0a1c07241c589a207520dfc27d0419032e36780ca837b1c3442441bb85a21e420d4c5df0839060e1fa879082cf04ec2e741658566129a097c02d0d7214ec0058ca7025e031a0a4c5b906260d82097c26904ad047e2e08117888216e415086a30eda1724265877106c604cc2d240e5843e0a7a054c53b088200b400682670b9d022e072857c80730e6c234400b8aca002c045803903960a72034c2bd057608e437b8569042500e608f808b04fa1ebc01c8665015204bc08f828701160d040a4827d00d2002c40681d1088205943518141022d00e6045811f04fa1ebc054808b023e09f433280390f8a08e41a080a90292012433280690116002c2b281430f9e1f043dc8165089a04740e082fd12aa212427086cd0bd60b2433d89710c5e22bc2a081be82cb057c3e74149823e0a1c04587aa825f16f45cb406981161efc24c837f0b76047c2b2800b0f9e007414e828700d1047e0c1808b025e1eac2b2811f053a1384401412f811604bc0b28565023e0a7433280890292059a0c1c08b0f71059e1bf80ec82cb159408f829d01da022c3e68565023e0a7433285db02ca159408f829d0cca022c0b381830a4e1f120c1c29d023a18620b3c1650aca047c14e808b086a0f0417d8a4f0b2a12dc3e2416581161f343a5808b09b21ee2097c08b00161f3a08fc08b0016072a045c00b0aca059414e801d014e022c0d485d8811715940b2829d003a002c0dd83cd023e022c46e411f8aca059414e801d001604bc141882f0472012414587f311221e9c34386dd126e255c0ef8139027605842e7408b801604bc0b28565053a00740b385d1075e19dc32b891505161fcc141882f093222443d380a70dde1d5408f8117030619bc3878421011627440cd81e28377002c2b28165053a0074454828b050604bc0b380a7068206ec22084a70eda15b425c41bb801605942b2829d003a318a0cdc0d304961e340618d14830704ec5ef416783522fb20b2c56502c904be2b2812f003a0a740b2c665059603b2097c1650516002c053812e823f081c506847706aa047a0b2c00b0aca0594332829d0306007445484e70fe504fe09f86cc82cb05940dd80a902cb002c2b2829d003a1fcc0058565053a007445488dd07fe13842dd412f92f6237208bc2ef079d002e00585b90c9627ec00585b90c961acc44c87e3022e139c46941178c961f8c44c800b0b721384121400b80161efa051c141049e1a1c377889680d305943dc400b8f7201a4311864b18fa1f041f6856500160a7408580a30f9a1ed43b583710f8a0afc1c6812f054e0b0c3dd40a38b72192c31180a303c6107c3df821b0092045c24083f106821ee413b87af0f8a) (ReplayFast.packedGroup 6 0xf0a0dac06f00e604ce45384e90fe104c602f802f014e0a0c092c97b0369027636c891680df002c217809d036a002c217811f00be00bc053897b050620a411c80a3005e07440058185024a017c053897b050611e441483ff088201cc486811f06820ebc33b806f16821ce4099406f8882061403781f519ae156c2e581310999049602f802f014e04940b0c24307fe16ea092c00b013a10ba08fc02f014e0744189805f022f10042e940dd83ca1b0a02fc02f03a2017c1898bed06fe06d202fc0730f9a0bdc02f4073836a00bc0e886430bde029c005807301ba0aac0c183a70c322504359811f1092042c2108117173e0adc0b088c6822f042c35989410fa6191c11a40dd805e074405380730c86002c08b842f041603745e185d30a020ffc1f887b906820e5411286f10dfe049206ec02f03a203743218cd50f7a02541ff81d881bb00bc0e880a700e6002c08b842f0416190c210810b0aee1bcc4be80dd0d6608d44a0811e81bb00bc0e8864319aa037404a861709460a344f74235801610bc1ff86b30fba0d0c1ca8c6b08fe2ed43f2411782fe00bc0e88643014e002c2e983ff0f9209dc26f811680e7190c039422b914a002c45142198f3e002c3cd421788b607420c1c183086a00740e887cb03e6190c30c82ab0f8a078627187b88307060c04a8321087a186419387ca830707840c1884883e71f2c00587c883070de400e81d10306042c3e5800b014e190c3e482770c321ebc21083570de625f41ee87c118d61ee20f8c889001622120f0c299010602541bc8219003a074432187ca810710f4041417587ea0742099c3331091036614280f107e61e72060c145126e2524060408b84f60a144158ab30fdd00ee316803b02fe1d8c22084c90ac6128435b802506820ebc06c87a904a61cf45158ce902ea022c19c89c681b32d04446813304ca20fa012c35301b1008e01180250f861dca022c2b704a9006e0e9801b00890416528825503c204120e1c8d9036b1efc00e81d1036a267c2dc86b3038506ee35280cb0dd906d644c81b50fc6002c56241b5836a002c46b801d03a216e40a387bf0d66179c65883eb11320e5413f8c330a0213742e741b5803a07442dc81b5196206ec3f186b30f7d06d60da81c38fc606ee0058ad8824b15ac26e8124836b00740e885b90f7e179c1f5800b11ae143c6888898834f088c052414791a6236400588ad11ad05062a481d0825f164430240d388be0742063c02b127e234a058c0b10c4600ac47e40bd845a151c0f840b183a207cc32788fc80e301c42bc409987620ff421883c4807700ec46c802b00761efa04bc1b5017901362ef807c8077085c01d809d0c5a14ec02680df01270dcc430404d807618b401587c903a2076c058803b013a18b429d84410bbe180410b817f09d21dfc4348851025e09f440c80c704720d041d7807d009a0c0203ec14105b501361d7804d109217fc2d387390672055425d404d970e058a01dc1d103b602c410b817f0aca002c2d48763088200ec2e78719012601342a88cd7076201f412f81390a9901f60ed800b0ec600ec0bf82170aca16a40e880b10126173c09c86bf061220aa026c0930e320cdc2e7804d0aaa1afc1a0808b099d013638c83370672173c22084a7099a0d04094808b075e0cac0ab8799012e08bc3db857d01a60e94026868d012e0ebc03e40938e320ce42e784410a8e00c42bd8099045e0d040ab855502521332018c5470e320ce42e784410aae15443318cd7076210c40d383a10aea014c22e849107fa0fbc1a080310d7e1e640a3809300fb106c03e403180161db41478593037600c204cc57b099e129c35f8098811702640458cac807f04c427f403b83b6002c28087630162074401d86bf007e04e44158a35126d00fe005882b027607442ef8141126e1a1c3aa821a8077076c0058253076204ec3b1844103a202c401d85a70bfe105442481c30276177c0a0823b16ae086a01dc1db0162074411b814100760ec401f83c8807708dc0ed81d106721e6439c882b0092212401d82c91566213c12a41db9916002c67f40b183b6027405882e5121902760bf84e1013a228a058c1db042e110405885cf0a4208d4274890b184208aa11ac8a507ae08ae29d82a10e4102c622081db042e05fc11584e9114a21441eb80b0845716a44858c21016314ec58b80b083b7085c2b2800b0b521d8c488865f02b21b8429380bb066e154403881da843725842e74217803a07420f4c7910a6614840f4409b8472026a0f7c2870f0104d64318001121618042568c9f04721e7c44480c90eb6040c334868717cd03263cf888902d900060f1800b031207440f78217019205d41fb845f0f520e6c000848f105a0ddc2ac857f098204d2064c00b019220ac007800b1999032600588a509b207bc005821b0f5206240e881e30942032411586cd0cf622bc0ad82c68457002c4a5834b0fde0bd420540c9801606240e88863056a0adc06488488437002c0c481d10aa6086c115846b0e0108ae00580ea8437002c0c481d101d6158a10bc00b0f95081e21888d883df002c46c81ed07fa1f2a0f6c4311369078e00585650a8e062463f41cd88b208aa0ddc45d12c9056600588d90376056400b41bb83c607440dd83fb03da19740e6852d0bfa1e442ce83c507fa005a0f6c1e303a20fec1a9851d03da)))) (q (q (ReplayFast.packedGroup 6 0x14015800f0163244409a882a815b0a0c1ea400180021fbc00082b3014e045c3d5406786f22c82000c005000218d2032c2b318fd0006037800509ca0ff4032800117da242a032c2b309ca31fa02cc243051a0302002c8fd018e001447e40338dde1d542bb89310412084a002c0ad039601cc44f839510ba1f14085820711fe10b443e8793000a209403383cd07da0d0461986af00b214342818211040a112403240058f8a072c145807302fe02b410388ff10fa1e4c08186870dba234c49b83ff000a00cc0f18672806708e40e580490242048c389825900662072056c0ad03960a7400e820e815b1f14103829f041e234c0ae80ad130203441168285016202e61fe80b881a302b413b820e815b1f1441281cb040e23fc107815d0472012443e8793016208a442182c902c602b42a388fb01a208ea056c825040e23fc10781cb0f2621f40ae80b10452210c0b1842111a60ff417b89a3050a087c18f8497092202b41cd809f81fa027c19e83ca853f083c0ae80c7818e1f1214ec85d00061f12107c8fd03960acc05387c5150a234a0e5c1db0fd1032e107810301961a1c376838514aa072a13bc8250472081c47f87e9009a23ec00588fc84830aec0538287041908ee2ef85ad052a1b943b085670c4d081e103885d003a1f1447e825511a608c61ff8bec815b046446983fd0159081e46988fd01b61f1202ec05d07a107f608d8b9483c7002c47d820b11fe2b842a141d790ba16cc428401b8036075a0e4c291046e0b0a0d6c249050602dc008806280530e3c01441a18df61d942f6829483170a0c16141798462099418f4165894e13d40064063850609941614005800a018a0a7c06b0af612242be4125817a02e640d82b101720152069c2b1008e01541d081ae8183034c11f82d480d703040058125035623f41bb87a909ea13dc0f188a509b2139c03587ee818305640058911024a06ac47e81ad0842229406084e70365049600582068223092416140bf83fa0b740be8035016f0a8414f8052813f001401980b301560fdc04f40898222122c396406b84920b54161848501fa1cb2004c141002202241248008802309242cd82470486002600984a6800f004432f80070506092411282d50012104430e40098cbe001c1418249044a0b0c150805d053e014c035800902b2001c124865f044a0a0c16182a105260a4402e829f00a601ac00882d31742186c28e8ade80d714b41cf857e8023001c124865f044a0a0c161830b060e0854150805d053e014c05d829105260b542bd836f0b0214740358adf08320a6c1a084cf008205e41c0819d000a007c0a78a430f7d0026004801300220592021c011017e0ee2020c4a9159d00a628a842b00820cd41b440078cbe02ec0c581590016159402488890f3e23f445280210552085442481450476076c3f781b3000e23340148277024a17cc30c850112aa101416485eb0d9a1b4c37189710d8e09b414a8043048206940d080b5016e07241918745088e18bc5a8839108560da2092c00b000e233432f81250f521bf41b583c88053002c00388cd0cbe120409287a90dfa18641b5802884ef16741d883bb024a18620efc66f11cd02ee0ac86110176149c17181de84d3197c246413f854e0a8c0298269046a0ad4005882b114a09dc5d981250a4e0ab447e84d904920b5414d8341099e04fc1a5427780162294141828d09b223f424688cd00dd099e049886283bf154403841a98a76099c38c409380de06a400587b30e6e024c3eb41bb854e09a40bc41a98f66161c14e81bb0352179a0ddc1df05390166005805902e206ec172827709a50b8624082e081f70f9407d82e085cf188c2a742e58c4611ca170c62308dd0b7e311847085bb188c20b42d78c4615820e8c64103a10b5631b81d0859718ec0e842c38c72074215fc63d03a10af623181d085770e240e842b386260742157c55b03a10aae23381d0854f0ba40e842a385d60742150c2e103a10a7e16f81d0853711940e842998aba0742149c2d703a10a4616e81d0851f15640e8428d8aa60742141c4a103a109de31981d084d30b9c0e842658ca60742131c63103a1097e32281d084af19240e842558c860742129c64f03a109262b181d0848f17e40e842438bee074211fc5c303a108de2e281d0846b17ec0e842258bde0742032c3ed00c907d610f840883370ecc0cd40f7849203da006c5cd0019011611f804483d318440f441a98352029a05dc00b017507962ff893c8043002c01041d9868a0a820ddc6bf06cd05461118150836b002c1be405f80062b6a015c05f005506b600584448357002c1294161827606b20a4c53b02c1005613d801482671354015413183863062092c00b17fd03b6076806e823f002c0d540db927e00aa039c00b01b501be0e1885680bf0a2c0a4402f805e029c02f806f05160492037c06f00e604cc02f81b507f204c40378073023e00bc05381d1037607643e983331092070c2fd83af0cee05a438383010496030c53e41d9823e01bc1ca842d00be0fe4039802f014e0bdc35286ed0de6250c4be81c313a2181c11083af1092177418084470cee05a41da83b7065906d6098806f023e06d40f281d903771dfc43481bb0fb907963f288750f1606ea0ecc42d02160fb463586af0e361c8c38e820f040a19ec38486f512861dbc3e987d90b1e) (q (ReplayFast.packedGroup 6 0x17d404181170f96018c1d183cd011a290c1de87a9036201e4495801a811b0004015802704520dd419e80f503e900de11c8005000200ac00e80270c02177c2168bdb0e9e1d6c3ac867b0dc625c436b897d1296045c04680a70f961fbc01b8849059209b4585851904f22d8c473844707e616d403f80dd024e097201bc0010056009c10f801d045203bc1f482e7114a00dc473805b87da016a01bc027034e0cbc00080370055029e000802b022e007406d80a10f7208cc5e587c0813f0ebc01b406985ee01a43ee84f11149017e2df827d0016017a04dc29513862c2a02fc17100be329c26584cf08d60b5a046c79f0f0e036c3b5403d903e20ac06d87ae8047030446d401d803a1efc00e88d9038600f4133401d83b60004011808d003a1f5a046c023011a036c3f7408d80461eaa015c01d04cd008e0468565004600ac4c04023800200741018267013e009c0468001000a079c3a7875b0dae008c07287ca804719ec01189710dc6000402480271092096c04d87ae813f003c2df8399037d023607c80a100020624013842f044602842a380ad07fa04641428003063e0344115808d014e031c1fe809f0921029e18e80a6815b02843e540a78aa20f52040c41301f60f7a039c00511b222b4050406987ae2292013c069000a0004013801d04ce01cc06d81e080e70014456802680d307e401340638002007413388e716c600da030ca01132e08ca02ec1f705ad00a60fd82d6804f000400e8029004d015e06485a8805301742d4402783b607cc0838057000206cc11c88d9003a16a448580f9045a18041428061000200742d48285000a177c46c8513028a012410c81f117b610b43a787550eae1d644b8872712fa08ac0148063025e12c41a38349176e009c0f58483089a040408488e7075a19ac1f981dd0f39018e4b88001000a126c24e83290d2619e4040810c80c302e405e4057800200742d4805700bb03b406d81f280af01a4000801d0b52242c0028111000d00f61cc840118cd008648588d90cbe06d200bc247016100060ed8000802b005403980570392018c15f4001802e045c00087cb04a6029c2ea4001802e00f40008021002e001403081f88043045c050842f01f2003c132822f00420454078828f0e990086132822f00ba0c7c05b8035004206740e780ac822f044c3d582870f95035605b831a81832444059c0db0f9901a6488800b121900de1f9826113c2043c0598037032603c201ec1db0079018e2cf8247070e11b201ec03d0fde045c3d5403d8182005c01e825309e100f6034803c80c3036c456403d800a03041248017000224440d9803d109208d41498063130100f611c842d0a261e7c44481450bca18243a7875b0eae1b8c34586c900c2068c0d28679114a00a40d08765058a042401e80d4822f045c00b40698182005c12b8069023613c43d5411b8f9601a600b80690fde045e06d87e280d3030400b8007049201a44c04113850a0a243f740cf89ae028202ec05d0632201418d40c981b603b2060c0c109ae0012060c1110009023626c800480bb0a8402e80b680e70a3c00ac27b052208dc0788179002a014a00bc01703ad01860e380cf052d0086507817c802f001400b81e103e5005e030801700020014010807300de082c28584d703fe1cdc488407382fe01cc0f88219122203040d94021828a042c0bf806f019206cc49b86870dde29ac0378225030a01b40108827022204fc046411189b208aa082c15b04b903061a582390d0e130c37787550852108c5fb84f880c3005c03080c1030a0ab412f82230c02047c112806f0c322334146857a81e7092423582af099903061338061044a03040c1806e8183001426b80c081930a2c09940c180c2005c12481f900d30a2c187406180c224443e6801700e601bc079873680c3075c00b8001000a0304039817f03e208640d98239009201a42828511095e093c36686d50d0e19ec34486ef0eaa2de45ec86810d221af435380c905fe0adc1098061085a17a2034c22b085a01cc0bf81b30472182c5ab807302fe06cc10c81f10c161d6c3ac86f50d1625f45bc810b03fe24c40348be518820e5c030871507da088406a840d08ad032617c81048183001427187b9000a135c0eb8017000214240bf842d0c161d6c0378737019206ca00bc1db0fde005c12a87ab046201ba033c0830c362e84033408d8492062a036c25504be242a00bc1db04ce00043f887ab0ede1f6403780050fde002c05380a10f1210b4305875b02da0c943e9400180da000406082bb002e046401588d907fa10e424882bd011a048405b41038532044203acc8315bd01b608180c102fe000408b8807001e0aec3e5828502320c7c046821f045a044c08c82bb06360afc15882350596166412482c1054a01d403688d882270a1408c831f045a291c1fb82270225045e15e80c100020aec08b81038002030405b810302360bb4090c28515b9045e046811902071f2c12087be811b00dc0f7831f050a1f2a00ac08d002a05ec1228c5681fb092412182af0585034621b86668183030461a40c788621ea2060c0c10002029c06f40c191b21f8c0058c8d11ad02c612187a8800302c400b80b1000200ac0ac898081630304037800101621f2c3d782b3014e0a0410640b184a203040378005016207cc159837f09ae16ea060c00102fe) (ReplayFast.packedGroup 6 0x22c0318079053201d408f80f101b20cbc1a080eb02b6061c055807f00ee021c12e85a700a60ad41318a4680c7004c08084a7099a0d040b780d8800b00c441582390036016401f87ef0146218c00288a48023092400981010506009425384cd00220d041f983af0f6e01040dc824d076e0f1c14d811515be018c27f403f846a0924080808d007e01e41578075065e169c39c824b015a0d3c1bd805080b308d412481010506129c266803f00b20ec408e809503760f640e8403f8202129c046877b00fa0d02018c01b0f3e2224488882b006201ac3f78009121601a400983fd057604640418135007d01a60658862806320ac488801b00622124034833310c501a603480ae8063006c1248031015f00ec3f7403f807e008a04ac3b103ca0474058835880d701ac0094031820202340a1812707d200c40f2832a8107085c218849080fb06dc3db407b8202132c5a984a680d309240098101050a02340a1821f006206740ca83b1048e00d40b7816b0b4e02dc02980f106b201ec03b82ab01fd0166080802500b1006e00d801f8076003a00dc8890035004e3e5801d0026046c3e5853b02021e0c00f865b0ba607643b686a3099602cc02040138f9614ec005801d0026094c2ea8cf3022d004e3e5801d003e1ebc11c87cd03e6177c05d8501015e1eac03e80b900d2020c42480950bfe004a05dc7cb004604e429d801d01be007c3e683090f5d007e29d800b020209f458b8ca70bb2094c05484a7001a02ec1ad84f502aa033400f8799019d02be29d810109e20a1c65381650bb1004e06480af0a76040411480f70d460cb40f280128193017c0a280e4817314ec080892103321d3a057c143050e329c0544093880e039202cc111080e0452026c101011a0ec419780a101e900760178092801304040128283028200740048059068100163f78005136100fe0a2812f02860924080876d065a037402880ad04860abc01f80f2803700ac48887cb003620ac057804c80f30404011807909ea019c1bd406b828601aa026c11907fa242c11c8049020202e4287804d02ba28843f781390e9e008c33d807900ce0dec0c684f5020e0b1a05cc3fd047201ac09c812f0da2108405c40af803620ac3e5814905ce242c08088a5015e143c5108759004625f403c806706f60d6c21684430466077a057c79f085a058c42480ef0076044a035c101013200c603c80c90159006e3e5882b015e04041fe81190a8e01ac00d8123024a0d043b685970162055c094812b099e10c4018856f092d049603583fd02020ebc0588157025a04a43db812b082a0732091c3fd05ee26a411681248037048c00d406b87fa0404011811500d602e424b8491039a0e842b7845d0682014c0b984ce815f177c057814982720c22057c14902a21d6c36b8ab301161fbc1168123020202340128021022a01e40ca819d043a0ec40b5803501e20cac02980870f0a010c057859f07822bec158831682bb177c16d411d8bfe047205dc6bf0202132c253817709f60b5a000c0bb000105560d4800082a709a4000415184360002012c025000105360f48000806300c4000414b8eea000201dc03b000100be01780008293059c00041478336000201cc039000102a60548000828b0554000414384fe000209fc1ab000104ee1ce8000826b0ae4000413382c20002098c393000104be177800082570b64000412788060002091c38b000104860a48000823f16dc000411d82d2000206bc0d70001046e3088000822b1cf4000411182560002086c695000104262af8000820f1e5400041018882000207dc719000103d62e3800081db0b8c00040eb8e520002072c771000103761df800081a3054400040cf9a2a0002066c453000103261af8000818f0eac00040c184d6000205cc273000102ce4c68000816319dc00040ad99ae0002053cbdf000102866008000813f1234000408d94820002041c365000101e625d800080eb052c000407382a60002034c3310001019e19b800080c712d4000405f86720002028c4b70001013e25c8000807b12fc0004037894a0002016c13b0001009e29380008047173c000402180a2000200ec0010492110401282830efa002200dc0010a8e04ec11780310af500160008441004a09241418265035a004426684a705aa013c656834105361cf2000c00510e20004015888901b61ed2002c1470036076c002800f0142135c000802b001e036c02f87aa8037006c40f87bf11b20004013801d00e600140a18309026200ac65d802d119e06f432c884880370004015803d0036000401580270042036c011803700020074002814302bd00de32d82151742053404a80010056009c190843d0705008e067800480430014075801b800200ac01e8001009200ac01380370036036c29d80210cb608545d0814d0046047403a4023804e0004015865b01b617d40e04021800202cc015401b803601240138001005600dc4888215191a008200dc001009200dc015801b0a76045c18780228037000400d8849059217ac0248037047200ac00e80270fde244410a8021022e1f2c03188e7089a2c2c3b487670dce25f414a806900c20fb406687f680c7000404f802a8037000402480370056006c06d87cd0a76000401580270452196c2fa878300cd006e000802b004e08a40248037003a1fbc488821f000e))) (q (q (ReplayFast.packedGroup 5 0x43d180010f960a140c2822d000a24444158bdb0e9e25c400482b1109200b40a181310a3209bc07140099056229448888890f3e06141168285045200045ed875912fa1d3c33d82390b560c2409c813d032a19f433a815b0d3e22bc04282cd07da11344e4400580021f2c1428185045a04342d583431222229441585df17b610b411c874f0eb219ec371897112fa016c4738b6307e6001442482c904da09e414a819f088e02d41ef83e10e2229f42ca807f023e1ccc0828136800b00041f98285030a08b4002810d068619bc04085950b320094023826f088606bc02a8ac0800b0004016814303a613440ca400180120074004853b00020404008827d162e176400680048023000400887be801b321c253800d06a613d40604011801214ec000810102420a242ec8109190e0034054835302aa01cc19d400980022362003c2850a8e08b401c80bd1036043406940058f7e0006009800101b60072000c01f000a004c00083fd0036004c002800107fa00c40c4400180220004057800501420924004811b0202013401180fb01ae047c056824b055e014427f400180220924002811b002604041d88041068200fc0088249000a0ec406b8013086a052c39c8849020201041a08001121601244158009000e03ac431815b056e02740224011905600a4057800503120284000890b04722294444879f0012008c07d811f015a006427588e7002211341f688490bd60b2458580610ed21d9c21586e712fa2724048402990560164057834106b60624002800100861664075802900c5010e080808d06820d6c00280010472004c021816b00ea012c02e81368087239c1ad83510e66010c16f8745016a030c42485eb0592026a02cc005086a19bc009401b82ea006a01fc101007d014608080f5037101061d783f3086a0a6c04a895d0e8a0f8c04780c4807f132c020807a800f001412b8249000e002408d801302020234074834101da132c02384a7074607ec0d782af016e014c56f82ab059500c6168801b83da053200cc01307e615541db810f05c10046080808d0552046c00980f50c3e014421a83c1065602b430a824b012d000600c80008013001409d80ae800b007c00d8031000a0044004803f1222099c415835d121500fe00d8005002200c4057801302320aec14282b103fa0352008c0050062006c02c803f0022099c3cf8889122220ac48580cb0fdd004602c803f0202004c12483fd012a08d415d8119052603f41658103015a0af40498053086e0c52002c0310036244441580051092004448582cf0e9e1d6c33d86d700d2295c431406982022acc3f7808d0026012411c801b0492) (ReplayFast.packedGroup 4 0x2641fe8021001a0452004c00f000a000c0078009122200ac485806d0016009c466843d0021003e001801c80130024002c0051149002601d8001000e000c300800907d600ac1a188a507da239c5b1866f078e08fc03383b50885002621780190012042c3cf8889036608e401986870dba093c09c813d047a00843418013080a03840ff87bb01ce0802004c001000e006400a842f005a042c07c800f0366088c09980c702860ccc004806700be008402788490e66005c00985a30f0a030c0a3807f06060ad4152818109a2014c01a81968033000c4314015800600aa008c28d00e1002e12f809e800f001c01787ca800f1ecc001c0010006001c06d82f703aa015a003c0010006002c13a400589ba0002001c001114a137400080050f9622944858003000e1682001c0011216229400185a0801b02b44d94003800208bc016854701a2000c1428143014a00e41d081c50329001e0ac8006800b00043d18001000a229448587cb002200342d04013827e02b401e401180020a4413d800304ca0052006c00104ca0a14116800d04e20a3c078400d80020994142822d063e09c414680be800b001445e8000801300dc097804e800b00140bf800e800b000400287cb117a000414287a30002061432f802702a608b42c1836d04dd001600088bd11b2)) (q (ReplayFast.packedGroup 1 0xc0374001801e0014000800f114a1684001800700120264007890b027e00ac03283fd0016029c08f80ad12ba0a340a78089031e0642005c0070012) (ReplayFast.packedGroup 0 0x2))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2472822 : (runProg 6 (evenMask 217) (s2472822,get4 s2472822 0) p2472822).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1.H1 := by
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
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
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
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z659 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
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
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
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
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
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
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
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
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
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
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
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
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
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
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1931 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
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
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2442 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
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
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2772 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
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
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2919 := (m.upC 56 0 [58, 60] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3024 := (m.lowC 58 0 [59, 62, 50, 42, 26] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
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
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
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
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3853 := (m.bitC 58 2 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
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
  have Z3896 := (m.pairC 2 1 11 0 (by decide))
  have Z3899 := (m.pairC 2 0 19 0 (by decide))
  have Z3900 := (m.pairC 2 1 19 0 (by decide))
  have Z3905 := (m.pairC 2 0 26 0 (by decide))
  have Z3906 := (m.pairC 2 1 26 0 (by decide))
  have Z3907 := (m.pairC 2 0 28 0 (by decide))
  have Z3908 := (m.pairC 2 1 28 0 (by decide))
  have Z3910 := (m.pairC 2 1 31 0 (by decide))
  have Z3914 := (m.pairC 2 1 32 1 (by decide))
  have Z3915 := (m.pairC 2 0 35 0 (by decide))
  have Z3916 := (m.pairC 2 1 35 0 (by decide))
  have Z3918 := (m.pairC 2 0 38 1 (by decide))
  have Z3920 := (m.pairC 2 1 38 1 (by decide))
  have Z3921 := (m.pairC 2 0 41 0 (by decide))
  have Z3922 := (m.pairC 2 1 41 0 (by decide))
  have Z3923 := (m.pairC 2 0 42 0 (by decide))
  have Z3924 := (m.pairC 2 1 42 0 (by decide))
  have Z3925 := (m.pairC 2 0 47 0 (by decide))
  have Z3926 := (m.pairC 2 1 47 0 (by decide))
  have Z3927 := (m.pairC 2 0 49 0 (by decide))
  have Z3928 := (m.pairC 2 1 49 0 (by decide))
  have Z3929 := (m.pairC 2 0 50 0 (by decide))
  have Z3930 := (m.pairC 2 1 50 0 (by decide))
  have Z3931 := (m.pairC 2 0 55 0 (by decide))
  have Z3932 := (m.pairC 2 1 55 0 (by decide))
  have Z3933 := (m.pairC 2 0 59 0 (by decide))
  have Z3934 := (m.pairC 2 1 59 0 (by decide))
  have Z3935 := (m.pairC 2 0 61 0 (by decide))
  have Z3936 := (m.pairC 2 1 61 0 (by decide))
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
  have Z3996 := (m.pairC 19 0 59 0 (by decide))
  have Z3997 := (m.pairC 19 0 61 0 (by decide))
  have Z3998 := (m.pairC 19 0 62 0 (by decide))
  have Z4000 := (m.pairC 21 0 26 0 (by decide))
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
  have Z4002 := (m.pairC 21 0 31 0 (by decide))
  have Z4005 := (m.pairC 21 0 35 0 (by decide))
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
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 59 0 (by decide))
  have Z4048 := (m.pairC 26 0 61 0 (by decide))
  have Z4049 := (m.pairC 26 0 62 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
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
  have Z4062 := (m.pairC 28 0 59 0 (by decide))
  have Z4063 := (m.pairC 28 0 61 0 (by decide))
  have Z4064 := (m.pairC 28 0 62 0 (by decide))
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
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4082 := (m.pairC 32 0 38 1 (by decide))
  have Z4084 := (m.pairC 32 1 38 1 (by decide))
  have Z4085 := (m.pairC 32 0 41 0 (by decide))
  have Z4086 := (m.pairC 32 1 41 0 (by decide))
  have Z4087 := (m.pairC 32 0 42 0 (by decide))
  have Z4088 := (m.pairC 32 1 42 0 (by decide))
  have Z4089 := (m.pairC 32 0 47 0 (by decide))
  have Z4090 := (m.pairC 32 1 47 0 (by decide))
  have Z4091 := (m.pairC 32 0 49 0 (by decide))
  have Z4092 := (m.pairC 32 1 49 0 (by decide))
  have Z4093 := (m.pairC 32 0 50 0 (by decide))
  have Z4094 := (m.pairC 32 1 50 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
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
  intro h10 h14 h26 h28 h30 h52 h58 h60 h64 h100 h122
  have u10 := posOk (f:=f) (i:=10) ((cell (p:=z) (x:=9) (s:=0) (by decide) (by decide)).mpr h10)
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u74 := (R u10 Z440 10)
  have u9 := (R u26 (R u14 (R u10 Z446 10) 14) 26)
  have u12 := (R u26 (R u14 (R u10 Z452 10) 14) 26)
  have u2 := (R u26 (R u14 (R u10 Z457 10) 14) 26)
  have u42 := (R u26 (R u14 (R u10 Z459 10) 14) 26)
  have u78 := (R u14 Z652 14)
  have u90 := (R u26 Z1288 26)
  have u37 := Z1871
  have u101 := Z1872
  have u116 := (R u52 Z2647 52)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2472822 := ⟨⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u5 5) u9 9),Z4009,(R (R (R (R u1 Z18 1) u2 2) u5 5) u9 9),(R (R (R (R u1 Z18 1) u2 2) u5 5) u9 9)⟩,Z1184,Z2268,Z3158⟩,⟨⟨Z512,Z4093,Z512,Z512⟩,Z1429,(R Z2460 u64 64),Z3325⟩,⟨⟨Z758,Z4157,Z758,Z758⟩,(R (R Z1630 u30 30) u64 64),Z2753,Z3670⟩,⟨Z971,(R u37 (R u7 Z1973 7) 37),(R Z2910 u116 116),(R Z3916 u100 100)⟩⟩,⟨⟨⟨(R Z87 u74 74),Z4042,(R Z87 u74 74),(R Z87 u74 74)⟩,Z1220,Z2329,(R Z3210 u122 122)⟩,⟨⟨Z577,(R Z4109 u100 100),Z577,Z577⟩,Z1497,(R u121 Z2516 121),Z3443⟩,⟨Z811,Z1658,Z2784,Z3763⟩,⟨Z1025,Z2057,(R u121 Z2942 121),(R Z3934 u60 60)⟩⟩,⟨⟨⟨(R u14 Z267 14),Z4058,(R u14 Z267 14),(R u14 Z267 14)⟩,(R u57 Z1253 57),(R Z2378 u78 78),Z3263⟩,⟨⟨Z641,Z4125,Z641,Z641⟩,Z1562,Z2594,Z3521⟩,⟨(R u26 Z875 26),(R Z1813 u100 100),Z2806,Z3837⟩,⟨Z1076,Z2154,(R u121 Z3036 121),(R Z3952 u12 12)⟩⟩,⟨⟨⟨(R u7 Z337 7),Z4075,(R u7 Z337 7),(R u7 Z337 7)⟩,Z1373,Z2415,Z3306⟩,⟨⟨(R u7 Z719 7),Z4141,(R u7 Z719 7),(R u7 Z719 7)⟩,Z1589,(R u52 Z2657 52),Z3579⟩,⟨Z926,(R u37 Z1908 37),Z2856,Z3882⟩,⟨(R u7 Z1135 7),Z2218,(R u57 Z3110 57),Z3989⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4013,(R u65 Z23 65),(R u65 Z23 65)⟩,Z1196,(R u37 Z2281 37),(R (R Z3183 u30 30) u58 58)⟩,⟨⟨Z522,(R Z4097 u60 60),Z522,Z522⟩,Z1439,Z2475,Z3337⟩,⟨⟨(R u14 Z773 14),Z4161,(R u14 Z773 14),(R u14 Z773 14)⟩,Z1634,Z2764,Z3716⟩,⟨Z1001,(R u101 (R u71 Z1999 71) 101),(R u57 Z2924 57),(R Z3922 u42 42)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4046,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,Z1224,Z2343,(R Z3234 u64 64)⟩,⟨⟨Z590,(R Z4113 u100 100),Z590,Z590⟩,Z1530,(R u121 Z2529 121),Z3452⟩,⟨(R u65 Z840 65),(R u37 (R u1 Z1678 1) 37),Z2791,Z3780⟩,⟨(R Z1049 u5 5),Z2064,Z2999,Z3938⟩⟩,⟨⟨⟨(R u7 (R Z317 u5 5) 7),(R Z4062 u60 60),(R u7 (R Z317 u5 5) 7),(R u7 (R Z317 u5 5) 7)⟩,(R u121 Z1279 121),Z2383,Z3294⟩,⟨⟨(R (R Z649 u69 69) u78 78),Z4129,(R (R Z649 u69 69) u78 78),(R (R Z649 u69 69) u78 78)⟩,Z1566,Z2639,Z3534⟩,⟨Z891,(R u52 Z1832 52),Z2817,Z3861⟩,⟨(R Z1102 u30 30),(R (R Z2168 u74 74) u122 122),(R u121 Z3040 121),(R Z3956 u12 12)⟩⟩,⟨⟨⟨(R u71 Z366 71),(R Z4079 u100 100),(R u71 Z366 71),(R u71 Z366 71)⟩,Z1384,Z2427,Z3310⟩,⟨⟨(R u7 Z725 7),Z4145,(R u7 Z725 7),(R u7 Z725 7)⟩,Z1594,(R u52 Z2666 52),Z3613⟩,⟨Z945,Z1931,(R u52 Z2866 52),Z3886⟩,⟨(R u7 Z1149 7),Z2222,(R u57 Z3117 57),Z3993⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4034,(R u65 Z32 65),(R u65 Z32 65)⟩,Z1202,(R u101 Z2304 101),Z3192⟩,⟨⟨Z529,Z4101,Z529,Z529⟩,Z1447,Z2484,Z3384⟩,⟨⟨Z791,(R Z4165 u60 60),Z791,Z791⟩,Z1641,Z2770,Z3724⟩,⟨Z1008,Z2025,(R (R u57 Z2929 57) u58 58),Z3926⟩⟩,⟨⟨⟨Z179,Z4050,Z179,Z179⟩,Z1228,Z2356,Z3239⟩,⟨⟨(R Z596 u74 74),Z4117,(R Z596 u74 74),(R Z596 u74 74)⟩,(R (R Z1551 u78 78) u90 90),(R Z2566 u58 58),Z3488⟩,⟨(R u65 Z849 65),(R u101 (R u65 Z1704 65) 101),Z2795,Z3821⟩,⟨Z1058,(R u121 Z2096 121),(R u57 Z3013 57),(R Z3944 u12 12)⟩⟩,⟨⟨⟨(R u71 Z322 71),(R Z4067 u100 100),(R u71 Z322 71),(R u71 Z322 71)⟩,Z1341,Z2392,Z3298⟩,⟨⟨(R u14 (R u10 Z659 10) 14),(R Z4133 u42 42),(R u14 (R u10 Z659 10) 14),(R u14 (R u10 Z659 10) 14)⟩,Z1580,(R Z2644 u116 116),Z3566⟩,⟨Z903,(R u101 Z1891 101),Z2833,Z3874⟩,⟨Z1123,Z2191,Z3097,Z3980⟩⟩,⟨⟨⟨(R u71 Z370 71),(R Z4085 u42 42),(R u71 Z370 71),(R u71 Z370 71)⟩,Z1390,Z2433,Z3316⟩,⟨⟨(R u71 Z739 71),Z4149,(R u71 Z739 71),(R u71 Z739 71)⟩,Z1600,(R u37 Z2716 37),Z3617⟩,⟨Z952,(R u101 Z1936 101),Z2889,Z3900⟩,⟨(R u71 Z1165 71),Z2252,(R u121 Z3136 121),Z3997⟩⟩⟩,⟨⟨⟨⟨(R u65 Z65 65),(R Z4038 u100 100),(R u65 Z65 65),(R u65 Z65 65)⟩,Z1213,(R u101 Z2313 101),(R Z3205 u122 122)⟩,⟨⟨Z538,(R (R Z4105 u42 42) u100 100),Z538,Z538⟩,Z1475,(R u57 Z2490 57),Z3390⟩,⟨Z803,Z1654,Z2776,Z3756⟩,⟨(R Z1020 u116 116),Z2031,(R u121 Z2938 121),Z3930⟩⟩,⟨⟨⟨(R Z190 u100 100),Z4054,(R Z190 u100 100),(R Z190 u100 100)⟩,(R u57 (R u26 Z1239 26) 57),Z2367,Z3259⟩,⟨⟨(R u14 Z609 14),Z4121,(R u14 Z609 14),(R u14 Z609 14)⟩,Z1557,(R (R Z2589 u116 116) u122 122),Z3500⟩,⟨Z864,Z1758,Z2799,Z3829⟩,⟨(R Z1070 u69 69),(R u121 Z2109 121),(R u121 Z3026 121),(R (R Z3948 u12 12) u100 100)⟩⟩,⟨⟨⟨(R u71 Z331 71),Z4071,(R u71 Z331 71),(R u71 Z331 71)⟩,(R Z1365 u28 28),Z2409,Z3302⟩,⟨⟨(R u7 Z710 7),(R (R Z4137 u42 42) u60 60),(R u7 Z710 7),(R u7 Z710 7)⟩,Z1584,(R u52 Z2650 52),Z3572⟩,⟨(R Z915 u90 90),(R u101 Z1898 101),Z2841,Z3878⟩,⟨Z1127,Z2201,(R (R Z3102 u116 116) u122 122),Z3985⟩⟩,⟨⟨⟨(R u65 Z428 65),Z4089,(R u65 Z428 65),(R u65 Z428 65)⟩,Z1425,Z2448,Z3321⟩,⟨⟨(R u71 Z748 71),Z4153,(R u71 Z748 71),(R u71 Z748 71)⟩,Z1614,(R u101 Z2736 101),Z3663⟩,⟨Z964,(R u101 Z1940 101),(R Z2906 u116 116),Z3908⟩,⟨(R u71 Z1172 71),Z2259,(R u121 Z3143 121),Z4002⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z4010,(R u65 Z19 65),(R u65 Z19 65)⟩,Z1187,(R Z2270 u100 100),(R (R Z3179 u58 58) u64 64)⟩,⟨⟨(R (R Z514 u9 9) u12 12),Z4094,(R (R Z514 u9 9) u12 12),(R (R Z514 u9 9) u12 12)⟩,Z1430,(R Z2461 u64 64),Z3327⟩,⟨⟨(R u14 Z761 14),Z4158,(R u14 Z761 14),(R u14 Z761 14)⟩,(R (R Z1631 u28 28) u64 64),Z2755,Z3675⟩,⟨(R u52 Z974 52),(R u37 (R u7 Z1974 7) 37),(R Z2911 u116 116),Z3918⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4043,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,Z1221,Z2332,Z3211⟩,⟨⟨Z579,(R Z4110 u100 100),Z579,Z579⟩,Z1498,(R u121 Z2519 121),Z3445⟩,⟨(R u1 Z814 1),(R u37 (R u1 Z1666 1) 37),Z2786,Z3764⟩,⟨Z1028,(R Z2058 u100 100),(R u121 Z2943 121),Z3935⟩⟩,⟨⟨⟨Z285,Z4059,Z285,Z285⟩,(R u121 Z1274 121),(R Z2379 u78 78),Z3291⟩,⟨⟨Z644,(R Z4126 u60 60),Z644,Z644⟩,Z1563,Z2607,Z3524⟩,⟨(R u26 Z879 26),(R Z1814 u100 100),Z2808,Z3853⟩,⟨(R Z1097 u30 30),(R Z2164 u122 122),(R u121 Z3037 121),(R Z3953 u12 12)⟩⟩,⟨⟨⟨(R u7 Z342 7),(R Z4076 u60 60),(R u7 Z342 7),(R u7 Z342 7)⟩,Z1375,Z2418,Z3307⟩,⟨⟨(R u7 Z720 7),Z4142,(R u7 Z720 7),(R u7 Z720 7)⟩,Z1590,(R u52 Z2659 52),Z3589⟩,⟨Z932,(R u37 Z1913 37),Z2858,Z3883⟩,⟨(R u7 Z1139 7),Z2219,(R u57 Z3111 57),(R Z3990 u42 42)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4014 u60 60),(R u65 Z25 65),(R u65 Z25 65)⟩,Z1197,(R u37 Z2287 37),(R (R (R Z3184 u30 30) u58 58) u64 64)⟩,⟨⟨Z523,(R Z4098 u60 60),Z523,Z523⟩,Z1440,Z2476,Z3339⟩,⟨⟨(R u14 Z774 14),(R Z4162 u60 60),(R u14 Z774 14),(R u14 Z774 14)⟩,Z1635,Z2766,Z3718⟩,⟨Z1002,(R u101 (R u71 Z2000 71) 101),(R u57 Z2925 57),Z3923⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z4047 u60 60),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,Z1225,(R u14 Z2344 14),(R Z3235 u64 64)⟩,⟨⟨(R Z593 u74 74),(R Z4114 u42 42),(R Z593 u74 74),(R Z593 u74 74)⟩,Z1535,(R u121 Z2532 121),Z3456⟩,⟨(R u65 Z843 65),(R u101 (R u65 Z1692 65) 101),Z2792,Z3789⟩,⟨Z1051,(R u57 Z2076 57),(R u57 Z3010 57),(R Z3940 u12 12)⟩⟩,⟨⟨⟨(R u71 Z319 71),Z4063,(R u71 Z319 71),(R u71 Z319 71)⟩,(R u121 Z1280 121),Z2385,Z3295⟩,⟨⟨(R u14 (R u10 Z653 10) 14),Z4130,(R u14 (R u10 Z653 10) 14),(R u14 (R u10 Z653 10) 14)⟩,Z1568,(R Z2641 u116 116),Z3545⟩,⟨Z894,(R u37 (R Z1888 u5 5) 37),Z2824,Z3866⟩,⟨Z1111,(R (R Z2169 u74 74) u122 122),(R u121 Z3041 121),(R (R Z3957 u12 12) u60 60)⟩⟩,⟨⟨⟨(R u71 Z367 71),(R Z4080 u100 100),(R u71 Z367 71),(R u71 Z367 71)⟩,Z1387,Z2429,Z3311⟩,⟨⟨Z728,Z4146,Z728,Z728⟩,Z1595,Z2700,Z3614⟩,⟨Z947,(R u101 Z1932 101),(R Z2883 u64 64),(R Z3895 u12 12)⟩,⟨(R u71 Z1158 71),Z2223,(R u57 Z3118 57),Z3994⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z4035,(R u65 Z33 65),(R u65 Z33 65)⟩,Z1205,(R u101 Z2307 101),Z3198⟩,⟨⟨Z531,Z4102,Z531,Z531⟩,(R Z1469 u30 30),Z2485,Z3385⟩,⟨⟨Z794,(R Z4166 u60 60),Z794,Z794⟩,Z1642,Z2771,Z3733⟩,⟨Z1017,Z2026,(R u121 Z2935 121),Z3927⟩⟩,⟨⟨⟨Z181,Z4051,Z181,Z181⟩,Z1229,Z2358,Z3246⟩,⟨⟨(R Z598 u74 74),Z4118,(R Z598 u74 74),(R Z598 u74 74)⟩,(R (R Z1552 u78 78) u90 90),Z2574,Z3489⟩,⟨(R u65 Z851 65),Z1712,Z2796,Z3823⟩,⟨Z1060,(R u121 Z2100 121),(R u57 Z3014 57),(R Z3945 u12 12)⟩⟩,⟨⟨⟨(R u71 Z327 71),Z4068,(R u71 Z327 71),(R u71 Z327 71)⟩,(R Z1362 u28 28),Z2394,Z3299⟩,⟨⟨(R u14 (R u10 Z665 10) 14),(R Z4134 u42 42),(R u14 (R u10 Z665 10) 14),(R u14 (R u10 Z665 10) 14)⟩,Z1581,(R Z2645 u116 116),Z3568⟩,⟨Z906,(R u101 Z1892 101),Z2834,Z3875⟩,⟨Z1124,Z2193,(R (R Z3099 u116 116) u122 122),Z3982⟩⟩,⟨⟨⟨Z386,(R Z4086 u42 42),Z386,Z386⟩,Z1391,Z2435,Z3317⟩,⟨⟨(R u71 Z740 71),(R Z4150 u60 60),(R u71 Z740 71),(R u71 Z740 71)⟩,Z1603,(R u37 Z2719 37),Z3618⟩,⟨Z956,(R u101 Z1937 101),Z2894,Z3905⟩,⟨(R u71 Z1167 71),Z2253,(R u121 Z3137 121),Z3998⟩⟩⟩,⟨⟨⟨⟨(R u65 Z67 65),Z4039,(R u65 Z67 65),(R u65 Z67 65)⟩,Z1215,(R u101 Z2320 101),(R Z3206 u122 122)⟩,⟨⟨Z540,(R Z4106 u100 100),Z540,Z540⟩,Z1494,(R u57 Z2493 57),Z3424⟩,⟨Z804,Z1655,Z2780,Z3758⟩,⟨(R Z1021 u116 116),Z2051,(R u121 Z2939 121),Z3931⟩⟩,⟨⟨⟨(R Z191 u100 100),Z4055,(R Z191 u100 100),(R Z191 u100 100)⟩,(R u57 (R u26 Z1242 26) 57),Z2369,Z3260⟩,⟨⟨(R (R Z625 u5 5) u9 9),Z4122,(R (R Z625 u5 5) u9 9),(R (R Z625 u5 5) u9 9)⟩,Z1558,(R (R Z2591 u116 116) u122 122),Z3501⟩,⟨(R u26 Z866 26),(R Z1760 u100 100),Z2800,Z3830⟩,⟨(R Z1072 u69 69),Z2144,(R u121 Z3027 121),(R Z3949 u12 12)⟩⟩,⟨⟨⟨(R u71 Z332 71),Z4072,(R u71 Z332 71),(R u71 Z332 71)⟩,(R Z1366 u28 28),Z2411,Z3303⟩,⟨⟨(R u7 Z713 7),(R Z4138 u42 42),(R u7 Z713 7),(R u7 Z713 7)⟩,Z1585,(R u52 Z2651 52),Z3574⟩,⟨Z917,(R u101 Z1901 101),Z2843,Z3879⟩,⟨Z1128,Z2203,(R (R Z3104 u116 116) u122 122),Z3986⟩⟩,⟨⟨⟨(R u65 Z430 65),Z4090,(R u65 Z430 65),(R u65 Z430 65)⟩,Z1426,(R Z2456 u64 64),Z3322⟩,⟨⟨(R u71 Z749 71),Z4154,(R u71 Z749 71),(R u71 Z749 71)⟩,(R (R Z1627 u28 28) u30 30),(R u101 Z2740 101),Z3665⟩,⟨Z966,(R u101 Z1941 101),(R Z2907 u116 116),Z3910⟩,⟨(R u71 Z1174 71),Z2261,(R u121 Z3144 121),(R Z4005 u100 100)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z4011,(R u65 Z21 65),(R u65 Z21 65)⟩,Z1191,Z2276,(R (R (R Z3180 u30 30) u58 58) u64 64)⟩,⟨⟨(R (R Z515 u9 9) u12 12),Z4095,(R (R Z515 u9 9) u12 12),(R (R Z515 u9 9) u12 12)⟩,Z1437,Z2463,Z3328⟩,⟨⟨Z768,(R Z4159 u60 60),Z768,Z768⟩,(R (R (R Z1632 u28 28) u30 30) u64 64),Z2758,Z3701⟩,⟨(R u52 Z977 52),(R u101 (R u71 Z1988 71) 101),(R u57 Z2919 57),Z3920⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4044,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,Z1222,(R u14 Z2333 14),(R Z3232 u64 64)⟩,⟨⟨Z581,(R (R Z4111 u60 60) u100 100),Z581,Z581⟩,Z1499,(R u121 Z2523 121),Z3446⟩,⟨(R u1 Z817 1),(R u37 (R u1 Z1672 1) 37),Z2788,Z3769⟩,⟨Z1032,(R Z2059 u100 100),(R u121 Z2944 121),Z3936⟩⟩,⟨⟨⟨(R (R Z295 u69 69) u78 78),Z4060,(R (R Z295 u69 69) u78 78),(R (R Z295 u69 69) u78 78)⟩,(R u121 Z1276 121),(R Z2381 u78 78),Z3292⟩,⟨⟨(R (R Z646 u69 69) u78 78),(R Z4127 u60 60),(R (R Z646 u69 69) u78 78),(R (R Z646 u69 69) u78 78)⟩,Z1564,Z2620,Z3528⟩,⟨(R u26 Z882 26),Z1817,Z2811,Z3854⟩,⟨(R Z1098 u30 30),(R (R Z2166 u74 74) u122 122),(R u121 Z3038 121),(R Z3954 u12 12)⟩⟩,⟨⟨⟨(R u71 Z364 71),Z4077,(R u71 Z364 71),(R u71 Z364 71)⟩,Z1378,Z2420,Z3308⟩,⟨⟨(R u7 Z722 7),Z4143,(R u7 Z722 7),(R u7 Z722 7)⟩,Z1591,(R u52 Z2660 52),Z3591⟩,⟨Z935,(R u37 Z1914 37),Z2859,Z3884⟩,⟨(R u7 Z1145 7),Z2220,(R u57 Z3112 57),Z3991⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4015,(R u65 Z26 65),(R u65 Z26 65)⟩,Z1199,(R u37 Z2291 37),Z3186⟩,⟨⟨Z525,Z4099,Z525,Z525⟩,(R Z1441 u90 90),Z2481,Z3341⟩,⟨⟨Z778,Z4163,Z778,Z778⟩,Z1637,Z2767,Z3719⟩,⟨Z1004,Z2011,(R u57 Z2926 57),Z3924⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4048,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,Z1226,(R u14 Z2345 14),(R Z3236 u64 64)⟩,⟨⟨(R Z594 u74 74),(R Z4115 u42 42),(R Z594 u74 74),(R Z594 u74 74)⟩,Z1541,Z2541,Z3458⟩,⟨(R u65 Z845 65),(R u101 (R u65 Z1698 65) 101),Z2793,Z3816⟩,⟨Z1053,(R (R Z2086 u9 9) u42 42),(R u57 Z3011 57),(R Z3941 u12 12)⟩⟩,⟨⟨⟨(R u71 Z320 71),Z4064,(R u71 Z320 71),(R u71 Z320 71)⟩,(R Z1282 u90 90),Z2388,Z3296⟩,⟨⟨(R u14 Z656 14),Z4131,(R u14 Z656 14),(R u14 Z656 14)⟩,Z1571,(R Z2642 u116 116),Z3563⟩,⟨Z897,(R u101 Z1889 101),Z2829,Z3868⟩,⟨Z1113,Z2170,Z3084,(R Z3958 u12 12)⟩⟩,⟨⟨⟨(R u71 Z368 71),Z4082,(R u71 Z368 71),(R u71 Z368 71)⟩,Z1388,Z2430,Z3314⟩,⟨⟨(R u71 Z733 71),Z4147,(R u71 Z733 71),(R u71 Z733 71)⟩,Z1597,(R u37 Z2703 37),Z3615⟩,⟨Z948,(R u101 Z1933 101),Z2887,(R Z3896 u12 12)⟩,⟨(R u71 Z1161 71),Z2228,(R u57 Z3124 57),Z3995⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z4036,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,Z1209,(R u101 Z2310 101),Z3200⟩,⟨⟨Z532,(R Z4103 u100 100),Z532,Z532⟩,(R Z1470 u30 30),Z2486,Z3386⟩,⟨⟨Z801,Z4167,Z801,Z801⟩,Z1644,Z2772,Z3753⟩,⟨(R Z1018 u116 116),Z2028,(R u121 Z2936 121),Z3928⟩⟩,⟨⟨⟨Z184,Z4052,Z184,Z184⟩,Z1231,Z2361,Z3247⟩,⟨⟨Z599,Z4119,Z599,Z599⟩,Z1553,Z2586,Z3491⟩,⟨(R u65 Z854 65),Z1724,Z2797,Z3824⟩,⟨Z1064,(R u121 Z2102 121),(R u57 Z3015 57),(R Z3946 u12 12)⟩⟩,⟨⟨⟨(R u71 Z328 71),Z4069,(R u71 Z328 71),(R u71 Z328 71)⟩,(R Z1363 u28 28),Z2404,Z3300⟩,⟨⟨(R (R u14 Z676 14) u30 30),(R Z4135 u42 42),(R (R u14 Z676 14) u30 30),(R (R u14 Z676 14) u30 30)⟩,Z1582,Z2646,Z3569⟩,⟨Z909,(R u101 Z1895 101),Z2837,Z3876⟩,⟨Z1125,Z2195,(R (R Z3100 u116 116) u122 122),Z3983⟩⟩,⟨⟨⟨(R u65 Z424 65),Z4087,(R u65 Z424 65),(R u65 Z424 65)⟩,Z1392,Z2439,Z3319⟩,⟨⟨(R u71 Z742 71),Z4151,(R u71 Z742 71),(R u71 Z742 71)⟩,Z1605,(R u101 Z2729 101),Z3619⟩,⟨Z958,(R u101 Z1938 101),Z2895,Z3906⟩,⟨(R u71 Z1169 71),Z2255,(R u121 Z3138 121),Z4000⟩⟩⟩,⟨⟨⟨⟨(R u65 Z68 65),Z4040,(R u65 Z68 65),(R u65 Z68 65)⟩,Z1217,(R u101 Z2322 101),(R Z3207 u122 122)⟩,⟨⟨Z541,(R Z4107 u100 100),Z541,Z541⟩,Z1495,(R u57 Z2497 57),Z3425⟩,⟨(R Z806 u78 78),Z1656,Z2781,Z3759⟩,⟨(R Z1022 u116 116),Z2052,(R u121 Z2940 121),Z3932⟩⟩,⟨⟨⟨(R u14 Z261 14),(R Z4056 u42 42),(R u14 Z261 14),(R u14 Z261 14)⟩,(R u57 (R u26 Z1244 26) 57),Z2372,Z3261⟩,⟨⟨Z637,Z4123,Z637,Z637⟩,Z1559,(R Z2592 u122 122),Z3505⟩,⟨(R u26 Z869 26),(R Z1761 u100 100),Z2803,Z3832⟩,⟨(R Z1073 u69 69),Z2145,(R u121 Z3028 121),(R Z3950 u12 12)⟩⟩,⟨⟨⟨(R u71 (R Z333 u69 69) 71),Z4073,(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,Z1367,Z2412,Z3304⟩,⟨⟨(R u7 Z714 7),(R Z4139 u42 42),(R u7 Z714 7),(R u7 Z714 7)⟩,Z1586,(R u52 Z2653 52),Z3575⟩,⟨Z919,(R u101 (R Z1904 u69 69) 101),Z2850,Z3880⟩,⟨Z1129,Z2214,Z3105,(R Z3987 u100 100)⟩⟩,⟨⟨⟨(R Z436 u74 74),Z4091,(R Z436 u74 74),(R Z436 u74 74)⟩,Z1427,(R Z2458 u64 64),Z3323⟩,⟨⟨(R u71 Z751 71),(R Z4155 u60 60),(R u71 Z751 71),(R u71 Z751 71)⟩,(R (R (R Z1628 u28 28) u30 30) u64 64),(R u101 Z2742 101),Z3666⟩,⟨Z969,Z1958,(R Z2908 u116 116),Z3914⟩,⟨(R u71 Z1175 71),Z2262,(R u121 Z3149 121),Z4007⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z22 65),Z4012,(R u65 Z22 65),(R u65 Z22 65)⟩,Z1193,(R u37 Z2278 37),(R (R (R Z3181 u30 30) u58 58) u64 64)⟩,⟨⟨Z520,Z4096,Z520,Z520⟩,Z1438,Z2464,Z3333⟩,⟨⟨(R u14 Z772 14),Z4160,(R u14 Z772 14),(R u14 Z772 14)⟩,Z1633,Z2762,Z3703⟩,⟨Z999,(R u101 (R u71 Z1997 71) 101),(R u57 Z2922 57),(R Z3921 u42 42)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4045,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,Z1223,(R u14 Z2339 14),(R Z3233 u64 64)⟩,⟨⟨Z589,(R Z4112 u100 100),Z589,Z589⟩,Z1528,(R u121 Z2525 121),Z3449⟩,⟨(R u1 Z823 1),(R u37 (R u1 Z1677 1) 37),Z2790,Z3778⟩,⟨(R Z1046 u5 5),(R Z2060 u100 100),(R (R u121 Z2945 121) u122 122),Z3937⟩⟩,⟨⟨⟨(R (R Z298 u69 69) u78 78),Z4061,(R (R Z298 u69 69) u78 78),(R (R Z298 u69 69) u78 78)⟩,(R u121 Z1277 121),Z2382,Z3293⟩,⟨⟨(R (R Z647 u69 69) u78 78),Z4128,(R (R Z647 u69 69) u78 78),(R (R Z647 u69 69) u78 78)⟩,Z1565,Z2632,Z3531⟩,⟨(R Z887 u2 2),(R u52 Z1830 52),Z2815,Z3857⟩,⟨(R Z1101 u30 30),(R (R Z2167 u74 74) u122 122),(R u121 Z3039 121),(R Z3955 u12 12)⟩⟩,⟨⟨⟨(R u71 Z365 71),Z4078,(R u71 Z365 71),(R u71 Z365 71)⟩,Z1381,Z2424,Z3309⟩,⟨⟨(R u7 Z723 7),(R Z4144 u60 60),(R u7 Z723 7),(R u7 Z723 7)⟩,Z1592,(R u52 Z2663 52),Z3596⟩,⟨Z940,(R u37 Z1915 37),(R u52 Z2860 52),Z3885⟩,⟨(R u7 Z1148 7),Z2221,(R u57 Z3116 57),Z3992⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4016,(R u65 Z31 65),(R u65 Z31 65)⟩,Z1200,Z2299,Z3187⟩,⟨⟨Z526,Z4100,Z526,Z526⟩,(R Z1444 u90 90),Z2482,Z3382⟩,⟨⟨Z790,Z4164,Z790,Z790⟩,Z1639,Z2768,Z3722⟩,⟨Z1007,Z2022,(R u57 Z2928 57),Z3925⟩⟩,⟨⟨⟨Z178,Z4049,Z178,Z178⟩,Z1227,(R u14 Z2349 14),Z3237⟩,⟨⟨(R Z595 u74 74),Z4116,(R Z595 u74 74),(R Z595 u74 74)⟩,(R (R Z1547 u78 78) u90 90),(R u52 Z2554 52),Z3467⟩,⟨(R u65 Z847 65),(R u101 (R u65 Z1703 65) 101),Z2794,Z3820⟩,⟨Z1054,(R u121 Z2093 121),(R u57 Z3012 57),(R Z3943 u12 12)⟩⟩,⟨⟨⟨(R u71 Z321 71),Z4066,(R u71 Z321 71),(R u71 Z321 71)⟩,(R (R (R (R u26 Z1310 26) u28 28) u30 30) u58 58),Z2389,Z3297⟩,⟨⟨(R u14 (R u10 Z657 10) 14),(R Z4132 u42 42),(R u14 (R u10 Z657 10) 14),(R u14 (R u10 Z657 10) 14)⟩,Z1572,(R Z2643 u116 116),Z3564⟩,⟨Z902,(R u101 Z1890 101),Z2832,Z3873⟩,⟨Z1120,Z2183,Z3085,(R Z3959 u12 12)⟩⟩,⟨⟨⟨(R u71 Z369 71),Z4084,(R u71 Z369 71),(R u71 Z369 71)⟩,Z1389,Z2432,Z3315⟩,⟨⟨(R u71 Z736 71),Z4148,(R u71 Z736 71),(R u71 Z736 71)⟩,Z1598,(R u37 Z2710 37),Z3616⟩,⟨Z950,(R u101 Z1934 101),Z2888,Z3899⟩,⟨(R u71 Z1163 71),Z2250,(R u121 Z3132 121),(R Z3996 u60 60)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z64 65),Z4037,(R u65 Z64 65),(R u65 Z64 65)⟩,Z1210,(R u101 Z2311 101),Z3204⟩,⟨⟨Z535,(R Z4104 u100 100),Z535,Z535⟩,(R Z1472 u30 30),Z2487,Z3388⟩,⟨Z802,Z1653,Z2773,Z3754⟩,⟨(R Z1019 u116 116),Z2029,(R u121 Z2937 121),Z3929⟩⟩,⟨⟨⟨(R Z189 u100 100),(R Z4053 u100 100),(R Z189 u100 100),(R Z189 u100 100)⟩,Z1235,Z2366,Z3258⟩,⟨⟨(R u14 Z602 14),Z4120,(R u14 Z602 14),(R u14 Z602 14)⟩,Z1554,(R (R Z2588 u116 116) u122 122),Z3496⟩,⟨Z859,Z1755,Z2798,Z3825⟩,⟨Z1067,(R u121 Z2106 121),(R Z3024 u60 60),(R Z3947 u12 12)⟩⟩,⟨⟨⟨(R u71 Z330 71),(R Z4070 u42 42),(R u71 Z330 71),(R u71 Z330 71)⟩,(R Z1364 u28 28),Z2408,Z3301⟩,⟨⟨Z705,(R Z4136 u42 42),Z705,Z705⟩,Z1583,(R u52 Z2648 52),Z3570⟩,⟨(R Z911 u90 90),(R u101 Z1896 101),Z2839,Z3877⟩,⟨Z1126,Z2196,(R Z3101 u122 122),Z3984⟩⟩,⟨⟨⟨(R u65 Z427 65),Z4088,(R u65 Z427 65),(R u65 Z427 65)⟩,Z1393,Z2442,Z3320⟩,⟨⟨(R u71 Z745 71),Z4152,(R u71 Z745 71),(R u71 Z745 71)⟩,Z1606,(R u101 Z2734 101),Z3620⟩,⟨Z961,(R u101 Z1939 101),Z2900,Z3907⟩,⟨(R u71 Z1171 71),Z2256,(R u121 Z3142 121),Z4001⟩⟩⟩,⟨⟨⟨⟨(R u65 Z71 65),(R Z4041 u42 42),(R u65 Z71 65),(R u65 Z71 65)⟩,Z1219,Z2325,(R Z3209 u122 122)⟩,⟨⟨Z545,(R Z4108 u100 100),Z545,Z545⟩,Z1496,Z2511,Z3427⟩,⟨(R Z808 u78 78),Z1657,Z2783,Z3762⟩,⟨Z1023,Z2053,(R u121 Z2941 121),(R Z3933 u60 60)⟩⟩,⟨⟨⟨(R u14 Z262 14),Z4057,(R u14 Z262 14),(R u14 Z262 14)⟩,(R u57 Z1248 57),(R Z2377 u78 78),Z3262⟩,⟨⟨Z638,Z4124,Z638,Z638⟩,Z1560,(R (R Z2593 u116 116) u122 122),Z3506⟩,⟨(R u26 Z873 26),Z1773,Z2804,Z3833⟩,⟨(R Z1075 u69 69),Z2148,(R u121 Z3029 121),(R (R Z3951 u12 12) u42 42)⟩⟩,⟨⟨⟨Z334,Z4074,Z334,Z334⟩,Z1372,Z2414,Z3305⟩,⟨⟨(R u7 Z716 7),Z4140,(R u7 Z716 7),(R u7 Z716 7)⟩,Z1588,(R u52 Z2654 52),Z3578⟩,⟨Z922,(R u37 Z1907 37),Z2855,Z3881⟩,⟨(R u7 Z1132 7),Z2217,(R u57 Z3106 57),Z3988⟩⟩,⟨⟨⟨Z493,Z4092,Z493,Z493⟩,Z1428,(R Z2459 u64 64),Z3324⟩,⟨⟨Z754,Z4156,Z754,Z754⟩,(R (R (R Z1629 u28 28) u30 30) u64 64),Z2748,Z3668⟩,⟨Z970,(R u37 (R u7 Z1962 7) 37),Z2909,(R Z3915 u100 100)⟩,⟨Z1182,Z2265,(R u121 Z3150 121),(R Z4008 u42 42)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2472822 ok2472822)
