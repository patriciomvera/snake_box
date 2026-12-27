import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1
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
private def s1955170 : Store4 := (node (node (node (node (node (lf 17314365444) (lf 1441185969645944864) (lf 16040960235) (lf 3408225)) (node (lf 32437673631771) (lf 15906480325) (lf 13577312604388730732592) (lf 32437673631771)) (node (lf 1876133) (lf 6241869851) (lf 141304358887647) (lf 1876133)) (node (lf 7583703057) (lf 12986944728738600452128) (lf 3244331) (lf 7583703057))) (node (node (lf 24740957888517) (lf 125358017413317) (lf 68726792233005) (lf 3285391)) (node (lf 85837127663781805736280084) (lf 132506252353681) (lf 1666398938913718322) (lf 85837127663781805736280084)) (node (lf 32438747504683) (lf 53332555767837) (lf 141304157569248) (lf 32438747504683)) (node (lf 170428463366166) (lf 15772475619) (lf 3391803) (lf 170428463366166))) (node (node (lf 2214731785) (lf 99135754491495030974873608) (lf 130307497500845) (lf 3441021)) (node (lf 10805829783) (lf 1531274456545771540) (lf 8523833451) (lf 10805829783)) (node (lf 59926672416781) (lf 139103322218701) (lf 3178765) (lf 59926672416781)) (node (lf 68723570860061) (lf 61029808136231) (lf 3424585) (lf 68723570860061))) (node (node (lf 1220629) (lf 1679437) (lf 132507192090855) (lf 138550008840236)) (node (lf 794657) (lf 1540282755446259734) (lf 14020088513050138345532) (lf 794657)) (node (lf 3154468903) (lf 69825364451359) (lf 3195163) (lf 3154468903)) (node (lf 1564735) (lf 62129454227529) (lf 3490133) (lf 1564735)))) (node (node (node (lf 2483134469) (lf 175925887369248) (lf 9224444023324234498218) (lf 3539297)) (node (lf 102815008792731) (lf 1712209) (lf 9445818464107210014928) (lf 102815008792731)) (node (lf 6912532515) (lf 14832853203) (lf 9445881521099734106334) (lf 6912532515)) (node (lf 16174686381) (lf 141302345474265) (lf 3457327) (lf 16174686381))) (node (node (lf 9887797121271134789636) (lf 179226167279687) (lf 132507057873069) (lf 3457393)) (node (lf 8117414157133615939732) (lf 5839167571) (lf 2056419) (lf 8117414157133615939732)) (node (lf 10994736874783114616866) (lf 68725718556701) (lf 3252619) (lf 10994736874783114616866)) (node (lf 94905178124558541550600218) (lf 13134568226422340206628) (lf 3350935) (lf 94905178124558541550600218))) (node (node (lf 5436219409) (lf 119310502125765) (lf 1957999) (lf 3383707)) (node (lf 12819095703) (lf 121510599237781) (lf 16980599019) (lf 12819095703)) (node (lf 90673421238059478307651596) (lf 121510330736797) (lf 3211535) (lf 90673421238059478307651596)) (node (lf 11658900734477227884572) (lf 13208364209366475784230) (lf 3244363) (lf 11658900734477227884572))) (node (node (lf 46731190509573) (lf 5436448781) (lf 140203773485287) (lf 1638472)) (node (lf 88521290514576) (lf 9076770979996205891734) (lf 139104127525053) (lf 88521290514576)) (node (lf 12819243183) (lf 12913288357382577635358) (lf 3375389) (lf 12819243183)) (node (lf 516143) (lf 132506789404873) (lf 3424599) (lf 516143)))) (node (node (node (lf 1140924421) (lf 55531042054213) (lf 68726792478765) (lf 3539301)) (node (lf 14698143899) (lf 53331750395921) (lf 9445818464106941382832) (lf 14698143899)) (node (lf 1450149) (lf 1810525) (lf 9445881518900173848766) (lf 1450149)) (node (lf 3959840803) (lf 9445746397716005126304) (lf 3309873) (lf 3959840803))) (node (node (lf 112161730035853) (lf 14362935495) (lf 139104396091621) (lf 3539315)) (node (lf 2214846487) (lf 14698586323) (lf 17114783975) (lf 2214846487)) (node (lf 128654538801323) (lf 123709890978005) (lf 3350935) (lf 128654538801323)) (node (lf 1126004373065261210) (lf 130307497681093) (lf 3473729) (lf 1126004373065261210))) (node (node (lf 14026940553) (lf 8560262138234951729288) (lf 69826572574823) (lf 3506559)) (node (lf 270367) (lf 990910679573217428) (lf 17114816731) (lf 270367)) (node (lf 8707655931444491223180) (lf 1826911) (lf 3326223) (lf 8707655931444491223180)) (node (lf 103916399599773) (lf 9076870068535266394278) (lf 3391821) (lf 103916399599773))) (node (node (lf 1237015) (lf 7315628109) (lf 62129856946281) (lf 138552827412566)) (node (lf 2617548835) (lf 119311441764553) (lf 1139548160517701820) (lf 2617548835)) (node (lf 12819226791) (lf 140202833862871) (lf 3490079) (lf 12819226791)) (node (lf 4228341791) (lf 16175145189) (lf 3277149) (lf 4228341791)))) (node (node (node (lf 13490069641) (lf 125907840344261) (lf 68727060930637) (lf 3506535)) (node (lf 51129237069845) (lf 12396716465226405969936) (lf 1007667) (lf 51129237069845)) (node (lf 1908913) (lf 68725718605909) (lf 141304358904033) (lf 1908913)) (node (lf 4228177943) (lf 7181475939) (lf 3473719) (lf 4228177943))) (node (node (lf 11678236816) (lf 57729259986953) (lf 139104396091565) (lf 3219847)) (node (lf 4228112407) (lf 1794259) (lf 8523849851) (lf 4228112407)) (node (lf 59926403964965) (lf 139103053766813) (lf 3547567) (lf 59926403964965)) (node (lf 4094124077) (lf 1062975421309026468) (lf 3211591) (lf 4094124077))) (node (node (lf 1237141) (lf 181426532859980) (lf 69826438324271) (lf 1277980)) (node (lf 6509830173) (lf 1761367) (lf 2072701) (lf 6509830173)) (node (lf 3288719403) (lf 69825498701911) (lf 3424537) (lf 3288719403)) (node (lf 16980091053) (lf 1908841) (lf 3342673) (lf 16980091053))) (node (node (lf 153933775552532) (lf 14832771277) (lf 13577312605488510992464) (lf 1966192)) (node (lf 55528357404677) (lf 123159866687688) (lf 1720444884832075838) (lf 55528357404677)) (node (lf 3288719405) (lf 1008928926708973726) (lf 3227943) (lf 3288719405)) (node (lf 140200551866543) (lf 7449976939) (lf 3293535) (lf 140200551866543))))) (node (node (node (node (lf 872488965) (lf 175926021685296) (lf 15906726115) (lf 3473761)) (node (lf 50031738724379) (lf 15906611405) (lf 132507192107241) (lf 50031738724379)) (node (lf 15369347237) (lf 6376087579) (lf 141304358756543) (lf 15369347237)) (node (lf 11216124826914795126800) (lf 1585320401457250336) (lf 3309867) (lf 11216124826914795126800))) (node (node (lf 42334217805837) (lf 125358554316997) (lf 110016382146554406048989228) (lf 3309935)) (node (lf 85837127663781805736280076) (lf 1008921229187940496) (lf 2056439) (lf 85837127663781805736280076)) (node (lf 32438613270563) (lf 53332555702301) (lf 3187075) (lf 32438613270563)) (node (lf 1531963) (lf 128658297356515) (lf 3440955) (lf 1531963))) (node (node (lf 3288473609) (lf 12101532526851584983048) (lf 139104127393965) (lf 3506557)) (node (lf 12819112095) (lf 1531270608053633044) (lf 8523833435) (lf 12819112095)) (node (lf 90671650296583557193433100) (lf 123709890863261) (lf 3195149) (lf 90671650296583557193433100)) (node (lf 4094009373) (lf 13208364209916567371846) (lf 3457353) (lf 4094009373))) (node (node (lf 1946329093) (lf 5436448837) (lf 140203907735787) (lf 117660227125306)) (node (lf 6509830161) (lf 9076798002144061571270) (lf 1711436585126035516) (lf 6509830161)) (node (lf 7449468971) (lf 69825364418591) (lf 3244315) (lf 7449468971)) (node (lf 516155) (lf 1621357445551784008) (lf 3539285) (lf 516155)))) (node (node (node (lf 4630618117) (lf 1613893) (lf 1941613) (lf 3375461)) (node (lf 12550643867) (lf 53331750395977) (lf 9445818464107210014896) (lf 12550643867)) (node (lf 6912598055) (lf 16846135515) (lf 9445881521099734106302) (lf 6912598055)) (node (lf 16174686353) (lf 9445746397716005191888) (lf 3178801) (lf 16174686353))) (node (node (lf 95118293082253) (lf 179227241021511) (lf 139104127639781) (lf 3482023)) (node (lf 8117414157133615939724) (lf 6107603027) (lf 2056403) (lf 8117414157133615939724)) (node (lf 10994736881380318601250) (lf 68725718491165) (lf 3285391) (lf 10994736881380318601250)) (node (lf 94905178124557991190806554) (lf 13134550210374361710628) (lf 3375425) (lf 94905178124557991190806554))) (node (node (lf 82209907429036952849055752) (lf 119311039013063) (lf 62129856929895) (lf 3408255)) (node (lf 14966841503) (lf 119311307415701) (lf 16980599003) (lf 14966841503)) (node (lf 90673421238057828838834188) (lf 139103053717661) (lf 3244303) (lf 90673421238057828838834188)) (node (lf 12685107373) (lf 131407277777123) (lf 3260747) (lf 12685107373))) (node (node (lf 1286293) (lf 6241755205) (lf 1080995317913796782) (lf 1736788)) (node (lf 123156108132508) (lf 9076798002144061472918) (lf 1153060609606910172) (lf 123156108132508)) (node (lf 16040468655) (lf 123710025195735) (lf 3391773) (lf 16040468655)) (node (lf 516127) (lf 16175145191) (lf 3473751) (lf 516127)))) (node (node (node (lf 4899020805) (lf 55530236715013) (lf 68727060930661) (lf 3359079)) (node (lf 120409073901723) (lf 62128917192777) (lf 9445818463007429755056) (lf 120409073901723)) (node (lf 1351817) (lf 53332555817045) (lf 9408965512754617893054) (lf 1351817)) (node (lf 1351829) (lf 9445746396616225063072) (lf 3359031) (lf 1351829))) (node (node (lf 148437157003280) (lf 15436677319) (lf 132507057823949) (lf 3252619)) (node (lf 2080595991) (lf 1745107) (lf 17114783959) (lf 2080595991)) (node (lf 1417261) (lf 139103322218715) (lf 3416479) (lf 1417261)) (node (lf 1126003273486385306) (lf 1062977070778040516) (lf 3506497) (lf 1126003273486385306))) (node (node (lf 11879587985) (lf 8560262142083443769480) (lf 62129856897071) (lf 3539327)) (node (lf 6509830175) (lf 972894631594852500) (lf 17114816699) (lf 6509830175)) (node (lf 8707709974640019669132) (lf 53332690034775) (lf 3490065) (lf 8707709974640019669132)) (node (lf 139100906021037) (lf 8781695141208057757862) (lf 3457357) (lf 139100906021037))) (node (node (lf 253975) (lf 7315496973) (lf 62129856946257) (lf 1835104)) (node (lf 2886000675) (lf 123709622509769) (lf 1153060608667254972) (lf 2886000675)) (node (lf 16040452263) (lf 140202833862815) (lf 3522847) (lf 16040452263)) (node (lf 8523341883) (lf 15638241481) (lf 3211615) (lf 8523341883)))) (node (node (node (lf 1155085) (lf 125908377215173) (lf 68727060930605) (lf 3228009)) (node (lf 51129237020685) (lf 132506252353741) (lf 811091) (lf 51129237020685)) (node (lf 1044931881714614408) (lf 68725718605853) (lf 141304224686305) (lf 1044931881714614408)) (node (lf 170428463464486) (lf 6778806307) (lf 3506487) (lf 170428463464486))) (node (node (lf 1187857) (lf 44535120437257) (lf 132507057627309) (lf 3375485)) (node (lf 6375596055) (lf 1744981) (lf 8389615723) (lf 6375596055)) (node (lf 26941055082509) (lf 123709890928845) (lf 3178761) (lf 26941055082509)) (node (lf 4094124061) (lf 1062977070777794724) (lf 3227975) (lf 4094124061))) (node (node (lf 1269909) (lf 1925325) (lf 69826438291503) (lf 138548935098396)) (node (lf 6509830173) (lf 1540282755446358086) (lf 1711436586065690716) (lf 6509830173)) (node (lf 3288719399) (lf 53332690001951) (lf 3473689) (lf 3288719399)) (node (lf 16980091037) (lf 62129454243941) (lf 3375445) (lf 16980091037))) (node (node (lf 153933775552520) (lf 15906513101) (lf 13577312605488510992432) (lf 138554572243056)) (node (lf 1315075282931302404) (lf 123159866671304) (lf 1720444884831944766) (lf 1315075282931302404)) (node (lf 7583703087) (lf 1843297) (lf 3260711) (lf 7583703087)) (node (lf 140200551866527) (lf 7315742763) (lf 3318163) (lf 140200551866527))))) (node (node (node (node (lf 2483101701) (lf 175926021685280) (lf 15906726059) (lf 3490145)) (node (lf 1270064574955225115) (lf 14832738445) (lf 141303419363565) (lf 1270064574955225115)) (node (lf 1368103) (lf 6107586587) (lf 140204578824383) (lf 1368103)) (node (lf 16174686383) (lf 1585320401323032608) (lf 3326251) (lf 16174686383))) (node (node (lf 9887797112474236461060) (lf 1630279) (lf 132507057873125) (lf 3342703)) (node (lf 85837127663781805736230924) (lf 1080978823225868432) (lf 2023651) (lf 85837127663781805736230924)) (node (lf 58826892337187) (lf 68725987057693) (lf 3195139) (lf 58826892337187)) (node (lf 94905178124558541550665770) (lf 1876069) (lf 3522875) (lf 94905178124558541550665770))) (node (node (lf 5435957257) (lf 12101532530700077023240) (lf 8855504637150434525356) (lf 3539325)) (node (lf 14966595743) (lf 12544200348022960848916) (lf 8523833403) (lf 14966595743)) (node (lf 90673421238059478307651620) (lf 139103322218653) (lf 3326221) (lf 90673421238059478307651620)) (node (lf 8389107757) (lf 13208364209916567371814) (lf 3162443) (lf 8389107757))) (node (node (lf 5704491029) (lf 6241787981) (lf 140203907735783) (lf 1523770)) (node (lf 123705863954589) (lf 8191327264458147414166) (lf 139105067049149) (lf 123705863954589)) (node (lf 7449468967) (lf 12913153249393756520478) (lf 3277083) (lf 7449468967)) (node (lf 4228341791) (lf 132506789404901) (lf 3359063) (lf 4228341791)))) (node (node (node (lf 78582687194285503361908741) (lf 46734412161093) (lf 68727060930667) (lf 3391845)) (node (lf 120409073885339) (lf 62127843418185) (lf 8892402629997261095088) (lf 120409073885339)) (node (lf 1324114368627269666) (lf 14832853147) (lf 9445881521099733975230) (lf 1324114368627269666)) (node (lf 483379) (lf 8302034753247350751392) (lf 3211569) (lf 483379))) (node (node (lf 112711552966797) (lf 179227241136199) (lf 130307900350637) (lf 3359091)) (node (lf 8117414155484147122316) (lf 6107619411) (lf 1859795) (lf 8117414155484147122316)) (node (lf 102816082665643) (lf 105180088500219139439820828) (lf 3293443) (lf 102816082665643)) (node (lf 105016045559963) (lf 13134568224772871192612) (lf 3408193) (lf 105016045559963))) (node (node (lf 10805715085) (lf 128107668906183) (lf 69826572574827) (lf 3441023)) (node (lf 1318945) (lf 121510330671253) (lf 16980598971) (lf 1318945)) (node (lf 90673421238059478307602444) (lf 139103053652125) (lf 3260687) (lf 90673421238059478307602444)) (node (lf 12685107357) (lf 131407143526567) (lf 3293515) (lf 12685107357))) (node (node (lf 1745045) (lf 7315497029) (lf 1144045712696983726) (lf 131955757547606)) (node (lf 123156108132496) (lf 9076798001593970114710) (lf 1153060609606910140) (lf 123156108132496)) (node (lf 12819226795) (lf 140202833862875) (lf 3440925) (lf 12819226795)) (node (lf 1040447) (lf 15638257865) (lf 3490135) (lf 1040447)))) (node (node (node (lf 4899086345) (lf 55531042086981) (lf 62129722662989) (lf 3424615)) (node (lf 14698373275) (lf 53331750363153) (lf 1007715) (lf 14698373275)) (node (lf 1908901) (lf 68725987057755) (lf 141304359002353) (lf 1908901)) (node (lf 12617810068) (lf 1859683) (lf 3408183) (lf 12617810068))) (node (node (lf 1302673) (lf 15436792007) (lf 132507057823917) (lf 3449251)) (node (lf 4228112411) (lf 14698602707) (lf 16577781975) (lf 4228112411)) (node (lf 26941055131685) (lf 123709890977949) (lf 3424517) (lf 26941055131685)) (node (lf 1126004372998013082) (lf 1062977070778040484) (lf 3522881) (lf 1126004372998013082))) (node (node (lf 14027202705) (lf 8560262142083443753096) (lf 69826572574767) (lf 94568469331996)) (node (lf 6509830175) (lf 990909030104334484) (lf 16846250171) (lf 6509830175)) (node (lf 8707709976289488437388) (lf 69825498701915) (lf 3375385) (lf 8707709976289488437388)) (node (lf 139100906021021) (lf 9076870068535266164902) (lf 3178833) (lf 139100906021021))) (node (node (lf 712727) (lf 100344827939109294114897932) (lf 62129856946225) (lf 1867876)) (node (lf 1351717) (lf 123709622493385) (lf 2089087) (lf 1351717)) (node (lf 16040583343) (lf 140202699612375) (lf 3309861) (lf 16040583343)) (node (lf 69823216705583) (lf 16175145161) (lf 3244383) (lf 69823216705583)))) (node (node (node (lf 24740152582149) (lf 125908377247941) (lf 68726792429645) (lf 3309933)) (node (lf 85835946946058649289785356) (lf 132506252353737) (lf 811059) (lf 85835946946058649289785356)) (node (lf 1400875) (lf 53332555767885) (lf 141304291885280) (lf 1400875)) (node (lf 170428463464470) (lf 15504023779) (lf 3522871) (lf 170428463464470))) (node (node (lf 1140957193) (lf 57729796874249) (lf 139104127590605) (lf 3391869)) (node (lf 86441664369572614550798358) (lf 51132995510293) (lf 8389615707) (lf 86441664369572614550798358)) (node (lf 33538393350157) (lf 139103322218709) (lf 3227913) (lf 33538393350157)) (node (lf 8389107771) (lf 1892455) (lf 3342663) (lf 8389107771))) (node (node (lf 1269911) (lf 1925339) (lf 13503521126143666995246) (lf 102266124582956)) (node (lf 270353) (lf 1540282755446358038) (lf 1711436586065690684) (lf 270353)) (node (lf 4228259887) (lf 69825498701855) (lf 3490073) (lf 4228259887)) (node (lf 139100905906333) (lf 57731273498697) (lf 3391829) (lf 139100905906333))) (node (node (lf 153933775536136) (lf 14027432077) (lf 13577312605488510795824) (lf 2064508)) (node (lf 1417381) (lf 1794139) (lf 1720444884026638398) (lf 1417381)) (node (lf 3288702993) (lf 12986944728738600452128) (lf 3309863) (lf 3288702993)) (node (lf 105015844126878) (lf 7449960491) (lf 3342687) (lf 105015844126878))))) (node (node (node (node (lf 4630585349) (lf 175926021586976) (lf 16040943787) (lf 3514795)) (node (lf 1270064576834289691) (lf 8707854109071898083468) (lf 132507192107217) (lf 1270064576834289691)) (node (lf 3154436131) (lf 14967087323) (lf 140204578693311) (lf 3154436131)) (node (lf 11879686289) (lf 141302345490653) (lf 3391789) (lf 11879686289))) (node (node (lf 9887797121270329483268) (lf 56630687899719) (lf 139104396091627) (lf 3408241)) (node (lf 88521223397525) (lf 1728595) (lf 2023635) (lf 88521223397525)) (node (lf 58827831877675) (lf 68725718556749) (lf 3227907) (lf 58827831877675)) (node (lf 94905178124558541550665754) (lf 13134568226422340206660) (lf 3326269) (lf 94905178124558541550665754))) (node (node (lf 3288604689) (lf 12101532530700077006856) (lf 9298226494919463764140) (lf 3359103)) (node (lf 12819095707) (lf 1531274456545656852) (lf 17114833147) (lf 12819095707)) (node (lf 90673421184014633310388236) (lf 139103053717709) (lf 3162383) (lf 90673421184014633310388236)) (node (lf 8389107741) (lf 13208337187768711561254) (lf 3195211) (lf 8389107741))) (node (node (lf 5704425477) (lf 7315529805) (lf 140203907735727) (lf 138550948364346)) (node (lf 123705863938193) (lf 9076798002144061571222) (lf 141304224653533) (lf 123705863938193)) (node (lf 91277957943850287122169894) (lf 12913288357932669026334) (lf 3326235) (lf 91277957943850287122169894)) (node (lf 8523341883) (lf 15638257893) (lf 3408215) (lf 8523341883)))) (node (node (node (lf 1122313) (lf 55530505183301) (lf 68726792478821) (lf 3424613)) (node (lf 12550660251) (lf 62128917192781) (lf 9445818464107209818288) (lf 12550660251)) (node (lf 15436464295) (lf 9224371956933029675162) (lf 9445881521099197104318) (lf 15436464295)) (node (lf 417827) (lf 9445746397716005191840) (lf 3244337) (lf 417827))) (node (node (lf 112160656195725) (lf 127008023060679) (lf 139104127639725) (lf 3391859)) (node (lf 1302559) (lf 14430150867) (lf 137455464104146) (lf 1302559)) (node (lf 129205167038635) (lf 105181121531399715726917660) (lf 3326211) (lf 129205167038635)) (node (lf 1126004373065261226) (lf 13134568226422339960868) (lf 3440961) (lf 1126004373065261226))) (node (node (lf 10805715081) (lf 8560226109437932765320) (lf 62129856929839) (lf 3473791)) (node (lf 2214846493) (lf 990910679573217476) (lf 17114816747) (lf 2214846493)) (node (lf 8707709976289488486564) (lf 8265136760400524181660) (lf 3293455) (lf 8707709976289488486564)) (node (lf 16980091067) (lf 9076870068535266394310) (lf 3342667) (lf 16980091067))) (node (node (lf 14295474325) (lf 5167947789) (lf 1974385) (lf 1753174)) (node (lf 123156108116112) (lf 123709622509781) (lf 1153060609606779068) (lf 123156108116112)) (node (lf 16040452267) (lf 123710025195679) (lf 3522845) (lf 16040452267)) (node (lf 8523341871) (lf 132506789388489) (lf 3539287) (lf 8523341871)))) (node (node (node (lf 1188989885118226436) (lf 55531042021381) (lf 62129722662957) (lf 3457383)) (node (lf 1286173) (lf 62128917192721) (lf 1007699) (lf 1286173)) (node (lf 1450121) (lf 53332555816989) (lf 141304359002337) (lf 1450121)) (node (lf 3422871575) (lf 6913040483) (lf 3424567) (lf 3422871575))) (node (node (lf 1433745) (lf 1646665) (lf 139104396091597) (lf 3187075)) (node (lf 6375596059) (lf 1761491) (lf 2056315) (lf 6375596059)) (node (lf 59926672416811) (lf 139103053766869) (lf 3522821) (lf 59926672416811)) (node (lf 1548349) (lf 1044961022799544484) (lf 3547567) (lf 1548349))) (node (node (lf 7674638256168252833928) (lf 876635) (lf 69826438324327) (lf 123155772080156)) (node (lf 270365) (lf 990910679573102740) (lf 16846119099) (lf 270365)) (node (lf 1433647) (lf 53332690034719) (lf 3408153) (lf 1433647)) (node (lf 12684992669) (lf 9076870067985174806694) (lf 3211601) (lf 12684992669))) (node (node (lf 5838725143) (lf 14027432133) (lf 62129856716849) (lf 1884262)) (node (lf 55528357404707) (lf 123159866687700) (lf 69827243663455) (lf 55528357404707)) (node (lf 1450033) (lf 140202699579551) (lf 3211559) (lf 1450033)) (node (lf 69823216705567) (lf 1925227) (lf 3277151) (lf 69823216705567)))) (node (node (node (lf 24740957921293) (lf 116561924391109) (lf 68726792429613) (lf 3211631)) (node (lf 85837127537679366701088780) (lf 132505178546321) (lf 679987) (lf 85837127537679366701088780)) (node (lf 25841543503907) (lf 68725987057749) (lf 141304291786976) (lf 25841543503907)) (node (lf 170427658059798) (lf 15772459235) (lf 3359035) (lf 170427658059798))) (node (node (lf 5435957261) (lf 12101532530700077023300) (lf 139104127590573) (lf 3416479)) (node (lf 10805829787) (lf 1531274456545771588) (lf 8389615675) (lf 10805829787)) (node (lf 59927477755949) (lf 123709890928797) (lf 3326217) (lf 59927477755949)) (node (lf 33539064438813) (lf 61029942616103) (lf 3375433) (lf 33539064438813))) (node (node (lf 115459056910484) (lf 15705260236) (lf 13503584177088541573166) (lf 1409068)) (node (lf 6509830161) (lf 1540278906820018198) (lf 1711436586065559612) (lf 6509830161)) (node (lf 7449485359) (lf 69825364451415) (lf 3522841) (lf 7449485359)) (node (lf 1135011022429847708) (lf 62129454243913) (lf 3424597) (lf 1135011022429847708))) (node (node (lf 1269787) (lf 14832738501) (lf 13577312605488242360368) (lf 2080894)) (node (lf 15369347237) (lf 6376104027) (lf 14093884496544365527102) (lf 15369347237)) (node (lf 7583703085) (lf 1585320401457348640) (lf 3326247) (lf 7583703085)) (node (lf 139650795946142) (lf 7181459499) (lf 3375457) (lf 139650795946142))))))
set_option maxRecDepth 524288 in
private def p1955170 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x16a42a2453f8b5214fa12cc5fb04b100ce2fd8032800317ec00045cd8bf617e22e1c6330c3515e631985788b7718cc2dd45b78c721ca2292c6390a49150e31c85428a6f18dc29b40bd8b6e02f2006c5b7001914b631a852c8b8318d42e0454f8c7e153a2a5c63f0a95168631f85a08a8f181c2a3404b8c0e012a2c4c6070bd909d6315827482cf18ac0b345738c5618a22b8c62b0c2d154e31585c2894318c4250454f8c5e128213ac5d304e9152e2e8827484b3173412c41678b12059a05ec5730179151e2b880bc8097154c02540338a9e00ca29bc547006514d62a58032801b14dc006452d8a6a0032000c52d000106fe0df86a08eaf07143ab478585621e120a9c42f02a51d4628a87508e77063439d479382de1e4a3d9c4b5045e0f3a3d8c2a900ea0b722a6c54d00651b7e1b2864984b21b7c2f945258a4a00022d2c3510a25167e2db85a482d319242cf405380a605a21e8c4a907a11ebe1b887ad853a0bcc1c54527810a000429385628b8f096422e85c70c72187a39ec73d09bd1eae13c8283091d1ea626a8405035d1e9e1b1835f0dc11e9627c84db0892102c24746c984220e9a175c4b50d910b9617284a705d5188625c84de8a9b18842a6474988ca1d2431e47a381ea046a185c30b061a06c23d0c3e90f3f1194248442988c610a4247479d85520b023cdc49109260a0c37dc40104bd144622484f88a1f1444251850e8bc3178437d84e28f33137c24b82be8f2f0aa416f4795873a18f23c9c40702610b6e04580a8855b0ab41a982da8f23190426d478f897213ea29ec6330a7918f62588465079d09de13b863c85af0b5416b82af05f11e3625f832509bd173e2e782588f17072c0ca478980f61a8c1044787881613c23c2c337061d1e0e203848c8f030adc02f477f863e0b023bec1e3031a0804353c6a70ee91dee24b82c08ef301cc34f476384221d8a3bbc4e10e7b1cf4160477580ea06722aec6fb0ab91dce20984dc8ab318d42ac455f80da0b4229cc5390abd15262a480328ee30e5c1e1476f898e19fa3b6c1db0e491dae09186908ed30f941da46d58daa0e123b3c29307091d960dd87648b93172412c476581ae081235fc1150329177635f85dc8ec70e5c1d343af84220f841d7476181c201e23afc2110ded1d7610882c6815701fc06680aa8b9717c4295c2590a56172a3adc02d02a91d66303855c8d2f12a41cf869709d51a8e351855882a7074c09781528eaf05fc20d87568e1f1c3c26e4757897e078c26e87558d5e080a2f2c6490bc91d4e1b5838a8ea3118c21384888e9f0dac15a82e28e9b07b41014185830a00e23a5c39f07651d26254850a8e8f0fd424945c5884e10dc12f45238a46171412c474583020a5c240471189721372077c4f309de109c21b871081d703ac01a80ee8083010c02082068e8713140d24741893213ea39fc467030a124239ec6410bbf18d42ef473b83e6067239cc2a705cd1cde24c84de8e6b086c1d942c585560c641624733895213c2398c22f05d91cbe02d81948e5b0404392472b8886097a394c5c704b11c9e0ed80fd0e4b01ac0ca4723839606c2390c1b90ccd1c7e0fc81fb00711c7628b871b86e212cc286471986960abc168471786b213ea05fc0bf0e1706c40d980c30e151c560ea84ee8e271324388c4cb04bd1c3e27d870d8d9a18ea385c16d00711c26081843f076915ae31f856a8727102c24640e988620ed2062c38b07260314074427f850209fc2754707898e13aa382c22f096a0ba2381c4b9083e1372380c49709bd1bfe25283b48dfb086c1db46fb8c0e190a0b4c169018600e22b7c5390add1be6313860d8c7e1832299c11d036509de29986010709094621c84ec8447094c128827704451bde15482c28deb0dc4379c4b305cd158631c85608de316b42c3c63f0b0d1bbe1c286d18da21772376c43f09d90dbe1b7830e8dd701b40ca421984320ee2374c29d04a51b9e159805e8c1f18d4307457b8c4215ea21ec42b08791b9636685fe8b27164c32485548dc7114c22586e1806609642a486df8c72171a36ec2050d4e067236dc33f05a11b6635782088daf0dfc36ac5b30c0b181c30246d386fe18f4368c63f0c011b0e15782e88c8f1b0c323459d8a721672367c32101b60dfa366c6490c8d185630a86350c991b2e26684ae8d930e741f383d08d8f19342cbc6350b2d1b1632685e98c6a17a221ec43d04bd1b0e32485aa8d830abc17146bf8c7e155a316c4a109be18b4324863a8d7b0ca426f46bb8066005c2a386370a7515460378194805700ac0aa4531806614c42a846b9864a0dfa35bc1a509ba04dc10146b5886a040c1da46b181c21ac2359c6af04091ac610284df0d5f16b4356c63f0c791aae15083908d530c3c02e82ec8c27192430946a78b561a9632485928d4718d42d746a1814a028401080810d3f000401985250c721522294c0010a4f14a4293469d82ee046a2dac5390b691a6e038819c8d3318fc2ee469786660d0412f4037806a00dc0fe469580c20652349c2a103161242348c2590b9e14be00085310a5d0146028811a8b1700cc0c185470c6e162a072c0e701ca00e2347c211057d1a361e2868b893a066a344c339069a097a343c10b08a60f1203bc07706b607ac342c2dd093e0672191c28f06460e12341c21b059d1a06332865f0cf206e40f1817f0405) (q (ReplayFast.packedGroup 6 0x13c2395c4510e5521b61a2876f09dd1e7e248827b09150f961f2879e90d70fd415144d7884a0ed2046c4d7011a06c2434c42709d91ae63eb86b90b55164e2c9819c906b07840f1850d0ffb134c33245ed811a17b22eec0650bb9091600a82448c2f060430b478d86b21ff213bc1c704ed07060e0878c887710ec41a474989621d2235ac4bd0d6904c626b81308ec70f743b14833896620ca3b4c39d0ed117e619885f88ba70adc2e940bf806a02fa230c3e908c10f3e1d083ce89431dd42ce84a08bbb0ca42ee4245852a037c122855b8ab601ea433c12f0365219621784ec8c3301d430c46a38d4601e2431c5af040d0dbe33582af0cdd09761cb83dd075104c604a825d06de04c40d948038bca184c40182de849b0bb412682e690c3086c3a5c3f30e95217e14a80e30709217610782130d21216e263850d0a1205d4235825b04ba100427584ed03b60d3a13fc22700ea09fc1e14859866a0c3a13bc32501b609da3ccc6990d5a1e6222dc41b0e2107be0f7845b09f11fe606d83210ff11be637c83a88bc3019419485e10581215e26681cf036103a608080e890ab0c442774853838a1c0a428c531081e10742e7413182da04c2427c40502612136233850a90970e5c1ed83a88ff31fe41bf48498d321e72423c0850e2121160e781e70cc9210e1b684d10a191b4e19286d28fbb134425987dc85730ae402d830e908312ec20784dc907f0b0c24d83a688470c5c1aa837e87330e64211481f8636207a41ec37109660b8a41dc15f02b60f122c6c5250b19153e1f2854e90730d3421b84f088c311841d087b2906f08bc17b483583121d6a392c1030e491e561f2879490670dc428c85088197119425885090196142a13bc27709c520c625d841109b91dfe07082088e031ab434c831f0e021dfa417c075044e20bc16f849f0936067c3f583c6905f17bc2f5859d0ae2067c24e83c6905b038418f837e9057127c16f46e589f61b941bf482989f21b1c0d0482780ea089c3cb482580e2174236dc06f0db5208e033852490430c64370481b83ae1542156c4bd055a206c26f481f897a137a40ec20304121fc40f480e30dc1206e35685e686a70d6c1a986e09033103440c461782f6185c37088198976137240bc455089a1b82369c6d309bd1ae6366878e81b3036435c48158b5a1ab427147f98ff218023b8c3db08a21dc2409c71103da1aca408c20b074d203e0e2820284ff09fc170480d89e212a41da463385260e0a174c05905d111de23b8633098213e216ec59b0b2e162432682dc90171b4415f480589822012404c1ef02f6081a403c4510c6e13f42608634900b130c370480389360f0a400c3a1095d1ffe19b82d08c670a5c319468580ea1a121d6c49b075905ae249848902d611b23fec7d70b56179436682dd85ba125c38b47fb882e11ea3fcc69905811bbe03280d906421bba3fbc4c909d9177606b82c10bba01e23c2c2dd0f0a01e230cc0d900f109fe2c48618844309fc11047f580e20d442e847f387e203a23f8c1eb01aa08123f7c6a5033505ce0b881730a151fb604581b08fcb1dd43f287b0830b062c0c2454380261a7a013c0a1014a02d401385430a911bbe377875c8fd715c42cc47e9893213e23f3c18f0a491f8610d87e1076d1b061b886c08fc312b416946d98db2138a30ec06506521f8430e4085834a069c1fd80850acf159c2e746b585560c6435a84de8fcb16242cd47e383ae1c92067c081019e0282371c48108f60a5c14786e28d630c7c35847e18c82177c16346b58c82177c15f454f873a1ad2058c0b101760dfa0c8c1910736153a30ec4bf03821af20f8c18d00e607c22e5c463099e1422211c5c9073614a21c7c371071d096621182590c39116622c84f881a7034c039807a865b172c19640b38166069a3efc3270832136a1c7c2f3071d1f7615a84ae8e6312d439847db831a06723ecc0dd0a6904a61fe812883e307c40ce47d781c208123eac43109d51f4e14d83908fa30bb4173822f05f51f3e0dd80db04090cbe135832e8f9b0c4c1bf47cb84ca098c16345f18b6e09ae160826b05850cbe29585f1065d1f263e1836483cb03440f282048f8f10fc27847c581a202ec03c47c385560bfc16041f7898a02ec0fb41f5898a07d422a84f88e671ccc1dc457b898a078c0c682050b561a940b486cd0e76066c3a181a70f8213ec27c807302ca03cc1818085021a15ec2b247c183ce1a823dfc38308ee13f20fbc1f709f51ef6264842b09e11eee08e81488f73079c3b247b783b613ba308c61107551ed626281e70e2d195e07080d70cad1e162f285548e571be423d472980ca0c8416046a1898a18da31fc289072118e614a828b0c6918de22884f8845714d42dd822a8b0710e427941ab806615342c18565025202140d5463586aa0d74370455b8aa6156a319c28f0dc118c60008583025118be25682e28c5713bc27984c909961caa314c17f0901186e1db83b50502087a1e7c4b108d20f3a30bc17b081a1b82303c2a10a32124a015c1d1005517ee29885fc8bf30ac41b685ec86930c2c1a4808b04be13540d845ed89ae0c3a2e9c4d7012a0dac18745d185ca0b9c25a823287ab0e7c257436f89ae02540d840938562135c049833106dd0f4e1e984a507a916a626587848b4f16a42d345858b5216122bfc5a90afd159e2d485668a8b) (ReplayFast.packedGroup 6 0x199429b84cd0baa20e414c804900c21f2a069c3590cde0d4407f85a70cbd00fe070846f01d200fc2ff86090c02184c2da85390d321f5c10381770cd20fd4393865f11ae06e409e813f02f21994266883901a6050c1a8835d06b214d433785bb0b8617b411485c504be118433b814b09f2112424682890a96082c10a874b0ce9052e24a849709ee0afc1e1821507c5050e27d8497101609ac10a80610bad034e07080d30dca1c5c1a886350cde0fdc2f6825e81a7125c26084c3100a0b042e480670a7a005c069403f81c211bc3e680d506fe0e141a88359051207242d685af0b0e1a642ac86690cde0fd413a865f007e0984148826904ce1f2c03080670092199426281b909f205340a5815f1185012626685ed053e065412f81110f0601740d9403f81c211640228049007e01f403d806100ce01c414f8665098a06e427c814d02860fe43b5427581fa062421c843b029e1e0c344886e839303841c2828906fe0d641a880d50f9a11bc3eb8207101a05dc334866f08b20fd413081c90372199426685ed04be1e0c04581b28393081c0bb83850512035432f847701fa10e427c814f096e1e0c34488d081d3038407486090c02180c2da86990fae081c07f865f027a04fc46b81b90cca1d74372868f0516083413a40e981c2025c3e680d506fe0e1442f828b039216ac2d685af02d21a6407f865f0d1e199426281b911aa19dc074867504220afc1d6849f01091a3e1ac866f06a213342f6883904be1d7446a867701d212d4400868f0ce91d7624b82c1057e018410885d7832a040433a40ff81fe03f433a86950eb90726070837f06b219bc1c2828b06a2025c26c87d7040e07242d3c1b902f2199431c84cd0bda0fdc41c825e8393035423b84f9098a130426181c90b4e173a132c66908de09941a883590cde233c1f484f111a2171432f85ed061e199403f84c5037206a427c812702c618d21f4c3590cde12a425b84f911aa11241f4867684cb0e0c27d8299098209942eb426384c6099c1d644598532175c2ea85b70a6e130422c48f3873e1a221f4c3e90f651efe10381810f7d14fe003853e8f07109c3c145ed867217b2475c05d0181176620c88168a7f0b1c1c2807d008a1f2c11d8299002e14fc2ec4715899a1c5244bc4f911d613ea441c8311105201e19486b28df3003c08d447991aa1d02147c45107b618dc403828f0982125427e88970df211e2478c42f025e053a477c30b069d23b618e828f07091efe404820711ba0d743df48eb86ba205a1a6c34d088613c2455c47709f1220606a88aa903b1fc4440881c91d3098414c48e7883e204a215c39f08551ffe15887fe82a710bc0e9812f02a6053c0c3802e91cb089c1f3867681d30fac07443ad8c1e177c1d682be8c530f8420b82930c5103a61ce80e891c708cc17248ab840e22ac1c240d586ba035223bc207070a057c23b48ab82b611da406c0e3040e01241c240ff81fe10fc0ee880d0d1213241cf88ab0fe6147a406c80d09e60fc428f47a382ee1e8a34ec1050d39036e06d81c304091fd63fa84fa91c3036c0e3820491bf036c19286b287af1c1411783d680ab0154245465d8cc206f432e47cf839e1992350c7cf0c8e1a82347c2a70d1d237640b880509f1236e27e84fb0986205a405c6e506fe125c4054867898a21c436384fa8b23022c433825e88ef012401984770b22060a46cc3590d9d235e071817d040d0f5e03884b50342067408284990e8213e41a8844907ad232e02283848e130e7438446b3838e1acc31047bd91a61ef425584cb11720b523d4c449020a0f4a14fc2b7119507560ea84ef09da1ea4344425387ea0a7c12947398e720b023e6c3550f99235627c81ef08ae18d2469c4f109de10c428f46d386b2036c0e386d284cb0dfc13283130b6d234627784f10872147a06ac0d506fd1ed63e786470f69233e25582b5119b171427840b381660212400c4c9100121be437825e8e3301bc38c48cb8116017a464c4d30fd9231e093876a888313441ba850880ab0154151442d888210b412f48c583d205ec10148c382461a7a19dc33b04bd230622483510a1d22fe26385170a110f4623283eb07a220ca215c42b077122f6219825e9177102c20d83b501fe197a450c51509dd0ba626888b9076d0b8e17182e9079e0dd445082d0818302a405680c1009a03b245cc21d04bd22de10e8441077522d62778875066e097a459c465106519ee28b85190cf51f5628a87d49163119c01c48af82fe1dfa456c1610dc122ae0ee86ec913f0abc44f48a9883a0cb2453c89d0cbd229615a843c91470cdc450c34704bd088611082ce913f0bc434145ed856a17b244ec62b06820ccc12f889b8992219244cc66b0cb20d2c33e426586fe09941c142dd86b20b7244bc4150c6915d600386ba81f7038c0c08208800b001435d4001800215d407d47e381fa1f8a44ac41909c503c6078819e91270c443c347f985520d643fc489182021fca447c1cf09d9223607e814e911703f4375462f82061e2a1ebc62f07ad22260668390910f03f440d488582121492438c18d10e1220e0be86e0910316dc0bc817d0a9121fe06b877c90fb1d34357871090f716842ca480f838a203c35787028e571cac42548798cea19e4209867c90ef0cfc1c6487589da0a0c27748738cfe19cc28c867890e307cc0cd486f8996))) (q (ReplayFast.packedGroup 6 0x113440b85b700e615dc0d4819c807f034401f400184220ebc12383a700260e6c00043b3884e0e4e199825e86bb03742c5432f80ea07b425c880f10a6057c0be863b035714d435285790eea06a60d0818f0219011e0f684b9104e17bc2f385e90b6a1ab43268203040a1c44310878f09f207bc02383f90355058e363873a825314a429385810352058c094431d82ca171a186c40b0e210a4606b8065052204b2184c0d10fb10c1e0d280f302190afe04582bf01510c1625c87df03da1d34462820509be20640c080d110410afe19a83430b22135412f42918aba01e2147c0dd002a1e22145c0d7100d0a16357812c801b008407c8013001a184208fc101023d04e610883970b42183409c81a484eb171412f834109d5099e07783410666097c2e287f6823f146c08f41398ec604e41d5421f90a6107c320860f0ec507fe0bf87fa82d719dc11b83d907ba0f7c33a86790a3610c40ff821f04b60a6c0b541ff8a360fc42188697076506ae19387a682ab146c25b84c50cca073c07784ed0666171209ec3f50dd104de0e2845a825b071c35e411f88621a5c3f9408f8632137a042c08f0071016e1828086809312e42d086ad0e8604dc26e4041800a19ca01fc0dd0a9100d62d586a502d202cc39d401d87fa0c0c0d5400584ce07b433e8085000a007407a8194800b099c0f6867d000a09d40ed8665027a1962002c26300c203840f68321000a05dc08f8206800b03840f680610642010427a801d04ce04f402480970cfa03d4332865f099a23c4468802f08720a0c33c825f007e0bf4002402f82aa053c142802f025a016c01a81ff10ad02160ec81db0cbe012432c40058ef61b44002403f81c2027c01f88090a6e14ec3728355000a17fc30486010d9a14e434c84f900fa0214163400581c2027c01f88090ece23b43df86530a72001403e4275839e072c0e686610092196a134c72f10ad099e25c801d01ea07b446f86b1036e09960ca826380d6196200ec4f5057600720afc15b02be20a210ac6c50e81083625c85ab0b5a1b3435684f909b611241c9402b87ea122200ec01d0a3a07b401541c987e219d206ac56b0aad00ae01581c90cf900ae070867d09720c7c35886b3036e06f432f86650cb203f4035862f0cea03542ff86090c021b342da86ad09f2081c26d844902ee102c43c875b091e122c015886a81ab197c18f84b90dca0d541c28289041a085433c818904c6035432586ad09b6102c247814f092604bc09683eb08d9098e25c85ab0b5a1b3435687a4842b12e43728355013e104c44b870d09b5083620e82630f21072625c81c50d61035606a88aa82970d942e6857c828f1a8c103401d803a19ca0a1c5fb06c904fe197877a827b0c8403281e701c2047c3b2401d803a076c32c81d90cbe07b4024c32100ca0384024411f81d200fe2d9860501c2010401f40ff8ab2218a074c5af0b66156430288cb00f9027e0c082970daa081a042c007102e083400b404186ba035437286010d321dea01fc3850f9a16ac2d685af0d9a1a642ac807d058e1dec3e58040803b07b400e865906420194070803f0093070c06d85ab0b5a16bc2d986cd0ad61a642ac8605014a0b1c3bd807d0f9a03541c2826f003e010611d889708b100fe00e865906420194070803f0cf20104329864b0ca216d429c86990c0a202403e82c701aa2034022c7670ae9010601f86790a3e197c00e86590642019407080410b5a16bc2d986990ab218143bd807d0f9a03541c288ed09f2011440b40418c56196403280e1040e1ee440481810cca133437688750cea0d3c3fc828f060e0c2c18683090cde19dc0d984b5025a07fc06487d0807f007432c832100ca0384237803f0ca6192c32885390d32181403e853f058d00fe237801d0cb20c8403280e1008216b42d785b30d32156430282c700fa1f3406a8385008a1f2c01f404188de197c00e86590642019407082070f72199426688d10092182430085390d3201f4020877b0dca13e41ae815f0b15012632c87b901c2081c19080650f9a1b3c46c80d5070a20341a8866f0092098414582690f960d3c33485db0bc60c2430985390ade01e404f8071010e1cc42b185650cee16ec2a681ef0452057c0ad8495079101260708321070a203406a87cd08de116423b888109f212643ae87ef0bb500fe11d8458803b00fc28f86790092197c0bf809701c2081c2d585ad0b661b342c386050f9a23b404283110f6e1c5427984b70cca102c44b81b90039021607085b30c0a23b43e685ad0d32161c2d586cd02fe03541c2829711ba225c25b8497098213b416085cf0816019c2a2852f004a047c0a340498c56226c344403f807e0c44024865f010a194c2da87d70372199426680d381a613c2042c03f06220124074865f06260c74070809701fe19a427d871706a20d74337813d0b5616b42d981690b0e1814132817d027e19940dc801d031a021200ec14d028a0074463413d86a21f5c46b81b907d204f433240ff8cbe0c44070823705f603a427d871706a219bc46785d101fe16bc3eb81b90cca04fe266813d8bda233207fc0710622156403c806111d503a625b84c509e21994069c1310b89012607e88d108761c4a01fc0e108de00fc329864b0ca216d434c86050fae081c40680d506fe0e141a88359051219bc069866907ea1c9c32f81b902f2) (q (ReplayFast.packedGroup 6 0x19cc07081ed0296237c020865f006b1964443866a806719d433e837b006619940f380350cd6063409487750cde0dbc177819304d504a60de81e70972165435285970b421ab42d5864d034e210438886210f721e3c18188a8806b19f40de81e7097219a400382110c3a1ad4094803501a203740c8887d0e9a107420785ab0dc21b340f7802e8323001c0de81e709720644017863b0e060e6c420858b0a56056c2fb836503e500d60c681bd03ce12e44098205083a00d2094c1bd04221ad430e800703ce01d40238129065e079418e4191800e12e41cb83dd043e162c0f78615107504a615484b90b5616b40b486cd0d321ab40c8878f09f21bdc381836300ce04a2135c6db0b561ee432c40338cd20dec33e86750066197c07e81cb04561bac335422b83da0fa433e403383da12e40e28853029604dc407863b01ae034406e81790d9a1964019854d0f1e13e40e686230bee08ac197845d04ae0d92115c8530c82183c20f821f04ba19ac07a855083eb07342a841d184c607420c0c0750d4a17940c041938d9a1a9426287f50e7503fe07f807a830320ac3ba416d83da01d43c6416b839a19920b2c4b90da5052e0e288e6828701d435283610f520682090c39f09ad03a6198833a814f0ac42e2409d91720b3a034c18d0e86048c09085ab0b5e1a9415f85770afa14940198069004203e410b80110a5900be0c686a502d21b34438874309f205941fe82bf08ba15fc312400788de0c540208163005e196404e80070ca616d43938680800f0c540208163000e00bc32c809d0cca0ef40fa80a701cf1c9c32f40a78cca07b4237813303721a042bd85ab06121a940b48579057d027632c81db099a0274073870b00ba029c14f409d868a076c3b6819305b500be00383bd02c60b64020837b03da00bc332818d098a1d940dd85ab0d4a05a436681f1034e07d427d808302960afa017c0d7012e001c0b1804103da0c5427a802f040e16ac36680e9013a19d2074c4b5073a0f9c08086cb114a0ed2017c1cf02ee05fc32f80fd113a1e2c01780fd03a6073c26684f10886174c12f409d862a073c266806501ae058c00384b5008207b41ae820700e216b434c809d09da13c4188838707121ce204ec0d703da081c2d6860d06ba01c40b18007096a010418a840b013a197c217844304be0dac15a87310d9619a41ca83e10d91027606b806503da081c2d7855900fa16b430686990b0e15ac1ae8073062a073c0b182d900820dec0e1809d003e008c01088db0f861f241cc80178bea14f400b4007800e196433b846f01d219943e086530b6a1f8c34040e9862a01040038659068a076c33b845102c60dec0f684f505761334278840b027e05fc07486530c9e16d42b9820708f611f4066816b07b60a24334867505e60e3421e40e9881619640ed84510c6e13f407483510cea17b421e413f87c6197a074c3db08a211ec074862701ea1a6409f8194800f19dc0f680070cca1f043238764800f058c16c8315099a073c003402f89ce00ba003c06501ae19dc228804103da0c5427a82bb02da06040bd817f0cbe050c329864b0c9e14e42ce86990ae2109c03e80730a9214c42de822b0d7608a40038771058e116c33a422b8cee05ac00988850d19050e228804106f607b431b84fd0932130c0d58073028506ae2c9842682db019406b845100820dec0f6835d040e01cc2d585ad0d9a1a6431b84fd092e130426187c904d619220b1c04103da0c54237866f00ea058c1de81ab0cb20d140b68665031a1cec3f285950b32166c352859706be0d8c30685530b1216ac3268797060a1a040fa8133055a23741158675082a0a341f0800082db19640ed84cd09e2098c0ca80fd01161fb40d9816d109d06ae03a82a903da035c032835d084e1e140c0817b0aaa0d8c0d541638cde01d433b844d02c61992226c315008201d40f6867708a20d842aa84270cb20d140ed860b099a13c4205844d032a03d4080884b0ce9113603a81ed0cee11441b08555084e098a1b0c6a50d9a1fa43ba413f80c204fa18ac46f08b10c1e24c819c857f0634262830710e1027626680a5013a0c4403f84f10366102c3dd410d86c202ec0ce81a10932063c27c8637089a0432156c3e70e11038e0bc82ac801b018c006409f81c6027a156c1c5110504e61ee8138827f12e409f400d8426003212dc315055903a61ed872a81bf037c07441d5899a07520a9c25b02a507ce0f9886683a3074415f42678a36099a23bc1e70f690f4625983d0869b06ec43f41dd83ba0d320e9c1d311e1094e00c825288db131c4504441896611021c6c36b0719116e18887c688b3007433e442781ae019403c401d803a19e2209c7c50f861b82182c0dd0302081a00ec1ed051604dc2098665037a06342bd80d101ba0c143528169003a21c40798742860b16ac31d8304803b063425c81690d9a069c3a1878f09f207d400e441383da04dc1f4c65f05160f8e07e82630f150af61d38073057a01e209bc1c502fe1d5409b413f8982130c24b813e87bf071c1d743c3862218fa1d7c65f0cca098c317439b864e107426d416382c61f021aec0d700ca051a18ec1ed0972057c2d585ad0d4a1b343568799034213e442083270639057e0f684b90e9a08140af835c865f107c19780d110250e6610883e1107e0e9c0338398821b16dc2bb810c8353) (ReplayFast.packedGroup 6 0x1401882f5038a1c0c31d86cd03da052c09b878f019a035c33c83510cb20a7443b40318cd600c40f68033059e197a019c0310cfa19ac0f6828b03e612e40198665031a011c2d585ad0d4a05a4356873b034e18843888301064e02ca023c0330cca06340f681f3000e19e43a680490b2a1dd40b5403383da0a2c32c81cd0e5900c633580410cd6001c33c8005053a19d433e803105b20bcc0f6828b0cb200cc32f822b01fa075c332843b008e19dc25a822f08c21d3c12f4047831a06f400386790cbe062400283f5051612e402385ab0b5a083435281690d5a0c6419381f1108d011e0c681bd09721d3410281e501ba0a342c5865302b2167c0d24033800e12e40e2814b0e06203c0bc80d101ba00fc31d86450c8214c436685b50bbe189427c819104ae0c64155845d072e18b40c787e71046085c16240318cfa001c33781ed00ea00c41158665037a063439d87e50d4a0d8c2d5815e806301d40f681c50e060cbc31d86a506c206041e081a0805f01d41ac809c80531dfc3788144803b0a7412980c4802307340e58654800b0014334801d09ea00a433980e10066011c15781ed002219d40258101005e1994262818d03761ee42d585b30d4a05a436681930c0a21c40d281a709f613e40b0807f06a20ff431c85a9070a10f4188819505961cca017c4cd11a6065445182cd085500460198047005219cc33480310cca015c32f80fd0022154432c4011831a13140f680e103761ee42d585af0b661a940b486cd0b82181443881a509f613e421180f302c20ff4017885d0c7218c4350832307c206a4008824680af00c433284c5008e07b400282af005219cc33481b9056216ac2d785b10d9a17042b984fb0c520d540174031808e00cc014801d000a136427a84cd00ae025c018865f01fa23440a988a280af0aec32c889900de23ac14f4031826600cc023801d099a07b433480290ce60384002809701b603ac2d785b10b6615642b986050c5219e40348311068e228c1bf838507ee0d44144863902ae034c0ca81150222044c018878300ae02140d940d3855e0184164882500f101a600e84cd0066034a025c2bb09b2196444c8142806700a4339801d000a073c42281d903b6199432f8659098a00cc02382af01b616ac35286cd10e21cec27d84f9020a01c41a8844905d619dc11986a105da19e42528890808f00a4020866a806700740ed865903b2197c0e78665108a06dc33480290ce6038433a80db0b5616bc2d885b30b8215cc30284230c5200be26286cd09f213ec352802f10e20f740f783c108ae04240234029803a001416c803304ce19e400380288067007400282d9005200cc00e8007023d00ce00e81db0cb2076432f81cf0cca21140db800500660cf4157821e80671d942d785590b5a1a642d586cd02d219d426286690cd6084403284270586127c09c81f700d100a6335836f067a087a002c04b0cca00a427a866f003a13640198673000a11dc33586591132076c0a1c06f0f7900ce00e8029042a099c33c81630cd60cf40a1865f087e040c3e381950e660b2c0194143803a00a410a82670cf2012c33281e7046219bc33481b902fe050c101411f823e19e210ac01d03b6196406b81b7009619940f38029046219bc334820502870afc2d5404b8cde012c0a140298cde00a40a1c67306b207b403a809d85ba1dd410a868480530074334866f009619940f384c5013a0cf40a1851b04ce00a40db81db0cbe196406b818d00ea1df43ba817902fa165c2cd85a30eb21d0c0d3807b024602042a14143813a012c33281e70cde19e40a1818d0eea1a942d587650d02196407e8550828719bc00e81d903b6197c32c817f06990276025866503ce007433a86690cde19ac003867904ce076c32c80650ebe178c2da8764809700740e782670cf2058c335833d013a197c0bf804b019a035c32c810d80de0b6a04ec1cf1115012e337807503da19a41188207028e16ac03086bf0285011e31c885d047d00ce25584c909960272014c1d90b0500760f6867d097200cc0f98047003a197c167866b05b20dbc15885ab0d9a13e43c785af0b8216b435686a50b660e9433487110c420fe413882ff04b2148c2e485b708aa043431b84750bb211c423985410b7600fc00a804b045a09ac120800b00510b3e33e828b0cb2075c392401d83da19f401981f3008e0b6400e866b06de0ac42d586cd0f1e0d442d686ad020204dc38886210cf2102c18883f1076a1da41dd86ff024212a411986a911710ac63eb82050ce6035c158401d8cfa00740b5c3f103da0a2c32c84b903e61ac40808121059e06442d585ad0d4a1b34356878f0e2220c4210852b0bee01ac1b2819503e205aa0c8c4b90d62081410180d101ba05e42a685310bee06441b2870e859f0bf435a825f041610cc1dd42b18cb20bbc36d404783da19f401981f30cd219bc1188101008e19ac158865f057e16ac10280d71036196215fc18111ca050a158c66b03da07cc03a878d020204dc33c83f10242050c2d5863b040a1c44310883101ae102c210832d07760bf445c41438302050c1138676808f19f40f681f30202007402383f10cee050c3b4863b061907ce0de81f2851b18dc0f7858a84d70abc33e88df0c4219cc188821f85de157a0f9c1c507bd064621084110b9d04a618c82ab0e7900ce33e86750066)))) (q (q (ReplayFast.packedGroup 6 0x5840d0406b8cb201ac3c040098ffa0024332403185060e42004c11101a619f400486730022001401840098cb20dec0fc8011000a21cc38f80e5007605740bf841b040616ac2d686a50b0e1ab4011802f103213742e784990a8a06740cd800900e622b20afc3430fa5034e0fc867d0e3e004400280d30ce600c6070831f0d62081424c84bd0b5616b42d986a5006218140ce85f7105a01cc1b440d38cde12cc32c837101ca142422480d30cf205740bf841b040616b42d886ad0ae6138c1e1847c82bb19640e8865e81a70394355833500be034a071c02f0046185a012c0250046038a0abc67d0e0219ca0aac8490aad004600880050cfd028606b80650141010e02186ba808318cc00a8040829706dc32c81bb038619940a5865e829f06dc32c86730386145c45341418ce6099c33c40ef8a2a03bc27683390b8903ae23f838308921692008c1e302820784008814f01d5052e0a58856829f06dc33288570cb2070c32f814b81fa1cba0a0c1e3028219920a1c2970e8a224c1c2414183c200440db88c8826f040c10c40418bf60da2008c011008203aa06ac8750df613b2020c1e100ea04dc28b867303c6199442b81cf00fe01040708065084e035406d4137800a1dbc0f081e30cca073c0d7887509de13b4185840504bd03ee0ed886c8023078c00840cf8a2e21b205cc4690f6501161ba85ec80231994337801103c203ac0e780451192195a022c0cf01d600440f0885700ba01fc33981e903d602e4032832101b615b42b585590bbe16b4300807d058e03ec02240b98cb2098c14f4011802202e40f081370ce2145c0e7887509da13bc0d78405072504de00880b903c21c6c28b867c81b70c8405040cf8cf2078400880cf0172199400881e10576036c33e8515039e03bc0ea88ee81b7036c33e40eb802219f206dc515039e21d2069c46304bd033e05c867b0e3619c43368663039e21d427683b308d902e626384d30ccd02ce26784d10cf219bc32c80b304bd02d61e483c5047208a2059c51906e20a6c1a1850f0722119c072405f81ca0d0c355405b8a32143428583731161004600881e30cc9009e04b805e8023078401381c5038e0042012c32701b500260a4814500120092013c1e1004e001406b805e804f034c1948065019e009c0be80d30652068c02d80eb017202ca02dc15d06520194322856f0142029405a81410a92158402d85e0825f1a5403e412d90e6047e38d866e81a700140f0805f81a6017a088c7ed0cb103ae01180e301b7108427140d3839a1962047c513096619ba013c1e1011e034c2d6802702ba0822069c065065215ac35680a1025a01fc25b87230cbd009e047832900ca009c067c2090b5a1a64356877b0259009e1948065019e191432085390ade177c03e80a5058e010c001826f004d033e1948065025a138c3bd85e30a7215bc03e80a50086000c139802681670a4424b85dc811f0784008c0050022017e33f804191921962018c6ad0046137c2718799097609b4295402f864e2252011c4bd011d001e32e81c50e4100160038005004619d40188041066e228c21e8860804700c400382bb09b213d40598041068e228c19e88990e26008c32f842f09da147c01781bb0cca04bc0c4888c805f07b4018800700820cf433984f501660d1c38988a30046197c21784ed0a3e1f5c2d58169085e062407e814f03a60474332818d0e85008e003800503da00c4020833d0ce600bc33782f105760dbc1a5865709b2226418880b30386036c2d585ad0d4a1b342b5860d019e19dc01180a50146018403f82d304160e5c0ca80f500be01c406983aa8047001400382bb03da00c419e8673005e19bc17884d91132036c2d586a50d9a033c33b801f0042008c023849908f1011e0cd819d021604243bc4041800e00140f680470ce600bc33782f105760102069c19d034212641df84f8808f001c00282f5008d033e337836f07ad02ce0db81ed000e0aec0188005039e1994262818d0166228c19e84e509d219cc0b687d70cde0dbc2d582f10d4a05a4366873b0e8613e427d8071023a11241a880cf081102ce0db800705760014059867302da19bc1b782f10abd033e25282e68167001400382f50062073c332818d03b619640f682bb0f7216ac352877500830dbc2af40338856228a015c4cd039e13c2003c66b000e19e40188041005619640ed82668057035c0038679000a010414e80310a3607b40aa8267036e073c0ec86650cbe063404e80330fca19bc0598083040216ac36684ff089200aa059c51b0b8a13a43a9409d85e606ac03a866e806706dc14e851b01ae0d44019838b0b5a13a4100808382ee1d1a019c6990ad60dec032835107160c441a083330f3a033c05080a504be020c01183f70dbd00c60188005013a0124018809d0cfa07cc0198673000a0bc433783590d7200c4002809d043607840f386650166196403781cd05660d2416a40b3806619cc018800505e219bc0b2867c813b19d433e80330ce6038401881ed0296237c32f8085910e1962019c033000a00c4034c2f50091012e02b82f507de1cd4025842501d1015e17a84ad073e03a4341404b85661a0a024c3f3020201b43f040338cfa19d40028031097200cc32f81ed01fa206c32c80d7038e204c102840b10f216ac14e83f503121b34288848c808f0acc2af40338cfa) (q (ReplayFast.packedGroup 6 0x127c3944083800200940448087096619dc05085cb0106097c15a80050ede142423384490a1a19cc190806501ae00440bb809d0cca07f406482ed00760b9c11282330496124c20584390862197c33a817902fa0e5c05585950b3215ac2b881bf02120f22055c18d00ca066c023810901f2085c0df83ad0ad9027600080250112021c25980a10b96020c12f80050ede024404e843909d204c204ec001004a0224002876f111d020e33b80a10002009404480050ede021c04886730642019406b801110ea10dc13c8083040216ac2d685af0d4a15ac2ac80a500fa000c01e81cf0139020e259800501121dbc28484670a1a0aec0e781fd0192020c17d88e28143000401283510ce60c8406b86d701ae0044102409d8cca06340234091896613bc38385c508820ad41ba8467061e14340d6809103f902263398065002219f40ab85ad11c100ee176824d04650096000803b005e0094043c0050ede0194008866f00ea06ac213818d0aae199434c81cf10aa1e72012c005000200ec017876f0e3a12cc1b888bf02ea021c332800903fa0c441a08333015e097c06a8469005e19dc0c6806501ae00440ec865f02fe08042d585ad0b5e1a942b586990ab2066c05282c700fa042c01e800b004a1aea043c0050ede02740e780d4805f035c008867d0652081404485ab0b5a126425d84bd097e1a942b586ad033a028401780730ace021a004c0090e0d027619982b5061e06b4277403b86f6000400880050cf200ec3b78141013a19bc0e780750cca06340d5409d89660dc445985cb04ea0ccc01f805d84660172029c7eb079100ee33e800101ae004401d8665097e0222018c29b08ca0fac3cf850f0912014c018403b800200ec33782a900ea177201dc4d3065219e403280d700220b6438d8833116607ec38f84490cee061401d809d0bba0b0403985db0bc61a9430985b50a7215bc100807d014a02ac2c580030216011c34580b50fce16e2055c32900ca0b042ed86a50076030c3bb849900430084023409d86e212cc00882a7093e02ac0d5823300e2027437940c38816107c0e4860681570044153849f05da01c40d54089850a0812004c4b30e3a0dc400480c3117e05d40fe400989661c741b8838f006e22fc1c884870011017e151848e80bb0ad41ba86a8801309ec15240018cb2004402f80090ce6038410285b30c0a16c42b985af0b8215642d6860d0d3216ac2f286a5000a1dbc035867903b6022433a80010cd202cc278840b01a202e409f865f0cca077421780fd031a097c3ba82fd015619bc25982b5061e017412687310cee07c40cd83db0d3a1b8a05cc40b0cea0aec30986790ce6004409980b90cee0fb4063844508060f3c112818108021ecc33740c784f60a0412a8837049d02e60bf80e111da00143b783db0172050c0ff837f0896031a068c00f022604ba05cc313072e0f6c15e86e28167076c07088ed0c261a9400883110d12027c1bf83f7016604fc332818d0eea19bc068867707420fb405c40d180220e5c1ed80470d0e019c20940b387ee184c00880b3018e19dc1e78225045e060433740c7882e0e5c1ed884b0d0e03e407b85290d220d5c29a40b387b20fb408a81ff0cee114c34a841280030384002876f0ece0a4c1f0862906221e1c000408981120022055c35106ea1a14337408d89e223cc1da40898202076c132406b83b603ba02fc0050012145c07d8658807f14643d7402d819607f2012c0150026011a011c55b04850026004867d0022001432c81cd03ae199432f84bf031a1ac401282a90fca1dd42ca85a10d3206940d3812702460c0c05b8022804b004433284bf0d6219cc002875710e619e40c686590cde12cc1b88025018e12ac26884cf0a0a097c1a1815f02321eb407284330cd205c433a83d10cee08cc09c82ed0b2a1a6a012c011097e1ac4339800510e602cc08f4009801219f2011c3670be6208c2f8400980120aa40088025097e06343ba84a10b2a1a942d086ad0b56069401184df040a080c0f2815907fe0c9c06e86e0804b00b43398011000a199402f80250f6221cc28c806b007e12643ba85950d4a1ab42d5820504060344071403f807e1372035c41b075e21e201fc02d0022191401f85b5060900b600880e10d62081424c86a6804b1964008805f0f620d4401681f90e3e03940ae806b09321dd42ca86a50d5a16ac102820301a20092035c03b06a20dec01f84dd09be106c18886ab0cf100fe03a8011000a18ec32286a50b6a1dd40d082050406063c068815b007e14c441185fd02520d9a016c4d3036206bc04680890059017e00885ef0bce16d4356820504060334068802502b900b6286850f0962101c0b7825f08d6017c01c40098cfa004400484bf0d6200b4002865910e61d5c0b1402d8cfa002400884bf0d6219cc004806b09521344267802d0a0a141c008818d097e0aec32c825f0156137420581190cf221e43ab81030cbd04660af829b00a6123a055c3430c8a02ac2da827d11120812016c06b001200440c684cf09a212a425f82bb0cb202cc12f846f0eae0d0c32f802d0156137420588790207040c09b875b0232186a055c63b0c8a05a42da81a701560812035c00900d6047a063c3711066118c0ba81fd01ca031c0af825f056a2162035c1a30cde12cc1b8850902ea07f406380c900d5058e3f1865e81a7) (ReplayFast.packedGroup 6 0x134c1cb800d00960004339801909ea21cc33c866b083e070c06b81810aaa15a42d5860b0c7601e403d820104ba0e9c030801501ea04ec10581950a4a187c2a480af00a60d4405b80a3002e0c4425382d4802f134c1ec8017054200bc0d685f90b961424074825f09061aac026828680a7089c170827f0bde117c05e84bb01321382017c50b005e1432027c66b0cde0dbc177883c80970004339801909ea21cc06b81e103d207ac0968227105e042434f801500f615542f2880311820b82023c003000219ac32f86590386035c33e8101008e102c20d8411084219e402583f102421da419283bb0cee22e417e806d0b9220740ca85ab0b5a16bc0ef86a50d5a156404a87370dce01c403c819f00c6042429440478cbe070c06b80010cd6011c0bf82090b5a1ab427183250ce6006401381e903d601a433480d7038608242d785590b5a161c2d586a50f1201e41478013013615243f3852501e20532023c1010cbe070c06b80010cd619e41f8804b064a138c31d86450c8616d429c860511c208243f881e103d2078c0bb866504ee0dfc1a8804f008e12cc258866f0cee01d430c807b00c6003c08d8105008608f441740478242011c2898793090a06d41dd80951171013e14480010cd60f9424888350cee112425284b30dfa19bc3348075044e01ec11e88028097000433581010cf20fc4090804709ea19cc4398010808f12a41744011800219ac025866902020fc409080e90032016433b8011094a129c25986ff076e19bc45c822706da0c3c03f80470cca078c0c684bf034e21ec3ba404786da024c02386930e3e143a023c1850892119c24380390722013c08d8105008e0b7c24f849b00a6067a023c5ef0bd616742b8819f093a0f22008c0010cd6012c02c867702020fc400881e1008d01663ca88b30461011e3348001003219ac1de823300b619bc11381810aaa16ac03d8201001e011a013c2050b5616b435286ad060e1372003c2f90441000e00384c709b2025c000866b0cbe22640328027036e06e4332806f00b202fc00180ec80cf131c3ea402780ca19cc07080010cd6025c26c8899098e1edc03781db0a2a13c433c840b115e05fc2d685b10b0e15cc01386650efa19bc1b7871905aa0bc433486290cea10f41d887dc80cb000404b84d91132131c28b87b6800f001c32f867d000219ac070837b00ca19940f1818d038a038410285ab0d4a12fc0b481a700fe0004335806f0d361b9a032c06f038a025c26981cd03ea0404088808b0dce19d40f080c1083e08141888814800f19cc33e865f000e19940c681e3000200640ce84bf038a165435285a10d5a16ac35b4007800219cc335833f000e033402c405b85de1b0202cc1cd0219011e0bb811b02e6043a022c4bf031a078c0e283d907d60fc433b8675072e107c0ce85950d4a168430685ab034a0ea409a82008023142c421805b08c6062c45e8606800f00443328007000219ac33981e3031a0cfc10285ab0d4a01bc3ba866f06de0bbc168403d83c220d4285802f86a2112413f4027839a07d407a8145011614ca00cc66b00e201d4337836f05de1bd2008c0010cd613d4339833f039a01bc013871f0007022c0014001800a000433f4003815a01340544001808e00bc00080110cb2053c03283210032000c3374019800219640dd86650386197c07e81b7032a054c002876f0106053c1bd82bb096600f438f818700320114221825f06ea1f7415c84e70a12216c1e583cd0235011625980fd032a054c2768503056e016436586f3049a1cc4176824907760e8a01ec14b000100460178047046e00143b78001036e004415d8097019e03bc339867901c2011433782f700ea01ac09f8665031a1dd43f2859b0d4a0d6c3ac85ab0ec201ec103830500ce00f2035c075000206dc00882bb02fe081c0a380ff0b5601840078181032a089408081150445011601780e7000a00bc00081b7019e19cc3b780ef0cf2038404b8047002206e40bf8665040e01142d585ad0b5e16c42d986990c1a15642b9860501a201ac33a80b9016600aa035c10107e610f404640478002011c33281b90376197c3f18658808f00bc33480050ede00040db82bb008e19640a780d700ca070c190837b0cbe0bec041867905261d9c37786090cea14e41568427046601c403586190cdd01ae00081b70cb2070c32f80050ede053c041867905261bbc33a86ed00d6140c17240838a2a0942035c0010cb2070c32f80fd036e09a2023c02f0cd200143b78001036e004404b80cf00d604fc339867902fe038410385b10ae618a43968674805f00bc33e403d82f61aea017c001004b071c0e281bd027e1992000c005000219fa00bc0390e3e2132005c5ab0b5a1a94356819d09321dca001c1550c310006001800100ca035c0088005040a16b42d785b30ad61a642ac8605004a19e401785170ce6109c03e86cf0642186406f80db017602943b382c706060da40058016804b145428c81568007000401280890ce60c8403280d70022001404382d9007a19e404f82050b5a16bc2d9856b0ab2181406d80a5084e01f43b3837f0162000c181801706d100f600080250112021c002876f012e0aec048803d08ca032c220834f030a1eaa01ec001004a19cc190806501ae004433b8083040216ac2d685af0d4a15ac34c8559014a01f4001803d008e))) (q (ReplayFast.packedGroup 6 0x7421480e8801f035c1cb8075000604cc11383dd105e042c0848011002607ac025825b048a2144007401381ae01d40c085550b5601ec10080150b1a060a008c2130026008a003c67d0006002c33a80010cd603f40048085002e000c000866b0312021404b8007053a0bd421487a101d208d400e4007800600043358189010a035c07e866f0cd208c400880070cee1194349802c800f01d411383dd000e20bc2aa81050df201ea008c003000219ac04280d701fa11bc03a813307b20fac33b882f044e042c08480070aaa01e403d806100c600543c585290cca163c0c1834c80170004335802501fa002c01480110057035c04240098012000a014c4a909a2133c21688b90771002633e80010cd603f401280090cf200a443c808501ae00ac00bc0170ce500ae259800100320dc441a802680530004335802501fa00d406b80290ce600ac33482f1009100ae19280d7000219ac3b386090b6a2384010c1e3004100a625982d9000219ac00c804f06e220d4014823307ce0e7445d802680530fcc02b86fc801303f433580090ce6021400bc0170043199400fc06d0f15005e0f181c10d5e2382007c32504ee138c36c82950c76191430985b510761fc42c5400b831203f42a7843507e20eec24588b70926086c233810f00a20a8a004c2d90cd6013c01780310465001e03a85e503020b841a888348007002c001865f0cb2001c0e180090ce622bc2d885730b5e15642d685870b561794352817f01ae131c007866f00ea18643be80770f1201840318665039e065407a81010cea105c3148029029a047400f81af0d760784069400f801219cc00781c3115e16c42b985ad0c1a000433582af0966008433a84170c5219a417880330cee0f6c1cb8037002e00aa019c2f109660abc11782e28057070c45785af0ab200aa00bc0010cd6070c45785b10ae618a433482f1082e0abc2d6856b0b56184c352817f01ae01c403986c30e0a089433b83db072e1b8c1e38745062e005a010c0010cd6131c0808021113e086c01940218966000433582af05b2070c33988af0b6618142d785590b62035c27a86690ece0c8c18883170042018416b821d095e0f541ce805d04bd0086319817f00fa1f14020801306d207a42fa85f30a5216dc0838125089e059a007c1c3115e16bc2ac817f01ae003c33786190efa018433281cf0d7d003e1ec81c3115e16cc30285b10ae616bc2ac85ad0c1a16ac352817f01ae000433582af0966003c33a84170c5219a41f682f10cee0e5c010802b006f018440882d28057035c03c4021855e0f64038807300761b8c1a8831706fd005e0cc819700420292007c4b3000219ac15783d9098e0fcc1f3866904660a4c3b3863301d61204188835103c2102c176802b00e200363ed8664801305fc000866b098e145c19e84ef039e0004335833d0a2e131c3328009069a19ba003c4c7000219ac33c8515007a1964006837b001e073c00b80370cca19bc0038237007100f643488b4807301d406b834d03c606340bc819d0b361d6430c807b00c6010c1ad80810a8d001e28a84c7000e0d1c19b88a30b8a1d442318054800f13ac0538006806f040403381211145005e28a84c70966024419b88a30b8a118c2e5848b06ee0612007c37b0a2a196406b80010cd6131c1ec83f107d60fd433a86770cd20e5c007866f05f201d441782270216091400b84a7000e0c4419b88a30b8a0fdc23184ed039e19941a681e302ee060424785bf0bfe0a241be823f041e0d4a00bc66f00ea089c122882f0212042c1bd8515000219ac263803d0302155430c806100c61ffc29485c50a6a1c1c05788a306f2172a007c515098e12cc0488347066e228c2e284630b9613b42858377039e00dc0c2805e801b0004339814100321f3c06b81c303c6063436e400b8006197c32c867d008e19d4006841f0386035c000817f0eae082436c85ad064a0cac18d85870d5a19cc42080190b9e002c2c281e903d614c400f814d029203dc095400d8cfa011c33a865f083e000c32c81c30cf2003c19284e30c8a190c2da860511c207840f1866509a6003433b84b108ca144c1a880d8801b000c32f867d008e19d40078659083e0c940e184e30c8a16d447081e30cca035c36c817902fa1fc429b85d503c214d432186050c82183c29c81770cf200041de8397002e003401c80750c3201ec03180428073134c33c866f06de12cc2578039007e023c23183a2807f0d44280838105120a6424682610806111a01cc4b30cf21434285835106ea118c1c088e904bd00361cb841f064a070c27186410c1e191429c80d70db205e40be83dd04ba003413b83a701ee08ec3bc807a802f0f641fa83a7075219a410980f70a51003e33c8659000219ac27a867310e6005c007867708ca1a4c018802d04620a7417a873f018a00e407484cf019500b623284b10e9218f41e9871f095205cc016403188ca12c41b884410b9600c412f400f8cb2005c27a88730ce619e4000866b077a003c334829d05ea00bc11a801d027a0cc408b879a805f12cc1b8803f0b9603a2007c397077a00043398019083e070c06b823707ba08cc006804f001e078c3fe804a801f0f744178105044e06042aa85ab0c1601ec100825d001e1e8a00bc0010ce6006433c80d7008a0fac1fa86650cee19a4119804f07b220bc084810b044e) (q (ReplayFast.packedGroup 3 0x5a42b586ad001a19cc290818900160004335813300c21e2c33284bf031a069440d8659064a018c271819b07f603cc0b08630801703f40058665097e06340d2811d1036196419280a509c6006c2058150801b00043358025040a16ac35280fd0032007c0064009800219ac00180fd0041001e000866b0006001c26381d910ca22d2003c0030012001c33e86790cde01d4000866b01fa009440d865901ae008410285ad0b5e1ab42ac85970eea009c0c78419081a207c348806300f1002e07e801e800f000c23780090cde19f4000866b01fa00940058675000e128c258881b0cee08d432c800f0cd2005c0c4829d05ea) (ReplayFast.packedGroup 1 0x2867f00060004335800703b2222a003c003000e0004015866a800f001c00180090cfa000433580fd004a08142d585ad0d4a)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok1955170 : (runProg 6 (evenMask 217) (s1955170,get4 s1955170 0) p1955170).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.H1 := by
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
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z360 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z451 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z659 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z670 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z674 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z728 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1013 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1014 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1024 := (m.upC 20 0 [21, 22, 16] (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1091 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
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
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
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
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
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
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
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
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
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
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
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
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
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
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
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
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3332 := (m.bitC 1 2 (by decide))
  have Z3338 := (m.bitC 1 5 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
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
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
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
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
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
  have Z3933 := (m.pairC 2 0 59 0 (by decide))
  have Z3957 := (m.pairC 11 0 59 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
  have Z3973 := (m.pairC 13 0 47 0 (by decide))
  have Z3977 := (m.pairC 13 0 59 0 (by decide))
  have Z3978 := (m.pairC 13 0 61 0 (by decide))
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
  have Z4014 := (m.pairC 21 0 59 0 (by decide))
  have Z4015 := (m.pairC 21 0 61 0 (by decide))
  have Z4047 := (m.pairC 26 0 59 0 (by decide))
  have Z4057 := (m.pairC 28 0 42 0 (by decide))
  have Z4062 := (m.pairC 28 0 59 0 (by decide))
  have Z4063 := (m.pairC 28 0 61 0 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4126 := (m.pairC 38 0 59 0 (by decide))
  have Z4127 := (m.pairC 38 1 59 0 (by decide))
  have Z4137 := (m.pairC 41 0 59 0 (by decide))
  have Z4143 := (m.pairC 42 0 55 0 (by decide))
  have Z4144 := (m.pairC 42 0 59 0 (by decide))
  have Z4145 := (m.pairC 42 0 61 0 (by decide))
  have Z4150 := (m.pairC 47 0 59 0 (by decide))
  have Z4155 := (m.pairC 49 0 59 0 (by decide))
  have Z4159 := (m.pairC 50 0 59 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  intro h44 h58 h59 h64 h73 h84 h90 h92 h122 h188
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u73 := posOk (f:=f) (i:=73) ((cell (p:=z) (x:=8) (s:=1) (by decide) (by decide)).mpr h73)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := negOk (f:=f) (i:=188) (fun eq => h188 ((endpointIff z 59 (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u66 := (R u73 (R u65 Z21 65) 73)
  have u67 := (R u73 (R u65 Z25 65) 73)
  have u81 := (R u73 (R u65 Z31 65) 73)
  have u97 := (R u73 (R u65 Z32 65) 73)
  have u7 := Z300
  have u71 := Z301
  have u9 := (R u73 Z387 73)
  have u20 := (R u84 Z970 84)
  have u26 := (R u90 Z1288 90)
  have u28 := (R u92 Z1394 92)
  have u91 := (R u92 (R u90 (R u84 Z1422 84) 90) 92)
  have u96 := (R u92 (R u90 (R u84 Z1431 84) 90) 92)
  have u76 := (R u92 (R u90 (R u84 Z1434 84) 90) 92)
  have u124 := (R u92 (R u90 (R u84 Z1435 84) 90) 92)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u60 := (R (R (R (R (R (R Z3075 u28 28) u44 44) u58 58) u59 59) u64 64) u188 188)
  have u5 := Z3893
  have u69 := Z3894
  have u3 := (R (R Z3933 u60 60) u124 124)
  have u12 := (R (R (R Z3957 u60 60) u76 76) u124 124)
  have u27 := (R (R (R Z4047 u60 60) u91 91) u124 124)
  have u32 := (R (R (R Z4076 u60 60) u96 96) u124 124)
  have u33 := (R (R Z4097 u60 60) u124 124)
  have u39 := (R (R Z4126 u60 60) u124 124)
  have u103 := (R (R Z4127 u60 60) u124 124)
  have u89 := (R u121 (R u90 (R u73 Z1271 73) 90) 121)
  have good : Claims4 f s1955170 := ⟨⟨⟨⟨⟨(R (R (R (R (R u1 Z18 1) u3 3) u5 5) u9 9) u33 33),(R u32 (R Z1627 u28 28) 32),(R u101 Z2729 101),Z3759⟩,⟨Z602,(R u101 Z1937 101),(R Z2885 u64 64),Z602⟩,⟨(R u90 (R u84 Z905 84) 90),(R u37 Z2285 37),Z3245,(R u90 (R u84 Z905 84) 90)⟩,⟨(R u32 Z1202 32),(R Z2459 u64 64),Z3521,(R u32 Z1202 32)⟩⟩,⟨⟨Z264,(R (R Z1761 u66 66) u97 97),Z2773,Z3823⟩,⟨Z675,Z2057,(R (R (R u57 Z2929 57) u58 58) u59 59),Z675⟩,⟨Z1025,Z2342,(R (R Z3316 u96 96) u124 124),Z1025⟩,⟨(R (R (R u27 Z1366 27) u28 28) u59 59),(R u121 Z2525 121),Z3591,(R (R (R u27 Z1366 27) u28 28) u59 59)⟩⟩,⟨⟨(R u7 Z339 7),Z1841,Z2798,Z3876⟩,⟨(R u71 Z736 71),(R (R Z2140 u44 44) u58 58),(R u57 Z3116 57),(R u71 Z736 71)⟩,⟨Z1092,Z2369,Z3372,Z1092⟩,⟨Z1510,Z2613,Z3654,Z1510⟩⟩,⟨⟨Z440,Z1905,Z2833,Z4015⟩,⟨(R u32 (R u12 Z777 12) 32),(R (R Z2195 u44 44) u59 59),(R Z3183 u58 58),(R u32 (R u12 Z777 12) 32)⟩,⟨(R u7 Z1141 7),Z2398,Z3443,(R u7 Z1141 7)⟩,⟨Z1553,Z2659,Z3713,Z1553⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R u32 (R Z1632 u28 28) 32) u64 64),Z2748,Z3764⟩,⟨Z628,Z2011,Z2906,Z628⟩,⟨(R u27 Z932 27),(R u101 Z2307 101),Z3258,(R u27 Z932 27)⟩,⟨(R u84 Z1221 84),Z2473,Z3540,(R u84 Z1221 84)⟩⟩,⟨⟨(R Z272 u5 5),(R (R (R Z1787 u3 3) u33 33) u39 39),Z2783,Z3829⟩,⟨Z701,(R u57 Z2067 57),(R u121 Z2939 121),Z701⟩,⟨(R Z1046 u5 5),Z2348,Z3322,(R Z1046 u5 5)⟩,⟨Z1471,(R Z2563 u58 58),Z3613,Z1471⟩⟩,⟨⟨(R u7 Z344 7),Z1846,Z2806,Z3881⟩,⟨(R u71 Z748 71),Z2156,(R u121 Z3136 121),(R u71 Z748 71)⟩,⟨Z1100,Z2373,Z3384,Z1100⟩,⟨(R Z1525 u26 26),(R Z2620 u59 59),Z3665,(R Z1525 u26 26)⟩⟩,⟨⟨Z458,(R u37 Z1909 37),Z2843,(R (R Z4111 u60 60) u124 124)⟩,⟨(R (R Z805 u76 76) u96 96),Z2220,Z3204,(R (R Z805 u76 76) u96 96)⟩,⟨(R u71 Z1163 71),(R Z2408 u39 39),Z3451,(R u71 Z1163 71)⟩,⟨(R u32 (R u27 Z1558 27) 32),Z2679,Z3719,(R u32 (R u27 Z1558 27) 32)⟩⟩⟩,⟨⟨⟨(R u12 Z152 12),Z1726,Z2762,Z3783⟩,⟨(R u73 Z638 73),Z2026,Z2910,(R u73 Z638 73)⟩,⟨(R u92 (R u84 Z1007 84) 92),Z2329,Z3262,(R u92 (R u84 Z1007 84) 92)⟩,⟨(R u57 Z1253 57),Z2485,Z3550,(R u57 Z1253 57)⟩⟩,⟨⟨(R (R Z298 u66 66) u69 69),(R (R (R Z1813 u67 67) u97 97) u103 103),Z2790,Z3841⟩,⟨(R u7 Z710 7),(R u121 Z2096 121),(R u121 Z3036 121),(R u7 Z710 7)⟩,⟨(R (R Z1072 u69 69) u81 81),Z2356,Z3328,(R (R Z1072 u69 69) u81 81)⟩,⟨(R Z1496 u89 89),Z2573,Z3617,(R Z1496 u89 89)⟩⟩,⟨⟨(R u71 Z367 71),Z1868,Z2811,Z3885⟩,⟨(R u32 (R u12 Z764 12) 32),(R Z2166 u122 122),(R u121 Z3143 121),(R u32 (R u12 Z764 12) 32)⟩,⟨Z1125,Z2382,Z3390,Z1125⟩,⟨Z1534,Z2642,Z3672,Z1534⟩⟩,⟨⟨Z493,(R u37 Z1913 37),Z2860,Z4145⟩,⟨(R u1 Z814 1),Z2251,(R Z3209 u122 122),(R u1 Z814 1)⟩,⟨(R u71 Z1172 71),Z2414,Z3465,(R u71 Z1172 71)⟩,⟨(R u27 Z1565 27),(R u84 Z2686 84),Z3746,(R u27 Z1565 27)⟩⟩⟩,⟨⟨⟨(R u84 Z186 84),Z1750,Z2767,Z3791⟩,⟨Z659,(R Z2034 u39 39),(R u57 Z2925 57),Z659⟩,⟨(R u92 (R u84 Z1014 84) 92),Z2335,Z3298,(R u92 (R u84 Z1014 84) 92)⟩,⟨(R u27 Z1358 27),(R u57 Z2493 57),Z3577,(R u27 Z1358 27)⟩⟩,⟨⟨(R (R u71 (R (R Z333 u67 67) u69 69) 71) u103 103),Z1828,Z2794,Z3868⟩,⟨(R u7 Z722 7),(R u121 (R u73 Z2109 73) 121),(R u57 Z3106 57),(R u7 Z722 7)⟩,⟨Z1083,Z2365,Z3339,Z1083⟩,⟨(R u32 Z1502 32),(R Z2592 u122 122),Z3644,(R u32 Z1502 32)⟩⟩,⟨⟨(R u73 (R u65 Z415 65) 73),(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u39 39),Z2821,(R (R Z3977 u60 60) u124 124)⟩,⟨(R u12 Z771 12),Z2170,Z3158,(R u12 Z771 12)⟩,⟨(R u7 Z1132 7),Z2388,Z3434,(R u7 Z1132 7)⟩,⟨(R u90 Z1544 90),Z2647,Z3696,(R u90 Z1544 90)⟩⟩,⟨⟨(R (R (R u12 Z569 12) u28 28) u44 44),(R u101 Z1933 101),(R Z2880 u64 64),(R (R Z4162 u60 60) u124 124)⟩,⟨Z883,(R (R Z2274 u76 76) u124 124),(R (R Z3233 u59 59) u64 64),Z883⟩,⟨(R u32 Z1184 32),(R Z2430 u103 103),Z3501,(R u32 Z1184 32)⟩,⟨Z1594,(R u37 Z2703 37),Z3755,Z1594⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),(R (R u32 (R Z1628 u28 28) 32) u64 64),(R u101 Z2732 101),Z3761⟩,⟨Z609,(R u101 Z1939 101),Z2886,Z609⟩,⟨(R u90 Z908 90),(R u37 Z2291 37),Z3247,(R u90 Z908 90)⟩,⟨(R Z1205 u20 20),(R (R Z2460 u44 44) u64 64),Z3524,(R Z1205 u20 20)⟩⟩,⟨⟨Z267,(R (R Z1763 u66 66) u97 97),Z2776,Z3824⟩,⟨Z676,(R Z2059 u103 103),(R u121 Z2935 121),Z676⟩,⟨Z1028,Z2344,Z3318,Z1028⟩,⟨Z1447,(R (R Z2537 u81 81) u97 97),Z3593,Z1447⟩⟩,⟨⟨(R u7 Z340 7),(R Z1842 u44 44),Z2799,Z3878⟩,⟨(R u71 Z739 71),(R (R Z2141 u44 44) u58 58),(R u57 Z3117 57),(R u71 Z739 71)⟩,⟨Z1097,Z2370,Z3373,Z1097⟩,⟨(R u32 Z1514 32),(R Z2615 u59 59),Z3656,(R u32 Z1514 32)⟩⟩,⟨⟨(R u12 Z451 12),(R u37 Z1906 37),Z2834,Z4057⟩,⟨(R u32 Z778 32),Z2217,(R (R Z3184 u58 58) u64 64),(R u32 Z778 32)⟩,⟨(R u7 Z1145 7),Z2401,Z3445,(R u7 Z1145 7)⟩,⟨(R u32 (R u27 Z1554 27) 32),(R (R Z2673 u20 20) u60 60),Z3715,(R u32 (R u27 Z1554 27) 32)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z1712,Z2753,Z3775⟩,⟨(R u73 Z631 73),Z2022,Z2907,(R u73 Z631 73)⟩,⟨(R u27 Z935 27),(R u101 Z2310 101),Z3259,(R u27 Z935 27)⟩,⟨(R u84 Z1227 84),Z2482,Z3545,(R u84 Z1227 84)⟩⟩,⟨⟨Z287,(R (R (R Z1788 u3 3) u33 33) u39 39),Z2784,Z3830⟩,⟨Z702,(R u57 Z2070 57),(R u121 Z2940 121),Z702⟩,⟨(R Z1049 u5 5),Z2349,Z3324,(R Z1049 u5 5)⟩,⟨Z1473,(R Z2565 u58 58),Z3614,Z1473⟩⟩,⟨⟨Z360,Z1849,Z2807,Z3882⟩,⟨(R u71 Z751 71),Z2158,(R u121 Z3137 121),(R u71 Z751 71)⟩,⟨Z1101,Z2374,Z3385,Z1101⟩,⟨(R u90 Z1531 90),Z2621,Z3666,(R u90 Z1531 90)⟩⟩,⟨⟨(R u90 (R u73 Z472 73) 90),(R u37 Z1910 37),(R Z2855 u103 103),(R (R Z4137 u60 60) u124 124)⟩,⟨(R (R Z807 u76 76) u96 96),Z2221,(R Z3205 u122 122),(R (R Z807 u76 76) u96 96)⟩,⟨(R u71 Z1165 71),Z2409,Z3452,(R u71 Z1165 71)⟩,⟨(R u32 (R u27 Z1559 27) 32),(R u84 Z2680 84),Z3721,(R u32 (R u27 Z1559 27) 32)⟩⟩⟩,⟨⟨⟨(R u12 Z156 12),Z1728,Z2764,Z3784⟩,⟨Z641,Z2028,Z2911,Z641⟩,⟨(R u92 (R u84 Z1010 84) 92),Z2330,Z3263,(R u92 (R u84 Z1010 84) 92)⟩,⟨(R u92 (R u90 Z1328 90) 92),Z2487,Z3572,(R u92 (R u90 Z1328 90) 92)⟩⟩,⟨⟨(R (R u7 (R (R Z317 u3 3) u5 5) 7) u39 39),(R (R (R Z1814 u67 67) u97 97) u103 103),Z2791,Z3854⟩,⟨(R u7 Z716 7),(R u121 (R u73 Z2100 73) 121),(R u121 Z3037 121),(R u7 Z716 7)⟩,⟨Z1076,Z2358,Z3331,Z1076⟩,⟨(R Z1498 u89 89),(R Z2588 u122 122),Z3618,(R Z1498 u89 89)⟩⟩,⟨⟨(R u71 Z368 71),Z1869,Z2813,Z3886⟩,⟨(R u12 Z765 12),(R Z2167 u122 122),(R u121 Z3144 121),(R u12 Z765 12)⟩,⟨Z1127,Z2383,Z3397,Z1127⟩,⟨Z1535,Z2643,Z3675,Z1535⟩⟩,⟨⟨(R u27 (R u12 Z499 12) 27),(R u37 Z1915 37),Z2862,(R (R Z4150 u60 60) u124 124)⟩,⟨(R u1 Z823 1),Z2254,(R Z3210 u122 122),(R u1 Z823 1)⟩,⟨(R u71 Z1174 71),Z2418,Z3467,(R u71 Z1174 71)⟩,⟨(R u27 Z1566 27),(R u84 Z2689 84),Z3752,(R u27 Z1566 27)⟩⟩⟩,⟨⟨⟨Z247,Z1752,Z2768,Z3795⟩,⟨Z670,Z2051,(R u57 Z2926 57),Z670⟩,⟨(R u84 Z1019 84),Z2339,Z3304,(R u84 Z1019 84)⟩,⟨(R (R (R u27 Z1363 27) u28 28) u59 59),(R u57 Z2497 57),Z3578,(R (R (R u27 Z1363 27) u28 28) u59 59)⟩⟩,⟨⟨Z334,Z1831,Z2795,Z3873⟩,⟨(R u7 Z723 7),Z2117,(R u57 Z3110 57),(R u7 Z723 7)⟩,⟨Z1088,Z2366,Z3351,Z1088⟩,⟨(R u32 Z1503 32),(R Z2593 u122 122),Z3645,(R u32 Z1503 32)⟩⟩,⟨⟨(R u73 (R u65 Z418 65) 73),(R u101 Z1892 101),Z2824,Z3978⟩,⟨(R u32 Z774 32),(R (R Z2191 u44 44) u59 59),(R (R Z3179 u58 58) u64 64),(R u32 Z774 32)⟩,⟨(R u7 Z1135 7),Z2389,Z3436,(R u7 Z1135 7)⟩,⟨(R u90 Z1545 90),Z2648,Z3707,(R u90 Z1545 90)⟩⟩,⟨⟨(R (R (R u12 Z571 12) u28 28) u44 44),(R u101 Z1934 101),(R Z2881 u64 64),Z4163⟩,⟨(R (R Z885 u20 20) u26 26),(R (R Z2275 u76 76) u124 124),(R (R Z3234 u59 59) u64 64),(R (R Z885 u20 20) u26 26)⟩,⟨(R u32 Z1191 32),Z2435,Z3503,(R u32 Z1191 32)⟩,⟨Z1595,(R u37 Z2710 37),Z3756,Z1595⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),(R (R u32 (R Z1629 u28 28) 32) u64 64),(R u101 Z2736 101),Z3762⟩,⟨(R (R Z621 u5 5) u9 9),(R u101 Z1940 101),Z2887,(R (R Z621 u5 5) u9 9)⟩,⟨Z917,(R u37 Z2294 37),Z3252,Z917⟩,⟨(R u84 Z1215 84),(R (R Z2461 u44 44) u64 64),Z3525,(R u84 Z1215 84)⟩⟩,⟨⟨(R Z269 u5 5),Z1765,Z2780,Z3825⟩,⟨Z678,(R Z2060 u103 103),(R u121 Z2936 121),Z678⟩,⟨Z1030,Z2345,Z3319,Z1030⟩,⟨Z1469,Z2541,Z3596,Z1469⟩⟩,⟨⟨(R u7 Z341 7),(R Z1843 u44 44),Z2802,Z3879⟩,⟨(R u71 Z740 71),(R Z2142 u58 58),(R u57 Z3118 57),(R u71 Z740 71)⟩,⟨Z1098,Z2371,Z3380,Z1098⟩,⟨(R u32 Z1515 32),(R Z2616 u59 59),Z3661,(R u32 Z1515 32)⟩⟩,⟨⟨(R u12 Z453 12),(R u37 Z1907 37),Z2837,(R (R Z4062 u60 60) u124 124)⟩,⟨Z788,Z2218,Z3194,Z788⟩,⟨(R u7 Z1148 7),(R Z2404 u39 39),Z3446,(R u7 Z1148 7)⟩,⟨(R u32 Z1556 32),Z2674,Z3716,(R u32 Z1556 32)⟩⟩⟩,⟨⟨⟨Z61,Z1723,Z2755,Z3776⟩,⟨Z635,Z2023,Z2908,Z635⟩,⟨(R (R Z940 u3 3) u20 20),(R u101 Z2311 101),Z3260,(R (R Z940 u3 3) u20 20)⟩,⟨(R u57 (R u27 Z1248 27) 57),Z2483,Z3546,(R u57 (R u27 Z1248 27) 57)⟩⟩,⟨⟨Z293,(R (R (R Z1791 u3 3) u33 33) u39 39),Z2786,Z3833⟩,⟨Z703,(R u57 Z2076 57),(R u121 Z2942 121),Z703⟩,⟨Z1051,Z2351,Z3325,Z1051⟩,⟨Z1476,(R Z2566 u58 58),Z3615,Z1476⟩⟩,⟨⟨(R u71 Z362 71),Z1852,Z2808,Z3883⟩,⟨Z758,Z2161,(R u121 Z3138 121),Z758⟩,⟨Z1102,Z2375,Z3386,Z1102⟩,⟨(R u90 Z1532 90),Z2633,Z3668,(R u90 Z1532 90)⟩⟩,⟨⟨(R u90 (R u73 Z476 73) 90),(R u37 Z1911 37),(R Z2858 u103 103),Z4143⟩,⟨(R (R Z809 u76 76) u96 96),Z2222,(R Z3206 u122 122),(R (R Z809 u76 76) u96 96)⟩,⟨(R u71 Z1169 71),Z2411,Z3454,(R u71 Z1169 71)⟩,⟨(R u32 (R u27 Z1560 27) 32),(R u84 Z2683 84),Z3722,(R u32 (R u27 Z1560 27) 32)⟩⟩⟩,⟨⟨⟨(R u12 Z159 12),Z1729,Z2765,Z3787⟩,⟨(R u73 Z644 73),Z2029,(R u57 Z2923 57),(R u73 Z644 73)⟩,⟨(R u92 (R u84 Z1011 84) 92),Z2332,Z3292,(R u92 (R u84 Z1011 84) 92)⟩,⟨(R (R u90 (R Z1339 u89 89) 90) u122 122),Z2488,Z3574,(R (R u90 (R Z1339 u89 89) 90) u122 122)⟩⟩,⟨⟨(R u71 Z320 71),(R (R (R Z1817 u67 67) u97 97) u103 103),Z2792,Z3861⟩,⟨(R u7 Z719 7),(R u121 Z2102 121),(R u121 Z3039 121),(R u7 Z719 7)⟩,⟨Z1077,Z2359,Z3332,Z1077⟩,⟨(R Z1499 u89 89),(R Z2589 u122 122),Z3619,(R Z1499 u89 89)⟩⟩,⟨⟨(R u71 Z370 71),Z1870,Z2815,Z3961⟩,⟨(R u32 Z768 32),(R Z2168 u122 122),(R u121 Z3149 121),(R u32 Z768 32)⟩,⟨Z1128,Z2385,Z3432,Z1128⟩,⟨Z1536,Z2645,Z3689,Z1536⟩⟩,⟨⟨(R u27 (R u12 Z503 12) 27),Z1931,Z2863,(R (R Z4155 u60 60) u124 124)⟩,⟨Z864,Z2260,Z3211,Z864⟩,⟨(R u71 Z1175 71),Z2420,Z3495,(R u71 Z1175 71)⟩,⟨Z1568,(R u84 Z2692 84),Z3753,Z1568⟩⟩⟩,⟨⟨⟨Z259,Z1755,Z2770,Z3816⟩,⟨Z673,Z2054,(R u57 Z2927 57),Z673⟩,⟨Z1023,Z2340,(R (R Z3313 u96 96) u124 124),Z1023⟩,⟨(R (R (R u27 Z1364 27) u28 28) u59 59),(R u121 Z2516 121),Z3579,(R (R (R u27 Z1364 27) u28 28) u59 59)⟩⟩,⟨⟨(R u7 Z335 7),Z1837,Z2796,Z3874⟩,⟨Z728,Z2135,(R u57 Z3111 57),Z728⟩,⟨Z1090,Z2367,Z3353,Z1090⟩,⟨(R u32 Z1504 32),Z2594,Z3651,(R u32 Z1504 32)⟩⟩,⟨⟨(R u73 (R u65 Z424 65) 73),(R u101 Z1901 101),(R Z2829 u39 39),Z4001⟩,⟨(R u32 (R u12 Z775 12) 32),(R (R Z2193 u44 44) u59 59),(R (R Z3180 u58 58) u64 64),(R u32 (R u12 Z775 12) 32)⟩,⟨(R u7 Z1137 7),Z2392,Z3437,(R u7 Z1137 7)⟩,⟨Z1546,Z2650,Z3708,Z1546⟩⟩,⟨⟨(R (R (R u12 Z572 12) u28 28) u44 44),(R u101 Z1935 101),(R Z2883 u64 64),(R (R Z4165 u60 60) u124 124)⟩,⟨(R u90 (R u84 Z901 84) 90),Z2276,(R (R Z3236 u59 59) u64 64),(R u90 (R u84 Z901 84) 90)⟩,⟨(R u32 Z1196 32),(R Z2457 u44 44),Z3505,(R u32 Z1196 32)⟩,⟨(R (R Z1600 u91 91) u96 96),(R u37 Z2716 37),Z3757,(R (R Z1600 u91 91) u96 96)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),(R (R u32 (R Z1631 u28 28) 32) u64 64),(R u101 Z2742 101),Z3763⟩,⟨(R (R Z625 u5 5) u9 9),Z1957,Z2888,(R (R Z625 u5 5) u9 9)⟩,⟨(R u27 Z928 27),(R u101 Z2304 101),Z3253,(R u27 Z928 27)⟩,⟨(R u84 Z1220 84),Z2464,Z3528,(R u84 Z1220 84)⟩⟩,⟨⟨(R Z270 u5 5),Z1773,Z2781,Z3827⟩,⟨Z679,Z2064,(R u121 Z2937 121),Z679⟩,⟨Z1032,Z2346,Z3321,Z1032⟩,⟨Z1470,(R Z2562 u58 58),Z3604,Z1470⟩⟩,⟨⟨(R u7 Z342 7),(R Z1844 u44 44),Z2804,Z3880⟩,⟨(R u71 Z745 71),(R (R Z2143 u44 44) u58 58),(R u121 Z3132 121),(R u71 Z745 71)⟩,⟨Z1099,Z2372,Z3382,Z1099⟩,⟨(R u32 Z1516 32),(R Z2618 u59 59),Z3663,(R u32 Z1516 32)⟩⟩,⟨⟨(R u12 Z455 12),(R u37 Z1908 37),Z2841,Z4063⟩,⟨Z799,Z2219,Z3198,Z799⟩,⟨Z1151,(R Z2406 u39 39),Z3449,Z1151⟩,⟨(R u32 Z1557 32),(R u84 Z2677 84),Z3718,(R u32 Z1557 32)⟩⟩⟩,⟨⟨⟨Z141,Z1724,Z2758,Z3778⟩,⟨(R u73 Z637 73),Z2025,Z2909,(R u73 Z637 73)⟩,⟨(R (R (R Z969 u67 67) u81 81) u91 91),Z2325,Z3261,(R (R (R Z969 u67 67) u81 81) u91 91)⟩,⟨(R u57 (R u27 Z1250 27) 57),Z2484,Z3547,(R u57 (R u27 Z1250 27) 57)⟩⟩,⟨⟨(R (R Z295 u66 66) u69 69),Z1799,Z2788,Z3835⟩,⟨Z705,(R u121 Z2093 121),(R (R u121 (R Z2945 u89 89) 121) u122 122),Z705⟩,⟨Z1058,Z2353,Z3327,Z1058⟩,⟨(R Z1495 u89 89),(R Z2567 u58 58),Z3616,(R Z1495 u89 89)⟩⟩,⟨⟨(R u71 Z365 71),Z1867,Z2810,Z3884⟩,⟨(R u12 Z759 12),(R Z2164 u122 122),(R u121 Z3142 121),(R u12 Z759 12)⟩,⟨Z1124,Z2377,Z3388,Z1124⟩,⟨(R u90 Z1533 90),Z2641,Z3670,(R u90 Z1533 90)⟩⟩,⟨⟨(R u90 Z485 90),(R u37 Z1912 37),Z2859,(R (R Z4144 u60 60) u124 124)⟩,⟨(R (R Z810 u76 76) u96 96),Z2250,(R Z3207 u122 122),(R (R Z810 u76 76) u96 96)⟩,⟨(R u71 Z1171 71),Z2412,Z3458,(R u71 Z1171 71)⟩,⟨(R u32 Z1562 32),Z2685,Z3724,(R u32 Z1562 32)⟩⟩⟩,⟨⟨⟨(R (R Z164 u3 3) u20 20),Z1732,Z2766,Z3789⟩,⟨Z652,Z2031,(R u57 Z2924 57),Z652⟩,⟨(R u92 (R u84 Z1013 84) 92),Z2333,Z3293,(R u92 (R u84 Z1013 84) 92)⟩,⟨(R u27 Z1355 27),(R u57 Z2490 57),Z3575,(R u27 Z1355 27)⟩⟩,⟨⟨(R u71 Z321 71),Z1818,Z2793,Z3866⟩,⟨(R u7 Z720 7),(R u121 (R u73 Z2106 73) 121),Z3105,(R u7 Z720 7)⟩,⟨Z1080,Z2361,Z3338,Z1080⟩,⟨Z1500,(R Z2591 u122 122),Z3620,Z1500⟩⟩,⟨⟨Z386,(R u37 Z1885 37),Z2817,Z3973⟩,⟨(R u32 (R u12 Z770 12) 32),(R Z2169 u122 122),(R u121 Z3150 121),(R u32 (R u12 Z770 12) 32)⟩,⟨Z1129,Z2386,Z3433,Z1129⟩,⟨(R u90 Z1543 90),Z2646,Z3690,(R u90 Z1543 90)⟩⟩,⟨⟨(R u27 Z512 27),(R u101 Z1932 101),Z2869,(R (R Z4159 u60 60) u124 124)⟩,⟨Z871,(R (R Z2272 u76 76) u124 124),Z3225,Z871⟩,⟨Z1182,Z2427,Z3500,Z1182⟩,⟨Z1569,Z2700,Z3754,Z1569⟩⟩⟩,⟨⟨⟨Z261,(R (R Z1760 u66 66) u97 97),Z2771,Z3820⟩,⟨Z674,Z2056,(R u57 Z2928 57),Z674⟩,⟨Z1024,Z2341,(R (R Z3315 u96 96) u124 124),Z1024⟩,⟨(R (R (R u27 Z1365 27) u28 28) u59 59),(R u121 Z2519 121),Z3589,(R (R (R u27 Z1365 27) u28 28) u59 59)⟩⟩,⟨⟨(R u7 Z338 7),(R Z1839 u44 44),Z2797,Z3875⟩,⟨(R u71 Z733 71),(R (R Z2138 u44 44) u58 58),(R u57 Z3112 57),(R u71 Z733 71)⟩,⟨Z1091,Z2368,Z3359,Z1091⟩,⟨Z1508,Z2601,Z3652,Z1508⟩⟩,⟨⟨(R (R u73 Z436 73) u89 89),(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u103 103),(R Z2830 u39 39),(R (R Z4014 u60 60) u124 124)⟩,⟨(R u12 Z776 12),(R (R Z2194 u44 44) u59 59),(R (R Z3181 u58 58) u64 64),(R u12 Z776 12)⟩,⟨(R u7 Z1139 7),Z2394,Z3439,(R u7 Z1139 7)⟩,⟨(R Z1550 u96 96),Z2653,Z3710,(R Z1550 u96 96)⟩⟩,⟨⟨Z599,(R u101 Z1936 101),(R Z2884 u64 64),(R (R Z4166 u60 60) u124 124)⟩,⟨(R u84 Z903 84),(R u37 Z2278 37),(R Z3237 u59 59),(R u84 Z903 84)⟩,⟨(R u32 Z1197 32),(R (R Z2458 u44 44) u64 64),Z3506,(R u32 Z1197 32)⟩,⟨(R (R Z1604 u91 91) u96 96),(R u37 Z2719 37),Z3758,(R (R Z1604 u91 91) u96 96)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p1955170 ok1955170)
