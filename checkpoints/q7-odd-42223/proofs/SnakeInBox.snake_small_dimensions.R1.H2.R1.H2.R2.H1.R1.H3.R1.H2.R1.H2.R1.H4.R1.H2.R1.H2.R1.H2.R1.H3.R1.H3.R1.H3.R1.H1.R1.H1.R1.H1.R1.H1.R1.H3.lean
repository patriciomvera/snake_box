import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1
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
private def s1453857 : Store4 := (node (node (node (node (node (lf 141839281831940) (lf 12953460909) (lf 140202833862875) (lf 3490121)) (node (lf 14161207443) (lf 12953575599) (lf 109412288176133265261609002) (lf 102265050841116)) (node (lf 102815008792731) (lf 6241787981) (lf 13651140118577370775602) (lf 102815008792731)) (node (lf 15369347237) (lf 999917878962077846) (lf 141304359002353) (lf 15369347237))) (node (node (lf 13221666949) (lf 16376045732) (lf 8302034753247350751392) (lf 3539287)) (node (lf 99516339626131) (lf 140750441922720) (lf 139104396091627) (lf 1523770)) (node (lf 10805829787) (lf 62128917192781) (lf 8523800663) (lf 10805829787)) (node (lf 11879637157) (lf 123709622493385) (lf 3227907) (lf 11879637157))) (node (node (lf 95117487743109) (lf 137451705688234) (lf 13134568226422340206628) (lf 3506535)) (node (lf 1237015) (lf 125907840311429) (lf 69826572574823) (lf 131956697071716)) (node (lf 53330676293649) (lf 6107619411) (lf 2072701) (lf 53330676293649)) (node (lf 102816082649251) (lf 9224371956933029675162) (lf 3424531) (lf 102816082649251))) (node (node (lf 9731940489) (lf 8389140533) (lf 1044962122311188646) (lf 3187075)) (node (lf 84628054252200188107194376) (lf 99135754527527676485877768) (lf 111225898279995991730552880) (lf 84628054252200188107194376)) (node (lf 11208532131) (lf 8117540287063797563540) (lf 115457138711704186097745982) (lf 11208532131)) (node (lf 11745452199) (lf 139103322218709) (lf 3424565) (lf 11745452199)))) (node (node (node (lf 10872832132) (lf 132503030833297) (lf 1144037465621479582) (lf 3342667)) (node (lf 46730922074131) (lf 12819325087) (lf 16846282987) (lf 139648446742556)) (node (lf 981871590655615122) (lf 14027432133) (lf 2056419) (lf 981871590655615122)) (node (lf 99517413499013) (lf 48934106603593) (lf 141304358904001) (lf 99517413499013))) (node (node (lf 1188963496839159812) (lf 12752044182) (lf 7181492323) (lf 3440993)) (node (lf 99516339658901) (lf 46734412161093) (lf 139104396091621) (lf 116561655005256)) (node (lf 10671579287) (lf 123709085556881) (lf 8523833451) (lf 10671579287)) (node (lf 15637815463) (lf 1008925627905638600) (lf 3449251) (lf 15637815463))) (node (node (lf 112710479093893) (lf 4362559541) (lf 9003074085041039229092) (lf 3375473)) (node (lf 10671562903) (lf 1026932878649892996) (lf 69826438291503) (lf 2064508)) (node (lf 106113677910169) (lf 14295916691) (lf 141304224653533) (lf 106113677910169)) (node (lf 1417261) (lf 51133398294557) (lf 3326231) (lf 1417261))) (node (node (lf 10805715081) (lf 3557138461) (lf 62129454243941) (lf 3473789)) (node (lf 88520954929289) (lf 128107668906181) (lf 9445818464106941382832) (lf 88520954929289)) (node (lf 15235113123) (lf 9003002018649834291348) (lf 1153061709118554302) (lf 15235113123)) (node (lf 16040583343) (lf 139103322218653) (lf 3359035) (lf 16040583343)))) (node (node (node (lf 4630814725) (lf 3959857203) (lf 53332690051153) (lf 3473749)) (node (lf 46731190542357) (lf 9371810785588751483038) (lf 62129722712165) (lf 138550008840236)) (node (lf 720662262378037388) (lf 15906480325) (lf 16980549861) (lf 720662262378037388)) (node (lf 1368103) (lf 48934106505241) (lf 141304224555201) (lf 1368103))) (node (node (lf 10268778629) (lf 12752044182) (lf 15369789603) (lf 3391845)) (node (lf 117110136316053) (lf 55531042086981) (lf 139104127590573) (lf 1638472)) (node (lf 14966841503) (lf 132506252353681) (lf 17114833147) (lf 14966841503)) (node (lf 127554490237064) (lf 8255152219) (lf 3211529) (lf 127554490237064))) (node (node (lf 1302673) (lf 3959857197) (lf 9003074085041038983332) (lf 3482023)) (node (lf 14429708439) (lf 179226167279687) (lf 1080995317913796782) (lf 14429708439)) (node (lf 106113677893785) (lf 1744981) (lf 1153060609606910172) (lf 106113677893785)) (node (lf 8707655931444491223180) (lf 53332555702301) (lf 3490073) (lf 8707655931444491223180))) (node (node (lf 14027071633) (lf 69823350956091) (lf 15638257893) (lf 3408255)) (node (lf 972865490711134356) (lf 8560226109437932765320) (lf 974931) (lf 972865490711134356)) (node (lf 55528894341157) (lf 103367511405016791359471638) (lf 2105473) (lf 55528894341157)) (node (lf 62126769446957) (lf 139103053652125) (lf 3440961) (lf 62126769446957)))) (node (node (node (lf 10000375941) (lf 3557187621) (lf 106390194929469984315408416) (lf 3408215)) (node (lf 46732801122309) (lf 141300197744817) (lf 62129722662989) (lf 1474612)) (node (lf 990878240020267148) (lf 15906480269) (lf 16443547829) (lf 990878240020267148)) (node (lf 1433767) (lf 123709622509781) (lf 1157564758318907584) (lf 1433767))) (node (node (lf 13490069641) (lf 4228341787) (lf 1876069) (lf 3359079)) (node (lf 6641530511650192507012) (lf 117111478853765) (lf 9298240007368015970476) (lf 1753174)) (node (lf 53328528777241) (lf 1728595) (lf 17114816747) (lf 53328528777241)) (node (lf 102816082665643) (lf 16846151899) (lf 3260687) (lf 102816082665643))) (node (node (lf 2214731785) (lf 8389091373) (lf 108203214755541699262988326) (lf 3424627)) (node (lf 31338296188949) (lf 15436792007) (lf 62129856946257) (lf 31338296188949)) (node (lf 123705863905425) (lf 12544200349672429617172) (lf 69826975096895) (lf 123705863905425)) (node (lf 7449485359) (lf 123709890977949) (lf 3309873) (lf 7449485359))) (node (node (lf 82814444134824463330082835) (lf 12953575611) (lf 15638241481) (lf 3539327)) (node (lf 1269787) (lf 1794253) (lf 1007667) (lf 1269787)) (node (lf 15369281699) (lf 122609976533143) (lf 70927023743041) (lf 15369281699)) (node (lf 11879702701) (lf 69825498701911) (lf 3342663) (lf 11879702701))))) (node (node (node (node (lf 1204357) (lf 11879686289) (lf 123710025195679) (lf 3162443)) (node (lf 945840594210685075) (lf 12953575583) (lf 16040960235) (lf 105563585773596)) (node (lf 102814874558611) (lf 7315529805) (lf 2056437) (lf 102814874558611)) (node (lf 12148056197) (lf 999917328870719638) (lf 141304359002337) (lf 12148056197))) (node (node (lf 13221798021) (lf 16376045716) (lf 9445746397716005126304) (lf 3318163)) (node (lf 117108525670547) (lf 1153027620231053472) (lf 132507057873069) (lf 138550948364346)) (node (lf 10805829783) (lf 62128917192777) (lf 7986798679) (lf 10805829783)) (node (lf 11208532105) (lf 123709622493337) (lf 3252619) (lf 11208532105))) (node (node (lf 112709673787525) (lf 137451705688218) (lf 13134550210374361710628) (lf 3506539)) (node (lf 17044108140563) (lf 125908377182341) (lf 62129856897071) (lf 1867876)) (node (lf 88521357631641) (lf 5839151123) (lf 14020102025499227553884) (lf 88521357631641)) (node (lf 129205167055019) (lf 1810525) (lf 3522835) (lf 129205167055019))) (node (node (lf 10805715085) (lf 4362444829) (lf 1071984270166769830) (lf 3219847)) (node (lf 88520954929301) (lf 99135754527527676485861384) (lf 111225898279994892218925104) (lf 88520954929301)) (node (lf 11476967587) (lf 9003002018649834406036) (lf 115457138711701987074490430) (lf 11476967587)) (node (lf 12819226795) (lf 123709890928797) (lf 3473717) (lf 12819226795)))) (node (node (node (lf 1089541) (lf 12953460881) (lf 1144037465621446814) (lf 3375445)) (node (lf 29139004465171) (lf 17114325179) (lf 16040943787) (lf 98967589650476)) (node (lf 981886983952621714) (lf 14832771277) (lf 2056403) (lf 981886983952621714)) (node (lf 125906229502117) (lf 48934106603545) (lf 141304358772929) (lf 125906229502117))) (node (node (lf 1188989885118226436) (lf 1556646) (lf 6913024035) (lf 3490145)) (node (lf 117108525703317) (lf 55531042054213) (lf 139104396091597) (lf 117661166649416)) (node (lf 14966579355) (lf 132505178579089) (lf 8523833435) (lf 14966579355)) (node (lf 15637717129) (lf 1008925627905638552) (lf 3514795) (lf 15637717129))) (node (node (lf 112711552966797) (lf 4362559533) (lf 8707908163813707907236) (lf 3408241)) (node (lf 14429659287) (lf 1026937276964839556) (lf 13503521126143666995246) (lf 2080894)) (node (lf 123705863954585) (lf 14698602707) (lf 9445872513900345131228) (lf 123705863954585)) (node (lf 97318390292645) (lf 53332555767885) (lf 3375385) (lf 97318390292645))) (node (node (lf 11879456905) (lf 8389042221) (lf 57731273498697) (lf 3506557)) (node (lf 119307817394327) (lf 128106595131529) (lf 9445818463007429755056) (lf 119307817394327)) (node (lf 1017906985415508131) (lf 1761367) (lf 1153061709118423230) (lf 1017906985415508131)) (node (lf 1450033) (lf 139103053717709) (lf 3522875) (lf 1450033)))) (node (node (node (lf 10000343173) (lf 3557187619) (lf 106390194929471084095537232) (lf 3490133)) (node (lf 29138736029701) (lf 1581121) (lf 62129722712109) (lf 102266661453876)) (node (lf 8117288054694580748428) (lf 13758931085) (lf 16980549845) (lf 8117288054694580748428)) (node (lf 161631296610338) (lf 53332287332425) (lf 141303419248833) (lf 161631296610338))) (node (node (lf 13490004101) (lf 12752044182) (lf 15772475619) (lf 3424613)) (node (lf 99516339626117) (lf 55531042021381) (lf 130307497500845) (lf 117661971955796)) (node (lf 1318945) (lf 1080987069898653896) (lf 16980599019) (lf 1318945)) (node (lf 127555161342088) (lf 14967087323) (lf 3162383) (lf 127555161342088))) (node (node (lf 1433745) (lf 3959857181) (lf 1892455) (lf 3506545)) (node (lf 963857191877664914) (lf 127008023060679) (lf 1144046262788374702) (lf 963857191877664914)) (node (lf 106113677893777) (lf 12544200349672429731908) (lf 1139548161054703836) (lf 106113677893777)) (node (lf 1062946280693907596) (lf 68725987057693) (lf 3522841) (lf 1062946280693907596))) (node (node (lf 14027202705) (lf 69823350956079) (lf 16175145191) (lf 3441023)) (node (lf 972861642219094152) (lf 8560262138234951729288) (lf 974899) (lf 972861642219094152)) (node (lf 55528894275589) (lf 103367511432038939215052822) (lf 70927023841393) (lf 55528894275589)) (node (lf 62126769446929) (lf 1826911) (lf 3522881) (lf 62126769446929)))) (node (node (node (lf 11074117765) (lf 3825639461) (lf 141302345490649) (lf 3424599)) (node (lf 86321931657363) (lf 141300197744801) (lf 62129722662957) (lf 138550545711156)) (node (lf 990879889489035404) (lf 8707854109071898083468) (lf 16443416757) (lf 990879889489035404)) (node (lf 1892519) (lf 119311441764553) (lf 3162371) (lf 1892519))) (node (node (lf 13490135177) (lf 94905178124557991190806554) (lf 55531981545509) (lf 3408231)) (node (lf 7822122132367603810436) (lf 125907571875973) (lf 1957999) (lf 125359358771296)) (node (lf 53330676293661) (lf 5839167571) (lf 17114816699) (lf 53330676293661)) (node (lf 102815948431523) (lf 14967070875) (lf 3293455) (lf 102815948431523))) (node (node (lf 5435957257) (lf 8389091357) (lf 108203214782563847118569510) (lf 3506547)) (node (lf 31338296188937) (lf 1646665) (lf 62129856716849) (lf 31338296188937)) (node (lf 123708011454617) (lf 121510599237843) (lf 115457138711704186634747998) (lf 123708011454617)) (node (lf 11879702699) (lf 139103053766869) (lf 3326257) (lf 11879702699))) (node (node (lf 10134659219) (lf 106115691405487) (lf 16175145161) (lf 1245208)) (node (lf 32437539397651) (lf 1925325) (lf 811091) (lf 32437539397651)) (node (lf 99517413499043) (lf 999917878962176198) (lf 70927023611969) (lf 99517413499043)) (node (lf 132503030849709) (lf 53332690001951) (lf 3375433) (lf 132503030849709))))) (node (node (node (node (lf 1335429) (lf 16174686381) (lf 140202699612375) (lf 3195211)) (node (lf 1220629) (lf 17114341567) (lf 15906726115) (lf 1277980)) (node (lf 120409073885339) (lf 6241755205) (lf 2007267) (lf 120409073885339)) (node (lf 15369412773) (lf 1777753) (lf 141304359002305) (lf 15369412773))) (node (node (lf 7231862348606289805445) (lf 134152566636692) (lf 1859683) (lf 3375457)) (node (lf 117110136283283) (lf 140750441808032) (lf 139104127639781) (lf 1572928)) (node (lf 12819112095) (lf 62128917192721) (lf 2056315) (lf 12819112095)) (node (lf 15637733541) (lf 119311307448473) (lf 3326211) (lf 15637733541))) (node (node (lf 95118293082253) (lf 137451504222362) (lf 13134568226422339960868) (lf 3211631)) (node (lf 1252047977422446610) (lf 1026937276964864197) (lf 69826572574767) (lf 1884262)) (node (lf 106113677910173) (lf 14430150867) (lf 141304224768237) (lf 106113677910173)) (node (lf 1053937981860438178) (lf 53332555817045) (lf 3227927) (lf 1053937981860438178))) (node (node (lf 11879456909) (lf 8389140525) (lf 1071983720075411622) (lf 3416479)) (node (lf 84122774184073) (lf 119311039013063) (lf 141303419363561) (lf 84122774184073)) (node (lf 11476983971) (lf 9002984002601856041108) (lf 115457101795695841518534718) (lf 11476983971)) (node (lf 16040452267) (lf 139103322218701) (lf 3506485) (lf 16040452267)))) (node (node (node (lf 2483101701) (lf 16174817457) (lf 1144036915530088606) (lf 3391829)) (node (lf 46732801122323) (lf 17114325167) (lf 15772442795) (lf 102266124582956)) (node (lf 1286173) (lf 15906513101) (lf 1859795) (lf 1286173)) (node (lf 125905692565637) (lf 53332287348809) (lf 141304224686305) (lf 125905692565637))) (node (node (lf 84122371432581) (lf 1556630) (lf 15504023779) (lf 3514795)) (node (lf 99516071190661) (lf 46734143692805) (lf 139104396091565) (lf 125357748158536)) (node (lf 12819095703) (lf 123709085524113) (lf 8523833403) (lf 12819095703)) (node (lf 96768164659336) (lf 1008925627905540248) (lf 3547567) (lf 96768164659336))) (node (node (lf 385055) (lf 4362559517) (lf 9003056068993060733092) (lf 3441009)) (node (lf 10671546515) (lf 1630279) (lf 140203907735783) (lf 139654889193596)) (node (lf 123708011454623) (lf 14430134419) (lf 1153060609606975724) (lf 123708011454623)) (node (lf 130303739125925) (lf 68725987057749) (lf 3408153) (lf 130303739125925))) (node (node (lf 14026940553) (lf 8389042205) (lf 62129454243913) (lf 3359103)) (node (lf 119307280507017) (lf 128107668971721) (lf 1007735) (lf 119307280507017)) (node (lf 1351717) (lf 103367511432038939215151174) (lf 1153061708313116862) (lf 1351717)) (node (lf 62125695688749) (lf 121510330736797) (lf 3350935) (lf 62125695688749)))) (node (node (node (lf 11074084997) (lf 3557187603) (lf 106390194929471084095537184) (lf 3539285)) (node (lf 46732801155093) (lf 4362592289) (lf 59930565189677) (lf 105565196386356)) (node (lf 990879889489084564) (lf 15906611405) (lf 16980549813) (lf 990879889489084564)) (node (lf 1368227) (lf 53332287332377) (lf 1157564759124345056) (lf 1368227))) (node (node (lf 10268844169) (lf 35737953542169) (lf 15504007331) (lf 3457381)) (node (lf 117108525670533) (lf 117111747322053) (lf 139104127393965) (lf 1736788)) (node (lf 53328528793625) (lf 1080978823225868432) (lf 16980599003) (lf 53328528793625)) (node (lf 127555161325704) (lf 14832853147) (lf 3211535) (lf 127555161325704))) (node (node (lf 11678236816) (lf 8389091381) (lf 108203214782563847118798918) (lf 3359091)) (node (lf 1253401) (lf 14362935495) (lf 1144045712696983726) (lf 1253401)) (node (lf 123705863938193) (lf 12544200349672429731860) (lf 1153060609204256988) (lf 123705863938193)) (node (lf 1062944631225090188) (lf 68725718556701) (lf 3211559) (lf 1062944631225090188))) (node (node (lf 7674638256168252833928) (lf 69823350956063) (lf 15638257865) (lf 3473791)) (node (lf 972865490711134344) (lf 8560262142083443769480) (lf 1007715) (lf 972865490711134344)) (node (lf 11611185315) (lf 119311441649815) (lf 70927023841377) (lf 11611185315)) (node (lf 11215908654132681342992) (lf 53332690034775) (lf 3547567) (lf 11215908654132681342992)))) (node (node (node (lf 13221601413) (lf 11363446580124630417428) (lf 123709890961617) (lf 3473751)) (node (lf 99516071190675) (lf 106115624206496) (lf 62129722466349) (lf 139650057355316)) (node (lf 2214846487) (lf 1712209) (lf 1135041811574325428) (lf 2214846487)) (node (lf 15503515811) (lf 119311441764505) (lf 3187075) (lf 15503515811))) (node (node (lf 900803498022609028) (lf 105015911211163) (lf 59930162274341) (lf 3424615)) (node (lf 7822230218758660702340) (lf 125908377247941) (lf 62129856929895) (lf 1835104)) (node (lf 53328528744465) (lf 6107603027) (lf 16846250171) (lf 53328528744465)) (node (lf 129204227498147) (lf 14698569883) (lf 3326223) (lf 129204227498147))) (node (node (lf 3288604689) (lf 4362510381) (lf 128108608413863) (lf 3252619)) (node (lf 84628054252200188107210772) (lf 99135754527527676485877828) (lf 111225898279995991999184976) (lf 84628054252200188107210772)) (node (lf 123708011454609) (lf 121510330785941) (lf 115457138711704186634747966) (lf 123708011454609)) (node (lf 12819243183) (lf 121510733455517) (lf 3375413) (lf 12819243183))) (node (node (lf 10403094675) (lf 106115691405471) (lf 1080992019110461640) (lf 94568469331996)) (node (lf 50031738724379) (lf 1925339) (lf 811059) (lf 50031738724379)) (node (lf 12148121765) (lf 999917878962176150) (lf 70926889525345) (lf 12148121765)) (node (lf 12953460911) (lf 69825498701855) (lf 3424585) (lf 12953460911))))) (node (node (node (node (lf 1335443) (lf 106114751766673) (lf 1008928926708973726) (lf 3244363)) (node (lf 29138736029715) (lf 12819325103) (lf 15906726059) (lf 138548935098396)) (node (lf 120409073868947) (lf 7315497029) (lf 2007251) (lf 120409073868947)) (node (lf 15369281669) (lf 53332287348821) (lf 141304358904033) (lf 15369281669))) (node (node (lf 1122313) (lf 12819161239) (lf 6913040483) (lf 3408225)) (node (lf 86321931657349) (lf 1613893) (lf 139104127639725) (lf 138551351017536)) (node (lf 14966595743) (lf 132505178579145) (lf 8523849851) (lf 14966595743)) (node (lf 11879637129) (lf 123709622395033) (lf 3350935) (lf 11879637129))) (node (node (lf 95118293049477) (lf 1126004372998013082) (lf 9003074085041039229124) (lf 3285391)) (node (lf 10268893331) (lf 954875284611965060) (lf 69826438324327) (lf 1966192)) (node (lf 123705863954589) (lf 14698586323) (lf 141304224719085) (lf 123705863954589)) (node (lf 1053944579064422562) (lf 53332555816989) (lf 3277079) (lf 1053944579064422562))) (node (node (lf 14026940557) (lf 8389140509) (lf 1908841) (lf 3441021)) (node (lf 119307280507029) (lf 128107132035269) (lf 141303419347177) (lf 119307280507029)) (node (lf 15235080355) (lf 9003002017000365523092) (lf 141304358887647) (lf 15235080355)) (node (lf 12819226791) (lf 123709890863261) (lf 3522869) (lf 12819226791)))) (node (node (node (lf 4630585349) (lf 16174686353) (lf 1843297) (lf 3424597)) (node (lf 29139004497941) (lf 17114325151) (lf 1941613) (lf 1409068)) (node (lf 121506840682651) (lf 14832738501) (lf 137455329886418) (lf 121506840682651)) (node (lf 8412526040113556504708) (lf 53332287348761) (lf 141304224686273) (lf 8412526040113556504708))) (node (node (lf 9731907717) (lf 1360022) (lf 15772459235) (lf 3375461)) (node (lf 117108257235077) (lf 55530236715013) (lf 139104127590605) (lf 131954818023496)) (node (lf 14966579351) (lf 132505178546321) (lf 8255266875) (lf 14966579351)) (node (lf 127555161342116) (lf 1008925627771322520) (lf 3178761) (lf 127555161342116))) (node (node (lf 148437157003280) (lf 8389140539) (lf 9003074083391570215076) (lf 3457393)) (node (lf 14429642899) (lf 56630687899719) (lf 140203773485287) (lf 14429642899)) (node (lf 88521223381137) (lf 981902380739747986) (lf 1153060609606975708) (lf 88521223381137)) (node (lf 792728653582860428) (lf 53332555767837) (lf 3424537) (lf 792728653582860428))) (node (node (lf 11879587985) (lf 1564735) (lf 62129454227529) (lf 3383707)) (node (lf 720660063086346376) (lf 7969930299079227113608) (lf 974947) (lf 720660063086346376)) (node (lf 55528894275619) (lf 103367511432038939215151126) (lf 1148555359906676926) (lf 55528894275619)) (node (lf 62126769446959) (lf 139103053717661) (lf 3375425) (lf 62126769446959)))) (node (node (node (lf 13221568645) (lf 1482805) (lf 106390194929471083827036192) (lf 3359063)) (node (lf 46732801187861) (lf 96718788228421268019740704) (lf 68727060930661) (lf 117659824472116)) (node (lf 990879889489084556) (lf 14832738445) (lf 16443547861) (lf 990879889489084556)) (node (lf 15503515811) (lf 53332287234073) (lf 1157564759124213952) (lf 15503515811))) (node (node (lf 110511187435657) (lf 1531963) (lf 1053968771944571042) (lf 3506533)) (node (lf 117110136283269) (lf 125908377215173) (lf 9298240007368016167116) (lf 125358687682646)) (node (lf 53330676293663) (lf 1080987069898653840) (lf 16980598971) (lf 53330676293663)) (node (lf 1400875) (lf 14967070931) (lf 3244303) (lf 1400875))) (node (node (lf 1187857) (lf 3959791645) (lf 108203214782563847118798886) (lf 3391859)) (node (lf 31338296188951) (lf 15436677319) (lf 1974385) (lf 31338296188951)) (node (lf 106113677861009) (lf 12544182333624451366932) (lf 2089087) (lf 106113677861009)) (node (lf 1062946280693858444) (lf 139103322218715) (lf 3178801) (lf 1062946280693858444))) (node (node (lf 1204243) (lf 69823216705583) (lf 16175145189) (lf 3506559)) (node (lf 972865490711117960) (lf 181426532859980) (lf 1007699) (lf 972865490711117960)) (node (lf 12148056227) (lf 118211661586583) (lf 70927023743073) (lf 12148056227)) (node (lf 11216124826914795126800) (lf 69825498701915) (lf 3227975) (lf 11216124826914795126800)))) (node (node (node (lf 11074183301) (lf 12148048020) (lf 141302345441489) (lf 3490135)) (node (lf 117108257235091) (lf 140750441922736) (lf 68726792429613) (lf 105565599039546)) (node (lf 6375596055) (lf 62127843418185) (lf 8523800679) (lf 6375596055)) (node (lf 15503581351) (lf 119311441666201) (lf 3195139) (lf 15503581351))) (node (node (lf 86321394720901) (lf 104466155389082) (lf 13134568226422340206660) (lf 3457383)) (node (lf 7822230220957683957892) (lf 117111747289221) (lf 69826572574827) (lf 126459138850916)) (node (lf 53330676293657) (lf 5704933395) (lf 16846119099) (lf 53330676293657)) (node (lf 129205167038635) (lf 16846119067) (lf 3391763) (lf 129205167038635))) (node (node (lf 5436219409) (lf 4362510365) (lf 1071984270166999206) (lf 3449251)) (node (lf 84628054252196339615170568) (lf 99135754527523827993837576) (lf 111225898279995991999184944) (lf 84628054252196339615170568)) (node (lf 1335331) (lf 9003002018649834406084) (lf 115457138711704186634616894) (lf 1335331)) (node (lf 16040468655) (lf 139103053766813) (lf 3391797) (lf 16040468655))) (node (node (lf 10403111059) (lf 140200686117051) (lf 1925227) (lf 98966515908636)) (node (lf 87421711769747) (lf 15705260236) (lf 679987) (lf 87421711769747)) (node (lf 11611185285) (lf 972895731106496662) (lf 70926084087873) (lf 11611185285)) (node (lf 16174686383) (lf 123710025195735) (lf 3457353) (lf 16174686383))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1b3e19083d10831 0x1b461ef83f105fd 0x88c0c1809d0011 0x66c0d946d38442) (w 0x60c00446d588e6 0x51c02a46d782ee 0x19942ef414782aa 0x16a62d485e08bbf)) (q (w 0x181a2f0c3e10a95 0x417b85a10cba 0x1b6e332860c8db3 0xf6c1f5c3eb05fd) (w 0x17ce2d685f28dbb 0x178c36fc6510c69 0x42d185a08bc7 0x168e33786388b43))) (q (q (w 0x58c0e346398c5e 0x184a370c1d703a6 0x57402a45ab8b56 0x169c2de4613829a) (w 0x16f62fc85a7809e 0x16ba371c04503ad 0x13c01585b30cc2 0x195632a85008dcb)) (q (w 0xd8a373c15900a9 0x1792374c09f0692 0x19942e646eb8b56 0x1bbe1a2837a8ddb) (w 0x186a2f3c5ad0bcd 0x1bc6339861b8cbe 0x197c33946f386de 0x19bc33646f58c7a)))) (q (q (q (w 0x18f632f863c8cdb 0x192237bc0a50445 0xd141bf46f98cda 0x1bf633286268df7) (w 0xd8a315c62d0c55 0x14c42a646ff87c2 0x1c0e1f7854e8e03 0x8ac117812d01a5)) (q (w 0x16d433186048e0b 0x422383c04f05ee 0x19b431247098256 0x1ae2386c55b0e17) (w 0x197c319470f873e 0x1c4604f80088c67 0x1af2389c3a50d69 0x1bf43064715874e))) (q (q (w 0xcec1ab46fd8832 0x10c438883648e2f 0x1b72388c5170a1a 0xc2416547198a66) (w 0x90a165c2f505e6 0x5dc110471b84fe 0x18c633286308e3b 0x7f402a464b8c96)) (q (w 0x7f40cc81b28e3f 0x1c8e09280548e43 0x654114472583ba 0x66414082308e4f) (w 0x18d432886108e53 0x9f613e80548e57 0x178e10e85e30885 0x8ba396c2850ad1))))) (q (q (q (q (w 0xadc226472f832a 0x194433447318a2e 0x1cd631c84588e67 0x91a39bc2d306fd) (w 0x145411047398a76 0x1cf60cd81b08e77 0x1cfe188830f0a95 0x8823a0c4a90891)) (q (w 0x6c20bdc51502f6 0x78c02a474382f2 0x8140c081b48e8b 0x1bae37583568e8f) (w 0x8b23a4c19900a9 0xf3420c474b84f2 0x5840da474d8afa 0x924346474f8366))) (q (q (w 0x14d417f475184ba 0xd8a3aac5330ea7 0xa1c11447578a1a 0xa2c11642298332) (w 0x1d6e0fc80548eb3 0x90c12281250e89 0xfe42af47458242 0x9ee13d827c8ebb)) (q (w 0x91213ec2890459 0x5d40d6475f8376 0x14dc29d85948ec3 0x1d9614382408ec7) (w 0x138a3b3c60505ed 0xb4c1c147698c96 0x1c062c287008ed7 0x1d923b6c4c109b9)))) (q (q (q (w 0xa2412147658372 0x1d9402a876f8202 0x154428185548ee3 0x155610087608aa3) (w 0x199c307c65f0c1d 0x13cc27c855e8ee7 0x158c27685608eeb 0x109c28f845689db)) (q (w 0x15860c8819b0d8a 0x158e16f805b05b9 0x10223bbc33b06dd 0x1d4a095c12b0776) (w 0x15442a784a10956 0x90c1dd856e8ea7 0xb6423a82d48ef3 0x13041fc84ec8ef7))) (q (q (w 0x167430182f68efb 0x1bc0ef80548b3b 0x1dfe0cd84608c07 0x1523c0c42f088d) (w 0x122428741ff83fe 0x1e1606480548f07 0x1e1e1ff834b06f5 0x145c0c382c30899)) (q (w 0x1e2e15e82fe8f13 0x1523c6c34706cd 0x49e093878f80de 0xa8a3c8c1870361) (w 0x4223c9c1570416 0x9e412143b5876a 0x185e33786168f2b 0x4223c6c3db0f19)))))) (q (q (q (q (q (w 0x90411f853f0252 0x1e66065822e8f2f 0xb1a373c14b0dcd 0x11242268311002e) (w 0xb1e3c481870362 0x11323cdc1bf03a9 0x18b42e8479d8576 0x1e7e094810a8ba3)) (q (w 0x5960f08165038d 0x8aa0f0c04b03ad 0x3a40d647a1832a 0x1e8e04a835681d3) (w 0x8723d2c4710891 0x32c11647a782da 0x140c23c84488f53 0x8040eb44498a12))) (q (q (w 0x1eb6137822a8f57 0x1c5a3d7c2ab06b1 0xe4c3d747b18556 0x1e7e03f879e8f5f) (w 0x3761ca813f01b9 0x1ece155846f0889 0x10fa3dac5310d95 0x1bb430647b7884e)) (q (w 0x181e30382f68c1b 0x1062376c0cf045d 0xc4c22747b98646 0x1ef60c282208f77) (w 0x11523dfc19b0455 0x1f0e16787c1884e 0x174a2dac5b5009d 0x197c2e745ad8b5a)))) (q (q (q (w 0x10fc39986348b9f 0x18d616784588ba7 0xd52399c1950e09 0x1eda3e2c21d09fe) (w 0x14643de47b78556 0x1f1e1e683548f7b 0x1f26214842b0db1 0xbae00b82eb0079)) (q (w 0xd861b0850706d1 0x1e521b4c26f0465 0x79c39147cb8a7a 0xf020f3c22f045a) (w 0x182417b472387b6 0xd841a283ac8c13 0x1f3628983ef06ce 0x10223e7c201053d))) (q (q (w 0x1f461bf83810696 0x6ca3e9c4350a1d 0x166c00047d58076 0x53c08d459b8cc2) (w 0x14143bf47d7808a 0x83c01c81b28eff 0x1f6e0dd816a8fb3 0x1f762828175032e)) (q (w 0x1f7e0ba81bb039d 0x1e423f0c48b0389 0xcec1b847918066 0x1144282844a8fc7) (w 0x114601a80748897 0x1523f2c0cb01e9 0x1c7a147c28d051e 0xa0402a471f8416))))) (q (q (q (q (w 0x4b402a47e78506 0x2fe00f80be8fd3 0x1d223f5c1990455 0x1fb6116822b0192) (w 0x16e23f7c33b06a9 0x42412145b98c8e 0x14f40df82408c8f 0x1fce01d80f68fe3)) (q (w 0x74a3fac17f0359 0x8b218bc315062e 0x198c32247f781a2 0xbde17b84cb0c0a) (w 0x152265c1bd02d5 0x19520fdc20903f6 0x33c11642098cde 0x191603787248c0b))) (q (q (w 0x17aa2f4c66f0bd1 0xbc0d645eb8bea 0x167e2cf80008cab 0x13a337c53b0add) (w 0x115a2dcc5c70b72 0xa8a2e3c4c1084e 0x1f82392c2850b12 0x146c37b47e183ca)) (q (w 0x1e36289878c8def 0x1d1a337c28b0cdd 0x129c3cd474788ee 0x1c8e1a387228f37) (w 0x1df23ecc47b0fb1 0x14fc3bc477d8aee 0x62d280008ef3 0x13a2d2c5b7009d)))) (q (q (q (w 0x16ec02745b38b66 0x16de2df8078809f 0x1e22ddc5c100f1 0x190c24040798b86) (w 0x16fe32b85008903 0x14022e0c6590a01 0x19442ff45018cb6 0x17fe328863e8b87)) (q (w 0x180231fc6510c9d 0x18b430f46018c5a 0x16de33285b68c3f 0x17f22dfc6650b7d) (w 0x197c2dd45fd8cbe 0x170632f85c08b77 0x16ca03cc5f500f1 0x198c2cf45b38cc2))) (q (q (w 0x17d633187668b3f 0x17122fbc65d0bed 0x188c02745c58cba 0x17262f685c8809f) (w 0x22edc5ed0bb5 0x14d439140018bda 0x154080823e8bdb 0x145c227462384f6)) (q (w 0x190e29d871a8c5b 0x902327c02f00e9 0x195e14586518a76 0x4060808289047d) (w 0x8fe18a831106cd 0xc5c0e9831306cd 0x8542d0423f847e 0xcbc03a43178426))))))) (q (q (q (q (q (q (w 0xa2c39c4659806e 0x41c1ff83c08cb7 0x14fc1e041078a7e 0xd410181ac8cbb) (w 0x8ac064828700aa 0x197e0ba8195045e 0x1d5a330c2030eb5 0x142c1b146638a0a)) (q (w 0x1140e746658a06 0x934131868c8e37 0x19f412586808e47 0x7c427147238e46) (w 0x1d5e25a82fe8e73 0x153c2a885330a6a 0x1d9e19087068eb7 0x1eca3fcc0a10445))) (q (q (w 0x28400447fb8936 0x6c00447fd8166 0x200619f83548fff 0x200e1fb83fd0e0d) (w 0x6c08d449d893a 0x147c260855c900b 0x1d76290875c900f 0x20261e283cb0c11)) (q (w 0x1bc62ad86f106d9 0x1d72405c52d100d 0x18ac329480d8a5a 0x344204837a901f) (w 0x204e32584de9023 0x4b440ac07b01a5 0x134240bc22b045e 0x9c43ae48198906)))) (q (q (q (w 0x129417f481b8a5a 0x9d42d2481d895e 0x124c24e481f84e6 0x1276408837e8927) (w 0x154a2c1c5830d79 0x137a408c533094a 0x148435c48218df2 0xcf41e283549047)) (q (w 0x105c26d84ec904b 0x130428f855a904f 0x20ae0c4821e9053 0x15722e0c5c10ce5) (w 0x9de2968277098a 0x154a416c3f90189 0x20c6258882f8a22 0xc161aa830506ad))) (q (q (w 0x20ce19083cb0825 0xbfa059c0b30011 0xfcc2af4835895e 0xcfc0448356906f) (w 0x124421e86090002 0x1b8c3f348398932 0x20f625e84549077 0x1a5241fc2850459)) (q (w 0xa7234ac24f04aa 0x62c110483b9076 0x67422f418b8a32 0x13ec22c4841886a) (w 0x47408f84149087 0x47e00f8008823b 0x1f1a422c33f06ad 0x4f43a647c7872a))))) (q (q (q (q (w 0x1fba09ec395064a 0xe2c38b474d8716 0x33c1a687368717 0x1c3638684128e2f) (w 0x37e1ab860d01bd 0xd6441282a90e0d 0xfe42ad42a98726 0x14341b2460d8a42)) (q (w 0x145c15b844d0a0a 0x211e06586fa889b 0xd061a083430db1 0x8ac116819f0f09) (w 0x84164419f8fce 0x21261af83630687 0x181a2dec5bd05a1 0x8722fbc2d10bee))) (q (q (w 0x83c0ff46eb8dd6 0x212e081824283ff 0x36006800f0dd5 0x1e8a007c1730439) (w 0x177c36d821d0022 0x24c00680e10b9a 0x24e193831a801b 0xc9e130824f0d25)) (q (w 0x143a375c4770e81 0x10b423047418a66 0x106440784e2909b 0x213e0bb8008901f) (w 0x203a428c61f0c81 0xc8c1c9857f0276 0x2dc004480f879e 0x1b6c30c40a5814a)))) (q (q (q (w 0x214e299854c816f 0x21560a9820b0549 0x18323b6c5770ed9 0x19cc1b6885789ee) (w 0x1154320863d0c3e 0x216e36d835490b3 0x156a3b3c3250ecd 0x143a42ec63d0ce6)) (q (w 0x14ac383485f8866 0x218e06080f490c3 0x7be13981ef052d 0x2182432c33b06d9) (w 0xdd423048618a52 0x30437984ec90cf 0x1bce115822f04de 0x1fda434c17d0e75))) (q (q (w 0x1f461c087d10262 0x136c3b385290ab9 0x201c27a845489b7 0x21ae19184168ecf) (w 0x10fa436c85106e5 0x13043e1486f854e 0x11a42e347c38a42 0x147c26087c08b8f)) (q (w 0x1bd422d47c188d2 0x216c3134871900e 0x36409a82a890b7 0x4f420c84c5097e) (w 0x183c31f862b09ba 0x150c33386690cd6 0x4d619183cd0a4e 0x71a09ec1e90521)))))) (q (q (q (q (q (w 0x11c0eb81cf090e 0x8c0d842a982fe 0x7c0d84017802e 0x9d438344bf8026) (w 0x1c4177427584e6 0x19a6091822c898b 0x21c2335c5ff0c21 0x2ac1b048718982)) (q (w 0x201c260882090e7 0x2086410855c90eb 0x1c2e2af870b0829 0x6c243ac46910e9) (w 0xc8c37248778322 0x16c02c841690f3 0xa7c334860280b3 0xa92301c2850542))) (q (q (w 0x51402a487b82a2 0x128c0e3414582a6 0x111a251c1d7039e 0x144c2f044478a22) (w 0x3dc09180f28bc3 0x21fe06480f490fb 0x1bee065839d0df5 0x154440c0c90461)) (q (w 0x220e10581fd0fce 0xf1e1e383f70829 0x10f441c833d06ad 0xc6618c87ba9073) (w 0xce427b88370781 0x12ac25082fe8f77 0x486090878e8957 0xe6428983e11091)))) (q (q (q (w 0x13ec378478f868a 0xe341fc885909ea 0x22378c2cf0a42 0x21660c3883782f2) (w 0x6c23c1c78309a5 0x1082442c1af00d6 0xf543a64887881a 0x117622e82d69113)) (q (w 0x222e078801301e9 0x1bfa446c19d045d 0x4a406946ff8732 0x29c0248112911f) (w 0x22462bd875c8093 0x6d2449c0390369 0x33411648958076 0x109c2348456912f))) (q (q (w 0x19cc42b836e9133 0x2264320863d0c3e 0x152320c3f90982 0x171a42bc7e7112e) (w 0x216c20a45c78a3e 0x109c234844090b7 0x51244dc497112f 0x9e414f489d8332)) (q (w 0x8b4137877c913f 0x190431e80c10ce6 0x228626085211132 0x1bca451c1450539) (w 0xfe445084c10322 0x90a450c33b0a46 0x192c22048a58a6e 0x104c26c860c914f))))) (q (q (q (q (w 0x199c31486730a86 0xe1c1e683f90a4e 0x149c24b887489b3 0x4ec1e7885a8ccf) (w 0x21d6186833690b7 0xcc454c1870369 0x22b625881c49157 0x147c13984c90ab9)) (q (w 0x168c0c8889884e7 0x137c13786490456 0x130424b84690cce 0x1f2c0e246678a3e) (w 0x82c02a86230252 0x6640ca88a30402 0x188e13c822d0456 0x6cc3e5c0390fcd))) (q (q (w 0x1fc44748af8456 0x22c60228116911f 0xbc2459c19b045d 0xdc245ac0330576) (w 0x1ec1b348439086 0x14341b348b78692 0x6d245cc789016a 0x80c01788bb82fe)) (q (w 0x6bc00a81b2917b 0xd8c18782c8917f 0xafc01248c186ca 0xfb41ee82fe9187) (w 0x1e2416188b9085e 0x1e2630f863687bb 0x15d629385750ab5 0x4b6117812d0455)))) (q (q (q (w 0x18d245cc2ab0885 0x46231ac46b084e 0x33c1c141198206 0x1c39948c5869a) (w 0x13042bb86f08e67 0x7f40a246f188da 0x6d2463c29f0542 0x225a464c20b005e)) (q (w 0x8b2465c1710936 0x22466c795111e 0xd7c1b1802100f6 0x234621a8008919f) (w 0x234e0cc82870455 0x2356442803d0361 0x235e3f387f700a9 0x2366029803d0e41))) (q (q (w 0x126c465864b0ed9 0x236400a81ae91b7 0x1c86390819903fa 0x20e246cc8bd11ad) (w 0x11c4426483982de 0x231c42a87e6909b 0x2d40518008918f 0xadc23c878091bb)) (q (w 0x126c0f684de8f03 0x66c23a88ae83db 0x1e4623c8790915f 0x1e840bc88850fcd) (w 0xfe41fb85f6910b 0x6bc0ba80088bef 0x1f2c2aa48df917e 0xcc3fa47cb8f42)))))))) (q (q (q (q (q (q (q (w 0x80437687cb0012 0x75c02088d68067 0x1f2e0cc820102fe 0x15c35082770b4d) (w 0x147c06788570e96 0x6543e586730012 0x1f0431e80330332 0x182410088af0d8a)) (q (w 0x1264248868f0bee 0x1ac42bb848f0936 0xfe435c83fd07ee 0x18c410d88968923) (w 0x147c26088990c76 0x86e0c8819b0d8a 0x19343e081ed0b79 0x18bc31983250b46))) (q (q (w 0x130423488cb11b6 0x7f446b41ed8aee 0x1b14192c8af0416 0x86c019868f03da) (w 0xfe41fe86b90922 0x82c0d941ed8d62 0x11d411587e70072 0x1eb4276421b8336)) (q (w 0x12462d1866d0ac2 0xd2c3e585470a1d 0x1fc21b81090012 0x1d2c3f886230fee) (w 0x9bc35087cf0f2a 0x13b4292852d0d92 0x18f4339855b0aea 0x10e401981950ac2)))) (q (q (q (w 0x1a82019c6c50a3e 0x156c29684998e96 0x190431e80c10ce6 0x130423481910ac2) (w 0x156e1c785770a3e 0x154c1b3848f10dd 0x48c20a88150786 0xa7c14e85950266)) (q (w 0x94c34245bd881e 0x12340e980450bef 0x1f9c2878437090a 0x109c21c84d70b7a) (w 0x1a84399820108d2 0x1a3c35c838f0f2a 0x35444786c51196 0x1eb612a86c88b7b))) (q (q (w 0xcec35a85bd0a26 0x183433885bf0672 0x1e54350852d0422 0x189435c84270aae) (w 0x232c3478033111e 0x11a428f84910c5e 0x15dc10d86c50982 0xfac45b45bd81aa)) (q (w 0x1b2415385ed0a66 0x6b40b6889b0886 0x1f9c20586b50072 0x8ac09687051142) (w 0x155c44785bd0a06 0xe3c1008427081e 0x232c34780330d72 0x11a406a84910c5e))))) (q (q (q (q (w 0x15dc10d86c50982 0xcc35c855b045e 0x124431788cb0d1e 0x86c36284c108d2) (w 0x1a942bb86b103da 0x5fc32a4033846a 0xfae45986c483db 0x147c260885d1131)) (q (w 0x8bc0c8819b0d8a 0x15dc3a586a10a5a 0x8aa248c2350d4a 0x16f6350855b84f2) (w 0x1c16362819b04a2 0xc8c11a86a511b6 0x11f23e0c03308de 0x2445e822b0336))) (q (q (w 0x1d9403f81bb00aa 0x48c3b187950482 0x80413c829d053e 0x25415583568ec7) (w 0x1f2e3df86c48ecb 0x1d8c350852d1052 0x135c207843905b6 0x45c34247f58aee)) (q (w 0x104c12980f90786 0x17f42f486290476 0xb340db82e10bf6 0x5ac013806100d2) (w 0x10d40ba855508ca 0x1ae437681ed0012 0x1f9c276880d0976 0x1b140cd87f504de)))) (q (q (q (w 0x1a8429682111052 0x1f0434782010ec6 0x1a942bb840f09ae 0xe5c16d8439046a) (w 0x1244019846f0646 0xd143c184648827 0x1e8439984350502 0x2d400444918336)) (q (w 0x1f3428980a30922 0x135c06a88c70b2a 0xb6c11a86a5081e 0xb3415381390d0a) (w 0xb8c15586b505c2 0xc8c315886b01b6 0xe5c23786770c02 0x7ac37688de8bfb))) (q (q (w 0x158427086b90d1e 0x11f426086f111b6 0x17fc31f85fd0d8a 0x135c2ab84130cea) (w 0xc8c16d84390aee 0x22209c03308de 0x80446f819511b2 0x236c46287210d1e)) (q (w 0x135c36282d708fa 0x1f9c11545618872 0x1e0e0cd81ed0bfb 0x1b243428549022d) (w 0x95412981d7054a 0x17ec2f4823b01f2 0x134c23282cd05c2 0x18403481b7037a)))))) (q (q (q (q (q (w 0x1f9c140816b004e 0x10d40ba855504de 0x8443c180090f42 0x8bc3b186a10a5a) (w 0x10e420784d70aae 0x15840cd86ed072e 0xb6c191846f07e6 0x8041fc86b901aa)) (q (w 0x156c35082510d1e 0xfe435c85610336 0xc8c237841307e6 0x1a9406a803305b6) (w 0x120c2254033846a 0x2442c84d3002e 0x2214376872108be 0x66c216832508e2))) (q (q (w 0x17f41058654802f 0x104e3768009030e 0x1a3c2aac4b103ad 0x18412a82510d92) (w 0x5e43f3820b035a 0x22209c4130f42 0xe401782d7118a 0x1f441a283ae8ac3)) (q (w 0x4d436443838706 0xe5c2bb848f103a 0x1a141e88802826b 0x4cc0a282770832) (w 0x1d423f866d0c52 0xccc17f860b0c1e 0xa9c00e82c10f46 0xce41a58135089e)))) (q (q (q (w 0x1ad41d7837b0a0e 0x15c0cc86c50a3e 0x1ac4191839708ce 0x11e422e88c50012) (w 0xfcc1058561036a 0x135c00b8413032a 0xfe435c80d50aae 0x8d435280330d86)) (q (w 0x7620785770d32 0x167c04382390b75 0x9dc27d842b0b6a 0x168c3368457100e) (w 0x123c3b686490c9a 0x7428b82c3089e 0x147c1fe82110a5a 0x15c0c886c50982))) (q (q (w 0x2c358832308ce 0xe0c06088c50012 0x15840da847908ba 0x5c2bb8413032a) (w 0x8d4352820b09ae 0xfe435c80330d86 0x155c207869907e6 0x124c0fa401d81aa)) (q (w 0x138413b85b30bae 0x18f432486730eda 0x7421284570b46 0x119c23c86b10646) (w 0x15c1058561036a 0x130428f83fd07e6 0x104c0ca81910d8a 0x3542ab84d7002e))))) (q (q (q (q (w 0xcc36183f90d72 0x15dc34c82350d4a 0x1ae4209819911ae 0x1a9401986c307f2) (w 0x1a3a00ec699046a 0x4d60c0808784a2 0x1a6401986c3003a 0x7d61058892803b)) (q (w 0x1b2211cc47911ae 0x18b428886b50f8e 0x13ec17182a7089e 0x36c06c848f084a) (w 0x11b4435876d08ae 0x8e435883970646 0x18ac2ff863f026a 0x19dc33a86db0c02))) (q (q (w 0x20a40c881990ce2 0x1b14209851f0982 0x135c2ab80d5002e 0x1b0c11a86a50aee) (w 0x7429686990066 0x36e0cd884c81b3 0xb5437882778d8a 0x112a171c6b90d62)) (q (w 0x11e415d88b510ea 0x8ac0cc88568707 0x2541c543d18fce 0x1ccc1e880088827) (w 0x11e406a81f50706 0xadc20986b488bb 0xf443524413854e 0x61c0bc8009046a)))) (q (q (q (w 0xd9c05186848927 0x1c3420b83c30272 0xeac18e85170692 0x124c01c82f305e2) (w 0x5e40c380090826 0x19dc36d862b08ba 0xb6426088290ce2 0xb8c23c821b0d8a)) (q (w 0x36435c8521071e 0x135c06a852d003a 0x8d43528577081e 0x7634c80330d86) (w 0xe417880710539 0x61c00483d10416 0x1b6c22e841302f2 0x36623c86b904f2))) (q (q (w 0xf0c40888ad0aa5 0x9043948727082a 0xdbc28880c101ae 0x15d429284f70d92) (w 0x186431386711052 0x1b1416c84c101b2 0x14841c783f90436 0x103c26b86b905c6)) (q (w 0x9e401986c30aee 0x7435082350d4a 0x17b440e40d78d32 0x16ec36486b501f2) (w 0xfcc3e483d3079e 0x1b3c20c84fd09f6 0x18ac22b886b078e 0x192432686530b46))))))) (q (q (q (q (q (q (w 0x147c2bb848f0eda 0x154a06cc3230982 0x144429b8243076a 0x86c13686c88437) (w 0x119c358839701b2 0x2c0c388c90472 0x1a140048139011e 0x1540c880c1019e)) (q (w 0x8b431188d30d8a 0x5c3fb87a10456 0x74350827901ae 0x8d435280330d86) (w 0x135c2ab80d50d32 0xa74100868e803b 0x9e4350403384d6 0xce12a803301af))) (q (q (w 0x19ec35c88470d69 0xe141cb838d0726 0xc6c087810881b3 0x72c0e6824300ea) (w 0x1040018023002a 0x109c2358440821f 0x1ad41a286b88397 0x86e1848334839b)) (q (w 0xb8e35686f10d6d 0xabe15781730885 0x91218dc4a70a99 0x18bc22143b5837e) (w 0xf4e0c1822487a3 0x2140794413815a 0xb7c1ab80c1004e 0x185c30085ab06e2)))) (q (q (q (w 0xaac221862f0c6e 0xb3c19d842708d6 0x19ac1ab43718712 0xe2415584590887) (w 0x1176213833b059e 0x17e430482d11079 0x619e833f0002 0x1d12168c4a70ead)) (q (w 0xd34083433d80a2 0xcfe2bd881a820f 0x1bfa249c5110dd5 0x11e445544e18a26) (w 0x158623c88b48a4b 0x1e022bac46b0f6d 0x80c0f645b38a2e 0x7be2bc81ee83db))) (q (q (w 0xf722dac4690f85 0x1e4416343dd8a2e 0xaa600282a8858f 0xe0a2ddc50d119d) (w 0x13c43dd4383830e 0xdc629183708baf 0x19022f4c577104d 0x148437945f98a46)) (q (w 0x18062bb88a08bfb 0x138226dc57709b5 0x14142dd44e1868a 0x17e62bb85f88b77) (w 0x3ba300c3870c01 0x41432e4609806a 0x14f424382468c47 0x4c60988408848f))))) (q (q (q (q (w 0x121e21a81750fb5 0xa42316c0a90445 0x4b4115816b03c6 0x784195810e82d7) (w 0x77403587e8821f 0x1532035c2a50542 0x41412141e18942 0x1b6c3e241e38a7e)) (q (w 0x18fe02381d68657 0x200213fc27f0ca1 0x2541aa40898112 0x3c41c821c8c83) (w 0x14fc3af4651812a 0x161c363453f820a 0x153a2c3c6cb0d7a 0x1dc22a6c54d062a))) (q (q (w 0x12c02282ff0a7a 0x149c3ae46538a7e 0x14dc28987028cab 0x1b1c24b86c88cbb) (w 0x19843ef466b8d86 0x65e0cb84868d5b 0x16ba35bc0950cf5 0x77c269459b8b36)) (q (w 0x194c0ba81d48d9f 0xb4436441d58376 0x1a5a0eac53f03aa 0x674115453f8a42) (w 0x1a5e054821e833b 0x6ec32981010d59 0x193419184dc8203 0x6ee3d9846f0c66)))) (q (q (q (w 0x194e09688d300a9 0x126c46584691025 0x1afc17186ba8d5b 0x1aee0f886ac85c7) (w 0x1afe23783230ed1 0x109c16787350ae9 0x1bce0be821e8dd7 0x660bf801903ad)) (q (w 0x169a31fc17f0c7d 0xc5c2d241418282 0x1696063822e862f 0x150a2d3c0c106e5) (w 0x125c1a986ff8ee6 0xd2400447038556 0x1cd627b88288e43 0xa72316c5150c59))) (q (q (w 0xb3c1b6474582a2 0x1a1432e86a08ebb 0x98412f82490d92 0x1d8e13086c88ebf) (w 0x1bbc24e83b30b75 0x1434169839b0e6e 0x12b42a943b3886a 0x1a3c36385130a6e)) (q (w 0x105a39bc6b50d92 0x1b22180c4150602 0x1da635a868507de 0x18a420a8559052d) (w 0x190430a860f0be6 0x156609f857b09e2 0x143a3b9c5990aa1 0xecc377849d0772)))))) (q (q (q (q (q (w 0x1b24358851305a6 0x1b1435c81cd0d6a 0xee629b88308767 0x92412e86a10d1e) (w 0x1bbe15d8008893b 0x1e1c17f84350e81 0x1c5c16982b50012 0x1c5e27080210a26)) (q (w 0x1d063c783110aa1 0xbfc18dc5330635 0x1e063ad83e507ae 0x188a3c1c867045d) (w 0xa6c116434b8696 0x21415385e28537 0xf8438b835e8bc7 0x1b14358839b0766))) (q (q (w 0x144c1a881cd0d72 0x178c1b1439b8d92 0xece27784f306be 0x106408e81f310f1) (w 0x3742ac800d01c2 0x254279813f03de 0x17cc10b801d0aee 0x183c31486150b5a)) (q (w 0x361ca84f10c82 0x10b442c82c711a9 0x7ce36f843e823b 0xd7c1b1873f0685) (w 0xdf40988232858f 0x2416480cf05f2 0x1b741af83630042 0x143c2168433086a)))) (q (q (q (w 0x841b141318a6e 0x1eac347434386be 0x5b40b883110626 0xd7c1d983430592) (w 0x1b0c35a85410ed2 0x5c361846f04a6 0x35410b84d7003a 0xe6c16d81cd0d8a)) (q (w 0x1a942ab851f0a82 0x148435c86b50492 0xf403482a48627 0x163c10686d5117e) (w 0x1a9418986c708e6 0xe6c16d80d50492 0x66c35a85570a82 0x1a84290851f0d8a))) (q (q (w 0x1b140cd86b90262 0x1ad41cd82db039a 0x155c28f85210a82 0x97434741318d7a) (w 0x10d400481ed0627 0x156c329850f0d4a 0x1b140cd86ed0a6e 0xece29086b90a3e)) (q (w 0x2d40d682eb0f99 0x124400481ed02fe 0x8bc100837511be 0x944129868f0d0a) (w 0x35426b819b0dda 0x155c35a839b05b6 0x1ae428f86c50262 0xecc35082490d4a))))) (q (q (q (q (w 0xbae2a08521039a 0x22fc0c784350f05 0x83408e81af11be 0x4760cd86ed08e6) (w 0x1a9408e82eb0d8d 0x4c41d986a10492 0x1b1435c80d5042e 0x1ad41cd82db039a)) (q (w 0x155c28f85210a82 0x164412486a4823b 0xbfc35082bd0e82 0x143c29985350a6e) (w 0xd0c3768009086a 0x4741cc83e106be 0x1ad40e6839b05b6 0x66c29086b90aae))) (q (q (w 0x4762a0851f0d8a 0x16641e1875b0d1d 0x155c149800d04ba 0x3635e84d7023a) (w 0x9c2f387a70359 0xaac3b280df0c2a 0xc94060871f0d62 0x13c4279822f025a)) (q (w 0x1b140cd85210d72 0x1b0c013c0950a3e 0x7400686a5002e 0x155c06a821709ae) (w 0x1b1408e86bd072a 0x3629086b90a3e 0x8bc286837708c1 0x66c29086b90766)))) (q (q (q (w 0x1b1400686c708e6 0x237c04340178a3e 0x924352820d01bf 0x1b1c23980170d42) (w 0x148435c86ed001a 0x3628f86c50336 0x12d417f83ff0695 0x1a141f48553094e)) (q (w 0x14dc12e825f0d1e 0x1ae400682490d42 0x1e0434740178a42 0x16442ad86a104a2) (w 0x66c00680170d4a 0x1a92006c51f0d8a 0x34364855b04c2 0x5e28f86c50336))) (q (q (w 0x5c08ec2550d41 0x1a92006c00d0d92 0x5e13082550b7a 0x4c623a82d30efd) (w 0x63e04a823501b9 0x74363847301bd 0x156c013871f0d42 0x18542d6818f0d4a)) (q (w 0x144435a86c30eca 0x1bb410b84f10a26 0x66c11780c1025a 0x3409886b1072e) (w 0x147c36285210d72 0x37e00b86c8804f 0x1b140cd86bd004e 0x7b400440278a3e))))))))) (q (q (q (q (q (q (q (q (w 0x1a843ee8771031f 0x97c124868f0d0a 0x1bb4281819b04ba 0x1ae428f86c50336) (w 0xa92006c00d0a42 0x184c096871f0b22 0x1b140cd822b0502 0x3435280270a3e)) (q (w 0x147c362819b01be 0x634160844a801b 0x2d415f8360804f 0x9e2598026816b) (w 0x1ee206fc19106d1 0x180c39641cd8afe 0xafe16b837a857b 0x150412f87690939))) (q (q (w 0xbae15c836085a7 0xf7c17f81bf0cad 0xc9634786a107e2 0x153c2a683db05fd) (w 0xfb405a43698a26 0x9a61348684816b 0x14ec1cbc11d0d91 0x34365439b8a62)) (q (w 0x8ec0db81ce801b 0x1ae429186c48477 0x5c44e86848767 0x113a019c26d0066) (w 0x161415e43db894a 0x1b8a248c0330d92 0x4140bf82ff096a 0x212c12182030012)))) (q (q (q (w 0xa2c3f881d50ee2 0x924342868f0d42 0x984364825f04ba 0x1a92252c00d0736) (w 0x341cd84a50922 0x1a7c1298682801b 0x124612486a28737 0xaf62c285310579)) (q (w 0x129612f82490d01 0x1244353439b8736 0x1a54130869e8923 0x1192248c2170922) (w 0x118a259c4cf0866 0x117a266c473099a 0x2222fc4650ef6 0xaf436444cf8c0a))) (q (q (w 0x1f5c3b842bd8066 0x191400f81ac89df 0x13ce018888b01e6 0x153635c819b0f31) (w 0x156628f85210d8a 0x16f600686cb0cf6 0x1522f1c14f01ed 0xdc2f14603806e)) (q (w 0xb601680f6806f 0x178e359838d0d51 0x178c1c383930d55 0x61c01f80248bc7) (w 0x19160ca87428c27 0x1a8232bc28f0fd9 0x974124868f09de 0x26c0cb800889df))))) (q (q (q (q (w 0x13bc34786a1014e 0x924192825d0492 0x97c342853104ba 0xc961f78872832f) (w 0x22277c17f0011 0x1a0e0f682030ec2 0xeca34ac1ff0da9 0x1d8c006867b032e)) (q (w 0x1a7e0ac86bc832f 0x1a9e053809b0011 0x1ace0a786ab81de 0x1d6438bc2490d41) (w 0x3433d81970196 0x1520cbc5bd0d4a 0x32c3a545bd829e 0x55c0a480548e7f))) (q (q (w 0x1d0601a80f48293 0x15323a1c19b0461 0x1536006867b0a42 0xd43f347618d96) (w 0x6760ce80088ef7 0x65a3c0c2850f51 0x1d842c286c90066 0x9b43424033832e)) (q (w 0x66c44181b28ec3 0x147c3c086ca8f07 0xcc3c0c3b30d8a 0xce006867b032e) (w 0x55c3c3c7e70459 0x1d0c064871e8f23 0x220a3d3c2850546 0x1e9c0cb47ab8336)))) (q (q (q (w 0x1b2c019800d0cf6 0x55c0cf40338a9a 0x3433d81970066 0x340cb867b0f02) (w 0xce18e82dc801b 0xa20cbc09710b5 0x1a7216fc2df0ac6 0x1b2a29fc00d0a7e)) (q (w 0x8c178454d9046 0x14cc42f4015802a 0x88c08f82208ac7 0x5dc0b5411f8e3a) (w 0x23123c0c19b086a 0xd3406780830256 0x1ece0a781e68f4f 0x29c3dbc88d0011))) (q (q (w 0x40c08847b98136 0x1dc4004814f008a 0xd1c31141118202 0x1dbc2a9840b0956) (w 0x144c32e85370b32 0xcec0cb440b87de 0x1eca0cbc6990d6a 0x10cc367465d81d6)) (q (w 0x1b42367c46108c6 0x12ec08d845f0866 0x19742fe806501ce 0x1b243508653045e) (w 0x186c33984d9067e 0x1b1c36782cd06da 0xfe42bd819b070a 0x136635c833b0d96)))))) (q (q (q (q (q (w 0x3240a187b901dd 0x11d40d984d90d2a 0x1af40cd83a90076 0x13660cd87990d6a) (w 0x1b3e30786290399 0x1ee60cd87990751 0x1ee438783f9032d 0x15ec1c284d90d0a)) (q (w 0x1d7a26cc6cb0d7a 0x1eee35287b98b32 0x8bc09680ed0d29 0x1a9426c87bb0336) (w 0x62408844d98d32 0x87c34786a10a06 0x2a4132824f0446 0x22054c62d0d92))) (q (q (w 0x62604e8111815a 0xea234ac5150445 0x1cf411284750a36 0x31c07380ed0dae) (w 0x13640cd822f0196 0xc9c248869a89b3 0x124609b8414864f 0x1d44349824b0d15)) (q (w 0x1d4625685988d37 0x11c00447bb8aa6 0x1eee3dd854e8f83 0x63a3e1c3f910c9) (w 0x8bc2438653018e 0x97c12e839b0cfa 0x25c3f7439b8336 0x14543694487879e)))) (q (q (q (w 0x1f3612f867c8f8f 0x16623a8c7510a9d 0x14442a9854f0952 0xa5614a84148953) (w 0x1a123edc40b0751 0x9f402a47dd84be 0x3bc01880088fbf 0x8bc32e87a7032a)) (q (w 0xd441d482d70196 0x1fa60ca80088f4f 0x1fd605387ef845e 0x32c3d388018136) (w 0x1a623d3c3510752 0x13643d388038fba 0x1d263a482308f4f 0x8bc32e81950d55))) (q (q (w 0x1c3c1fc81970d0a 0xec1a8857b070a 0x443e4465d8f4e 0x14a429582748023) (w 0x1d3c3ff81b484eb 0xec23d81ff0cb2 0x20a441982748cb3 0x15c32c86c70efa)) (q (w 0x201213ac3f90af6 0x70c00481ad0da2 0xa1c12081c103b6 0x14dc13a80550332) (w 0x1894339833f0d42 0x1ddc34286170c36 0x1b1438783f9032e 0x31c06480e701d6))))) (q (q (q (q (w 0x1e9c01d865d0182 0xd442bd84d9070a 0x7060a185bc832f 0x65c0e1c7630d31) (w 0xd40a780ee832f 0x76c11487de83b7 0x1ad43ee87170156 0x1f6c2cb875e8453)) (q (w 0xcfc350825f0d0a 0x3041b9861b0ce6 0x1ae416783f90452 0x1ad4389839d0d62) (w 0xe140cb86990d8a 0x50c02a419789b2 0xc405381db01de 0x157c06f84588287))) (q (q (w 0x168c1b684f709f6 0x65c35240df8c2e 0x88c38e8188832f 0x99c36442298a2a) (w 0x65c05486850452 0x19b406f41978d4a 0x167c2ea819281bf 0xe0c0ff85248327)) (q (w 0x1af213ac2bb0c26 0x6640d64197832e 0x50c0fc817f06db 0xb8c36043838062) (w 0x19dc30f87c285c7 0x19fa26cc33f059e 0x16d22cbc24d0492 0x110e19d82ab0886)))) (q (q (q (w 0x89c00a832f0fd9 0xec0ff81b3036a 0x19840d645bd8192 0x65c36545d582ea) (w 0x105e02f8416832f 0x197629b85130a1d 0x144c1f786650aa5 0x3c403481e68cc3)) (q (w 0x1972355c0cb01e6 0xd14117800902ce 0x32c3db41678196 0x9141de834e8d83) (w 0x10d40b186c10a1e 0x14dc1108007000a 0x622122c5150f8e 0x1b0606586ab111a))) (q (q (w 0x91413786550d91 0xcfc06086a1045a 0x189430b866d06de 0xf3c1c3833b082a) (w 0x1ad405486850276 0x1b0435c83f90af6 0x198433287508153 0x91628980ab07de)) (q (w 0x21b232ac0cb0fa1 0xe3631a838d059e 0x37a330c3471091 0xe3206fc6170b4e) (w 0x31c00445a78322 0x1d3c0da80f5030e 0x1540ff8035029e 0x11dc46985370ede))))))) (q (q (q (q (q (q (w 0x1b1c37886b08ccb 0x11dc360c6b90d8a 0x1c3e0cb82d70caa 0x1ac435a84d90d41) (w 0x1b1435c85e309b3 0xd2441b84928e27 0xfbc1ee83630cc6 0x195433287130156)) (q (w 0x195438786c105ae 0xd8e361819705ae 0x3ca1eec6a70d55 0x9d2332c0c70136) (w 0xf7405382d910fa 0x199423c86450012 0x1fd435542758076 0x9d436143dd8196))) (q (q (w 0x79a13ac19706c6 0x2406380f500e2 0x191417a82f30576 0x200a17ac03b08f2) (w 0x12b4371427584ea 0x1dbc0ff868f00aa 0x1b1c1b1c16d02e2 0x1bc41b888d30a6e)) (q (w 0x1ac435c86b509b2 0x1b0634c85e30d8a 0xfe40b880df07a1 0x109c06c846b059e) (w 0x1b1435886b90d1e 0xa9c12282d70af6 0x1a643608197064a 0x9d40cb82d70caa)))) (q (q (q (w 0x196206fc6990fba 0x1dbc3638055029e 0xc9646985370c02 0x14b410885c1067d) (w 0x109c19d83250d42 0x199436286b90d6a 0x1a6a192c6990076 0xdc43e805511a6)) (q (w 0xf7419280ab048a 0xec13a81970cca 0xde34c87dd01be 0x1bba06fc0af0011) (w 0x1b0c23c82f30c8a 0x9d626086ba848b 0xc96355809b07b9 0xd8a1e8c7b301e9))) (q (q (w 0x1ac426c837111a6 0x1ad430086c7070e 0xf442de82ca86c7 0x1b1c1b1803b08f6) (w 0xc9416c86b90c02 0x144436186c50a06 0x1a643ee85130d6a 0x2201bc197006e)) (q (w 0x1bb43a1872f09e6 0x2342192c19b0196 0x12ec07b845f014e 0x194c2fe8035029e) (w 0x186c339833f0d42 0x15ec19d838706de 0x8aa053c3f90336 0x102c331845f027a))))) (q (q (q (q (w 0x29c35a87690156 0x1ae406080c70192 0x66c2a0810d045e 0x29e0cb8037064a) (w 0x43623888590e79 0x29c01b839b0d31 0xde35281c30d4a 0x1af2053c73506dd)) (q (w 0x169c0d64037806e 0x21f407981ff0182 0x6b2192c0ad0306 0xe3419fc1910dae) (w 0x3cc0ff80c1018e 0x7fc19f436390fa 0x1fbc06080c9071a 0x1ac41928363013a))) (q (q (w 0x11dc36186b907f2 0x79c43f43258d8a 0xcfe0ff820f0192 0x3ce04e80c701e5) (w 0xc9419f86d70369 0x1bc4363432581e6 0x1aa430086ae86c7 0xb8c35c86c506c6)) (q (w 0x195401b83250f7a 0xb8e35e819705ae 0x32c355872f0221 0xb2c0c181b48223) (w 0xc9617a847b067e 0x19b422b84f51051 0x1804363433f8b46 0xdc636186b506c7)))) (q (q (q (w 0x1b121cdc3870d69 0xc9435e86b906e2 0x3cc08882d905ea 0x4461718197006e) (w 0x146c1128413109d 0x3cc05482e38162 0x3cc17181110d7a 0x194a054c037032e)) (q (w 0x1b1426c8009032a 0xd401885e30d72 0xb5c32a86bd0076 0x4460cb80a90076) (w 0x27406381e701e1 0xd401b81970222 0x1c8446041118152 0x146c1128177030a))) (q (q (w 0x2c601d80310162 0x194c06387810011 0x2c4088819b045e 0x65c0548031006a) (w 0xb8a01bc6a5006e 0x1b2a054c0b101e6 0x8c1b240b1806e 0x17420b40f39182)) (q (w 0x184427a81f280bb 0x4de09b81408223 0x506165802305e5 0x13c26d85d903ed) (w 0x11c3cd404f80be 0x6343cd82fe80bf 0x20c41ef83f1008e 0xed417f418d8a6e)))))) (q (q (q (q (q (w 0x2b441541978206 0x7ce2f4829683cf 0x112a171c4c1067d 0x93c34642f58576) (w 0x10d432e43258d22 0x7c435f87fa867f 0x1dc00443658936 0x236046884486e3)) (q (w 0x7ca007c099001d 0x13b440482f7026e 0x1740fb40998796 0x176c09b84c1052e) (w 0x17627688090132 0xa5c20c81d9009d 0x2661fe8490809f 0xf1402683fd00b9))) (q (q (w 0x126c1918738809b 0x5f434b405d88de 0x7de21783da826f 0x13042d1866d0ecd) (w 0xed6057871085ef 0x14ac1fb82950abd 0x65c00442958af6 0x12740c683f107be)) (q (w 0x92435081d50a6e 0x14a42fa418d8a82 0xac21d85b10412 0x13b21e8c7650f46) (w 0x20240ec85c9105a 0xf6e1e5852910c2 0x157406281d90b71 0x1b921edc3db1122)))) (q (q (q (w 0xfcc3b586c504e6 0x106420a80c100b6 0x18ac06e80e10132 0x17742f2866d0ba2) (w 0x13dc35c82b30d62 0xd643d787c50672 0x4fc11a86410e9a 0x9ce1ca857b012a)) (q (w 0x171440f804f0ab9 0x85402d83f9018a 0x26420c841509f2 0xa5410e80dd01c2) (w 0x17cc2f385ad0c52 0x182c30a860f0cda 0x25409f823504e6 0x1af435a83950af6))) (q (q (w 0x63436180b10cf6 0x97c342825d0d1e 0x6dc2e88480809f 0xac38d84c701c2) (w 0x4c402b82030d8a 0x1b443dd86b10ee2 0x10f42d8860708fe 0x13dc27d86b90562)) (q (w 0xd643d785a10b3e 0x209404486410e9a 0x14dc1ca8095046a 0x1af409f82490d42) (w 0x5bc0b680b10cf6 0x141c311405b82e6 0x1b4425a87bb05fe 0x114101879b0dc6))))) (q (q (q (q (w 0xfcc3b880898a6e 0x16c3078629082a 0x634361804f02da 0x97c12e86850d1e) (w 0x9243508537072a 0x1ad435e857b027e 0xaa027c0b10cf6 0x8543b2859f0b62)) (q (w 0x1c1a02dc4ff0426 0x13b429481d9009a 0xf141e583950abe 0x179431585dd0cda) (w 0x15ec2d485f1052e 0x5fc1b8404d827e 0xfcc1fe808907b6 0x19b42f88297009a))) (q (q (w 0x15ec09f85dd0b52 0x1dc402b854103aa 0xf3c342868f0a6e 0x1af4058867b01ba) (w 0x16c15987a2809b 0x384026821d09fe 0x1b0c1ca8095046a 0x1dc402b83c30952)) (q (w 0x4fc12486a10a6e 0x97434780b10cf6 0x1ad402783cf0d0a 0xacc18b404d8d7a) (w 0x15743d183fd03b2 0xa5c27c84ff0eea 0x19b42ef85f1043a 0x1342e585cd0b9e)))) (q (q (q (w 0x1b0c1ca8095046a 0x1dc402b83c30952 0x4fc12486a10a6e 0x1a3c058867b0af6) (w 0x13c1e7868504ba 0x43a026c6bd0d6a 0xbfc25a877303f6 0x90c1208009020a)) (q (w 0x15040ea884b0fe2 0x16e29b87710ede 0x8543ba83fd07b5 0x16b414b821d01ba) (w 0x185433685f30bce 0x25411a804d0c16 0x9bc29b877100ae 0x1a1412e868f00b6))) (q (q (w 0x1a8402783c3079e 0x1af42bd813f0492 0x136058867b0d6a 0x175c2f483d10c49) (w 0x166a04cc173072a 0x21ac372802b0186 0x7bc04c86770c56 0x5cc0b7857b052e)) (q (w 0x8d404a80e101ba 0xf4204cc13f072a 0x2642f7866d0bae 0x25409f823501c2) (w 0x2660b983950af6 0x17c4061c62903e5 0x15ec2e585cf0cda 0x19b42f980c2818b)))))))) (q (q (q (q (q (q (q (w 0x26430586150c1e 0x102425686c7018a 0x22437183f30256 0x1340b682190406) (w 0x1dc402b805b04de 0xf2c1ca82350ede 0x1a3c25486c3078a 0xf0c1e7868504ba)) (q (w 0x9243508537009e 0x1ad435e857b027e 0x1363b180b10cf6 0x1062027c5df0655) (w 0xd6202dc3cb0642 0x229c26e40898562 0x13602686a48133 0x1a62061c3df0695))) (q (q (w 0x1fe408f40c5809a 0x43e06280dd8a2a 0x4ae3ad831b0da1 0x4c643482630d1d) (w 0x316062810f0d0a 0x145434a807d023d 0x994364407d914a 0x4fe08087fc821f)) (q (w 0x5aa0b9c2670d09 0x4fc0b9416b832a 0x4fe347817d043e 0x93c35041738d92) (w 0x5ce08786c902e6 0xd44062804d0d32 0x1b12062c5570526 0x1ff4342418d88e6)))) (q (q (q (w 0x2ce0598686836f 0x1fb401a815901ed 0x1f8c428845a83b3 0x191a0f7c389059e) (w 0x11720f9c2fd0a7a 0xe243ae41fb88d6 0x5ec36942198676 0x324301417b8a2a)) (q (w 0xe9c37380f101ee 0x9ce1308698846b 0x8ac25f81dd0469 0x11d40d988410012) (w 0x3da0eec03b0336 0x12ac4294235806a 0x1d4c1f283d705fe 0xa5e3d084ce852b))) (q (q (w 0x11ec0ff889300a9 0x33407f80828563 0x3fe2c682948107 0x13a427584a109a9) (w 0xace1f3811a852b 0x65e0cb853d05fd 0x40c08a83d907ce 0x1a1c05080b2822b)) (q (w 0x201c37a85b48143 0xc5e1c487b08167 0x1a0218dc485086d 0x93c1938325026e) (w 0x11c15941378526 0x6fc004814705fe 0x78c120884b0372 0x4fc34c41b98202))))) (q (q (q (q (w 0x5ac3fe413f84ca 0x4fc110821f0a0a 0x1a64347868502fa 0x99c13285570526) (w 0x1a6209fc6c904c2 0x34402a41bf84be 0x1a3c0bd869884c3 0x4fc33d825f04c6)) (q (w 0x1dc435387d68567 0x14440fb41d583aa 0xc860ab860883ef 0x862192c5230c69) (w 0x148c0fd42198a46 0xc9e017861283f7 0x1baa13ac57904e9 0x148c1c6432b88d6))) (q (q (w 0xd2e2bf83648673 0xb8a17bc51f05ed 0x148c0f742e38a3e 0x4de133813683df) (w 0x110a133c513058d 0x147c43842c78712 0xd962b9866686b3 0x121a000c4f10001)) (q (w 0x148c1954371870e 0x4de13281368657 0x1c8a000c33b0001 0x20ba0bdc62d02f6) (w 0x232c26f86c3091e 0x75418943878982 0x1a1431683e90d32 0x1520eac5370a82)))) (q (q (q (w 0x754062438d846a 0x75633d82b3027e 0x19ec09f817b0d31 0x15640ea871703aa) (w 0xf3c37e417b8cf6 0x1a14098813e83ab 0x1b3a098c13f01ba 0x5a421b42b3879e)) (q (w 0x3434c4169891a 0x6fe09881be874f 0x80c00487570031 0x1dc408081b90fe2) (w 0x660f185371096 0x8f405e801f0e35 0x80c08b811b0206 0x1dc400c8155008a))) (q (q (w 0x1a1418983e90a6e 0x3541a880c50d32 0x6fc098813f02f6 0x1a6200cc131074e) (w 0x6438b40bd8262 0x153401b4019817a 0x1ad4054839d0746 0x642ab82930cf6)) (q (w 0xb6057802c806f 0x22054c0190d69 0xe8c0ec40bd8046 0x55605783608207) (w 0x1bec06588b305ad 0x6e601b81c282f7 0x99c2f083470955 0x5520e1c3e10b1a)))))) (q (q (q (q (q (w 0x144c07f41558586 0x76605782ea81ff 0x9d4004865f0d1d 0x40c36386c5015e) (w 0x1a8429b81c30f7e 0x144c374826f04e2 0xa4c05883e10746 0xdc34c800d0aae)) (q (w 0x70e361867b0152 0x108427a831d0131 0x38c25d840d1042 0x1edc232812d068e) (w 0x9d43628435067e 0x197c347849b03e2 0x1ba40578009032a 0x5ec16a83e10a26))) (q (q (w 0x155c14980b10746 0x1a6433d80a9001a 0x11bc0dc81c3006e 0xe3204cc6b10d86) (w 0x40c14482870dce 0xa4c05883a30132 0xdc34c800d0aae 0x119204cc67b0152)) (q (w 0x67421a829103d2 0x7a43df40e38012 0x16ec07b84650dce 0x38c0028031015e) (w 0x1b140cd822f0192 0x264350852d0166 0x1ac41f085130dd2 0xe8c0bd82d50d72)))) (q (q (q (w 0x342ab82930162 0x19ec05480370d32 0x2660dc81c30d86 0x1a6400680ff0161) (w 0x1b1c2bc8098815f 0xdc2ab8293015e 0xb4c0dc80a90cf6 0xdc34c81b906a2)) (q (w 0xcb444340998152 0x4b432983470dce 0x9d4362833f11a6 0x6540b3865f0d1e) (w 0x144c37481d90012 0xa4c05883e10746 0xdc34c800d0aae 0x21fa057c67b0152))) (q (q (w 0x4f40ce41038296 0x2bc13a86c503ba 0x65408185d50d1e 0x144c37481d90012) (w 0xa4c05883e10746 0xdc34c800d0aae 0x2be33d803b0152 0x4f623d81ff0e9d)) (q (w 0x2bc36184790c89 0x24081813d0d8e 0x1ba404c81d90076 0x6e41f083a30a26) (w 0x342ab82930162 0x19ec05480370d32 0x129c33082fe8133 0x154a081c513096a))))) (q (q (q (q (w 0x77c22f413d8a6e 0x7b42dd81ad00aa 0x32407180050062 0x2cc362819b045e) (w 0x155c0bd86b905aa 0x9c4350852d0d62 0x1ba4081813d0d42 0x1a3c0dc851307c2)) (q (w 0x2a41d186c302e2 0x342ab82930162 0x5b433d80370d32 0x22059c5790132) (w 0x38e28b81550dd2 0x5b42ab829302d5 0x9bc3d0413d8132 0xe8c0dc83e101c6))) (q (q (w 0x342ab82930162 0x19ec05480370d32 0x19241c341558166 0x11b416782f70c5e) (w 0x1ae416a80db0d8a 0x1a3c29b86b102f6 0x7c40aa83e10772 0xf842bc83b90d1e)) (q (w 0x155c14980b10372 0x2a401b8699001a 0x10c409e80b30cf6 0x2cc0dc83e101c6) (w 0xa4c05880a90746 0xdc34c800d0aae 0xed422640b38cf6 0x36e15b84790e62)))) (q (q (q (w 0x6e406d80af0d85 0x2c405483a30166 0x1a6400685570526 0x2640b6867b006e) (w 0x27e04f80de8133 0x26436380ff0371 0x19ec00680b10152 0x155c14980370d32)) (q (w 0x2662148454806f 0x28e00480a30231 0x2be3f881e305fd 0x2ce28d86f7023d) (w 0xfb402580b50145 0x892051c0af0202 0x4543e040af8a36 0x1f7205ac1010236))) (q (q (w 0x106c17f85ed020a 0x1a3c08184a7096a 0xf842a9854f04ba 0x6435a85130a6e) (w 0x1c5c09f81310d32 0x1a6206dc1310d32 0x38e09880df84ba 0x3fe14984d70f71)) (q (w 0x1cdc081c25f0ed1 0x4fc2a080ff04ba 0xa4c0988699009a 0x36c2ab854d018a) (w 0x13609886990e2e 0x4c434c801905a5 0x1a1200cc13f009a 0x31606e804d849a))))))) (q (q (q (q (q (q (w 0xffc08380c30171 0xd0c188878f103a 0xe64270855306be 0x14dc1a2851307c2) (w 0x15041a881028173 0x144c29b87bb0d32 0x2a405c80e30d1e 0x35409f80190262)) (q (w 0x1c5c2ab8293006e 0x34a00cc1310d32 0x51c05a40378ede 0x28c080828711ba) (w 0x38c347871707c6 0x641d081310d32 0x28e05481bf0d0a 0x24a05ac24b0d41))) (q (q (w 0x15143aa82b50096 0x1a3c09587bb0b32 0x1a143b480a301c6 0x642ab8293037e) (w 0x2a428983510a82 0x1f842b44019827e 0x19bc3bc87088097 0x28e25d866e8127)) (q (w 0x87a054c3bb0e11 0x122c0e840b9836e 0x2dc10c40db8906 0x66c36240e3862e) (w 0x30e20280c281ff 0x40e24581e509a1 0x1d62062c0c50d41 0x1b2a01bc84b006e)))) (q (q (q (w 0xa2c11541058032 0x45601c82f0820f 0x1a12044c3cb0111 0x1b2406ec69901ba) (w 0x24604888888233 0x92095c3af057d 0x9ca017c02f02fe 0x1f2098c6c902e6)) (q (w 0x31434c81310516 0x17a062c1310d32 0xbfc0cb800902fe 0x18fc004405f8202) (w 0xa2c3b8884b0406 0x1ed4061805f096a 0x97434781010032 0x97c34282490d42))) (q (q (w 0xda02fc131018a 0x1a14350805f0516 0x354062825f0492 0xde00c81310f6a) (w 0x19fa02fc2b1096d 0x1a2a061c26304ba 0x19f2061c0c30f9a 0x21a434640c590d2)) (q (w 0x66414682328263 0x1b840228054827b 0x6401b86ca827f 0x127c0b881ca806f) (w 0x144c0f08368828f 0x59e0cd84cc82ab 0x5ae32d888f0eb1 0x12e29d804b0cb5))))) (q (q (q (q (w 0x2c60ac81490161 0x1752069c12301a5 0x1cac18b4159832a 0x8ac3ec828e82e7) (w 0x65e325844482f7 0xdca04cc4bd0131 0x174c2a1419b87f2 0x185c33680a6833b)) (q (w 0x58422f40a78a42 0xc9431c81ca8373 0xa7c0ab827a837f 0x1c640aa41c3854a) (w 0x8220aac5130ea6 0x72e00682110a5a 0x1e920e8c47905e9 0x11d40d841d9885a))) (q (q (w 0x17c0eb41b18076 0x2a40e282f90256 0x1e543cb81f30212 0xa740ae87a10c0a) (w 0x8b413087f70e3e 0xa84141871e80bf 0x5cc3fd4109854a 0x5ce09c870a8257)) (q (w 0x195a0eec0311151 0x1f920efc5890f26 0x3ac39441e1873e 0x9e412040eb8292) (w 0xa142c2856a83c7 0x1e440f041e58a62 0x4aa0f0c03b0196 0x145438041e982e2)))) (q (q (q (w 0x1c0c08883528433 0xaac1c9857d079a 0x89636a86c48223 0x11f2119c45305ad) (w 0x114c16c423d88a6 0x92621986c48483 0x1b1212ec4610d89 0x1194362426188c6)) (q (w 0x99e23a86c484c7 0x1b12138c4710d89 0x1dfc3624273886a 0xa1e3e986c484eb) (w 0x1b120cfc19f0d89 0x117c362428d8e7a 0xa4e3c186c48523 0xeca15ac4b30d89))) (q (q (w 0x1eac36242b788a6 0xb4e2b186c4857f 0xc6a086c10d0d89 0x114c14a42d788a6) (w 0x59e0b386c4852b 0x1b1216cc4531031 0x76436241b18362 0x6e60dc86c483b3)) (q (w 0x5a2081c4530205 0x114c02f416988a6 0x13dc27d819c80bf 0x11bc15584970222) (w 0x452088c3cd0afa 0xa7208ac47b065e 0x67613d8055067a 0x210a13dc20b08a1)))))) (q (w 0x15d2175c6170b46 0xb3c29187e30f12 0x50e3c2814285eb 0x1c7a0d8c0ff0361) (w 0x77a17bc2991102 0x1dec3e541df850a 0x55c14087ec8623 0x3138292))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,487303126885849985665942617435662641807364),(6,974901),(7,93091014735466093991051269),(8,31133492715769048275918866),(10,8560226109437932511365),(11,11141095477),(12,1040449),(14,6641399885817031630873),(19,1044961021390069893),(22,7969952794534355280005),(23,7231902881003271716997),(25,99139628415845147576156228),(27,532505),(36,66498483964537087903080581),(37,77380661150600604134162586),(38,10469515323),(39,1032469801304868079467978063892),(44,106390194929471083826520073),(45,871548477452536439869004161056),(46,911162558709686628011282538541),(47,1544942598231190275467295800237021599244048684914310217831),(53,1153027618217582729),(60,130869245464505973024653331),(62,139100973129909),(65,945843343459516563),(67,11543207989),(68,102762421346443917250895892),(70,12544182333623511719955),(72,12544348967910376710169),(73,77077802506398439641931922),(76,108203214796076295335501894),(79,117108861247637),(80,9297974253752610160668),(81,140202632241263),(82,117110136389781),(83,8376952117345761143288168184471574),(84,122606016749714),(87,117110136406164),(88,9371729704300569567350),(89,1745077),(90,12482781229),(91,2810197),(92,99516809494556),(94,108312969625746),(95,7822230225905956069522),(97,98967590502465),(98,1139510221996392476),(105,963858841145106578),(107,12953575482),(108,108858161438793),(109,8818602109914232160396),(110,16978968604),(111,12080128045),(113,31133566520765790011596820),(116,6494001601654664929431),(117,119309964943513),(121,604183655912936430039031128212),(127,1368166),(128,102815948365981),(129,131957435752551),(130,2080833),(131,17114292390),(132,17181450400),(134,125903880388710),(135,16911966253),(136,4612194980717128228937),(138,1085478024404041873),(140,8321925148),(142,12483272757),(143,16376045714),(144,97318457319579),(147,122607426191521),(149,279804977465557526442846486548),(150,1360031),(152,1139512972453298220),(154,125905154826293),(155,1135009370947428417),(158,17114194070),(159,584378427566128470182600097949),(160,574473094970082794893888233608),(161,783712657094082693),(162,106114550341789),(163,107599010095646715792498733),(164,106114550341785),(170,140754468872405),(172,95118695841928),(178,128655344099495),(179,140203907399782),(180,125359560679527),(181,1148535565274398872),(185,174245675832699733647424816328751397969945),(189,140203907424422),(196,99516675203221),(197,15369412781),(198,16175145062),(199,779214005873033361),(201,207187025617633284),(203,13614183572338788302884),(205,846789374619841371450957676566),(206,9224241334399008096400),(207,106113140916326),(216,110511925698662),(219,99516675170332),(220,8781668110260350771302),(221,2596428236965737301246493317472292),(223,32644797613785567904186404),(224,95668317429913),(225,1153027620029726873),(229,15237582615918338859061),(230,871543943390394556651951104032),(232,1062975419631042693),(234,844313795997921729416268087325),(236,1099008066819752038),(237,707149264204234897),(238,1044961019443748997),(239,140203907358873),(240,118210990448793),(241,137451907014826),(242,140204712902849),(243,99517413400709),(244,279804977465557526443383431188),(246,95118897062021),(247,272378244514514779922241994774),(249,8670825501387631329426),(250,1044945627421900945),(251,1139539913710534820),(253,31133566489239492302782484),(255,16174686366),(260,15237560108916392214578),(268,1148557009039663285),(269,1080978822957408400),(274,132502963421286),(276,16980025497),(281,13423403111),(282,972865490711117969),(284,8449577170192731324580),(285,52175768967025015422452630625523744794),(286,1080992018976014439),(287,604179122219715898804582826132),(288,14362927207),(290,7969898772229077925988),(291,1067482317055287450),(292,15772442726),(302,1044959371652808806),(304,1071984267951915110),(305,1071980969417031782),(307,15638012006),(308,10469417005),(312,15638241382),(313,15235047526),(314,134705745281126),(315,15369551974),(317,7674714817362455044236),(318,12550660246),(319,140200686084266),(323,1126034061355409510),(326,127554355789926),(327,17114325136),(328,1071980970490773606),(329,1044941226690805862),(330,5192925808548235067928442960199783),(331,14429962372),(333,141300197499030),(340,6862981524623493144709),(343,107598235323386771469148165),(344,1085478022793167006),(345,6916581478613796245965975121559581),(346,1148547110884655206),(347,14362271847),(350,17114341429),(351,106114751602790),(355,314470925933374893679555715092),(357,574473094970082794893887996036),(360,139104127500461),(361,1139544861915627622),(363,1067478471247413351),(364,1080995318114664551),(367,6653284013773808845578436851466244),(369,1022577162761933733861903810598),(373,8376927351593282970459234346778646),(378,267426182052135883570458206230),(379,1157531218985926809),(384,106390194929471083827011616),(386,12544182333624451440660),(392,106113140858982),(393,12953329817),(395,12544240881519320178708),(396,9003042556543501631629),(400,869278850789572753),(402,13208332683068834390054),(403,8449491577607535337605),(405,32644797613785568709779494),(412,255046177048825342514161827862),(416,3911101602428839280644),(421,279804977834492407918379769892),(428,2596462902913799231692911522856998),(433,72540235113798766175117397),(434,4686036006804967432240),(438,96768768639112),(440,12544222867120810532893),(449,779209057466761349),(453,12544177830023884120084),(459,16912957493),(461,116554742833239),(483,871548477969045275582340005917),(489,134152566505605),(501,1228902),(521,134152566546565),(547,9335115478367811158212),(548,1130533264211648676),(549,1062977070777794724),(552,7674638256168789745804),(585,1139543212245663908),(588,12953239610),(593,596743320480203008157689331852),(594,102265050898485),(610,65289410742128095838478472),(613,8670987623278172209315),(631,95118830092434),(640,15790962431127678763058),(658,125907571703941),(671,139652339499127),(678,17047404663),(680,140754468831452),(682,9335083922380335382668),(685,12953542822),(688,1031438677367636101),(698,13134568225872584286281),(705,141304359002208),(707,141295700803680),(715,98966516015163),(718,213862125879372),(719,216056316706820),(721,3383655),(722,11141324947),(725,3514709),(729,1062978720045375689),(731,126033542186047456325828627),(735,15385134061506068627506),(737,3481929),(739,13208440776058035019814),(746,779214005940240520),(753,963886881912397913),(755,3547445),(757,3547451),(762,216061149134924),(763,10469466165),(764,2576145825246207174060566898851862),(767,3481959),(770,14429962387),(774,115457138711704186097770583),(775,3449173),(779,3383639),(783,3514711),(790,139100368904345),(792,3416421),(793,3449189),(798,3449191),(799,1062946280693801093),(801,140200686084250),(807,7674638256168252833925),(808,462835196582496216241123188548110716911641),(811,17114013840),(813,140200283291802),(820,12752003231),(821,138554573095021),(823,140203706269883),(833,779214004799283336),(845,102266662387777),(847,88520954880096),(851,89070979195029),(854,316946806270209086154976133165),(857,5977452229146098933896),(859,83568588398613),(875,12148056210),(876,3911115109376611991556),(877,3416405),(878,139103926198485),(879,3481957),(886,14429765779),(888,4685981958111478079561),(889,12148121748),(892,3137905),(895,12581255987749882527836),(898,106109717618733),(899,3911115109377417396240),(901,21270224100671354205007912149505785888),(902,21270224100671354684636769964616515664),(906,119310501748832),(911,12953460894),(914,1148550409084076192),(915,12752019606),(916,12953444502),(917,2924885),(918,1153061709118554305),(919,1335446),(921,14362632344),(925,16980025508),(927,118210453528729),(928,972865490711134353),(930,869299193499590809),(931,132506520494216),(932,104464209068176),(933,12953542806),(935,127555161317512),(938,16980598988),(940,17114292374),(944,10470006837),(948,121504357056540),(950,911162256478263253401684680784),(962,95667780509840),(963,12953239696),(964,2924887),(965,1053968221517553861),(966,1139531116543770772),(970,137451907014810),(971,7010605014608906477714),(972,14429765785),(974,73753035317191153861034117),(975,119859250946199),(976,1556643),(980,14429962393),(982,16911917109),(986,16980598910),(990,1876149),(996,3800475185030400983044),(997,1556582),(999,140750441922733),(1002,1044945626281066649),(1004,132504641388689),(1009,103367511405016791560798230),(1011,12953575568),(1012,11208376452),(1013,1556655),(1014,12751937680),(1017,972888031169290388),(1019,14429962399),(1022,99516675235989),(1024,86321931665557),(1029,115457138711699237825396795),(1031,2292179711696774761222180664901661),(1034,963857191877664917),(1035,117658885488789),(1038,139104127590618),(1042,12544222869320035377172),(1044,115457138711704186299146334),(1048,1139548160047939757),(1050,1139541013557977306),(1053,71333744593204226374762653),(1055,17114341526),(1066,140750441652369),(1067,106114550227088),(1068,15369281682),(1069,2596388618048038948790389746933780),(1073,972865490711019543),(1076,16980025517),(1083,127554355789863),(1085,1153027619291373721),(1086,972864940955304072),(1095,117658147291287),(1098,1044945626281050265),(1100,108203214796077944535818278),(1103,140750441898160),(1105,869299193499730077),(1112,8117346603139205382289),(1116,107598235323386772274618404),(1117,1044931882184147077),(1118,127554959843461),(1119,127555161342085),(1121,64382863798220936614838405),(1122,122060220711059),(1123,17181450397),(1125,13134590743870720876589),(1126,9224335913290657390744),(1129,1532079),(1131,118210453422224),(1134,117108861280405),(1135,1044931882184392850)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s1453857,get4 s1453857 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s1453857 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (w 0xd418dc7e70fd9 0xd7418980f7065f 0x7f4090433d86b6 0x227c13c87950542) (w 0x1bfc04841218a6e 0x1f9c3e5409187aa 0xd0e07f87d9067f 0xa4e133803b0525)) (q (w 0x8d21a3c3210f0d 0x11e43ce423582ae 0x88428d80ba86b7 0xd760028007043e) (w 0x195a1afc47b1129 0x31c3ac4361806a 0x896188822486d3 0x5240cc80e90e51))) (q (q (w 0x41608286a481d3 0x70a1b9c20d0fa9 0x4120e1c58f041a 0x164435e41058b02) (w 0xe362c586bc870f 0x1af21c9c3e10d79 0x164c35e43998746 0xe7e1f286bc873b)) (q (w 0x1af21d0c3e70d79 0x100c35e43a38802 0xcb619686bc874f 0x1af21d9c41f0d79) (w 0xca435e43318662 0xed620e86bc8653 0x1af20adc15b0d79 0x53435e43b987ae)))) (q (q (q (w 0x52e0a586bc829b 0x1af20aec15d0d79 0x108435e43bb8846 0xf2e2078406878b) (w 0xcca1e6c40f0811 0x103c19b4333881e 0xeb620783ac866f 0xeba1d5c40f0755)) (q (w 0x103c1d443af881e 0xf4620785948753 0x4121ebc51f0d95 0x14c05841058b1e) (w 0x4de2a081368163 0x19a213dc15704f5 0x11ec1b94125824a 0x1762bf805c86e7))) (q (q (w 0x66a025c28b0095 0xa2c049419b8a42 0x1c7c01c81ac8127 0x6543d0812d0fce) (w 0x53402a417782ee 0x49c16c856c87b3 0xa7c150820d03fa 0xa7a093c5850432)) (q (w 0x143a10cc589041a 0x45a150c3bd077e 0x12dc17c83150216 0x1f9c02281cf037a) (w 0x40441d829d0506 0x45e19682ee8203 0x8ba0dec81d088d 0x142c1b3800900f6))))) (q (q (q (q (w 0x144429985350f16 0x5e40d285330dba 0x20d422742d9830e 0x1e2c284851105b2) (w 0x14240de85330a6a 0x6f629985350f16 0x1a9213dc27b0635 0xf3216cc7b50032)) (q (w 0xebc14b837b0506 0xe1c37886b904f6 0x1ac429885350a16 0xc3c16085510466) (w 0x11240ec83190612 0x20743aa86c7089e 0x1424288849305b2 0x6f60de87b50a6a))) (q (q (w 0x4d40de41d9830a 0x76434c85370d42 0x3fc37682d4837b 0x1adc35a41d984ee) (w 0xcec1c4835484f7 0xb6603081ac8583 0xbbe0a6815d00a9 0x3fc0c68205035d)) (q (w 0x3f436c430982fa 0x57408440fd81f6 0x1be4405430f8fce 0x43218cc5770eda) (w 0x152086c3eb018e 0x31c04d81db0106 0x27406383468107 0x1f9c3f588d6813b)))) (q (q (q (w 0x81c02081d68637 0xd1e07f855a840f 0x16ba1a5c1710695 0x3242ea43558b3a) (w 0xd740ca872f01ca 0xc3a072c6f302fa 0xe7414f435d873a 0xa7a1aec20d06ba)) (q (w 0x424187814d0e3e 0xe9407b430f870e 0x61c1ad437b8076 0xe760fe814886b7) (w 0x1521dec7150fe5 0xb721dfc69f0296 0x1b2a181c3070606 0x1c32183c6c70aee))) (q (q (w 0x14b41fc83cf0646 0x1ac435086b50d72 0x14fc2f186cb0d0a 0xca41b383a887b7) (w 0xc2e28685050616 0xca636585730d91 0xc2c19983b30211 0x89407f82930522)) (q (w 0xc2e0ab80f7057e 0x1a3c34280970255 0x1a6435886b90d6a 0x44c363812b8d86) (w 0xccc3cf8399076a 0xc2c26982fb05fa 0x6c0bf864f01ee 0xa4c05e8009003e)))))) (q (q (q (q (q (w 0x5b415f8225068e 0x67c0ab8053021a 0x1f2c142822f018e 0xe1a00dc0ff0f32) (w 0x4ac24d887b0376 0x2f635886b50d1e 0x44e2b8887b0255 0x1b1c08980bd0d85)) (q (w 0xa4c1a782870a3a 0x154a05ec2bf044a 0x44e28982d3067a 0x44c1a383970d31) (w 0xbf42418489017a 0x9cc0dc84bb09a6 0xa14063801b02ea 0x3fc3e58799045e))) (q (q (w 0x4340b682bf044a 0x1b5a00dc19f00a6 0x6e188801b013a 0xafc00d83110359) (w 0x27c35a401b81fe 0x32438f829c817b 0x55e075822d0227 0x1a140c482530d31)) (q (w 0x65411386b30642 0xa6401a86a1035a 0x55e0ab87e704f2 0x67e17b832f0359) (w 0x52411a878501e1 0x32c3a0831a81e3 0x6ee3b086988373 0x66407881890d4e)))) (q (q (q (w 0x1b240ab819f032a 0xec43180a6844b 0x1bc41b886b10c16 0x1a9c363839b0d0a) (w 0x163c34c809f017a 0x6c1fc82250e76 0x5240dc86b90ae2 0x67c0ca819901e2)) (q (w 0x6ec36440a782ae 0x29c1c381890d4e 0x67c0ca819901e2 0xa72053c6cb02ae) (w 0x29c32b82850416 0x29e0cf81990292 0x29c084839d01d1 0x3a60fd86b0814f))) (q (q (w 0x68c01a87e70461 0x1cbc04f4109814e 0x42407782db0752 0x1a620abc7290292) (w 0x6140c0819f810e 0xd7436382c70d86 0x21400d82790d42 0x424077883f0d96)) (q (w 0x1ad405387290292 0x55e35c81570732 0x55c11881a10539 0x3d405387290292) (w 0x55e39481490212 0x6e600481790479 0x55c06382db0036 0x6cc1ae80a7003e))))) (q (q (q (q (w 0x32438f8113044e 0x9a20ddc0f702ae 0x1b0c07186b50156 0x5d40bc83f90d1e) (w 0x1b5c00486cb0d32 0x2140ab80c70d72 0x1c9400d80a7003e 0x3dc0ab80c90e3e)) (q (w 0x240dc874e81c7 0xb6c00d81bb01c6 0x55c064871f018e 0xc4c05380f7003e) (w 0x11ac45c40e3865e 0xb3c3f18789084e 0x1a1412b86a082f3 0x1b242c788c70386))) (q (q (w 0x1b1c30c8631028e 0x1a6416786f10336 0x5e435a83990dae 0x1ae406388590d86) (w 0x55c0608385056e 0x1a3c071801b02da 0x6fa0dcc0a702fe 0x8f424d88bf0322)) (q (w 0x6e436581df0d8e 0x5b400d817f0d1e 0x1ae4064871f05b6 0x31c05388590d86) (w 0x3ec2db41b982ae 0x1a1435082150116 0x163c46381c30326 0x125436484c90682)))) (q (q (q (w 0x51c157830308aa 0x18c42e185ff0882 0x66c19c86190c3a 0x8f439286cb07f2) (w 0x57c0ba874f0d1e 0x1ad41cc81b90012 0x1b0c213846b02f2 0x1b5c167869910b2)) (q (w 0x3ac07686b9056e 0x32438f80e3070a 0x6c0ab80c1018e 0x22e16d80a702da) (w 0x62435385f70d31 0x1cbc350814901de 0x32c39f87290212 0x94c24c408b8116))) (q (q (w 0x524077809b0d0a 0x27406386990e52 0x26e04586b10076 0x26c0b187970e4d) (w 0x44a04ec279014e 0x2dc1b740e382b6 0x38c1cd83f906e2 0x1a6400d82b70182)) (q (w 0xcec053809b0dae 0x1ac40f086b90d6a 0x52407740eb8116 0x232c36340ed8e52) (w 0x1b2c30881df0dbe 0x3b407180eb06e2 0xec00d86b5017e 0x22c35881e10d72))))))) (q (q (q (q (q (q (w 0x216436186d70d32 0x5fc34782790d0a 0x29c04d809d0012 0xe9446980f0817f) (w 0x27400480bf003e 0x26c04586b1014e 0x7c12986a0803f 0x26c36b86990d0a)) (q (w 0xd8c365401f814e 0x1f9c14282270fb2 0xef4064871f0e8a 0x78435c803b01da) (w 0x2164361808b0d62 0x54400d80a70136 0x1e84353403b803e 0x27600f86b50076))) (q (q (w 0x9e436581cb0d41 0x232c317809d050a 0x5d41b9868f0d8e 0xcec01d86a702c2) (w 0x1ac40f086b90d6a 0x1b0c00d84270116 0x26c36b869910b2 0xdea00dc01f014e)) (q (w 0x7c0a8801b0156 0xdc200dc08b0d62 0xee417f401f8c16 0x8f201dc54b073e) (w 0xe1c01d408b8662 0x26e05b83708077 0x59204ec0311175 0x29e2b7866f0a72)))) (q (q (q (w 0x29a055c51b07a5 0x7e41b640a78206 0x2b428c83d2816f 0xd340cc8082817f) (w 0x11dc0ee40838f32 0x1494039856081c7 0x2b4020802e80e7 0x3b628a841281d7)) (q (w 0x64351828b0d99 0x3c60658229045a 0x9f435381db00a9 0x3c434d80c311a6) (w 0x32c39781c904ca 0x19fc35381da81e3 0x40e065880081f7 0x3bc08180190d11))) (q (q (w 0x1cbc07d800d0162 0x234c02a80350eb2 0x2c606587a90512 0x2c412f80190d39) (w 0x22058c0cb0eb2 0x1294041c0830706 0x1cbc05886930d36 0x4dc35140b18196)) (q (w 0x6436587590262 0x2c606580f10162 0x28634880a10de5 0x286050862d0189) (w 0x2842cb80830d35 0x8dc126824f0496 0x20e065872f0162 0x20e041801b0d49))))) (q (q (q (q (w 0x28601a869f01e9 0x92041c0830d71 0xac2058c2c3030e 0x22a062c1150046) (w 0x22f40208075065a 0x564004808b8406 0x32e05080c700a2 0x56406580ff031d)) (q (w 0x32e05080c700a2 0xc1401483c906a9 0x17ec30582e10582 0x12f403a82eb063a) (w 0x10434282cf0712 0x1b1c19d81ef0016 0x1ad400486a70d62 0x6442338479013e))) (q (q (w 0x60408681ad036a 0x31c04280cb0e8e 0x35405080f70182 0x15c34c800d0106) (w 0xa602881590406 0xbc03a82a70065 0x31c07380090082 0xe1402881590406)) (q (w 0x1f2407e80788067 0xb0418282ad0792 0x214350868506ae 0xcc07787590d66) (w 0x17fc22c84fd0856 0x187425e85fb0c16 0x1f8c0f782eb0c42 0xcec1c2805102b2)))) (q (q (q (w 0x1b1c2368083059e 0x6040d681910e8e 0x17dc35040798406 0x1e406087590d66) (w 0x1ad40288159001a 0x1ac400c86cb0732 0x2140fd40798e2a 0x31c2d280ef0322)) (q (w 0x1e404586c30012 0x1ad402881590106 0x1e638a86b10732 0x1e407f85a50d05) (w 0x2da014c6990052 0x32402a815909de 0x195c3654079818e 0x1b2a014c0290032))) (q (q (w 0x6403c8749051e 0xa6014869f0296 0x1e61d183b90775 0x1c0ca86830cad) (w 0xe6c0ea83708143 0xbc0168699017a 0xbb42bf813b01d6 0x22c363831d05ce)) (q (w 0x22f403982b108a2 0x1a9402882030082 0x90401880b70036 0x20c1b5817f0362) (w 0x1a9400c86cb0cae 0xbac2fd408b8036 0x27c07780c10066 0x22f42338031005a)))))) (q (q (q (q (q (w 0x20c167836b056e 0xbac00f86848067 0x3d407b80c10d4e 0x36401986b50752) (w 0xb5401886990052 0x1b2c32b88bd08ce 0xadc00d86a50032 0x1ac404182cf06d6)) (q (w 0x1a0c0c880ff03ce 0x1a9400c86cb0cae 0x7e00480310036 0x3dc01782e91179) (w 0x1a1435380470286 0x5fc05b801f0116 0x28200fc0090062 0x1a9400c86cb06c2))) (q (q (w 0x1acc026402f8036 0xda432b86a1006a 0x64365801f018e 0x7e017801b0d4a) (w 0x14bc02d84c30e0d 0x18a41fd83f508ae 0x183c42d85a30412 0x8441b880970c16)) (q (w 0x1a82019c57f0676 0x4f40e08685049a 0x1b2c1b4801f018e 0xd600d86a50032) (w 0x8f432b80410945 0x2dc0d6809d01fe 0x195a023c03102fe 0x1b2c023804d8406)))) (q (q (q (w 0xbc00d86a50032 0x13436540478872 0x13600d86a50032 0xd4c43483d50d91) (w 0x18ec04b86db0d32 0x64407f832503f6 0xe24155804d035a 0x1a1404186b50676)) (q (w 0x13600f80b70382 0xfcc2b584e50cdd 0x3fc45e8339047a 0xa432b80c10322) (w 0x1d6429d81070516 0x13404f80470156 0x6436580830872 0xc4017801b0d4a))) (q (q (w 0x195a023c6b102fe 0x1b2c04f80b10082 0x6c352802f0032 0xacc1b8404d8062) (w 0x1b1c06c804d0d6a 0x2fc3a386990052 0x1ac416a80470d86 0x6c352808306d6)) (q (w 0x2dc0e086850266 0xa600f803102fe 0x1d1c38a8027066d 0x91423c80730ac2) (w 0x6c412080310d86 0xbc004817f0052 0x2262013c08306d6 0x1a842d183f30146))))) (q (q (q (q (w 0x25c019860b10b6 0xadc00c86cb06e2 0x11a419d842706d6 0x79c34c40338afe) (w 0x15c34181910066 0x64365839b0cae 0x1a14099801b0d4a 0x7c01880b70382)) (q (w 0x240bf80290362 0x1ad40138083005e 0x11e102835e804f 0x21f4012804100a9) (w 0x9c1d2809f0572 0xa41df80470d8e 0x24018817f016e 0x7e017801f006a))) (q (q (w 0xe9415c84c50059 0xa60c4821e804f 0x6b40c880330d32 0x4cc0a7806f0d0a) (w 0x1a9401880050106 0x138a017c0570036 0x19341b783530822 0x18cc06086170b56)) (q (w 0x10fc077862f0c6e 0xd619d82a70042 0x644019821f0d31 0x19434281ad0276) (w 0x1a940418025007e 0xce02b80310036 0x1a14465872b06e1 0xcc05686a70d32)))) (q (q (q (w 0x1ad41cd802f006a 0x126c2138469004e 0x1a3c0f880730d86 0x90415b8031000a) (w 0x15fc041836b0362 0x1b2c32b801b0d4a 0x9e00d86a50032 0x1a7c08b802101ed)) (q (w 0x90401387150cae 0x1b2c041836b0362 0xc400d86a50032 0x2b435380c28043) (w 0x9e002801b0d4a 0x19c021807905fd 0x1b24012858303ee 0xb041ab83d5054e))) (q (q (w 0x1402019c33b012e 0x167c1d882130856 0xb7c18f85b10bea 0xa9c1a9808d05ba) (w 0x1b0c0198685064e 0xdac15b800b1196 0xce19d846d059e 0x3b4361866b05e9)) (q (w 0x1a6201ac083017e 0x17fc04c80350066 0x187c36d86310b86 0x1ad43f186190c3a) (w 0x3bc1c283990182 0x1b2c06a802701ee 0x1a3c00d86a50032 0xdac15b803109ae)))))))) (q (q (q (q (q (q (q (w 0x1ac42368083059e 0x9e34f801f0042 0x1ad405e80ab01bd 0xce00d86a5000a) (w 0x1a64342809b0fc5 0x3d405686a70182 0xc4002808301ee 0x189c36d8370806b)) (q (w 0xf3c05f81cd0d32 0x53c01786850d86 0xd441d480350266 0xb3c01380d90066) (w 0x1a3c00d86a5056e 0x7c01082d50d62 0x462013c08306d6 0x7c41a58111101e))) (q (q (w 0x1a3c24d801b0d4a 0x14014402f803e 0x4ac1d080488053 0xbc014869902e2) (w 0xa3423386b106a2 0x1b0c01881ad00de 0xad417f868f04ee 0xdac00f802105aa)) (q (w 0x3fc083810b0106 0x1a9400c86cb004e 0xe00180510036 0xc35a80bd1185) (w 0xb5415a800505fe 0x20c1b5801f0042 0x6c35280190d96 0x9c07f81ad00ca)))) (q (q (q (w 0x65c02e40038062 0x1a641cc82a702e2 0x2f4055802d004a 0x1400d86a50d6a) (w 0x7a2016c49b0062 0xa40128699010a 0xbe40168351058a 0x119c03780650006)) (q (w 0x9dc14681ad0d86 0xc4347802701fe 0x7c01082d50d62 0xcaa001c08306d6) (w 0x1b0c11e849b10ee 0x195a010c6b109ae 0x1a9400c86cb0006 0x1fa408340038036))) (q (q (w 0x1a9400c86cb06d2 0x1a9405a80258036 0x7c001868f0036 0x6c05a86a48007) (w 0xa600f80278d1e 0x1c5418e857f09c5 0x193435882f3002a 0x232c24d8633037e)) (q (w 0x1a64361824108d2 0x3fc0d181a50046 0x9436b88590322 0x5b40148369020e) (w 0x20c1b581f10006 0x6c35280190d96 0x43a001c01f0d1e 0xce41f9856b0b02))))) (q (q (q (q (w 0x2a200ac0190d96 0x15ac0258075007e 0x1b1c2c383310d3e 0x8e365828b0a76) (w 0x8c00a80e30d85 0x83c12080c50d62 0x6440ca80ff0062 0x9432b80c10192)) (q (w 0x14ec1b481070516 0x20c1b5875911a6 0x6c35280190d96 0xc01386c70d1e) (w 0x9443504003803e 0xdc38286a4802b 0x1a3c00186990cf6 0xb5413a82228037))) (q (q (w 0xb5200fc18d0686 0x64365816702f6 0x1ec376801f0d4a 0x4b40ff81af0dae) (w 0x63407f801b07d6 0x1b6c18b40198d8e 0x3cc33886b504f6 0xd741fc83ad0aca)) (q (w 0x98413a852d0976 0xb5436180810d96 0x9bc14286b9102e 0x1ac437681d9045e) (w 0x237c0d787cb0d42 0xdc35283470686 0xc241028699001a 0x19ec363818d0032)))) (q (q (q (w 0x134a00cc0ff0006 0xb5412e82610492 0x1f9c14282810072 0x237c0d986ed0456) (w 0x134a00dc20101fe 0x71c0e7401f81b6 0x18400f82910492 0x7e02982010356)) (q (w 0xb2417f878d096d 0x82419d86b5047e 0x1b0c24784410c5e 0xf0c0b9402382da) (w 0x154c1fc83070d0a 0x8c3d6803b027e 0x14142848249038e 0x1b2c29684d7084a))) (q (q (w 0x1a8410886b10722 0x11418383da8047 0x135c28981d3061e 0x122428787ad0402) (w 0x12ec269848b0906 0x7c0d680230522 0x153404086f30d32 0x1ae43998009102e)) (q (w 0x99c23382010cf6 0x14c26b801b04e2 0xa14137822f00a2 0x1a8407f81ed0456) (w 0xc541e2401f868e 0xf02011c4b707a2 0x15142a485470542 0x75c035802305a2)))))) (q (q (q (q (q (w 0x98c1bb837906ea 0x1a4030806d09a6 0x1a0c0ba82730996 0xa1400f86ed0012) (w 0x14c0f6822f0456 0x6c138820101fe 0x46200dc33f09ae 0x94400fc25904ae)) (q (w 0x6c34783470d42 0x1a6200cc0030032 0x1c7a00dc6a104a2 0xdc3524023825a) (w 0xc33d8019004b 0xc012867a8033 0xa605280ae804f 0x82016c1950342))) (q (q (w 0x68401686b50f7a 0x1fdc35c812d034e 0xa0c100868f05b6 0x9c10686c70e3e) (w 0x9ac36440218032 0x20fc09781e4805b 0xeec1c986b4805f 0x8b4060812f03de)) (q (w 0x112a018c7f70d72 0xc410d8335095e 0x18ec31888cb0d86 0x13041c3814d08b6) (w 0xb401786cb0de2 0xb6c3fb86b9059e 0x34363846d0506 0x1c7c0c881a10352)))) (q (q (q (w 0x834100868f0416 0x1c7c0108699025a 0x1a82010c019004e 0x12e4123802d84b2) (w 0x1b0c2b081d1061a 0x6540d0800906ca 0x3440948241025a 0x1c7c14181eb019a)) (q (w 0x83436382010d1e 0xa0c116402f8d92 0xb2017c71f005e 0x4bc09480a70cb6) (w 0x1a3c106883f0506 0x4b438f86c90402 0xb638f802f0d96 0x1ab42b881210035))) (q (q (w 0x1cea00dc4c1042e 0x4a41e0402f8dae 0xcdc1d3822d0772 0xbc4257881d0a1a) (w 0xaec0e8835b0482 0xa0c11c81bd0a22 0x1cb425d88988063 0x18bc2c285310b46)) (q (w 0x3400d88cb0d96 0xc442b80088037 0x1cec34c801b0d86 0x6540d381a10352) (w 0x1a3c01680230322 0x1c7c0fe820b0d8e 0x7ac00c820d0402 0x19ec01280210d62))))) (q (q (q (q (w 0x139c080401b8006 0x3940c5885503ae 0x1a3a003c0070e76 0x1a4030800704b2) (w 0x5dc2ad803d0d42 0x6b439d86c9035e 0x9c00d8003000a 0x2ec3768816800b)) (q (w 0x87c01487fd0026 0x6c00181ad000a 0x156c00f86a0800b 0x140be868f042e) (w 0xa1414f4005804e 0xa1440586ca800f 0x47434c401384de 0x8e13c811c8043))) (q (q (w 0x5e00280170d31 0x22c200ac2790029 0x8ea012c3ef02a6 0x9446e80f902ea) (w 0x1da40a980450236 0x5434782530d0a 0xc1c00986790bd6 0x9bc36483510d8e)) (q (w 0xa14365852d0fce 0x1a6413c86a10422 0x5608281548027 0x96364830f0026) (w 0xb60ae83870545 0x6400b80250455 0x5e00280270036 0x9634c8279072d)))) (q (q (q (w 0x414018c8c70bed 0x2019c2790d42 0x224328816f0aea 0x16fc2ff800f043a) (w 0x19d42f386db0c62 0x7440586790ce2 0x11a41878395060e 0x1a64108800d084e)) (q (w 0x636386cb0a5a 0x67c0c082d90aa9 0x1a8401980010d86 0x94137828504f2) (w 0x9ec11587e70cf6 0x1400b86b50d32 0x6c01380030032 0x11e409a81f4800b))) (q (q (w 0x1a6404a80010d86 0x1b0c292800910ae 0x634c80950002 0xe1c01683d90545) (w 0x1a1431f868e801f 0x94c1288297091e 0x1bc419186b90632 0x11b43658699001e)) (q (w 0xedc1e640178d8e 0xebc35c837f0702 0x8cc35886cb0de2 0x5c1418227061e) (w 0x6540cc80010d62 0x6363867b06a2 0x94434782a90bed 0x441c54017846e))))))) (q (q (q (q (q (q (w 0x16fc10e8825060a 0x19e433885e70db6 0x1dc35c833b0c1a 0x7400b8009052e) (w 0x9bc0078395060e 0x1b2c260852d0002 0x25400681950332 0x1a6410886c70cf6)) (q (w 0x16143e780868003 0x634c8001050a 0x90c0f9807f0e95 0x171a004c2790a6e) (w 0x60402786c30c76 0x151c150400d82da 0x15540eb816905a2 0x7400481c5001a))) (q (q (w 0x1b2c0928063079e 0x78c1218685072a 0x3c2c2829d033a 0x9e409085371146) (w 0x64436380010d42 0x1a6404a81950332 0xc435040018cf6 0x1a6400081050242)) (q (w 0xa740a286848003 0x1a640cc800984da 0x1a6401180010d92 0xa72000c0010d92) (w 0x3e12a800d81ae 0x1a6401082790011 0x1a3c13486988013 0x1ad418780131146)))) (q (q (q (w 0x66400080090d92 0xd14069822c8023 0x14a41aa40178692 0xc0441480590056) (w 0x189433980e1078e 0x171c171863d0b96 0x1ac429286c308d2 0x19ec37883f9071e)) (q (w 0x64400d80190006 0x143a005c00b000a 0x81c2aa854505ae 0x1ae40bf831b00c6) (w 0x1ad428981950016 0x7400c801b0002 0x1a140478133061e 0x140cc8027028a))) (q (q (w 0x2e34c80030cf6 0x12c441885b30db9 0x30414d401d837a 0x1ac400e86c30bf2) (w 0xa5c35c86f1071e 0x1f3c14e80170016 0x441878013060e 0x19ec36380090d92)) (q (w 0x435a81990322 0x6400d8027000a 0x3a004c6cb0006 0x1b241368685028a) (w 0x1a6435a8199002a 0x3e17782a28017 0x22008c0710529 0x9c00280010016))))) (q (q (q (q (w 0x600180190036 0x2004c38d001d 0x60138699057a 0x1a84005c01f0d1d) (w 0xc40a816b0de6 0x9c000883f042e 0x6dc12d86a0801f 0x181436b821f04fe)) (q (w 0x140ca80a7001e 0x6414281270d92 0x86402880270002 0xa72009c027050a) (w 0x66441f80550246 0x9c142801b000a 0xbf40b2800e802b 0xc44783cb0c86))) (q (q (w 0x140cc82850012 0x144013883f0036 0x2e2004c0150026 0x24c321400f84b6) (w 0x159c00786a11146 0x2430286d7000e 0x49c36480150026 0x9c00d8019050a)) (q (w 0x400281950332 0x141c031805e800f 0x1f414e86d70a06 0x18143de811f0166) (w 0x6400182791146 0xc6c00281990036 0x2a004c001004e 0x140ca800f02fa)))) (q (q (q (w 0x243508001042e 0x4e2c782948017 0x4c363846906b1 0x23141d782e5059a) (w 0x1b2c38583f306fa 0xe54067834d07ae 0xa92009c67b0d6a 0x4c2b883070022)) (q (w 0x181435a826f079e 0x4e436181a50166 0x3743de873b005e 0x1a84296800b0d92) (w 0xc33d831b0012 0x644013801b0032 0x410b80050332 0x3a2005c0070d96))) (q (q (w 0x1ad41d580850596 0x6940c180b30446 0x1cec28a86c30346 0x90435c81910f7a) (w 0x2cc1d581408023 0x1b0c24f81bf0d62 0x68c0d281850d1e 0x9040c8816d02fa)) (q (w 0x4e00886c90d72 0x1a8428182791199 0x1b24009800f0442 0x64001800b0022) (w 0x40028195004e 0xca404881b68017 0xd7410f86c70cd6 0x149c01486b50f7a)))))) (q (q (w 0x46365873b0d92 0x1ae4004800f0d41 0x19ec39d86c90022 0x1c00081950006) (w 0xe01380050016 0x85c00d801f0019 0x140cc800b05de 0xc0be868f004e)) (w 0x2 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1.H3 := by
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
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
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
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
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
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z494 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z552 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z558 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z563 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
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
  have Z1553 := (m.sepC 30 (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2225 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2234 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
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
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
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
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3230 := (m.upC 62 0 [58, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3405 := (m.bitC 8 2 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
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
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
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
  have Z3934 := (m.pairC 2 1 59 0 (by decide))
  have Z3957 := (m.pairC 11 0 59 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
  have Z3962 := (m.pairC 13 0 25 0 (by decide))
  have Z3964 := (m.pairC 13 0 28 0 (by decide))
  have Z3965 := (m.pairC 13 0 31 0 (by decide))
  have Z3977 := (m.pairC 13 0 59 0 (by decide))
  have Z3978 := (m.pairC 13 0 61 0 (by decide))
  have Z3979 := (m.pairC 13 0 62 0 (by decide))
  have Z3996 := (m.pairC 19 0 59 0 (by decide))
  have Z3999 := (m.pairC 21 0 25 0 (by decide))
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
  have Z4014 := (m.pairC 21 0 59 0 (by decide))
  have Z4015 := (m.pairC 21 0 61 0 (by decide))
  have Z4018 := (m.pairC 25 0 28 0 (by decide))
  have Z4019 := (m.pairC 25 0 31 0 (by decide))
  have Z4026 := (m.pairC 25 0 42 0 (by decide))
  have Z4031 := (m.pairC 25 0 59 0 (by decide))
  have Z4032 := (m.pairC 25 0 61 0 (by decide))
  have Z4033 := (m.pairC 25 0 62 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4062 := (m.pairC 28 0 59 0 (by decide))
  have Z4063 := (m.pairC 28 0 61 0 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4105 := (m.pairC 35 0 41 0 (by decide))
  have Z4106 := (m.pairC 35 0 42 0 (by decide))
  have Z4108 := (m.pairC 35 0 49 0 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4126 := (m.pairC 38 0 59 0 (by decide))
  have Z4127 := (m.pairC 38 1 59 0 (by decide))
  have Z4132 := (m.pairC 41 0 42 0 (by decide))
  have Z4137 := (m.pairC 41 0 59 0 (by decide))
  have Z4141 := (m.pairC 42 0 49 0 (by decide))
  have Z4144 := (m.pairC 42 0 59 0 (by decide))
  have Z4147 := (m.pairC 47 0 49 0 (by decide))
  have Z4150 := (m.pairC 47 0 59 0 (by decide))
  have Z4153 := (m.pairC 49 0 50 0 (by decide))
  have Z4154 := (m.pairC 49 0 55 0 (by decide))
  have Z4155 := (m.pairC 49 0 59 0 (by decide))
  have Z4159 := (m.pairC 50 0 59 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h20 h30 h58 h60 h89 h91 h92 h123 h124
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u89 := negOk (f:=f) (i:=89) (fun eq => h89 ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u27 := (R u91 Z1341 91)
  have u94 := (R u30 Z1500 30)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have u3 := (R (R Z3933 u60 60) u124 124)
  have u67 := (R (R Z3934 u60 60) u124 124)
  have u84 := (R (R (R Z3996 u20 20) u60 60) u124 124)
  have u33 := (R (R Z4097 u60 60) u124 124)
  have u97 := (R (R Z4098 u60 60) u124 124)
  have u39 := (R (R Z4126 u60 60) u124 124)
  have u103 := (R (R Z4127 u60 60) u124 124)
  have good : Claims4 f s1453857 := ⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u3 3) u5 5) u33 33),(R u84 Z1219 84),Z2411,Z3658⟩,⟨(R u65 Z428 65),(R u91 Z1584 91),Z2722,Z3964⟩,⟨Z628,(R u37 Z1907 37),(R (R u57 Z2929 57) u58 58),Z628⟩,⟨(R u84 Z903 84),(R Z2221 u123 123),Z3292,(R u84 Z903 84)⟩⟩,⟨⟨(R u65 Z70 65),(R (R (R Z1336 u89 89) u92 92) u94 94),Z2483,Z3724⟩,⟨Z472,(R (R Z1655 u92 92) u94 94),Z2781,(R (R Z4062 u60 60) u124 124)⟩,⟨(R u71 Z733 71),Z2025,(R u57 Z3011 57),(R u71 Z733 71)⟩,⟨(R u84 Z997 84),Z2260,Z3321,(R u84 Z997 84)⟩⟩,⟨⟨Z285,(R (R Z1495 u89 89) u94 94),(R Z2563 u58 58),Z3791⟩,⟨Z493,Z1757,Z2811,Z4154⟩,⟨Z778,(R u57 Z2076 57),Z3158,Z778⟩,⟨Z1060,Z2325,Z3405,Z1060⟩⟩,⟨⟨(R u71 Z361 71),(R u30 Z1513 30),(R Z2644 u123 123),Z3866⟩,⟨Z572,Z1843,Z2884,Z572⟩,⟨(R u65 Z840 65),Z2165,Z3235,(R u65 Z840 65)⟩,⟨(R u71 Z1167 71),Z2367,Z3566,(R u71 Z1167 71)⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u67 67) u69 69) u97 97),Z1224,(R Z2432 u103 103),Z3670⟩,⟨Z444,(R u91 Z1591 91),(R u101 Z2740 101),Z3979⟩,⟨(R Z647 u69 69),(R u101 Z1932 101),(R u121 Z2939 121),(R Z647 u69 69)⟩,⟨Z907,Z2225,Z3299,Z907⟩⟩,⟨⟨(R (R Z162 u3 3) u20 20),(R (R u91 (R Z1388 u89 89) 91) u92 92),(R u57 Z2499 57),Z3760⟩,⟨Z478,Z1723,Z2790,Z4105⟩,⟨(R u71 Z742 71),Z2052,(R u57 Z3116 57),(R u71 Z742 71)⟩,⟨(R u84 Z1003 84),(R Z2270 u124 124),Z3333,(R u84 Z1003 84)⟩⟩,⟨⟨Z291,(R u30 Z1501 30),Z2589,Z3826⟩,⟨(R u91 Z525 91),(R Z1761 u97 97),Z2824,(R (R Z4165 u60 60) u124 124)⟩,⟨Z790,(R u121 Z2100 121),Z3198,Z790⟩,⟨Z1076,Z2336,Z3430,Z1076⟩⟩,⟨⟨(R u71 Z365 71),(R u30 Z1517 30),Z2648,Z3877⟩,⟨Z577,Z1858,Z2910,Z577⟩,⟨(R u65 Z856 65),Z2169,(R Z3259 u123 123),(R u65 Z856 65)⟩,⟨(R u71 Z1175 71),Z2371,Z3589,(R u71 Z1175 71)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R u57 Z1242 57),Z2437,Z3712⟩,⟨Z453,Z1603,Z2754,Z4015⟩,⟨(R Z699 u94 94),(R u101 Z1937 101),(R u121 Z2977 121),(R Z699 u94 94)⟩,⟨Z917,Z2232,Z3306,Z917⟩⟩,⟨⟨(R u84 Z181 84),(R (R (R u91 Z1392 91) u92 92) u123 123),(R u121 Z2523 121),Z3776⟩,⟨Z482,Z1729,Z2797,(R (R Z4111 u60 60) u124 124)⟩,⟨(R u71 Z751 71),Z2057,(R u121 Z3132 121),(R u71 Z751 71)⟩,⟨(R (R u84 Z1020 84) u92 92),(R u37 Z2284 37),Z3352,(R (R u84 Z1020 84) u92 92)⟩⟩,⟨⟨(R u71 Z320 71),(R u30 Z1505 30),Z2593,Z3830⟩,⟨(R u91 Z538 91),(R (R (R Z1787 u3 3) u33 33) u39 39),(R Z2855 u103 103),(R u91 Z538 91)⟩,⟨Z796,Z2117,(R Z3208 u94 94),Z796⟩,⟨Z1125,Z2344,Z3437,Z1125⟩⟩,⟨⟨(R u71 Z369 71),Z1557,(R u84 Z2677 84),Z3882⟩,⟨(R Z595 u92 92),Z1867,(R u57 Z2921 57),(R Z595 u92 92)⟩,⟨Z882,Z2194,Z3264,Z882⟩,⟨Z1197,Z2375,Z3616,Z1197⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R u30 Z1293 30),Z2461,Z3718⟩,⟨Z460,Z1641,Z2765,(R (R Z4031 u60 60) u124 124)⟩,⟨(R Z703 u94 94),(R u101 Z1941 101),(R u121 Z2981 121),(R Z703 u94 94)⟩,⟨(R u91 (R u84 Z948 84) 91),Z2250,(R Z3315 u124 124),(R u91 (R u84 Z948 84) 91)⟩⟩,⟨⟨(R u84 Z186 84),(R u30 Z1450 30),Z2541,Z3784⟩,⟨Z487,Z1753,Z2803,(R (R Z4144 u60 60) u124 124)⟩,⟨Z771,Z2064,(R u121 Z3142 121),Z771⟩,⟨Z1051,(R u101 Z2316 101),Z3386,Z1051⟩⟩,⟨⟨(R u7 Z339 7),(R u30 Z1509 30),Z2618,Z3837⟩,⟨Z558,(R (R (R Z1817 u67 67) u97 97) u103 103),Z2862,Z558⟩,⟨Z802,(R Z2143 u58 58),Z3230,Z802⟩,⟨(R u7 Z1139 7),Z2359,Z3550,(R u7 Z1139 7)⟩⟩,⟨⟨Z410,(R u91 Z1580 91),(R u84 Z2689 84),Z3886⟩,⟨Z599,(R u101 Z1891 101),(R u57 Z2925 57),Z599⟩,⟨(R u84 Z894 84),Z2214,Z3273,(R u84 Z894 84)⟩,⟨(R u84 Z1209 84),Z2388,Z3651,(R u84 Z1209 84)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R u84 Z1220 84),Z2412,Z3661⟩,⟨(R Z436 u89 89),(R u91 Z1585 91),(R u101 Z2729 101),Z3965⟩,⟨Z631,(R u37 Z1908 37),(R u121 Z2931 121),Z631⟩,⟨(R u84 Z904 84),(R Z2222 u123 123),Z3293,(R u84 Z904 84)⟩⟩,⟨⟨(R u65 Z71 65),(R (R (R Z1337 u89 89) u92 92) u94 94),Z2485,Z3756⟩,⟨Z473,(R Z1657 u92 92),Z2783,Z4063⟩,⟨(R u71 Z736 71),Z2028,(R u57 Z3013 57),(R u71 Z736 71)⟩,⟨(R u84 Z999 84),Z2262,Z3322,(R u84 Z999 84)⟩⟩,⟨⟨Z286,(R (R Z1496 u89 89) u94 94),(R Z2565 u58 58),Z3808⟩,⟨Z494,Z1758,Z2813,(R (R Z4155 u60 60) u124 124)⟩,⟨Z785,(R u57 Z2080 57),(R Z3179 u58 58),Z785⟩,⟨Z1064,Z2329,Z3410,Z1064⟩⟩,⟨⟨(R u71 Z362 71),(R u30 Z1514 30),(R Z2645 u123 123),Z3868⟩,⟨Z573,Z1844,Z2885,Z573⟩,⟨(R u65 Z843 65),Z2166,Z3236,(R u65 Z843 65)⟩,⟨(R u71 Z1169 71),Z2368,Z3568,(R u71 Z1169 71)⟩⟩⟩,⟨⟨⟨Z35,(R u84 Z1225 84),(R Z2433 u103 103),Z3707⟩,⟨Z446,(R u91 Z1592 91),(R u101 Z2742 101),Z3999⟩,⟨(R Z651 u69 69),(R u101 Z1933 101),(R u121 Z2940 121),(R Z651 u69 69)⟩,⟨Z908,Z2227,Z3300,Z908⟩⟩,⟨⟨(R (R Z164 u3 3) u20 20),(R (R (R u91 (R Z1389 u89 89) 91) u92 92) u123 123),(R u57 Z2503 57),Z3762⟩,⟨Z479,Z1726,Z2793,Z4106⟩,⟨(R u71 Z746 71),Z2053,(R u57 Z3117 57),(R u71 Z746 71)⟩,⟨(R u84 Z1012 84),(R Z2272 u124 124),Z3337,(R u84 Z1012 84)⟩⟩,⟨⟨Z293,(R u30 Z1502 30),Z2590,Z3827⟩,⟨(R u91 Z529 91),(R Z1763 u97 97),(R Z2829 u39 39),(R (R Z4166 u60 60) u124 124)⟩,⟨Z791,(R u121 Z2102 121),Z3205,Z791⟩,⟨Z1103,Z2340,Z3432,Z1103⟩⟩,⟨⟨(R u71 Z366 71),(R u30 Z1518 30),Z2650,Z3878⟩,⟨Z579,Z1860,Z2911,Z579⟩,⟨(R Z859 u89 89),Z2170,(R Z3260 u123 123),(R Z859 u89 89)⟩,⟨Z1182,Z2372,Z3596,Z1182⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R u57 Z1244 57),Z2456,Z3713⟩,⟨Z454,Z1606,Z2757,Z4018⟩,⟨Z700,(R u101 Z1938 101),(R u121 Z2978 121),Z700⟩,⟨(R (R (R Z938 u3 3) u20 20) u27 27),Z2234,Z3310,(R (R (R Z938 u3 3) u20 20) u27 27)⟩⟩,⟨⟨(R u84 Z183 84),(R (R u91 (R Z1393 u89 89) 91) u123 123),(R u121 Z2525 121),Z3778⟩,⟨Z483,Z1732,Z2798,Z4132⟩,⟨Z758,(R Z2058 u103 103),(R u121 Z3136 121),Z758⟩,⟨(R (R u84 Z1021 84) u92 92),(R u101 Z2304 101),Z3382,(R (R u84 Z1021 84) u92 92)⟩⟩,⟨⟨(R u71 Z321 71),(R u30 Z1506 30),Z2594,Z3831⟩,⟨(R Z541 u67 67),Z1799,(R Z2856 u103 103),(R Z541 u67 67)⟩,⟨Z798,(R Z2138 u58 58),(R Z3209 u94 94),Z798⟩,⟨(R Z1126 u94 94),Z2345,Z3439,(R Z1126 u94 94)⟩⟩,⟨⟨(R u71 Z370 71),Z1562,(R u84 Z2680 84),Z3883⟩,⟨(R Z596 u92 92),Z1868,(R u57 Z2922 57),(R Z596 u92 92)⟩,⟨Z884,Z2195,Z3266,Z884⟩,⟨Z1202,Z2382,Z3619,Z1202⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R u30 Z1299 30),Z2467,Z3719⟩,⟨Z467,Z1642,Z2766,Z4032⟩,⟨(R Z704 u94 94),Z1957,(R u121 Z2982 121),(R Z704 u94 94)⟩,⟨(R u91 (R u84 Z952 84) 91),Z2251,Z3317,(R u91 (R u84 Z952 84) 91)⟩⟩,⟨⟨(R u84 Z187 84),Z1473,Z2551,Z3786⟩,⟨Z488,Z1754,Z2806,Z4147⟩,⟨Z774,(R u57 Z2067 57),(R u121 Z3144 121),Z774⟩,⟨Z1054,(R u101 Z2317 101),Z3388,Z1054⟩⟩,⟨⟨(R u7 Z341 7),(R u30 Z1510 30),Z2619,Z3840⟩,⟨Z563,Z1818,Z2869,Z563⟩,⟨Z803,Z2144,Z3232,Z803⟩,⟨(R u71 Z1158 71),Z2361,Z3551,(R u71 Z1158 71)⟩⟩,⟨⟨(R u65 Z415 65),Z1581,(R u84 Z2692 84),(R (R Z3957 u60 60) u124 124)⟩,⟨Z605,(R u101 Z1892 101),(R u57 Z2926 57),Z605⟩,⟨Z895,(R Z2217 u123 123),Z3274,Z895⟩,⟨Z1212,Z2389,Z3652,Z1212⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R u84 Z1221 84),Z2420,Z3663⟩,⟨Z440,(R u91 Z1586 91),(R u101 Z2732 101),(R (R Z3977 u60 60) u124 124)⟩,⟨Z635,(R u37 Z1910 37),(R u121 Z2932 121),Z635⟩,⟨(R u84 Z905 84),Z2223,Z3294,(R u84 Z905 84)⟩⟩,⟨⟨Z87,(R (R Z1338 u89 89) u92 92),Z2488,Z3758⟩,⟨Z476,(R (R Z1658 u92 92) u94 94),Z2784,(R (R Z4076 u60 60) u124 124)⟩,⟨(R u71 Z739 71),Z2031,Z3105,(R u71 Z739 71)⟩,⟨(R u84 Z1000 84),Z2264,Z3327,(R u84 Z1000 84)⟩⟩,⟨⟨Z287,(R (R Z1498 u89 89) u94 94),(R Z2567 u58 58),Z3820⟩,⟨(R (R Z519 u3 3) u27 27),(R Z1759 u97 97),Z2815,(R (R Z4159 u60 60) u124 124)⟩,⟨Z787,(R u121 Z2093 121),Z3186,Z787⟩,⟨(R Z1072 u69 69),Z2330,Z3425,(R Z1072 u69 69)⟩⟩,⟨⟨(R u71 Z363 71),(R u30 Z1515 30),(R Z2646 u123 123),Z3875⟩,⟨Z574,Z1849,Z2890,Z574⟩,⟨(R u65 Z849 65),Z2167,Z3237,(R u65 Z849 65)⟩,⟨(R u71 Z1171 71),Z2369,Z3569,(R u71 Z1171 71)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R u84 Z1226 84),(R Z2434 u103 103),Z3708⟩,⟨Z450,(R u91 Z1597 91),(R u101 Z2745 101),Z4001⟩,⟨Z652,(R u101 Z1934 101),(R u121 Z2942 121),Z652⟩,⟨Z909,Z2228,Z3304,Z909⟩⟩,⟨⟨Z178,(R (R (R u91 (R Z1390 u89 89) 91) u92 92) u123 123),(R u121 Z2516 121),Z3763⟩,⟨Z480,Z1727,Z2794,Z4108⟩,⟨(R u71 Z748 71),Z2055,(R u57 Z3118 57),(R u71 Z748 71)⟩,⟨(R (R u84 Z1017 84) u92 92),(R Z2274 u124 124),Z3339,(R (R u84 Z1017 84) u92 92)⟩⟩,⟨⟨(R u7 Z314 7),(R u30 Z1503 30),Z2591,Z3828⟩,⟨(R u91 Z531 91),Z1765,Z2837,Z4167⟩,⟨Z794,(R u121 Z2106 121),(R Z3206 u94 94),Z794⟩,⟨Z1109,Z2341,Z3433,Z1109⟩⟩,⟨⟨(R u71 Z367 71),(R u30 Z1519 30),Z2653,Z3880⟩,⟨Z581,Z1861,(R u57 Z2919 57),Z581⟩,⟨Z864,Z2191,(R Z3262 u123 123),Z864⟩,⟨Z1186,Z2373,Z3613,Z1186⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R u57 Z1245 57),Z2458,Z3715⟩,⟨Z456,(R u30 Z1609 30),Z2760,Z4019⟩,⟨(R Z701 u94 94),(R u101 Z1939 101),(R u121 Z2979 121),(R Z701 u94 94)⟩,⟨(R u91 (R u84 Z945 84) 91),Z2236,(R Z3311 u124 124),(R u91 (R u84 Z945 84) 91)⟩⟩,⟨⟨(R u84 Z184 84),Z1406,(R u121 Z2529 121),Z3780⟩,⟨Z484,Z1749,Z2799,(R (R Z4137 u60 60) u124 124)⟩,⟨Z765,(R Z2060 u103 103),(R u121 Z3137 121),Z765⟩,⟨(R (R u84 Z1022 84) u92 92),(R u101 Z2311 101),Z3384,(R (R u84 Z1022 84) u92 92)⟩⟩,⟨⟨(R (R u71 (R (R Z333 u67 67) u69 69) 71) u103 103),(R u30 Z1507 30),Z2615,Z3833⟩,⟨Z546,(R (R (R Z1813 u67 67) u97 97) u103 103),(R Z2858 u103 103),Z546⟩,⟨Z799,(R Z2140 u58 58),(R Z3210 u94 94),Z799⟩,⟨(R Z1127 u94 94),Z2348,Z3500,(R Z1127 u94 94)⟩⟩,⟨⟨Z386,Z1563,(R u84 Z2683 84),Z3884⟩,⟨(R Z597 u92 92),Z1869,(R u57 Z2923 57),(R Z597 u92 92)⟩,⟨(R u84 Z891 84),Z2205,Z3267,(R u84 Z891 84)⟩,⟨(R Z1203 u20 20),Z2383,Z3620,(R Z1203 u20 20)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z1312 u58 58),Z2472,Z3721⟩,⟨Z469,(R (R Z1653 u92 92) u94 94),Z2769,Z4033⟩,⟨(R u7 Z710 7),Z2011,(R Z2998 u124 124),(R u7 Z710 7)⟩,⟨(R u91 Z958 91),Z2253,Z3318,(R u91 Z958 91)⟩⟩,⟨⟨(R Z189 u67 67),Z1487,Z2560,Z3787⟩,⟨Z490,Z1755,Z2807,(R (R Z4150 u60 60) u124 124)⟩,⟨Z776,(R u57 Z2070 57),(R u121 Z3149 121),Z776⟩,⟨Z1056,(R u101 Z2320 101),Z3390,Z1056⟩⟩,⟨⟨(R u7 Z342 7),(R u30 Z1511 30),Z2630,Z3854⟩,⟨Z569,Z1839,Z2880,Z569⟩,⟨Z804,Z2150,Z3233,Z804⟩,⟨(R u71 Z1163 71),Z2362,Z3563,(R u71 Z1163 71)⟩⟩,⟨⟨(R u65 Z418 65),Z1582,(R Z2694 u124 124),Z3961⟩,⟨Z609,(R u101 Z1901 101),(R u57 Z2927 57),Z609⟩,⟨(R u84 Z901 84),(R Z2219 u123 123),Z3278,(R u84 Z901 84)⟩,⟨(R u84 Z1213 84),Z2392,Z3654,(R u84 Z1213 84)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z1222,(R Z2430 u103 103),Z3665⟩,⟨Z443,(R u91 Z1590 91),(R u101 Z2736 101),Z3978⟩,⟨Z644,(R u37 Z1911 37),(R u121 Z2933 121),Z644⟩,⟨(R u84 Z906 84),Z2224,Z3298,(R u84 Z906 84)⟩⟩,⟨⟨Z141,(R u91 Z1384 91),(R u57 Z2490 57),Z3759⟩,⟨Z477,Z1712,Z2788,Z4077⟩,⟨(R u71 Z740 71),Z2049,(R u57 Z3106 57),(R u71 Z740 71)⟩,⟨(R u84 Z1002 84),Z2267,Z3328,(R u84 Z1002 84)⟩⟩,⟨⟨Z290,(R Z1499 u89 89),Z2588,Z3823⟩,⟨(R u91 Z522 91),(R Z1760 u97 97),Z2817,(R (R Z4162 u60 60) u124 124)⟩,⟨Z788,(R u121 Z2096 121),Z3195,Z788⟩,⟨(R Z1075 u69 69),Z2333,Z3427,(R Z1075 u69 69)⟩⟩,⟨⟨(R u71 Z364 71),(R u30 Z1516 30),Z2647,Z3876⟩,⟨Z576,Z1856,Z2896,Z576⟩,⟨(R u65 Z853 65),Z2168,Z3245,(R u65 Z853 65)⟩,⟨(R u71 Z1172 71),Z2370,Z3570,(R u71 Z1172 71)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R u84 Z1227 84),Z2435,Z3710⟩,⟨Z452,(R u91 Z1598 91),Z2753,(R (R Z4014 u60 60) u124 124)⟩,⟨Z682,(R u101 Z1936 101),(R (R u121 (R Z2945 u89 89) 121) u123 123),Z682⟩,⟨Z915,Z2230,Z3305,Z915⟩⟩,⟨⟨(R u84 Z179 84),(R (R (R u91 (R Z1391 u89 89) 91) u92 92) u123 123),(R u121 Z2519 121),Z3775⟩,⟨Z481,Z1728,Z2796,Z4110⟩,⟨(R u71 Z749 71),Z2056,(R u57 Z3123 57),(R u71 Z749 71)⟩,⟨(R (R u84 Z1018 84) u92 92),(R Z2275 u124 124),Z3351,(R (R u84 Z1018 84) u92 92)⟩⟩,⟨⟨(R (R u7 (R (R Z317 u3 3) u5 5) 7) u39 39),(R u30 Z1504 30),Z2592,Z3829⟩,⟨(R u91 Z535 91),Z1773,Z2843,(R u91 Z535 91)⟩,⟨Z795,(R Z2112 u97 97),(R Z3207 u94 94),Z795⟩,⟨(R Z1123 u94 94),Z2342,Z3434,(R Z1123 u94 94)⟩⟩,⟨⟨(R u71 Z368 71),Z1553,Z2659,Z3881⟩,⟨(R Z593 u92 92),Z1866,(R u57 Z2920 57),(R Z593 u92 92)⟩,⟨Z873,Z2193,(R Z3263 u123 123),Z873⟩,⟨Z1191,Z2374,Z3614,Z1191⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z1288,Z2460,Z3716⟩,⟨Z459,Z1631,Z2764,Z4026⟩,⟨(R Z702 u94 94),(R u101 Z1940 101),(R u121 Z2980 121),(R Z702 u94 94)⟩,⟨(R u84 Z947 84),Z2241,(R Z3313 u124 124),(R u84 Z947 84)⟩⟩,⟨⟨Z185,Z1447,(R Z2537 u97 97),Z3782⟩,⟨Z486,Z1752,Z2800,Z4141⟩,⟨Z768,(R Z2061 u103 103),(R u121 Z3138 121),Z768⟩,⟨Z1023,(R u101 Z2313 101),Z3385,Z1023⟩⟩,⟨⟨Z334,(R u30 Z1508 30),Z2616,Z3835⟩,⟨Z552,(R (R (R Z1814 u67 67) u97 97) u103 103),Z2859,Z552⟩,⟨Z801,(R Z2141 u58 58),Z3211,Z801⟩,⟨(R Z1128 u94 94),Z2358,Z3545,(R Z1128 u94 94)⟩⟩,⟨⟨Z387,Z1568,(R u84 Z2686 84),Z3885⟩,⟨(R Z598 u92 92),(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u39 39),(R u57 Z2924 57),(R Z598 u92 92)⟩,⟨(R u84 Z892 84),Z2211,Z3272,(R u84 Z892 84)⟩,⟨(R Z1205 u20 20),Z2385,Z3645,(R Z1205 u20 20)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R (R Z1335 u89 89) u92 92) u94 94),Z2478,Z3722⟩,⟨Z470,(R (R Z1654 u92 92) u94 94),Z2771,Z4050⟩,⟨(R u7 Z723 7),Z2023,(R u57 Z3010 57),(R u7 Z723 7)⟩,⟨(R u91 Z961 91),Z2258,Z3319,(R u91 Z961 91)⟩⟩,⟨⟨Z284,(R (R Z1494 u89 89) u94 94),(R Z2562 u58 58),Z3789⟩,⟨Z491,Z1756,Z2808,Z4153⟩,⟨Z777,(R u57 Z2074 57),(R u121 Z3150 121),Z777⟩,⟨Z1058,(R u101 Z2322 101),Z3403,Z1058⟩⟩,⟨⟨(R u7 Z344 7),(R u30 Z1512 30),(R Z2642 u123 123),Z3861⟩,⟨Z570,Z1842,Z2881,Z570⟩,⟨Z811,Z2164,Z3234,Z811⟩,⟨(R u71 Z1165 71),Z2365,Z3564,(R u71 Z1165 71)⟩⟩,⟨⟨(R u65 Z424 65),Z1583,Z2700,Z3962⟩,⟨Z626,(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u103 103),(R u57 Z2928 57),Z626⟩,⟨(R u84 Z902 84),(R Z2220 u123 123),Z3284,(R u84 Z902 84)⟩,⟨(R u84 Z1215 84),Z2409,Z3656,(R u84 Z1215 84)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 6 217 checked0 prog1 ready1)
