import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1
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
private def s2225677 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3490139) (lf 57349) (lf 57349)) (lf 123708011454617) (lf 12685107381) (lf 1603338648727093284)) (node (node (lf 9887797121270329483268) (lf 85772107743256) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 8486322024707295297670) (lf 869299194305052832) (lf 974931)) (node (node (lf 117110136316053) (lf 2031660) (lf 117110136316053) (lf 117110136316053)) (lf 1450033) (lf 15101206673) (lf 17114816699)) (node (node (lf 981886983952621714) (lf 2031683) (lf 981886983952621714) (lf 981886983952621714)) (lf 105015642841255) (lf 14698569883) (lf 3227943))) (node (node (node (lf 2483101701) (lf 3539307) (lf 2483101701) (lf 2483101701)) (lf 12013854883) (lf 69823350956063) (lf 131407143297191)) (node (node (lf 2214731785) (lf 126454038577176) (lf 2214731785) (lf 2214731785)) (lf 128105521160359) (lf 55531042086981) (lf 2023603)) (node (node (lf 84022336846697872777953286) (lf 102266795671606) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (lf 1466419) (lf 6241820693) (lf 115457138711701987074490430)) (node (node (lf 103914654638229) (lf 15034081376) (lf 103914654638229) (lf 103914654638229)) (lf 106115288719513) (lf 123709890928797) (lf 3309873))) (node (node (node (lf 319495) (lf 3408255) (lf 319495) (lf 319495)) (lf 55528894341157) (lf 140200686117023) (lf 136904835915945)) (node (node (lf 10134659219) (lf 16644276252) (lf 10134659219) (lf 10134659219)) (lf 58827831861283) (lf 128106595147973) (lf 8523800663)) (node (node (lf 10330320810210796666888) (lf 109963645616186) (lf 10330320810210796666888) (lf 10330320810210796666888)) (lf 12282388627) (lf 52232641372183) (lf 3326211)) (node (node (lf 12819112095) (lf 14362116182) (lf 12819112095) (lf 12819112095)) (lf 9150449853405433594008) (lf 140202699612375) (lf 3506491))) (node (node (node (lf 79791760533807327459983364) (lf 1597575) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (lf 56628540137507) (lf 70922862583857) (lf 16040911023)) (node (node (lf 46732801155093) (lf 126455112319016) (lf 46732801155093) (lf 46732801155093)) (lf 7449485359) (lf 5167947789) (lf 136905641238713)) (node (node (lf 1269787) (lf 123158187999296) (lf 1269787) (lf 1269787)) (lf 6936804533563976614036) (lf 6510256153) (lf 3326223)) (node (lf 53330676293657) (lf 1548349) (lf 123709958095056) (lf 3195211)))) (node (node (node (node (lf 1204357) (lf 3490145) (lf 1204357) (lf 1204357)) (lf 8265006124671624773776) (lf 12953559197) (lf 108203214782563847118798886)) (node (node (lf 9961593105864873607174) (lf 100065759117336) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 57727649128487) (lf 581699) (lf 811091)) (node (node (lf 117110136283269) (lf 105565196386356) (lf 117110136283269) (lf 117110136283269)) (lf 26941055115281) (lf 6107603027) (lf 1810621)) (node (node (lf 51129505521691) (lf 13893173320) (lf 51129505521691) (lf 51129505521691)) (lf 135801968320663) (lf 53332555816989) (lf 3408169))) (node (node (node (lf 78582687194285503361908741) (lf 3309935) (lf 78582687194285503361908741) (lf 78582687194285503361908741)) (lf 8338730055520019054755) (lf 69823216672815) (lf 9076843046387410583718)) (node (node (lf 10805715085) (lf 10469343260) (lf 10805715085) (lf 10805715085)) (lf 6789194545579406164104) (lf 109964384813188) (lf 1859795)) (node (node (lf 100615582834835) (lf 109963377180726) (lf 100615582834835) (lf 100615582834835)) (lf 3557187603) (lf 134704470204565) (lf 1148555360443678942)) (node (node (lf 8117414157133615939732) (lf 15436734566) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 136901614297241) (lf 1826911) (lf 3473717))) (node (node (node (lf 1368199) (lf 10200743943) (lf 1368199) (lf 1368199)) (lf 99517145063557) (lf 140200551866543) (lf 15638012073)) (node (node (lf 14161240211) (lf 100066832859176) (lf 14161240211) (lf 14161240211)) (lf 12483674283) (lf 1044949476249747652) (lf 7986667575)) (node (node (lf 88520954929289) (lf 117660227125306) (lf 88520954929289) (lf 88520954929289)) (lf 1482805) (lf 999917328870719638) (lf 3424517)) (node (node (lf 14966579355) (lf 15033204832) (lf 14966579355) (lf 14966579355)) (lf 1531963) (lf 8265145767599913156766) (lf 3350935))) (node (node (node (lf 110511187370117) (lf 14227767303) (lf 110511187370117) (lf 110511187370117)) (lf 96218610196643) (lf 11806492703664705601568) (lf 1958121)) (node (node (lf 46732801122309) (lf 12214255660) (lf 46732801122309) (lf 46732801122309)) (lf 7449600047) (lf 778319) (lf 1121531563521933496)) (node (node (lf 50031738724379) (lf 139650862661696) (lf 50031738724379) (lf 50031738724379)) (lf 9002857884217955877012) (lf 1549291054145536024) (lf 3277079)) (node (lf 123705863954589) (lf 33539064504365) (lf 123709823778976) (lf 3457357)))) (node (node (node (node (lf 1335431) (lf 3424613) (lf 1335431) (lf 1335431)) (lf 2885984291) (lf 35738356244535) (lf 128108608643271)) (node (node (lf 1695889) (lf 13087473688) (lf 1695889) (lf 1695889)) (lf 89464347790445215167578120) (lf 1630403) (lf 2023669)) (node (node (lf 7822230220957683957892) (lf 13893009460) (lf 7822230220957683957892) (lf 7822230220957683957892)) (lf 106114751783081) (lf 14698586323) (lf 70927023792191)) (node (node (lf 85835946946058649289785356) (lf 13422592072) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (lf 9076626847213796245654) (lf 51132995575837) (lf 3195179))) (node (node (node (lf 10000375941) (lf 3391859) (lf 10000375941) (lf 10000375941)) (lf 29140078338083) (lf 106115691405495) (lf 57731273498697)) (node (node (lf 11879587985) (lf 105563585773596) (lf 11879587985) (lf 11879587985)) (lf 8560118009301034123400) (lf 98530627489893313900199942) (lf 2040053)) (node (node (lf 118209782161559) (lf 117659958689846) (lf 118209782161559) (lf 118209782161559)) (lf 3959840803) (lf 1098995421161226388) (lf 1148553160883421374)) (node (node (lf 4228128799) (lf 17047347326) (lf 4228128799) (lf 4228128799)) (lf 101716973658265) (lf 69825364451415) (lf 3408183))) (node (node (node (lf 22541129293829) (lf 11275395112) (lf 22541129293829) (lf 22541129293829)) (lf 98967322140804) (lf 7084410014100092207262) (lf 7449960491)) (node (node (lf 29138736029715) (lf 13087604776) (lf 29138736029715) (lf 29138736029715)) (lf 26941055082509) (lf 1044949476249747592) (lf 16712130743)) (node (node (lf 101715631349909) (lf 16644522042) (lf 101715631349909) (lf 101715631349909)) (lf 1387137825643986964) (lf 9076798001593970114710) (lf 3522821)) (node (node (lf 1318945) (lf 15435874404) (lf 1318945) (lf 1318945)) (lf 94905178115550791936065562) (lf 1843297) (lf 3473729))) (node (node (node (lf 110512261177481) (lf 15033491552) (lf 110512261177481) (lf 110512261177481)) (lf 127005338443943) (lf 106115691421881) (lf 16040927409)) (node (node (lf 99516339626131) (lf 13422362668) (lf 99516339626131) (lf 99516339626131)) (lf 12819243183) (lf 1827023) (lf 8523833435)) (node (node (lf 102815008792731) (lf 14227767363) (lf 102815008792731) (lf 102815008792731)) (lf 11437512784544503578662) (lf 104576584825608357357961242) (lf 3244315)) (node (lf 88521223381137) (lf 35738221977629) (lf 7181492323) (lf 3277139)))) (node (node (node (node (lf 873787397950718084) (lf 3408231) (lf 873787397950718084) (lf 873787397950718084)) (lf 11208532131) (lf 35738356211759) (lf 131407143526599)) (node (node (lf 1695903) (lf 116558433779736) (lf 1695903) (lf 1695903)) (lf 97318121824421) (lf 55530505183301) (lf 2007219)) (node (node (lf 30238650343447) (lf 12080414772) (lf 30238650343447) (lf 30238650343447)) (lf 12953460905) (lf 14698569875) (lf 69826975096895)) (node (node (lf 85837127663781805736230924) (lf 14227767375) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (lf 101717107974313) (lf 14832853205) (lf 3440941))) (node (node (node (lf 13221666949) (lf 3219847) (lf 13221666949) (lf 13221666949)) (lf 55528357437477) (lf 106115691372719) (lf 16712016103)) (node (node (lf 1204243) (lf 116558702215196) (lf 1204243) (lf 1204243)) (lf 32438613270563) (lf 8486466157489704943750) (lf 2007221)) (node (node (lf 7895918115861830975622) (lf 16644489270) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 12148170915) (lf 6376054807) (lf 3227907)) (node (node (lf 4228112407) (lf 126458065109076) (lf 4228112407) (lf 4228112407)) (lf 136902151184553) (lf 123710025195679) (lf 3359035))) (node (node (node (lf 40134925950981) (lf 12214255623) (lf 40134925950981) (lf 40134925950981)) (lf 30239724216359) (lf 1581121) (lf 69826438291503)) (node (node (lf 15944596496389) (lf 116559507521576) (lf 15944596496389) (lf 15944596496389)) (lf 1433647) (lf 1794255) (lf 16577781975)) (node (node (lf 828750302635278484) (lf 12885549120) (lf 828750302635278484) (lf 828750302635278484)) (lf 103915996995749) (lf 6510272585) (lf 3211535)) (node (node (lf 53328528777241) (lf 139653412798566) (lf 53328528777241) (lf 53328528777241)) (lf 9224227824150620029082) (lf 8657838113) (lf 3211591))) (node (node (node (lf 24740957921293) (lf 2031623) (lf 24740957921293) (lf 24740957921293)) (lf 127005875364007) (lf 106115557171377) (lf 15638077617)) (node (node (lf 99516339658901) (lf 14362001452) (lf 99516339658901) (lf 99516339658901)) (lf 12819226791) (lf 12396576851988690042896) (lf 2089211)) (node (node (lf 120407194820755) (lf 15033983072) (lf 120407194820755) (lf 120407194820755)) (lf 93696104730988573316399126) (lf 14832853147) (lf 3490077)) (node (lf 123705863938193) (lf 106115557187765) (lf 1603338648727339076) (lf 3539287))))) (node (node (node (node (node (lf 155653) (lf 3277151) (lf 155653) (lf 155653)) (lf 123708011454609) (lf 12685107357) (lf 1892455)) (node (node (lf 9664831620) (lf 92369177608216) (lf 9664831620) (lf 9664831620)) (lf 1384489) (lf 869299194036617376) (lf 974899)) (node (node (lf 99516339626117) (lf 17046683692) (lf 99516339626117) (lf 99516339626117)) (lf 35737416622125) (lf 1008921229322158224) (lf 16846119099)) (node (node (lf 1286173) (lf 2031811) (lf 1286173) (lf 1286173)) (lf 105015642841239) (lf 9224371956933029675162) (lf 3309863))) (node (node (node (lf 4630585349) (lf 3211631) (lf 4630585349) (lf 4630585349)) (lf 15235080355) (lf 34638576148527) (lf 9076870068535266394310)) (node (node (lf 3288473609) (lf 16644243480) (lf 3288473609) (lf 3288473609)) (lf 97318121808009) (lf 46734412128261) (lf 2056419)) (node (node (lf 84023517438318590189256710) (lf 105565330604086) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (lf 3691421747) (lf 12544200348022960848916) (lf 115457101795695841518534718)) (node (node (lf 121508719730837) (lf 819279) (lf 121508719730837) (lf 121508719730837)) (lf 136902151184567) (lf 15101304989) (lf 3375413))) (node (node (node (lf 581639) (lf 3441023) (lf 581639) (lf 581639)) (lf 55528357404677) (lf 105015911309487) (lf 128108608430249)) (node (node (lf 10403094675) (lf 139648446742556) (lf 10403094675) (lf 10403094675)) (lf 10994736874783114616866) (lf 110514274869385) (lf 8523800631)) (node (node (lf 88520954929301) (lf 12482895930) (lf 88520954929301) (lf 88520954929301)) (lf 12550824099) (lf 103367511432038389123694614) (lf 3350935)) (node (node (lf 14966595743) (lf 126458199326806) (lf 14966595743) (lf 14966595743)) (lf 9150418326558640242840) (lf 122610245099679) (lf 3522875))) (node (node (node (lf 84122371432581) (lf 13422362631) (lf 84122371432581) (lf 84122371432581)) (lf 56628540203047) (lf 70922862469153) (lf 17114718383)) (node (node (lf 29139004465157) (lf 16644374568) (lf 29139004465157) (lf 29139004465157)) (lf 7449468971) (lf 12249052440094493409292) (lf 136905708437736)) (node (node (lf 32437673631771) (lf 12885721152) (lf 32437673631771) (lf 32437673631771)) (lf 9002857885867424759972) (lf 5704851481) (lf 3457297)) (node (lf 53330676293649) (lf 35738222026805) (lf 123709958095008) (lf 3244363)))) (node (node (node (node (lf 1335429) (lf 3514795) (lf 1335429) (lf 1335429)) (lf 8265006124671624741008) (lf 12685058205) (lf 108203214755541699262988326)) (node (node (lf 1187975) (lf 102264782405656) (lf 1187975) (lf 1187975)) (lf 26940786647049) (lf 680003) (lf 811059)) (node (node (lf 6641530511650192507012) (lf 13087703092) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 35737416605713) (lf 5704933395) (lf 137455329837244)) (node (node (lf 15944730714125) (lf 116561655005256) (lf 15944730714125) (lf 15944730714125)) (lf 7010591510958326464662) (lf 51133398294557) (lf 3424553))) (node (node (node (lf 10000343173) (lf 3342703) (lf 10000343173) (lf 10000343173)) (lf 1351717) (lf 69823216672799) (lf 9076870068535266164902)) (node (node (lf 10805715081) (lf 98966515908636) (lf 10805715081) (lf 10805715081)) (lf 8560118009301034123428) (lf 116561454579844) (lf 1859763)) (node (node (lf 118207768879251) (lf 12214460470) (lf 118207768879251) (lf 118207768879251)) (lf 3959873587) (lf 1098999269653364932) (lf 1148555360443678910)) (node (node (lf 8117414155484147122316) (lf 2031695) (lf 8117414155484147122316) (lf 8117414155484147122316)) (lf 106115288703145) (lf 69825498701915) (lf 3506485))) (node (node (node (lf 1630343) (lf 10201653272) (lf 1630343) (lf 1630343)) (lf 98967322140834) (lf 140200551866527) (lf 136904835670185)) (node (node (lf 7748434236364146507923) (lf 102265856147496) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 12483649698) (lf 936859236700815496) (lf 17114800375)) (node (node (lf 101715631349911) (lf 123157785346106) (lf 101715631349911) (lf 101715631349911)) (lf 11363464594523139899412) (lf 1108007568553951382) (lf 3449251)) (node (node (lf 12819095703) (lf 126458870415456) (lf 12819095703) (lf 12819095703)) (lf 94902964506261946789871642) (lf 9371954918371161129118) (lf 3375425))) (node (node (node (lf 110512261111941) (lf 14228185172) (lf 110512261111941) (lf 110512261111941)) (lf 100616656707747) (lf 96718788228421268288176160) (lf 1958097)) (node (node (lf 86321931657363) (lf 12482723884) (lf 86321931657363) (lf 86321931657363)) (lf 91277957943850287122169894) (lf 909391) (lf 136905574121656)) (node (node (lf 10404224882845128286226) (lf 13422362691) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 9002857885867424645268) (lf 1794139) (lf 3408153)) (node (lf 106113677910169) (lf 33539064504349) (lf 1859683) (lf 3211601)))) (node (node (node (node (lf 1335443) (lf 3457381) (lf 1335443) (lf 1335443)) (lf 2886000675) (lf 35738356244527) (lf 131407277777095)) (node (node (lf 1302663) (lf 109961363914776) (lf 1302663) (lf 1302663)) (lf 10920940888539839889416) (lf 1728707) (lf 2056437)) (node (node (lf 7822230220957885309060) (lf 116560312827956) (lf 7822230220957885309060) (lf 7822230220957885309060)) (lf 11879702697) (lf 14295916691) (lf 70927023726655)) (node (node (lf 85837127663781805736280084) (lf 126457259802696) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (lf 9076653869361651826838) (lf 123709890978005) (lf 3309867))) (node (node (node (lf 11074117765) (lf 3424627) (lf 11074117765) (lf 11074117765)) (lf 55528894275619) (lf 106115691405487) (lf 57731273498665)) (node (node (lf 14027071633) (lf 13087506460) (lf 14027071633) (lf 14027071633)) (lf 8560118009301034107016) (lf 127008023060679) (lf 16712114389)) (node (node (lf 118209782145171) (lf 123157516910646) (lf 118209782145171) (lf 118209782145171)) (lf 3959840787) (lf 9003002017000365523092) (lf 70927023611969)) (node (node (lf 6375612447) (lf 117661971955796) (lf 6375612447) (lf 6375612447)) (lf 136901614280873) (lf 105784551419033653416149022) (lf 3424567))) (node (node (node (lf 40133315338245) (lf 360455) (lf 40133315338245) (lf 40133315338245)) (lf 1368103) (lf 9371810785588751483038) (lf 13355992209000575549482)) (node (node (lf 29139004465171) (lf 109962437656616) (lf 29139004465171) (lf 29139004465171)) (lf 11068316686594672508964) (lf 1044949476249731208) (lf 17114783975)) (node (node (lf 101715094446217) (lf 139650460008506) (lf 101715094446217) (lf 101715094446217)) (lf 11363464594523139899412) (lf 6510272597) (lf 3547567)) (node (node (lf 35736342749213) (lf 2031716) (lf 35736342749213) (lf 35736342749213)) (lf 105016045559963) (lf 6510338081) (lf 3506497))) (node (node (node (lf 110512261243017) (lf 1106020) (lf 110512261243017) (lf 110512261243017)) (lf 127005875314855) (lf 106115691421873) (lf 1908945)) (node (node (lf 117108525670547) (lf 647212) (lf 117108525670547) (lf 117108525670547)) (lf 11745452199) (lf 1958095) (lf 8523833403)) (node (node (lf 120407194837147) (lf 14228676692) (lf 120407194837147) (lf 120407194837147)) (lf 11437512784544503578646) (lf 14967087323) (lf 3277083)) (node (lf 106113677893785) (lf 35738221912093) (lf 6913024035) (lf 3424597)))) (node (node (node (node (lf 1089541) (lf 3424615) (lf 1089541) (lf 1089541)) (lf 11476967587) (lf 35738356211743) (lf 131407143526567)) (node (node (lf 1695919) (lf 117657945423896) (lf 1695919) (lf 1695919)) (lf 92919941079177) (lf 55531042054213) (lf 2056439)) (node (node (lf 47832447000599) (lf 126455917625396) (lf 47832447000599) (lf 47832447000599)) (lf 11879653521) (lf 8043744303020015894674) (lf 115457138711704186634747966)) (node (node (lf 103914654638235) (lf 14228774996) (lf 103914654638235) (lf 103914654638235)) (lf 101717107974297) (lf 121510733455517) (lf 3457325))) (node (node (node (lf 13221798021) (lf 3416479) (lf 13221798021) (lf 13221798021)) (lf 29139809902597) (lf 106115691372703) (lf 15638257865)) (node (node (lf 1543675923) (lf 117658213859356) (lf 1543675923) (lf 1543675923)) (lf 58827831877675) (lf 1646665) (lf 16443416757)) (node (node (lf 7896026205551489900678) (lf 139650191573046) (lf 7896026205551489900678) (lf 7896026205551489900678)) (lf 12148170899) (lf 5839052823) (lf 3252619)) (node (node (lf 6375596055) (lf 16644735060) (lf 6375596055) (lf 6375596055)) (lf 136902151184537) (lf 140202833862871) (lf 3391803))) (node (node (node (lf 22541666230281) (lf 12214919222) (lf 22541666230281) (lf 22541666230281)) (lf 56628003282983) (lf 35738356260913) (lf 13503516619794991923246)) (node (node (lf 29139004497941) (lf 117659019165736) (lf 29139004497941) (lf 29139004497941)) (lf 3288719403) (lf 1794243) (lf 16577781943)) (node (node (lf 828746454143238280) (lf 13893107776) (lf 828746454143238280) (lf 828746454143238280)) (lf 103915996995733) (lf 6510272537) (lf 3244303)) (node (node (lf 35736342732817) (lf 17047683198) (lf 35736342732817) (lf 35736342732817)) (lf 9224227824150619963546) (lf 106390194929471084095471648) (lf 3227975))) (node (node (node (lf 42333143965709) (lf 2031751) (lf 42333143965709) (lf 42333143965709)) (lf 6715398561535624495238) (lf 106115557171361) (lf 130857454665904)) (node (node (lf 117108525703317) (lf 15033172012) (lf 117108525703317) (lf 117108525703317)) (lf 16040452263) (lf 15101206729) (lf 2056411)) (node (node (lf 120409073868947) (lf 1597540) (lf 120409073868947) (lf 120409073868947)) (lf 105015777091751) (lf 14967070931) (lf 3522845)) (node (lf 123708011454621) (lf 106115557187741) (lf 1603338648727339044) (lf 3211609))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 3318163) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 7084274890716363292816) (lf 106115557138589) (lf 61029942616103)) (node (node (lf 10470137988) (lf 10200907800) (lf 10470137988) (lf 10470137988)) (lf 26940786663461) (lf 869298094524989600) (lf 1007715)) (node (node (lf 117108525670533) (lf 100067638165556) (lf 117108525670533) (lf 117108525670533)) (lf 35737416622121) (lf 1728595) (lf 2056381)) (node (node (lf 18143888236565) (lf 17047249022) (lf 18143888236565) (lf 18143888236565)) (lf 100617327796375) (lf 1810525) (lf 3326247))) (node (node (node (lf 4630618117) (lf 3244399) (lf 4630618117) (lf 4630618117)) (lf 12013887651) (lf 69823216705591) (lf 9076870068535266394278)) (node (node (lf 82209907429036952849055752) (lf 139648178307096) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (lf 128104447385737) (lf 55531042021381) (lf 2056403)) (node (node (lf 84023517546408279781031942) (lf 12214362166) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (lf 3959857203) (lf 117112149942421) (lf 140204310388927)) (node (node (lf 6936696433977169445004) (lf 1695844) (lf 6936696433977169445004) (lf 6936696433977169445004)) (lf 101717107875993) (lf 14832803997) (lf 3391797))) (node (node (node (lf 1122439) (lf 3539327) (lf 1122439) (lf 1122439)) (lf 55528894275589) (lf 105015911309471) (lf 16712016073)) (node (node (lf 12013707411) (lf 11274649640) (lf 12013707411) (lf 12013707411)) (lf 102816082649251) (lf 128107132035269) (lf 7986798679)) (node (node (lf 84122774184073) (lf 13893058618) (lf 84122774184073) (lf 84122774184073)) (lf 12550824083) (lf 122609976533143) (lf 3391749)) (node (node (lf 10671579287) (lf 16644751446) (lf 10671579287) (lf 10671579287)) (lf 9150449853405433495704) (lf 140202699612319) (lf 3195197))) (node (node (node (lf 92918464454789) (lf 13422878792) (lf 92918464454789) (lf 92918464454789)) (lf 88859811084653856798556166) (lf 11806208975238779502624) (lf 140203773452463)) (node (node (lf 46731190509573) (lf 139649252048936) (lf 46731190509573) (lf 46731190509573)) (lf 4228243495) (lf 663631) (lf 1121531563521933496)) (node (node (lf 32437539397651) (lf 126456722931776) (lf 32437539397651) (lf 32437539397651)) (lf 9002857885867424759956) (lf 6510157849) (lf 3211543)) (node (lf 88521357631641) (lf 35738222026797) (lf 1013431976714698912) (lf 3342667)))) (node (node (node (node (lf 1597573) (lf 3375461) (lf 1597573) (lf 1597573)) (lf 1335331) (lf 864795044787683484) (lf 108203214782563847118569510)) (node (node (lf 1302673) (lf 105563317338136) (lf 1302673) (lf 1302673)) (lf 10920688686960707141640) (lf 811075) (lf 679987)) (node (node (lf 7822122132367603810436) (lf 109963242962996) (lf 7822122132367603810436) (lf 7822122132367603810436)) (lf 35737416572945) (lf 102157552558725185994768402) (lf 2089087)) (node (node (lf 51129237069845) (lf 117661166649416) (lf 51129237069845) (lf 51129237069845)) (lf 9076653869361651925158) (lf 53332555767837) (lf 3457321))) (node (node (node (lf 11074084997) (lf 3482023) (lf 11074084997) (lf 11074084997)) (lf 24741763391523) (lf 96114251527134608856825886) (lf 9076870067985174806694)) (node (node (lf 11879456905) (lf 100066027552796) (lf 11879456905) (lf 11879456905)) (lf 8560081976655523119240) (lf 1630279) (lf 1728691)) (node (node (lf 100615985504407) (lf 13893025846) (lf 100615985504407) (lf 100615985504407)) (lf 3691405347) (lf 990909030104334484) (lf 1148555360443547838)) (node (node (lf 8117414157133615890572) (lf 2031823) (lf 8117414157133615890572) (lf 8117414157133615890572)) (lf 106115288703129) (lf 69825498701911) (lf 3522869))) (node (node (node (lf 1122313) (lf 10470088732) (lf 1122313) (lf 1122313)) (lf 92370051022980) (lf 140200551833775) (lf 7449960547)) (node (node (lf 1220629) (lf 105564391079976) (lf 1220629) (lf 1220629)) (lf 33538393350187) (lf 8560226109437932765320) (lf 16712130791)) (node (node (lf 101715094462601) (lf 12483067962) (lf 101715094462601) (lf 101715094462601)) (lf 1387141674136125476) (lf 1108003719927611542) (lf 3482023)) (node (node (lf 14966579351) (lf 16644833376) (lf 14966579351) (lf 14966579351)) (lf 94905178124558541550665770) (lf 9371954918370892693662) (lf 3408193))) (node (node (node (lf 92919001391241) (lf 14362001415) (lf 92919001391241) (lf 92919001391241)) (lf 127004935774371) (lf 11806492703664705503264) (lf 1958065)) (node (node (lf 99516071190675) (lf 12885426220) (lf 99516071190675) (lf 99516071190675)) (lf 11879702699) (lf 1712335) (lf 2056315)) (node (node (lf 10404368998033204142098) (lf 13423370312) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 1499191) (lf 6241869851) (lf 3490073)) (node (lf 123705863954585) (lf 33539064438813) (lf 6913040483) (lf 3244369)))) (node (node (node (node (lf 1597587) (lf 3539301) (lf 1597587) (lf 1597587)) (lf 6644097059) (lf 35738356244511) (lf 131407277777063)) (node (node (lf 1433735) (lf 10201194520) (lf 1433735) (lf 1433735)) (lf 10920940892388331929608) (lf 1859779) (lf 2007267)) (node (node (lf 1237015) (lf 117659824472116) (lf 1237015) (lf 1237015)) (lf 12953460911) (lf 14698602707) (lf 69827243663455)) (node (node (lf 85837127663781805736280076) (lf 16644636744) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (lf 9076653868811560468630) (lf 15101305051) (lf 3375405))) (node (node (node (lf 13221601413) (lf 3252619) (lf 13221601413) (lf 13221601413)) (lf 29140078370853) (lf 106115691405471) (lf 57731273269289)) (node (node (lf 14027202705) (lf 109961632350236) (lf 14027202705) (lf 14027202705)) (lf 1400875) (lf 7896134315035445444742) (lf 16712114357)) (node (node (lf 118209782210711) (lf 12214632502) (lf 118209782210711) (lf 118209782210711)) (lf 12282405043) (lf 1098999269653250196) (lf 211114890608736)) (node (node (lf 2080595991) (lf 123159530176596) (lf 2080595991) (lf 2080595991)) (lf 136901614280857) (lf 123710025195735) (lf 3473719))) (node (node (node (lf 22541666164741) (lf 1105964) (lf 22541666164741) (lf 22541666164741)) (lf 30239321546787) (lf 9371810785588483047582) (lf 1957999)) (node (node (lf 46731190509587) (lf 11274936360) (lf 46731190509587) (lf 46731190509587)) (lf 11068316684945203691532) (lf 876635) (lf 17114783959)) (node (node (lf 6789122479188201341064) (lf 13087801408) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 1387141674136010772) (lf 5839167561) (lf 3227913)) (node (node (lf 53330676293663) (lf 17046683748) (lf 53330676293663) (lf 53330676293663)) (lf 7010609527555859234970) (lf 70925010329633) (lf 3522881))) (node (node (node (lf 6198790635083801870468) (lf 15435874311) (lf 6198790635083801870468) (lf 6198790635083801870468)) (lf 100617059360931) (lf 106115691421857) (lf 1908913)) (node (node (lf 117110136283283) (lf 1695788) (lf 117110136283283) (lf 117110136283283)) (lf 12819226795) (lf 53331750395977) (lf 8255266875)) (node (node (lf 102814874558611) (lf 14362001475) (lf 102814874558611) (lf 102814874558611)) (lf 11437512780695877238806) (lf 14832853203) (lf 3391773)) (node (lf 123705863938201) (lf 33538661785629) (lf 15504007331) (lf 3490133)))) (node (node (node (node (lf 872488965) (lf 3457383) (lf 872488965) (lf 872488965)) (lf 15235063971) (lf 69823350956087) (lf 127008828350631)) (node (node (lf 927837191354318982) (lf 123155503644696) (lf 927837191354318982) (lf 927837191354318982)) (lf 101716705222823) (lf 46734143692805) (lf 2023651)) (node (node (lf 47832446984211) (lf 16644472884) (lf 47832446984211) (lf 47832446984211)) (lf 12953460881) (lf 1744981) (lf 115457138711704186634616894)) (node (node (lf 121506572230805) (lf 14362001487) (lf 121506572230805) (lf 121506572230805)) (lf 136901614297269) (lf 14832853149) (lf 3522861))) (node (node (node (lf 73735) (lf 3359103) (lf 73735) (lf 73735)) (lf 55528894308389) (lf 140200686117047) (lf 15638257833)) (node (node (lf 1812127763) (lf 123155772080156) (lf 1812127763) (lf 1812127763)) (lf 32438747488291) (lf 40136939708425) (lf 2023543)) (node (node (lf 7896026205551422750854) (lf 105565599039546) (lf 7896026205551422750854) (lf 7896026205551422750854)) (lf 12550856883) (lf 52232641470487) (lf 3260675)) (node (node (lf 10805829787) (lf 139652204838996) (lf 10805829787) (lf 10805829787)) (lf 136901614182553) (lf 123710025162911) (lf 3440955))) (node (node (node (lf 40134926016521) (lf 12483354682) (lf 40134926016521) (lf 40134926016521)) (lf 56628540153895) (lf 70922862583869) (lf 13503584176538449985582)) (node (node (lf 46731190542357) (lf 123156577386536) (lf 46731190542357) (lf 46731190542357)) (lf 3288719399) (lf 14631420098) (lf 16577650871)) (node (node (lf 828750302635278472) (lf 116561118134336) (lf 828750302635278472) (lf 828750302635278472)) (lf 103916265447573) (lf 5839069209) (lf 3260687)) (node (lf 53330676293661) (lf 9224218816401005428890) (lf 123710025212065) (lf 3260743))) (node (node (node (lf 24740957888517) (lf 17046683655) (lf 24740957888517) (lf 24740957888517)) (lf 8486285992611741450374) (lf 869299194305118384) (lf 1007735)) (node (node (lf 99516071190661) (lf 819244) (lf 99516071190661) (lf 99516071190661)) (lf 16040583343) (lf 123709085524113) (lf 2056379)) (node (node (lf 837756402579759250) (lf 15435874371) (lf 837756402579759250) (lf 837756402579759250)) (lf 105015777091735) (lf 16846151899) (lf 3359011)) (node (lf 106113677861009) (lf 12953559227) (lf 13134550210374361710628) (lf 3227993))))) (node (node (node (node (node (lf 1106053) (lf 3342687) (lf 1106053) (lf 1106053)) (lf 8264866511433774596240) (lf 12953559221) (lf 108203214782563847118798918)) (node (node (lf 253969) (lf 98966247473176) (lf 253969) (lf 253969)) (lf 57727112241189) (lf 565315) (lf 1007667)) (node (node (lf 117110136348821) (lf 102266661453876) (lf 117110136348821) (lf 117110136348821)) (lf 35737416605737) (lf 5839167571) (lf 2007229)) (node (node (lf 18143888236557) (lf 13422420040) (lf 18143888236557) (lf 18143888236557)) (lf 105015642742935) (lf 53332555817045) (lf 3375401))) (node (node (node (lf 2483200005) (lf 3285391) (lf 2483200005) (lf 2483200005)) (lf 15235113123) (lf 69823216705567) (lf 8781695141208057757862)) (node (node (lf 9731940489) (lf 92369446043676) (lf 9731940489) (lf 9731940489)) (lf 101716705222793) (lf 117111478853765) (lf 2056371)) (node (node (lf 87421443301523) (lf 13087719478) (lf 87421443301523) (lf 87421443301523)) (lf 3557187619) (lf 121510330671253) (lf 140203773386943)) (node (node (lf 8117288054694580748428) (lf 15435874383) (lf 8117288054694580748428) (lf 8117288054694580748428)) (lf 136901614297257) (lf 1008927827197329564) (lf 3424565))) (node (node (node (lf 1237127) (lf 3244417) (lf 1237127) (lf 1237127)) (lf 99517145063587) (lf 140200551866551) (lf 16712016041)) (node (node (lf 10403111059) (lf 98967321215016) (lf 10403111059) (lf 10403111059)) (lf 11678343330) (lf 128106595131529) (lf 7986798647)) (node (node (lf 101715094462613) (lf 116560715481146) (lf 101715094462613) (lf 101715094462613)) (lf 6863008549520194945170) (lf 1108007568553951430) (lf 3416479)) (node (node (lf 12819095707) (lf 139652339056726) (lf 12819095707) (lf 12819095707)) (lf 9150449853405299277976) (lf 140202699579551) (lf 3277119))) (node (node (node (lf 92919001325701) (lf 1695879) (lf 92919001325701) (lf 92919001325701)) (lf 88859811120685952352403462) (lf 11806492703664705601584) (lf 1144045712428351662)) (node (node (lf 46732801187861) (lf 12080021548) (lf 46732801187861) (lf 46732801187861)) (lf 7449468967) (lf 647239) (lf 136905708437688)) (node (node (lf 50029725442067) (lf 16644571200) (lf 50029725442067) (lf 50029725442067)) (lf 9002839869819446395028) (lf 1549285556453179416) (lf 3227927)) (node (lf 106113677910173) (lf 35738222026781) (lf 123709957996704) (lf 3440973)))) (node (node (node (node (lf 1204359) (lf 3391845) (lf 1204359) (lf 1204359)) (lf 2617548835) (lf 1564735) (lf 108203214782563297027211302)) (node (node (lf 1433745) (lf 10201096216) (lf 1433745) (lf 1433745)) (lf 10920940892388331929636) (lf 1614019) (lf 13651140118577370775602)) (node (node (lf 7822230220957885309074) (lf 12080242740) (lf 7822230220957885309074) (lf 7822230220957885309074)) (lf 11215908654132681342992) (lf 14430150867) (lf 70927023824959)) (node (node (lf 18143888187405) (lf 123158724870216) (lf 18143888187405) (lf 18143888187405)) (lf 9076653869361651925142) (lf 53332555702301) (lf 3522857))) (node (node (node (lf 13221568645) (lf 3359091) (lf 13221568645) (lf 13221568645)) (lf 29139809902627) (lf 96114251522628260181950494) (lf 1908841)) (node (node (lf 14026940553) (lf 102265050841116) (lf 14026940553) (lf 14026940553)) (lf 8560118005452542083208) (lf 56630687899719) (lf 9224480056518695862450)) (node (node (lf 118208171548823) (lf 116560447045686) (lf 118208171548823) (lf 118208171548823)) (lf 3691405331) (lf 1098999269653364884) (lf 1148555359906676926)) (node (node (lf 1302559) (lf 17046683727) (lf 1302559) (lf 1302559)) (lf 136902151184565) (lf 69825498701855) (lf 3359031))) (node (node (node (lf 13745036271621) (lf 11274616839) (lf 13745036271621) (lf 13745036271621)) (lf 98967120789636) (lf 140200551833759) (lf 8255299691)) (node (node (lf 15944596496403) (lf 11274838056) (lf 15944596496403) (lf 15944596496403)) (lf 26941055131661) (lf 1044945627757707400) (lf 16712130775)) (node (node (lf 88520954912905) (lf 126456320278586) (lf 88520954912905) (lf 88520954912905)) (lf 1387141674136125460) (lf 1108007568553853078) (lf 3514795)) (node (node (lf 14966841503) (lf 139653010145376) (lf 14966841503) (lf 14966841503)) (lf 94905178124558541550665754) (lf 9371950412022486253726) (lf 3440961))) (node (node (node (lf 110511187435657) (lf 14362402902) (lf 110511187435657) (lf 110511187435657)) (lf 100617059377319) (lf 11806492703664571285536) (lf 16040927441)) (node (node (lf 117108257235091) (lf 1597484) (lf 117108257235091) (lf 117108257235091)) (lf 11879702695) (lf 1695943) (lf 8523833451)) (node (node (lf 10404369013426501148690) (lf 1695939) (lf 10404369013426501148690) (lf 10404369013426501148690)) (lf 11437260579116744491030) (lf 6376087579) (lf 3195163)) (node (lf 123708011454623) (lf 35738221977645) (lf 7181475939) (lf 3227987)))) (node (node (node (node (lf 1597603) (lf 3359079) (lf 1597603) (lf 1597603)) (lf 87650737709102135901454371) (lf 69823350956091) (lf 128108608413863)) (node (node (lf 1433759) (lf 13892780056) (lf 1433759) (lf 1433759)) (lf 10920940892388331913224) (lf 1613893) (lf 2007251)) (node (node (lf 30238247673875) (lf 123157382692916) (lf 30238247673875) (lf 30238247673875)) (lf 106114751733905) (lf 14430134419) (lf 69827243663423)) (node (node (lf 85837127663780156267462668) (lf 139651399532616) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (lf 106115288719541) (lf 123709890977949) (lf 3391789))) (node (node (node (lf 11074183301) (lf 3449251) (lf 11074183301) (lf 11074183301)) (lf 24741763391493) (lf 140200686117051) (lf 57731139051561)) (node (node (lf 7674638256168252833928) (lf 13892812828) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 32438747504683) (lf 8486430125394151096454) (lf 2007253)) (node (node (lf 6715326495144419672198) (lf 126456051843126) (lf 6715326495144419672198) (lf 6715326495144419672198)) (lf 12550840499) (lf 1761367) (lf 3195139)) (node (node (lf 4228112411) (lf 14227898452) (lf 4228112411) (lf 4228112411)) (lf 106115288604825) (lf 140202833862875) (lf 3522871))) (node (node (node (lf 40133852209157) (lf 12080701492) (lf 40133852209157) (lf 40133852209157)) (lf 56627600613411) (lf 9371806279240076607646) (lf 69826438324327)) (node (node (lf 46732801122323) (lf 13892911144) (lf 46732801122323) (lf 46732801122323)) (lf 11068316686594672459788) (lf 12175328519692063703106) (lf 17114783927)) (node (node (lf 720660063086346376) (lf 109964048269376) (lf 720660063086346376) (lf 720660063086346376)) (lf 103916265447603) (lf 5839167513) (lf 3195149)) (node (node (lf 35736342732825) (lf 16644882534) (lf 35736342732825) (lf 35736342732825)) (lf 9224227824150620029098) (lf 6510321697) (lf 3547567))) (node (node (node (lf 7379454313395251101828) (lf 15436144742) (lf 7379454313395251101828) (lf 7379454313395251101828)) (lf 127005875298467) (lf 106115691389105) (lf 1712305)) (node (node (lf 86321931657349) (lf 14227767340) (lf 86321931657349) (lf 86321931657349)) (lf 16040452267) (lf 53331750395921) (lf 8255135803)) (node (node (lf 120409073885339) (lf 14362894422) (lf 120409073885339) (lf 120409073885339)) (lf 11437512784544503480342) (lf 16846135515) (lf 3440925)) (node (lf 106113677893777) (lf 11658617006051033448476) (lf 126459072495778) (lf 3473751)))) (node (node (node (node (lf 1409359877) (lf 3539303) (lf 1409359877) (lf 1409359877)) (lf 11476983971) (lf 69823350956079) (lf 135805726941383)) (node (node (lf 1187857) (lf 10201366552) (lf 1187857) (lf 1187857)) (lf 97318121824393) (lf 55530236715013) (lf 2023635)) (node (node (lf 47832447049751) (lf 139650057355316) (lf 47832447049751) (lf 47832447049751)) (lf 864788446912512144) (lf 46734814781461) (lf 115457138711704186097745982)) (node (node (lf 103914386186381) (lf 14362992726) (lf 103914386186381) (lf 103914386186381)) (lf 106115288719529) (lf 15101305045) (lf 3359023))) (node (node (node (lf 188423) (lf 3383707) (lf 188423) (lf 188423)) (lf 55528088969221) (lf 140200686117039) (lf 136904835915977)) (node (node (lf 5570224147) (lf 126454307012636) (lf 5570224147) (lf 5570224147)) (lf 58827831894059) (lf 114912455614661) (lf 8523800679)) (node (node (lf 1253401) (lf 13087752250) (lf 1253401) (lf 1253401)) (lf 12282388643) (lf 47834326425623) (lf 3293443)) (node (node (lf 10805829783) (lf 123159664394326) (lf 10805829783) (lf 10805829783)) (lf 7084382990303170461848) (lf 140202833862815) (lf 3473723))) (node (node (node (lf 40134926082057) (lf 12886007872) (lf 40134926082057) (lf 40134926082057)) (lf 30239724199971) (lf 35738356162593) (lf 17114718439)) (node (node (lf 29138736029701) (lf 11275108392) (lf 29138736029701) (lf 29138736029701)) (lf 4228259887) (lf 5436448781) (lf 136905775456441)) (node (node (lf 828750302635262088) (lf 117660629778496) (lf 828750302635262088) (lf 828750302635262088)) (lf 103915996881045) (lf 6510256201) (lf 3293455)) (node (lf 35736342700049) (lf 9224227823600260169882) (lf 123710025113761) (lf 3342663))) (node (node (node (lf 42334217805837) (lf 17046757502) (lf 42334217805837) (lf 42334217805837)) (lf 8486322024707362447494) (lf 869299194305118368) (lf 974947)) (node (node (lf 117108257235077) (lf 15435874348) (lf 117108257235077) (lf 117108257235077)) (lf 8781505959783715651750) (lf 14027399313) (lf 17114816731)) (node (node (lf 981871590655615122) (lf 15436636262) (lf 981871590655615122) (lf 981871590655615122)) (lf 101717107859607) (lf 14967070875) (lf 3211559)) (node (lf 123705863905425) (lf 103916399665309) (lf 1603336999258325028) (lf 3359067))))))
set_option maxRecDepth 524288 in
private def p2225677 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x14402785291106028c0508021003e1baa3bac83b0ee92c3e2378b0d95560d52375c8e30dd62a041d488c711920c8c553841d11ca2c2e3658b098d621b8a375cae911c514a6029804f0a52224c324804f0a521bac4514adb8bc217a40e18204958b1b5c227838e94fb09cc15746eb809e14a453e88870d6a0ecc3754a9d912e212c4488a9187661ad456286e894fb013c2948a9d01460284010801f14fa1acc37186cb0da2229456d888894fb013c44b884b1122014c449804d00361ac456286e28a53014c2948a9114fa23c2576c3bd15d12b6e20e8323154d15b632f872a8a532a7454883f10142013c0438021003e008c00e8003000214a431786430c96275c4e985ed0bfa2044409874b0e9a1ddc3d4819906a615b4191832502de04863b781208a532a441a48183022a013400d8adb001e012c43d84cf077a056c08885290dd52b6e5488b0b15222bb456d8b0895db2a445768b0b877a2c2653e8900943f287c2374b078d622bf43744aed95222a7400d804d06922b3c57683f103060454050809f0042007c011801d02ba056c0888013049e0abc177809d03da2c1c53e88f6960f2b4c57489cc8fbb1da441387dc960b10442324b038e020f7a580c4b30db2153257fca0f0c152a460298a910c92191c4ca4a91822a014c026801b155a2a4257ec6cd0d9e12e2556ca9910c2012c42b886515062b0a548c04d022a2a645488ae913062ab448e4a918036013400e8023153a2a640518021055e2bf45748901130624741f98a430d720d9c076801904da2a444eb4afd93a6246435a86ea95f70e3c34d83d8953b013c0298a9d15f629f44424afb9146221c44688930d6a192c1d586ea95f309ac19f839095ef0c8c1a84af5887a1b5c3954af395960062578c35115df27f42fe4aed92de13b427784ab09992bae21a809c95d31ac43754ad984de2b6421c8ae78d420e4a572c15d02b607ac077809d003209bc19f8ad895c709ac19f838a956721944b6834914862aca570c2f115bf070404e4add8626027256dc6b30dd52b6621c838a95af1d343d44ad589da13bc2684ad38b1a06643bb874b0f4e1fcc1a9868d0a451e6e416879a953b014c00d8a9d12da21944ab88f114fa2434551ca4315452ace4b68865121a2a8e35c840713b92a76026801b15462a7432488ed076e2acc5674ad18622027254eca9d12012b261f086b913b92a8e08a80a30042008c00e804d00362b2453e8aa312120c643248ace901f20ec4074a7d8146008400f801d07ea29f41aa4acf85660ac410c824e9593192456449dd87622772566c24706c52b265648acb891e12442674ac995920ec45658049150a217a565c6b907622ab452183b1055e0acc1b3836301da0f8400c826d06322a444b24ac993a62a761d886b515392b1e288852e958b1b3436784b9158712ac2674ac18b762afe36a854a8edf1d9441c876e8f2f20ec3cb4abd956e1e9a55dc33b157303b41b24ab7906e1e6255acab106a12ace18c88ec95631ea4557c74d102617fa556c9e301da056a553c3f1154e0d2c555c9e50f992aa6077815a954f0fc4232479190721e42552c649055d287e50f877495470ec41db89089543247454189ba953f1ad41d98a9d8c961baa4b9c97300312a6e27d84d095330ef41d8891c952f0ef41db8966952b21ac4cd809c952713ec2f44a918bda2a3e16b85ff151b1e64545c837102124fe49f885d00312a262838522950f08040ae4a8586320ac2541c10102b52a061da83b111c529fe18c867a94fb1e9c3a5879905ad28e651c846694f70e7453cc6d10dcd29de40d846a94eb10445064a7386ea29c63d7878694df07240bf4a6d8e1629ae37d84dc94d3167c3854a6782021a841b24a658d9e1b9a531c30711e1298604484d70eb220e43f04a5f871a0e440e5813894bb1b3452dc6390dc5296636586e294af16842974a558b4a1c2a529c6cb0dc929462cf852e9013202c4044a4f876a1ba2526c50f0a9928fe19d80f506c928e638d881b947220f23eac7d5147e1c723dbc83710351d4e3a987b6949720fc41e4a4986c60d9407a89e2948f0cd41c74a458dfa1aba521c33b06720062520c1c5018e04da51fc753108928f6287854a9477210c3d9c8370f6528e641f87ca8f5b1d4c3d64a378a1e151a51ac66b0bc91dae3d2883b0ed528ce07785130a5d28c60ff809c93d710f44f5482f905e1a3a517c31903d6120a3b0c10706d11d0e04487430ec128b611a834c945709041a64a2983de080c04e49eb876e110418c809d00da27aa513c31b00da0ac2512c23d0699288e0f084688feb1d3c3fa4a218d6a191c5094a1f90761f3250ec3a914371acc3734a198a02179250bc753102928561ce86e494270ecc3724a118d8e17b411c825d0bf61824507c80d102f20fc40b4a0d8d8e0c1c12e846506e2282e3e587af907e1eba504c009140f004c126421d843a17da502c6470dc9280e41b87ce94030e74373473b800a022439b88390eb11ce6002873b0e7127fe2fd89fd8f5227ee416881293f30c8c1a749f788ca27d63a987d493e710f4223840c93e30234047845093df12844f6c00509ae1ce441a87e293d70ac41598219050127a63a587a693cf140418d867a93cb20ec3d241f983f207a404e49e3848e092400c49e18c7a09cc15849df84360b1a4eec36306ca03b407e82470031) (ReplayFast.packedGroup 6 0x2dae01f804106e92da6319825d051d28e6343868314712d9e12e863505252d5e2cc8b5696cb167c29a4b6381c20d52128c33d08620f62125c24b001609425b0c0c316bf15e40bf4b5d83fa0c5c1db8482885f022421787c78eba209c3e34b5b83862d66058809c96af14442994b41880e1c2a59fc5bb0e512cf62da85150a8d2cee096809c96631444295483d907a20fc3d14b2b84e618a258cc0ff0a612c1e03484a7099d2a76351872a94db10f4395456d8df215b250fc6f90e51285e27d85e0916f22dc45984dc93bb0c7418a809c8fe713fc04e47a5864a0f8c1a6477b8bda17ea3a3c4b90c8612d2390c1c702f91c7e2598b010d5218a20e4c1c90afe172a1a5c7210cfa1c7a134c6f30799028634186870e39021e2fe805393fa0d32028c91d047a274a027c8370fe5008e361842506e500760b8844507b10006028804f010e220c02988d30002045405180a1013e008400f8023003a013400d88e304d2231c5408b4684d31ac442888d711a20d2c46683bb02ba1b9c0f9869b114e277446583fd04d10d2e53683e10ef60ea44648323143e0d2c45387a508061d1c46587cd15d51dee0ad815d15d20684317863f114e238446f8a9d0bda285c3bd4a6d968e0ea44648323143e229c5368b3e943f0fc450f4a9d87e206423bcc2f90561021e027808700a61de45954a4989661542521c5a30e151de602780870036013400e801f00420284051800100a6224c3bc88a290271f8426b4779909622443258b0714861ad41d98a9d1132204c52486e90d961b444528889083a2d041f0846b11021f4c0c8874f8e9e1de254ec64b0a3a2a72583c887160e2c561f78884960f221c3258b19161d2bae1f18b0495ab1124225809c95930fa44764ab38b761b543964aad87ca239a552c0fb1547169435b8aa18a1e14ba548c40307b1278e19e8171088a2bea134cb1502ba056c0f58269013a030c2198019058a0f5a4eec32507d6287a408c43315d51e9e2d6871c8eef06f4134474b87de22a2134c3d907ba070458340878002045405180a100a6027c010801f00460074026801b0f4e021c0c18b3c810f045404382691566255a134ca9110f6260c5518966810f045459d83b1010e25b4432899514861ad44ee83e103221ddc3a5881116622ba2043c11516760ec41a48a9110f6260c5508a43155a05740ad80ed010e09a40f681c30382273439989db0df21cb42a986d5138909a643d898313c600641d889ad013a09a45524aad930621ec5644a9187622a0c1a4864b15962b545568a908f4f014c3d38995163b0ef4569c64715d11e9e00d804d003a007c010809f00a6028c3d3818315a6045458e4b538e021adc2d28b4d88061c2a58ec1830c922c72591c447071d2b4e08a8b228f4f000408a80a100a6027c010801f00460074026801b15a61e64460891d169a247446081910eee1d2c3d3835495cb09bc221838a95a725b44c48865121a22d44ca83bd16a6255c543898f16aa06443bb874b0f4e2b4c4c58ae512520c8c1a94b5587ea23c25a9c3f115da064431786410eee26444c9874b0bda20442fe4b4d87ea240250fc191069627a43bb4799877a2c82294c3f307e2239a043ca1f0321000608a8051009e01342948087114e220c00088c701f21e625a5c1f302a91e66540815a8003014404388e300a2013c04388830a52229c02988d30146008400e8b4b0776233400087a7169a1d2c3cc8a6d07c20b5c4624b518c8a1b8a536c8d711a21ac453688dd0e6623945a7c64514b129b62d18a6c969b021c028804f11062d2c1dd88cd01460284010801f167d2d2e028808700a62d264698b478c8a2ba259fcb0f07de2312043c529009e006c0438b3f11022d044514b458df21c2a5a1c6a90a5d2d0642588911486102c1d986b506ca0d8c07889e2967f006c0268053022a14a40438b3d87622cec07c815a956f0b5c55b87f296770ec4459884d116e22d4460864b15062a4259cc6f9166f1adc59ac5a508121c2a596c3ef07c623aa043c529022a014c027804d010e2cb2599c43f08820272598c62f0c8226444c985ed0bf92cbe158821905652cb65918b2b912622344518b298c962c9e1dc8ae8964b10c41c74b23952e2c8c4608b2512cd2c8e54b8b2312ae22d4592c1f302b92c8e54b8b218c962ba2090c26f0139021e0298121121a26540278053112600840118aed0c5e19044c880871325285e50b85fc82d70fbc4784121809e048444388a30c96013c57483a702d62222409c6b310261b8a0b5c04f0146028402680010f4a1d1c3e6816b16332c24409c897109622443658afd114a134439984fb113905ae236841d16162292090c02100462c6431786430c96275c4e9891d010f17b42fe88130e9a1ea4000c529009e021c010801f000600041aa835107c60c8c090816a963314a408a80a3013e008400f801d009a006c58c4b1b8da21ba258ccad515962bb4460887b123a2c6c1d28b18963b2c741de83a515322c6649c832306a21e9c3a587991632240258fc3ef12012c7657488c1135a21ec4c18b1b82b6057407581e500320274134831305612c661f782d6962b0d141a18018960f0bd404e46eb80962c1a294c6eb00a214a40298b1511a52c5e2dd854e962b19144714b138bfa204c3a687a906a91bae028804f0a52220c37588cd11c62c461dd8ae88dd7)) (q (ReplayFast.packedGroup 6 0x1f9e43287e6905b1bec56f474789de1d1a26ec86709b9124602584908f9313bc57e44b989de12e225ac4ef096912de27784b68963219c3e4448989ce122425844dd90c2137200bc01709b9003600684dc802b005426e401992f20062413c891003120864c18018903b249c00c481392aa0062405c90b003120164bb8018900325fc00c47ff916600623fec97b00311fc64c280188fdf234400c47e991de00623f3c96d00311f264b7801889b7136c00c449189220062249c4930031123e2478018892b125400c47418f921d023c2c7c90f0902264028088800b2014002473d904e1cf2286c8350a191f6e41a87fc8f0320d43c04767906a1d9a3ebc8350fb51f1641c88128e6f20e439b47bb90721f123abc8390ead00a63eb80288f1f1f5c3c7479d8fae1e72347c8370d1d1d1641b87448ec720ec3b1473f90761cfa3cfc83b0f751d7e405875e8ea320b43a840a5905a02923bec82d103915c641f857085d720fc1754217907e085a347c8330d1d1d8e418868e8ca7208432945718ffe15c23afc8010ae114363f7850c8eb71fc428644e38fce138a3a8c7e909c50bae3cf82ea842f1df410b40a58ec60292044c75f01111d263ad808880531d4401447458e9200a239fc7450051001639f80048e7b1cf400247418e820012090c3a502412ea65f38bee97271b2c5c94acb807e2ea226bc4eb09ad1dde04c877694eb0f9453a4ac395962b0a508c63314212f962278c1a8e3f1b6438f46eb89221baa57dc33d15f528be1db8a2e97b710c45f24b658c922f6a56fc51115bd2b963588b648e8f12443a34a87867a2b92011c32b004519761dd8a8684cf0104133426580820992286c48b0a19196e275865c89f3139427c45b389d6196a030c4e90b6500f601e80608963010c2584125807e0492091c03f0245294635b8a50948f1b445234b5b89e22d6a5abc6b716ad2bf62488afc985f1acc5324a3f8d7628fa03bc04500ed01d602280748a0713b42814139808e04e209ec047027904de02381368277011c09d427f809209fa13ec04904f909ee024827a8503012414045cb89e2172a28dc4930a3512a624784a8843b125410e45f7892a17da2e7c4f10b9d172627885c88b9b13c42e644b9892212e225ac4910969199e2798666896f124425b4b6185ee0b1a0cec19d16c1072627881c89483011c5204c2d8bda1822615c43d090530a62dd85e2984f1b642598622984b1da43aec75d0111308e08d89488e6f1cdc0024c2180ca0aa260fc25d05252b8608a854c905f195430447c38fae1f0a3dcc83f0f71208e0588ae08fc304cc1c74731907e20ba26bc4d70cb61f8441c8822806301b4398815f0062021260ec6dd026a0e3a60dc6d70b7e2b1460cc6a70e5915de2bb85730e59305e098854890bb251442e4c15910608f444f4c0987f63054604422184421aba60ac701086e0fec18a89dd02e20f541ec8343058d304e047808d08ad2a7609785bd0a91153e27884ed0bcd15262a4869f0a9d1f1e36c84b30a9d10b621687c701111d76413875c87b7197c54e8bd487ab0f6c35383d4982308f447e4c0f86462db2606c5770af20f62605c94b12a616b44a44bef97de1372255c48f0955302621b8480980f18ec32f867a980b12cc2a34c0386a21e34147451f8d12147c2fe4c018256152a5ffc6550cf504861c7838d025a04825fec26f07192fee01b811097f3072c04e4bf78aea15cc2a34bf5887610e404e4bf3848208d446f4bf1864628b258bc6d5162d2fbe247849109912fb659985bf0e5d2b4618b8ad097d71134227809c97d304c40ae473180da02da397c7310d361cba5f0cbe10bfd2f9e27984ed0cf52f9619e83fb07b12f8e08a854a90bb217404e4be1892e134a5efc1150b52152a5eec6dd0d5d2f6e18d807105612cae348869516552f6634886950cbe18ec3124bd780e60ac23aac8350ea92f56369865f0c452f4e36985f50d5d2b661cf8ad897a315342a785150b952f3e31c86e8979b2764363893a97970ecc1b04bc9938e1b2449d4bc7902e1e1a5e2c96917870fbc4814bc187ea240a5dfc3f312051f963f284d68ed70d3c3b58140977b282c2344a47873a291a5ddc2c707bd2ee657486e30d6a0efa5dbc5ed0c662da45c385fa97271b343688b92976b0ebc5744bb3864a0f8c1a74bb186460dd25d7c32508222e8a5d6c5a50a5d2b7e2cc85828a6b0e441c782f915bd14b629686970a692eae208832b08ca282c5d14ba98232045c39d4b85847a2bda56bc49b17091e3656b878c974f08f44ea4ba584d6297a5d1c11b0d920dca5d0c4af0c152e7e34d86930dcd1d663ac8088973b0eec50d4b9b877a286a5ccc10706c92e5e3e787b316d92e5631f86e297272e4c49d474d8e9a1e325c9c9d9065629d2176c2ed05912e46139838c971f280c14b478b906e1e2a5c6c32b082209745b68a710529280e501878a971704cc1c84b8987ce2e223f1c7e309ad2e260eb8468970f203c3c44b858bda17e25c1c1310a9906060638180970304c41c74b7f87761b9a5bec3a90dcd2dee09883a5071d2de60a482a894d71be44c289b114d52dde135838c96eb0f942334b7384b2108c1b84181838a06023b6c80b0ed92dc61f48325145928c60f68a3096df04c41c84b6d8d8e09741b8436b8c5e17e430085ed048208f447f864111890d861b0869906d5) (ReplayFast.packedGroup 6 0x34be07088ee9a5b0c1c5c94d258d9a1b9a691cd25128e1ac46918a6512921914693c5551281349669186b10b3e1b9c34f852b14a200e432284a89a4734b41f08d25128e253449e88eb17b620543d68d23120e0ecc1ce88cb124208e41838bb70c72253a691c241069a2d8c6914bdb91d618bc693849b1282192c31f88cb17b6253a696cd2b0d622514665cccb0e15349e475862f1a4d34ae4a285951075349e300836b0472241c1d988ca9a4b1ac42cf8d290e162514693835d1a4934a64a28cca9a4f167c2068b43128a0684692ca510a2220ea691c88b06460ea44904d218386173a68fc647119534761de83b51196241c11e825d06460dc4468834c9a371cc43d14d1986720e645d24d0d928a343268bc6cb0df21aba68acb6d141611b2689c3b50dcd34463e784649a1f0924123893e9a1b166441d4d0b8d421b9a684c3b315a52e3e5c7846e9a0f15644a44d05883607542344d0382ba056c0f881109427192c5094d018d9e28da17dc2f905f61caa10fc2f3043e0b1a56ec31b15b933fe37186390c8a12da511c733144533f61f8841d11dd33ee191841d06e52c9619e8b2499f3064c0cc81b701021d5c3ac4cf789f6134a67ac77d0f6933ce2958cf18a5e33be01c84a896770e845fa838d071e09e459d4ced866a0e6c1c84ceb8dba04c45264ce9867e0d042474ce7865a0cbc39b4b9384722eda184c6c704ba182432a8cbf06e10a5602f86350d8e09745b38b9306ea0a5411b83091595339617d827a99c71b3c3714a158d6a1b4450a4ce186760ce44104c77884a0cac63b8a3b1745337e28c833b0d5d06ce0b481b299bb17bc6424cdb85c2135a5b9c32b16e50c16182841f08cd1e463c8875899b318ec66bc6db0bea09dc3124cd586562db23d0c4250e350c3e3d0830e83bf0c340ef846e99a70cec40e4b6b96d62162668c5150d5d2d0635c8b4094931b645244caf872e1214657847e999f015411f82968e7f266c39f4ccd8e1625de37d8897001a25da665c6fb1075332637d8c40998f0c2414b4c4d934a005c0068c4c998b161c4734cc38df63122660c325186d32fe207872a997b0cd41cb836299770c1c4754977912e1bec4bb4cb984560a3a65bc3e70b5707742344021851e008414a4587882e2dd22b8c5f30c15123624984950d5d06ce28485870b5615c20d8c1b103661c72245c48b091a1cc2655c6f30b5e32aa658c8d7196132d634788429967038464bc3e3192d32c60068017002a1fba657c43b13b932b618389009957109c38e4ca9935a1c2c37d8c1a994f1b044e24ca595560d3239fc00d0e7d2e2620b8b889947102c3854c6b8da231aa650c983126d327e36883a30dc931064ad8c40993b19144a04c979766105c64b4c9b8d961b4449d4c11846a304264cc78d052d325e555846898f731ec2a64c958fae0c9c24483510c0e324e3be87a8992308d45874c8f883e10843a44c8d902a17f2645c6fb18f932264fd85fa990f1bcc20b87a6989324446244c85847217ea641c38d0722072c640c0c1027131fe0f081d7117931f64968017001a005440e4a0394060a3a63dc1350b96151a63cc2f904f931de37987a698eb270411c88f898e7002c0864c71873a0cd41b14c6f892e17f2636c6330ef531ae1d186e698d3126c2fe4c678d6229ea632c6d11402221a3d3c6c10f4d318e363825d0c66317a630c25d18bf17b4305483b801a20ea62ec63f0c49316e2ab89c498b3071c0e785829837003460d4c5791a20d4262ac5ab0b5e298210bc2b90be6085a629c055052531461848c4f80f20b5a3b7c8f5001a1dba626c0150ff9312e488870b0df6312600b8015001a202a623c98312c9311624d86370c01310e2b0895c9883005c00a800d102530fe2b089cc987b00cc4104c3b8aae252261cc7cd13ca28b261bc0e1069d03c619d80f106c91e4e2a4854b0096145428b8017092500160028793058530d63668b949817302c050476f802a005c3f4416d82da1dbc0914c338d52151a5bac30716e930c65b68a71051d25de00b8015104d20ee00b8015127d1cfe00b883a893b039403e849d00b208dc39f4423884625da60dc017002a20825f7c2b70e752f6e11c877a92ff24f448386b112fd2e4e12a822d05252d0e33985e896071b3c5a84afd9306264a4f5c9eb11520f944574adf930623fa53ac6cd0d9e270a52dc983117d27ae1f383f311d5261645089838d9a1ac452d497f880e0ebc385869b0dcd25ee11c829692f31b0c1b849778656096415b83710cfa0f324b9c407075e0d924b7c8d5119e1cea4b6c6930d4a14ba4aac2ad02a60aaa493c6951685242e34983d891df0c8c42f834f11a327943d848b38e06160a448c5490a961b6425b4871867a111c581486f868a0d0c26d486b80de13fc05b486782ee1c0c5ed4327864e0ca439c483f8e0620fc1ec48658e020f5a430c065016d21362bc8703109a0d0c1ee45338d321ab4299485f86460dca42ac32306e1213638184db107e0d141ee46278c4e1a74315483f82f6136a41dc015106120e62478532906f10fc4f5483587ca2e4a3bbc0930eed20ce1958a748dd713bc375401990e20062413c84b104d208643d8820903b216c40e481390be204a405c857101520c64358972900b21bc402480190ee20023ffc84d0ffd1ff643987fc8fe321fc3f847ef90a21fba3f4c8550fd1))) (q (q (ReplayFast.packedGroup 6 0x13c43944dbb865610941bc4db19b6236e66d98db7936a36d62ad89b29b6715842ab89be9b63226444e8553113536be6cc84c89b5b10041b14dab8d661ad4489445f80e60aca16dc071056508460f1845f079a084416d873a9b531ccc3d349518802101c4a8841712cd369e36b86dd13b616b44e24da5838a04e215fc7e3057e1d226d1c5b70dfe1cb26d0c33f04ee0e426cfc07702b936760ac802b02b9366e005827c9b3300bc2554d9791b223742a988da9b2b0cfc2484d93855602b41574d918d62347a6c7c0090026093a6c6c0e701b622625c5c24f055d2b9e1a08b8a87172b9c1c54ca38d72328a5acc1bd16b1306e4d68c1a8c571b6432184b30c55115e04c809b08ad334637f86d519a12ae619d83ad1571362e1f683ce85c3137400a80170926124417088049b0f005c6c345198a32030c2c14d89802a00340854d87802a003426e83470919361608989508eb71f8c3ad86ef0e610e4e1db831706222fd404e812d0725360e3698d8296771b6c59d456d8df235a4369856d13ba10fc3f94d838cca10fc3954a7d874a29f26c0c649056535fe1d2812d02b935f624b85fe9af7057c0df815a9af30e9413982b102be056c0df8adc9aef1adc2cf8b138a5e14ac0668497162535d6535870a85c316ec36a854685bb0b8416e86089ae71b4c2b64d7180e613426b7c0d3069d35b611e860083cf07dc0f3809c965b2cb448347f3980e35a43f94d6b896633aa6b4c65f0da61ca40e7872a9acf05cc2c14d6596da0974345860897db0c744ee867117d9358e191834c9ac31acc5504d5f8c8e294a6aec81b1445356e12c82550e7535660e681369aaf125c2954d3b875e1ad469d4d558d9618e45ea4d538b76151c2a486a50a2e04dc0e5872c9aa30ce419d893e9a9f13ec26484d1005e01d405580ad1526179c2b98ba897ab197c1ed8bd50c5617d417c827a9a9b143c35986cf1a0229345bf81cd0a5e15cc2e54d4b820e295a067c0cf0e71350619189f50f5a1d4c6a0846699771b2c65d8bd49a9303ec2964d478d9e349a374c6b30dd135163658a209a871a7c2984d4186e20a141a64d3f8d8e09745b384bd0c1534f63658a1a9a771b2c3734a1d8da2287269cc6d1074e281269bc6b316a129b621e89dd0ce229b439786a7039a2b1269ac72f0dfe172260cc1bf03863062699c02b006e0aba698c02f00760aba695c6410c5534a617e84529a4f192c3744d238a960e4417c81cf08a534764f28354949f1ad45274c1998320e3a686c33f0db609dc1ca4d078d9a189465dc6950dc530ee2878b9f8d6e167c6794b7f8a9a151c0e680c1026d2d0e61d8a22963315242a68bd10d5a073c60e4b0988160d924a6c6ef129925fe287852a929b1bc4530494981f20d924a0c0ff0a6200bc0ad483b8b3214ba417c4a71631044e4bf894b105e222c0898561128d044e0898c2f105e222c4bf89490ab6252a089c1130c8e1ac45cf897f129620bc5bf4113928229ac4a9883b073a241c36888cb1306253c58486691a1a044c49e897f129620bc44581e10e56103c4a6881511d627d4183846492832d0c41d839d120e232c089893d12fe252c3998d0d105e222c0f0894108de1f34407894d929a31b611e8c6c9283044c65d893c9077232c089893d12fe252c417888b03c224844a0869b0d7a1b2c36686cf1076254c4a789490e66107412e811b08d2282c1bb4941929a2484089893d161218e4698894e90770f84089893d0d622514385883b0b3a27aa417c113127a1ac441789410c8a2ba43718983076a0ea435e86cb129e241c49089531a1a107468e894c905f20bc5a1c983129d20be4bf8d23128e20bc6838a1a905f1ac4691894716860f84089893d12fe0ef41da83a91196241c49086350d8e0974683894d0bda3474512840f083a1e8c4a98a6b102e20bc3954d0792961b3c6834d2392fe157c4a54d1f8d9a19043724d0d82262cb449e4ccb83ba039c2378c3b95560d3a512c32314492dfe2ad888a968725146868cca8227044c5a1888a82270eec61d86b118d61b9c49086bd0d9a253c68f894d04ba044c4a48c3b0c5e17b43228941095e182c40c880f190a23aa089c6b10d9e2d0c5bf888a821f043c004811299df07dc18b8484993b0ebc3734b4398762d0c64e4c3b8d6225fc4a58b111116338c2ad894897b708f42fe4b9f99c625225a1c97f0aca252a4bfcb43168e25fc4a386b11686299469389489687253469183af120e0ee446586b112fe251c1dd888b074624845a187a913f62f6c6718c3a968703845c2894c92ff34a4358897f0dc6348c2cf8b9f0e1611ec5a1497f8d62348c2cf88eb08b225fc5cf83b9119608d46358921098a222c191869f0d361af436686cf14a21c2c4a78949019a0f8412e811b06aa23441ba4b9f8d62348c635892108b2167c4bf832315d21b9c5cf869f0e1614ac52883e1092e03341a7894d0f5227ec1b544c58b3e1ac410083bb173a17a4574869f0a5629442628cee9a471ac449e8d2319c6252469589470b3e2ba43718d290d3e1af436586d10d9a1c2c52889531242253c1f080cd06ba107448388ef0646046c1a7888b0f460ef43d78b6d119534ae69186b11a56253c36686e29a57348c35886e30d96254c49e86d11242107434d8ae919c62524695870b129a0f843628d1d1116046c69789070766232c698cd2d11d5) (ReplayFast.packedGroup 6 0x353e3548dfa9a7b1aec6e54cef873e33ba5eac6d317a934660098d1898f71b7463d496f909e25ba29acddb0a692e960088ba49833113c60c43db8da60f6a67fc6451a9d1bde0258cfe83671bdc0d942178662085a0bdc70302f52b5e3188ad69a571b0c6dd4d17874e364259fc6d5167d2e0e36e8b8299771b346954c9b8c7232ea643c6b51a25284e35a8a1298e31ac468b4c578e66321a5cac6cf172925ce35889728eef02343bb4bc38da2369a573c6dd15cd2e9e3598c3490fb0eec69e47c98d6a31c23a3c3371aa1196e02587468c9f012c3e444b9809612e225bc04b096d17c64d8800d1c1514ee19180e118ae0dd2262c6cb098a26f436789c70aae1b2c70a891f1c2e23945d386cb0d9a276470b88e50a7618cc4ea453b8d961b344ec8c9b1c2e239412e84c5137a385448f83230d9e271c28389af10fa1af470c830117860d343d187a90f5e205c3a68b6d06ea0a4c16f811f01461d0c415864f0be2196c29d860c8c9f205c39886090c9e196a5e1c6cb1c2a247c4528bc307c221fc4d88969077611f424281f303fa230c40883eb12a5386636586cd13b2326c70b88e504ba13144de8e15123e0c8c4528c03051e039c3c3878911861ebc4f28b6d069a103c1f08e1912d20eec0f9847e9c33326c3658e15123e0c8c5e1834c8f1b1e341a64e178d96229470b8799132d385e36584c5137a1b3c2aa89c69c2b1b2c36789c7098a26f470a85550c8a265a70ac6cb114a0ed45744e0d822a0134066815a97830acc1778280977f03f41248366898b1b2c5e088e5098a1b3c4e3869f0d2238344528bbf007214ac2ad859f139d2efe36586cf138e13145e088e51c1a229434f8691177e14c2706c0090d9e1b4434f869101fe019c1de894118bf35ec09e4bc18d9627545e0891f0d9a27642f684c50d9e271c64d86bd0d3e1a4412e8633047a383445280ff0a62125c25385fd132e2034257881718bd38363658c9b0d9a276436789c71782247c12e89d50646131435e869f0d22046c2ae8375132e1ec425389e50a6203345c24bc19782131436586cf138e1a7c34886a102120d9c1da8531114a2efe2538bbe9783131434f8691007600dc2984bbf8aba265a5d6c0fb17592c261da8b08906b23445d144c599361b2c2628bbf13aa041c48f8323019a1b344ec85ed0d3e1a4441a85a10a56125c481824115691b7e1f186de906b1b2c36789c7098a2efc07d88a50ab6273a36fc41111dd131636584c5139e1b7c58e86cb0d9e271c2ad88a48dbf1b2c41a891f11861b7c4728bc10f6227945df80cd174e0d525dfc6cb177d2f063658c9b0d9a276436789c7106a247c47288c30dbe1af45e08903046a0c1c70680cd177d383e3c68b689c1b0d543d4874d16d227525dfc69f0d222efc2974bc1864609741ba811b114a25a41dd8ae913aa18bc12e85ed144a1e8c40b86450c1612bc4cb4bbd977a215241acbc10d96230c26289cf080e1004481896912a6077441a8d0911c92f06365869b0d221c2c5dfc5991c151b7e36583e11782247c36f87f1177e28fa5e0c6cb17811b7e36586df177f0ebc5df89688dbf0f84365869b0d221a841b283630436240c1f983ed12d2044c38583dd07ae10d40ce44c58d96131448f86cb0d3e1b7c452810114a11b7e36586df0d9e271c2ae8b47132d1b7e365887f0f921b3c4e386df07660ed4452855d1a9e265a6bbc05d00b21cea262c3491c1a004c36588c30d3e275470784c502162942262c6cb098a25a41f88d770f322392707c3491c1a004c36588c30d3e1a446ee810b1c1e0fc426289689c2304f40ae4e0f8d3e1a446ee80cd0d961b344ec89d5132e18c42f68c9b06460d3c3d489fb0bf609044814e0d8d96230c36789c70d3e1a443f88e111c1a383c48f8e15132e3774077855d1149385664d83230d9621fc3e486cf138e192c59489691c26033407788a50236075c3b5804d1535384e34f8a509c1b384436589d510fe1a7c34888e51aee383448f4d778d961b344ec86330bda1a7c11e8d769c231a6c34883e114d1383e365887f0d3e1a44706c59f1b95382e4d88017002a1fc2704c6d1074e192c3724e079376143c4e24e058bda18c42fd4dc9839e15ec2e549df8866277c1ee483f8aca15642af88a3138a33ac4dd417b82f60d140098009107e37241ee4e0386822082610c3171841380612089009bef10c419e838c99df37dc6778bf49bff0ff423f4a5f9bb6297a25ac04b096930765fa8c1d013937f619e826f08860e326fdc52b0a5e00e406084949bf31ab42a34065862e01941594df788fa11fc18881e69beb17d413686249be71b3c3744c5f8c62317a5d2c013174937c610e86ae974318c42f68ba09bdf126424f89ec9bdb0e440e5838c8ccf199c33d4607941e181a6f5c701088e1caa6f4c24111d9379e01782a89bcb0d0409c4de38e561ca40e785c89bc3144c6ef86ad06cd377e12382490925377625485309bb7011c02483909bb30aac01682b0974b0cfc5d24b77867e2dda6ebc273072136960638da49bab1ac469c4dd38d7e107c32c871a9ba31ac46af4bcb83ba2202566c3391599040e0818bca9b9f0ffc1b24dcd8dfa0cdc20083d8979709245e54dcb8a5e14ac07a848e9b930bd41634dc7886211f26e2c6cb0dc9370e21f8dc18cc61caa6dfc3fd08f91b9635886e49a4f1acc6934dbd89e6)) (q (ReplayFast.packedGroup 6 0x153e124854e9223046c69748f5892e18023b0c6bb0ec1235e4ef83d8912f38c41aa48358d7203e426c45ab8a26124a2a7c0fd06c114f635d8b9889e700bc03a44ef866a0e6c1b344ed846a0d5226cc33507360d9222bc6dd170111561f885aa87bf10041b2431f807a1d543a44299860e2da213fcc330c59092e0f18742844b09741b740c7865625e204cc6d51aa502464d689a50532089447a86b1012219d431c84ef1362092c3688a010131026e4078ad681331b444d48283122231b440a89f50f5a2dc46c28099081e10c44ad830707de119c232873303a2153c4d04099867a1bf426c809b01320f5c1ef840302fe031c009827d0729092e31c89a911ea24b422a824b128a0cac13f8911059b0fa4731427f91ea0c7c183895b080e0ebc23e424b850618e404d827f125a19144c489a90c5e1ac447a809904960c7c276830712b5092e36388f504720a0c488824b18da0c8c5db8e6307c20b347364455925a13bc31c89a901360264207845508ae13b448884f19c7231b2277c6cb1b7913b620386b10dfa0cdc38583dd033a25ca18fc92d172623d2048c6b111ea08e4141809b012213b4279867b06020c7c64f892d09de2edc4d444ef89de026c27986cd0c4636442fa827a896308f414942c98bda12bc57f8ad68533235c4d684b111ea089426c84ed09e6191c62686b114fe2f9c4ad8299053a281468f86a10d3626a41648945106a0f94488889706c512c647a8e731352089426c8c4d059225144cd895b096224b4278869b135a342441a891089e3256c4a2841106560f946de89b10de613c44888a21135913c636385ed09de13c41208d630f461ea43d78a4b0e6227ec42a83730a0a17ec30281150e46154429e899e896337dc4a2899b12b639cc4d4809b0132396c25889111b7a114c732838d0d4e20d2732c3a7135936f637c8dbc89631ae41cc833506ca2b341b18391006e12c272dc6d1135937de4a2899b12b60f9473989a90e0e1c1441a8911135a225e26c840b116e191c69c8a2117ce24b43678301133e2a3458e8896951b075c5d548358bda090441a8e650bf5266e27684f31bed12c606084b08593026437e8a8d1336244419b86b907ba0b245a083ab033a0d92164c6fd1336244419b83d70d720b244d6499b89da13cc4cd895b1bef39c453f499b8bda090437e88350bf620543d683ef1ac624b44cd86b1135920d612084ed09e618bc3188a7f135a26244ad86b11cb634e43cc8ce307de24b444b899f0646358c20e8834951b17b427784ed07c2100438389110482266c4968d630f5227ec2ff85fb1c0a125c31784c91311266e69c89ac8593026c04c8e5b1a721c3422a422589b2026c15a876f189a0b24163821f044a086c73788d70472266c6c889a9151a39ac40a878f1cea2f9c18089ad1bee2da44964e758136024427684f3063e19ea735c8d70136024463689ad0d6224441b18be7075e0c7a4cdc8d70dfa18bc73a89a9135a1ac472d86450d7e2624546870b1cda31b456b8e6b1222266c4ad87c91a5a38ca736c5ed0472203440a88170f1e39b44ad8df7125a09745b3860b00be12bc44b899f1cef0eec5324e6d8f1e1e7411c830716d20b4c49683ef0f922442546c3e107fa10044ad891118da2a347364e758c7226b2739c63d1b2139be7378e718c8e26b2737c4ed09e629fc4ad89ad0d622f9c69c8301125a39bc488824107de358c55ecabd05a539be2008e569cdb0c1c11a82d29cd731b456b89111b560cdc734c3af06c5399e11e8c6d1ccb27f43d24e63847a014c6364e618b3a005a72fc3ab0d722b32521c6b1148539761f783231685396e26284f309e21ca44d84e599bda37f404e4e578d6a0ecc5664e55936e038444f4e53955627e2728c95f1c9f15744ab4e4d94e22da21bbc9d1047a246a1b7c3770d060dba686c6db04ee004c686838d029604e2725c6db04ee34340a3838c98bb1b3462e4e498d8224526fbc6d1074637da723c80f18d9333e345867f06e1325635f85ed052e333c02d8c95191d391636883a916dd390e07088a29c830c8c49c4e3f8dfa38f635b8a549c770c8c5d14e398646382c5b64b0f81b6075c5874e378d6a0ecc68f4979884a25e271ac33706c938ce2cc8c7c9c63038c1934865886e21926bac5a31ae938be09b854c9c5b1c046e14cd38672334a715c48508fe0c745994e29968e0eec67f4e278e0605dc1ec4c018b3a31f25fcc045090a11fc17880ad17f1049628b8c0081bf275420e893480ab1ac45a840038006015406f812502810bd66f6838d04520bd42294e258c8a1ba2711c6b318d508be11d822f0e71388636986270c461a8c2fa8af51b0609ea70fc3a1071d38763c58d108f6f17b4361825d0c66182c40f87b70ea6210c70dc0a116d925ee31b897a9c33143c51b8b7f039a377400481369c2f08f42f683230d8e09741ba87b10f6a203c3a6877d1a7f34fc2fe4e1593f631b26fdc6331bf5382e3a9881499f71b0c67d4dfb8bda1b1c12e8b851926182a6f7c6e30dce191c1df48b382ee22ca6e5c4c50dc529b636b8a6c9a9f1a546a74d198022346260cc6d718311bde32786f682f7003c0bd4dbb8a1e29426d3c0490096189a6c8c4ef09e6189a69fc6351a7d35e631e8d7899970fc46654487890e37ba6b2c3b9185d356e0208d5a9aa31b1c6b24cfd8d8633f262ac4e918a9) (ReplayFast.packedGroup 6 0x2322717ce5b1bde38bc28780031b9618bc6bc841f027e19fc34186bd1cda39c411e834d0f5227ec2fe84970a622dfc32284b69cdb1af471786f91a6e39b2738c9d10d8e24d2717ce71074636f66de8e2e9ce3257c36289649cdf1bfc6584e19932615744e14def88b204fc1a48e19074e37ba735c9290d922632730ce3f11a618c44704e3f8c6e18cc4c94e199af2000c22c813f06920efc37c86bd1b96398469b89831c3212dc395872906fa11345268e3f0b3e16dc38586730bd213740fc89f29cc3000c6bc8459027e0d241df86f90d7a174472d8e611cd639b625b8e19149a0df43954e6b800639963228dca9cc31be435e8d371c321cac394844f0b9216642888cf29cb7000c31c8dca9cb316ec2a34e3f93961b144df4e3993821b144e84e318a2232c26dec6c71b7938be49b86c9138537be35e8dee9c570f6c32f837b0c4d38663348dca9b231b1c3648d909bef24cc49b80991b7b1b144984d919b96190432584b7138636262878e190a99361e5f98c11118935666ac85469af3000c6c38d7911c9361e1d3893b0d8e1b244ec89c70c82338a6bcc0031206107c3418a2d0f5227ec33f8dcb0c5e32144ea4d538c821b8a697c56316a2265a048c0911cc133e60488e5897f302445fc4ad181222b42677c0911c552d660488b58872702441c94caf81223622170c09105c132960488d86983b024460e4c33812233ba3f9c0910fe52c660488b1894db02445364bed81222fb2604c0911af1079e04881e68adb02442b64b3b81222cea56ec09115b92fd60488cae801b02440064015812200523c9c0910f25005e048801697d702445fa48238122208a5e8c09117d52b560488ad4966702445994bc581223022090c091024114d60488534970f02445e849dd81222772518c091146128a60488a28902302444084837812220da04ec091013907e604881f8883f107c1dc8b870df20f843858bc517cf23b41fa88b10b3a31025e2c3e10e160fbc1f888a9173316743b74b9392461b1c4b24b87883e0ee40018bc496f707242a5441f81220f8400183490d7a107c535870b16f636141f483eb115216746c34b7b87c2000c09f8349083e0efc535870b170e10dc04886bd0aee005c5bd4b8780060f84481893b07ea1b1c36488c313b2271c71f8b95137a158c4cb4b7b802a003426e849301221af4396857718fa00343648491100a171c717441f80061af41d1841f16f52e063858a430b2a22da5bdc3e112d21be43858c410aee1674223878d91620fac6c2441f87c2000c35e83ef07c6361437e89030e16111c2bb876e86ef15944ca40038f1a000c47186c312721afc4eb86c1138a0ddc20f89950d6e2c6e2b189ba883f190c2598b2a86ef1e3435f89d70d82271435e8377083e0ddc3c68c3e95ff100c71f43778f1a1af438686bf0d861b044dd83770976381c5004af18a5600e42974ab5819a036c55188c0940333cc4d2c59918351fb63588ce28f1b1b0c3c686bf19411fae35886e68f1b1afc00189831baa23823abc5610ac6263a05ac0af016a0ac230ec4b3146e15cc60d44218afa1aba001c00313a60d2402886c10842147470386c30d7e1c3435e83770c3a167c38cc5651399187631b86b709f319fc341852b09f214ba1bbc51d138a275c4ca8377136113e6066849715e1000e21080030d821b0c35f8983126e25941d18c2f1385108621080030d7e311c35f86c30d82108427c86b118d624da27cc4f90c3a24a42b1892e8c3b1ac431c8c9e89f31ac431f8b95193e24c2210c9bb03be273436089c50d7e10844eb41df8ac226ea001c1df0d7e000c4c189d10d7e1b044c184f90d62270c671862f0cfe1a0c11e89ff06a113e606680e1135913964d985631319137e5c385fc8007077c001845905061b0436186bf0e1a04fc1a486bd139a275c4e283c71272137c4dd8e071b761adc295837709ca003c1a0813315ce2244526838f04f218742de8a4508a5139601c86b710420cfc2fa86af0df6306a26fc6c1138a1afc4eb8003139a108635e841f8ac626541bbc4b3167a306a0efc1df0b2a167c35f8c1b0d7a0ddc358898316a2264a1bbc9830ac626e2145c6830f1a0a5a0efc0030d7e272c4c189cc80071b0436186bf0e1a1af42e885650ac226c40018081930626e2001c5610aca174436086c30d7e1c341bb858500061664040850f0b4a22ea040c5a51401000e0f087330d06036c1f88b430e32000c1a7841f046a08ec3d589e90eda1d3c40487cf0332176c23781df09be13941458cf9007e0502001c68301b60fc45a18719084215940f087330d821b0c1a889a50f560c1c186876d0e9e20240cc85db09be13e43f687eb0ece1d5c0018080940326a445f88bb116a12cc63d43778d7a1c3435f86c30d8217442b2856113620ddc35e870d0d7e1b0c36085d10aca15844d8850f13bf260c4e143778d661afc295852f092e03344c183490cfe1a0c1bb8ab513a126c64eb89c51272381c4dd899516021adc2598989008e28dc63d857d0ae61abc295852f007233a24d6c9c31ac226e24d4c92f0b4a22b24d2c683194a11ba4d0c9bb0b4a23024cfc5a50b3222da4adc41712b5266e19e8390931317d435484b3160228dc63d80470ae6353a4bcc3e107e20f8c4608e3f1b0925ce32389d692b70f8c2344945874e2c6a41ac40b106924b636e833d16f5)))) (q (q (q (ReplayFast.packedGroup 6 0x26545e98ecb8abe26ea5e9c6b7134a33cc292c51118350e0e35e887b0006228c74782731d9204b47638129138a0e943218073056202d405884d302be3b1432186f904e61adc74f8383094e14945e988209d930e9443d839107163ab45ea4ec784e60e9475d809d0d56199432d4e9f96ee0e3441086ad1a66129c2984d498b4a3522557cb1512ce2abc4718b1f13ae1a0c73189d2955f2c545578d170df23a0635e8e9e955f2c544b38d170692238c02889d30cfe1a0c35e8aaf139a2c7c1a687a913f63a02557c6f90692238c02889d3138a3a3c00188a30d061af42e8865f1ae62c7c6b48729069a17243d489fb155e3b162a989ba955f1be433f8e8913e617fc07d8aae9d8709dc3144b159a2e374458a4ec1848222126e8c3a71ba13aee6ed8bd102412c5600186bd1d622c5475d4ebf811e082258ac0030d061af475c888311422c54731889e9d7b1af43f54ebb911a3ae61d487ea810f19fc34180869d6f3adc2a9855f13193ade4d98559131508460ea82109d6b01bc04e4d179a2e3ad44ed86c312713ad67588bcd979a1afc36189369d6725a436189229d6318e435886bd0dc52f265e486c30d8224c274ec8a50d86222268bc0030d7a3a7468b89db10f6228c35f86c1074a275c4e2827302620e445ea863d1d5f019c1d2827307160e447508d3310460552756c0671b3a056c41180370551345e58e8d169d57190432584b69a2f000c68b8e969d5319fc7554e9d9d3a276c36086bf13ae259c471800311460d243418b1f13a601441a687a913f63aa2755c63718d13aa64e2867f1d52265431b85fd092e126c4dd86b7134a25fa754c13116023a9e28a8c1a9c8b161c4804df382621acc7228df29d4b18e45744ea392d21b044af4e9d8d7a1ac437380030752260c74b4e458a1e33ac4a0861709f239126bccd790d7e1b044e14e97914a1afc4504a1797aa1f84410441f8b76285a145c5931751000e20f8e9713ae1b1c49c887b0516000c4ed8e8f0b7604fc1a486f91d0e2acc4dd8bd10ac6265427e8e828cb718b432d86249d3718f432f86268f1b1e341f883e3115d39fe1f788fe927f0f8c49f4e7b92ba0f8c4a3428b851639fa619c40918650d3e2ce8c1a85170a2c1a78e7b083e275c3638939087a3a3c35e86f91d393a3e4e286c513ad0a2e74d834f1cf60d2435e828b0df21adc32f8d730e5210dc2e08ca485171af41458e7b1d1e0d3a750c6ab04e618a46ec84f89d3f197c6ca87289d3b36543964e9b869e39ec145841f0d7a271436489391d1f09cc21e839f071a1a9c7474e99849e0ab255ac447067a0e52557c49716ad0dde2e3854a869f107c4e68e7b0df23a5c4eb86c5138a259c58f86bd10f61b1c49c8e7306ee0a2c20f867f0d06192403884ff13a62ad4269834f092e24043d48241155d3a5e73d841f0df221ec14586bd0c7a197c6b98d690e522b7460d85c1138a1b2449c8273089a189c3f984b49b2b170460d44f986823652145c41f11c613e41458e7b083e04fc1a486f91d2e27147438ab3137610f42b18939132a1b1c4eb84b301313a5e37c841f0d8a1b244eb8e8f12713a560068015002e20126bac4091ae93a4e00a800d002e0062748c4dd002a005c2474e8f8cbe2bd2746c015002e00344004e8b887a35ca27cc41f139a158420f89cd1d160ddc20f89bb09f20a2a2b6c4b30cbe18ec71044f98d7a143c73c8003083e276c1a486b713a601442b689d70c66269427c4e8b883e2714001841f13b60a2c3648939087a1b146b989d69d131adc4d2870a967f197c59f4b23867a2c8a743c6b70df216ec287859f1b762afc578870b0bc603040d0810a9d0b09dc52f4e838bc225e62ca8c1a85171a0c1a4841f11c6014414589671cf6274c4bc89bb01c20d443d489fb0cfe1af4740c5fb0df218cc4eb865f0e5216dc60d49798cfe1a0c35b859f12f20d343d489fb0bfe125c5988c1a85170a2c73fc41f1cfb077c4e64e03894e14b2688c7011a21369e00b87e69a230cf43574bd5867e380a145c41f0516238a465c3e311950a2e5ea841f12ce265402f89d30c6e25e4145890097ab107c4718e7b1a22107c1a4868312ce273455a89d300a20d443d489fb17aa31b44eb4bd58966369c31d8bd49a231be420f83490d06259c4e689c503c21b1436489d71a2224e26d3c1e10df2107c1a486831a2301446b9865f0c7625e4207844d1b4e0d343f989e90602344273dc00313b6107e358841e9cdb39b44704e79808e012c2a64e7397a21cb439585c71cd7198c04e441f8d7a107c3734e5b808e01241c54de58cd22bd230ac72d0c2a0e2c1c681cd1bc929565358a549bef158c4da4d918e1619a43b785730e5135e64ec86c5138d107e6c8841f074e35e409f8e5b1ce639ac32084b70ac637dc73ac6c7132539ae20f83a71ce6364467185631cd539ce35e864b0dc5396e2b08d919b22107c1d38c37125e1b244d986bd1af21be432f87290b821cfa71cc24111ed38be7318990851708d4183828a9bdf197c3124c37925e1b1c4dc441f8006372c6c8841f11b2158c32288d2883f000c6e586391af2107c3418e2f186e1ea44fd86f90c5e19fc35e8def0cd21ca46c385c10bf63132717cd91083e1a0c4db8e63137137be33f8e39047a17ea6c8c003027e1af46f78e2f074e0ee46c889229c5f37bc72d8e2f119a23841d18e6d8d8e) (ReplayFast.packedGroup 6 0x48277ec6d114413bee3238ef995ba0ac277bc6d11deb0e94779c6b114093afe0e08ebf08a53bc6123824900313bbe56e82a89ddb091c12488049dd709242554ee980ce03dc772815503ca0272773c63113a520e624988389dcb01b40f88154987b01cc3248add10d62cbc61e82b28e2b1a1438a86089dc70c1c47b4d1b9a361e9263cc33d133631e41c74ee1860e119c3e587cd149627940508a2c9dab1bf419e8ed51dbb1bf476e8a9085e7110c1c582f307ad3ad60228eb48123100c0488edd82ee005a3c6c1dd196e11a43c689069d633ac476e8edf91ce0fcc4554edd9dae3b6e1f888a89db316740d44ed787de0c1c2334ed5872a0f5c179827c9da71b6c1398ced025204c419a839b1bda0e346ed86b909b20d9c20082470492114c763c49505fa196a761c30711f53af6183846e9d63119c234830703ba22a23c8c0f710150b0e3c882c29d5f08f44b14ea9861a323a44bc1d303b61d22117c22f112e0d323a5c3f10e95368647c8c5711d508ee0bb876e84231e945d9846704760842596c6db1b4124fe49f880a955b2cb41f18aac9197232c46343df8d720f7a53bc3e10e66254420089011b0a0c1c53b8c569d4f03b407e882084cf08541334e8f95561e926dec3a90db636f240dccb71036315a745c5a5067a1bf400e85cd183614444594e8581ce3a064808c91860e324273ac9011b0a39c611a8e708423035c1084e718f4a2aac2c34e6d8db609e42218394812302440d44e4987e20d526c1c247049220825bdc3410a2e04cc5bd80ca9aeb0e6413983350bea091c17a4aaf959a0d945578362994f17d47614c89805a00ec2664aa3820e2a8a603c0131d092fe64cb86c113192f9631c8a14972b03d4084848c966b329c4ed4b258006392448f49ff93fe1cb2562c24111f528de0988ceb12821242341ce3316251a0600680170d0119fe2e08e92858307c40ab40658c7a3abc58c84f9072100961d282730715000e00186bd004a0b0443d88a300ca3a3c4eb86bf0d8e276c49c843d074204c41c7838b0d4e0cfc39682fb04fa171c5ae809c8ccb13fc60343938b8e1cba1c1c12d15890446139839280cb1af41a480250582000c451867f10f61be46c18615164a24e43648b35146e14744e28665139a2e542208b33191204ac34188e315a20e0c2428409022200dc032864317d91a0e01282c110f6000c451867f0df2360c30a89d3164a1af449c86c9138a19944e68b35069228dc5ca8b3319121a0c0288be5069a0d441f080cd17f2057a5f2c2830d9227143d489fb17c9322600182c1114605740378bed8abe265251bc9c5146e26ea59ac3490582009400188a30cfe116454b88e300a22c9449c86c9138a274c59a89bb17da009433f8b95086e361416080031146116454b88e3102a1eb45b8890097db238c5f2cea90ada26525cacd730cfd2cd6160867f164a24e436489c50d7a28de35b8a36964b0094745867e955f00dc41049ff8b8e027233fc2c113b624044e982410d7a009400182c111461b0c49c83a10d8227145928d8507d204c4557887b0cfe1a0c4ff815d02b22fac03680cd00de238c1a989950f5218dc6444aaf90f607f45f589ff874221ec1c7838b17aa09e46ce861583fa07ac04e461387761b9c34c8201162230ac6ed8bec85830094309800305822abc1d18ebc85830b04309c3bb1d790b0675e8003074622241dc8c1511060b0444f8be50e1a1ac45ca88931616184c44c8ea9102a1eb45c28d8d0abe22046ba889c8c27000c44f83b91106224c31b86f90d620e8c4448c150cfe1af46c48b350c26220415f843702260fac4ff8a248583000c5f286bd05820e8c21e86e50df2185415f4be580062f9435e8dbd8c721b9268bc15f0a6200bc6ee4b2582622c9261bc9cf0d8226fa5f2c3bb07463a72332c5bb10f6287c3328a3112f230a2043c6ff0b821ca2012cd170df2021c01289390d9227143638e8113ad2e4e1a788c0946f143c4d28cf30966365451b4087804a000c35e80871d622abc58ac3bd0fd52abe44486c711411a0600a8826870705640af812f00da02721bbc1f101390b0644486c91135021e0128d1705820ddc340898307062abc25b8e6d0d7a1ac43f58b0b0c5e39c411e8087092e126c61b850f149a051c2984aaf9cea24a21c1c02513060e0a170c00d05c11a0668b867d8c8a2c2a1c1cd1717261af41f086f907de1ac46c88b0a86ef36f41bb84b51aa90dde6de863f16150b061a483bf1d790afe37c872a804b345c00186bd162a228c4b38aaf070604c40128ec8857b03dc0758820804b09bc00188a3070604c41d2887b0d7a0af4036815d004a07fc4e640258d7a21ec00188a3070609bc15e8be5004a12dc7538b82857b04c41d28ebb013a1ab41bb40258006228c1d28383026201cc0ae86bd164636141f180b1004a08ac6c040258006228c1d2813100e605740f888c10162027c0e8815b019a09ac43c898113561a0433e86830d7a0d4c3d187ab0f721d3c3fa8ec71042285c05c80ef081e26ec1e783cd0b1a05a40b185230332138401282bf0e720af41608a609d8f01cc01b8d8097cb04c41d2887b0d7a09cc1c8838b17aa113c0338bd287070e0c4e686bd0006228c74783a510f62f940968ec697cb3a3c1d2887b0d7a2f94763cec71da301b45e94ecf92023b3612089d297a72b744f043838706)) (q (ReplayFast.packedGroup 6 0x1b6c68d806504e61ccc48e8ec9138a23043a581290b5a07747628559132a01cc3218e9f14fa0ac4207822b0602208c235815f0f961f340668a4b13ca02841a943899bda2f4a179c051003a0e9436d8d1b00ca09cc0c182f31d92271409685531376268407d8bad1d16249c356865b1a520e32179c3a50db6346c03282730d2a1a6432d8ded071a0bf4768809c80cb09cc36d83a50262019200ec051003a1a6434886970d6e3c341d28ddb0262084458c854b071e0e4425b81cf04de01cc04e815d016602c463c401d80a20e944cd869f0dba12e400e887b138a3b1441f8995071204a4096807305e50e2603983a5155225040ae882115c607045bd820885e7192456e8b07142d00764cd86dd0d3e01445d689d306ee24744eb89c5137617b42838cb510f601cc34d86a1074a100c00e82f307123be21bbc6dd1d6d0bce34d86a1003a057417983769337247402883a51ad601cc61e899b1e1a12e468d8733138a23040ee83f11b0204a40968e6d1b0a105c62b884513ea11ac1808649146d39b668d8dfd013a2dee3248b7a9b0301cc1d28af902b62aa4691c0ff104128de77f8a17965e2bca4cdc051074a30f40988d6b00e605744cd826f15f2084468d8a371d7e0e3c50b86ad006e152c5ad8d80946f0e94039813115f228dc0ae833d125a14d441180b318f3192415984d3006e12aa4cdc99b1d7e0e2a61ec0511ad601cc4e983a51a3631e46918c3d01f616946a4852f12da129c35685111c97005c2464c3d923a0e940398c7913ae27144dd85ed0a0e30f465acd850de60c9465a8c56987b0e9419e8dfd0dfa100c00e809d03e230f2722c649158537264ca89c51adf15544dd4a378262143c5548a369ad712dc41f89949a470e94098821116322be407b84909a37011c0248093012a396c4cd845298f304a4075815a814f0c9468d4083814e020a627c4690f961f3452589e501420d325bdc4ff09a101460288b2d8da23ae258cc1311631014602889cc94ef0e6c19a86db02621e3458c8b2d140303b441ac0fd09210146028896680c71444620405180a2275c4718063066a0e6c48389c51402040441a4a019e1a241e1cd833502621e345968ea6860b160428d406380a2275c4718063060a241c460429193ea1eb414849078a3a1adc48389c51c0e35ac50049078b5a1ccc48e83f103ba3c0c3e689e510f226044d5822f120211be3cb83f1060e08d47708c4f191d0c1628e8183060a39146c24305954a3a2a031c8e3123a01444eb8733060a230403180cd01ee03ac5ea88211c96103c480832987de08d45868ed6860b26ec48e87331d09018e471891d0e6639d4471891d0e660cf437e8063138a16b448083ef1dc2103c78442c1920e315c48a40919b920f62031c403067a1bf400e86dd02622dec1608b871cda012c04e81f102ae018c048849080a301444e6429187e20a44117c22f065235ba148c305112e11a4754846e80a301444b342118dba04c458c878d02b63c5425b405184221ccc028829111c6361420b8a7701f603fc4608d231036271253bc60318f227147408335106b1aec1b2883514ee07744604e818c0614747894d238dba04c42878f051a460e3a681c58711f131e676e86990f190a4602887330522040407d88e31d022472148c211067a1e3447180510e660f7c7458f11123901464dd8bc318f208446c284171376238c39986dd0262014419a883519da0e3c46082531d7e24044f581dd02ba0c1c026846b0f9e274c3c5863304720a42028c05111c531e610886031e1a0cf436e81311632376c63c899b071e12dc009800b04ea0864222809d1d6a340c6d6c6b91b593c5603484f89e1b26ec5e1c55313891e3636e813102b6056405585348423259c108839b0e66238c4dd8f0d1b0a1bcc20b8f15028e03ec460878d0f96292c62b871d138a381c2d48bc30a953c561cd86031e27361420b89bb0e661adc72281830f1a1f2c5258c57138a3b760988edc9c8b26ec39988c1154a271462b884513ea3912786c21113760e6c48e88e30e663c3407d8e81918207741f8891d019a3a02786cf0d02623c4a786c21113763c347894bdb8bda18cc5ed4f13842226ec1cd891d11c61ccc7458f119182077478187cd101e2474787cc6d13a53a2e2018e8a9e1b180c35b8edd8dba293428784b70a9614bc29885730986172c0e181569dab1bf435b86ae9b37267c45c42c188060cf437e801d0dba366c5c38ed500960b02108c9670736238c10880511b0908461cd891d11c61ccc10880cd1dba23040ee83f11d013b7619e8733019a03dc075882112020fbc11a835513d21f3c76b840f1db908464b3839b0e66238c48e821111823a160ee83f11d0908461cd88e30aa6271409880511b0a08447864051923a21e44c089ab0e661bcc20b80509e1b1b743018ed588063b52108c553138a04c42af89950736247443d8879130226ac399840f05823614379805184222114028421187c60c944fa87ad0f86084423440518de62474399871d0ba60142160c4450886027475a82c09e171bf4784ca9102ee306a783c68f0f793c1635684f917053c0e4808ebd87de3af2028c0511d1f3a3c4ad4d9b82621b7425b8b83170e15243568097011a07946e48157072a366c03b4f018c922b745974ef98c923be277fc12d00e60e9456e82b105660e1c1c28c8909fe) (ReplayFast.packedGroup 6 0x23820e3c1c70496006a142c5070a16048a125c8d904961b3c6cb424b8d621b8c322855f11a507266c38c4e838f006c0e481c704960a143ea8912850b1ccc20e8cb50f9a27941f88a25136d092e39981dd083a075412586b1050a1f561da8c8715d21b3c3228eb6850b16b448a86cf0509092e20e8733049632d43e589410101092e12586b1083a1ccc4c187d50d9e210c4a085531385210e39987cb19f2154c47c47d5990e0a1637186450fa9092e20e81dd0e660c8c1f88ccb189e0a145de41c78392006c00e824b125d05fe0e3817e8497007412588431209282e10d881c9087321c36788358aa624c2125c1dd0e660fc40738c9111d107260e488b90496006c41a88ab0f6e154c45d4835883a1ccc1918ae311511f562af890c8e3f1ad4373463f8de6031c51d871c8393092c20e87330036072431f81130de61f54422871d18ae16a44d986cf106a244c02a898313721c7c4db48358d9e1ac407c83b508161c5450b8a0b17c51f56195841d0ea62db4040463f8392006c358851f88061bf4385859d0e7d072600d86b104961ccc31f85a90b5a147c0e481130faa24541da840b1a161c523eac32b0d62107436787d50f5e1f2c2c38d1311cd1f5636786b117c62db43ec876381f22c2238ac0f9076a0d920e4c51f0036100c37e81c88a3f18fc125801b0e6610741918ae311fa2b7c11e832304ba303c31985ed0f621ed44f2880f0efa2e1438a851f0ec51f1e4c184b68e3f0c8c2d4860304ba303c25b87b10f6a151c3be85050c6617b438a87628c7f006c358824b083a1ccc38f811306561bcc38e884513ea1d4c2c3802316da045463c87d50fb203e41da87c706c203c41b2815b03e20ce401680770d42200431f8a4e8fb3260c48d47d58816239a3e3c0f9076a056238fc24b0036100c37e871f039307243ddc6b10e161674624471f80361ccc20e8a7d0dfa100c3588b990e15092e00d801d115a092c00e85ad12621edc38f89048f6f1ac43678d128e3f1ccc23681131ce223a2376c6b501f2102c1b286a707ed16be3228a4e849700742d7824a839303e41da86b5039116be493846d88061bf41fbc6b114ed092e39986b103c6241407c83b508160d9419b81130de61f5447441e38e6630f20e4c3371b9d006e00d896681230974616401b91c626ec2a989d31802006c0ee8d7f083a078c4dd8879130204fc4e2855f132a092c3e587af012216a42d787c70392275a048ca4b0f5e250438e80a113ae1bb437983731b0a045420080908497107468a41e3937624740eac3f101ce05367298468803723044dd8bc311c600746bf89bb1b02102c07c813f0d72006c2d4814d0db2157c4ca84b3148905362d785a913a626ec43c8981083a275c12e86330bda07243d887b5101e1df430584ad029a17ea0e4c5ed0c66097429b8b6d044a0cbc08a81230a921d942568ce70c16283c4cd414d845635d200dc9d30d7210744dd840b10f226044d5853701f2300412589d70abe2654259801b0f66210c38e86ed0de6361419b809107be0da40a6863b158600ec267401b80363614063802304a6045431d871e803712cc4e9841d1376102c4c089ab01f2300437e833701220f7c4808115029a0c1c1b981c906de1a2c1978845108227d4407846d03aa078c6ad801b133618bc561424b8d720d2420e825d0c6617b44a087b70f96203456b84890fb21f7c3dd899b19ce2db43da87b30efa210c304871d0cb21bcc125883508d20c1c1fb499b847e266a3eac7d516e91f1e52587af0f8d2f8e19086ad17c60dca3e3c4b30f8e377e08a81c89b03238c6bf841d18022c6448e427f9c8e1ec20e4c6d906de0dcc129868701421c6c2d4865504fd02463e38b0103921ab40484d7f803a24e2522cd6b0a8e0da4354863b148935d61b48d6b8d4237e26a8c5991d2534a612e8ba09a2b240467cc30707e6119a672cb8512c532e61da8c38996b0774771846c8497075412548f591ea2d5a63cc3e31a8130f653e88e898730cdc1ef4a178d72102c1b28337142e251a600c73312cd2c66191890115c70fbc61c8ed6955305dc76c4a458c52188c10c8ce4865b0cdc5224021902e1ebc20e825d16da25041128d51065a0cbc0dd865902461d943b480210e6d29f61f78ee094ef30043854a3786e20dcc08e8d5a942f2dd447b499b894a17f24a0c7af1496386a493c41d082e2482010c75d061a008241ac25d08da34543e783210f1632e41b4474b9bba00ec298438998ce276a00ecb2d0039084632284d080a309041aa401d93b6014400e8efd003a0cd402883a504220114033806d0b560e2436d8a7704e604846768ded19f204a404e8d751d8d16ae0398067008a040435d8367048e16ac6ee438980a208443a586dd07111d2e02883a5042201cc25b8b19071327340398eb68423007419a8051074a196c1bb82110db609cc68d838886ef040435d815b06ce2efc02382471bbe123c298421180a20e9400e833506ee084434886dd09722efc722421186ee01441d2801d0cb6346c10884b9066a0e9432482f3158609241594211874a04c41088b1915f220d21bbc74b06ee27323a5c9cd00a20e9425b8b191d6d196e076812902b50bce1d28add063604b429a8d7e803b014477b801d1399019655480ff092100764b38051074a007436d8d1b00ca0bcc35b8f0c85e70bcc028801d074a))) (q (q (ReplayFast.packedGroup 6 0x1ec4b340838d76378203dc01b163a159c052810100360ec461c8083003a01ec1078939083a1ccc0a480731506057c08a81d108d21f2c3d78a4b06e6008c60541498ace0294080801b076230e4041801d127210740d988c1138a206c6c240838762040435b850f154a14c429785990ba6175c04183770d420ce46b5854b1cf2123c0a48249105e075415484b70c2e0aca1bbc3b10b560dda041c00f0105175e0e185ca8ba70ec4080815f02b2011403385ab0256296a2b3c07b1239083e35b83e1041e04041d883650d5a0cdc5d689ea841f3b7c35b8bad0a2231220d9c5a501f61adc1d8840b06c20d9412484a90a6501ee00d8b1d00f5069e0d986b70a1e1b3c6a38d01149a07342e58599032b33c44bf407b8e6602946bf841d163e069c4d5898110f227142d685d303ba206c22a8bbd0f961f343d78a4b0eea279467d8da90696047408f86ef0de20b9c62789f9041e038c39b87390eb21dc43f1816f0b1e01ec0ca41a7963e35fc20e80a50e6604fc552898110f221ec46081dd08aa2ef43e587cd0f5e279467d81150a1e14dc35b851d1ac627e410780cd01a6038c29787370b321d943fd81230ace06bc25d81a68ba7147446089a101f6293a2b7c51118f913de0ad81151a5507560af8d7b016208220e3c1dd03a9029600d8b1d014906ce75586ea81d3019c0ad40a59376259c0e380e9083a300400d813f0a420f8420584011356260443c88c11b0a24040ee86f30656206c65b87cb0fa21ebc3dc8a4b0366008c6c582691956059415b82b90576048c3b287690f8a1cdc3ae807f09ee000418580a48a430ec435c846e81d324745e181c71802107429b890107de03a429085d7029905b61f186f3064610743d787b9149633ec1e78cab0e3a02f42b7816c81d321e44c089ab083a0fbc2e980d78f461f2c4fc8d0501ae03a22e9c3ef10f226044d5841d027e1ebc5258cfb13a609046b187ab13d21fd43e7846708d2341431f830b0606174c06b850b0e3a148c250894c8c7f119c682830b06063094091454f959a2aec2a788128bb733841b3446f959a3a9c1b083650676360a236c6b907622522118c7a5107a315a074c3ef0f461f2c4fc8d6308ce03a4118830b06061cea160c4031551071e6bf8b1d0035020e1d880ed0a2e04ac0ad80731121018e0ee83f308d1006e041801b038e245c35d810100c60ed464381e395d21a8434f81e2838f007400d893312c2237420e806313060b044e5408380c6006c4da896111ba0074499841d010626fc4c189cb0582245c1da81c685830c8c60787b113ca23ec0e4c3ef1459071e2aa8b47131d020e03186b1003626d44b088dd003a24cc20e86cf190e1b8c48b862f0c8a260c4e4823d131e272c24d8c0f0bda1ec440785fc80c7273400dc01b038e020c03181c912121acc08083b5190e2ba435081e38c8a1d2c1b341c9838e260c041801d1246006c0e381c900c60b04191895f119a259412e846d019a258c5c28dfb0f461ebc0f1853f06e911b604188cd003a248c4b2825d0036071c0e4806305820c8c4af86b30a62125c4b1823d0c6617b42fe880d0f5e205c0f183750a7e3182160c8cd1246260c3598965181e1ec44f2880f0582033467242c18a62258c24b8bda83c718cc2f688170e621c5c04840638106018c00d41c98036071c3598083119a0074491850f0f6e242436786e30c5e191431c8957096e25944b18ae11c2d071e0418966834f172c4484083803a0724464841d0036071c35982c111b6020c46381e30226206c4538bad0d5a1d8a041c5ad1192107442788cf11aa1ccc04188a703ba0fc422a8bbd0f961f343e987af149627944048cfb0f4e0d2c08e811f0dde1bc41738d6313f2083c013873912de1f8c2c784f70bb5020e46483230692107439980fb1a92169457f811311961bcc62b884513ea1d4c3e1895b19f60f3c0e8811502c2055c0d3802f01050b0655287b7114e2c2446341c98d06071c00d801d039211b4089892708de0b04399863f13be315c40d8845115227d42c342c182261acc3998bad0d5a1d8c160884513ea331231fc32b0e6609745b6863f0f5e16b43e58d0288df24c4482881b076a1bb4456446d8e66078c48a89050b5a10742368eb10f9625043ec446d83c61bf420187ba83c7040465c41c98d06071c00d81e30392044c1f18323083a1ccc5718d41108a36820e4caff039105fe1eb817f07b907261918733083a2b8c45488f903ba0fc42d681c883c71a0c0e3801d03c6249c23688ad126216b439981dd07e22b7c3e689e51256249442c822f08de23a256fcebd11d1078e49885ad03c51a0e0e387b70d05296e19c848e8d07006c55281c70d9e143c399801d0d06241420e8eb10f961f643d7894117be0892341c01d0036071c3418aa515be296c584c41d0d9e143c359873303ba0fc423487cb0f9a1ebc4f28cfb13f20454066854d0a96358429885730b9602340e18157005e130c03b4adf883a1ccc60787af0f963ac2341caa5115a0fc428786b3126a328411e85ed0c661a0a0e3c1c7003629f448e481b8e66206a53ec10114ef2694527c6b70a4a14ba522c5b309ae20ac27b8742947714bc288876e942f2c042598dde941f269429741c791c61ccc6bf841d1631006e0e3895d0036154c4af401b838e257400d88438d9e1ac437187d58c8a157c4ab424b9306) (ReplayFast.packedGroup 6 0x84e11d82130d62147437b8b9084272bf45ed89910426044c4c18e671325084e5ed823b04261ac45cc88b503ae23c45ed823b04262bf44c8823d0de22d8c3d4874d01c20c1c2d38c910e26260c11e886312d6261c07089931cc2155c64a4bdb8ac6084a57ec213027e08ec358851d0ac624345e08113082e2bf41f288f095fb1474358813f1782044c5ed8afd116a290c37d8be295fb1ac4478813f1782044c57e8bdf12512f8e00a800d1b4d2bf60eb883315f92f7e35886d1073a0cd430487c914ca1f4e3e98c8297b71ac420588b511e2075c18384650f961ebc53d892906562db457e4bc18dfa100419b8b990e16165400a800d002e093408683689767103c49386fd1b9a1c2c2bc8c7c975b2e6476f421384761ac410986f1175a281c4c18bb3125226444c9841d177b303c4688a2497671bc45de89d1126e18dc24d8bb314492ef63788bbd083a303c3d889e51b0e358a5dec6350de21ac449a823d093617b42fe88150f5a0d543d280e702262e644564bad8426224c11d851d113e305431b849b175a2ece3d489fb1ad92eb637886b106aa1e946c68bad0225084e10989831766246c4c98c870aaa29d25d9cbb3177a264469688f0977b2ef43588919076a29942aa89c0977b18d424d8b810d62239c1da8a650aaa23e25d9c6b1140e241449483b514ca155449842138d622214449889f0c6e126c1098889130a2e062f683070472137c5b446f187c61bc435883e107e22e025d6c8811733168c0684b9189f619145a6c4c9163336642684a078da22df24a0c6f719fd15062ae891484271b4453d8b7d110d015e1e6821304c9008620e87cb0f9e1ebc40b89410f1608946308541004100a603e824300ae00a46464a0180560aa24aac64915ba0b6c13782aa85b7192456e82db0139233e2da8c1a8b7b09cc31e86db10f634cc5ea83911bda05145e944cb80e622440ad813109710bce1798ace85eb0bd4769446f866a1ae44a482f506ce1b6c43d8a01132a18ec27d8a4f08de19841c682f10cf511be13c827714620934016815e85eb1b6c753835f04ee17d417a42ff8d7225241af8ea7066a13ec741870d0ee20bfc36e81310b7a33b4467838e85ff1ae419a836301fa13ec25c87091526053c25584ca85970b2c17f42ed8c7a1ae4237840101da3a9c1ad8a0704da08a4176895496132f046984ae380e619244488cf709723bac3248073055e0acc1778add146204be097815c95bf01b40af4aa9881a1c2a541cee713ad296e43d86dd02622e0c7648af90a2e124c1378a311b391e46075879085eb0cd417a4a4f946205640af812d1d69281e34a86a30bea2efc24642f58ee20bd23d3c7a713ae280648389eb8aaa2712492c3350dba04c43c6892515f22802235c3f303b611aa4efc6b90de636144b7c401129325e46544925866a1b74098878d1706346c57c80fd01da124a235c30b08d5233e13a84529123192454d4869866a21ec4ca80730c9213ec32d84d11b0612e415982f38dba0bca42ccea70dfa086c1eb484f9b06238a3ffc8a704921ffa41ec5ed0c66321241dc6db17211fee015803919ed1e9e36887ea848f231412382490fd11dc619b8dac84771c3422c851d04751a0e28b81330a9508ee00d86830ee21e9c3fd86b90475202601b8a0702191fee3d389cc8feb37b477747d18c12030c3e843f799160fda3e9c037043209321fbc3f711591f46368839d0f92346c01b821b09191eee19a839906c91ede183897a8f4f158434147718d0600142b089168e77330c3dd46ef9d4a2282341c01b000a221c35c86ef0d051bc637e81128ddf22746d8855f1606224a2ebc40b12ee175a341c01b11450f7e35c840f083a105c44481130da20cd41ce8a47071a10041ef83630182086401b88268c130cd41ce836485c70b94304424581a222c2002c00512ba006c446856112c108ce66483e10d622f9c38540d18dfa2d3203dc50b0e61001603d801b003a22644da81e10e661a0c0898e7b0de6105c192895b0f961f343dc8a4b13ca09a438d82e30ca225c443489b717661e94119824501a209040024683936a1ac428f88b907e2036c39981e1136e23dc1208c9106aa23644f48d390f9e24bc20e8a228c2f126c2ff45a7860e08d45868464803b006c00e807b06532274358823b8ac6263c5818db0803b158400e41c78dfa0fdc37e833d04762a4206bcc0d0b4d007603d801b003a035c20e88890da2105c0898733038e100c1948884838f107444486d10e6622140e38329910236340ee8c910dda220a0e3c4170c2e044a06bc01d00f6006c44281c711020ca420180d68653006c03d801d110a071c34180d781ae222a0b6c79b0f7d035e3998e711106212444788950d6234e444f88890482035c118816c838f1ccc6c68553038e0ca444d888911061b3c376c3a71de51a0e00d807b110a1ccc3588617110236342a981c70652226c4448883074e351c31fc55f1125185e37e85d78d62174e38585ab8b3a1a02050c7cb1496028203dc01b1cfa228a00ec3ef110a006e00d801d123e01ec2b3c3b5041f13143f5401d803601ec00e8b1d041d0dde5778d62841f239449d89691206275419181c90f521d3411a830716d2260c4ec41d580ba356a0d9ce4d16d901ee4ed801b80362c7403d89cc82930cec076836680f7006c58e807a814b1adc288883a80f7)) (q (ReplayFast.packedGroup 6 0x8ec38684590376238c49289eb10d106ee109823b0d72252448084590a3a1c3430189d3047218cc2f68307066a10046c289ab130221ec43c81bb0bfa337424d899509f60bfc52782eb1d061e3404b83310666173c2b5825a85d724044e9863319ba08e42f689df1356260443c82eb0f7a1e2c347828f0a12142c12b825a83771ae44a48901060e0f844068815037627da175c6b9129224042008d85081623041f089df1356260443c8269079e0ae415d816502d2274c12dc5ed0c6608e42fe899b13dd06ee35c894908023614480830704b61ee420588c107c2277c4d5898110f2074c0ed89d30bda08e40d88331066606ea173c5ed0361096e15b825b0cb20baa0ddc2390e921ce4252807d151d06c613483cf056e0ae415d816502d2061c3ac873714c2128c54740698426228c48e823b07be01a449c86b9129210046c289010376165c54081b08377084c11d86b9129210046c2832b1202102c46083e113be26ac4c088790ba206ec17387cb08d611a423381d306061d0c044880710561e0c21188450ea61f0c02b44238e361c742d984d50ca2193403082690a0e3c1a173c32b0f5e1ee452580c704d21c6c173865100ae16cc3c2882a83770cac2c387cb0f9a1ebc3dc8a4b0eea008c063842304d20f3c38d871d03760954328816502d216cc26b88251056164403f87390e8603940ed81988363084c11d86b9129210046c2832b1202102c46083e113be26ac43d887911461474301859711c62b8c4e989950bda026c3e687b1108211a40118dd30362225c3b382850e62203456b459786562e5c2c344d98b2e306a034c2131146247411d83df0e1a147422c8335073613646c2806912021b6c09884570dba1e3467682f905fe114c25b8a9c8db7084c4eb88a3073608ec4e286db0aaa21a236dc6f3042608ec4718b750f96292c38e85a90db6265427d8e828db7084c4718b750f9a026c4e9406987360cd4109823b0e1a116430186db0f4e265431d896f19da0e346f6812908a60bf466b86251d4e208434a806906ce00ec67b496f873621ec13b82791d4e293a26cc213123a08ec35c896e87bf136420e870d07be3a744828939076a2a221efc4171b0a103c386833d07be221c48e8b250752115a1efc4171b0a0cf435e840f0e1a0f7c1cd84570fd62cd226cc4171b0a1074109891d1146136449c4a898d7a241449c8bcd0d6a2f3a505c91d11c63244480494d87321b6c6eb47db844e17da236c70d08b2103c20b846d02250c16207841d124e373419b86fd08021dc461c83d7006e030c50540c981920c123e8c00d1c9511b620086fd066a37343e883d687bf228c1ef8886848f11b407c83b10676091c1b0475f9a1e0d822d8c403066e11b2160c2c11835015e19586f300ae031a2b4c07d0b2203940cc44a183a6225c3ed84a1129a2984284875e894315a43a18807094229822b4c5090b62148c24d8568894301842508a889987238c4518521123932e620188a885db0ec4176402981b200a23e8c6b50fa132de37c8d908c271b4430942c98d8a0b22048c6c70121322e36b8c8a980f1b6c6034c95875237ca51bc63319290bb651082ec893f1b2451b4029893e00a2522c4eb14891f4619a87d08b4f0fbc2d347f59bb61fd2053c003014d187636c861c996b1adc67945bd874a16f2492c39b1249071e20181c699230fbc6484cab800e3ab2653c6d71ce52e5635d8b94859318c416449898db62622587c3f1161d23be00188ee8a9f0ec42a7451f95fe147a40dc417103532860038ee8812318cc0484c8d8d9234a2645c3a51d75044636d8110980f0cfc6034c838d423a82488c6c912212a361f38a8c98f30cfc6864bb7847a2eda36fc0030dbd318631a8e168a77000c29d47158d6a1c525bdc07116f52e863628ba08cb70e6c32d4bbf87622efa196c6b906592a4637e8a9094ab1adc52a4c3d8dae3442616c6b51cd130965948e2897bf011c6a7485f8006217a42ac00310a91e4607c87908c131ad430446838dba1a0a5c8c59f1aa1021e36a8086857f1b2c15f4b6f8d961faa55ac6d715692c8e36b8b2290b31b6c6534755880e397a193c33519a50a3636d89d684cf011c09a809c832f164403f8196807b1e043aa8327007a1cc4133828c89b30cf420786b912a20e6c26c885906c51d8e36e8b6e8427084c11d851d0ec62e4432387ed138212e4600855513212e463b1823b0d62084c38686411c6e347c3f68919077a0e9c4e086f1113e24d406f89108ec72f7c5c887629817090447c47638426191c3f686b11a721d8c2aa8c0a972308ec10986470fda1ac469c8b1d17be1bc428e8603097230946008b91112530063238c00984b158c24d86310bda222476083768ec708ec1098c2d184a1bc43588b91186a270c3b18936985b1ac41de87991a3e264a612c6b1114230d44494c0b8d62270c53a8d5297cf158c4434bdf84262f7c32387ed0ac6155c5f34c0189f636bc4484a438816290a5f3c915153e26325efc21315a62f6e1de83b3110d2e46494898d0ec710744884213842608ec3588763027e25042b188d28ec7084c11d86b111062e441f086f1118e0ed46438abb0d421d8c1b188a707e6091a5c8c21304761ac44418a071192237c28e89830dee23845c885ed11a6398424d8bdb118e361c1bb4bdb8d620ed45328afd8aaa236a4b5c13f1281) (q (ReplayFast.packedGroup 6 0x1c3422c801b143a24d406f86f1181e1ec44f28c11189a0d5406680a48103008402b800100c2000c3868459003602040c7c3bd0313167c59080b981ca1faa040c02100ae000403080b9143a020412540bd9556358a040c45900061c3400d86f1047a000c386845900361acc0408d85124e1bcc19287a50f4627a43d787b90f9e2dac1e783cd14ba24dc2cf885510be02f40da81891c7e0a2454981d115d5062612a823d0f4a1e8c3d7800316e61acc52e89a713d21f3c3d4874d064a122c05385ef03122bac14b81d1030e2a4c4c94189860e0c34161418780b20752040c23d00061c3422c801b0d66147437b8a5d134e25f449b851f010210741918a25117e270c3d187a90f5e1e6c47f885f18a20c1c08f82d700fa127a05cc02100ae000403080030e1a116400d86b30bda287405c88c90de2061a053c0a70a0a2c4a0c3c59f1b0e358c3d48cb113f614440a3cd570bfd02e622c85ed00061c3400d86b3047a18cc0a386f10c6608f42f68bbd017106164688c0e828f1acc20e86f10173167c2b78b1280c31164386891900c2006c2cf80b9077a2c845cd80e58d3e32d205cc7d9143a231c4828d2d11cd02063678c2f1b76051c52640618e1a1afc3618b2512363254482400180ae0004001821308b21c34596892f003626dc37880b9083a000c1098a250f461ebc607808080030084000891280af008444380571106227c4c28003042622640348889083a039444e8733030a226c2d68061110207741f88ec1189d061603486b30e1a1b3c6a68eab0dc503962f680030426226403488890d661bc42cf86470dc61a7c528852b019a125c4fc87a913f63b042ff409b8a1e36ec36787ed1d562dfa034c6b31a710186001821311321acc28f888b1d8208c202bc8871306227c030889d0e66000c1098899112a223c42488a100ae16944408291102a31b202bc00304262264359805707c23332030c00304262264378898500af227c1418c15112a223c4248c6d1cce205444589f50f5a1e7457f835511022214117830718a20b5c647818f08c900861a4800100ae00844dd8a7d114500861a48dab076a22641da8061113a1ccc1ce8889083a0ecc441870d1d3a22544478849113e01a44c188a10c660082034c5d71102018c4424061876a0ecc441839d111211642cf8ccd06ba2944442869f1772227c69686391141015e1a4800100d201840348057069200046d5809a81ab384c3f5409b8202078c50d4057869200040348057013602e658e88d8813724bc3f586cd137226dc69688f680d3015c451806915a6220a034c6ef1112227c696888480af0d24000805718ce018653e89ba80af1ae453c88a2809f1b4414640018e1a000435f86c3009e24744518b3513ae241c49c404f80021b0c35f870d009e221c4828dbd1235013e02b8ea5009d015e1da839d1111013e35e8c871d2d00061ef823b04262474451806913be1ae44a483e1081610044608d8501360004540839b009d0006109809b13ae08ec35c8949120210046c2840b11820f844ef89ab130221ec43c88a30e1a116403088e30c7a0bd449c832b00020c0418584630606015c3de87b30046031c08a825305560ac41af884f00da02e40d7811f013a271433086d90cf604942ef815881731d7404487690f06035202bc32b04d20f3c15c82bb059e05940b1816901121d2453087830e72164402b80e50f621dd40cc4001842608ec35c89490802361422c870d1146275c47182f512720cac4e9863d1202102c46083e113be26ac4c0887b10f200043de87bf0f721ecc3cd87cb0046031c232811504a607440e98185056e097c0c380b9023a213c4e286d905da05620c3c3e1130221e445182d30456090c157873700e61d944ca8555024506160e988970ece1e0406ac28504ca08543474001865609a41e782b7057205940b1800108ca225c0c387810e72015c12182d70f361ed2000c32b04d20ae415b87cb0f9e1ebc01180570efe1e0c39b808901ca01f412184a500021d12030c21313ae08ec35c89490802361420588c107c2277c451870d08b20a0c237804f92720cac1098901060e275c4d5898110f208ec2e889d3030a1ef43e087b90f3e1ecc027874f0f9621040118b7308ca074c0ed88970eba02243b3880310520a1434785ef0b661c8c0c4816501aa04740cb84a10b1601820c4c53902450616109890113a608e419583071356260443c8269079e0adc15c82bb02ca058c0b481b10d1206ec0ed8897030a06240c38a610e72128c55b85228377240411c83071356260443c84650f961f343d787750f2e031c6288d5b0ad229820d8c32b079e058c0b282690572084c4e98239060e26ac4c08879037611940ed81b083770cac4c088790f961f343d78731004614142838285022a27143b28b010e6e12744ca409b8426228c11d809b15020e6c11b89388137180c109823b0d72252448084011b0a102c46083e113be26ac4c0887b10f2228c28e81bb12720cac11b88e315c6274c4ca809b0f62008c063826304c2096c3de8a8b15ad096e04d87cd079e05940b1825b08ca076c44b82e704861ce212dc5ed06161d7456b8769101a0a1439842378d7225242008d850656240420588c107c2277c4d5898110f20c1c5b688330f621ed43cf874d04d20f3c15b82b902ca225c39c823716d2274a0ddc6030426) (ReplayFast.packedGroup 6 0x108e11e863719320f7a179c59f0362157417943df847a1e92179c9c1122a270c11e863707c6029a161c2f30586234c4c683df131e1ccc63b881b125222d41ce8335081614f21efca6318ce0bfc4948a8d11690b0e161818e879b156c74a42c385e6174417f82c300be0ccc0eb83e70aba270417a88f88667157445d430591b6229c4648b8902361f2c3d7802285ff1ac452186a51a950bce17f82f306090c2e61b821313690c1638689831af2084c6db42ff8e1a2fe4109898a85e71c34010821311b226dc02f88f707ca0bd40eb82f311710bd61838e1d12f50bce52182ed8df61cfa173c2e705da0bcc0c740a18b5a0fc406d845501422d0a179c6b1027e167c5cc8b9f0a26144426e8caf001a005c41c42ed85ce1bf4200818f05d71ac453442e78e1a0b9c59282ea85cf04fc38682e717920bae10989b30aba262a173c33708021b441ce87c905b31f4c30440d78002105c06b8d8484c712dc6a641c781b6324206bc41d0d6204fc38680d7038e098c36782d90a1e2e7c0d383a70f8e362216cc6cf05b2000c10987eb074e24ba16cc6ed12090a4669c892e84c7035c131818f051b1ac4142cb9f0d3e099632386e284c71c340e38b250426107412fcdd5125d071e1d9846d0609035e09f870d08b2071c12f80d7121a000c10982631315035e09f81c704be1ac4386845901ae1ccc388845d08c2098c1098913136e23644da823d0c6e017c5cc8297051a22e206bc13f038e097c20e840f0e1a116406b82638a1e2e7c36786b1185e1b8c1df833d032e3b5430884b681af1c3422c81d301ae000c378800481af0f843588905067a1cec6258bad01ad074e358870d08b2098c001800504262e643f689b711b222e4317805f03ae074c47b426384ca239a0e3c41d0d6204fc386845904c61ccc3888213038e262c494898f15fe1b442cf86e3196a19cc2888adb0bc202342e741c7850a071c13187330e22097c2a0821308c22fcc1338aff0586157414842c391ba0b062cf8e3119690a4602f89c1117625ec146c0db1a3a1e22133c55d1365071e20e840f07c20a3409f82670522071c76d4291827e239c133c3ef07e6241413388aa851b1074358846d1765098e13188f1050b157447c42678da2099a131c41d04c624a42ae893084c7097c207813f0da2098c469890d060e30441338b0f1169099613281e104e9098e12f870d164a084c2ae826284eb231c48c863700be074a133c33d0dfa100c54883d71b4a087c1ca42658d62231c48c89170c6e017c0e98b9903ae22aa131c9b311b6245463a8307161e2bfc45d425f883a1ac423684011765096e2a88a410b0508de19b823684ab1aec51f8aae84970e64141894d04e618f40998267109e364a0e9c23903a508de1ff8760831f063c4c7818f045f156c4c6403d807a263a10ac6cf1499078e001800483b7244c5928212817b107405e8a22829b075c06d83f10299029e2f680a683ab075c06d8b0d08d1074e1838b8e83772bc469e41b5922a156c48b41b18d6629720d7c6b30d9e36220cbc6b30a1e340463d85730329063e2b2803d8aba26fa010c6b5004229745e640218d6a0e745f28a651af100060108001123a3b3c01e40df84a61ebc42a406181de348a01ec0011146008448e80030e1a116400d803d10f61adc2cf8a3301be01840408073104229dc54981ed02a23c0206fc001114600f4010891d00061c3422c801b0b3e018447180df12720c8c20e8a771526033407d81d1118232b455340df80c20004451803d00422474001870d08b2006c2cf86b714660204410887b14ee252454980fb146205440a182750716110c206408181fe380a030c0210002247401e80030e1a1164451801b0b3e149465a40578076123a01ec00100422474001870d08b2228c00d887b00c2275c01e88e30c7a015c27d80df0cf6306c56e859503da2a4a02bc001004224744e98e010002228c010891d00061c3422c801b1376018401e88e3010224e420e8b1f13ae18f443d80570f461ebc525885504a6063c2f58685032e1b6431286550cc21c8c51885a9183616542f14197896a189c33580de831f0084000891d1146000c3868459003626ec58f80570f5227ec4e98617132902064eb863d10f6013c2de827318123b240338131025212d442c8820807b000403089d31376008448e80030e1a1164451801b10f626ac43c8981047a2c7c02b87a30f5227a43a6879b0f9e02044ca84fb195a306c2ca89011526178416b81d103ea28c42da84651d7a230416c89c50e1e314403e8507191e107401e40df90f6198451889790bd102060008021123a228c001870d08b2006c4dd89d3047a2c7c02b87a913f63112030c00113a6008448e80030e1a1164451801b0bda01840408939163e037c039864919ee125c48082411562358a06fc001004224744dd86030bda2c7c4ca8a83093638041bb40818002008448e80030e1a1164451801b13a60184301887b074a02040398649099622443fd84b909f20bca040c001114601841d28603004226ec48e80030e1a116400d8995096e296c4f540618002228c010891d00061c3422c801b1376238c11e8b1f00ae38543d440578f4a0d546c280cd01ce23040fa82c08003000422c870d0042015c03080030036020406f818f11bd037e04080df1306274206fc02100ae000403080810006)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1ac48e83c104ce0c8c58f8d630f461ebc1b88253120213ec09f84590b4e238c60d8b650b2a2b6a035c00101420084361823b09f61ae4179401d814226ec01080010e1a1164185891d0006007427d806b1182168c2f08c1b0b6a316a035c001014226ec185891d00061164386801d163e008427d826716c61ea44fd87ab0eda038414e89d303ae0d2c4e286dd017a275c2f683f70282045448084fb0b4e0a844718c1b00d616d43c943f78bda013448082a18b4e0a84471434b8aae0002185c0a11376000461f80a11376000435c802109f60bce4a48557138a0bae38482d9919e178214ec0a11376000416c891d04ce0a7458f8b62853b000401080a11376103c20b8d8505b2247400184590e1a007407084fb04ce0cf478588c105d61c4c23081d713a626ac43c8981097604fc3d587a90eda1d344fd8557138a02f414e89d7022a17b451b814111c60134150c64917c10a7636e80bd071e0e541e382a104de0a7433342eb89f60cf437e813f08b2060c0eb8a0b183616542f0828d0bd22b6c2da857f0b7212e463c808f17750b6605089bb00021ae44a88949187d099e767891c83b718744eb41978e1a1c6c1a586bd0d7e1b0459a85a913ae381c60240bd896618ec5a640a183b60284010864b0fd902861798021017a0b64000830b0e66028420e8d370d3638f42ad819681430c2c39982f3004202f416c82eb0d66110c00083f71a6e060c34d80a10e161664133430b817a0b64359830b0d360f365c8870a861734dc01042f3804202f416c82eb0d6600040ed83b3147e284c35083631de2156c77642d9800204fc6d886b10e1a110c5e482130042076c32580bd0dc61a6c38585950e7d076e01081b503b5099e20e8c7c83b700040ed86b1017a008469b869b0e1616641e68b9083b700840da800104ce02f438682f303b60b645e482131b690b6609f86d1073a1f2419a82d885d71ac42cf82eb05eb1a9437d827595e23a4429542318c96338a0e3c4030216004c1a285f70d5d02f601080bd036b1ac458140bd84ea000411881c7036a0bd42ad83e1138224c460580bc85eb26fc49989c9083a046c17a88d110bd0bd61f08ac51ac5071e0108a9f038d08c60108e09038f09d40008443046206d417a81c7060b156c46d41c78e6600040f083e1038e36144ad82370f9a27044f283de838f1ccc0f084030ab6071a17ac27507c223744e48933061610745de86cd139508c601082f504ea0f8400084010816361449382310e6608dc18288f91262165c5d389c2846308c446e41c791f2071c45d44438da20c2e35886e30c8a00820edc70d08b22c94002870d03b50bd613a8db900010bce386830a85cf0134407829198de133a13ac0210d6230d4133864b0fda1b8c25c869f04ea167c52882910587068454942c1823623ba148c021000204fc22c828d89f62dec56d42758d6230d432587ed09723002133c0210d6225ac00042278d6a2d1c1d989408137143c19e86dd1daa1bf41eb8227134a087c5ef83948043008400089950e32026c61d80210002098e58d899484ab017c17a4237882e110a0d3c3ef0482313a081c33507320952053c107046e06a40ba8d82813700844ca80010aba2712010c001027e1c3401080a70206026c0d383a70f8e353204dc6b114ca0e9c04d41038002040c0c741d3937e27244998ba311f61ec412089e51ac5065e48a814d117502864828931126602844564103814e0a3401040d78d9a354a053c021014e191c3f640a7814e008406b84590e1a2c9410982f3122600044d986b1136e040c45c8b991b0a0c941488ba30f62279471c87a48207036c148811b19f903c61d986b10816040c0788e571061029e6848021814e000409f870d08b200840e98263118e000c0cb800484c7008400080a70d9e1ac409f826311b2260c61784b7073a3622131c2130d7e1b0c4708be51191074e0e988c70006084c61d88d883a71b3c3f58c3b073a236446486c3042500860538001027e1c3422c802104c6074c0cbcc2f13060efc25b819683a7098c01080a701ae000422c82c11bee078439981d31b0a099c489800305e5099e659827483a70b046fb873304ce0f840e942678dfa1ac438582670426000c2af891684c700840538001027e1c341618c2f13060e7413142c38042035c00082e705863614173805f0ac626dc4da81e111ee0bd61f282f485cf262c10986bf0d86264c5f2892885871bf435884010e16158c133c05f136e26d428f88f71b3607841f982f48043029c4c180210586084c61d800101ae0b041338d85136e244c73389b88587000c35f87d884cf017c3588b9904ce0b0c0018213136e22e40eb82f511ed0b0e2b18912858324344c580030425008605387ed0c5e260c36787eb0d62000409f870d004230ec1ce821313162f044dc892f11ee017c6c283071719099e35886f1175908c64df88bd11f624cc1838a8c814f035c35880010e1a0b9c6c286f305862c94109826711a624344c8898d13160f8c11e8231131e167c0d889931cc2029a133c70d05862c9410982e704ce236c46c88cb05822374221cd5d18ad099e161805f04ce110c399891713923b0c21144438886078448b8e7111f5110e13a895b0f961f3452589e507be270462b89c884eb239c1f2827485e71c34002891284cf1c341618b2504261bcc35882f304cd) (ReplayFast.packedGroup 6 0x26ec0c189a112721be422c8e3d15fe328c1bd83e11b0a24744e284111c761ec44f284559d9a358a132c70d098a09921ffc2411c09029e1ff80a688a717b46be44438c8e107e3598dca82eb045408d89c51c0e2b02054c1750151105e2e28d66835706a476d88e683530fcc1f788aa815306ac05481a88133026400089db0d62105a20ec57d0b9d105e0008099098a34ba12dc6b91235026604c86b104b50f0635c83c087ef1ac44e943c58d6224e21e0c6b112390b4604e8ad51b8107e643d81f909b2286204cc0991b66096c58187570133096c00084c50aae158c04c86f716a20b444c6409984b6000426285570ac604fc37b8b51013226321b7c6d70e16306c28a85c10b061cb41e9872100260d042fb8cd084b7096c61f41798daa1c2c60d80870a2a170433185830e5a0f4c390817908a105be36b8bd102dd096e12d800114d6306c36b85950b6e1ca4170c66b0bc10b0e55985bb0daa287c17e8b3f05c20c2c22882c3039612dc2a886ad0a2a0832170c5bb156614dc17085950a2a160c1e9870a84b7000409f8a6b18b61b5459f8c1b0b2a107c25b825a86970974363868d0d122db467a860e84871b5c2018447067a090a064c6d7088e03220b9c6d501a2329404385150b82160c331872d02e611420f4cb99069632940f485b706de368a1bdc6d5156616ec61481c106df287c17e845086b70c8c19289208697168c5cc8ca50b6e28d450f43318dae1cac1bd8c5c84b714542e0825a8617070422842f380e21332175c5c50e590b6631c8e2b14a50b4636b8a650b7639642a486a506fa2aca161c4fb0b76179a150ca590dce192c1df42298c8a294a10bcb6d19ea318a064c72d057e03246d281cd10e204e40098b6081931cb415f86b1067a2c8c55a83a7042e08a45b0861b01910a764a5841112650a664a489cc845b1ae41164267869e32a2114c6d70e5a08a41ca42438e1615dc106422d98720da46c183c4841b1374106422985f609f410bc01304461abc2bd851a841b00543e841a79566069a0eac22d04ae085a0e3c58d0325069e36a867f0e59032643880c91879065e1c5833f04f905be396872b0b7e39aa035c301060e01ac05b414d8afe29ba0a0c8210d6a123208bc7010e0617c207ac331057209a205ec39912a902861f788f681371ae41d88abb159a026c2d880f90ebd026e45787ff0ee1018e0738e48803b0cd41cd8456800302844e980a1003a2694000402184720a62000c0a1013624e420e8001003a1adc28e80bd139a156c703852f019a24040108e5d1239008600e86b701420084000809b1272107405e89cd0e66156c4e2897f1202147424b8aa31182018c3e587cd0f5e292c40780f513ae17b42fc81170de6050406341178142008400e851d013624e4000841d0d8602f44e687330ab627144808aa31182018c3e587af149603d44eb85ed0f9a203c3ba83f310f6381c35b81bb041a25fc60d856b0a5e033424b81e1135621e44c085ff0bf2090c0a6811702321d0439e87390ee605bc0c981910b1e0b443f2875b0cae28e20a6c6c306e60dbc34381418c0a065a05ec0bd0142007435b894881eb1b0c4e28e07142d02f6050809b1272107400e851d000203d448e80bd0b3e26844e68733029902f6050809b127203d448e832307c21074000801d0d6e147405e89cd0ab62d0c70380cd0a5d02f605080f5123a026c49c8021000202f446080db19fa046c4e284fb05d503d6050801d134a028404d89390802361419586f307c21b0c20e8001003a1adc28e887b01ea2734399855b1446271470387cb0a5e06ec3d787b914960d7c1ad8023018e09a438e811504a60ad42d482290d3a152a07ac0010142102c46081d70802361448083e1013624e400e887b004204fc22c8a7709f62a4c07a810906ba17841758adb038602ac41089c51e022eac18388e28137028448080a102822734399800103c2007428e809b134223044e981c703aa24741208e8f1b0a0cf460d85111166389c2d4840f034d0756050809b118200740838a76838f02844e68733000207842058403123a36141208e8e8283028400e86b70a3a026c4d088c1129202f6010801d01420b0c53b409b814224040e380a113a602f40a0891d139a1ccc00081d701b6325c6c283f1003a09040ea840f013608ee2ad89c4838f028405e8141123a2734399800103ae036c64b8d85003a008409f870d0ab6269419e86fd0d6e14744e28e0704761b742978af11312071a0a0c0a11202028400081d7030600741f98141046f269411b423b8a3a271470386dd1da908de35b8ca8828302844e6873306da007428e8021097600043868951080211a46c287cb0de608dc52589c51c0e1b744d886bf0e3a16a4341854b026a05f406ec82d183502f600081d7030602844e9801d0d6e21ec010813f08b2167c53b84fb129203345498adb0bc20bac1f08c1b0386023c28889010a562bc424b8ce9017a2474133840d06aa1ea44fd85ff0bd617b40278ed4817b000409f8c8107c2007435b80a110f60084386845906ba0d7c4a88401037625542298c0711c60e2c4eb83070472094c3198a0308c901ae03888e2803b02844dd80210002007449c841d0d8608ec27d806b1182168c05e891d163e244416c89c4817b1ae4205894880d7028401089390d8608ec20e8001027e11640c181d701ba)) (q (ReplayFast.packedGroup 6 0x18c40d8895f15da06bc4ae849b046637a423341b1807215644b04141807205040d881e2828300e406680d70976197c0a084b5010e31020a0c65f0c8e248c06683db1976103c12988550f62279411989f881af248c466810f170a25943d186cd0c721ebc06b865f14ba341c349813384a61cac207885481af0d2413381e3077e1ba201cc0cd12c6035c06a8b1d1212233401c8923188e043e5c287a913f61d3431b823d0bda37ec5b384bd0bf900e650e803912b9035e06b8109821e257206bc88d12c600ac35981b10dee05044b285ed0c62035c368839d00d22424466823d046615744af850f149a2c4c09985a10215035e35986f7097606bc4af828504bd00e62b1888d05420d8a015c0d712c200e401580cd0d62258c084890904661174491832308c2257452e89650bda11a42358957093618c4233446b8c8a33da234cde91211119e577835288c31ac42cf8c410a222bc222ec2330d621b445038d3916a222344668957047a158c1aa895d0f5206c44fd8c6d12c9042606b89610212257406a822708ab255c06a810f8ac6223206bc0d701aa0424446895d108604162ad895e81af1744484800301ae03fc08787d512b9035e44680d7020a310a087cb0b0035035e446810f08aa22342e8810f0ab6257c3588c2f036a063c6a683bf01ae12da22ac6d11a6e15944ab41e383c625a2150c6d107521b9c57486970c72191425b8b8284cf0354133425f911a2504727414195a60a82017c02f04bd035622a895d02020ed45b780d50281115622a83b5168d11561da86b512ae29941b1c55512bd05061da801b1d463acc19a878c81871c0419b821b0282030c1ec8449058d05fe19b86b5076a0d8c55d87150002131438083dd02fe16046f8444d89fe19ea1d3c4fb0ff6167c0858a9315b60a3400980b10156279c3108e9881b303641d38c2e882f0c9412083e906990f4e2db8a1e87971664340436f8dae0e345b28bd0800b000c53586f900090dae00089bd01322292170c0e101b625742d288b0859f15744af42c38da637ba15cc6fd0e150a864468a1b0d9e2504728429999921c2a076c0090026049c12780ed02a9099e00d8003121109860178b0884bf317c0ad424b88223352118c335104212341ce8dda845b06fc09c420b83fe185400d41f9866a0e5c1c641d7847a0a5a0c7c70d02f10366359823101ae0362078c3410fc1033e25c828c80d7063c0eb80cf00d607e445388c507e6082c46380db1b0e0d543d489fb118e237c6c386b301e1082e3598a7a83f3063c0eb86b31a72033a0ebc099031e033c46c836d04bd063e067806b11c6063c04c89bb08b2075c35b86f90dae3a244f9840d0e5a35cc60d85110afe30f43ed887083af02644dd813f0df20cd436b887b1a322e541cc80830d6e283a0cdc2731d35063e03580cf11c602644dd86b70df23a240cd89f31ae6063a0cdc6f910f6329c04786b7066a092c0c7c9a506dd033e06788e3031e066a0cfc6f90e1a13143598401066e1c2c2cc820c8337236c471870d098a026446c8d3703231574469418f8e1a026446c813f02f3131469b86b302eb297406cc4b7035d033e06786b104c9033e0358901013226ec46080cf08b208ec35b86f9134a05e2067c09913761adc49c898110f21be43868459139a0a640ba859f0586306c4e285110b6e160c0b080cf1b0a0f4c170872e819f1b240eb83f3151a104419583730f621ebc3ba879f0f960f2c23482b9059e1cd40c8884701b2033a0b9c11511dd05be15185da8153098439c40a78d8e1fe43fb87530efa0dd4345860e80d70264053806b0df21ac412180a91b0a2ab46e888d9118e0c9446f8d87069a1ea44fd80f18dae34dc4698e0514ba2382035c0a711c6240404c89bb01e224744e9816f139a078412083ef0b4a1be443d86d702e636143d287a913d227ec3e78c1b0a22105c56e818f081e11345e8819b00d611920cdc6f9183614444e9887b196a19243f9807109fe275c25c85ed1afa1332035c6b71836099c04385c10cbe19ac41689d7033e066c702806b1329063e60d86f910f61cac3968d730cc619ac33485c113ae12e404e85ed1c0a17fc4ca849705e505ce04c8b53137505be37c887b02de306c04785b703f103c62058102814f1c3404c86f9014e02a407888f711d2231447385a515fe361420888fd041623e408d8e3b0dbe1ec4066880f02e6156c47d4173883e2b9424b836a81e3026437c80a701521c34262818308b205cc078892f119226a44828aff1b0a24d410582410f4a1ea44fd8d37125212d470289371ae6197c6b4845105f232ea0b9c3e107de295448940f181321be405380a908b204fc0788aff1b0a10440b9818f11be0efc2318c2f0f46236c0e9c7af1c75063e208832b03a617442d2820b0e1a131469b818e83a7169410586b10e1a131437c845903d2074a0b9c0990df202a42d28459118e05cc48b820b0ab62452105c6b10a1e08c465a41738d621c34262813f05423a1c2a0890c81e3026405386b104ca2362054cca30b4a03c446c40a78df2060c04c8459027e238c4dd8901134211740b983e107de0f9448e8d85020e0cdc053822d0eee02a410541739272118448e817308a9118e1208d6282e7247404c89bb0d6e060c4d089390df211643d187af15fe05cc6c28baf1389118604c818313421be4651445d8132) (ReplayFast.packedGroup 6 0x11ec1c483071142253c1f283db126e07845d5818f138511ee1da8a1a88df26e44eb822712ca00044ec809911420ed45b7445d878e2d1212dc59d1d19089e11383af13ad089e203825b13ae1ad422e89cb14ca04fc1138e1888bb096c22e869b168211b6746859908d9117638f89d6833b0cdc61c8771086a067446b43c78b2a3a3212dc34904b621dc1ed83c711422ae44eb845d1396103c5a3819708d7157c4c9445d84022994588848505e2117404e81cf0cf2179a22ec08d015a38421e3c877078e11744e543c788d622841e3846d8ac226e2235c47f10ee1854234c31508f90f1e22a83c716811186242847f08762b4222ec47d08fe0c5451444558df63a32215c4071979108e7138e8c87b7319c4eb43c78b323a320a4ca0902910ece4eb800109890e9e1dd8965000219f44ec438980d622821b1c02b12cd019603983a50dba04c46758af900ca056a00dc0030a2a151c59e85c1003500d601a84aa85db000c19286f30e610b8631e8c83107504ae28b812b0a990b3e3488a66854f121423e81fd10210a6637983cf04d2058c0b28bee832f097c01789b711b2065c4898dab190e0eec69289b9168e262c36786d1136624bc6468819051b203c41e88f68517072c0d9cd9d1b3d065e1dd8197137a13140d9843d0542396c3098b1114da30ac0f586151b86198c69a42858c72197c71041b3968e262c46c892f064606cc4d984b5042e35544dc41b3968e262c57486e70c721a5c4dc84b715c231820cbc8d9047a0eec5a3898b0e1a065c4978323162218e44dc84b7177a31840d9821707c2045418089b3090a1b3c10081eb170d085e2578216832f1b441dd86b11d4a065a133c1fd0909065e4dc88d911ee065c133828507fa035c4a3428585da1c2a133c3e107d20ae44a34197832e07f418e87090909065e0cb831508721c2423e4197952a04b421d81971c3d00be1dd86b3185e286c50e8ae90d3e1914017810104ce38cc65a426787761acc6178a1d14361a7c5748645005e03bc07f8a5d050a14ac13382991001099e35983bb14361a7c6178ae90c8a099c50e802f050a14ac07780ff019a0a2c146880b0533166400b428d8b3232c40878bbd16aa22d2145c991138215645cf89c8850b03fc254402f9bba14c4004802e84cf03ec0f98d1684bf0eec56942338df21ac438541e38d9634da0e9cbbd144a270c0e987a283a32ef444f41a187de0142067c59f0d6e054406780a482a3137400b800d002a123c249852a819f0334535859f0d6e1c2c27d83e10bc214442db852b13aa240c24b80cf1276054448f824106460d4c3d489fb0c0218bc6e589da82a3167c27d85e10b6e033c49d8a6b120616d44e3887f0d6e1c2c2f481a107c207440e18101080e10041ae835f114a25a456d89531756023c18382db11c9033e2cf84fb0bc216dc1c486b70b3e144453584fb0bc216dc43f8af10b6a1c2c2f481a1019e05445a389da82a311ec0a88941078d033e2cf84fb0bd217840e1864903c60e7c1d283a7019d078e3248add159e2554039824f0026042a0d0c6b70342295c05286ad0d3e08320d8c2d709c2180206cc099027e01ac4de89c713b60364472415387d2035e1928e6281ab017c21140398de61e82015c0d70056242435a80d5073a22340a98957007225740ba82ce828317b424d863709be2d9a01cc02b1212054c22a402b846600ac46680d70d623abc4b18039075222340a087a913f631b452e8964807308cc01588cd124600e431786390c8a258c4b28957047a28942f687a30f52205c3a689fb1a7d00ae06b8a970c8e00aa06bcad302a63a944b2895712c6097c0f1895f03621b4437386b301ad06c64668909047a000c31a89230aba0974646888d0362207a12fc6b501aa1b9c44686cf059d091631a8ba1178e0a4a0f1c5ed185e257424d88cd0c6e24240018563047a22342fe82a1102a248c12e81b186461eb43a9878f15ee0dd4706829282a7191401c4141869a0d5419280db05c2091449e40398072258a08ec4af0c6a09741918003069a1e8c3d487af102e1d345b683750c162d9c2158429023a17cc6bb4039805600e4585896915d20ea449180d512120c8c00183bd119a28943d187af102e1fb44c1895f12ca09745b685ed18c602441ba853f020b1c5c398403981aa08cc484402b911a00e44ab802b0aca2582015c6b10072255c0158ce30dc6257c34f8a5101af15544ae403995d200ac01c84fb01ae1acc69b86f712821a7c268852f054e0a2a079c0030bda18cc3038c6c81af25744468557036a257a01cc88d12c200e406b89088073258444680f30d6600e2079cb0b03c5035e35a803996060412015c02b0072255c3228ae901ae242435a80d507660d7452e8b030dc612e436580f300ea0426056808f09fe199a079c4cf1586149c14c40d78072255c3228ae901ae22340a980f30d96193c54d826681e700e402a895681af00e44ab81b512be035c2ad896081af257c06b855712b9035e01c895709f6257c09f83490c8a00ac06686b31a6e08cc06b86f70da2042c26889230b42013408d83230bd207443b540d789f6191435980f30dee25042648527051900e64b1803912ba0d8c01c80d70542042201cc0d70072258450e814081af00e44b080d7121203540a0c5651119035e49180390976033419180d70c8e05044b284b70bda))) (q (q (ReplayFast.packedGroup 6 0x20140d78563152907a60088007001e05cc025887b184a1f9c02380450cba15744134173800e004400787ef02e61f9c27d821082e700440078007102600043f88173100a21ec262804b09aa07a43fe41678c06059a084c60302110166692805885c30b8402c4285850a0162161c2c300b10986301826086630cc402c419b833601622bbca5d00b115be30186668adb37d402c4569929a016229fcea500b114f648380588223044402c45398c063982295cc8300b1149e33280588a472f4c02c4025804a016228dc56d00b1144e42c80588a17317402c45099492016227cc62b00b11386613805889bf2e9c02c44dd9ae6016226ccd6900b1135664d8058899b341c02c44cb96760162260ccd900b112f64c1805889732cac02c44b797b20162259cb0100b109e613c805884e309c402c44a38c420162136c26d00b109de13b8058894312cc02c449f8cc2016224ec61900b112362fa805884e709cc02c448b8da60162237c6d900b111b6366805888d7180c41b44698c7a016222ec64100b111563218058884718ec02c427d8c0609f2140c60305010fee316805887ab189c02c43d38c5201621e3c62300b10ece32f8058874f187c02c421d8c0608721bdc6030bed0d1630184b88687180c25b42d993c2016215ac63900b101260088007001e0ad40248813000221fa024c87b0d9601240228011000e003c1418a210c8e0ad4409806b10960ef45c542b590f6191c024804507722a12108c87b0096011410841e98022003c003881310f6030c2ae8c8d1096207c64387ad10ae1bc451241d3877228120b9c04b008e2c5a0a6c05f183d030e42d80c3029a216c024804702e60e4434c8c6b10f505360088007001e204c0008011000e003c3f880070022003c409885b029a1be40038011001e21ec358823110ae0c941e4893f009634e416c885100b2398c4394173874621ea0a6c85b012a024c045885d029a011c0248ab510fe00440078007067a0e5421880011025053642d80c38da221ea02cc05913960f1c02c89cb018625940e982010bd2275c3398b10819f1c04395872d019e2d841eb83d5068a0532067c013068605341ec40c391fe030c00089d88187030c02c89cb0b3e1c3406780e503a601644e58877056a3a32061c0c312360fbc0f486fd03a601644e589b9000227644eb83b30d62281c3f58b99126e0e9c45f84b71326039c2aa89c3156616ec2a4840f02e50ad62ca85b707a6198c3358a310bc907a622c81d300b2272c06189d7076600043588a0713b229ac22e81e90819074e4eb88a100b2272c06181d312ca026400089b913b2033c7438e1883a701644e586b11142030c48d83fb1372388c2cf893701a20dec4a781d30d3e29d42628a510236109406688ee83a71ac402c89cb07f626e42cf8e2311421b8c15a85371c321ac41fd8059139626e4711859f0dc60ad429b87eb07722384068894f06f624dc45080c31236033c21281d313a10ad64dc89c3135a25fc28782b487f701644e586b107f62ca44a043fb9142158c4c943db80e604c45f48ad90c290e2636b86f9087a1cb2159c073076e0aca1bdc3e108aa1c2a15acb7f098212da068c6fd07fa1c2a02cc05912ca275c068899305ca06d4450855b138503464eb80d1129e01644b285650abe22844dc819710fa28744ec8425126d034615a80d11326157c57f89b885ff0fec0d881f703ce204423441b188fe0bfc24240d180b2259443b81b1056a0dec1c4881107f603421c4c3fb018621dc047831d03ee13fc2428481178a10c41e186450ccd0dee02c896505ca275a17fc31d10210b961dd8b46856b01644b283fd117e0bfc17280c3123601644b288ff07ea21dc4ee8435062a0c044e881b111c208f423f8b590c2a06fc1ea88a115f60ad406d8937157a2e1217fc8bf0186246c4e881b111c208f402c896510ee0b946e3847d054e24dc20788a10646036c1a887a30f5e38ec2b289c3132606d44eb42e585fe228417286b113ad0bfe02c89650776275a172c6fd08da1c2a12dc3b7054d0346211869904b60342113c647164d06c602c896513ae25cc59341938daa2ccc4ff418780e620bc567417f8076134a0b3c4ff011e192433340fd87fa371a02cc9d101fa275c1d9800113b20bfc4dc822711c2078c4c9817f117e0774061891b134e25f4730823d0aca228450e89371ac61ea44f4874d0f9e016406988ff060e075c14784650836061a02cc0c3123603f44eb83b30002276417f89b9044e23840bf88bf03c6264c2b288a1143a24dc73089a712fa21d447f823d1ac627a43e787a913f61e6c3a687ab0e9e077418381b119ba075c147846500ba0164172841b1ab629842c4816703250bfe4eb8553138606d4235417f82fe275c0008b0b13b105fe0bf89b913ae1914235417f8ba2275c00089d907661acc0bf80fb0dc61be40528aa50cd2378a0bfc9d7076600044ec822711c223fc18380c31236078c4c9817f129e228406a89d0844f0a0c5cd838882ff275c12d86b101a103f60618e7f1235030e4eb82ff044e259443b83b3000227641bd89b9013222841da840118721dc40bf80fd01850dee1138965000227640cf82ff88de089c4b2800113b2275c1d9894f07b624dc37c88ff08f622841c483070916272c2cf82ff06f622fc54689c2891723fc1138965000227644eb83b308de) (ReplayFast.packedGroup 6 0x139c00180050abe15644cc899d185e2874367850f0a9a0ef449586e3022a2354191825d0c5e183467a83748c33372c588800112b118564d586b10c322ba46e5800112b20ee430a46198c8a26aa0e4c9870c6a26ac36786b109d6139c0018959013222545be892b06460974306881f0f5a07244794617944a268a30ac8d5134613ac27380f28c270fd45154471863211c2308c6b30dc5183e2b289968c131a446a1431f944a1ea43a687a30f5e08f42f686070c660c7c1bb46078bda08f431a860589360dda2d0c58104de2de456c42d98b420b62301cdc30325094637f82508bff11bc2508b7e88bf192422f41e7866a0e641b340cf9c5a079c06745fd83fa2b7a2fcc57d08fa07f4108452387f20a9a0f4c3a50336148c03984b483cf079c0f4457184e60e7c18c8b6505320b82238c3b717ad0a7624583b30e5500f609681b2800b273401e8961000213140028917053a321c44e429d939a00f44b08001000a245c47d89c90d7202644da8571080229ec4e68113007a25840008005122e131423d889d059e31fc4e780d511ba24cc14e883304aa11c2167c40b14a90356141806a807b273400289170d720ebc373803d000a245c4e684070d720ebc53289bf059e03544da403d800a245c4e683af0d72227437386cf139a2d1c01e45f7839e11fa2d3c5a70beb07ac0b945f3894204aa2f8c3b30e51179623483d48ae3001448b86b9139e35445a242eb843a1aba128c21105d6024a07ec39f0dfa0ff407e843104a211fc188857084eb1adc5c882748bbf0ff45c882b88bb7015c6f345bd81ea012a2dcc69f0d5a16040fe8439024116ce246804f067e1aba032c065068633aa1a6c32507d60d32002c005139916c60e581bf0901169e194847d087216022d0c2e100da0a62252c299090501461fa805086530e8423f8485063a0a6218fc4a50145084e108872c81cb103c08a885e80d304b41c54021825a024a002c8fb00d226d40728099113a000c10989cf08b2001435889c9004223741de8d5e804309041f780030426273c358802108c60c7c4994021813222740018213139e1ac43d4802107522dba010c74d126600842bb431f80c61e9445e82431b09039603489b512c2039419442ef87d60d4a072c6b1077629944df80d585ca15544c7406981aa2e44000896113920c7c46e8069173a1e6407240698d6200044b0831f11ba2e4447d80d1022622740008961077230bc4df84170f461ebc03482ef12650c7e00089610d622e44068811311f60fa41928e6309790bbe08d802284670ee477940d5939e0c7c44e84c505de044c47d823312c201ac1838d37131e03544e4447189be263a119c6b107d208cc2388325139228ac3d1881718d6227449985a111ba0ee46b28d270079168615f865501221372238c4710dcd08ce5c8823285df13144e78aff05de10dc1fe80ce85df25844e7831f113a01ac57f88bd01b60bbc47d898f13920c1c022805f0c6e1ea43a681d6863f13144e7887d173628744b088dd12660c8c47d8307046a0fbc25e89c91c1e28aa177c4c51a6d06e60808aa0816311fc17781bf0162024a051c25d0646000c1ba8c0f03722da425882df01460c7a2cbc25d0bda0c8c00180e10a762bdc6fd8c03023604643d187a90912205c3a687df05ba12c402d87428b23143c23786ae88c30cdc6164007800e11822c5c00718650f6e00383da85ff001c17f41b1800e06c212dc00704b5064e00381928417001c105436f800e0dba02bc00700ad0a9e00382a685a3001c16840bd800e02f216dc00705b506ee00381ba8b13001c4aa4083800e020a2c3c0071df5044600381108b03001c30a4523800e148a2bfc00715a115f60038cee8ae3001c5ac44ed800e307226dc00714d9079e00381e68997001c6744495800e132a249c00715b9123e0038bf488d7001c437432d800e2bca193c00709250bce003884c8533001c5f54291800e208a118c00717a108560038ad48423001c59941e9800e2f12090c007024105ce00389dc8187001c5ad409d800e204204ac00708d5024e003809c81170bbc13d404b87da0a62024c4890ae101161fa84ec801f001c26d8c1b000e026441886b7027e124c24a848f00021fc40078049103a30f402285a5021614c2024c00f00021fc40358283027e11641b683bf16dd003e00380010fe201ac24a849318e21be4262809910621adc09f8491065a08c43a38327008a003c4cf8805151a0c1c3f4404788020ae2022c0070df2124c0228b411026026469e8830808b001c249849509b6208463883470032204c04c81511061006637c8de5193d004632484ff05e5003e6ac854c800f012443d8011000e003c04580190fce137c0038011001e024c000881310f600643f3804510160ebc5a34045800e004400780930002204c43d80190fce0b940618323000e004400787ef04ba022c43d80190fce011c40286c900960114413811b0ffa0dd42f68633047a1ec440786450521024e0078007002221ec04587f10032078c3f340198032022a023c87b0096011c10a40198022001c0078173003221ec02580470ab20854402408b90f6012c0228011000e003c0f4808b012a024c54a8011000e003c0b9855f003107a63f38645158505ce02480c306da21ec04a80930116012c0228011000e011c00781730cba209c61287e703d2)) (q (ReplayFast.packedGroup 6 0x9b6246826d07a50c4618885808a9f1ae42a7454787fa22641e582b8886b0aec15b861a861b080424141d780ba0c340eb4375873e0c641ba847c82331adc25d81190ce6372a08ccb91196a17a42f085110a1e3482024c11b0232164c2a387d70091034635880d087af0f5c1ee843516bd08fe11f8c528a9b000c5d8452389f617a2276c6dd05322ff427644f389f62ea2215c6b9085513c64ed84c5144113ae07b80eb0fe1092e12588d10f4913a604e83d689930c6c0b3428d851a26ea1c1c33507050a36082895d0002159c1464429851e2f1c5d0428d820a257400088f7137a351446c88990c2e26dc214898b00be1edc1468788885304144ae8001137a35142628645142a2ee21bac2990406001a184c7b90b790bfe0b281690c390a56331809283df07bc101809283f716d42f041b189f61342086c9bb020b0c244de810d000606c41dd83a30772226449788d9064612f412e81050f461ea43d7874d181e0dd4214811b136623dc3678971052a01544c5410583f612f408681b1074624bc19183b911b20eec44c8003061226f426489b70bda08f4274898b068615740a682ff18c226cc3c38115102e15340488505020913a60fd8055099306c41dd88990d9e36d2258c4fb02131324268810909e507ee25e81b1077223641d1892f0776226408689b7144a2e141f080db117207ec278840f09020c045db448f93ca2dc2230c323000629cc25841b1861226f40d88197081e11844978425128e36fc0d88197061226f4230892f084a251c207817303d637fa230c6b118d506c63588b470362262a17fc4e9181d0b3619282cd11ed06c644c855d14ca26ca086c913080e187c322898b12260ebc6d5810d08fa103c0cb88990aba02e44d9410d821a251c30f89b70c8e23643178913075e36ac02c8309137a0c040b988f704720bfc24781b085ff0c0414881bf148e06c6275892e821b187c322898b0c8e244c1d78dab07f2118419b82ff03620d9401b852302e628240f5810c8a470fe423e8523013a22642b282028c3f2ed448943098d622964365862f0c8e0ad432288d913160d0c4db85ed16de0eec1d183af113224bc489805f04ba15741918c61096226cc08a87870a9a1ebc40b86a506110ab603882ac814302844ae403d811a00f20cfc4fb0846128458c819e8bcf080c0f785e684eb16d413a45f1891617c20e4c46f0a1e072218fc8931092223c440888911360fac08e40a7814e0c7a2dec0a70b79028e05380a28b2f029c2cb411d814e0472025c0a70095187605389ec890f029c243442d814e10b214ac0a70529186e0538a608c33029c3e245f7814e1d722eec0a70eb1022605380888b4f029c3f14593814e1d222a3c0a7159510be053842e8a87390c4dd44eb8656109412e8c3089d329c40a644e7818e0dd4611888a8217060c08543298b4e0ca2210c57b08410ed62e0889a8697221404c88ec858b16ec2a3420583de024a0ddc4fd040600120cfc4a10991041e37f85110b26178c0dd852f033e160c00983390202041c1ae81bd02fa081404982c510c906562878194839312842a3419f8bc602cc2f040b98d9e3272053c9ab014e072405c890f033e0ebc1da839d12b22254000809902f226620cfc1c90172243c35c8a65014f26ac053899d033e19142ac8986833f26ac053899d039202e4487855b15d20ed444a40a7935626740cf80a712b2072405c890f080e0ebc1a5889504022ba4002867909090d2e0e480b9121e25641d786b90dce1a6c5a08b910aae2662053c1c90d8a02e448786b909d213ac27389ab000213144d78a6b0e5a103c53d8c871256225408d806b04ba0d2c0538542883b2e442f084fb0cd632d434f8728833f067c4d781c90172243c35c89ab0002256420383af0bba1c2c20e81c30bed17762ca85dd0bee173a0cfc1c9133a1b1405c890f0d7213a427584e70e1a26ac2628a7b1a76321c4958959112a046c035809904ba2664053819f0a86250c208834a8393072448789ab0c2f1ae42bb45fd8b761ca22f3c09302e6127c33d45bd87da16f22cbc6330b2d053631a814c8b430edc2d042d9876e0b62067c437019d169e1d085a681370a0c04d42478506091a238c64908e117461db85fc80731b0c01c43db87420f6a003c39f000d118e1f784628417023c10542078ba2081a104c5d10411140e2e885028b9717442e545c98ba217222e6c5d10b9900162f380048bc7178c00245e18bc200122f4c5e9000907fe0ff80048407080c00241ed83da00120f7c1ef000916d62da80048b2b165400245938b260012100c20100091406280800489fb13f400244fb89f600122eec5dd000916fe2df80048b6f16dc00245bb8b7600120fac1f50009168e2d1800483f707ec002425b87fa0c6412d46158d4a1bec13a43d388de12841e941c9839226aa2cfc2b51b8904ce23682b50aee0ecc34981330999072605c84bc831328946498090817326ac1a486b10c2a0d0c4c380b9112a15942b1855d000a26644ce86cf0a1e29947438dbb135e2dfc00083a312b102e64d586b10c3226ac30d8615130e1ac405c88d5077a29940c4899d0aaa266205cc61b0c2a261c4d586b1017226642aa899d1cee072205cc9ab0b3e02e431784e7000613ac4d586b1140e24ac12e860d103e1eb41dd89590de2185a30dc615130e0d0c4d586b109d6) (q (ReplayFast.packedGroup 6 0x2b9c03489670002276c0cd836f096901a62348571096a12e420387ba8063238c2348273004a228c01a8967073e15c418c8995055637640348565006101a60278ba5049d00d6000806b13b500c6234804f04e60e7c18c837515ce14ac6ec82e108ea20841c884ed0a2602d42a28004804b238c012827308d203ba012c8e3000e259c00089db004a14dc1d28345006200d44ca80730c9203bc1378069016e02342278c8b02421a645ea8553105e26ea05bc64909260b6c04980b7159d01a64718035132a1924077826b04de009429b8345000e259c00089db074a0e0c05e806901260924255801080d30cd400389670002276c1d286d700c21aec04181450df20baa01ac8e3004a14dc1a2883f0063009429b8345000e259c00089db074a03a44ca80350062001c4b3800113b61b5c1d286a717aa019c0fe806904620e2c395812d052903be00389670002276c1d28a27191608c45ea838b1bb204b424940e98c92049201ac9d31202001c4b3800113b60e9401a803199160c6c018403584a600945d08819101e001c4b383a5066a2f541c2803500ce03a412081a3137502de27f8c8880cb12d41fd403d87360e0c00089db066a1b44046812d0a6a16bc01e403581e203bc0ff806d011a0194000891f004a244c29b81e9092614041a280b7006a00442aa890c81df000448f86d701e2322c11886a70e561cb42df829480cb03c40948065028603bc2808b910bd103be09480ff01de202c19f812a80cb04c409480ff01de202c19f80fb01e2001c1d2806502ba14d40f6869b01262a1c20683cc826304a407f80ef10160cfc036812b9916000448f4129825203c40338073172212a4296412981e2001c1d28d7b02be07d40ff80930d6e2e444b6852f0d3e37f455441218d5a1a7c090412580e606c2078c91d01e214746d58d388223004401d82da81e300942a9891281d303fc0ad409b9b2a276a012c3a502521b740988af9035600945c1812b064d009609486dd03560e940988af90922049407881110f1a053c32d876304e60d0c29a80b3019a094c01281c1052203a404d80010416192c375420b923a276c59187271b0a274c105862f0cf5082e2f6832500060d0c256860b103e1eb41a9822b0b1106ae09486dd03562e0c34b851516fa306a0d5c02501e20e9409481110f1a00dc3b18273038216241a14111804a04a409883a5070232ac78240f1804a04a409883a502ba3674039806d1e0a1d8c13782730126073c1a18c1680cb01b40ff815c804b04a401283a508ae1a646a38110804b04a400e8131004a01940748001074a0e2c13784570d5a1b740788af91042276c0338ca10222152c0ad85c717f61622074c00702520e9436e813115f206ac409820b12ae03a407f895d00ce05740888cab038209bc049855f03fd044609883a508ae0094356811084170e940338be901d200dc36e81310416115c356854b03861622105c3a50522117a0d5c00703561e644b341ab82520e9457382730a2e04461a18b8281d30e9436e813115f2001c074881306821e32074c131074a03a204dc00707c2026c2a7809b0dba04c400383a51212000c0d5893d125a2c8c6fe81108357026c0038ac881370f8404d83c907ce0f9455682471151026e09883a5013606ac00084f1164623aa0d5caad0a521b741d28131125a11146fe809300da2c8c57c81ab0006082c0aa82190002230a10cc3a50dba04c457c800109d506ae45587911dc9026e1f083a50dba04c457c83ef07e6026c55681ab1bfa278c3c88ee5012507f615782a90dae0c6c3fa867104621a9c39541e78d722efa0a2c6bb03cd04a60948647138904a609483a51b8a2712094c00712be00044e34111888a024c036820b02b900c60ff85010bd2168c0184069863607fc280803310c1008621d8068800f097c0888007028a265401081fd0579044614180070252213c48e89d3022217b40a2899507b62714039822b118208646c2829b13762fec28380e7054a05643d182ed13b6154c21e83108537001c0a289950a3a00840fe82d8804305144ca802104de11c210cc129000e0e9410c805710420a6c01b80210c1237f214dc007025210c4141884f028a26540398bfb05360a961d28ad90b02055214dc145132a0f6c4e28ec5062108660038145132a07f610c8470825305144ca83a502522b642c0847282b30c941774145874a05140988158834717b43188c68828b0a6c09683a5028a068c2c0826f0b0e05140d181fd05320a6c0a185b9040204a400383a5138a0a940908b770d32015c2988d6e854b12ec34885530e9626ea0a2c29b0976001c016806d054a051414c84a517aa271409086910d3e37746b744a58da2251434c812083470a6c0d18299094a0c420d1c1a3094b0e94569811109760d0c41f41a3874a057c14d812d0afe0dd428085e9034600c2188c3a5025a15fc186429b874a056656c858102ba001c1d2829b00da0a641c54007800e0e940ac831102b9012e07a804a800f001c0ac83a500da0a7c252447380e60572188c00704de0c42003c159000e0e9430d857f08e601a2188c12d070e2d74049415986221682010c581074a174401081588c3b15cc2e442d980c226ea088c11105b1186e1d282a90b4201b4252456783fe07b404943cd8d6e0f32185c7290e5a08c410a82fd061513f60ff84fd0009) (ReplayFast.packedGroup 6 0x156c1184247844a097410c8637132a094c31782c3091a1aa425b824713760b645074247844a097410c8637132a094c31783b307aa12844e282c30d46122c3948553046316dc60d422584a6097411242198c5e0974129821913a508b62b0889e844b18bc10cc3b30999084e04c889e816b118417387b0815f19ec28180b5011e02bc105cb2f0501081603588828407168c45b41fd8ace00120fac32b084a09a20f6c055123906ae5c8850f09f609d42f0405580aa12ec35881bf123e000448481ab110e07b44898c6b02ea15020f6c05503562f9a0f4c9fb0345077e36387af102e18343058655197e333a0e9c701086e1caa06ec72f01ba1caa0dfc1ab110e1ac45b78265037e231a013c6cb0aee0ecc26a8693004e1ca20dfc6cb037e244c69b80fd189106fe48c86b1013224241d18069120a08e402a857700be05020d5c1ab0da20f045be41ab878206aa0d8c08d03d607340d941ab836224140d5891f1b9619a415f41ab800224241dd8ae9035610946c283fd037719d415341b19232103c0d5891f098a372c09f8b6f17b6231c48281b1047201a20d8c055081e18bc5b783bb121204fc5ed88c70aee06c448a81bb16d20c1c03441bb89760d0c3c387890f5e203c11281a3022a293448941b184ba01a41838239085106ae02a8001121239dc48a8555032d01564868055121200041e08e648213198c33d82f10e5501564868055044e0b9444386450d9e11b4365864f122a04242ad84fa833706ec109417f8d9e1faa0b3c41700d1056e06d8050829f0ba41714031806224e20a2c3ed0de6362c07a82fe80cb123413b804f09820192098c1310286259c2048236828704c435b85a500560bd459b41399c5e234a098c10d12b904ae0128938824b106c1b940278b7612d200fc01f004e0a4a090c11b0a9901ee197807a816302c423e41038402148a06ac4fb0bc1034622a826c817f09742a640bd856a1842034c069120202f42b2855b11e206d447c40bd920212f44808069017e1a6c36788f9017a155c47b40bd817a01a409f8b91079a2d0406888e6817f02f448086b118d623a437388fd00d2035447883430aba02fa06ac901017a0ee446283af11ce08f4034813f10a612ec2cb88f70c2a03441e640bf920223e405e806901aa30bc05f40d5897601a409f8901074606bc05fc56311ed02f648088ed00021314034813f069623dc35986e7017e23145358b91079a02f4473835d147501a648086b1110a040c4428901097a1ac403488f701aa231412e8121000223b41728e7711e223e416488fc8243221448084bd0d6201a447b80d5118a240c2628dcb11fa32dc643864507c2239c30388f08207281c4744069910a240403486450ede03f62cc8511196903c62cc8b3080d324043598b1100d2372a06ac9010c8e0352077cb9119690356576890081a31c1c05e88c512020f8444280bf11da0ff420483b911d622a40688d5f1205034606d81d30da21b3c47488f9084a0b0205fc00101aa240a05ec0bd097a240205ec8fd0e120f8463688150f5a02f465c88a911d6102473388ec817b23f451288e91822240405e8d8501a223b4031835511ee036c50e8884817b30441a64069800223b2025c0bf0236143201ac07d00f20cac02540298cae0aec32987c304d100964718035005203c401488e3006a009420381030077077c451402991c600ec01a80bd005209ac137839f1856306404980b3015601a4324858902fe093a034c39f087a09bc03480ef1b2a0e22077c9950ab2271206ec6ff0b9100a64718025006202f401a803b0052228c4dd891d04de0e7c4e9809f08120ff446089011b0a03f44ca80ef02ce120c04981c3037a037207ec0db048205643d489fb07fd03be2648298813f08dc4dd4029923a09bc1cf88a31202027c034843d0051027e04f8389183617045e1409f81c203f46c28901013e162c460826f073e276c014856f090602cc04981bf0386274c2f6824102b2154c3d189c505da1b74282854a813f0c943178649132a274c2f6849b01fd00a64ed80fd1b0a162c46083eb10f226042078299013e1324014899480d304841028482807700d4018802511c603bc48e803b1376150c034812b086236141928299073e2d944e989950bda18c4092412b873e0e3436e89c50253155c451406981de00ec48e80250a8626ec4718035073e02f40188321067a2f546c28dd900d2265431789d30bda049624d890101ff0fa4120846680d32f543248dd8807703bc4718035073e02f40188025114603fc1c5803b024a0d0419f8bd5025204d42ed8069090616941038b9082530d041cf838b045a120a092c39f07160e342768483045a04a40df86b7024904a61cf838d0d3e0e2c35b80c11b1e0aac15484c70a6100ee1cf88a301fe2d941cf808d07161adc092838d17aa308401d89a500d1049634f86dd190204e40048ddc8243080c24140ff923a0e7c43c8981081e0a6421e8431013e276c6c28b650b1608dc4ca88c107c22404014c9d301b60c942f682410c620d4c01483090f4503be471803501de26ec203810281df009445188e3006a0e7c077884f15ce316a078c40706e903be215803481d307142c140bd91c60c6401ac025114600d44b340b78076379a034cbd50a6600dc500403191c611a4027827300620cd41cc85691bda124c155884f0182))))) (q (q (q (ReplayFast.packedGroup 6 0x11040b980cf12520a0c04380950535033e322844c810f1b2c39581d31b0a103c2208173010e06fc57a804d1252022660787b113ca059c00c40878d961cac22081730e522bd40268d450d6a0ebc1148929012a18745a0405d9382157444f404d810e013400c805d07720eec1d1804d097611dc0b980690112237c5f9826a81130a141d983930969017602686cb00320c7410886f90e5619c41fb8a52809b033c02e804d011221f40828555126210f414a80dc8113022402e80cf0d96226c50d81928113017436582bc809b017425d80cf096a06741418285021e0224026889b01b60a94272404d819e067425d84b505060a1402e8089021e03346308115047a21f4082814101ce01345a588ba811309741918637047a323410b8429103e103c18087ad08fa0f84512405d8976033c25a819d05060a1431b823d08b21c341dd818f06460974630803f057e226c64682170852091408f881f05be01743d6842d082e022215fc0cf033a12ec25a8283050a063c08783bb0ac6036c08282a5967209d20c7c3bb0746033c498855d1111033e5b783a30776063c08280cf0ac62222067cb6f07460eec0c781050936089c25d86cb012a11dc0b9806908f2171c067872f1b0a0ecc2f68539054a038407f420b84160ac20cec22703390af650d82ab8ac6041214ac4db1621067646d855d1106236c43e81938aaa041204ac095077605fa04ac0190d9602541d781bf052a2124441819d11261914581851b0d2618cc6e18193003e13fc5ff419d852a02541d781bf00320db40c78105033a0a96441810f01ce1be435880f311010a5604a83af037e00641b6818f020a158c1b6818f020a038414a8b85030a1e8c3d78132852b06d4469418581c237ec0218294812b006404a8184852b08f42cb4185837e0db40c78105030a220c37c86b10a7e06d407988931102039c0874185837e0db40c7810501c214fc0da806904820a5405cc1a313fa2bda04ac6b50171006600c80879a7606fa00cc18511be021c04a889f07ee13740348bf3003224d412e826b1322078c58181051382046c29d426b926a0a94191889f029a1e244f28350830b1b2c0c240878d96021c46f818587720fdc502408784220254141818507660a6c0438c4c830b10f449a8283086e3614195840f16da1ec44f28185075e06fc152806917e60fa41aa41858d960fdc37340958776167c2fc83e101ba103c04a843d11be24d40c2824f880e06fa04ac3bb0b3e191c04a4185830a09aa06ec3bb0d96093c18680971b86198c3498e7701b90a961b686cb0e1a395444f81791382157469b8990849f0eec127429b850a149c25a42959126218c2cb88d282230e8c5a34011811a004408884aa84ef005c13b4293924624bc04c88888427084c4db428981922222143c599001909de00a800d001d09d645a83331101003e0078826820f16dc08342138426258a139ce0b107909be36a85fc80b7016c663426d8f461ebc2a641df83be1e8a135cbf100d109a60ae80c102bd007e12e8091047a207c3d687530f1e007c5c240a3851a244a00fc01f0145093e2c0848281130224187424391460ebc3f541e984a60f52064c8a3019212f2079c4090ba5032645180c9111a0e8c3f540c991461ac4632889f000229ac452824f1106228c60a8269088e37ac39686550192078c44980f30d0212bc1da40c98d62000453588a50486220444c80c900c62c0c3d481e9112509a644f824f1106399c445424f8dda228a123c3cb048d08c610e8420843316d42f141d193fa105a02cc231114a00044468219048e221c12783e107fa222c45186b100b20e8c1dc8889110610940e8857680b308c44528001111a086412788a3048e221c1fe888b07c21ac402c822718d6220c444842503a1097e35b80f084b313ec21185e6849f08644bb870b0d62228a123c977168108c610c86810b6e178434085b70df21c343358729098a228a10cc5950d0107f6120806881ff0c9407f419d8766021c340417b8b562d120b6c4ff00de134a094c4fb03f901062b081048073275400089628047097425e8069043200e4011891d13b600044b38407078232a2011cb9313a600e448e821913b600044b38407046e04a46c283ed0de610941958637132a1b0c4c08289050e097412c8041183615ac2ca85750ae605b415d802318a20b5c03f803509ae31543cf88410e45008e3ca87af004604542848f0c82db09a40b682d28253060c01c891d0432276c000896707f20cdc1e086fd046e306c0bd8579181a0f5c46b819d08660da41d68c73058d00e64e98637132a08644ed800112ce260414482870c5e09741298041064604a44e2846f07a6128434a86a30d5612341ea865516c2076c4dd819f046216141a788c10c260fd407387a30f561ee4525874f007236141fe83dd0af2083201cc6c3084a1bcc01a80390e4617540cc42318002259c4c08ca907c210241fe8a25046223020edc48d0d5212cc0ed8bde825308644ed89d3064600044b3898105120a1c0208129137604c411b88c107c20ff430982319b0a1e8c3d484250f721e6c11841298432276c000896713a618dc4ca851d02523b1427d82010bd2165460d4231806a0b5a112c017001a0054248419b8dfe16dc0cd421984ba122c3178253043218dc112899505860ecc35183d50942271412388a30e52) (ReplayFast.packedGroup 6 0x19f400c802b00be1ac413284bd0bda14e4083801511a6126c02181fd06ed010e01f86b104ca19f400a88d3010e2bf200ac01900561be4083805f0cfa1ac413284bd0a7200fc00f813f0d96005411e80a700860252043c01f05422c744644015807e147400f867d002a157c75b82a11251017e01f80150cfa157c4c8403f80be1acc00f85770d9600fc23d81bf0cfa26441a180150032021c2ac89c0810f006c626403f8d96007c02f847b037e1acc2bb8a1d173604fc33e8019005600fc431892902d6234c00b8bbd0caa103c20880870e5500fe02f86b3003e15dc365847b037e19f41a18a1d0032028401f8931003631f201fc6cb003e11ec0df80a3047a1acc2bb86e30c5e04fc00c802b18c2043c125803f0176044c3808111081e106420d872b024619543b480910bee207c3c781d6814719f4359801f0aee0d0c365847b037e2e6c00c88db003632c2050c5590029017e00f86cb162a006405188d9014226dc11e805f125e358c3d187af026602ae051892f00df0c8c731405f8cfa262c00f8015054215644d9404d925226444c6811b04ba09b4512401f8cfa006401586b1003e044c02f804d01fa006413b802a80bf100c28f809902f5013625e8019042617b4015867d019e18c4034801500be01346a2828d073a081424d8b810525017e00c8213097a00ac33e80cf003e044c03480150d963bcc02f81bf035208140378565113101be04c86070511017e3b888091871013636581bf03520904026806b019222643028888809b0a0c1df85650191007e358801900561b2c00f8d390192026402684bd11b2026405182cd04250136358801f14f61ac400f8d39003200ac36580c9040a06fc00c802b0d9602f433e83e3064a01a409c863500be048200fc67d003200ac365870d003e05e402681bf017a0f8c0378411015601ac449889f00d207441ff40ab977a017602e899080df222449a8e6700d50136386801f02f219f400a8019005635140348617059e081413a81dd1066009e49485651111007e00a801900560a4c208832b097a009c6a28069051a0f9404c82050bae007a013c4bd003200ac1498411037e0f8c013889900d62ef41094027837e0064149802b0cfa033c0348213048218c424d85ed06ed007e5e58a0c802f18cc00f401580321b2c00a864509f62d3c57486950d261ad40848017004e01342dd85b717520c6c05683bf09a20d141d98330809b1b2c00c801509f62d3c34986450212009c04680170d2e2ba40f185f10e5a001405584d109a612ac1a28abf00120df409b4027812616fc1858004802f1b2c00a864509f62d3c3498109002e009c04985bf0251009e03784fd09a216ec1a24017802a191457483a90f322d3c349869503c6006436583b30a160a7426c82fb04f61144168800b095605b200ac019005601340df8b6f015e0a0c00a83bf002e111c6c280dd0c5e009c44f899100be01a4090c235060e0a5c2478788804f2dbc0268019015e0a0c00a83bf004e005c2238d85037e399c01540dd96de013400c80af050600541df8027002e111c6c281bf00561b2c37186b31cce084a00bc6f90d96005400c80170055033e44980991315005e39685b704ed00560578b6f009a06fc00c802b0d960ea401380cf002a005c37c823d0c6a069c395872d0caa16dc06e8c7d1d2a09740c4845b0851005e36580150df21cb42db8c4c802b1be43658017002904465de810787de01a200bc5b70e52198c2b385950bc50056207802716de0ea4057804d037e006401581070a02085463e8c4d002e003400a893f1779041e067802716de0ea4057804d037e1b2c083856705220bf4224867b0dc23292083c40f000a16ec62680dd98fa0c8c10b8e94819f009c5b783a9027e02bc02681bf003200ac36588631252264411e86330496007c08986550e021ca439585b7081e08545de81ff0a020fc410185e8815f2dbc00c802b00d602bc46983bd112502be0138b6f003200ac03586cb0e1a02bc06783bd11b21acc6e58e6f020e037439480050cc6159a083c66f0e5203762db8cb0819f1c3444c8443110502be5b78019005601ac365870d0686155405783bd11b60b142dd86970d4a1ca42a48dcb0cde052c00240af8d96226c44182c50c8e1a5c371409584ba077c6b140878e02044a026c6cb190e1ad400c802b0df2016404c828d14360f3408383570419006637c80af01ba06fc0f1810505ca021c00c831d042205cc365872d0b7e180c18c83b30caa01340908089012a08b2057c019063a1b2c6e18251009a2f8a00cc6cb009a0064057823311a502be3228dc503c6041406782e500320ee4044c56111050066043808903c60b94088810501ba06fc00c8b03011203740df80cf03c6041417280870766195402680af0243078c0828111106900661d98655009a006404a83c481bb1ad41d78228819f1914365819b09e502be00c80958c660614424801e81132dbc141804d074624a404a8087076601341d1892904ba19544c680890f6a1df4048801881130eec1d78893024206fa043c6cb1b8601340e98af50e5636142078441042205cc0678929010e0cac280867b0c8e0ad400c88d301120ebc5b6827f037d022602688d303de0224127857c810f1b2c3958211088205cc0678af5009a021c46983b90c8e02bc2cf4087809a2bd4365872b0422)) (q (ReplayFast.packedGroup 6 0x17b4176850703f6271204ac0870df6165402e8b4100aa07b400280890a8601a44e98241137602540288af70072219c49c4095810e165402e83fd012213ec37d870b0d3201a45a081ed000a274c120805f0f5227ec04a877b07fa0014317863311c60c642648a7f0ade0bdc27440958122022400289bb00aa01640cf8c5a8123015402c80050112098a02ac005010e165402e80890402040c02a8dc88113017404385950112040c07e40898112017404386fb079a0ff459b80390d6e16545a08069000a01644e981ed1b0a271412080db02b21ea44fd855d132a148c078845304b1022635b80870b2a06ac0ca405d80be0124002805c810f001460d40778bde17ea026c3e1081201344fc405f8df2001460d85b70b2a107406a85e1137626543358555000a1be413789c480bb00044b34041881600e200dc00511c5003623784a10082006c006405181ce014202dc0fb007101562ca8218808311bc020404d81b600e2024c00513b5011e324844c8087143c259404188aa01cc06885f3065900e600288c0805f1ae4023402b80160982013c699121500564fa879d08ca314416b82d3082a104c2ee807f05761862002c015004e00ac0008043000a22941b584c51a6e183a013c041004e147422c8142804f0104359851d009a00bc1d78055000a00e4013864509be372c03b8049113e01a42a383f51b0a10945de4049809a010401384df00ee097401783af00aa0c8c35984bb000a0e8c02e80030086036c2ad886d12ea270411e85ed0c662e1402f8c030f461ea440b874d00d20b7411f805b009101de017800500821acc1d1805d008622242ad8930804f001401783a30086009c02086b3000a00bc1d1805d008601dc44f8565132101de01783af00aa0c8c25a80410d66147402680030086001400a823d00ee2294424888f1136224c2d680690a8e0fd43098d85023a1e8c37984250f5e0ad4525872310aa19540f440778ab615944c6403980821acc002802f0746017402180391101017e01783af00aa0104026864509be17b412e80bf068a18cc05a405d960605d2020c005020a010c0208553113606d431f40418082010a026c02f077200144418043009a1594469404d805e0ee40028883008601343598b030609013601783b9000a010c0448104808701a40028015008600ac000836b098a046469b89968087017c25e80430c8a01740da8344808712f401783af00aa0e8c02180050686013403b8087132224a44c68185035e0412043c04d005e0e8c0218005010e0f1449881750555021e03b804d097a017c01783af00aa2fcc0018043000a0054191825d029a1e1c3c487af13ca021c27289c709ce1ac42ef4087805e0ebc02a832306860e8c0218005035e0434070835080ef013425e805f005e0ebc02a8bf30746010c00288df1192234c46d86b102ea041407080b8809b017c0218191000a00bc1d184bd0a6e0ebc02a8459008601dc026899112520fd40c2813104e901de2ae804280bf00bc00280150c8e0ee40158001083e0daa02ec005002a12c2021c00500b100be5a3805d02fe263402e8043168e0014449802f00561fac34f80ef0aae041202ec02f0056010c5a3800500b21fac34f80ef0555010e017802b000a010c02e822d020901766178043000a2d1c02e40438086017c03b802f005604146178ad3060901de017802b044e010c2af8b4880bf010c017802b000a089c4414043841e00bc0158005008625dc35880f30a7e01a411c8b471126157c44c8547185e36141238055063e1b440644043805e00ac0218c2f0081010e2b28ae90c8a08ba01fc9fb190900e62ad88ba805f005400084c5000a0dac7128997114a159408c400987f20022002cb1d000a0b94322802b00021ac46e5401f823e049200cc0df0f45002604882a7063a0272002c019077600140048b9d005e13142078425012a044a004c0190d6239dc75b8008803300240028015005600e4000899711ca00642af89bc8033000400a8997098a11ec25e8055068631840838115144a29343d189c7102e3232004c005002a00240158039000213144728c8700aa12f401580150002265c1b681070232181c0554009800a0db400a83bb04022ba4021830d090a00241fe8c1280130eec5748043061a080402f800506da06cc004817f02790026004807704d1001600f8019007e0eec1138ae900860c342078197010e007c00c803f077608041138ae900860c3402f80150a0200142f485730b9e39dc15083c4810f0a64494855512620f1473b405f811a0a2a021c20102e619e40d88004807f006400a802b0002131401f401f802a007c021802b000224ec1d4853e8087007c1dd853e803f007c02f8043044e2322021c2e50da2001c150804315fa234a02fc01f002a00ac00084c512763bd4472401f803e044c02f800100560eec04383fd03761b92043c05f000200ac1728086812b0ff4048c47f0bea0a9a02fc015098a006401fc03f00be15544cb401f8032007c043c6d10d9e24a42ac8930803f321c02a801f00bf0054021802b000224ec50e89bc80872e74082401f803e18d42aa86b1007e000401580691cee270449885ed09360ca407f840901ce22ea01fc01512760a844e3401f803224a415085531319006600a82e5168e00ac1d4800112750056365801f002a321c0df4015807e) (ReplayFast.packedGroup 6 0x3cc097400f8116023409f83390676003c04c8287017102760028938811b04fc04583390676003c04c80b90d5a1a64578408b80ba07b2042c109025d01d618e8482809f03ec0244043866a2f72018c11d0236024a017c0f3021e04c2011cd8507d207b2008c087002203fc5358109025e04740b9811b012600bc02485730af6044c02a8cb51d6d004604380230022101c03483fd0062108c002804302e600bc33d8093009e01d404683d504a609c40b0407580aa001403a827109f23c3203ac42300aa001478684a107aa094c0b0404f84f2130421c82ca80871bec0568055000a013c0e681c5008620b428a8f0c809f013c28885150275013e04b86fb004602b400880310846015462c807502760214027808b0295023625f825e8117160412f84c3097e057423c867a810b28bc09b404f804600c421183d504a61bec0568c5900ea04ec0088407028601a41fe800513a603d447180ab009e0f1c3558e1f0192027405140758b861422011c66b0045010e0e680e8804702b40088407028600c42118055000a1c14383866d015e04d40118151014a097c28884a70216146406080c5008604cc0468c59038601d424184d107860e9c2518394804704d4057866d00221c1c24f80ad02860ff41f08031000a02042c0808502a2097c4358497011603d41ad89d31b0a238c49c802300a504d605780110e0e1c14056840702860ff40188423026a35c409bc0310ae2015409b8055029700144e2855b019d04d62b88225074e128c24e851108e214bc35780c50216002c1a340af800a01540188423169a128478640ad8e120042045c4cb0929004601880110942022a008c01108de022e070813a802300c421180110d2a0f1c070817e8023021c37d80e100621c2c02f85750ae6060c0088185011604ec2848135070e0dfc0b9847c811700c400280e10846015413d808b011e025c05780ad090205c40a584b31e19061624682208023060c04386fb0e1615cc2ba80e1006215c413880110aa204ee0028f0d00a9004618c8bf7002216c40494011811a00441db813a83070384018842307aa05fe3358b4c82fb39041e040ab93a6238c6c280ab127105864e988e31b0a24e405581ec8243001401d41178ac2033a018c117006203d60f6840701c100c608b8055000a000c4c0887913a6265407083e107fa01a40a18d8504820c9409080890062021c309856b084a1bcc3d187a90f72292c3cd81f51b1600d407a82bb056e05840b2816305ae121c41685a90e46336c522858f0ea1048608b80e107fa3614192800513a601a412083e1132a015409089390aca228c0bf83530f5227ec00289d302fa021c35b851d0df623d42d982d882ff045c066817a82fb1444043417b800a29da090c0e107fa361419280690482050c1f0800510f2184c03bc4250de61e8c3d487b913f6362c07a807702ca05a42438600823f07b42038cc2822f035402a80051d9504161db814d090901c62af8054805f108c22640198c5e040c08b840f000a24e44718047132a01c4043806913a618c407f80490ae6044c01784b503da179400c846280e300144ca8ee70211011e08f8493000a04840498103022e011c03481050212021c0bd89d302fa0ab4140800b02fe07b4120807082ff1004179802e82fb08ac10e80711b061ae466f40718bda01c427f893903da118c3d489fb17c105ee10f82c704360ab2029c23d00a635b202cc059158d04de2878043039217fc0e680a5026d05e612b82fe82ef04340974175830610320b8c183040d05b60c18208810b060c042416b830605f201cc1a50071059e0f2803881ef03dc01c415b83ee00e20a9c1f1007105360f98038828f100c01c4143881200e20a0c405007103ae075803881f303e401c413d82ee00e209cc171007104de38685ca82671c342e640498e520122098c72d009104be395804882531cbc02441258b8a0122090c4490091047e2258048823b1104024411b887e012208cc44f0091044e2e08048822310dc024410f887a0122086c663009104261d98048820b1c940244103888e012207fc48b009103ee36a804881e71b5c024409187da024201ac3ed006900a637a8028814f026405340bb865602ea00fc6c9003d03c62b1818481b3000406c40ef800a32a2023c31b008d0386002823681bb1aec0dc402187420082035ca9908aa2f5a02ec45900ba037404c80b915fe3614000804903c201ac0348307020e038423287cd13ca0f7c06f40e18002012437c806900d6103c14e815301bf00144e940dd83c20004024806b00d20c1c0838039008a27a43e78465081e0004024806900d601143d489fb0df20014787829c81ab00144ca40d1800a21e2067c0051145031e002898081630e5c19a81f901620e3a05fc073152e0acc2bf81eb025d02f60838d62817710441b840a98152164a05cc0051375011606d8044816b06b401c4009875a0022057c31508fa02b624f82f907a902564e2855300a9008e011809481570fa404a40a382b607b2050c1db0b21027611b840703da01a429287a913f6274c11a86b70d5e26942f58146812b289446880c681230b5c169807f0869022600289950c6e274a02fc59d007101662cd803880ab024402f804900aa016404480051376021c37d859500ba2d040f68069012a36141f48cc10f46274c27d85e904b2))) (q (q (ReplayFast.packedGroup 6 0x26ec00980f1013a043c045802f010e19b409280aa802b0154001800714d607b400280cf02560484070804d0ab61e8c4e287af01f6007c51e80e50261004e535811b02ed003e02f80ee800f000c00383ad080e005423e85f508fd001e06f800f000e000c02a800503da035400983f50abe26ec07083fd01ae3612009c14301c23b2a007c00701aa006c002812b01be07b41208e0501be0c8c001800f102a1eb430940078026000c0028407000e0ca449c40078006001c009800511c60eb406f8a6b1682101c0438a110ae619540948015823a02b4018401381be000c003801303da0fd400d806f013a00540868a6b011500561d0810f01e6160403a80210125004e06f8003000e12ec068800511c600140f6814d027e050c1948939002e19540098481025205cc0928086802707b4207811100462ef2003c00300e60edc00383190c920074105800306320edc23e840700061e640868129063219241db847d00e601545678709010e0204021400f829a0edc0a1847f011a0412001c00306c5003603f84f509c5002e16a818b07a1000e02a800f00060a0c067855b01b1000e001800f07621ae4002800b002602e40808083004e0c4c249800d002a019c0b74015801e14841d886b914d600541b386a10262030c0af40158762360c1ac80ed024e06f4065400d89260ec40064013801601c406a400d8396003414f82a3002900360e581c102a9002e001800b017204040bd400b801e1924039805500060d245358283000a009429084010032004c28e802b0626124c0068281001612ac33b84d2801b003c32480730762003415781271b0500ae3248073050600941d8845f0416360c047809702da09a2013c10100aa003c1a48a6b050600140128521080200641d8808716ae12a4005824903ce00ac05b86a10cd20a0417c812e803b1de4105401981fe042402d804913e2073c2498093016209c40358502802b00141d886b914d60d9c3508ce100ce0abc0aa82a9052219c4097400d801e0ec4039864905620abc249835f1b060d6407681bd03860704065869f0261000e0f6805d019e004c034800f00aa037c0f682410506000c05c8005025602f43d489fb14d603840ba800d01fe11a4084805b0ada006403088f5183500361208283000a04ac05e87a913f6003470280d4801b17b40398649003a0d146be84ce800707b400180ff002a157c2a98995001a2712001c283018207b4073858d0482000c1f981dd017a001406380d10f461eac4f4855f0aa61ebc3a787cf01aa27140e3819900fa01e400e8d8515d602ec0b18165060602a200ec0fb0c9229ac023801f0261004e020836303da017406780df00d207b4007805500b20d8c14180050256118c3d187af004e217c08a87a913f6090453580b9003a01cc76289c501f6014c086801302ae03dc00f879280a700145358049010e010e0898f0c804f001420784111b0a051c5c982b9004e00f609e8086803b0a0c002812b01aa068c07f84690212016c2b68049081e00740e7885f092604540588503016601b40ab401d81ee03ac4104015877a0222009c15302ce024a007c01b003a04fc535805501be0d8c02e8099001e07840f683c10172031c068804100d2001407084011b0a00f449c80f300a600542878043134a021c1bd8113002604c42c1811902d5005606f863301e603842008d8514d601a41f98239060e021c2b585110d5e0dec009822314be0d7400a88f480a729ac1b181e100ba0f0404c80b903da01a407084011b0a003c02d840f04aa0354050823a807b0c1c0078a8d082220cc4e282550142035200fc113010d007606780d1018e0d8c02a806303ba014c35c80df00d208e400e810101c2100400f80f3066a00f41cd878d09de052402b816b010e08c4416401f81c210046c2806507e60c1c49c832b160a1f2c3e687af0f2e269406e8087138a31442b5801f01210196262847a803b033c1b1806900c60fcc02a81dd00a6037c11c83070172001403283350736021400e8763081e094c23287cf0f160a3c319853c810b001404a4015802a2052032c00514d624e469680ff0212012404d80051785018e029804194d6017c020405386c601a4029805501be07b403180b9019e03840ba80e10d6e037c11c8a6b010e1c2428880650102029412f846b019a125c0628ab10341019607e808680c70fcc0ee830714d6018c073858d0f5627a43a787cf038e066423280c701a201f403c807f081e016c0db80630f5227ec3a687a3102e000c1f98239060e17b431980a7029e0a3c66e8179085d016e07f808480a7033c02980598d6e016c02c808680a7037c02a836300d207b406880b901d2032435886990d2a041c06f8a6b00aa1c1c04380651b0a0c9473380530212108c2708bc281931ac43488107060e29ac0be83c5145a029c4f480c881d3037c02a836300d2041c1838a6b00be1c2c0a38d8507be399c4f480ff01931f3c084812f081e3b5c2ec846480bf017c04340658206032202bc0f314d60424097804900ca046402b8b570b91032609e83d8818b17ac2f680ff0d5d022622e86e4804304b4010827d067e387a029c0df132a022424d80528183001409540b1821211a433d4063847a018a020c6b900821c2a057c649030d02b60b982668157024c0ad84808147043c07980b0811b0c5c018408b821e) (ReplayFast.packedGroup 4 0x4402a800f07ea090406880c7076e005c06a863100ee2bdc07180030de6037c2f680291c0a203454587b9079e05140c684990019005e32480af00e6143c5678345160d004e00281ed001e037c001800106c600440098051002b1ea44fd883c8027037c02a81ed001e000c00083630abe26540738241003604ac57b85530f4627143d781170c920c640018001076e096c0398471017e36145678253006e13da007c00f013a000c0008363002e004400984310029004e06f81ed1b0a008c06b400f801e000c000836302860382007c0b9000a005c0f6836d000600041b181430506037c008801304ba05340b086fd001e1a6400c840f04e6303a00cc48107b204e40b94017800a000c000836300360c6402a8143020a038401d401582861bf40078699007a0f62009c93901e2228a001c00300d1001e1d68141029a03e41b28e3506c20ce4126802d0066055405a80390af20602001c0070022000a003c0df00aa000c0098a6b080e028c0038015002e2d040028087013a15cc508855b0caa013c4e240178036000c00987550756101c051834900aa001407a8319051a11f4018811b05022d945f64015914613141214013802a07b400380df0026001431985ed1146011401f87a88027000c00a81ed000e037c00288a3028629ac00780e10d22)) (q (ReplayFast.packedGroup 3 0x20343d787b9102e01ec3988379079e318c283816309121f74091400d81be04fc1a4883d023d001e002800b000600041b1814106920f0429080068017001400981ed001e0344063800300020d8c04f801107fa361400680df048200540ac80d301c60c9400186f307ea037c1208c6d101a20543dc81d50f3a002c39c8c51056e16f42138592802b005406f400d83da000c00083630026027c1fe8d85064a1bcc06f80110bda26ec35b8055001e0fd406880c70256109400680cf01b601340ec88ef0f461eac3dc82ed0e9e07d401a83cf057606640b4858f0096169a006c00302561094000836300360c640f6832501be) (q (ReplayFast.packedGroup 1 0x2c2038561013d001e0038005000600041b1800b080e004404f80090652361404e855f027e0d2408f825d0006109419583ed0de61afc06f85ed001a) (ReplayFast.packedGroup 0 0x1a402a8005000e033c001800106c6)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2225677 : (runProg 6 (evenMask 217) (s2225677,get4 s2225677 0) p2225677).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z3 := (m.upC 0 0 [1, 2] (by decide))
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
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
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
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
  have Z360 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z441 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z451 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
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
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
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
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z567 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z659 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z697 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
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
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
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
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z865 := (m.upC 17 0 [16, 19, 21] (by decide))
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z876 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z880 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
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
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z993 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1013 := (m.upC 19 1 [23, 27, 3] (by decide))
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
  have Z1034 := (m.upC 20 0 [22, 16, 28] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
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
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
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
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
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
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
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
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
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
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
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
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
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
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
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
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1610 := (m.upC 31 0 [30, 29, 63] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1615 := (m.upC 31 0 [30, 23, 63] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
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
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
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
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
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
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1931 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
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
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2130 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2177 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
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
  have Z2238 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2247 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2248 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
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
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2442 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2445 := (m.upC 47 0 [46, 63, 15] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2454 := (m.upC 47 0 [43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2637 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2714 := (m.upC 52 0 [54, 60, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2919 := (m.upC 56 0 [58, 60] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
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
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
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
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3215 := (m.upC 62 0 [63, 60, 30] (by decide))
  have Z3218 := (m.upC 62 0 [63, 58, 30] (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3230 := (m.upC 62 0 [58, 46, 30] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3285 := (m.lowC 63 0 [62, 61, 59, 55, 47] (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3330 := (m.bitC 1 1 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3332 := (m.bitC 1 2 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3338 := (m.bitC 1 5 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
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
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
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
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3889 := (m.bitC 63 2 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 2 0 11 0 (by decide))
  have Z3896 := (m.pairC 2 1 11 0 (by decide))
  have Z3898 := (m.pairC 2 1 13 0 (by decide))
  have Z3899 := (m.pairC 2 0 19 0 (by decide))
  have Z3900 := (m.pairC 2 1 19 0 (by decide))
  have Z3901 := (m.pairC 2 0 21 0 (by decide))
  have Z3902 := (m.pairC 2 1 21 0 (by decide))
  have Z3904 := (m.pairC 2 1 25 0 (by decide))
  have Z3905 := (m.pairC 2 0 26 0 (by decide))
  have Z3906 := (m.pairC 2 1 26 0 (by decide))
  have Z3908 := (m.pairC 2 1 28 0 (by decide))
  have Z3910 := (m.pairC 2 1 31 0 (by decide))
  have Z3914 := (m.pairC 2 1 32 1 (by decide))
  have Z3915 := (m.pairC 2 0 35 0 (by decide))
  have Z3916 := (m.pairC 2 1 35 0 (by decide))
  have Z3920 := (m.pairC 2 1 38 1 (by decide))
  have Z3921 := (m.pairC 2 0 41 0 (by decide))
  have Z3922 := (m.pairC 2 1 41 0 (by decide))
  have Z3923 := (m.pairC 2 0 42 0 (by decide))
  have Z3924 := (m.pairC 2 1 42 0 (by decide))
  have Z3926 := (m.pairC 2 1 47 0 (by decide))
  have Z3928 := (m.pairC 2 1 49 0 (by decide))
  have Z3929 := (m.pairC 2 0 50 0 (by decide))
  have Z3930 := (m.pairC 2 1 50 0 (by decide))
  have Z3933 := (m.pairC 2 0 59 0 (by decide))
  have Z3934 := (m.pairC 2 1 59 0 (by decide))
  have Z3937 := (m.pairC 2 0 62 0 (by decide))
  have Z3938 := (m.pairC 2 1 62 0 (by decide))
  have Z3939 := (m.pairC 11 0 13 0 (by decide))
  have Z3940 := (m.pairC 11 0 19 0 (by decide))
  have Z3941 := (m.pairC 11 0 21 0 (by decide))
  have Z3942 := (m.pairC 11 0 25 0 (by decide))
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
  have Z3957 := (m.pairC 11 0 59 0 (by decide))
  have Z3959 := (m.pairC 11 0 62 0 (by decide))
  have Z3960 := (m.pairC 13 0 19 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
  have Z3962 := (m.pairC 13 0 25 0 (by decide))
  have Z3963 := (m.pairC 13 0 26 0 (by decide))
  have Z3964 := (m.pairC 13 0 28 0 (by decide))
  have Z3965 := (m.pairC 13 0 31 0 (by decide))
  have Z3967 := (m.pairC 13 0 32 1 (by decide))
  have Z3968 := (m.pairC 13 0 35 0 (by decide))
  have Z3970 := (m.pairC 13 0 38 1 (by decide))
  have Z3971 := (m.pairC 13 0 41 0 (by decide))
  have Z3972 := (m.pairC 13 0 42 0 (by decide))
  have Z3973 := (m.pairC 13 0 47 0 (by decide))
  have Z3975 := (m.pairC 13 0 50 0 (by decide))
  have Z3977 := (m.pairC 13 0 59 0 (by decide))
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
  have Z3996 := (m.pairC 19 0 59 0 (by decide))
  have Z3998 := (m.pairC 19 0 62 0 (by decide))
  have Z3999 := (m.pairC 21 0 25 0 (by decide))
  have Z4000 := (m.pairC 21 0 26 0 (by decide))
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
  have Z4002 := (m.pairC 21 0 31 0 (by decide))
  have Z4004 := (m.pairC 21 0 32 1 (by decide))
  have Z4005 := (m.pairC 21 0 35 0 (by decide))
  have Z4006 := (m.pairC 21 0 38 0 (by decide))
  have Z4007 := (m.pairC 21 0 38 1 (by decide))
  have Z4008 := (m.pairC 21 0 41 0 (by decide))
  have Z4009 := (m.pairC 21 0 42 0 (by decide))
  have Z4010 := (m.pairC 21 0 47 0 (by decide))
  have Z4011 := (m.pairC 21 0 49 0 (by decide))
  have Z4012 := (m.pairC 21 0 50 0 (by decide))
  have Z4014 := (m.pairC 21 0 59 0 (by decide))
  have Z4016 := (m.pairC 21 0 62 0 (by decide))
  have Z4017 := (m.pairC 25 0 26 0 (by decide))
  have Z4018 := (m.pairC 25 0 28 0 (by decide))
  have Z4019 := (m.pairC 25 0 31 0 (by decide))
  have Z4021 := (m.pairC 25 0 32 1 (by decide))
  have Z4022 := (m.pairC 25 0 35 0 (by decide))
  have Z4023 := (m.pairC 25 0 38 0 (by decide))
  have Z4024 := (m.pairC 25 0 38 1 (by decide))
  have Z4025 := (m.pairC 25 0 41 0 (by decide))
  have Z4026 := (m.pairC 25 0 42 0 (by decide))
  have Z4027 := (m.pairC 25 0 47 0 (by decide))
  have Z4028 := (m.pairC 25 0 49 0 (by decide))
  have Z4029 := (m.pairC 25 0 50 0 (by decide))
  have Z4031 := (m.pairC 25 0 59 0 (by decide))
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
  have Z4047 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 62 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4053 := (m.pairC 28 0 35 0 (by decide))
  have Z4054 := (m.pairC 28 0 38 0 (by decide))
  have Z4055 := (m.pairC 28 0 38 1 (by decide))
  have Z4056 := (m.pairC 28 0 41 0 (by decide))
  have Z4057 := (m.pairC 28 0 42 0 (by decide))
  have Z4058 := (m.pairC 28 0 47 0 (by decide))
  have Z4059 := (m.pairC 28 0 49 0 (by decide))
  have Z4060 := (m.pairC 28 0 50 0 (by decide))
  have Z4062 := (m.pairC 28 0 59 0 (by decide))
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
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4084 := (m.pairC 32 1 38 1 (by decide))
  have Z4085 := (m.pairC 32 0 41 0 (by decide))
  have Z4086 := (m.pairC 32 1 41 0 (by decide))
  have Z4087 := (m.pairC 32 0 42 0 (by decide))
  have Z4088 := (m.pairC 32 1 42 0 (by decide))
  have Z4090 := (m.pairC 32 1 47 0 (by decide))
  have Z4092 := (m.pairC 32 1 49 0 (by decide))
  have Z4093 := (m.pairC 32 0 50 0 (by decide))
  have Z4094 := (m.pairC 32 1 50 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 38 0 (by decide))
  have Z4104 := (m.pairC 35 0 38 1 (by decide))
  have Z4105 := (m.pairC 35 0 41 0 (by decide))
  have Z4106 := (m.pairC 35 0 42 0 (by decide))
  have Z4107 := (m.pairC 35 0 47 0 (by decide))
  have Z4108 := (m.pairC 35 0 49 0 (by decide))
  have Z4109 := (m.pairC 35 0 50 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 38 0 41 0 (by decide))
  have Z4115 := (m.pairC 38 1 41 0 (by decide))
  have Z4116 := (m.pairC 38 0 42 0 (by decide))
  have Z4117 := (m.pairC 38 1 42 0 (by decide))
  have Z4119 := (m.pairC 38 1 47 0 (by decide))
  have Z4120 := (m.pairC 38 0 49 0 (by decide))
  have Z4121 := (m.pairC 38 1 49 0 (by decide))
  have Z4122 := (m.pairC 38 0 50 0 (by decide))
  have Z4123 := (m.pairC 38 1 50 0 (by decide))
  have Z4126 := (m.pairC 38 0 59 0 (by decide))
  have Z4127 := (m.pairC 38 1 59 0 (by decide))
  have Z4130 := (m.pairC 38 0 62 0 (by decide))
  have Z4131 := (m.pairC 38 1 62 0 (by decide))
  have Z4132 := (m.pairC 41 0 42 0 (by decide))
  have Z4133 := (m.pairC 41 0 47 0 (by decide))
  have Z4134 := (m.pairC 41 0 49 0 (by decide))
  have Z4135 := (m.pairC 41 0 50 0 (by decide))
  have Z4137 := (m.pairC 41 0 59 0 (by decide))
  have Z4139 := (m.pairC 41 0 62 0 (by decide))
  have Z4140 := (m.pairC 42 0 47 0 (by decide))
  have Z4141 := (m.pairC 42 0 49 0 (by decide))
  have Z4142 := (m.pairC 42 0 50 0 (by decide))
  have Z4144 := (m.pairC 42 0 59 0 (by decide))
  have Z4146 := (m.pairC 42 0 62 0 (by decide))
  have Z4147 := (m.pairC 47 0 49 0 (by decide))
  have Z4148 := (m.pairC 47 0 50 0 (by decide))
  have Z4150 := (m.pairC 47 0 59 0 (by decide))
  have Z4152 := (m.pairC 47 0 62 0 (by decide))
  have Z4153 := (m.pairC 49 0 50 0 (by decide))
  have Z4155 := (m.pairC 49 0 59 0 (by decide))
  have Z4157 := (m.pairC 49 0 62 0 (by decide))
  have Z4159 := (m.pairC 50 0 59 0 (by decide))
  have Z4161 := (m.pairC 50 0 62 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  intro h28 h44 h58 h60 h118 h120 h126 h128
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u118 := posOk (f:=f) (i:=118) ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mpr h118)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u37 := Z1871
  have u101 := Z1872
  have u108 := (R u44 Z2223 44)
  have u54 := (R u118 Z2753 118)
  have u117 := (R u126 (R u120 (R u118 Z2781 118) 120) 126)
  have u114 := (R u126 (R u120 (R u118 Z2790 118) 120) 126)
  have u102 := (R u126 (R u120 (R u118 Z2793 118) 120) 126)
  have u86 := (R u126 (R u120 (R u118 Z2794 118) 120) 126)
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u62 := (R u126 Z3158 126)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2225677 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3739,(R u1 Z3 1),(R u1 Z3 1)⟩,Z803,(R u126 Z1533 126),(R (R Z2567 u54 54) u58 58)⟩,⟨⟨(R Z270 u5 5),Z3939,(R Z270 u5 5),(R Z270 u5 5)⟩,Z969,(R Z1656 u128 128),(R u57 Z2921 57)⟩,⟨⟨Z482,(R (R Z4014 u60 60) u86 86),Z482,Z482⟩,Z1182,(R u120 Z2057 120),(R u121 Z3144 121)⟩,⟨⟨(R Z651 u69 69),(R Z4097 u60 60),(R Z651 u69 69),(R Z651 u69 69)⟩,Z1378,(R u101 Z2320 101),Z3501⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3809,(R u1 Z38 1),(R u1 Z38 1)⟩,(R u65 Z851 65),Z1563,Z2639⟩,⟨⟨(R u7 Z339 7),Z3955,(R u7 Z339 7),(R u7 Z339 7)⟩,Z1005,Z1729,(R u121 Z2938 121)⟩,⟨⟨Z514,Z4034,Z514,Z514⟩,Z1235,(R u44 Z2130 44),Z3236⟩,⟨⟨Z690,Z4119,Z690,Z690⟩,Z1426,Z2368,Z3550⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3882,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,Z882,Z1589,Z2682⟩,⟨⟨(R u65 Z415 65),(R Z3977 u60 60),(R u65 Z415 65),(R u65 Z415 65)⟩,Z1041,Z1847,(R u57 Z3011 57)⟩,⟨⟨(R Z567 u28 28),Z4053,(R Z567 u28 28),(R Z567 u28 28)⟩,(R u121 Z1277 121),Z2188,Z3327⟩,⟨⟨(R u71 Z739 71),(R Z4141 u114 114),(R u71 Z739 71),(R u71 Z739 71)⟩,Z1443,Z2420,Z3595⟩⟩,⟨⟨⟨Z163,Z3914,Z163,Z163⟩,Z932,Z1615,(R u120 Z2839 120)⟩,⟨⟨Z456,Z3994,Z456,Z456⟩,(R u7 Z1139 7),(R u37 Z1912 37),Z3093⟩,⟨⟨Z599,Z4072,Z599,Z599⟩,Z1335,(R u44 Z2236 44),Z3390⟩,⟨Z777,Z1500,(R (R Z2482 u108 108) u128 128),Z3663⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3762,(R u65 Z21 65),(R u65 Z21 65)⟩,Z808,(R u126 Z1542 126),Z2616⟩,⟨⟨(R u7 (R Z317 u5 5) 7),Z3943,(R u7 (R Z317 u5 5) 7),(R u7 (R Z317 u5 5) 7)⟩,Z977,(R u37 (R u1 Z1672 1) 37),(R u57 Z2926 57)⟩,⟨⟨Z486,Z4019,Z486,Z486⟩,Z1194,(R u57 Z2070 57),(R u126 (R u118 Z3204 118) 126)⟩,⟨⟨Z656,Z4104,Z656,Z656⟩,Z1387,Z2333,Z3509⟩⟩,⟨⟨⟨Z61,Z3824,Z61,Z61⟩,Z859,Z1571,Z2644⟩,⟨⟨(R u71 Z362 71),(R Z3961 u86 86),(R u71 Z362 71),(R u71 Z362 71)⟩,Z1017,(R (R Z1761 u102 102) u114 114),(R u121 Z2942 121)⟩,⟨⟨Z522,Z4038,Z522,Z522⟩,(R u57 Z1245 57),Z2163,(R Z3258 u128 128)⟩,⟨⟨Z701,Z4123,Z701,Z701⟩,Z1430,Z2382,Z3568⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3895,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,Z904,Z1594,(R u120 Z2692 120)⟩,⟨⟨(R u65 Z431 65),Z3982,(R u65 Z431 65),(R u65 Z431 65)⟩,(R (R (R Z1073 u69 69) u86 86) u117 117),(R Z1865 u108 108),(R u57 Z3015 57)⟩,⟨⟨Z577,Z4057,Z577,Z577⟩,Z1288,(R Z2218 u108 108),Z3332⟩,⟨⟨(R u71 Z746 71),(R Z4147 u114 114),(R u71 Z746 71),(R u71 Z746 71)⟩,Z1447,Z2430,Z3613⟩⟩,⟨⟨⟨Z182,Z3921,Z182,Z182⟩,Z944,(R Z1629 u28 28),(R u120 (R u118 Z2886 118) 120)⟩,⟨⟨Z460,(R Z4000 u86 86),Z460,Z460⟩,(R u7 Z1149 7),(R u37 (R u7 Z1973 7) 37),(R Z3102 u108 108)⟩,⟨⟨Z609,Z4078,Z609,Z609⟩,Z1339,(R (R u44 Z2248 44) u60 60),Z3427⟩,⟨Z788,Z1505,(R (R Z2487 u108 108) u128 128),Z3675⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3778,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u1 Z817 1),Z1554,Z2623⟩,⟨⟨(R u71 Z322 71),Z3947,(R u71 Z322 71),(R u71 Z322 71)⟩,Z993,(R u101 (R u65 Z1698 65) 101),(R u121 Z2930 121)⟩,⟨⟨Z491,Z4024,Z491,Z491⟩,Z1213,(R u121 Z2096 121),Z3218⟩,⟨⟨Z673,(R Z4108 u114 114),Z673,Z673⟩,Z1391,Z2347,Z3519⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3835,(R u65 Z66 65),(R u65 Z66 65)⟩,Z869,Z1580,Z2650⟩,⟨⟨(R u71 Z368 71),Z3965,(R u71 Z368 71),(R u71 Z368 71)⟩,Z1021,Z1787,(R u126 (R u121 Z2973 121) 126)⟩,⟨⟨Z529,Z4042,Z529,Z529⟩,(R u57 Z1253 57),(R Z2167 u108 108),(R Z3262 u128 128)⟩,⟨⟨(R u7 Z713 7),Z4131,(R u7 Z713 7),(R u7 Z713 7)⟩,Z1434,Z2394,Z3574⟩⟩,⟨⟨⟨Z153,Z3900,Z153,Z153⟩,(R (R Z916 u86 86) u114 114),Z1600,(R u37 Z2716 37)⟩,⟨⟨Z443,Z3986,Z443,Z443⟩,Z1088,(R Z1869 u108 108),(R u121 Z3029 121)⟩,⟨⟨Z584,(R Z4062 u60 60),Z584,Z584⟩,(R (R Z1312 u28 28) u58 58),Z2222,Z3338⟩,⟨⟨Z758,(R Z4153 u114 114),Z758,Z758⟩,Z1472,Z2435,Z3617⟩⟩,⟨⟨⟨Z186,Z3926,Z186,Z186⟩,Z950,Z1633,(R u120 Z2892 120)⟩,⟨⟨Z472,(R Z4005 u86 86),Z472,Z472⟩,(R u71 Z1163 71),(R u101 (R u71 Z1999 71) 101),(R u57 Z3117 57)⟩,⟨⟨Z628,Z4085,Z628,Z628⟩,(R Z1363 u28 28),Z2299,Z3445⟩,⟨Z795,Z1512,(R u57 Z2499 57),Z3703⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3786,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,(R u65 Z840 65),Z1558,Z2632⟩,⟨⟨(R u71 Z331 71),Z3951,(R u71 Z331 71),(R u71 Z331 71)⟩,Z997,Z1724,(R u121 Z2934 121)⟩,⟨⟨Z499,(R Z4028 u114 114),Z499,Z499⟩,(R u120 Z1226 120),(R u121 Z2109 121),Z3230⟩,⟨⟨Z678,Z4114,Z678,Z678⟩,Z1422,(R u126 Z2361 126),Z3530⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3868,(R u65 Z70 65),(R u65 Z70 65)⟩,Z877,Z1584,(R u120 Z2678 120)⟩,⟨⟨Z387,Z3971,Z387,Z387⟩,Z1028,Z1817,(R u126 (R u121 Z2979 121) 126)⟩,⟨⟨Z541,(R Z4047 u60 60),Z541,Z541⟩,(R u121 Z1270 121),(R u44 Z2177 44),Z3321⟩,⟨⟨(R u7 Z722 7),Z4135,(R u7 Z722 7),(R u7 Z722 7)⟩,Z1438,Z2412,Z3589⟩⟩,⟨⟨⟨Z157,Z3905,Z157,Z157⟩,Z922,Z1606,Z2824⟩,⟨⟨Z451,Z3990,Z451,Z451⟩,Z1129,(R u101 Z1895 101),(R u121 Z3039 121)⟩,⟨⟨(R Z595 u108 108),Z4068,(R Z595 u108 108),(R Z595 u108 108)⟩,Z1319,(R u44 Z2228 44),Z3384⟩,⟨⟨Z771,Z4161,Z771,Z771⟩,Z1496,(R u44 Z2454 44),Z3644⟩⟩,⟨⟨⟨Z261,(R Z3933 u60 60),Z261,Z261⟩,Z961,Z1643,(R u120 Z2904 120)⟩,⟨⟨Z478,(R Z4009 u86 86),Z478,Z478⟩,(R u71 Z1172 71),(R Z2034 u56 56),(R u126 (R u121 Z3132 121) 126)⟩,⟨⟨Z638,Z4090,Z638,Z638⟩,Z1367,(R u101 Z2311 101),Z3456⟩,⟨Z799,Z1527,(R (R Z2562 u54 54) u58 58),Z3724⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3754,(R u1 Z5 1),(R u1 Z5 1)⟩,Z804,(R u126 Z1536 126),Z2594⟩,⟨⟨(R (R (R Z296 u69 69) u86 86) u102 102),Z3940,(R (R (R Z296 u69 69) u86 86) u102 102),(R (R (R Z296 u69 69) u86 86) u102 102)⟩,Z970,(R Z1657 u128 128),(R u57 Z2922 57)⟩,⟨⟨Z483,(R Z4016 u86 86),Z483,Z483⟩,Z1184,(R Z2059 u102 102),(R u121 Z3150 121)⟩,⟨⟨Z652,(R Z4098 u60 60),Z652,Z652⟩,Z1379,Z2325,Z3505⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3820,(R u1 Z39 1),(R u1 Z39 1)⟩,(R u65 Z853 65),Z1564,Z2641⟩,⟨⟨(R u7 Z340 7),(R Z3957 u60 60),(R u7 Z340 7),(R u7 Z340 7)⟩,Z1008,Z1730,(R u121 Z2939 121)⟩,⟨⟨Z515,Z4035,Z515,Z515⟩,(R u57 Z1239 57),(R Z2142 u58 58),Z3237⟩,⟨⟨Z697,(R Z4120 u114 114),Z697,Z697⟩,Z1427,(R u126 Z2371 126),Z3563⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3883,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,Z883,Z1590,Z2683⟩,⟨⟨(R u65 Z418 65),Z3979,(R u65 Z418 65),(R u65 Z418 65)⟩,(R Z1046 u5 5),Z1848,(R u57 Z3012 57)⟩,⟨⟨Z573,Z4054,Z573,Z573⟩,(R u121 Z1279 121),Z2196,Z3328⟩,⟨⟨(R u71 Z740 71),Z4142,(R u71 Z740 71),(R u71 Z740 71)⟩,Z1444,Z2421,Z3596⟩⟩,⟨⟨⟨Z178,Z3915,Z178,Z178⟩,Z935,Z1626,(R u120 Z2841 120)⟩,⟨⟨Z457,(R Z3996 u60 60),Z457,Z457⟩,(R u7 Z1145 7),(R Z1931 u54 54),(R (R Z3099 u108 108) u128 128)⟩,⟨⟨Z602,(R Z4073 u114 114),Z602,Z602⟩,Z1336,(R u44 Z2238 44),Z3395⟩,⟨Z778,Z1501,(R (R Z2484 u108 108) u128 128),Z3665⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3763,(R u65 Z22 65),(R u65 Z22 65)⟩,Z809,(R u126 Z1545 126),Z2618⟩,⟨⟨(R u71 Z319 71),Z3944,(R u71 Z319 71),(R u71 Z319 71)⟩,Z982,(R u37 (R u1 Z1677 1) 37),(R u57 Z2927 57)⟩,⟨⟨Z487,Z4021,Z487,Z487⟩,Z1196,(R u57 Z2074 57),(R (R u126 Z3207 126) u128 128)⟩,⟨⟨Z657,Z4105,Z657,Z657⟩,Z1388,Z2336,Z3510⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3825,(R u65 Z63 65),(R u65 Z63 65)⟩,Z864,Z1572,Z2645⟩,⟨⟨(R u71 Z365 71),Z3962,(R u71 Z365 71),(R u71 Z365 71)⟩,Z1018,(R (R Z1763 u102 102) u114 114),(R u121 Z2943 121)⟩,⟨⟨Z523,Z4039,Z523,Z523⟩,(R u57 Z1248 57),(R Z2164 u108 108),(R Z3259 u128 128)⟩,⟨⟨Z703,(R Z4126 u60 60),Z703,Z703⟩,Z1431,Z2385,Z3569⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3896,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,(R (R Z912 u86 86) u114 114),Z1595,Z2693⟩,⟨⟨Z436,Z3983,Z436,Z436⟩,(R (R (R Z1074 u69 69) u86 86) u117 117),(R Z1866 u108 108),(R u121 Z3026 121)⟩,⟨⟨Z578,Z4058,Z578,Z578⟩,(R Z1309 u28 28),(R Z2219 u108 108),Z3333⟩,⟨⟨(R u71 Z748 71),Z4148,(R u71 Z748 71),(R u71 Z748 71)⟩,Z1468,Z2432,Z3614⟩⟩,⟨⟨⟨Z183,Z3922,Z183,Z183⟩,Z945,Z1630,(R u120 (R u118 Z2888 118) 120)⟩,⟨⟨Z467,(R Z4001 u86 86),Z467,Z467⟩,Z1151,(R u37 (R u7 Z1974 7) 37),(R (R Z3104 u108 108) u128 128)⟩,⟨⟨(R Z620 u5 5),Z4079,(R Z620 u5 5),(R Z620 u5 5)⟩,Z1340,Z2276,Z3433⟩,⟨Z790,Z1506,Z2488,Z3690⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3780,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u1 Z823 1),Z1555,Z2626⟩,⟨⟨(R u71 Z327 71),Z3948,(R u71 Z327 71),(R u71 Z327 71)⟩,(R Z994 u28 28),(R u101 (R u65 Z1703 65) 101),(R u121 Z2931 121)⟩,⟨⟨Z492,Z4025,Z492,Z492⟩,(R u120 Z1215 120),(R u121 Z2100 121),Z3220⟩,⟨⟨Z675,Z4109,Z675,Z675⟩,Z1392,Z2356,Z3524⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3837,(R u65 Z67 65),(R u65 Z67 65)⟩,Z873,Z1581,Z2651⟩,⟨⟨(R u71 Z369 71),Z3967,(R u71 Z369 71),(R u71 Z369 71)⟩,Z1022,Z1799,(R u121 Z2975 121)⟩,⟨⟨Z535,Z4043,Z535,Z535⟩,(R u57 Z1254 57),Z2168,Z3274⟩,⟨⟨(R u7 Z714 7),Z4132,(R u7 Z714 7),(R u7 Z714 7)⟩,Z1435,Z2404,Z3575⟩⟩,⟨⟨⟨Z154,(R Z3901 u86 86),Z154,Z154⟩,Z917,Z1603,(R Z2722 u54 54)⟩,⟨⟨Z446,Z3987,Z446,Z446⟩,(R Z1098 u54 54),(R Z1870 u108 108),(R u121 Z3036 121)⟩,⟨⟨Z586,Z4064,Z586,Z586⟩,(R Z1313 u58 58),(R u44 Z2224 44),Z3339⟩,⟨⟨Z761,(R (R Z4155 u60 60) u114 114),Z761,Z761⟩,Z1476,(R u44 Z2442 44),Z3618⟩⟩,⟨⟨⟨Z187,(R Z3928 u114 114),Z187,Z187⟩,Z952,Z1634,(R u120 (R u118 Z2897 118) 120)⟩,⟨⟨Z473,(R Z4006 u86 86),Z473,Z473⟩,(R u71 Z1167 71),(R u101 (R u71 Z2000 71) 101),(R u57 Z3118 57)⟩,⟨⟨Z629,Z4086,Z629,Z629⟩,(R Z1364 u28 28),(R u101 Z2304 101),Z3446⟩,⟨Z796,Z1514,(R u57 Z2503 57),Z3710⟩⟩⟩,⟨⟨⟨⟨Z35,Z3787,Z35,Z35⟩,(R u65 Z843 65),Z1559,Z2633⟩,⟨⟨(R u71 Z332 71),Z3952,(R u71 Z332 71),(R u71 Z332 71)⟩,Z999,Z1726,(R u121 Z2935 121)⟩,⟨⟨Z503,Z4029,Z503,Z503⟩,(R u120 Z1227 120),Z2112,Z3233⟩,⟨⟨Z681,Z4115,Z681,Z681⟩,Z1423,Z2362,Z3531⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3875,(R u65 Z71 65),(R u65 Z71 65)⟩,Z878,Z1585,(R u120 Z2679 120)⟩,⟨⟨(R u1 Z389 1),Z3972,(R u1 Z389 1),(R u1 Z389 1)⟩,Z1032,Z1818,(R u121 Z2982 121)⟩,⟨⟨Z544,Z4049,Z544,Z544⟩,(R u121 Z1271 121),(R u44 Z2179 44),Z3322⟩,⟨⟨(R u7 Z723 7),(R Z4137 u60 60),(R u7 Z723 7),(R u7 Z723 7)⟩,Z1439,Z2414,Z3591⟩⟩,⟨⟨⟨Z158,Z3906,Z158,Z158⟩,Z924,Z1608,(R Z2829 u56 56)⟩,⟨⟨Z452,Z3991,Z452,Z452⟩,(R u7 Z1132 7),(R u101 Z1898 101),(R u121 Z3040 121)⟩,⟨⟨(R Z596 u108 108),Z4069,(R Z596 u108 108),(R Z596 u108 108)⟩,Z1320,(R u44 Z2230 44),Z3385⟩,⟨⟨Z772,(R Z4166 u60 60),Z772,Z772⟩,Z1497,Z2459,Z3645⟩⟩,⟨⟨⟨Z262,(R Z3934 u60 60),Z262,Z262⟩,Z964,Z1644,(R (R u120 Z2910 120) u128 128)⟩,⟨⟨Z479,(R Z4010 u86 86),Z479,Z479⟩,(R u71 Z1174 71),(R u120 Z2054 120),(R u126 (R u121 Z3137 121) 126)⟩,⟨⟨Z644,(R Z4092 u114 114),Z644,Z644⟩,Z1372,(R u101 Z2313 101),Z3458⟩,⟨Z800,Z1529,(R (R Z2563 u54 54) u58 58),Z3726⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3756,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z805,Z1538,Z2601⟩,⟨⟨(R (R (R Z298 u69 69) u86 86) u102 102),(R Z3941 u86 86),(R (R (R Z298 u69 69) u86 86) u102 102),(R (R (R Z298 u69 69) u86 86) u102 102)⟩,Z971,(R Z1658 u128 128),(R u57 Z2923 57)⟩,⟨⟨Z484,Z4017,Z484,Z484⟩,Z1187,Z2064,(R u126 (R u118 Z3193 118) 126)⟩,⟨⟨Z653,Z4102,Z653,Z653⟩,Z1381,Z2329,Z3506⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3821,(R u1 Z42 1),(R u1 Z42 1)⟩,(R u65 Z854 65),Z1566,Z2642⟩,⟨⟨Z360,Z3959,Z360,Z360⟩,Z1012,Z1732,(R u121 Z2940 121)⟩,⟨⟨Z519,Z4036,Z519,Z519⟩,(R u57 Z1242 57),Z2152,Z3255⟩,⟨⟨Z699,(R Z4121 u114 114),Z699,Z699⟩,Z1428,(R u126 Z2374 126),Z3564⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3886,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,Z884,Z1591,(R u120 Z2690 120)⟩,⟨⟨(R u65 Z421 65),(R Z3980 u86 86),(R u65 Z421 65),(R u65 Z421 65)⟩,Z1060,Z1856,(R u57 Z3013 57)⟩,⟨⟨Z574,Z4055,Z574,Z574⟩,(R u121 Z1280 121),Z2214,Z3330⟩,⟨⟨(R u71 Z742 71),(R Z4144 u60 60),(R u71 Z742 71),(R u71 Z742 71)⟩,Z1445,Z2424,Z3599⟩⟩,⟨⟨⟨Z179,Z3916,Z179,Z179⟩,Z940,(R Z1627 u28 28),Z2850⟩,⟨⟨Z458,Z3998,Z458,Z458⟩,(R u7 Z1146 7),(R u37 (R u7 Z1962 7) 37),(R Z3100 u128 128)⟩,⟨⟨Z605,Z4074,Z605,Z605⟩,Z1337,(R u44 Z2241 44),Z3424⟩,⟨Z785,Z1502,(R Z2485 u128 128),Z3670⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3775,(R u65 Z23 65),(R u65 Z23 65)⟩,Z811,(R Z1547 u86 86),Z2619⟩,⟨⟨(R u71 Z320 71),Z3945,(R u71 Z320 71),(R u71 Z320 71)⟩,(R Z991 u28 28),(R u37 (R u1 Z1678 1) 37),(R u57 Z2928 57)⟩,⟨⟨Z488,Z4022,Z488,Z488⟩,Z1199,Z2086,Z3211⟩,⟨⟨Z659,Z4106,Z659,Z659⟩,Z1389,Z2342,Z3512⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3830,(R u65 Z64 65),(R u65 Z64 65)⟩,Z865,Z1577,Z2646⟩,⟨⟨(R u71 Z366 71),Z3963,(R u71 Z366 71),(R u71 Z366 71)⟩,Z1019,Z1765,(R u121 Z2944 121)⟩,⟨⟨Z525,Z4040,Z525,Z525⟩,(R u57 Z1250 57),(R Z2165 u108 108),(R Z3260 u128 128)⟩,⟨⟨Z704,(R Z4127 u60 60),Z704,Z704⟩,Z1432,Z2388,Z3570⟩⟩,⟨⟨⟨Z141,Z3898,Z141,Z141⟩,(R (R Z913 u86 86) u114 114),Z1597,(R u37 Z2712 37)⟩,⟨⟨Z440,Z3984,Z440,Z440⟩,Z1078,Z1867,(R u121 Z3027 121)⟩,⟨⟨Z580,(R Z4059 u114 114),Z580,Z580⟩,(R (R Z1310 u28 28) u58 58),(R Z2220 u108 108),Z3335⟩,⟨⟨(R u71 Z749 71),(R Z4150 u60 60),(R u71 Z749 71),(R u71 Z749 71)⟩,Z1469,Z2433,Z3615⟩⟩,⟨⟨⟨Z184,Z3923,Z184,Z184⟩,Z947,(R Z1631 u28 28),(R u120 (R u118 Z2889 118) 120)⟩,⟨⟨Z469,(R Z4002 u86 86),Z469,Z469⟩,(R u71 Z1158 71),(R u101 (R u71 Z1988 71) 101),Z3105⟩,⟨⟨(R Z621 u5 5),Z4080,(R Z621 u5 5),(R Z621 u5 5)⟩,Z1341,(R u37 Z2285 37),Z3437⟩,⟨Z791,Z1508,(R u57 Z2490 57),Z3691⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3783,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u1 Z827 1),Z1556,Z2627⟩,⟨⟨(R u71 Z328 71),Z3949,(R u71 Z328 71),(R u71 Z328 71)⟩,(R Z995 u28 28),(R u101 (R u65 Z1704 65) 101),(R u121 Z2932 121)⟩,⟨⟨Z493,Z4026,Z493,Z493⟩,(R u120 Z1217 120),(R u121 Z2102 121),Z3225⟩,⟨⟨Z676,(R Z4111 u60 60),Z676,Z676⟩,Z1393,(R u126 Z2358 126),Z3527⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3854,(R u65 Z68 65),(R u65 Z68 65)⟩,Z875,Z1582,Z2657⟩,⟨⟨(R u71 Z370 71),Z3968,(R u71 Z370 71),(R u71 Z370 71)⟩,Z1023,Z1813,(R u121 Z2976 121)⟩,⟨⟨Z538,(R Z4044 u114 114),Z538,Z538⟩,(R u121 Z1265 121),(R Z2169 u108 108),(R (R (R Z3285 u56 56) u60 60) u62 62)⟩,⟨⟨(R u7 Z716 7),Z4133,(R u7 Z716 7),(R u7 Z716 7)⟩,Z1436,Z2409,Z3577⟩⟩,⟨⟨⟨Z155,(R Z3902 u86 86),Z155,Z155⟩,Z919,Z1604,Z2806⟩,⟨⟨Z447,Z3988,Z447,Z447⟩,(R Z1101 u54 54),(R u37 Z1885 37),(R u121 Z3037 121)⟩,⟨⟨Z593,Z4066,Z593,Z593⟩,(R (R Z1314 u28 28) u58 58),(R u44 Z2225 44),Z3353⟩,⟨⟨Z768,(R Z4157 u114 114),Z768,Z768⟩,Z1494,Z2445,Z3619⟩⟩,⟨⟨⟨Z188,Z3929,Z188,Z188⟩,Z954,Z1635,(R u120 (R u118 Z2898 118) 120)⟩,⟨⟨Z476,(R Z4007 u86 86),Z476,Z476⟩,(R u71 Z1169 71),Z2022,(R u57 Z3123 57)⟩,⟨⟨Z631,Z4087,Z631,Z631⟩,(R Z1365 u28 28),(R u101 Z2307 101),Z3452⟩,⟨Z797,Z1517,(R u121 Z2529 121),Z3713⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z3789,(R u1 Z36 1),(R u1 Z36 1)⟩,(R u65 Z847 65),Z1560,Z2636⟩,⟨⟨(R u71 (R Z333 u69 69) 71),Z3953,(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,Z1001,Z1727,(R u121 Z2936 121)⟩,⟨⟨Z509,(R Z4031 u60 60),Z509,Z509⟩,(R u120 Z1228 120),Z2117,Z3234⟩,⟨⟨Z685,Z4116,Z685,Z685⟩,Z1424,(R u126 Z2365 126),Z3534⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3880,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,Z879,Z1586,(R u120 Z2680 120)⟩,⟨⟨(R u1 Z398 1),Z3973,(R u1 Z398 1),(R u1 Z398 1)⟩,Z1034,Z1822,Z2999⟩,⟨⟨Z545,Z4050,Z545,Z545⟩,(R u121 Z1274 121),Z2183,Z3323⟩,⟨⟨(R u71 Z733 71),Z4139,(R u71 Z733 71),(R u71 Z733 71)⟩,Z1440,Z2415,Z3593⟩⟩,⟨⟨⟨Z160,Z3908,Z160,Z160⟩,Z926,Z1610,(R Z2830 u56 56)⟩,⟨⟨Z453,Z3992,Z453,Z453⟩,(R u7 Z1135 7),(R (R (R u101 (R Z1904 u69 69) 101) u102 102) u117 117),(R u121 Z3041 121)⟩,⟨⟨(R Z597 u108 108),Z4070,(R Z597 u108 108),(R Z597 u108 108)⟩,Z1326,(R u44 Z2232 44),Z3386⟩,⟨Z774,Z1498,Z2465,Z3647⟩⟩,⟨⟨⟨Z264,Z3937,Z264,Z264⟩,Z966,(R Z1654 u128 128),(R u57 Z2919 57)⟩,⟨⟨Z480,(R (R Z4011 u86 86) u114 114),Z480,Z480⟩,(R u71 Z1175 71),Z2055,(R u126 (R u121 Z3138 121) 126)⟩,⟨⟨(R Z646 u69 69),Z4093,(R Z646 u69 69),(R Z646 u69 69)⟩,Z1373,(R u101 Z2316 101),Z3477⟩,⟨Z801,(R u126 Z1530 126),(R Z2565 u58 58),Z3727⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3757,(R u65 Z19 65),(R u65 Z19 65)⟩,Z806,(R u126 Z1539 126),Z2615⟩,⟨⟨(R u7 Z304 7),Z3942,(R u7 Z304 7),(R u7 Z304 7)⟩,Z974,(R u37 (R u1 Z1666 1) 37),(R u57 Z2925 57)⟩,⟨⟨Z485,Z4018,Z485,Z485⟩,Z1193,(R u57 Z2067 57),(R u126 (R u118 Z3202 118) 126)⟩,⟨⟨Z654,Z4103,Z654,Z654⟩,Z1384,Z2330,Z3508⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3823,(R u1 Z43 1),(R u1 Z43 1)⟩,(R u65 Z856 65),Z1569,Z2643⟩,⟨⟨(R u71 Z361 71),Z3960,(R u71 Z361 71),(R u71 Z361 71)⟩,Z1013,Z1753,(R u121 Z2941 121)⟩,⟨⟨Z520,Z4037,Z520,Z520⟩,(R u57 Z1244 57),Z2161,Z3257⟩,⟨⟨Z700,Z4122,Z700,Z700⟩,Z1429,(R Z2377 u102 102),Z3566⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3889,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,Z892,Z1592,(R u120 Z2691 120)⟩,⟨⟨(R u65 Z424 65),Z3981,(R u65 Z424 65),(R u65 Z424 65)⟩,(R (R (R Z1072 u69 69) u86 86) u117 117),Z1860,(R u57 Z3014 57)⟩,⟨⟨Z575,Z4056,Z575,Z575⟩,Z1282,(R Z2217 u108 108),Z3331⟩,⟨⟨(R u71 Z745 71),Z4146,(R u71 Z745 71),(R u71 Z745 71)⟩,Z1446,Z2427,Z3610⟩⟩,⟨⟨⟨Z181,Z3920,Z181,Z181⟩,Z943,(R Z1628 u28 28),(R Z2858 u117 117)⟩,⟨⟨Z459,(R Z3999 u86 86),Z459,Z459⟩,(R u7 Z1148 7),(R u37 (R u7 Z1971 7) 37),(R (R Z3101 u108 108) u128 128)⟩,⟨⟨Z606,(R Z4076 u60 60),Z606,Z606⟩,Z1338,(R (R u44 Z2247 44) u60 60),Z3425⟩,⟨Z787,Z1503,(R (R Z2486 u108 108) u128 128),Z3674⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3776,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u1 Z814 1),Z1553,Z2620⟩,⟨⟨(R u71 Z321 71),Z3946,(R u71 Z321 71),(R u71 Z321 71)⟩,(R Z992 u28 28),(R u101 (R u65 Z1692 65) 101),(R (R u57 Z2929 57) u58 58)⟩,⟨⟨Z489,Z4023,Z489,Z489⟩,(R Z1206 u56 56),(R u121 Z2093 121),Z3215⟩,⟨⟨Z663,Z4107,Z663,Z663⟩,Z1390,Z2344,Z3515⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3833,(R u65 Z65 65),(R u65 Z65 65)⟩,Z866,Z1579,Z2647⟩,⟨⟨(R u71 Z367 71),Z3964,(R u71 Z367 71),(R u71 Z367 71)⟩,Z1020,Z1773,(R u121 Z2945 121)⟩,⟨⟨Z526,Z4041,Z526,Z526⟩,(R u57 Z1251 57),(R Z2166 u108 108),(R Z3261 u128 128)⟩,⟨⟨Z705,Z4130,Z705,Z705⟩,Z1433,Z2392,Z3572⟩⟩,⟨⟨⟨Z152,Z3899,Z152,Z152⟩,(R (R Z915 u86 86) u114 114),Z1598,(R u37 Z2714 37)⟩,⟨⟨Z441,Z3985,Z441,Z441⟩,Z1079,(R Z1868 u108 108),(R u121 Z3028 121)⟩,⟨⟨Z583,Z4060,Z583,Z583⟩,(R (R Z1311 u28 28) u58 58),(R Z2221 u108 108),Z3337⟩,⟨⟨(R u71 Z751 71),Z4152,(R u71 Z751 71),(R u71 Z751 71)⟩,Z1470,Z2434,Z3616⟩⟩,⟨⟨⟨Z185,Z3924,Z185,Z185⟩,Z948,(R Z1632 u28 28),(R u120 Z2891 120)⟩,⟨⟨Z470,(R Z4004 u86 86),Z470,Z470⟩,(R u71 Z1161 71),(R u101 (R u71 Z1997 71) 101),(R u57 Z3116 57)⟩,⟨⟨(R Z625 u5 5),Z4084,(R Z625 u5 5),(R Z625 u5 5)⟩,(R Z1362 u28 28),(R u37 Z2291 37),Z3443⟩,⟨Z794,Z1511,(R u57 Z2493 57),Z3701⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3784,(R u65 Z33 65),(R u65 Z33 65)⟩,Z833,Z1557,Z2630⟩,⟨⟨(R u71 Z330 71),Z3950,(R u71 Z330 71),(R u71 Z330 71)⟩,(R Z996 u28 28),Z1712,(R u121 Z2933 121)⟩,⟨⟨Z496,Z4027,Z496,Z496⟩,Z1225,(R u121 Z2106 121),Z3226⟩,⟨⟨Z677,Z4113,Z677,Z677⟩,Z1421,Z2359,Z3528⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3861,(R u65 Z69 65),(R u65 Z69 65)⟩,Z876,Z1583,Z2663⟩,⟨⟨Z386,Z3970,Z386,Z386⟩,Z1025,Z1814,(R u126 (R u121 Z2978 121) 126)⟩,⟨⟨Z540,Z4045,Z540,Z540⟩,(R u121 Z1268 121),Z2170,Z3319⟩,⟨⟨(R u7 Z719 7),(R Z4134 u114 114),(R u7 Z719 7),(R u7 Z719 7)⟩,Z1437,Z2411,Z3579⟩⟩,⟨⟨⟨Z156,Z3904,Z156,Z156⟩,Z921,Z1605,Z2817⟩,⟨⟨Z450,Z3989,Z450,Z450⟩,(R Z1102 u54 54),(R u37 (R Z1888 u5 5) 37),(R u121 Z3038 121)⟩,⟨⟨(R Z594 u108 108),Z4067,(R Z594 u108 108),(R Z594 u108 108)⟩,Z1315,(R u44 Z2227 44),Z3373⟩,⟨⟨Z770,(R Z4159 u60 60),Z770,Z770⟩,Z1495,(R u44 Z2448 44),Z3620⟩⟩,⟨⟨⟨Z190,Z3930,Z190,Z190⟩,Z958,Z1637,(R u120 (R u118 Z2901 118) 120)⟩,⟨⟨Z477,(R Z4008 u86 86),Z477,Z477⟩,(R u71 Z1171 71),Z2026,(R u57 Z3124 57)⟩,⟨⟨Z635,Z4088,Z635,Z635⟩,(R Z1366 u28 28),(R u101 Z2310 101),Z3454⟩,⟨Z798,(R Z1525 u62 62),(R (R Z2537 u114 114) u117 117),Z3721⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3792,(R u1 Z37 1),(R u1 Z37 1)⟩,(R u65 Z849 65),Z1562,Z2637⟩,⟨⟨Z334,(R Z3954 u114 114),Z334,Z334⟩,Z1002,Z1728,(R u121 Z2937 121)⟩,⟨⟨Z512,Z4033,Z512,Z512⟩,(R Z1229 u86 86),Z2126,Z3235⟩,⟨⟨Z686,Z4117,Z686,Z686⟩,Z1425,(R u126 Z2367 126),Z3536⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3881,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,Z880,Z1588,Z2681⟩,⟨⟨(R u1 Z402 1),Z3975,(R u1 Z402 1),(R u1 Z402 1)⟩,Z1038,Z1845,(R u57 Z3010 57)⟩,⟨⟨Z546,Z4052,Z546,Z546⟩,(R u121 Z1276 121),Z2185,Z3325⟩,⟨⟨(R u71 Z736 71),Z4140,(R u71 Z736 71),(R u71 Z736 71)⟩,Z1441,Z2418,Z3594⟩⟩,⟨⟨⟨Z161,Z3910,Z161,Z161⟩,Z928,Z1614,(R u120 Z2837 120)⟩,⟨⟨Z454,(R Z3993 u114 114),Z454,Z454⟩,(R u7 Z1137 7),(R u37 Z1909 37),Z3087⟩,⟨⟨(R Z598 u108 108),Z4071,(R Z598 u108 108),(R Z598 u108 108)⟩,Z1331,(R u44 Z2234 44),Z3388⟩,⟨Z775,Z1499,Z2470,Z3651⟩⟩,⟨⟨⟨Z267,Z3938,Z267,Z267⟩,Z968,(R Z1655 u128 128),(R u57 Z2920 57)⟩,⟨⟨Z481,(R Z4012 u86 86),Z481,Z481⟩,Z1177,(R u120 Z2056 120),(R u121 Z3143 121)⟩,⟨⟨(R Z647 u69 69),Z4094,(R Z647 u69 69),(R Z647 u69 69)⟩,Z1375,(R u101 Z2317 101),Z3500⟩,⟨Z802,Z1532,(R (R Z2566 u54 54) u58 58),Z3733⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2225677 ok2225677)
