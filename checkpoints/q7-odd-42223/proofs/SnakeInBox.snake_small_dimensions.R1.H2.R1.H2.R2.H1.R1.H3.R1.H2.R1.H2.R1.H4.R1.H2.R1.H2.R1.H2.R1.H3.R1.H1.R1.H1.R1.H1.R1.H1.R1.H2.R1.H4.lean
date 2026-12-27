import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1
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
private def s2186356 : Store4 := (node (node (node (node (node (lf 9518817198302440767492) (lf 1062944631225090188) (lf 140202699612319) (lf 3391859)) (node (lf 1433759) (lf 1581225) (lf 110016824881924623630434348) (lf 126454307012636)) (node (lf 1269787) (lf 112713432342661) (lf 70926889525313) (lf 126456320278586)) (node (lf 29140078370853) (lf 123709085524113) (lf 3440961) (lf 29140078370853))) (node (node (lf 10000343173) (lf 16040452263) (lf 123709823778976) (lf 10201653272)) (node (lf 1543675923) (lf 4362510365) (lf 140203773452463) (lf 131952670539816)) (node (lf 2214846487) (lf 99135754527523827993837576) (lf 3227913) (lf 13423370312)) (node (lf 56628540203047) (lf 52232641372183) (lf 3342667) (lf 56628540203047))) (node (node (lf 1368199) (lf 97318390276241) (lf 108203214782563847118798886) (lf 16107044871)) (node (lf 83417800140907063963435012) (lf 106115691405487) (lf 132507124990160) (lf 12885426228)) (node (lf 53328528793625) (lf 7315497029) (lf 3424537) (lf 17047289928)) (node (lf 10920940888539839889416) (lf 53332287332425) (lf 3318163) (lf 10920940888539839889416))) (node (node (lf 110512261111941) (lf 1387137825643986964) (lf 62129453998121) (lf 117657945423896)) (node (lf 118208171548823) (lf 4362592305) (lf 7986798679) (lf 109963377180726)) (node (lf 123705863938193) (lf 1695943) (lf 3375413) (lf 131955757547606)) (node (lf 129205167055019) (lf 68725718556701) (lf 3408231) (lf 129205167055019)))) (node (node (node (lf 1597573) (lf 7449485359) (lf 1843297) (lf 3449251)) (node (lf 2214731785) (lf 105015911211163) (lf 130307833036972) (lf 94569274638376)) (node (lf 981871590655615122) (lf 56630687899719) (lf 3195139) (lf 12885450816)) (node (lf 3557138469) (lf 5839167571) (lf 3211591) (lf 3557138469))) (node (node (lf 11074117765) (lf 62125695688745) (lf 6913024035) (lf 1105972)) (node (lf 10403111059) (lf 3557138461) (lf 9372026984762097385646) (lf 100067101294636)) (node (lf 6375596055) (lf 114362699792580) (lf 3211535) (lf 15436636262)) (node (lf 127005338427555) (lf 103367511432038939215052822) (lf 3424597) (lf 127005338427555))) (node (node (lf 40133852209157) (lf 132503030833297) (lf 15973802150) (lf 2080903)) (node (lf 83572884127876) (lf 140200686117039) (lf 132506990543024) (lf 647220)) (node (lf 53330676293657) (lf 15906513101) (lf 3178785) (lf 16107044943)) (node (lf 11879653543) (lf 6376104027) (lf 3440993) (lf 11879653543))) (node (node (lf 110512261243017) (lf 11437260579116744491030) (lf 15906726059) (lf 10201563160)) (node (lf 7896026205551422750854) (lf 12953575601) (lf 8389615707) (lf 117659958689846)) (node (lf 7084274890716363292816) (lf 62128917192781) (lf 3506485) (lf 131956428636256)) (node (lf 7315267629) (lf 121510666272924) (lf 3359083) (lf 7315267629)))) (node (node (node (lf 1597587) (lf 7449600047) (lf 106390194929471084095537184) (lf 3391869)) (node (lf 10805715085) (lf 104466155389082) (lf 62129856897071) (lf 105564391079976)) (node (lf 121506840682651) (lf 127008023060679) (lf 3326211) (lf 13893107776)) (node (lf 95119098552453) (lf 46734814781461) (lf 3408201) (lf 95119098552453))) (node (node (lf 13221798021) (lf 62125695639569) (lf 1603340847951921188) (lf 12886007872)) (node (lf 46730922074131) (lf 1564735) (lf 62129856716849) (lf 117659287601196)) (node (lf 14966595743) (lf 114362699776136) (lf 3326223) (lf 2080963)) (node (lf 8486322021408760414342) (lf 14430027926) (lf 3359063) (lf 8486322021408760414342))) (node (node (lf 40134926082057) (lf 8855301943827497287824) (lf 7584161895) (lf 10200973336)) (node (lf 47830433718291) (lf 140200551866551) (lf 974899) (lf 15033172020)) (node (lf 106113677910173) (lf 15906611405) (lf 3375401) (lf 14362001492)) (node (lf 792726454291169416) (lf 122060556427418) (lf 3539297) (lf 792726454291169416))) (node (node (lf 95118293082253) (lf 11437512784544503480342) (lf 7584194667) (lf 100066027552796)) (node (lf 10330573011789929414664) (lf 680003) (lf 8658067549) (lf 12214829110)) (node (lf 6644097059) (lf 101553901350691461298487312) (lf 3473719) (lf 15436054630)) (node (lf 95119232770189) (lf 12913153249393756454942) (lf 3309935) (lf 95119232770189)))) (node (node (node (lf 1409359877) (lf 11745452199) (lf 123709958095056) (lf 3506557)) (node (lf 11879587985) (lf 8389140539) (lf 140203907735783) (lf 11274977320)) (node (lf 990879889489084564) (lf 1646665) (lf 3514795) (lf 126456722931776)) (node (lf 56627600613411) (lf 12544200349672429731860) (lf 3162443) (lf 56627600613411))) (node (node (lf 319495) (lf 132503030849709) (lf 1892455) (lf 14362402902)) (node (lf 46730922074117) (lf 34638576148511) (lf 111225344864161882050265136) (lf 11543740460)) (node (lf 12819095703) (lf 1925339) (lf 3277079) (lf 123158724870216)) (node (lf 22542605918217) (lf 48934106603545) (lf 3490135) (lf 22542605918217))) (node (node (lf 84122371432581) (lf 3959873587) (lf 57731273269289) (lf 13087473688)) (node (lf 47832447049751) (lf 140200551833759) (lf 811091) (lf 2080820)) (node (lf 88521223381137) (lf 647239) (lf 3522857) (lf 1015892)) (node (lf 102816082665643) (lf 68725718605909) (lf 3457381) (lf 102816082665643))) (node (node (lf 9961593105864873607174) (lf 104465886920854) (lf 7584194637) (lf 109961632350236)) (node (lf 10805780631) (lf 1613893) (lf 17114710206) (lf 109963645616186)) (node (lf 93469629776035) (lf 132506252353741) (lf 3277119) (lf 2080892)) (node (lf 130304007577741) (lf 123710025162911) (lf 3441009) (lf 130304007577741))))) (node (node (node (node (lf 1106053) (lf 1062946280693858444) (lf 140202699579551) (lf 3424627)) (node (lf 1695903) (lf 1581209) (lf 132507057873069) (lf 131951865233436)) (node (lf 102815008792731) (lf 109964384813188) (lf 70926889394241) (lf 131953878499386)) (node (lf 3020234789) (lf 132505178546321) (lf 3506497) (lf 3020234789))) (node (node (lf 11074084997) (lf 16040583343) (lf 843875) (lf 11275395112)) (node (lf 82814444134824463330082835) (lf 8389140533) (lf 9372026984762366017742) (lf 11275305000)) (node (lf 4228128799) (lf 99135754527527676485877768) (lf 3326217) (lf 1597524)) (node (lf 88859811084653856798556166) (lf 103367511432038939215151174) (lf 3342673) (lf 88859811084653856798556166))) (node (node (lf 1630343) (lf 132503030833321) (lf 108203214755541699262988326) (lf 1015815)) (node (lf 86321931657363) (lf 106115691405471) (lf 132507124990128) (lf 548916)) (node (lf 53330676293663) (lf 7315628109) (lf 3473689) (lf 688207)) (node (lf 10920940892388331929608) (lf 53332287332377) (lf 3342687) (lf 10920940892388331929608))) (node (node (lf 92919001391241) (lf 1499191) (lf 7449976939) (lf 123155503644696)) (node (lf 118209782210711) (lf 4362592289) (lf 7986798647) (lf 12214460470)) (node (lf 123708011454621) (lf 1827023) (lf 3391797) (lf 14362312790)) (node (lf 1053937981860438178) (lf 123709890977949) (lf 3457383) (lf 1053937981860438178)))) (node (node (node (lf 1204359) (lf 4228243499) (lf 53332690051153) (lf 3187075)) (node (lf 3288473609) (lf 104466155389082) (lf 1957999) (lf 11274715176)) (node (lf 1286173) (lf 98530627489893313900199942) (lf 3227907) (lf 13087801408)) (node (lf 3557072901) (lf 6107603027) (lf 3227975) (lf 3557072901))) (node (node (lf 13221601413) (lf 62126769446959) (lf 7046996005) (lf 12214919222)) (node (lf 84672462880915) (lf 8389042221) (lf 9372022478413690945710) (lf 105564659515436)) (node (lf 10805829787) (lf 936859236700815496) (lf 3244303) (lf 1015875)) (node (lf 127005875298467) (lf 122609976533143) (lf 3473749) (lf 127005875298467))) (node (node (lf 22541666230281) (lf 132504104607913) (lf 130857387475110) (lf 85772107743256)) (node (lf 85772108734596) (lf 140200686117023) (lf 1007735) (lf 1695796)) (node (lf 53330676293649) (lf 14832738501) (lf 3359011) (lf 1015887)) (node (lf 11342766217) (lf 14967087323) (lf 3473761) (lf 11342766217))) (node (node (lf 6198790635083801870468) (lf 11437512784544503578662) (lf 16040943787) (lf 17046896664)) (node (lf 1253401) (lf 106115624206496) (lf 8389615675) (lf 123157516910646)) (node (lf 1335331) (lf 62128917192777) (lf 3522869) (lf 15033401440)) (node (lf 97318390292645) (lf 1826911) (lf 3195245) (lf 97318390292645)))) (node (node (node (lf 1597603) (lf 11879702695) (lf 106390194929471083827036192) (lf 3416479)) (node (lf 14026940557) (lf 12550750362) (lf 13503516619794991923246) (lf 13087604776)) (node (lf 86322065875085) (lf 7896134315035445444742) (lf 3350935) (lf 12885590080)) (node (lf 92370051022980) (lf 48933972254741) (lf 3424585) (lf 92370051022980))) (node (node (lf 7231862348606289805445) (lf 91882494649641645491191824) (lf 1603338648525766692) (lf 13422362631)) (node (lf 46732801122323) (lf 35738356211759) (lf 62129722499121) (lf 123156845821996)) (node (lf 10671579287) (lf 12175328519692063703106) (lf 3522833) (lf 13422420040)) (node (lf 8486322024707362447494) (lf 122060220711062) (lf 3408215) (lf 8486322024707362447494))) (node (node (lf 79790579942186610048679940) (lf 3691421747) (lf 7047274569) (lf 100065759117336)) (node (lf 30238650343447) (lf 140200551866543) (lf 1007715) (lf 15435874356)) (node (lf 123705863954589) (lf 14832738445) (lf 3408169) (lf 15033172052)) (node (lf 1400875) (lf 1810525) (lf 3375461) (lf 1400875))) (node (node (lf 112710479126669) (lf 12819292327) (lf 68727060930667) (lf 102265050841116)) (node (lf 10330573015638421454856) (lf 811075) (lf 14020102025499227553884) (lf 17047142454)) (node (lf 87650737709102135901454371) (lf 123709085556937) (lf 3506487) (lf 17047535718)) (node (lf 130303739125925) (lf 12913148743045081579550) (lf 3342703) (lf 130303739125925)))) (node (node (node (lf 2483101701) (lf 12819226795) (lf 123709958095008) (lf 3539325)) (node (lf 14027071633) (lf 3959857197) (lf 132507192058031) (lf 117659019165736)) (node (lf 990879889489084556) (lf 40136939708425) (lf 3547567) (lf 131954281152576)) (node (lf 30239724216359) (lf 12544182333624451366932) (lf 3195211) (lf 30239724216359))) (node (node (lf 581639) (lf 132503030849705) (lf 61029942616103) (lf 15033171975)) (node (lf 46732801155093) (lf 11732417495893935505438) (lf 111225898279995991998988336) (lf 17047060524)) (node (lf 14966579351) (lf 1053962173398220994) (lf 3326231) (lf 126457259802696)) (node (lf 57727112241161) (lf 53332287348809) (lf 3539287) (lf 57727112241161))) (node (node (lf 92918464454789) (lf 3691405347) (lf 7584161865) (lf 109961363914776)) (node (lf 84023517438318590189256710) (lf 7084410014100092207262) (lf 811059) (lf 102266795671606)) (node (lf 106113677893785) (lf 778319) (lf 3195179) (lf 2080852)) (node (lf 102815948431523) (lf 68725987057749) (lf 3506533) (lf 102815948431523))) (node (node (lf 1302673) (lf 1581239) (lf 7584194605) (lf 10469670940)) (node (lf 10268893321) (lf 5704851525) (lf 17114579134) (lf 12482936890)) (node (lf 1351717) (lf 123709085556881) (lf 3350935) (lf 1351717)) (node (lf 130303739076749) (lf 140202833862815) (lf 3457393) (lf 130303739076749))))) (node (node (node (node (lf 1204357) (lf 3288719399) (lf 8265145767599913156766) (lf 3539315)) (node (lf 927837191354318982) (lf 1384601) (lf 132507057627309) (lf 10469998620)) (node (lf 102814874558611) (lf 112163408068740) (lf 70926084087873) (lf 12483264570)) (node (lf 3557105701) (lf 132506252353681) (lf 3522881) (lf 3557105701))) (node (node (lf 13221568645) (lf 8781505959783715651750) (lf 876643) (lf 11543085063)) (node (lf 10134659219) (lf 8389140525) (lf 8855513644349823500462) (lf 17047027752)) (node (lf 6375612447) (lf 99135754527527676485861384) (lf 3178765) (lf 14362894422)) (node (lf 127004935774371) (lf 103367511432038939215151126) (lf 3375445) (lf 127004935774371))) (node (node (lf 1122313) (lf 106114751766673) (lf 131407143297191) (lf 1106044)) (node (lf 86321931657349) (lf 140200686117051) (lf 1085498367919390896) (lf 1597492)) (node (lf 53328528777241) (lf 14027432133) (lf 3490073) (lf 14362001487)) (node (lf 10920940892388331913224) (lf 48933972287513) (lf 3375457) (lf 10920940892388331913224))) (node (node (lf 110511187435657) (lf 65425170161703) (lf 109412288176133265261609002) (lf 126454038577176)) (node (lf 6715326495144419672198) (lf 8657575999) (lf 7986667575) (lf 13893025846)) (node (lf 123705863905425) (lf 1958095) (lf 3424565) (lf 17047404630)) (node (lf 1053944579064422562) (lf 123709890863261) (lf 3506535) (lf 1053944579064422562)))) (node (node (node (lf 1335431) (lf 4228243495) (lf 53332690051105) (lf 3219847)) (node (lf 5435957257) (lf 12752216234) (lf 62129856929895) (lf 100066832859176)) (node (lf 88521223397525) (lf 98531217785703672605851654) (lf 3252619) (lf 109964048269376)) (node (lf 88253503491431971867082756) (lf 5704933395) (lf 3342663) (lf 88253503491431971867082756))) (node (node (lf 11074183301) (lf 62125695672361) (lf 7315431461) (lf 12483354682)) (node (lf 1220629) (lf 8389042205) (lf 1974385) (lf 109962706092076)) (node (lf 10805829783) (lf 110514207752328) (lf 3260687) (lf 1597564)) (node (lf 6715398561535624495238) (lf 14899929286) (lf 3490133) (lf 6715398561535624495238))) (node (node (lf 40133852274697) (lf 132503030800529) (lf 15503769766) (lf 92369177608216)) (node (lf 1237015) (lf 105015911309487) (lf 974947) (lf 688180)) (node (lf 87046201075363972919820304) (lf 15906480325) (lf 3309861) (lf 1695868)) (node (lf 11342749833) (lf 14832853147) (lf 3490145) (lf 11342749833))) (node (node (lf 9887797121271134789636) (lf 11437512784544503578646) (lf 130857723322538) (lf 92369446043676)) (node (lf 13745439023113) (lf 565315) (lf 8389615725) (lf 126456051843126)) (node (lf 2617548835) (lf 62127843385361) (lf 3359031) (lf 17047486560)) (node (lf 97318390292621) (lf 53332690034775) (lf 3211631) (lf 97318390292621)))) (node (node (node (lf 873787397950718084) (lf 12819243183) (lf 106390194929469984315408416) (lf 3441021)) (node (lf 10805715081) (lf 104466155389082) (lf 132507192090855) (lf 109962437656616)) (node (lf 121506572230805) (lf 8486430125394151096454) (lf 3449251) (lf 117660629778496)) (node (lf 1368103) (lf 51132995510293) (lf 3457353) (lf 1368103))) (node (node (lf 73735) (lf 97318524526761) (lf 1603340847549022244) (lf 13422878792)) (node (lf 46731190542357) (lf 35738356211743) (lf 111225898279995991999184976) (lf 126455380754476)) (node (lf 12819095707) (lf 1794253) (lf 3358995) (lf 13422461000)) (node (lf 8486322024707295297670) (lf 53332287348821) (lf 3424599) (lf 8486322024707295297670))) (node (node (lf 79791760533807327459983364) (lf 3557187619) (lf 7047274537) (lf 102264782405656)) (node (lf 47832447000599) (lf 140200551866527) (lf 1007699) (lf 16107044916)) (node (lf 123705863954585) (lf 8707854109071898083468) (lf 3424553) (lf 15435874388)) (node (lf 10994520702001000833058) (lf 53332555817045) (lf 3391845) (lf 10994520702001000833058))) (node (node (lf 95118293049477) (lf 12819292311) (lf 8389501035) (lf 105563585773596)) (node (lf 10330573015638421438472) (lf 1614019) (lf 140203773386943) (lf 105565599039546)) (node (lf 11208532131) (lf 132505178579145) (lf 3522871) (lf 16107143280)) (node (lf 130303739125901) (lf 140202833862875) (lf 3375473) (lf 130303739125901)))) (node (node (node (lf 4630585349) (lf 16040452267) (lf 1013431976714698912) (lf 3383707)) (node (lf 14027202705) (lf 8389091381) (lf 140203907735727) (lf 123156577386536)) (node (lf 990878240020267148) (lf 57729259970569) (lf 3178761) (lf 12885917760)) (node (lf 56628540153895) (lf 12544200349672429617172) (lf 3244363) (lf 56628540153895))) (node (node (lf 1122439) (lf 132504104607919) (lf 65428391780391) (lf 15033491552)) (node (lf 46732801187861) (lf 11732412989545260630046) (lf 111225898279995991730552880) (lf 12214255668)) (node (lf 14966841503) (lf 1679437) (lf 3375385) (lf 131954818023496)) (node (lf 10920940892388331929636) (lf 53332287348761) (lf 3211615) (lf 10920940892388331929636))) (node (node (lf 110510650499205) (lf 3691405331) (lf 7584161833) (lf 10201194520)) (node (lf 84023517546408279781031942) (lf 9371810785588483047582) (lf 679987) (lf 105565330604086)) (node (lf 123705863938201) (lf 909391) (lf 3244331) (lf 123159664394326)) (node (lf 129204227498147) (lf 53332555767837) (lf 3539301) (lf 129204227498147))) (node (node (lf 1433745) (lf 1499305) (lf 8389501005) (lf 117658213859356)) (node (lf 10268876937) (lf 5704884293) (lf 140203706269886) (lf 117660227125306)) (node (lf 2751766563) (lf 132505178579089) (lf 3375425) (lf 2751766563)) (node (lf 792728653582860428) (lf 140202699612375) (lf 3482023) (lf 792728653582860428))))) (node (node (node (node (lf 1335429) (lf 4228259887) (lf 9371954918371161129118) (lf 3252619)) (node (lf 1187857) (lf 105565331456152) (lf 131957302051020) (lf 17046929436)) (node (lf 120409073885339) (lf 1630279) (lf 3187075) (lf 17047175226)) (node (lf 2751766533) (lf 8265082710607389065360) (lf 3547567) (lf 2751766533))) (node (node (lf 10000375941) (lf 1450033) (lf 811043) (lf 425991)) (node (lf 10403094675) (lf 8389140509) (lf 9372026984762365821102) (lf 11543150636)) (node (lf 4228112407) (lf 114912455614601) (lf 3162383) (lf 15033983072)) (node (lf 127005338443943) (lf 103367511405016791359471638) (lf 3391829) (lf 127005338443943))) (node (node (lf 22541666164741) (lf 132504104607917) (lf 15973802182) (lf 2080775)) (node (lf 85772108734610) (lf 140200686117047) (lf 132507124760752) (lf 13422362676)) (node (lf 53328528744465) (lf 14832771277) (lf 3522841) (lf 15033172047)) (node (lf 11342766245) (lf 53332287234073) (lf 3408225) (lf 11342766245))) (node (node (lf 110512261177481) (lf 65425170161687) (lf 16040960235) (lf 131951596797976)) (node (lf 7895918115861830975622) (lf 11806492703664705503264) (lf 8389615723) (lf 12214501430)) (node (lf 123708011454609) (lf 1712209) (lf 3473717) (lf 126458870415456)) (node (lf 1417261) (lf 123160135155916) (lf 3539303) (lf 1417261)))) (node (node (node (lf 1335443) (lf 7449468967) (lf 106390194929471084095537232) (lf 3375485)) (node (lf 82209907429036952849055752) (lf 12752216218) (lf 62129856929839) (lf 102265856147496)) (node (lf 88521223397517) (lf 98531217821735768159698950) (lf 3293443) (lf 12885549120)) (node (lf 95119098552483) (lf 5839151123) (lf 3375433) (lf 95119098552483))) (node (node (lf 13221666949) (lf 62126769446953) (lf 1603340847951921220) (lf 12885426183)) (node (lf 29138736029715) (lf 11658630516849915559964) (lf 62129856913489) (lf 11543412780)) (node (lf 12819112095) (lf 114362699792520) (lf 3293455) (lf 2080835)) (node (lf 8486285992611741450374) (lf 14899929238) (lf 3539285) (lf 8486285992611741450374))) (node (node (lf 40134926016521) (lf 132504104607889) (lf 130857387475110) (lf 94568200896536)) (node (lf 30238247673875) (lf 105015911309471) (lf 974931) (lf 14362001460)) (node (lf 88521357631641) (lf 13758931085) (lf 3309863) (lf 2080975)) (node (lf 11879653513) (lf 14967070875) (lf 3514795) (lf 11879653513))) (node (node (lf 95117487743109) (lf 11437512780695877238806) (lf 1941613) (lf 10469408796)) (node (lf 10330573015638421454868) (lf 581699) (lf 8389615709) (lf 131953610063926)) (node (lf 2886000675) (lf 62128917192721) (lf 3408183) (lf 131956831289446)) (node (lf 130304007577771) (lf 53332690001951) (lf 3285391) (lf 130304007577771)))) (node (node (node (lf 1089541) (lf 16040468655) (lf 123710025212113) (lf 3473789)) (node (lf 11879456905) (lf 4362559541) (lf 140203907735787) (lf 11274936360)) (node (lf 720662262378037388) (lf 8486466157489704943750) (lf 3482023) (lf 123158187999296)) (node (lf 30239321546787) (lf 12544200349672429731908) (lf 3490121) (lf 30239321546787))) (node (node (lf 188423) (lf 106114751783085) (lf 1603340847951675428) (lf 1106004)) (node (lf 29138736029701) (lf 34638576148527) (lf 111225898279995991999184944) (lf 131952938975276)) (node (lf 14966579355) (lf 1925325) (lf 3326229) (lf 117661166649416)) (node (lf 1384489) (lf 48934106603593) (lf 3473751) (lf 1384489))) (node (node (lf 79791760605864921497911300) (lf 3557187603) (lf 62129454243881) (lf 105563317338136)) (node (lf 47832446984211) (lf 140200551833775) (lf 1007667) (lf 1015860)) (node (lf 123708011454623) (lf 663631) (lf 3457321) (lf 16107044948)) (node (lf 10994736881380318609451) (lf 68725987057755) (lf 3424613) (lf 10994736881380318609451))) (node (node (lf 112711552966797) (lf 12282290327) (lf 8389533805) (lf 10469531676)) (node (lf 10268893333) (lf 1630403) (lf 17114710238) (lf 13087752250)) (node (lf 11476983971) (lf 114912724066449) (lf 3244349) (lf 17047617648)) (node (lf 130304007577765) (lf 140202833862871) (lf 3408241) (lf 130304007577765)))) (node (node (node (lf 2483200005) (lf 12819226791) (lf 123709957996704) (lf 10200743943)) (node (lf 7674638256168252833928) (lf 4362510381) (lf 140203773485287) (lf 126455112319016)) (node (lf 990879889489035404) (lf 99135754527527676485877828) (lf 3211529) (lf 17047224384)) (node (lf 56628540137507) (lf 1761367) (lf 3293515) (lf 56628540137507))) (node (node (lf 1237127) (lf 106114751766697) (lf 108203214782563847118798918) (lf 15436144742)) (node (lf 46732801122309) (lf 106115691405495) (lf 111225898279994892218925104) (lf 12482723892)) (node (lf 1318945) (lf 6241755205) (lf 3408153) (lf 13422788680)) (node (lf 89464347790445215167578120) (lf 48934106505241) (lf 3277151) (lf 89464347790445215167578120))) (node (node (lf 110511187370117) (lf 3557072917) (lf 7047028777) (lf 10201235480)) (node (lf 118207768879251) (lf 1581121) (lf 13651140118577370775602) (lf 13087719478)) (node (lf 106113677893777) (lf 1712335) (lf 3309873) (lf 126458199326806)) (node (lf 129205167038635) (lf 68725718556749) (lf 3359079) (lf 129205167038635))) (node (node (lf 1302663) (lf 1499289) (lf 8389500973) (lf 123155772080156)) (node (lf 720660063086346376) (lf 5704818693) (lf 70926889525345) (lf 123157785346106)) (node (lf 3557072931) (lf 132506252353737) (lf 3408193) (lf 3557072931)) (node (lf 1062946280693907596) (lf 122610245099679) (lf 3359091) (lf 1062946280693907596))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x12460d084910881 0x139406a83bd074d 0x5840a980848ef7 0x1df614481fe82a7) (w 0x131a2b1c6130ac5 0x15923bfc385049a 0xce41f445658a2a 0x142c303859c87d3)) (q (w 0x169a3c0c0010666 0x146c2c247838c26 0x1e162fe85d88b0b 0x1e2621887878ace) (w 0x1436000850d0a15 0x1e4284860d0a51 0x18742b6478b8002 0x1e3e30e85de8f1b))) (q (q (w 0x10c422087918ba6 0x138c2118183033a 0x1e561c2841c8f27 0x27a3cbc6130c21) (w 0x59420f4799808a 0x146628c85ac8f37 0x1a523cec38909bd 0x59c042479f8502)) (q (w 0x5dc0da47a182ae 0x1e428985308f47 0x80a3d2c58d0a63 0x40c14747a780e2) (w 0x149c305851c8f53 0x137a02bc07900ae 0x115439d451d8bfe 0x1eb628c85688f57)))) (q (q (q (w 0x15aa3d7c6130a7d 0x2a4072456b8a36 0x146c2ba47b18266 0x1ece3cb85f68aeb) (w 0x17323dac6130b8d 0xfac27d45cd8b9e 0x18342cd47b78562 0x1ee603c83330a52)) (q (w 0x3bc2b6861d0a79 0x1ef630e85f48f77 0x15423dfc1370211 0xfdc27b47c18f1a) (w 0x1bdc31680148f87 0x1f1630485d68def 0xcba3e3c37f0841 0x1c8c00a47c986fe))) (q (q (w 0x156e306855a8e47 0x92e355824b0d6d 0x92c11f82430e35 0x1ade3da85a68497) (w 0xe6a3dac3110899 0x14542e447cb8712 0xcb41a283048a2b 0xb141474345865e)) (q (w 0x1f3e30985d48f9b 0x2123e8c5170acd 0x16aa3e9c215025e 0x2123eac5d90bfa) (w 0xbdc19647d78586 0xb1c27c47d985ea 0x1f6e2fe8616858f 0x13e23eec3110761))))) (q (q (q (q (w 0x86c04247df8932 0x1f8e158828e8fc3 0x1f9614f82a30d71 0xe6a3f3c2a30cd1) (w 0x1ef42ef47e98f5a 0x13fc1ed84148f7b 0xb2416580848fd7 0xdce1b984208fdb)) (q (w 0x1f823f7c2350109 0x1f861478293025e 0xb043eb47f18256 0xccc28985a08faf) (w 0xb3c14745138a76 0xb74147453b8206 0x1fd60ed82928fe7 0x2123fbc3f709f5))) (q (q (w 0xa323fcc2d305aa 0x166c19947fb859a 0x2ae08280aa8ffb 0x2123fdc1d90ff5) (w 0x7fa3ffc7fb0a76 0x18242d4480188de 0x1c5a402c6151007 0x131a403c15b02ba)) (q (w 0xc7a404c49d0476 0xe92405c321011a 0xf3c203480d8712 0x874146480f826e) (w 0x204623384a70446 0xcca409c4230861 0x212283c5070b32 0x8f404245998706)))) (q (q (q (w 0x8ec0424815849e 0x111622281d08477 0x4c609880990109 0x15e629685ef0af1) (w 0x42215ec079057a 0x16c240bc0a7079a 0x11640e048198c3a 0x6740de481b833a)) (q (w 0x674135481d88aa 0xdac191481f89c6 0x134c218432388c2 0x15162e785449043) (w 0x208e0cd82b704d5 0xd52412c0770405 0xe6a413c301004e 0x14407a48298176))) (q (q (w 0x20aa416c3c51057 0xbec1ce482b828a 0x1f2e17d87ca905f 0xe6a417c3c1105d) (w 0x20ba418c43309b2 0x524077483387ba 0x1140e248358786 0xbec22d8436906f)) (q (w 0x103620680ee9073 0x1e742d2861d0bfd 0x108c1c484e10736 0x1e76211842e8bff) (w 0x169a41dc7cf0aa5 0x167419947af8f5e 0x654183844c907b 0x21061b58414907f)))))) (q (q (q (q (q (w 0x1552421c0b51055 0x145c2ab45558c12 0x211629480788a2f 0x150228dc51b0a8d) (w 0xf1c41545418c12 0x17663ed85d88a8f 0x176421747db89e6 0x91411b80849057)) (q (w 0x21261848442908f 0x9b2145c1030515 0x155a425c0d509ca 0x13741cc45578fa2) (w 0xbec3ce47d184c2 0x213612982608f3b 0x33c3c5484f830a 0x13541cc485181a6))) (q (q (w 0x21561ed839890a7 0xe6c42bc7d5085d 0x21661c483b705f6 0x10c242dc25304dd) (w 0x108c22a881d1076 0x61422e81c490bb 0x16862d0833290bf 0xe62430c2a30e3d)) (q (w 0x1e3c2a848638f5a 0x104428a85b490cb 0x16d624c84468a2b 0x2154279825f1041) (w 0xf6c2d385d50c22 0x1a603483308bab 0x1674410c6070a41 0x139c42f833300aa)))) (q (q (q (w 0x219e23b84f309d2 0xcc40ca8045037d 0x10c421187190892 0x219c30a86090bae) (w 0x195c0348691030a 0x1c3c384862f0176 0x195a0dfc70d08ee 0x13dc38f4867850a)) (q (w 0xc1c1d3486987d6 0x12d4245886890d7 0x184c2e385f7081e 0xe2423b84ff0baa) (w 0x212c36e486d87b6 0x1c7c27d82b105a2 0x13cc1f586f509ae 0x171c30c840f053a))) (q (q (w 0x187430985cf0ada 0x21542d285a70b5a 0x1a4414286570176 0x11dc27f886d08ba) (w 0x1c5c38d83db0712 0x1c4a436c7130d82 0xbe40df486f876a 0xf6c42a8397017e)) (q (w 0x11dc2ea86130aa6 0x6fe27f87130d82 0xb4432b80d50db9 0xbe427c869100d2) (w 0x10c4217871f030a 0x1bd426584d3101a 0x18642ed829d09e6 0x16cc0df85ad0b9e))))) (q (q (q (q (w 0x12c443485d50c26 0x13fc437848b095e 0xdbc1b4836708ee 0xe24360836b0e1a) (w 0x1e2034c71307b6 0xc1c29483a307de 0x428483290c1a 0x10c411484cd084e)) (q (w 0x1a4422e8185096e 0x2fc17c8657050a 0x21541cb80bb0166 0x16c42fb85a90bae) (w 0x185430e86130c12 0x1c24317860f0c22 0xe2423b84ff0e1e 0xfbc1d141bf87b6))) (q (q (w 0x8a40cc8079061a 0x16cc2a981c50382 0x1a4422e85d50c26 0x195c02a8001050a) (w 0x2ec05980bf04be 0x13fc38787090c5e 0x12da0ccc38908ee 0x11442208079040a)) (q (w 0xe8c406830d0242 0x9aa257c3890822 0x219a2d4c4b7040a 0x117418686910ef6) (w 0xb4436e85a908a2 0xfbc27d80790562 0x171c2fb84af07d6 0x184c2b685b10bbe)))) (q (q (q (w 0x21542d285a70c3a 0x142c29085290332 0x166c303860d0b16 0x139c38f83330b3a) (w 0x135c26584d309d2 0x6fc14e84f30dea 0x1c3c384862f00d2 0xd9c23b84ff10de)) (q (w 0xdac386836f06d2 0x1c4c1ed83890d82 0x1c5c437871b10da 0x1c40ac811e80d3) (w 0x6fe24c84488333 0x12be0d3849b0891 0x63c0d281db02f1 0x63c0ed81fc834b))) (q (q (w 0x148623581e28a17 0x1122294c49909ed 0xe9a0d3c1a70942 0x166e183856d8712) (w 0x16761b2835f098d 0x2121f4c33707d1 0xca216bc2d705b2 0xeb216cc2f505ee)) (q (w 0xf2c1d645a787ee 0xd44233833a8b53 0x131a2d6c4c70992 0xe241cc45b18916) (w 0x175e06f83ae8bab 0x177e26c83910865 0x155e13085570379 0x1fb4042823705d5))))))) (q (q (q (q (q (q (w 0x125c24184c48c23 0x21b624c84c690d3 0xc12437c2c505d5 0xb642d6430585ea) (w 0x16b6038811685b3 0x207a438c3cd051d 0xd441f3487384a6 0x14b62f7852c90eb)) (q (w 0xaee15d857900f1 0x3fa2bcc2290462 0x107a2f7c0cd008a 0x152243bc36306be) (w 0x149e03c85270c16 0x20522a4c4990985 0xe5a305c2c50f52 0xa7433948798bbe))) (q (q (w 0x182c4374673855a 0x21ee04387b88c17 0xa3243ec49709f1 0x10413c487f83be) (w 0xd4c0ff4881807e 0xa240fe435386a2 0x7760ee81788513 0x212441c1db0519)) (q (w 0x147211cc2490472 0x2643e9451d8c3a 0x22160ce81c08fa7 0x1e2284c5090001) (w 0x14e629c852d8a5a 0x221e1c480d50749 0x106a444c311088d 0x108c220488b87ee)))) (q (q (q (w 0x223e1c08084911b 0x203a3d8c03f0f61 0x45440b480f86c6 0x148610e8520902f) (w 0x6c218ac2f70629 0xd9425541b18082 0xc4e17b83128957 0x101217bc2f7062d)) (q (w 0xd94254431786c6 0x129e1b284a6880b 0xc0a251c3650945 0xd8c20342f585ea) (w 0x6d602081b48607 0x12920d6c0410359 0x1040d7440786ca 0x6ce02081b2835f))) (q (q (w 0x392252c2190f45 0xfc07440e5807e 0x39e01f80e681d3 0x1aa1afc35f070d) (w 0xd8c098406b807a 0x36e01b80da8263 0xdc206ec03701b9 0xec185437186ae)) (q (w 0xc3601d830c8617 0x14a187c03b061d 0xd402a4053806a 0xe1e1ad83f080ab) (w 0x124a1f8c35b07e5 0xe40d1435d86ba 0xfce15f828e8347 0x221a248c4e30921))))) (q (q (q (q (w 0xd402b44938772 0x12a622a879280af 0x1fc21a2c7d90689 0xd9440840838106) (w 0x1e8e1e088428f27 0xb623ecc03710a1 0x8bc2bc42d98b3a 0x144628880008af3)) (q (w 0x1e2000c50f0001 0x14bc03c450f8a56 0x23e299808e80f3 0x5ca051c5350145) (w 0x167c19941738a96 0x11962f484648667 0x137a295c60109bd 0x181426f452f8c06))) (q (q (w 0x28e30e80a289bf 0x11920b9c61d02e5 0x17f42ca44658c3a 0x14d62fe85e28a67) (w 0x165a2a5c5fd0bf5 0x173c2dc45958b9e 0x14ae309852a8b2f 0x14ba2c9c6090b25)) (q (w 0x161c2ac452f8c12 0x23e2c3808e8ab3 0x14222c3c60d0bd5 0x18343fe45098c1a) (w 0x162e303858a8b3b 0x1e2000c5c10001 0x170419940798b82 0x148e2bd85228667)))) (q (q (q (w 0x144229bc57b0a6d 0x1c8400a45118af6 0x167e34980148af7 0x522dcc7310029) (w 0x1c9400a45c18e52 0x178e36280148b9f 0x522f4c70b0029 0x196400a45eb8dbe)) (q (w 0x17f639680148bf7 0xcea00ac7270029 0x2419d40118022 0x4e009833a8013) (w 0xc32185c2ef0615 0xbbc187430d85de 0xc2e1ac830a85df 0xbba186c3590619))) (q (q (w 0xd8418a42ef86b2 0xc4e1b08312861f 0x129217bc36105ed 0x18d42bd43158082) (w 0xd86311859e8677 0x1702252c6490b71 0x18e42e7457b8c7e 0x16e631b87228b3f)) (q (w 0x17a22e0c6290bc5 0x18ac2f545cf8c62 0x17a631085fa8bc7 0x522f5c6450bf9) (w 0x139424940158c7a 0x1fe03f80828927 0x76c0ef80110b9d 0x1c440ef80090e22)))))) (q (q (q (q (q (w 0x4c00481928107 0x17ee0ff81fd0906 0x9b22fec25304d5 0x614336460184a6) (w 0x18161e682928c07 0xa2e3eb828b0109 0xa2a303c4770d41 0x27a11bc237048a)) (q (w 0xb44146460980b6 0x40c16782908c1b 0x95412b850c8c27 0xfce08383f28c3b) (w 0x15ba311c2d10529 0xe0404f46358ac6 0x4141474637848a 0x18f624f846c8c73))) (q (q (w 0x7f2324c3850991 0x2a4074465980e2 0x1e9417746938266 0x65c3ec46c586b2) (w 0x212c3db84928dbf 0x1b7e0cd86de8e17 0xcaa191c0510645 0xe5420a432b8622)) (q (w 0x11841b5882d064a 0xe560a483c300a2 0x1de2390c3690f71 0x7e4260472387ee) (w 0x1c403b835f098e 0x4400485ce83f3 0x242e0435f8026 0xe62392c0130022)))) (q (q (q (w 0x33c0514727871a 0x11c0e040a3871a 0x14423081c4808f 0x18d631a82608e53) (w 0x1cb622f82fb1061 0x1036249840d0731 0x1032398c4230885 0x15a440c85450a32)) (q (w 0x3541c483c30ac2 0x67422a8730881b 0x162c186473189c6 0x14402587a58a1e) (w 0x3c415c82b7033a 0x1514425826f074e 0x15842b4878d1032 0xade06a84e504b2))) (q (q (w 0x1e023dbc2fb0865 0x1f723f8c0b3017e 0x15041ca47fd84ee 0x160c2e685810b26) (w 0x160640c853c872b 0x8bc0a4839505cd 0x2400885e2872b 0x10c22f1c6e50026)) (q (w 0x1b2c39248118306 0x14fc3c1882e8d97 0x16ac3c284328e4b 0x210e3e78590905b) (w 0x2d41ee87250f45 0x108c22a84308e4b 0x214629a85668f47 0xd601b803501e1))))) (q (q (q (q (w 0xd7a443c3c50e59 0x33413c435f8e22 0x1e143964711832a 0x1374414472d8a32) (w 0x176c2b5851904c2 0x942448c4330bba 0xe62449c08100f6 0x10c21eac38b07aa)) (q (w 0x221a44ac471084a 0x1672443c0bb030a 0x225e44a843705fa 0xe620a6c5270299) (w 0xe6a1e4c38b0792 0xe6a176c2f105da 0x110a178c399067e 0x5f4218433f8852))) (q (q (w 0x149e15884f88853 0x4c00480110bd5 0x2c41cd48998e9a 0x10b42d08511071a) (w 0x1672238c47908e2 0x11e644a889708f2 0x12da15cc2b904d9 0x1dc1aa448f891e)) (q (w 0x9ac36f826c912f 0x10a621384288dbf 0x3ca44dc0510641 0xe5a0a0c14101a6) (w 0x157c119489d8716 0xa6414e86c08467 0xbfc0c388308abf 0x143244fc7cf0f06)))) (q (q (q (w 0x13da450c83d084e 0x8a424748a3892e 0x96406982b8891f 0x208e12c88228573) (w 0x48609081290821 0xe6a094c0710c6d 0x9143d34637871a 0x3b6076826e914b)) (q (w 0x1d7639c83110eb9 0x229e30a88030739 0x1faa454c3c310a9 0x51e1e1836f028e) (w 0x13ca3f5c3b90ba9 0x229e1e183db114e 0xe5a455c5970ae5 0xbec22f842f09b2))) (q (q (w 0x22be3d780f0915b 0x8840d648b18736 0x2042223c44d088e 0x91c175447f88fe) (w 0x22ce245843e9023 0x14561e185150925 0x12741fb87a1083d 0x96c12e85088f43)) (q (w 0x8b423d885c916b 0xfec44748b78306 0x15c2447c41b0842 0xdfc19848b98a6a) (w 0x22460c288909177 0x136c26c87e904c1 0x8ea3f4c1851122 0x22ac249423b849a)))))))) (q (q (q (q (q (q (q (w 0x220c2f548919096 0x62c13048ab8c72 0x20bc3ea8436917b 0x13e23eac2fb08be) (w 0x1bd245fc21f0442 0xa6435f48c18abe 0x13da462c2a31187 0x165c2f248b39166)) (q (w 0x5160a280ee918f 0x23261d2858101dd 0x15ca3f4c0bb0fd1 0x165c2b448cb8a32) (w 0x2ec206884e919b 0xe8c3c185b2881b 0x32a467c3890732 0x110a063c0c7000a))) (q (q (w 0x14d421983210372 0x16cc2db87cf0a66 0x1ebe3d788348197 0x12f2468c47b096d) (w 0x13da469c36b08c2 0x108c06548d587d6 0x6143d140cb88a6 0x212c26e83a48f47)) (q (w 0x1c8246bc0d5077a 0x1e3c2c7436f86de 0xe8a390c31f087e 0x1adc1cb48d98712) (w 0x3d412f81c48d6f 0xc1212fc5550a82 0x1eec30045418696 0x236e1b584128f77)))) (q (q (q (w 0x9e2463c8c70751 0x11a40f248dd8356 0x2ec42a41e583fa 0x6140de44698712) (w 0x9d41d748df88ba 0x1bd2470c3f70fee 0x1c1413d88e3918a 0x239e17d87e891cb)) (q (w 0x13ca431c4d510c5 0x61440948e989a6 0xfac459481388ee 0xfbc1f687b89167) (w 0x206c18d844287db 0xe5a475c4e3033a 0x23be2f088ed8f06 0x1954382828311c5))) (q (q (w 0x10bc421831e8cab 0x2c405c85089087 0x70c3e0827091c7 0x1afc1e288e691e3) (w 0x15b2479c6550df6 0x23d627180d50612 0x5f623a817d0f01 0xb62479c45911e5)) (q (w 0x1f1c20f88f78796 0x940358095012e 0x23e61bf8329065e 0x10461e183db0821) (w 0x4e427d48fb8292 0x9bc26d844291fb 0x16ec2db85750a6a 0x22e422148ff89c6))))) (q (q (q (q (w 0xe9c26e84d904de 0x3541df830911fe 0x23cc37c44dd89c6 0x33418383b091e7) (w 0x1e343c7826f0886 0x108c05d884f0ac2 0x67427186550df6 0x23fe47286db04a6)) (q (w 0xef43c184690df5 0x23e413786ff0ade 0x23fc37e82f701aa 0x6dc07587050c5a) (w 0x67427184390caa 0x239436d825311e6 0x213c3c388128c5b 0x1b6c32a87050176))) (q (q (w 0x1bec316870311ca 0x9ba316c4550d7e 0x35412984691196 0x1b6c12986be8e07) (w 0x4ec072478791ca 0x111c1d6800f1197 0x1be4479c3110fba 0x159c28c8785110e)) (q (w 0x1afc05d884f0ad2 0x6dc07586fd0df6 0x1c0432a88e50db6 0x20fc2b646f98c5a) (w 0x15843c6881904de 0x1afc1dc80bb109e 0x1e1c31687010df6 0x195437c80d509ca)))) (q (q (q (w 0x3c2316c8e50db6 0x65c3c546558372 0x16f41c346f98336 0x231414086f4870f) (w 0x18b6316868f0e0a 0x207c0ce84db0881 0x13dc09e84f88d1f 0x21b42cc86fd8932)) (q (w 0x1e1e0a880848e0b 0x11223c5c2431049 0x12544444887892a 0x1e1e0af878691cb) (w 0x143247fc185086d 0x814220490182fe 0xb2427c49038412 0x109445049058942))) (q (q (w 0x11c41c5839a884b 0x1364217442d885a 0x2bc13044718736 0x13ca057c18504ae) (w 0x1954137425790a6 0x86c10f81788cab 0x228635b840e843f 0x17dc3c187cf1061)) (q (w 0x241e17d845b097a 0x242615682a10e39 0x64e002800f0325 0x242e28185050ee9) (w 0x1a638a80690e39 0x239e1e2845f11cd 0x1d7433187530d3a 0x24361f087ea8ebb)))))) (q (q (q (q (q (w 0x3d2487c3f509f5 0x39a05bc0b70092 0x12c423240e78266 0x16f41f8413386de) (w 0x119c25544b18a12 0x108c22884308b7b 0x13e2489c4771223 0xb261648915893a)) (q (w 0x1f5a48bc3830991 0x95a48cc2c50e9e 0x176c3e285190c2a 0xc12489c4771226) (w 0x23402b491b869a 0xc141a684c8923b 0x12dc3d984f2923f 0x39a3d9c47707b6))) (q (q (w 0x11ac14a40a98152 0xa5612087a681cf 0x12da490c47709e5 0xac427d47bd8f7a) (w 0x354463843e9247 0x2352463c4e30612 0x235621f83a90916 0x1c5a492c5970bb5)) (q (w 0x10fa493c4ff0a02 0x16f426349298f22 0x249421945bd8992 0x108c22982fb11ea) (w 0x114c211884891eb 0x62423d89109093 0xc4e0218312924b 0x422216c17f0859)))) (q (q (q (w 0xa3c04f83550222 0xc401181eb03e6 0xfa2037c06f000a 0xe0420f841902c2) (w 0x1de2495c407061e 0x12cc099492d8546 0x4c00884a48267 0x116426e44b38e9e)) (q (w 0xef40a2492f833a 0x77c149414581aa 0x24ce47685909263 0x9ba49ac1d90519) (w 0x18d612980bb0c6a 0x24de22b822f0379 0x12ca49cc177035d 0x1292259c74f0012))) (q (q (w 0x47c08c8075020a 0xc3e021830e9277 0x1fa17bc04305ed 0xec362407f80f6) (w 0x230646288c08d8b 0x28a3cec4530f39 0x59c09440a384ba 0x11a61e184688253)) (q (w 0x23ea3c5c4850f15 0x14141ca48fb8a06 0x204e22b8812872b 0x223a47ac3bf11e9) (w 0x138c347487790ee 0x223e27288d68d1f 0xfb201cc0390df1 0xd5c1b743ed86b6))))) (q (q (q (q (w 0x1be61df88c686df 0x23aa1dec3bd0e05 0x13fc3d9470388b2 0x231e021892a8f67) (w 0x112a099c3570265 0x28a020c0410086 0xd943d040a38162 0x112e03e88c686af)) (q (w 0x1a8a3d0c10707a1 0xa0c14086690a8e 0x20cc2d7851b1212 0x1cb42b34547817a) (w 0x9fc378884f0ad2 0x1cb60c288e70cd2 0x11bc26184990ef1 0xbec1cd84d9086a))) (q (q (w 0xacc13544358782 0x5fc0e887d9032a 0x134267843502f6 0x2dc07a839b008a) (w 0x151428c8785106a 0x15842b485670f1a 0xf0417d874b0e56 0x1fca21ac2530292)) (q (w 0xffe08383fd07fe 0x77c241849508d9 0x1e2c1ff8899092b 0x90c21a826102f6) (w 0xa7c129862d0d72 0x19a438e86f1052e 0xa14140827d095e 0x1a141e0872d0d46)))) (q (q (q (w 0x10d636b87590a8e 0x4c411c8137022d 0x112426181f90426 0xa3c09e83028263) (w 0x126424d880f07fe 0xf2c083811c8e5b 0x7e409884851132 0x18b435c84950e5a)) (q (w 0x9fc38e8297053e 0x2b405d86690506 0x1a14322874d086a 0x1b5c3ac876b0a8e) (w 0xff43bc41318e7e 0x1214241889883f3 0xebc3918130886b 0xb8440e4131861e))) (q (q (w 0x4c41d84547903e 0x15d42ac85468263 0x94c0ce84430bce 0x1bc40c2845509c6) (w 0xa1413f871d0d46 0x110a2a3c4230506 0x138c0ce884f10a2 0xff425547238846)) (q (w 0x131c2648483086a 0x1ffc3fd82490706 0xa7c31686850d72 0x19143a682971212) (w 0x1bc413d872d8e3a 0x2ec1d786a30e46 0x1f743b885470cd2 0x1b5c3ac83b1060e))))))) (q (q (q (q (q (q (w 0xa7c35c47f38262 0x122c23784c30486 0x1e3c3c2843f0862 0x94c13085610ace) (w 0x9f438e86f109c6 0x2ec21187f30502 0x1f743b885470cd2 0x1b5c3ac83b1060e)) (q (w 0xc9c26347f38262 0x10fc0ca848b03a2 0x17f2221c3070886 0x5240ca841305ca) (w 0xc9c3b581d10786 0xa3a407c36706fe 0x10d41e783ff0446 0x1a1440784c9098e))) (q (q (w 0x173414b89090c5a 0x110c2f385e50aea 0x9f438e86f109c6 0x1ae435182430502) (w 0x1fcc0bd8189030a 0x19a421183af07d6 0xc1c3ee87710a8e 0x4c436b87590762)) (q (w 0x13240fc843487ff 0xa7c38e41f98486 0x1ae42a3c2810887 0x115435183af03f2) (w 0x1b5c3ee877107fe 0x127426141f98262 0x100c1fe8085086a 0x1de42f2c6450e9a)))) (q (q (q (w 0xe0c2a386b90486 0xffc22a86a303f2 0x1b5c1d787dd0ee2 0x125c44c41318262) (w 0x179421a837d0986 0xc3a0fcc77907fa 0x4e424c849d0b32 0x17721ffc4fb09ee)) (q (w 0x115439145998aea 0xeb41ff87788bcb 0x4c4322874d03f2 0x38c070828683f3) (w 0x7e412182470472 0x38e09886450e9a 0x4e409d84fb0ef1 0x17943b841f98262))) (q (q (w 0xd141ffc3070622 0x1439f838300d6 0x19a407280bb11ce 0x1c8e37886a30eb2) (w 0x7e439182830885 0x1b5c07186b90262 0x7e413d844283f3 0x151c07186b90dae)) (q (w 0x38e36b80e30d72 0x45c18a809503a1 0x7cc0fa8499014a 0x131c3bc80e5010a) (w 0x90c09c821b0992 0x18b435c828f0526 0x242414b829f0d0a 0x19143a682850f62))))) (q (q (q (q (w 0x7d414941398e3a 0x132421a8107022e 0x1a1431686b90472 0x1d344848297053e) (w 0x13da0fac71d0c8a 0x3dc0fa41f98756 0x4e414380e101f2 0x38607186d70262)) (q (w 0x1e8c3b88311088d 0x205400784c908de 0x1a8c322874d01ca 0x4ec1ff83ac81f3) (w 0x1cfc2b3878501f2 0x1a8c05d88e7109e 0x38414182810cd2 0x1d6436b81310de2))) (q (q (w 0x89c41b40e181c6 0x11bc17c84c90662 0x145c3c287a30866 0x3e622a8423030a) (w 0x107c3428111051d 0x1dac484862d0832 0x150c41a82970e5a 0x2ec38e877101f2)) (q (w 0x1cfc3da88e70e7e 0x9dc351866911ce 0x9f413f827b04ea 0x1b5c3ac80e301c2) (w 0x10ca070c131019a 0x1f3c28b85350e06 0x674137856f0ae2 0x614211825309c6)))) (q (q (q (w 0x4c6473875881c7 0x4e639f88e70dad 0xa3a0fac3f70bad 0x7640fe421b820e) (w 0xffe30586f284ef 0x1b6c378829d0d79 0x150e3c187d08887 0x95a2a3c2c90de5)) (q (w 0x1e1a12bc7830f2e 0x151e31586e50a8e 0xa322ebc28311f1 0x80a0f0c2c103c2) (w 0xa0c06446b980ea 0x1b941ff84428db7 0xd2426143ff8c56 0x151c1ff4443898e))) (q (q (w 0x151e160829087ff 0x1c9a315c2c50519 0x2e444f46e58162 0x1c8e05d83988e07) (w 0x2ec45e842d04c1 0x1c9e08387f4885b 0x5dc0d486590515 0x11dc21b41a982ea)) (q (w 0x1d3615186508e5b 0x207a3f9c23705b9 0x1a7a2ccc2530b32 0x1dba3fac6a108a2) (w 0x1fd4407c45508ba 0x1fce10a87f28feb 0x17ee0ff84850bf5 0xa4c10f81350109)))))) (q (q (q (q (q (w 0x76c006818f0cb2 0x88c0fd846c9067 0x4d43ff82dd043e 0x4c3eb87f90526) (w 0x34393807700e2 0xa8c386483783b6 0x1f9c32848518d8e 0x94c425489f8292)) (q (w 0x1c5a46bc6dd118f 0x1dac475c6d10546 0x227e44f82e69257 0x1c9c11c88330bf5) (w 0xa4c09a8837001a 0x1a4a419c1db051a 0x21404b80ff04ea 0x24f609a87d3042a))) (q (q (w 0x1a8c378885d0ee1 0x1b54117868a927f 0x250e22482f69283 0x1c743ba822f127d) (w 0x1b742cc8812927f 0x251e38c89458d82 0x1c7c4a4c2a30db1 0x1a840c286d49297)) (q (w 0x11bc0bd8430929b 0x1fba4a7c1ff03fa 0x1fbe006850b0482 0x1b7241bc8371105) (w 0xd9c3cc49518546 0x11bc0bd84bf038a 0x5e23ccc1ff03fa 0x21ca4a9c1bd032a)))) (q (q (q (w 0x1b424aac81d0f82 0x194436386cd072a 0x2566473874092af 0x256e32b88e70e19) (w 0x113c18b83ab01fd 0x1f3c43c495d89ee 0x234c48385f70f06 0xf041b5895d0916)) (q (w 0x4541f2876b1216 0x1fcc31e82930026 0x94403d809704fe 0x5d40bd87d3042a) (w 0x7fc11b871d044e 0x19a417d877508ba 0x1c9c3ac873f11ce 0x63c35186d7001a))) (q (q (w 0xf4c41b81db0402 0x129e10b84a6920f 0x1de2483c9071105 0x241c1aa80130c7a) (w 0x76c003872705ea 0x8544414907906e 0x8dc483809d04a2 0x8040c7800d03fe)) (q (w 0xcc2483c83703b6 0x1c2538337060a 0xe6c3d6884e894f 0x1dac05682f9076a) (w 0xa1c3cd80ff0662 0x183427a86f10d26 0xe241468293094e 0x1d8c04c8097013a))))) (q (q (q (q (w 0x113410b831104a2 0x8dc0ba89070892 0x1b5c006875903fe 0x76c100818f0d46) (w 0xac44aa44a7906e 0x1de4306828d0de2 0x1a8c253879b8ee2 0x5ec0c782270dae)) (q (w 0x76c41b820103fe 0x241e1588882894f 0x6540d585fd0de1 0x10c43b884cd02f2) (w 0x154c3c687cf0f46 0x241c4a981850aa2 0x1b5c22e81db030a 0x46a4a9c2270eea))) (q (q (w 0x40c149495d86a2 0x7dc4a986a30fde 0x76c41b84a708de 0x145c2a5879892a7) (w 0x1fe4378884f0ace 0x1dac48587790c1a 0x1c743ba822f08ba 0x1e6614686a30dae)) (q (w 0x106c18984f5089d 0xb4c445893f10ee 0x24fa4afc6a30c1a 0x9fc351893f8892) (w 0x3243cc895f0f26 0x11bc007811f015a 0x142c0068007094e 0x254c0fe817502f6)))) (q (q (q (w 0x1e660ed828d106e 0x119c3bc860d127d 0x11bc3cc83530026 0x1a8c0fe817502f6) (w 0x129c41b89530a16 0x1d8a3ccc1db0e4e 0x19a409c840d0656 0xd240ac80950ed6)) (q (w 0x128400987f902a6 0x1bc422484670f26 0x142c351891b0eb2 0x254c0fe86d702ea) (w 0x1c39384a7106e 0x76c3cc828d001a 0x1e4e3c984488f33 0x5d43cc893f8c1a))) (q (q (w 0x76c41b895303fa 0x1c74117879b094e 0x5ec28586a30eea 0x20dc4a981fd0dae) (w 0x18ac3bc44a783b6 0x129e41981db094e 0xd5441c83d30fb5 0x1b3423b82f50d8e)) (q (w 0x24ac1f283728f33 0x1e64224848b0f66 0xdce36085010d9a 0x9ac25b819b06b9) (w 0x1f142f6878d0bf2 0x139c218859d0ba6 0x135c26584d309d2 0x1fe419e809d06e6))))))))) (q (q (q (q (q (q (q (q (w 0xa3400982b10fa6 0x1af428086d90c7a 0x5ec36186c90d82 0x89c21c80070e4e) (w 0x3441b81ff046e 0x1174253847703b6 0x1b743f8884e86e7 0x1c4c317870f0e12)) (q (w 0x10c42ee82a30ad6 0x11dc26984e909ce 0x249c27945ed88ba 0x2b408f83d307ca) (w 0x1f142b58615109e 0x1a23ccc4770bba 0x1c341aa832b07ca 0x1e64396883905f2))) (q (q (w 0x1c4c36e8097013a 0x1f4c10a82a304a2 0x117423b818f051a 0x7fc11b833d0bda) (w 0x129c0bd800d106e 0xdcc419816b03b6 0x220c31e87f282d7 0x7fc00687270026)) (q (w 0x1c6a1b9c1db106e 0x5ac2f6c6d50546 0x20cc44984a706e6 0x20dc0ff800d046e) (w 0x21820b5c18f03b6 0x183436c81db0c1a 0x129c0ff823702d6 0x5ae00681db106e)))) (q (q (q (w 0x18f6151895b0e25 0x13dc22783f70625 0xd4c1f3801308ce 0x1e66189844c8e5b) (w 0x1b343cdc3db0fa9 0x1c5a3eac2a31256 0x21443ea87130f36 0x47c05687991116)) (q (w 0x1b023ccc17b02b2 0x47c0a9863d12ae 0x1fe439687990192 0x252c14682b105a6) (w 0x5ac0fb846f001e 0x34003872703b6 0x253a31ec837094e 0x17dc3d987cf09a6))) (q (q (w 0xa8c49584b70d9a 0x11744938069045e 0x1a40a9842080d3 0x20dc2fd84a70446) (w 0x4c1a9848b031e 0x220c0ed800d0e4e 0x119c18880130692 0x11bc31e8449089a)) (q (w 0x1a6393816b03ee 0x18542b588030fa1 0xf6c1e184f30c36 0x18ac3c9463d8176) (w 0x8dc2fd81ff0352 0x20dc0068727034a 0x1a603481a983b6 0x20dc2fd893f03fd))))) (q (q (q (q (w 0x1c9c0ed81ab034a 0x6940b586a48e5b 0x6ac0bc81f70c1a 0x1a420d5c1db0e5a) (w 0x6a40d284a70546 0x1a60ba806883ef 0x1f3c41c83310e19 0x9442a98097013a)) (q (w 0x246c0ca821311be 0x1a40fe820102f2 0x129c23b8713034a 0x6a40fb88330e36) (w 0x1cb600381db106e 0x1cb4113806903f9 0x6a40ed88370e36 0x5aa396c83303ee))) (q (q (w 0x20dc0ed820102ea 0x1e4e032833082d7 0x61425382a30e59 0x1f3c23841f783ee) (w 0xb74441472d8f06 0x6ac0d4807d00f6 0x5e410982508f33 0x76c3cc806903fa)) (q (w 0x84e0d481a5106e 0x9460fb81ab0d79 0x9a613884d104d1 0xf4c1ed84210da1) (w 0x1e6640b842084e3 0x1d3402880d511e1 0xfdc367893d09ca 0xd44009846709ee)))) (q (q (q (w 0x1d360068799023e 0x17dc3c187cf1159 0x1b441e0836b097e 0x8bc280845d0e9a) (w 0x1b1a3a6c6cd08ee 0x1b34138874d0662 0x25c04c80071236 0xb540fb8195013a)) (q (w 0x1a40fe81790526 0x20dc39384a704a2 0x84c0ed828d0ff2 0x1a644182b1001a) (w 0x84e39380130906 0x1af2128c2a30da5 0x252c30682a310ba 0xb7c237817b04a2))) (q (q (w 0x76c109822f094e 0x9c60c286d284a3 0x87c0d9860d1291 0x220c109825102f2) (w 0x76c14981030fde 0x1a2a109c4a7106e 0x129c109821f8546 0x76c14981030fde)) (q (w 0xa8c36a4213906e 0x120c10984a704a3 0x10c2109c7270026 0x5ec21186d50b32) (w 0x7f43fa876f0dde 0x1a8411b81a9057e 0x1fbc44182b10e36 0x20dc0ed82930206)))))) (q (q (q (q (q (w 0x1c9c009848308de 0x1bca2ccc213001a 0x174c3b9878d10e6 0x24443b9474d8db2) (w 0x18ac0d482bf0e9a 0x11bc0ed88830562 0x18344a2474d8b32 0x1b040fb87191296)) (q (w 0xac425381db0e9a 0x16662cc82131106 0x7f411b81850d81 0x34109859902f6) (w 0x1a922ccc83703b6 0x84c2cc86910c56 0x76c14981030fde 0x87c3484213906e))) (q (q (w 0x8dc3f784a7043f 0x40c41b821303fe 0x16660ed800d0526 0xa4c08181ab06e5) (w 0x21720d5c21303b6 0xa8c36986bd08ee 0x1d363e0881c86e7 0x1dbc37789550da9)) (q (w 0x1e641b989468f33 0x16640d584050c1a 0x89c11b8239042a 0x8040ff846d02f6) (w 0xa4c15881030426 0x76c41b80131106 0x6ae253800d0e4e 0xdca109c907128d)))) (q (q (q (w 0x84e2538213045e 0xa3410a81b302f1 0x84c0bd81b703fa 0x1e620bcc1db106e) (w 0xac40bc817b1066 0x253442e4213844e 0x11bc242876f0dde 0x20dc11382130402)) (q (w 0x5e40db81ab03b6 0x7fc24285ec8427 0x6ac25381db106e 0x84c441417982f2) (w 0x142c10f417982f2 0x129c0bc821e8427 0x804081895c843f 0x1f4c10f818f0fde))) (q (q (w 0x20dc0bc88830426 0x6ac253800d03b6 0x47c07e80c882f3 0x8941458787013e) (w 0xd241a98007001e 0x7f40ba81ab03fe 0x76c41b800d046e 0x1d5417d873a831f)) (q (w 0x1e343c28873086e 0x1b6442785610ace 0x19437986a50fea 0x27c08f80ad0192) (w 0x63c15887d702be 0x12141a4817b0946 0x7fc0fe835308de 0x5e411b862b0a16))))) (q (q (q (q (w 0x1c0ed8837001e 0x5e60d58337001a 0x128c4a582bf031d 0x18340d58337094e) (w 0x7fa0c7c1db02f2 0x3ba100c239090a 0x8040c74213824e 0x20dc0d581790c26)) (q (w 0x1b020bcc00d03b6 0x5ac24286d500d2 0x5e40fb81a90356 0x5e40d281f70d16) (w 0x5ae168877880d3 0xd941b184f70e9d 0x974067826e82f3 0x286050826e831f))) (q (q (w 0x1ae20d2c1850381 0x67413441a98322 0x52e0a585308357 0x143a10fc22705cd) (w 0x1aa145c0551042 0x109c0b94025804a 0xd9640284f286c7 0xdce17d8477072e)) (q (w 0xe8a202c03904dd 0x7240fe446d8612 0x42a6818c894f 0x142e288858c831b) (w 0x1d5a2a6c2fb1051 0x3843ba459991ce 0x1cfc0ca87b48bdb 0x61422e88e70aae)))) (q (q (q (w 0x10ca309c0bb09a2 0x1ff43da46b99076 0x10c622e84308e4f 0x1cea2ccc5990e79) (w 0x1eb4130473d91ce 0x15a428c88a88e9f 0x239c130873f0e72 0x61426784d10176)) (q (w 0x1e661f187a08e73 0x117423b878904c1 0x1e2626684d1030a 0x1e6e2a682fb10ad) (w 0x1a8c1e2845b0c0e 0x133c26686990d2a 0xf143914607895a 0xd944544723899e))) (q (q (w 0x1e6e1e2879a86cb 0x20d23dac785085d 0x21843bc47d58176 0x1a1415186748faf) (w 0xddc19847db9212 0x1d623f7c05d0602 0x4e615186a30272 0x18b446082970e39)) (q (w 0x1c7415586aa8fe3 0x13943b147f38fca 0xb408f47fd8de2 0x1dc0fe8353100b) (w 0x205e05d878886a7 0x208634686ef0dce 0x50419182290d89 0x172428d859304be))))))) (q (q (q (q (q (q (w 0x21c09f88db0ba2 0x1184423808505d6 0x4fe0bc83c700a2 0x50635d82ab0ef1) (w 0x1c52114c1d905b9 0x1c6212fc6dd09ca 0x97a191c6dd09c6 0x1bc212fc7fd0546)) (q (w 0x129c22443c792a2 0x1c8a253c49f03be 0x1f5439f853f0f06 0x3341e983110eb2) (w 0xff41d783ad0f42 0x1d445546bb9132 0x71c32c84a70ff2 0x127c0ef84490392))) (q (q (w 0x191438e876b0d76 0xf6c1b941c982f2 0x1c6235dc4cf0996 0xeca391c7710546) (w 0x394120805b088a 0x13ec27b82d50ff2 0x14a4243444587fa 0x20c12087a707fa)) (q (w 0x41414987f903be 0x1a42e7800b0c72 0x11141af482982f2 0x140018075094e) (w 0x5e4140827d1052 0x54e0bc8152888b 0x1ffa042c1790109 0x5e43f044a782f2)))) (q (q (q (w 0x1ffe0bc88148fc3 0x182a11cc1790471 0x5e43f6460b82f2 0x1fe60bc87f88fdb) (w 0xb5a308c1790c21 0x5e43e942d782f2 0x4e0bc80128fa7 0x211a11bc179046d)) (q (w 0x5e4008481582f2 0x260bc80088023 0x1e1a11dc1790475 0x5e4382478782f2) (w 0x17ee0bc85fa8e0b 0x8020fbc17903ed 0x5e4034420182f2 0x5e646583ac80d3))) (q (q (w 0x20a60c481850d11 0x1ba2419c4e10ee1 0x20cc3b1483789c2 0x1bbc27287609067) (w 0x1bb4272875e908f 0x20de27188368ebf 0x214634f84e10d35 0x215e3b784e10ec1)) (q (w 0x1a7a3d5c45f0f55 0x1eae3d5869508a6 0x1cda430c31709f5 0x1a3239bc73b09c2) (w 0x1a4434d827b09ca 0x1c5c13d86ea9127 0x1c542708718915b 0x9ec41b875e9183))))) (q (q (q (q (w 0x112c16b475f9182 0x10c1fb87f709ee 0x1cde4738736906f 0x1d522a6c3c50a99) (w 0x1bc2465c6e709c6 0x1d42478c77109c6 0x6b2483c75509c2 0x138c375417582ea)) (q (w 0x141442049118ece 0x241c39b88509083 0x181e30386a08e6f 0x249e35288e70eb5) (w 0x1cd639f88170e69 0x205e38e88170e25 0x1f5a495c8210ff9 0x1d9427286f304f6))) (q (q (w 0x41c0818316927b 0xb44147893f89f6 0x13e24a3c7f10fb6 0x1c12139c44904e6) (w 0x1bf402183130ffe 0x1fbc44c49498b6a 0x252e15181391156 0x224c40bc8170e35)) (q (w 0x21446e81e31296 0x2a424c84a1093e 0x243c27c88810206 0x251c30682d1051e) (w 0xa1c49e87f10fb6 0x54c43b488181d6 0x1e2405d875090ef 0x1ff4495884709ca)))) (q (q (q (w 0x9ec48288931292 0x1d4649e888105be 0x97a3fec8170d21 0x1d463a8827d0502) (w 0x1c9e49387270e81 0x1c743ac822f0c25 0x184e3a886a30eea 0x126430982a30ff9)) (q (w 0x3ac143872704e6 0x249c3a046138ea2 0x1a8c098873e8e4f 0x205e47386ae8e83) (w 0x10c3ae84ff027e 0x1ec409b83eb0762 0xb1414787f709f6 0x3ac14e82ab0c5a))) (q (q (w 0x1cd4482839f0872 0x1c9c41086070b32 0x184c13d88f30e82 0x18b209fc0eb0ea2) (w 0x13e41628607853a 0x1c9c3a0813f0932 0x3ac309827b11e6 0x141a2413f8ea2)) (q (w 0xeb409d80e50396 0x184e18887dd089a 0x242c4128267043d 0x1dac0e487d50292) (w 0x18b43f287db0fae 0x146c2c2871d052e 0x16bc2b5884d02f6 0x10bc23780bb078e)))))) (q (q (q (q (q (w 0x133c2a685ab0f0a 0x116c3ac82fb099a 0x4fc13e86130e7e 0x7263ba80eb0ea2) (w 0x7243fb82950ff1 0x2134217817b08de 0x16bc2d5856b0f0a 0x116c2a682fb0c5a)) (q (w 0x1cfc14b87e50176 0x191438e87590eea 0x184c3eb84cf099a 0xf1c3ed80eb0ea2) (w 0x1e6a0e4c13f04fa 0x1c6c386847708b6 0x13340e482a30e26 0x4fc13e8613099e))) (q (q (w 0x1aaa0e4c0eb0ea2 0x1f6c15182ab088a 0x8ec16d81c70886 0x1bf4224804109f2) (w 0x69c0e4849901c2 0x1d44075827d0fae 0x10609f8281027e 0x20dc25e85050ed5)) (q (w 0x1dd4198832d06ce 0x217c219804505f2 0x10f428b87850a96 0x8bc13085570ace) (w 0x1d643ba81850176 0x1a8c41988f10ee2 0x1043fa84cd09a2 0xc3c1d6413f8e82)))) (q (q (q (w 0x1ff4151813e834f 0x384419413f8fae 0xa8c46041c78082 0x72609f81c70082) (w 0x100c10fc49d0109 0x99e16b84fb09f2 0xfe01f80430761 0x22a214ac2a3038d)) (q (w 0x22b407c80bb0b56 0xa5434887130e32 0x238401f82670706 0x3ac267828704c6) (w 0x4fc3eb81c70082 0x10439b41c98392 0x1a4439c8712852b 0x72409f81c70546))) (q (q (w 0x72418782950b4e 0x23c209fc0410fae 0x71e09f804104fa 0x7261ed84ff06c9) (w 0x71c13e82a30645 0x1bca09fc13f0082 0x1043b984e304f6 0x9ec47841c7827e)) (q (w 0x1d7a1b2c13f0082 0x10f609f82df0082 0x101a222c27b1195 0x11ac0ec87870c16) (w 0x18ac301882909f2 0x15ac3168261058a 0x22a42d782ad053a 0x133c26884450176))))) (q (q (q (q (w 0xd9409f81c70082 0x111413d8910888b 0x4fc020843d007e 0x2ec3c48856887b) (w 0xbdc48388510bae 0xd961b2813f0082 0x13dc1c083570895 0x1fdc1fb87ed075a)) (q (w 0x10421e8365007e 0x10f21abc13f038e 0xd5c18782950b4e 0x4fc14081c70082) (w 0x4fe24c84c08083 0xb620e3c4990f85 0x16d214ac24f0706 0x242bd43578622))) (q (q (w 0x521b2c0110026 0x10f600880090026 0x2400880130b3d 0x112e1688278888b) (w 0x1bda21ec1070879 0xa8c3ac44bd852e 0xa7437d44cf8e26 0x202404244d18eb2)) (q (w 0x175e0cc84a68b3f 0x173a37bc7e70cad 0x117c3db46fb8186 0x10437b4727899a) (w 0x1cd611788d28def 0x1bda39bc0650109 0x9fc32b46f784fe 0x1aee1e086ba8e73)))) (q (q (q (w 0x276260809d0985 0xec400380fb0689 0x97c1438311088e 0xa8c47840fb8dee) (w 0x1bdc07d83238646 0x1b140a182e681f7 0xc7c132819b009e 0x15642ca88df10be)) (q (w 0xf042ee85db0b0a 0x8bc23082fb0e4e 0x242c267836b030a 0x12b41e38439073e) (w 0xa8c12f86a30e7e 0x127c1f1889884cb 0x13dc3fc888b06f6 0xfdc3fb815d083e))) (q (q (w 0x19143ed82650ed6 0xa1c12f82970c5a 0x97c15185ed0546 0x99607d87d70dee) (w 0x133a1e3c8710f41 0x118638e84ff0d76 0xd1c1f1849f0011 0x107c44584f70b9e)) (q (w 0x1c5c40383f703ea 0x1fcc3f881f708c2 0x7d6143825f0fb6 0x1fc445f81f70359) (w 0x126422487db0fe6 0x1f5c37b81f50e36 0xc8c07d82650e1a 0xa1433440fb8dee)))))))) (q (q (q (q (q (q (q (w 0x7d607d80410546 0x7de32984e50cc1 0x17a212fc1590109 0x7d443342658022) (w 0x199207dc0fb0082 0x13da0fac65309c6 0xa0c335432387fa 0x7da260c04108c3)) (q (w 0xbaa0fbc04104f6 0x1e1c27d8137102a 0x193c32582c50f9a 0xa7415582ad0c5a) (w 0x7dc2608905007e 0xfe14180410cd2 0x10401f827b03e9 0x21201fc0fb0506))) (q (q (w 0xe0c43640418806 0x1640ac80fe81f7 0x4c13241f5818a 0x10427d41f78012) (w 0xc8440580528083 0x30c06285ea80a7 0xc8635b884084cb 0x130646287f10dad)) (q (w 0x1f3c3c18879105d 0x12f42e0458585f6 0x1a2c15186a2897b 0x1b5c15286a68d6f) (w 0xd643d246bb8fca 0x1bde06285c08d8b 0xf761ee80bd0ba9 0x9e41468219035d)))) (q (q (q (w 0x9e40bb828c835f 0x4142d6808482ef 0xf439b42798016 0xdc01d83a88b5b) (w 0x5de0bb81ae8753 0x24e20d7c14f022d 0xbec06542198432 0x53e0a7825e8197)) (q (w 0x97e06280c30029 0x175636782a10cf9 0x11fe211845508fd 0xcba0d7c103035d) (w 0xbfc21947278706 0x16ac26987b48e6f 0x142e285830c8e83 0x52a37dc0c50df5))) (q (q (w 0x67442441438286 0x1cde0c387368297 0x1d461a280310659 0x423aec19d1119) (w 0x4223afc1051262 0xf044204109826a 0xbec499831e826b 0x424149478988b6)) (q (w 0x176447f4109851a 0x176623b845d09e6 0x1dc0f8860507cd 0x9da302c1170232) (w 0x2cc31b479b846a 0x1e9605f88bc8c6f 0xbfc3d287ad0739 0x5b40d147b5817e))))) (q (q (q (q (w 0x1f562c4830c8f87 0x15b23a6c74d103d 0x1f5c36c47d58faa 0x150e2b185428fcb) (w 0x1f9e25382490f4d 0x1b4a291c5230b45 0x160407845a38342 0xedc23645818ada)) (q (w 0x30c37b47f58712 0xf8c1f2875e8def 0x46403887e08ffb 0x208610d88989013) (w 0x20ce08287fd0231 0x46403a81050b81 0x46a41bc069023e 0x3340d5484182a6))) (q (q (w 0xf8c16c48478aea 0x215e02c809e90a3 0x6323e5c3b70f95 0x11c402484270162) (w 0xbec41c8325085e 0x1e0c2164049878a 0x20fc1d3442d8ac6 0xe241dc80d504d2)) (q (w 0x73c030891e874f 0x130616f84c0839f 0x17f241fc8b504d9 0xfc30045fd807e) (w 0x212627088488c03 0x1b12393c0670e4d 0x13843fa46c58076 0x18d601f86348feb)))) (q (q (q (w 0x2172071c45901c5 0x141439a485d830a 0x52e272814a8a0b 0xef239ac4550eb9) (w 0xfc3dd43bd89ca 0x1eee034893a8ebb 0x1ba179c2f30849 0xed41ee406f80f6)) (q (w 0x1096271873487bb 0x1ba2c2c3c10b09 0x18e42bd406f866a 0x12622d80488e6b) (w 0x217e1bc8485112d 0x2102433c4850991 0x1ec41e8487180ee 0x239c36848798766))) (q (q (w 0x1d7c2bd48818ea6 0x1f62445c6b500d2 0x9ac13681a1033e 0x9b637b88368343) (w 0x1b5a446c3d91139 0xc4436748938542 0x1a42bd48978da6 0x224e1538892913b)) (q (w 0x10ba08ec8090239 0x2234179843302fa 0x19bc41b86a682fb 0xd8a404c0ad0176) (w 0x5c413741d783ae 0xf3c3df4171899a 0x13e41fd821e86c7 0xf943ca421f89f6)))))) (q (q (q (q (q (w 0x8ec32444cd82a6 0x192627d83fb043e 0x1b2c46483e51011 0xee406a84e5092e) (w 0x13e448783eb0712 0x87c0b089230d9e 0x18a433786bd0fee 0xa9c15282a30daa)) (q (w 0x13223dfc2b105c6 0x1efc31648098476 0x22d40b8852a8f7f 0x85c40048a991c6) (w 0x23404284bb043a 0x3cc4548845010e 0x16dc28d85750a96 0x203446485bb0b66))) (q (q (w 0x13941f583fb0916 0x1d41c483b901aa 0x1b3c27d84f9002e 0x18e415982b50b82) (w 0x19bc35e88830fee 0x18a436486270d86 0xb8c15382a30d76 0x140431682b105c2)) (q (w 0xc7448e408d8f7e 0xe5c25b84bb0376 0x1e0c2a580f304de 0x16cc2db851b0aea) (w 0xfac24584930b76 0x13e400b83b901aa 0xad42e086cf09f6 0x220c31c87f70566)))) (q (q (q (w 0x13bc33786c90d7a 0xa9c15186bb09da 0x132c26a82e105c6 0x18b4158808d09ae) (w 0x1af2046c7bf0a02 0x109435b41bb8546 0x214237837d1012 0xff420184f30d96)) (q (w 0x171c367878f0f2e 0x23ec28a86d30b8a 0x122c24b849d0932 0x18a427d84f907d6) (w 0xca210bc2a307b6 0xbe43d98451112e 0xc7636383f1111a 0x35427281710a5d))) (q (q (w 0x22d4245831d0712 0x211427e85c30a12 0x4d41f583670a62 0x1b942088415028e) (w 0x18643c688030b9a 0x189c364860f0c2a 0x24841ed83c30d86 0xf6c0dd821704a2)) (q (w 0x18e42e080170da2 0xa8c153866f1106 0xcf443d41718d76 0xff420186cb010a) (w 0x125c24e85150d9e 0x18a427d84f907d6 0x85e36186270d92 0xd74047843b01d9))))) (q (q (q (q (w 0xccc29285f100da 0x12fc17e87b90a0e 0x95c2a583970976 0x171c2e5878d0f06) (w 0xdbc20a85c50ba2 0x13a4276821704a2 0x135c26584d509ce 0xf6c2e0801702e2)) (q (w 0x1b0c36886390786 0x220c33786c90c4e 0xa9c15282a30d76 0xad417282e105c6) (w 0x18b404681bb0566 0x226a036c2990562 0xd5434582f908b2 0x1cc1f283850c92))) (q (q (w 0x243c24b86cb0cde 0x1b3c1848629043e 0x13e424c86d30fee 0x1cc237879c80e7) (w 0x16cc2db87cf0a66 0x5843e386c70fea 0x18a410f810b07ca 0x1ce3fb86cf0772)) (q (w 0xc24363872711f1 0x19bc05a83e1119e 0xbdc36584e100e6 0x126424b83b90da6) (w 0x13e410f86cf07d6 0x18a407587f709f6 0x7bc04f4073921e 0xbc0108355011b)))) (q (q (q (w 0x17041f2837b106e 0x18e410d81530d96 0x129c43f806900e2 0x1aec306866f0ff6) (w 0x23e31482a7118a 0x84a076c06d0562 0xa8c07641238246 0x41403785c081db)) (q (w 0x19bc03484850fce 0xa9c35d860d051e 0xac403686290c5a 0x125c365829906fa) (w 0x13ec27c826707fa 0x5c6314806d0562 0xc040ddc06f0065 0x1adc02886c706ee))) (q (q (w 0x3cc056804504fa 0x21fc36581270246 0x41444185c1020e 0x18a43fd808500e2) (w 0x18b4158828f0206 0x11cc28942138d76 0x20d41ea825701ba 0xf6c3c186e50a06)) (q (w 0x1740dd40dd8786 0x141436383770602 0x374056827d0d6e 0x152c10982bd0422) (w 0x17442e385cb0a36 0x1b0c31386c904c6 0x220c2e083c30292 0x1b2c19e8071020a))))))) (q (q (q (q (q (q (w 0x214043810710fe 0x40c31486bb0ff6 0x19bc31682b1051e 0xcac20340dd854e) (w 0x1b1c27e830100ba 0x105409a83eb06ce 0x2142e080dd0822 0x41c08181050d96)) (q (w 0x21fc3fd88830cde 0xa9c35d860d051e 0x18a403682b10c5a 0xf6c1e185030292) (w 0x1b3c0b882510da2 0x219a036c29901da 0x1b206ec37d0492 0x24fc337406d8546))) (q (q (w 0xac435f82a7051e 0xa64076806d073e 0x1e44217406d8546 0xb7c03687e481db) (w 0x135426c813280db 0x236c02b801d0736 0x3d417683f10826 0x7629685bf07aa)) (q (w 0x4ce3b187f70ed5 0x5c634283e50ed5 0x1b5a0ddc38b0731 0x17e425c421380da) (w 0x11ac10e8406842f 0x2ec117801c843f 0x173428c85450ac2 0x209200ec1490ad2)))) (q (q (q (w 0x10d411c837d00de 0xa340ec80850436 0xcaa128c28f0206 0x236c1b3873f0602) (w 0x179402b42a58826 0x13f41f588db0616 0x77c0ec8771080e 0x14c42c688ab002e)) (q (w 0x1dd43a58643010e 0x1eb41ea42bd8266 0xa940bf83f104c2 0x170c4558253057a) (w 0x1d2c32180870a62 0x11409987630eea 0xaf60bf884c854b 0x1f6415285d10ad6))) (q (q (w 0x1d2c05d80ef01ea 0x22ac00b86f10e56 0xaf428440f5810e 0x14f429f80a30ac6) (w 0x1bc439586430176 0x35407a40a3802e 0x3d637880bb01de 0xa961e183b90265)) (q (w 0xad442280a301e9 0x1d2c32186f10566 0x40417182e5054a 0x86c0ef889904a2) (w 0x76404280871156 0xa3c08187f3051a 0xb7c3ed87f10562 0x28e03686450426))))) (q (q (q (q (w 0x454086808d104d 0xddc180806f0066 0x28c13e813900ba 0x40c03a8899010a) (w 0xa3c45581df03b2 0x1fc43f9821b051a 0x84c15882df0fb6 0x1b43bc806d0c8a)) (q (w 0x2363fe811a80db 0x1cc2051c3e30f29 0xb6a07ac81f1172 0xff443c4101825e) (w 0x4be05a890c822b 0x245209cc53f0f06 0x1b2a109c0850ff2 0x119c27a84cd0146))) (q (q (w 0xb4c16a88090efe 0x18a43fc8161070a 0xe9438884408147 0xfac24588190f1e) (w 0x1faa128c4fb09f2 0x64401942a58f5e 0x64448d405b80b6 0xaf61158056856b)) (q (w 0xb8e27984d30861 0x1f3c2c984770091 0x4d42e385c90f06 0x189c35d81e706d6) (w 0xf6c0a482a30d86 0x4d61fe83ae8093 0x21c2172c3f50f31 0x1ff431c875f05a6)))) (q (q (q (w 0xfec04242ed820a 0xd241f28609083a 0x7f410181df090e 0x64403a879b02a6) (w 0x3cc15e889e8603 0x524075853d0afa 0x21343d28900857b 0x94c115801d0a1e)) (q (w 0x1b43ae80cf01a6 0x760a483c30176 0xf5446d816d0961 0x1e0c2e685fd109a) (w 0x15fc2c1878d0ac6 0x28c039416d8afa 0x1b2c0c8878a80e7 0xa3410d85c103be))) (q (q (w 0x69a051c0690c72 0x1b2c1fe83230932 0x1c412182030906 0x18a405187f901ba) (w 0x26c0528604834f 0xff40f984c9075e 0x1704082875f0526 0x1fe406e81a70322)) (q (w 0x18a412180730146 0xbb407241a780d2 0xfdc3cc83af05aa 0x1b5402486d10fee) (w 0x130407586c7034e 0x224c33786290d76 0x742024c2a3036e 0x245c0da8331056a)))))) (q (q (q (w 0x1fe4309838300ce 0x18a412180a305a6 0x1fbc04240a380d2 0x7640ef81030d96) (w 0xa3410d828f0b82 0x69e03486290c72 0xe041fb8153083d 0x7443098314856b)) (q (w 0xc5603382410cb2 0x2b420381f90155 0x225c08289131262 0x6443a885c10622) (w 0xf0c1ed831502f6 0x1fe403382b50da2 0x1b5428081a705a6 0x18a407580490146))) (w 0x1304449866f00d2 0x9f41cf82a30d76 0x93 0x0))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,14942159955973048942596),(4,128657491853445),(8,128657491853459),(9,128657491853475),(10,1008895386771816544),(14,784722282423377236269811093573528447622490664731983085574),(18,887301495770448009),(26,1261056275853246471),(28,1582191373794258791636246970105860),(31,974901),(32,9408807855977038741638),(35,89464347758918368374235141),(36,77076953861561367201849369),(41,54503702640835042062978554688285376516),(42,9740205143287027277828),(43,193140408490553001469529890820),(45,59243748495756043683463301),(52,102815948365981),(53,756688309946753156),(54,46733606772761),(55,4219248810406530747288944932692101),(57,42374030983488214697575759733026357273),(60,14942214005766452543494),(63,12550676639),(65,65893984305373307922112576),(66,95668115996806),(70,557129541343782219384406302860),(71,77077322891050322089222196),(78,132507124990097),(80,93696104699460626340290579),(84,117658147291287),(87,1387137825039917075),(91,84628054328772927114387461),(99,10470228117),(101,849262534061875142826972987433),(109,10256777031044749778962),(110,132504909881489),(112,16174997628),(113,3800358072197092548630),(114,819742003801809042),(115,1076489516310028442),(116,963870386419851410),(118,1616851646834032708),(122,3800344565246635425833),(124,128457260601557108140711977),(125,9408924972109150945425),(128,7084410014100092207265),(132,981887534513750162),(138,77077138554231571273400472),(142,66497819940297229514997894),(144,106390194929469984315006999),(145,10330573032681254363156),(148,68009493813730368692560008),(151,12544348967910376710169),(152,558486489525461017),(153,1148522366906400854),(154,140202431144086),(156,10367633167212649619481),(159,1148550411970207952),(160,17047060533),(161,123616244075262640916799494),(162,84628386433217747979804692),(163,106390084321065884673318929),(165,13208332675371313324073),(166,1947304459941199242945950717706246),(167,783714856385847430),(169,1013405584475791494),(181,105015911309436),(182,1081820521840348343271052605527961035073691613468068116865346487500804),(184,995408225913012252),(185,124825206662251983023669283),(186,819750800968704165),(187,8486358060652213633174),(188,7932991764487086465170),(190,266421884743309765389869078470343937524476193867350020),(198,1338767792904755849467804898082820),(199,11437512780695071825939),(201,11275640979),(204,8117346601489669456017),(208,421969743184182849975524084990973204103172),(209,10847144907794660253730),(210,10920940895137110999048),(211,7416446904376388460596),(212,8707655931444424056965),(213,11437445230550092947478),(214,819750800968704162),(215,6899798442230055862412),(216,1035927981128999074),(217,1035927981531660455),(218,1035927981531652258),(221,12544200351321898524692),(223,140203907670182),(227,1148550411634614487),(228,2535603291982183773509575847911444),(231,8892267502764637364361),(235,68627439702918989734212003315124043811),(238,1058441031329284259),(240,129205569806511),(242,586839800165919965958496338060),(250,707149264204210309),(251,1053962173263577112),(256,72845344576067833320013958),(265,9408924947917009191046),(267,126941380519152061321445424),(268,126455314186407),(269,120409275457693),(271,131957436235947),(276,628931575443813191203677364382),(281,122105640140007374858846224),(283,58337570675921678262050950),(284,1085464828586475654),(285,1085464828318040198),(293,797230050293841964),(296,562188843149866932250288555381454180900946),(299,1032480683002407275170045272084),(303,8264871014483444801632),(306,729669461565677692),(307,9408924963311849701510),(308,1396149973036613654),(310,544750140950937425484138618932),(312,126450682634277),(313,140203706343607),(315,6899875013320668119180),(316,463042169349179571497212215443),(324,57733107761610763644657804),(325,1582206226354241226135316910358532),(330,8892326058905910648977),(338,240188176125331220331042619412),(346,631417430045902533977888137350),(347,420603628787006256175701531918310716899334),(348,11437512782895235981337),(349,193137991266184144307630505990),(350,2525648442641225976212188482092479519044753085549064093700),(355,140203706032311),(356,140203907358895),(363,1148522920622030982),(364,8892326058906380476592),(369,7708197101385844374508382338752548),(370,1148541614735974557),(374,631417430156519947475606462598),(375,179227241136199),(376,12544182333624451440660),(377,29924234800717893378031620),(378,13423386756),(379,15436792007),(384,42374010701078611304231834605835042949),(385,1144037465621479582),(386,13691822212),(389,179226167279687),(390,179227241021511),(391,15436677319),(393,14362935495),(394,4361215771693409991132806944850065),(395,1008928926708973726),(400,18777313062001057649654717869923508256),(401,140203706245335),(413,900808995714924616),(415,108203214755541697383677987),(418,110514207260804),(425,61963942288379895728021637),(427,1148550411634532553),(430,1648378493627318318),(431,1053962173263904832),(432,756693807639068712),(433,122606016749714),(434,1053968771273293926),(440,12396716473473078755344),(441,2596457951153642036120371067502665),(451,1765463836863447070),(458,279803768465896887926399508505),(467,6937351677093048126966528676913177),(468,12618104422856315822087),(478,309514329482587028516182999065),(483,999919526551707805),(484,12544213862120780636180),(494,12544222867120810532893),(500,15772393628),(502,2150175607069896720337866078683142),(505,986394433817075869),(511,1085473625283469366),(514,3456776132010745004018079223040450416768843780),(518,29319661241959791401967641),(530,1612349146650828841),(532,1603340847951454243),(534,567609765580566368931111570762632945410054),(536,13134590746619298521124),(542,70730425507637967457575008),(545,132507124736176),(546,1053962173935091798),(547,1040440377788924066),(549,1148520721598955670),(560,17047232536),(562,124826092376219787239112746),(564,102763306790158905553362969),(566,846786653983331405525146026057),(568,881516070650823141874752585748),(572,7971868421699069399618304646594596),(575,1603350193733214249),(583,911162558709718158708312498217),(584,108203030288100962167349295),(585,12617996332616766644249),(586,1085496718316232877),(593,1144046262788374758),(594,139648849559684),(595,6899906537417474179206),(596,4058770141604397555753),(597,1144045712696983726),(599,132506654728361),(601,139653681987788),(606,837758600931737665),(608,1523777),(615,12885590069),(616,12482936885),(622,31435871731112846156939289),(623,15938536383717355175986),(644,14499438098204019703812),(645,252561531298705554139634515972),(646,14647012050793696116740),(647,14610172612439680614406),(648,15089733908562725355524),(650,2596388618048186531751827274465305),(651,3481897),(652,3514709),(653,3547417),(654,15237560108916392214578),(656,131403183644834),(657,2760969),(659,17114710079),(660,140203907670238),(661,15385134061506068627506),(664,15089787958356128956422),(665,3481929),(666,3481959),(667,3350805),(668,10293634499191645536262),(669,102816619421853),(672,14832672900),(673,126033911292098154030465044),(674,3514649),(675,869297544165146778),(676,1148550411970207920),(677,3481969),(678,12544168821175697711129),(682,3449129),(683,257507548283359593711190442004),(684,3547433),(685,3219755),(687,12885925947),(690,3449141),(693,3547445),(694,103367511405016791560798230),(698,3547447),(700,279798025256529416402686427142),(701,1035916984536039526),(704,2393542236975084175330592359088136),(706,126034354054492170144522276),(707,3219821),(709,3252551),(714,3514697),(715,3514711),(716,8855337936882267136025),(717,103370499912665271219429398),(718,14499618272979467206722),(719,77077913267917779721388166),(720,15053020595190753755202),(721,1035858154355023911),(723,140202833797318),(724,121510733471942),(726,905319193217540233),(728,132505111232623),(730,140203907670214),(732,89070240825428),(734,9372031483412445790382),(736,89070240825396),(742,3514721),(743,864780198695960640),(746,117658213859393),(747,544750141319921844904694808710),(748,316950433490434818861007544361),(751,13134550201577261793301),(753,1053962173263822902),(754,3800344561398210437140),(756,729666712316706840),(757,89070240825468),(758,14429421680),(759,720660062951104521),(765,72845824204926198723444876),(766,1396149973036736550),(767,302088502672506680650905305108),(768,1396149973036736534),(769,756690502862282780),(771,12483272757),(772,62870636635070970534658181),(773,77077913200373681049804934),(774,140200283398314),(776,77076142222855768844140678),(777,8523364146486831292568),(782,14647012061241271173124),(785,1148520721598988442),(789,140200686084266),(790,1523770),(794,25691703047370651400871958),(795,12544182333623511719955),(796,104466155282579),(798,2596457951153457591195980693536793),(810,421996660355358394052522362193109764456468),(825,102265051390005),(839,886458763938104537795170590761),(841,117659959255191),(859,11274821672),(860,1337626270510907428),(861,1409089),(866,3763460089245669244944),(869,128657491853364),(877,106112872497284),(879,421969742677092898114105378711087295365124),(882,12544200349672429264915),(891,729669461565677620),(892,2231322579063310946032723608133657),(893,7084279393766033498176),(894,140203907670175),(897,126034354013955922254307333),(898,77077913371518164545159302),(901,846844688030451579284428832793),(912,19608344260406572436250161416688418884),(913,126456722931765),(914,3579051196402905620505),(915,1085478024403820689),(916,89464679944432381115793433),(918,126034501659967758189232148),(920,1612345296145539113),(922,69520245232851388472524902),(923,13134550208724221632517),(924,105565397712920),(926,69520613784884556159328281),(928,1535795100147056708),(934,31132127499067311750717476),(935,1535756613347213332),(936,110514207498376),(942,217896187293811511616619069460),(943,8043699253277296402579),(957,103366736637259346346434585),(958,71333670855769177309012108),(960,2150158270771006118228631549427716),(961,3416405),(962,3481957),(963,869290396399935622),(964,279802257419356886624773939270),(965,8892253976570713374877),(966,3383607),(967,3383655),(969,936859236566245521),(971,3416445),(972,1013431976647418013),(973,6899870508621260685452),(974,1603340847884705865),(975,109964115378216),(976,999920078253678749),(977,1603340847884443689),(978,1387155418031472645),(979,8707655931444088512657),(980,104466155298973),(981,126457260343401),(984,100065961246871),(986,3394597273062567460869),(987,13134550208724221894692),(989,76774906955189633609343124),(990,108505815185863076356096048),(992,2548009),(993,10847144907794660253733),(994,3449189),(996,1085491218744918152),(997,1531271707766628372),(998,140200686084250),(999,3416421),(1000,841892317396766186440424194068),(1001,105015240040582),(1002,7951551351285401217082552576704534),(1003,17047224373),(1004,1582191373794443236556237485244420),(1005,12886179893),(1006,127008023060630),(1007,140203907670206),(1008,842261651340263558),(1009,12550619199),(1010,2080960),(1012,31435318319780686702387225),(1013,12544200349122673451028),(1014,1148524020670529670),(1015,112713431916677),(1016,12886425653),(1017,12886310965),(1018,12618036868861838139465),(1019,140202833797310),(1020,1148522920890466438),(1022,8302030231502895423635),(1023,1085473624947933318),(1026,8117310574342186303621),(1027,725165861937872960),(1028,8892393607400615297158),(1029,99135754527523827993837585),(1031,131956831232041),(1032,1085473625820471456),(1033,13134644792563941679145),(1034,869292046472691846),(1035,6346008753268895064089),(1036,3383639),(1037,89464311009554755215458312),(1038,10920936392637465042980),(1039,11437445230550093021225),(1040,8633995065286209020028),(1041,11437512782895236112425),(1042,8707786537483153735837),(1044,94569274712101),(1045,1715930838636183620),(1046,1535784654115209252),(1047,12544222869869589766164),(1048,881516070503177130040629690388),(1049,68008977214817165452148883),(1051,66497819940298878983766068),(1052,13134590746618426368036),(1053,2924841),(1054,14610298737421724516418),(1055,7971754532725210340484412470247428),(1056,68010194704427980441092230),(1057,267426484172910318936398544964),(1058,14462598659850004201478),(1059,15975560468005214674985),(1060,1612345297286537254),(1061,11437373172956055093273),(1062,1387138925356941332),(1063,1387138925356982292),(1064,72846082662024457422766237),(1065,12544339963460102823956),(1066,102763306790159455309414420),(1067,62870636594534725597626501),(1068,32644834493762917246771220),(1069,11437512780696078565398),(1070,3984960620923009237033),(1071,72846082657519208192385181),(1072,9408848403769532596382),(1073,11400641830890110623764),(1074,2941225),(1076,9408924974308643963053),(1077,103370499912665271219404822),(1078,1148550411634475184),(1079,1148524020402356384),(1081,11437445230550093045801),(1082,130307162087642),(1083,77077323026168209804075142),(1086,140203907702974),(1087,129205368479917),(1088,1008859097988407321),(1089,104466155413667),(1090,89464348038150891455676424),(1091,132506923622566),(1092,130857387614409),(1093,569518312055557765267955957804),(1094,12544348970109601751108),(1095,846844682201311978289583546393),(1096,28412966877252667945926681),(1097,532509),(1098,1603343596932366372),(1100,128657491853436),(1102,69520134489333801914761318),(1103,96719673955882824660140080),(1104,2596388618048186536255428714168388),(1105,140203907703006),(1106,8707732492637753811089),(1107,2596457951153457591195981700079636),(1109,7010605016258240872572),(1111,12581075788782494711816),(1112,217903139613466025860607934472),(1113,886442141503232741825787453510),(1115,508963386433052713),(1117,1085491218744901768),(1119,17114194087),(1121,102262970523700),(1122,12483272769),(1123,11437373172956055117849),(1126,2810165),(1127,292182262422707962826025648148),(1128,111225898279995991730290733),(1130,487341179099910319049438164106234877755414),(1131,767580859511283963824234209305),(1132,103367511432038939215175750),(1135,10920981427534227120166),(1137,118780098020886115820675078),(1138,1085496718316462281),(1139,382846104058011673),(1140,14020102025498287956060),(1141,123158188236896),(1142,15384998937023700680772),(1143,13245176624473392693316),(1146,31133049971391630902853657),(1147,8892335067754902659248),(1148,8892344063958369763480),(1150,140202632011927),(1152,119988322805680797674160132),(1153,108203214755541699262816303),(1154,140203236270255),(1156,12885336093),(1157,131950053171265),(1163,1085497266058690705),(1164,869299743993495686),(1165,15906414724),(1169,17114579007),(1170,1603343596663513133),(1172,107900983327660189825122374),(1174,17046183989),(1175,3800421132487614603289),(1176,129205167038618),(1178,104466155430061),(1179,89464680079549715785760804),(1184,1080956273908154417),(1185,130856246632614),(1186,475423985822573473003137908777),(1190,131952670539813),(1196,9371846756102727606297)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2186356,get4 s2186356 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2186356 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x12141be806f0405 0xe5404286d50472 0x77c365810300ea 0xa3c2e086d103b2) (w 0x18e43fb828d0436 0x28e034862900da 0x2ae16f80eb050d 0xb4405181a70d8d)) (q (w 0x130402486b70156 0x224c151866f0d76 0x1824086805a8093 0x9040d48349069a) (w 0x1b2c0818075010a 0xa3c2e081d903be 0x18a431c828d0436 0x67c0c6405b80d2))) (q (q (w 0x137447a80b10172 0x1b4c1ed82a508a6 0x130403985b50da2 0x1b0c31386bb03ce) (w 0x3540db88930cde 0xc4c15186c70d9e 0x41404640738092 0x18a40a983010b82)) (q (w 0xf6c190408d80d2 0x1b5404686d10292 0xe2436382fb00e6 0xb4c02486cf0772) (w 0x16c3fc824100e2 0xa8c31488930cde 0x1c9a039c6bb0982 0x2112051c70505ee)))) (q (q (q (w 0x9a441f83a70b46 0x2e415e878d1032 0xf6c28a82a507de 0x23428086d10292) (w 0x1cc18c80a30daa 0x1b435e84e501aa 0xee436186c90c4e 0xb4c0db80490d9e)) (q (w 0x1fe41208071010e 0x18a4449866f00b6 0xb4435d84c10546 0x19bc35d84c100b6) (w 0x218202dc8930546 0xb4429d808f0436 0x19bc024805b0156 0x12644984c10546))) (q (q (w 0x21c00e816d113d 0x1dd448580d3019e 0x40c3c5875d010a 0x7640ef81491132) (w 0xa3c00b819103a6 0x22ac14681330436 0x1cac3a5806d01d6 0x1b5c05d86430c8a)) (q (w 0x224c342827d0de2 0xf1402484c10d76 0xc0417685ea80b7 0x1a432283f70f32) (w 0x1f3c216847080e7 0x1f62046c0bb0f06 0x2dc115801d02de 0x15bc29f889f0bfa))))) (q (q (q (q (w 0x242c3ae808d0afe 0x116c039876b0292 0x21c12080e10eea 0xf1417d805b0ff2) (w 0x1d2c03680eb0e7e 0x2ec32186450e56 0x1a1413e86f104a6 0x1b5c26086bb1126)) (q (w 0x21200ec39f0092 0x6440ec8103062a 0x1914455828d051e 0xbfc228883080b7) (w 0x14643c281a10bda 0x15a42b387710f1a 0xf0c42683110ac2 0xc543b5817b0ea2))) (q (q (w 0x1fe415a808700ce 0x3ac00e805b05a6 0x1914395874b00da 0x1bc412980bb007e) (w 0x1aec449868504fa 0x7602486d70982 0x1cfc1e982d310ed 0x1dac2a687eb09f6)) (q (w 0x15bc1f581490f06 0x35442588910eba 0x743b183890772 0x1b413e86f104a6) (w 0x224c34286450982 0x7602486d70176 0x1fbc410405b8156 0xb44253887f1156)))) (q (q (q (w 0x1adc098873f00b6 0x1b5c3228685003a 0x130435d88930092 0x1263d48084803b) (w 0x1b6202dc3f7075d 0x240200ec01d125a 0x122c37c406d8316 0x1ce27c84fb07d6)) (q (w 0x15cc29a859711a9 0x1e9c109408d8ae2 0x28e00e86cc811f 0x2ae00e82df099e) (w 0x45a05bc0e50269 0x1222014c02d0052 0x24c2067c3350672 0x743354133814e))) (q (q (w 0x2d40a241498eb6 0x5b61f18840828b 0xfac38a888f0db9 0x13dc19182b105a2) (w 0x3743f9416f89f2 0xf3c09b835f0426 0x125c27d8631051e 0x864225418d89f2)) (q (w 0x7642a3419f8c46 0x8dc0ff41a78f0e 0xb0449a41d383be 0x8661c184c683f3) (w 0x87e146821f09f1 0x8ae273847509e5 0x6aa134c82b09e5 0x92c0d442a58a4e)))))) (q (q (q (q (q (w 0x4e40a242b583ce 0xe0c133871e8273 0x18c4473870d0662 0x51638d827f0cae) (w 0x1b043eb82d10319 0x1c6c360829d0dea 0xaf606287da831b 0x1e6c0da87df0e3d)) (q (w 0x1e342fe82b10fe2 0x1b74003871b0b4a 0xa7437a42c1832a 0x1f404082130603) (w 0x1c3430981b50c62 0xb041de882f0e2a 0xa1c12581d1032a 0x1b740f383db000e))) (q (q (w 0xaf438f871b0cae 0xb405686c1031a 0x1b020c6c0270042 0x1c74389818d0fe6) (w 0x1a444738738831b 0x41c0b6424b84fa 0x1e2c3cd84830012 0x1c4c4738691056a)) (q (w 0x1fc43ed80c50cae 0x9c01686310fe6 0x63438b88bb0e1a 0x1b0438d8021005e) (w 0xbe13e86dc804f 0x4f40ec827d05b9 0xb9410d87a10526 0x1fcc3fe885f0ebe)))) (q (q (q (w 0x239c05386910fe2 0x1c6c36080c9018e 0x9c17a87130cae 0x92c389416d8632) (w 0xc6c219418d8d82 0x61421185e51036 0x159c3c2851708be 0x71c38f42b5909e)) (q (w 0x1c6438987cb0e2a 0x213c2b48519056a 0x1b04348818d0dba 0x2b438d816d050a) (w 0x13e415885fc82db 0x126422481c7832a 0x1c642b0878d0e3e 0x1c6c34882b5109e))) (q (q (w 0x16d438d42bd8dba 0xbd6294871a8583 0x110c1af84830fe5 0xbd4201823b0986) (w 0x126416083130646 0x2b415e83190c62 0x17fa160c71f0e36 0x1c7417d885909da)) (q (w 0x1c5c05683bb0e26 0x114c211825302da 0xa4c412808285eb 0x1fc43f9817b08de) (w 0x15ac3c282610f3a 0xf6c41785af0b56 0xff411d82530e3a 0x29405383b30806))))) (q (q (q (q (w 0xa1438980c9018e 0xc3c38f82f50e2a 0x18c415e82c10e32 0xc6401380ad0e36) (w 0x1b0436e816d0e2e 0xc0438e416d831a 0xaf641687ca831b 0x13ec15882d111ad)) (q (w 0x6362d2878d031a 0x1c5c0c684690e39 0x67a0c6c71f0e26 0xa7436e86f504fa) (w 0xc1c40c85b50926 0x11a41f588cf0b4a 0x2b438b818d07b6 0x1c4c1dc871d007e))) (q (q (w 0x1c6c06480a7014a 0x1fca0c6c02701d6 0x31c172863105da 0x6343f880270192) (w 0x63638f871501d6 0xe0c26384f50955 0x4f40ec8239010a 0x1fcc09986390526)) (q (w 0x29c3ee83af0fe2 0x63406480c7014a 0x1c34013863101d6 0x1f92099c71b02da) (w 0x9c198891b027e 0x1c6c0b6870d01fa 0x1c5c1da8854831b 0x1c541c4818d06fe)))) (q (q (q (w 0x15a438c85190fba 0xc1c38e884f0bca 0x9c0568713068a 0xa1434880fd01ee) (w 0x4cc32b827f0dba 0x9e38d816d0e1a 0x25c03e83830b79 0x9e01386c081ef)) (q (w 0x1c64211845504a1 0x11a41c484990b4a 0xb5c38e871509f2 0x1c4c38f83c304ce) (w 0x18402e8691050e 0xfc32b871b0c62 0x11a207ec7170d82 0xf0c05d80d5115e))) (q (q (w 0x100c193859e8267 0x1fc20b6c3af0762 0x14f43c686010fc6 0x5b406687b101e2) (w 0x2ec1e181330e2a 0x18c4389871f0e3a 0x1b0402286570e36 0x1ac13e86dd0e2e)) (q (w 0x16ac3e8406b81fa 0xf6c05d83c30ace 0x1c74389818501f2 0x1ac1c180670d22) (w 0x1b0432b871b0e32 0x72c143406b8e2e 0x1c7c24c81bf04e6 0x1b72035c71b00d6))))))) (q (q (q (q (q (q (w 0x9cc0ca8715077a 0x16d424c81bf0622 0x1fc207cc71d0e36 0x8ec26383830426) (w 0x18c427c84f7027a 0xb543f840fd8e36 0xeba099c40109f6 0xcbc17b840311fa)) (q (w 0x1c6c099835f06ea 0x1405b80088267 0xcc417b891b069a 0x2141c18727122e) (w 0x125c24e81330476 0x1ac318828701fa 0x1c4c38f80f90e36 0xbda05bc6570e2e))) (q (q (w 0x1fa417c832d028a 0x2dc13e869108aa 0x1c7c1e180f90e32 0x1ac38b86570e26) (w 0x166c3e4406b8d82 0x22c42d280451032 0x160205bc3890736 0x22ec1948045060e)) (q (w 0xdfc06a80b705f2 0x86c3c58082816f 0x1fc43ed87f3051a 0x14f43c686010562) (w 0x3e605d871b01e2 0x3e4066816d0e3d 0x22ec0228067039a 0xfc05b87150c62)))) (q (q (q (w 0x6d207cc71b0176 0x1c01881d10442 0xc626384c91236 0xfe41d7812d083d) (w 0x73c018823b01fb 0x2dc38a861301f2 0x2ec01f837f0c62 0x1b7436087130cae)) (q (w 0xc638d806b050e 0x107c20c885102d1 0x22ec19480670756 0xa1c07280051236) (w 0x1c7a05bc37f01fa 0x8ec40480b700b6 0xc41dc871501fa 0xdfc32b8631050e))) (q (q (w 0xc638d806b0e26 0x108c22a89290f45 0x21b438f405b807e 0x122c237805b0e32) (w 0x1c6c1bf84c70992 0x2de13e8691060e 0x1f6c3f9853b0471 0x2dc38d86310fe2)) (q (w 0x1b04018827d11f2 0x532018c71b00d6 0x9bc0778123041a 0x1343c6851b118e) (w 0x35445885a50b5e 0x18bc38783890f96 0xfc17d83c50176 0x8a4149404d84a6))))) (q (q (q (q (w 0xeb43d8813b051e 0x13438a85a70762 0x195c3f889090fe6 0x13612586dd0812) (w 0x121408f83e306bd 0x20cc2e781a900ea 0x54c0348243092a 0x12bc3f887db0fe6)) (q (w 0x92c143804d061e 0x1c6c31887130d82 0x136018870d004e 0x126424a816f06bd) (w 0x11bc201808e80d7 0x1c64187879d075a 0x90c3c5871500d6 0x1f6c3f9817b0e16))) (q (q (w 0x1b7442682530fe2 0x1e3440c856b0f0a 0x16942d785ab04fa 0x239c38f882f0d22) (w 0x1c7436080bb07b6 0x1c3438d86310e26 0x195c018804d0e2e 0x13609b828e8063)) (q (w 0x1ae3fc821309f6 0x1c41f38107022d 0x1ac0ac819901ba 0x1fc43ed87f3011f) (w 0x1b04013871b0c62 0xd7a013c0310fca 0x9241c280dd10d2 0x1f6c3f9806b05ca)))) (q (q (q (w 0x1b0438d86310fe2 0x9ba013c71f004e 0x1012018c4df0aea 0x70205bc2590572) (w 0x3e622c884910ca 0xbec22f86b91035 0x67401840fd8846 0x8c40e140318846)) (q (w 0x4ce0dc87c2825b 0x18c431482a30c89 0x9ac09380da8277 0xc2407a40db84de) (w 0x37e06f83b081eb 0x1e4184854f0265 0x195400d808900ae 0x3c40778123041a))) (q (q (w 0x231c137856d04c2 0x1e3440c856b0a36 0x94c01f85a50b5e 0xc1202bc0d50176) (w 0x1f52015c02b069e 0xff43f2413381a2 0x116c0134145875a 0x1d408285ce82a7)) (q (w 0x1bec034811f0232 0x4663f887f300d2 0xe941d180d10a15 0x11dc22d842e81a3) (w 0x5b60d3811a82d3 0x21403881e51149 0xff427d416f902a 0x636241848506ca)))))) (q (q (q (q (q (w 0x67e27483d709e5 0xb7c0d4c7230da5 0x3a607481f4836b 0x69c0ec810f03fd) (w 0x246439a41b98f0e 0x1020e1c07100ea 0xa0438c40418fda 0xd920e6c1b50397)) (q (w 0xa340f0821d0886 0x63410141cf8436 0xc5c007819303c6 0x24423583cf06c6) (w 0x1fc16484f909f6 0x18fc035862b051e 0x1c6420482c505d6 0x1fe3b981cd036a))) (q (q (w 0x1fc127806b0ee5 0x1fe0da87190c7e 0x16f2048c60b0ee5 0x93c0af83830c16) (w 0x1220c6c63f00fa 0x18fc03f818d1232 0x73a024c1b50e32 0x63448c8049047a)) (q (w 0x6d438c863f00fe 0x199447387548093 0x12439d86d302b6 0x1c6403f81cd0d3e) (w 0x18fc03f8091036a 0x1c02024c1b50e32 0x1dc43698049053a 0x1fe15f828c8093)))) (q (q (q (w 0x1a0406180c51139 0xaac15687010d6a 0x1dc4048c6d3053a 0x43608681a6831b) (w 0x2054016828905d5 0x29c08181130192 0x322053c0c7021a 0x1c403a89190c72)) (q (w 0x1c0435a80a702da 0x1b4c31f829d0556 0x199400e8719018e 0x31e3b88755031a) (w 0x1dc2064c2830351 0x18fc0e1411389fe 0x18ac251418d80d2 0xa040d8822508ce))) (q (q (w 0x205448c81d90372 0x47c095815f0f0e 0x9ec034818d02da 0xaac34087010d6a) (w 0x18fc39182ad053a 0x1243b880c70da6 0x64e28c8852818f 0x11dc42788630c79)) (q (w 0xf4c024876f04e2 0x1b4c05d83c3018e 0x9ec34f86ed0ee2 0x1d5400e87190502) (w 0x18642ed82e28353 0x1dbc08981a88363 0x27c04240498092 0xf9c0ec8023068e))))) (q (q (q (q (w 0x31c20481ff0406 0x21d431f8815031a 0x6bc03481050af6 0x63408b83cd0812) (w 0xa7438082ab0d6a 0x31c156868102b6 0x1b4c39187710122 0x5b2024c0490cca)) (q (w 0x1cf2048c11f014e 0x7f448c80230252 0x222c0ef823705d6 0x2441f283e306ca) (w 0x1c0435a8163031a 0xaac39187550d02 0x1b4c31f82ad053a 0x1dc433280490ece))) (q (q (w 0x1a7c05581ca8047 0xa3a011c6650046 0xa32024c00f06c6 0x13e427d80490a42) (w 0x8e06480228093 0x6ea048c0511109 0xa1431040a787b2 0x2c14085cf0156)) (q (w 0x18a2063c00d0006 0x13e2064c5b911ce 0xf41a24113858a 0xe5a01ec0030086) (w 0x13fc1ed83730e82 0xc3a021c2fb0782 0x10e425541298872 0x6a621c82f6831b)))) (q (q (q (w 0x8a0dac4990045 0x112401141bb889a 0x72e22780228387 0x8a0d9c4390365) (w 0x128401141cd893e 0x74624d8022839f 0x8a0f0c3110045 0x6fc01141e38fba)) (q (w 0x7964368022837f 0x8a0ffc5490045 0x16d4011421d888e 0x89637e80228443) (w 0x8a114c7df0045 0x2394011423b910e 0x90e4448022847b 0x8a125c7050045))) (q (q (w 0x10e44074251920a 0x9ae1ab802284cf 0x8a09fc13f0045 0x10e43d540fb81f6) (w 0x5de21c817684e3 0x87a011c2730045 0x10e407b421f8872 0xf4064833a81ef)) (q (w 0x4ec14185e906c2 0x31c006800b0006 0x135426c82688007 0x116c17d84770086) (w 0xec2005c3db09fe 0xffc377400d82f2 0x21201ec6dd0ce2 0x80c3be81d900de)))))))) (q (q (q (q (q (q (q (w 0x40c088881506a6 0xc1a3835100ea 0x31e185833e8087 0x2462042c0030109) (w 0xc25340c98006 0x4ee00187e08223 0x8e20bcc0030ffd 0xc30542398006)) (q (w 0x9ce00187ec84d3 0x184213ec0030ff1 0xc16b42898006 0xb5e00187d28583) (w 0x205211bc003046d 0xc3c342e38006 0x92e001824a85cb 0x175a100c0030401))) (q (q (w 0xc08e42ed8006 0x84e0018212823b 0x23a0a7c003029d 0xc0d3408f8006) (w 0x1ae001806a834f 0x5b20e9c00303a5 0xc0b7416d8006 0x6e600181b882df)) (q (w 0x432020c0030081 0x1a408440038006 0x1b6a084c00f03b6 0x14c2086c007001e) (w 0x163448181a50096 0x159c185878f0a2e 0x155c06a80d30ac2 0x2ec31a884d0bca)))) (q (q (q (w 0x6742118253007e 0x81c045828a83b7 0x21cc093881d034a 0x674129803f04de) (w 0x147427687748517 0x154c3e787a30bbe 0x19042b8828b0aa2 0x94c4a6803f0e92)) (q (w 0x2fc35082670846 0x147c2c3848085eb 0xd04295805509da 0x7a4045856f08c6) (w 0x1e8c21985df084a 0x14d440e81a50516 0x190417a85170f0a 0x94c4a6803f0e92))) (q (q (w 0x1a840ce82670846 0x14e406d4055817e 0x52c40e8127040e 0x1e343c7855910e6) (w 0x10cc02785d30bba 0xfc07182fb01fa 0x1540ce842304a6 0x25343a486410166)) (q (w 0xa2a02ac6a104ce 0x1e3428b87850e6e 0x213415a85610ace 0x25343a4864100aa) (w 0x15635082670846 0x99c02a88e703b5 0x253435087490c82 0x1c6c055866680ab))))) (q (q (q (q (w 0x24da045c281050a 0x2fe0ce881f0f82 0xa3a06dc27309f5 0xb0416d414b8192) (w 0x27409e827d042a 0x4f627c84f70986 0x37a0f4c1b509ed 0x40c0b640df83c2)) (q (w 0x99e11b82e303da 0xbd63b582ab0d65 0xbde05582850cc5 0xcc2180c2810e2d) (w 0x9a2185c34b068e 0x40c042430f85ca 0xb2418780488623 0xbd617a86d08093))) (q (q (w 0x10f217bc2f70601 0x6e40d384850906 0x1e140b4430185ea 0x212187c5ab09a6) (w 0x6fa11ac241046a 0x1daa0e3c1b5038e 0x3c0064315855a 0x1b42006c1e1043a)) (q (w 0x74c21e400f862a 0x1daa18ac2f5022e 0x1db218dc6d1053a 0x3c33f830104d2) (w 0x198c00e8717048e 0x1b42180c2f50ea6 0x1dac18086ff053a 0xa0c04787e48603)))) (q (q (q (w 0xc6c37f806904be 0x3c33f830105ea 0x5443a8804801f 0x7ec1488105020e) (w 0xc6c37f806903e6 0x7ac11b408f85ea 0xa4021831483d7 0x7ac03a81b9023e)) (q (w 0x942014c2f5005a 0x1bac331888103b6 0x23c306880705ca 0x1b4422e802903e6) (w 0x1a743a3863b02f6 0x3c3b4875305ee 0x220c31c801505be 0x1bfc3b682f5058a))) (q (q (w 0xb8c13b400f8636 0x7f2014c15105ca 0x7bc437408f846e 0x1d4007808f0052) (w 0xb144418639002a 0xc6c37f82f50eda 0x21408187cc83df 0x23c0ec81ef114a)) (q (w 0x18e400a8075001e 0x1db417a82c51106 0x1b42007c31b0dfe 0x1dac007867f055a) (w 0x1b8a007c76b11d6 0x2ec1ac85e504f6 0x1a5a00ac01d0e1e 0x7438780150502)))))) (q (q (q (q (q (w 0x1d0a00ac65d0e86 0x1d2a0f7c70f003a 0x7ce141870f0546 0x7bc32e4015802a) (w 0x1d0a0fdc2850502 0x213a11bc73311ce 0xee446c85bb0ad6 0x1d0c05d800d0e8a)) (q (w 0x541ad8359007e 0x7cc32e81fb0d2e 0x197413d82370dc6 0x7bc0fd869703e6) (w 0x6ea00ac1f30cba 0x127408941ef83c2 0x3a0f9c26905ca 0x584007416382c6))) (q (q (w 0x5760ae800e82c3 0x3a0fdc3e5001d 0xfdc007423786f2 0x9a61fa800e84bf) (w 0x3a13bc3fb001d 0xdfc00742f5882e 0xc061c0800e85ef 0x3a18ac385001d)) (q (w 0x55c007431b87c6 0x5560aa800e82af 0x3a0b3c167001d 0x1084007416582ca) (w 0xc8620c800e863b 0x3a193c41b001d 0x107c007432b883a 0xc5e2048316801f)))) (q (q (q (w 0xf9a181c4090605 0x138423643338812 0x12616280488677 0x6c2048c4590121) (w 0x138c01841b188ee 0x68627181a08063 0x131a0edc45503b5 0x746042817903a2)) (q (w 0xcf63c484d91085 0x132200ac0150d91 0x26c190433f85ee 0x59c0074321864e) (w 0x7435543418602 0x1c406443458c9e 0x19c405e86e6869f 0xd5e00a87d886ab))) (q (q (w 0x143a1acc0150af1 0x5441e435b802a 0xade00a82b686c3 0x211203cc01500f1) (w 0x542984363802a 0xdbe00a85a086cb 0x11e21bac0150b39 0x5436f4377802a)) (q (w 0x53600a814c86f3 0xe215dc0150575 0x540a14039802a 0xbce00a82f28287) (w 0x1e020d0c0150341 0x540be437b802a 0x2de00a80b682fb 0x76a02bc01500ad))))) (q (q (q (q (w 0x5414541db802a 0x226044814c802b 0x5360b3815703a1 0x19ea0e8c25f09f5) (w 0x1d6426882ad03e6 0xbaa145c75b0d9a 0x3dc012437d82c6 0x9617b8329065e)) (q (w 0x21207bc315001d 0x13120abc15702ce 0xce4243437f8472 0x21944244335866a) (w 0x89418b41bd837a 0x48c15d438183d2 0x228c13b837e870b 0x97c1d6437f892e))) (q (q (w 0x4562d48114872b 0xe6606280c30949 0x9ba1cdc2f70639 0xe9e12981a50bde) (w 0x216a025c04b0259 0x61c023412d807e 0x6c40c9863c808f 0xf6c05d818508ee)) (q (w 0x1d3c42941878786 0xf6c05d863d09ae 0x18e425241938786 0x1a410180750757) (w 0x45c01683aa8763 0x10c25243ab80d2 0x12ca021c069020a 0x6e41d5421b8436)))) (q (q (q (w 0x10c25941b983d6 0x7c40dc4043820e 0xeba0dcc0430522 0xc0c1d741eb8796) (w 0x1d940f584b303f6 0x21342b0878d118e 0x129406180a50cd6 0x45c056802d0db2)) (q (w 0xb0c15f80710de6 0x5ec0dc82b10192 0x29602181a700d2 0x7ec0dcc4ff030d) (w 0x8fc35282470eee 0x86c45280c90762 0x45c36c83990cd6 0x3241d8829103da))) (q (q (w 0x1de403480a5114a 0x29602181a70eb6 0x21c2a1856f06f1 0x1a9415880c9030a) (w 0xcd43da82811022 0x1bcc129803f0e5e 0x1b6433583c307e6 0xf4c03480ad0732)) (q (w 0xc6c02181a70eb6 0x7ae05283510966 0x7ac1e3834f022d 0x2941a884b30796) (w 0x1d6a021c043034e 0x1a943bc84ff030e 0x8040c887770db2 0x76401484a50966))))))) (q (q (q (q (q (q (w 0x43c3358105020e 0x69c0b1812b05ca 0x10c03487bb02b6 0xd2404f80848053) (w 0xd4c010820303b2 0x41408184a5005a 0x8603480770236 0x41c0b680710295)) (q (w 0xa400180210966 0x5d2001c04304ce 0x239c0ed81c303f2 0x119c03f86f30c8e) (w 0x1a9436c81d302f6 0x77c03a808f0322 0xcdc19c875f094a 0x11843ad80690006))) (q (q (w 0x1cdc17e837a8007 0x10a427984d3085e 0x162c06340218456 0x354069835b06ae) (w 0x1c1c00186868053 0xb614e82ad0282 0x60c23f883b0121 0x3bc04480f08087)) (q (w 0xe3c06b83a480ff 0xb540ac82788113 0x30c31c827d05a6 0x246180831c811f) (w 0x2960b28301001d 0xb0413e82230201 0x31e27b84fb0187 0xc9a069c3010109)))) (q (q (q (w 0x74427b83210186 0x5940aa80848187 0x108c22987b681af 0xf241ba838681df) (w 0x1e1423840f185e2 0x4062b485670a32 0x193c35382830fe5 0x15843c681c6821f)) (q (w 0x10fc20588ee8257 0xfac27b848b0e42 0x1aba065c0cb0fea 0x50608780eb068a) (w 0x43c31281db0d5d 0x21ac0dd414b9052 0x18d42b081951032 0xee405d80d5109e))) (q (q (w 0x1abc41486b10712 0x1a2408780eb001a 0x1a220aac03f0d52 0x1ab40aa86a90296) (w 0x504140827b0d4e 0xa04344810f102e 0x1532087c1410d4e 0x15c234414180ae)) (q (w 0xb440bb414b8786 0xae015833082ab 0x702050c25d0141 0xd8200cc019003e) (w 0xd6200fc4e709d2 0x97c189415b824e 0x13cc23e836e82db 0x1b40eb41758456))))) (q (q (q (q (w 0xd8c1ad855b0a12 0x94c09685fd024e 0x29413e406d8f1a 0xc7413b80d2824f) (w 0x9ca069c157064e 0x5de12f81d10682 0x28400c823100d9 0x9ba036c78d11be)) (q (w 0xa2c3ab40398072 0xdc429180528143 0xa0c392865080a7 0x10c08741838d9a) (w 0x1b2a0c3c2291022 0x37408a816f03ba 0x3f408786cf02f6 0x4a4021892f0366))) (q (q (w 0x194402886bd0632 0x47a021c1f30d16 0x6b41998093021a 0xc4c19184c70886) (w 0x10c11081b5037e 0x61c13982cb05d2 0x1b5418c82c905ca 0x1af436b86cd0016)) (q (w 0x19bc141865104f6 0x10e140868b0306 0x1e5c372819f0041 0x24e1ed87830f9e) (w 0x96c2c488e30391 0x1dec385830d09ae 0x13fc049856f0b66 0x11dc22e83890772)))) (q (q (q (w 0x36e1a080da8127 0x8627984e90041 0xcc4162809706f9 0x19bc05b82f90c5a) (w 0x1c0c09786e5072e 0x16cc04385750f06 0xbd424980850b76 0xf4c06d83eb04ee)) (q (w 0x35422e809301a6 0x9441dc838909ca 0x1b6400686cd0d9e 0x1b1c36186270dae) (w 0x194413d86bd0daa 0x21e140868b0506 0x4bc0188259055d 0x5dc36780d50712))) (q (q (w 0x842bb801f09fe 0x1b0c31386e50a1a 0x1e5c3c188b705be 0x10bc17e84290e06) (w 0x115c23b84230f9e 0x2040b182888127 0xf84069866f00fa 0x2de08783d307b6)) (q (w 0xa9207ec2b10355 0x12c023848b0052 0x17842a984250922 0x115c0ce84e30ade) (w 0x5dc36740298846 0x1b6404983c30772 0x12e05b86d8808f 0x12c02380290db1)))))) (q (q (q (q (q (w 0x194436386c30c4e 0x9ec35e88b70506 0x1b54140868b010e 0x92a014c6d70d9a) (w 0x964018822905d2 0xb240f986bf09d6 0xe2409c86d90cde 0x33407e403181aa)) (q (w 0x1b2c1fe813509f6 0x43c2f380dd0aea 0x119c24584a9084a 0xe0c26484c708de) (w 0x1b641648041049e 0x194401886cf001a 0x1af4140868b0506 0xa436686d704f6))) (q (q (w 0xa5404240318d8e 0x36c069827704d2 0xa401886d90592 0x1c0d640298d8e) (w 0x1b2c0d485410476 0x16b4185832f0662 0xc7412f827704d2 0xa1436c80d7001e)) (q (w 0x1b3400e865104fe 0x1b1c17b80290d82 0x131c10a84f88063 0xbdc0188047893a) (w 0x1092018c6d90d8e 0x13e424581cf0f7a 0x242025c45d05a6 0x16b404286cb0616)))) (q (q (q (w 0x21e06b827704d2 0x3a2048c12709f5 0xcc41f48541000a 0x16b40428301063a) (w 0x24412f8277010e 0xa64316804b01ae 0x1b544a0850108ee 0x1a2c36b86d90062)) (q (w 0x9fc35e86c7050a 0x1b04366801d0ca2 0x108c07640318052 0xc1c0f082f90e62) (w 0x19ba043c32f0662 0x1aec153810904da 0x1b5c22e80870136 0x9fc35e82850d16))) (q (q (w 0xc419b83390666 0x1b3400e865100ca 0x24636380290d82 0xe0c11e8455010d) (w 0xa1434580910daa 0x1944032827f0d7a 0xa436086cd003a 0x125c04e40878d8e)) (q (w 0x21c23784770daa 0x1b5c36c807b062e 0x39a043c3390062 0x9f404284f9026e) (w 0x212043c6d9010e 0x1b2a026c27d009a 0x1bdc3f788370796 0x53c04780690b82))))) (q (q (q (q (w 0x13435d82a70cde 0x194436386d9010e 0x1b0436b86cd003a 0x1a4c08b404d8052) (w 0x1bdc0dd81e103ea 0x1a434781ad0b82 0x1e3c0a78071011e 0xa9c2fa866f0f1a)) (q (w 0x117423b84b70d76 0xa1434586d51282 0x1b5c01885030d8e 0x194413f86bd1246) (w 0x13dc24586cd003a 0x1b6402684fb04fa 0x179a043c0290d82 0x10940d483af108e))) (q (q (w 0x21c1c181b5065e 0x248c245827d00ca 0x1b6402684f709f6 0x1af436382850d16) (w 0x1b3400e865104fe 0x1b0426080290d82 0x84c461404d8052 0xa64025862c810f)) (q (w 0x21c36a894108ee 0x140c026807d0102 0x9fc34586bd0062 0x194436b86d9050a) (w 0xa436086cd003a 0xc6169828c8053 0xdfa025c2390bf5 0x5c060404d8906)))) (q (q (q (w 0x23c41785370b82 0x1e0c3cb817500d2 0x13541c6838b0cde 0x231415386bb0b8e) (w 0x3ac361840f1142 0xf041ed850305f6 0x27c02c85c0802f 0x1c40ac8069011e)) (q (w 0x1aec035866f0492 0xd9c00586d5054e 0x1b5c36686d9002e 0xe24477843e802f) (w 0x122c1d686cf0612 0x114c094842309c6 0x5c1f581e909ee 0xf6c1e086d50982))) (q (q (w 0xbec36b83190016 0x5e01486d90d9a 0xb4c13e80d701ed 0xf4c476408189f6) (w 0x59419d831d0b66 0xe241db8221062a 0x9dc36783130426 0xc6404083eb04be)) (q (w 0xdca040c6cd0052 0xe2417d8397061e 0x6c1794087876e 0x2241928169086e) (w 0x16ac40c85330f0a 0x139423b845b0b4a 0x2b441b86ba8037 0xc741b3801b0f96))))))))) (q (q (q (q (q (q (q (q (w 0xf4c1db82fb0c4e 0xf8433783df07b2 0x19bc0ae8501010e 0x6e280808707c2) (w 0xa9c365831b0cdd 0x73406b800f068e 0x30c27b812905a6 0xc6412f839503a2)) (q (w 0x22636c82df0052 0xfac193815d0cdd 0x21c00d83d307c2 0x1b5428080890d9e) (w 0x1b3417d86d70102 0x130400b80290db2 0x5c14186c0802f 0x32a00bc27f0d7a))) (q (q (w 0x117c211830909c2 0x1b3a00dc38905f6 0x1944094892f072a 0x9ec35e80290632) (w 0x8840b684f68103 0x91c0874087836a 0x7404086c08113 0xc6404386510d9a)) (q (w 0xa0436040818052 0x1944040868b0156 0x10c00e86c08103 0x194401480810d9a) (w 0x28c3604081802e 0x24e1ed88e88123 0xc941f583670655 0x176c40c8595074a)))) (q (q (q (w 0xf4c1ef817d0ba6 0x26e17d8389072e 0x4941b684db0071 0xe94079832502d2) (w 0x206428d85330f0a 0x26c2d285af0b56 0x2c405a866f02c6 0x189c02888b10172)) (q (w 0x139406a83890d86 0xbca01cc2fb08b6 0x5a405c80b107be 0x1f3c3e58397111a) (w 0x14617d83890f06 0xe204dc27b0121 0x189c00580510ade 0xa0434586d7077e))) (q (q (w 0x20436a809b0d7a 0xe636680290122 0x116c17d84770679 0xd9c36b8395060e) (w 0x59c190800f07a6 0x1b341e284fb04e6 0x24404086d504be 0x10c01c86cf0052)) (q (w 0x1fd2014c0910052 0xc2440c878f1166 0x5c328403989c2 0xa636c80178052) (w 0x3a021c3db09e5 0x5c444c405181ae 0x246055864c8103 0x3a00fc50d003d))))) (q (q (q (q (w 0x1d7c2e7409b91ee 0x464034831b03f6 0x9a04ec15d0fe2 0xc6c04040a38292) (w 0x14617b80508163 0x12d205ac3830f25 0x174a05bc4bf0412 0x3063ce80b98072)) (q (w 0x302061c2f70299 0xe5433040c18846 0x34e11688d08197 0x5203cc0790465) (w 0x15d42ac884f0032 0x10940c285e70ad6 0xb43eb4019833a 0x36e0fe810e805b))) (q (q (w 0x37610782110bf9 0x1692073c1d9021d 0x43a074c3970072 0x90408740ed848a) (w 0x3de0c8810e81e7 0x43a07ec483021d 0x1d4087407780ee 0x4360ef810e80eb)) (q (w 0x43a038c071021d 0x66408741118222 0x49643f810e822b 0x43a093c239021d) (w 0x20c087412f85c6 0x4d6455810e8107 0x43a037c06f021d 0xbb4087406980d2)))) (q (q (q (w 0x4e60f387f2826f 0x43a0a6c75f021d 0x24c4087416784f2 0x47608e810e82d3) (w 0x33a0b6c79b021d 0x8d408740cf83ce 0x426084810e82df 0x43a024c1e70091)) (q (w 0x23c087404d809a 0xe001810e811f 0x43a025c04b021d 0xbec15e409d813a) (w 0x108c17d80e8821f 0x22c35040e98712 0x1664006876082e3 0x19040b886670296))) (q (q (w 0xa0c045805504c6 0x1b5428180270142 0x9ec013405589fe 0x140c27f80550dde) (w 0x9ec156803c80ab 0x7cc316403d804e 0x22e156829d0cda 0x3ee11080fb0625)) (q (w 0x181a0b8c1b50885 0xad405e864b03e6 0x22a0bac64d0cb6 0x6140ed417791ce) (w 0x2ec2f2803b02fb 0x22e04586a28077 0x22c427803b0255 0x1a8a095c28b0176)))))) (q (q (q (q (q (w 0x5dc07041838556 0x4ae00b828b0256 0x5d618c81750cd1 0x7dc316829b01f9) (w 0x7fc0b881130646 0x5c1458175036a 0xe0c2d841138256 0x115416480410032)) (q (w 0x1934089865b04d6 0xa0c00b812b0c3e 0xefc1c481408083 0x9c421180728227) (w 0x23446340738632 0x3541df80730562 0x9c42118309007e 0x2e407740738632))) (q (q (w 0x1cc141864c811b 0xc6418982210d36 0x1cc13d868c80e7 0xa6c31640738502) (w 0xa0402080890092 0x1a3447386528093 0x9ec141828b0092 0x239c05040498502)) (q (w 0x1cc25686530173 0x3be141827b0092 0x12403984ad0171 0xaec14d80788173) (w 0x3e406c8207009e 0x2e433080f5037a 0x94c0ce80e3006e 0xb7c256828301de)))) (q (q (q (w 0x1cc110845f030a 0x5c18c80490626 0x12b40be80a0806f 0x1b84141865b0c66) (w 0x12600b82c7006e 0x6dc024804101f5 0xb2c0bc82190dc2 0xdc16384f904e6)) (q (w 0x5e410c80370f3e 0x10627c82730596 0x115401d861f0031 0x12401e86f08093) (w 0x122c01b82df095a 0x9ec1458017036a 0x22a01bc0410506 0xde00b80370502))) (q (q (w 0x163c4058053063d 0x3a401c80c10686 0xbec21183b70612 0x234055818b08a6) (w 0x9c00b842308a6 0x1a6a01cc4ad006e 0xe40658285072a 0xdc01380ab0252)) (q (w 0xa1434c4039895a 0x9c05580390cbe 0xe604384ad006e 0xe434a82850cb5) (w 0x12b401b80270156 0xc7402680808073 0xc5414f82a10546 0x13e4134827d02ca))))) (q (q (q (q (w 0x64316848b09ee 0x18cc3708455052e 0x5c2568037004e 0x21c13f80eb0072) (w 0x17540fd84448033 0x43a01ec25301ea 0x178c0fd86e706aa 0x108c0c2803d0dd2)) (q (w 0x3c12f803d88b2 0x131a020c2b1063a 0x10406b82d70446 0x5c2568037004e) (w 0x64043827f0072 0x2400884bc8083 0xc5411b827d0026 0x12b401b80270082))) (q (q (w 0xc9c18d87da8023 0x9a427b849d01ae 0x125c07e813c8027 0x5c01b80130022) (w 0x12b401b8027053e 0x7ec3ed4011802e 0x67417081bc8027 0xf400985e3088a)) (q (w 0x35c0428315063a 0x13ec24e826904ee 0x21f422c81d109f2 0x21c00c8011030a) (w 0x12b401b802704fe 0x552008c039002e 0x6dc143828f0152 0xdc008803903a2)))) (q (q (q (w 0x6614b862c8027 0x12b401b80270026 0xb4400c4013802e 0x4c0db8019850e) (w 0x5c01c8011010e 0x462568037004e 0xc7405a830b0609 0xb6c10985ad000e)) (q (w 0x89445f81ad05ae 0x6d40e1822903ca 0x9fc14282f7006e 0x97c0d440138022) (w 0xe603280a5065e 0xe4042827700a1 0x4417b80470026 0x9dc063800e8027))) (q (q (w 0x9d40724039810a 0x246c0d483af000a 0x25419f832f0662 0x7a427d800f05ae) (w 0x11c01c807b0026 0x1601b801105ee 0x26419781a903c9 0x6d4011403d812a)) (q (w 0x25c143832f0352 0xf418e82d9049a 0xe4002825f04d2 0x4417b80470026) (w 0x33c0934005806e 0x90c0f2813f0702 0xa7c0934011836a 0x5c2568037004e))))))) (q (q (q (q (q (q (w 0x17448d401380f6 0x242011c32f0652 0x1ec03e85ad00ce 0xae015809e8073) (w 0xc1c015805b0071 0x1324245846f0046 0xdc0138013098e 0x1ec0088017095a)) (q (w 0x125c0044013800a 0x13241fe891b069a 0x26401e8331098e 0x17b2004c013012a) (w 0x9c19781a90546 0x4400b84ad006e 0x62008c00500f6 0x13ec00885ad00ce))) (q (q (w 0xdc01380170012 0x2603d807d095a 0xa8c334801d0eb1 0x4e00b80270023) (w 0x2401b806b0fe1 0x1ac2604009802e 0xe0c2568037004e 0xdc00940098012)) (q (w 0xa8c00b4013895a 0x7626786cc8033 0x17b43b14023806e 0x1cfc00d86a28057) (w 0xdc0138019076a 0x8840118005095a 0xa14004839f0626 0x6401540058026)))) (q (q (q (w 0x12b401b8027000a 0x1414187e4800b 0x4e00287e48013 0xa200cc0050ef1) (w 0x140a4401b853a 0x1433540238012 0x14012402b8012 0xa0405140258012)) (q (w 0xde0048005095a 0xe6a01cc2ab0051 0x240a480270186 0xdf201ec4ad000a) (w 0xe400c40418192 0x28400289588033 0xac01484ad0026 0x11e01b80050d4a))) (q (q (w 0xab431680410cd9 0x1435240418036 0x94183805a8093 0x131c245846f006e) (w 0x11c19f802905ee 0x9600c80130112 0x224061809b0079 0x11c17b80190026)) (q (w 0x1f402086a2807b 0x3f401e818d004a 0x11c17b833f098e 0x6401480130112) (w 0x122009c005006e 0x15c1ee40198502 0xf0c32180e10ec6 0x1400480290cd6))))) (q (q (q (q (w 0xab425680a10026 0x1413d86f30052 0x1400d87788013 0xaac00140258c5a) (w 0xe0148025000a 0x103400180e10ec5 0x1413d80190de6 0x284009802b0052)) (q (w 0x140048687095a 0xc01180268007 0x4843624003895a 0x161f688d9074a) (w 0x2632580ab0ce9 0x87a009c2850502 0x1a1200cc003058a 0x4c14380190ce6))) (q (q (w 0x5e34380170d0e 0xee4206812301e1 0x231c24988950712 0x151428c87850cfa) (w 0x159c006878d1032 0x213c33c85610ad2 0xa405d860311ce 0x5c338864b0cee)) (q (w 0x19b4001868308ba 0x22009c67b0026 0xa2004c01304f6 0x2600482830fb6) (w 0x17f40b9820b00d9 0x94c3c68427032e 0x81c2fe4013830a 0x5e06e84b7040a)))) (q (q (q (w 0x1de200cc1630011 0x237a011c6d9005a 0x66c15985fd0f82 0x5740044025845e) (w 0xb607b816c8057 0xa8c013800b0e19 0x18540498430806f 0x13fc2b385650f0a)) (q (w 0x1564009403d88ee 0x841bd85d30bba 0x13fc01f819f0456 0x2cc1ed845d08ee) (w 0x4e0c2803d109e 0x860b780f701b5 0x10636e80e30e19 0x2132023c10b0161))) (q (q (w 0x2ec0c08493119a 0x1a8c3b186690de2 0x11c00440498eb2 0x13e12f8022809b) (w 0x212018c0e70061 0x8c018814f10ae 0x10541738367044e 0x59a028c0750286)) (q (w 0x18e416682cf029e 0x49413e802280a7 0x15e14f82df0fe2 0x6b405f81cd0385) (w 0xac4131825305ba 0x1f40258775024a 0x8435b818500ae 0x1d408681690206)))))) (q (q (q (q (q (w 0xcdc19c814d0bd6 0x243f880690546 0x8616f829f0542 0x494010816b0de1) (w 0xb7c3f882a3053e 0x1bc1a580328043 0x164410804b868e 0x44409b860d05a2)) (q (w 0x14c2f580750046 0x14e004806904ca 0x103c2c683a105dd 0x171c0288601063e) (w 0xdac2bf856f0b22 0x1cfc1e082fb0b0a 0x1174012874d0662 0xd1c1a5803302f6))) (q (q (w 0x21408380591132 0x17ac03a81af022e 0x8c018808f029e 0xf4c3ac80471216) (w 0x2403482650c86 0x8402986f104a6 0xa8416f87f10022 0xc3ba822f053e)) (q (w 0x8a012c6b70546 0x40c019c0850062 0x9940128115023a 0x24008829f00d2) (w 0xa8c16f87f10542 0x47c02c804a804b 0xa3409a814f010a 0x8c08180770062)))) (q (q (q (w 0x99415887e31042 0xd1c44c404780d2 0x3cc08b809f020e 0x1c4031811502b2) (w 0xa3a025c06904ca 0x8c13e80310622 0x8402380250096 0xa7c16f87f10022)) (q (w 0x4615080090546 0x152010c2690045 0x117406940258006 0xee473803a8063) (w 0x1f6a023c1190fb5 0xd403f404b813a 0x1461d480d0806b 0x8a00ac1850029))) (q (q (w 0xb14011405385a2 0x15e0e7802280ab 0x8a02cc2d50045 0x9dc011405b839a) (w 0x18e27c802280bb 0x8a032c4fb0045 0x414004402389ee 0x1a6081800880cf)) (q (w 0x22035c1070011 0x57c004406d80ee 0x1c6062800880df 0x22039c0750011) (w 0xc6c004407582a2 0x1e60fd800880ef 0x2203dc1610011 0x45c004407d8236))))) (q (q (q (q (w 0x1fe03d813a8013 0x173a040c04f0759 0x18603080878212 0x21403d8301013d) (w 0x4242e78073005a 0x5bc035806700c2 0x841e8402d80d2 0x1fc03e402180ee)) (q (w 0x84041806d00f2 0x1b02010c02d0526 0x2424360402d8272 0x18401087f080c3) (w 0x12a010c6c1005a 0x12441c2402d8272 0x12e22884230342 0x63c1b4801f114d))) (q (q (w 0x5c10684bb0856 0x48c15d82070422 0x94c3da829d007e 0x14fc2b7819302fe) (w 0x95c2e381470bee 0x2ec1ed84770786 0x180406681e2803f 0x171c0a3804b003e)) (q (w 0x1c542b785e10a7e 0x52c14e82570f6a 0x18bc32b80bb0786 0x841ed80250e12) (w 0x94c013871d08ee 0x7e01782850d82 0x63a010c1290101 0x16240dd8509032a)))) (q (q (q (w 0x12e183879d05de 0xd5a010c00b0041 0x68c177812d1016 0x400b858d0a9e) (w 0xe7431b84f10a22 0x1f142ca85190bf2 0x61e280bb0bb6 0xebc00787b100fd)) (q (w 0x14cc18f8367009e 0x4238804b0b56 0x44c13181b7007e 0x94c3d282ad0016) (w 0x11dc080884d02fe 0x8405d82fb078a 0x4396856e8003 0x1c5438e84770fe2))) (q (q (w 0x195c05d83c50226 0xbec0a9802f050a 0x1c24317801f0e1a 0x192000c6c1004e) (w 0x2e3f8804f00a6 0x6e43f483b90e2a 0x1a44013845d0d82 0x3e0758001050e)) (q (w 0x9c36081b90015 0x3ac00082870d22 0xddc09982f28017 0x1e1405387a30862) (w 0x15a42b388190a32 0x61422e803f0ac2 0x7e1dc88e70176 0x14402983eb00c9)))))))) (q (q (q (q (q (q (w 0x123c0ea8465091a 0x1fac05384f106f6 0x1f1440c85190bf2 0x10c42ae85d30bb6) (w 0x95430e81390fe2 0x98414e84d709b6 0xe241dc801f015e 0xbfc17e800b0e2a)) (q (w 0x1c243178287001e 0x3ac0c2845d007e 0x9c36088e70176 0x2e38e80010d22) (w 0x9c00584770e39 0x72c02783128017 0x6541af805b0046 0x11c1d3807900ee))) (q (q (w 0x15ac2ac884f015a 0x20e42e985dd0f1a 0xab4015803f0e1a 0x117438e8477030a) (w 0x240f08692801f 0x1c4039821d01fe 0x4e4016800700be 0x3c01580010d82)) (q (w 0x1b04156827f0dba 0x434880270e3a 0x2172004c00b0cae 0x1b744a2804102b6) (w 0x195c317827f053a 0x1b0400484770016 0x1c740008691004e 0x94c3d28014801f)))) (q (q (q (w 0x9fc360862f0dba 0x15640078319002b 0x174c2ee878d0ad6 0x117438e80091026) (w 0x434886c1004e 0xe8a004c00b0cae 0x1c5411883ed076a 0x78426c84bf016e)) (q (w 0x10c444a8367060e 0x1f142a58331065a 0x185430b82f905fa 0x1c2431780430bb2) (w 0x165c23b845d007e 0x2401283db0362 0x434886c1030a 0xfbc1b2400f804e))) (q (q (w 0x8c41da83a30be6 0x12fc05b871506ba 0xd9c18381e1096a 0xfc3178331065a) (w 0xf6c0d8859708ba 0x139c26a8009004a 0x134c21887c50bf2 0x1b040c28477001e)) (q (w 0x7e01380010d22 0x1c540f0827f0439 0x7c17c8397076a 0x17c003800f09aa) (w 0x6c428c800b0cae 0x614004802507b6 0x9c00086910d82 0x3e2ac8014800f))))) (q (q (q (q (w 0x204c2e985dd0f1a 0x9c22e803d000e 0x434886c1030a 0xc64004800b0cae) (w 0xdc38e40078e3a 0x1c5200ac0090d82 0x65411881ef000a 0x5c0d281c5112a)) (q (w 0x1e342ac87c50a96 0x183c30d86150c2e 0x213c00983910726 0x117401f87090c5e) (w 0x165c01e84770632 0x6141ed81b10b9a 0x1b72002c2fd05fe 0x7c022800504fe))) (q (q (w 0x4348802705f2 0x157c00480250272 0x5400586570e3a 0x51404340058d82) (w 0xed438a81e101be 0x142ec84d5072e 0x941ed81b10a32 0x9c38e81390fe2)) (q (w 0x434886c1030a 0x1c00586570012 0x15ac0074005802a 0x11742e985dd0f1a) (w 0xc640008691004e 0x140058657002a 0x1c409871c800f 0x1a443608027000a)))) (q (q (q (w 0xa3a000c01d0002 0x72a002c05900d2 0x15403140079286 0x2e02b81568013) (w 0x194175805d025d 0x1d4019400f80aa 0x2c007401380de 0x44014400b8012)) (q (w 0x13402d81c28023 0x12e42458006802b 0xc741938367009e 0x1e22e87a3002a) (w 0x1a000c0110001 0x11743ba400788f6 0x5615680288023 0x2002c0050065))) (q (q (w 0x6c31640178506 0x6400b8669001e 0x3c303401b8002 0x7601480010032) (w 0xee415c88230069 0x1d8c3c6854501aa 0x213c00685610ad2 0xec09880bb0e7e)) (q (w 0x18b400e86a30eb2 0xb7c014803f001e 0x6c07580010032 0x9ec378400f84c6) (w 0x4007801d0037 0xe41418668801f 0x3a00ec00f0002 0x1a00fc0290556)))))) (q (q (q (w 0x159c0ca87850a96 0x2ec116884f0aae 0x1a8c3ac80110eea 0x64001801d003e) (w 0x94c00781890002 0xaac00d40078052 0xa4003800f0002 0x3e00b8668800f)) (q (w 0x1d8c1c483b9056d 0x2c39f862d001a 0x3c075803b11ce 0x1a8c0008263109e) (w 0x6c00380bd0c86 0x1c00080150eb2 0x1c01482a90052 0x2e1408000800f))) (q (w 0x2c0c14007800e 0xaac3ba400b8052 0x9401840038006 0x2413d848b0de2) (w 0x1f142fc829b0c5a 0x2c0018925116e 0x3e00080070052 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,192),(1,7516626989),(2,102814001233948),(3,96),(4,15973490875),(5,368680),(6,7933005275287042326630),(7,843821),(9,869297543224590364),(11,153),(13,12953026614),(20,52),(29,3800412115392620994585),(36,529893349137725847370073546797),(42,12953575611),(50,1818814),(118,106114751537196),(267,126941380519152061321445424),(518,29319661241959791401967641),(682,3449129),(790,1523770),(916,89464679944432381115793433),(1139,382846104058011673)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2186356 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (w 0x122008c29b0051 0x155410b4015801a 0x5439f872906d6 0xaac11681b70cd2) (w 0xfac001847b08ba 0x24032827b0916 0x5c008862d00aa 0x6240078001000e)) (q (w 0x1a8a001c00b0052 0x1d8a004c0010502 0xec206873f001a 0xa0c13d866911ce) (w 0x240db87590036 0x1e00080070052 0x15417580ed0009 0x2614e8006800b))) (w 0x2431680130009 0x1c15680030002 0x52 0x0))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.H4 := by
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
  have Z35 := (m.sepC 1 (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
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
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z360 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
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
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z880 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z993 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1013 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1091 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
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
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1359 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1360 := (m.upC 26 0 [30, 10, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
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
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1610 := (m.upC 31 0 [30, 29, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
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
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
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
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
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
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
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
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2612 := (m.upC 50 0 [54, 58, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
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
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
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
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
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
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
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
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 2 0 11 0 (by decide))
  have Z3896 := (m.pairC 2 1 11 0 (by decide))
  have Z3900 := (m.pairC 2 1 19 0 (by decide))
  have Z3901 := (m.pairC 2 0 21 0 (by decide))
  have Z3903 := (m.pairC 2 0 25 0 (by decide))
  have Z3904 := (m.pairC 2 1 25 0 (by decide))
  have Z3906 := (m.pairC 2 1 26 0 (by decide))
  have Z3908 := (m.pairC 2 1 28 0 (by decide))
  have Z3909 := (m.pairC 2 0 31 0 (by decide))
  have Z3910 := (m.pairC 2 1 31 0 (by decide))
  have Z3915 := (m.pairC 2 0 35 0 (by decide))
  have Z3916 := (m.pairC 2 1 35 0 (by decide))
  have Z3922 := (m.pairC 2 1 41 0 (by decide))
  have Z3924 := (m.pairC 2 1 42 0 (by decide))
  have Z3925 := (m.pairC 2 0 47 0 (by decide))
  have Z3926 := (m.pairC 2 1 47 0 (by decide))
  have Z3930 := (m.pairC 2 1 50 0 (by decide))
  have Z3931 := (m.pairC 2 0 55 0 (by decide))
  have Z3935 := (m.pairC 2 0 61 0 (by decide))
  have Z3936 := (m.pairC 2 1 61 0 (by decide))
  have Z3937 := (m.pairC 2 0 62 0 (by decide))
  have Z3938 := (m.pairC 2 1 62 0 (by decide))
  have Z3939 := (m.pairC 11 0 13 0 (by decide))
  have Z3940 := (m.pairC 11 0 19 0 (by decide))
  have Z3941 := (m.pairC 11 0 21 0 (by decide))
  have Z3942 := (m.pairC 11 0 25 0 (by decide))
  have Z3943 := (m.pairC 11 0 26 0 (by decide))
  have Z3944 := (m.pairC 11 0 28 0 (by decide))
  have Z3945 := (m.pairC 11 0 31 0 (by decide))
  have Z3947 := (m.pairC 11 0 32 1 (by decide))
  have Z3948 := (m.pairC 11 0 35 0 (by decide))
  have Z3949 := (m.pairC 11 0 38 0 (by decide))
  have Z3951 := (m.pairC 11 0 41 0 (by decide))
  have Z3952 := (m.pairC 11 0 42 0 (by decide))
  have Z3953 := (m.pairC 11 0 47 0 (by decide))
  have Z3955 := (m.pairC 11 0 50 0 (by decide))
  have Z3956 := (m.pairC 11 0 55 0 (by decide))
  have Z3958 := (m.pairC 11 0 61 0 (by decide))
  have Z3959 := (m.pairC 11 0 62 0 (by decide))
  have Z3960 := (m.pairC 13 0 19 0 (by decide))
  have Z3962 := (m.pairC 13 0 25 0 (by decide))
  have Z3963 := (m.pairC 13 0 26 0 (by decide))
  have Z3964 := (m.pairC 13 0 28 0 (by decide))
  have Z3965 := (m.pairC 13 0 31 0 (by decide))
  have Z3966 := (m.pairC 13 0 32 0 (by decide))
  have Z3968 := (m.pairC 13 0 35 0 (by decide))
  have Z3971 := (m.pairC 13 0 41 0 (by decide))
  have Z3972 := (m.pairC 13 0 42 0 (by decide))
  have Z3973 := (m.pairC 13 0 47 0 (by decide))
  have Z3975 := (m.pairC 13 0 50 0 (by decide))
  have Z3976 := (m.pairC 13 0 55 0 (by decide))
  have Z3978 := (m.pairC 13 0 61 0 (by decide))
  have Z3979 := (m.pairC 13 0 62 0 (by decide))
  have Z3980 := (m.pairC 19 0 21 0 (by decide))
  have Z3981 := (m.pairC 19 0 25 0 (by decide))
  have Z3982 := (m.pairC 19 0 26 0 (by decide))
  have Z3983 := (m.pairC 19 0 28 0 (by decide))
  have Z3984 := (m.pairC 19 0 31 0 (by decide))
  have Z3986 := (m.pairC 19 0 32 1 (by decide))
  have Z3987 := (m.pairC 19 0 35 0 (by decide))
  have Z3988 := (m.pairC 19 0 38 0 (by decide))
  have Z3990 := (m.pairC 19 0 41 0 (by decide))
  have Z3991 := (m.pairC 19 0 42 0 (by decide))
  have Z3992 := (m.pairC 19 0 47 0 (by decide))
  have Z3994 := (m.pairC 19 0 50 0 (by decide))
  have Z3995 := (m.pairC 19 0 55 0 (by decide))
  have Z3997 := (m.pairC 19 0 61 0 (by decide))
  have Z3998 := (m.pairC 19 0 62 0 (by decide))
  have Z3999 := (m.pairC 21 0 25 0 (by decide))
  have Z4000 := (m.pairC 21 0 26 0 (by decide))
  have Z4002 := (m.pairC 21 0 31 0 (by decide))
  have Z4005 := (m.pairC 21 0 35 0 (by decide))
  have Z4008 := (m.pairC 21 0 41 0 (by decide))
  have Z4009 := (m.pairC 21 0 42 0 (by decide))
  have Z4010 := (m.pairC 21 0 47 0 (by decide))
  have Z4012 := (m.pairC 21 0 50 0 (by decide))
  have Z4013 := (m.pairC 21 0 55 0 (by decide))
  have Z4015 := (m.pairC 21 0 61 0 (by decide))
  have Z4016 := (m.pairC 21 0 62 0 (by decide))
  have Z4017 := (m.pairC 25 0 26 0 (by decide))
  have Z4018 := (m.pairC 25 0 28 0 (by decide))
  have Z4019 := (m.pairC 25 0 31 0 (by decide))
  have Z4020 := (m.pairC 25 0 32 0 (by decide))
  have Z4021 := (m.pairC 25 0 32 1 (by decide))
  have Z4022 := (m.pairC 25 0 35 0 (by decide))
  have Z4023 := (m.pairC 25 0 38 0 (by decide))
  have Z4024 := (m.pairC 25 0 38 1 (by decide))
  have Z4025 := (m.pairC 25 0 41 0 (by decide))
  have Z4026 := (m.pairC 25 0 42 0 (by decide))
  have Z4027 := (m.pairC 25 0 47 0 (by decide))
  have Z4029 := (m.pairC 25 0 50 0 (by decide))
  have Z4030 := (m.pairC 25 0 55 0 (by decide))
  have Z4032 := (m.pairC 25 0 61 0 (by decide))
  have Z4033 := (m.pairC 25 0 62 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
  have Z4038 := (m.pairC 26 0 35 0 (by decide))
  have Z4039 := (m.pairC 26 0 38 0 (by decide))
  have Z4040 := (m.pairC 26 0 38 1 (by decide))
  have Z4041 := (m.pairC 26 0 41 0 (by decide))
  have Z4042 := (m.pairC 26 0 42 0 (by decide))
  have Z4043 := (m.pairC 26 0 47 0 (by decide))
  have Z4045 := (m.pairC 26 0 50 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4048 := (m.pairC 26 0 61 0 (by decide))
  have Z4049 := (m.pairC 26 0 62 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4053 := (m.pairC 28 0 35 0 (by decide))
  have Z4056 := (m.pairC 28 0 41 0 (by decide))
  have Z4057 := (m.pairC 28 0 42 0 (by decide))
  have Z4058 := (m.pairC 28 0 47 0 (by decide))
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
  have Z4071 := (m.pairC 31 0 42 0 (by decide))
  have Z4072 := (m.pairC 31 0 47 0 (by decide))
  have Z4074 := (m.pairC 31 0 50 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4086 := (m.pairC 32 1 41 0 (by decide))
  have Z4088 := (m.pairC 32 1 42 0 (by decide))
  have Z4090 := (m.pairC 32 1 47 0 (by decide))
  have Z4094 := (m.pairC 32 1 50 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 38 0 (by decide))
  have Z4105 := (m.pairC 35 0 41 0 (by decide))
  have Z4106 := (m.pairC 35 0 42 0 (by decide))
  have Z4107 := (m.pairC 35 0 47 0 (by decide))
  have Z4109 := (m.pairC 35 0 50 0 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 38 0 41 0 (by decide))
  have Z4116 := (m.pairC 38 0 42 0 (by decide))
  have Z4118 := (m.pairC 38 0 47 0 (by decide))
  have Z4124 := (m.pairC 38 0 55 0 (by decide))
  have Z4128 := (m.pairC 38 0 61 0 (by decide))
  have Z4129 := (m.pairC 38 1 61 0 (by decide))
  have Z4131 := (m.pairC 38 1 62 0 (by decide))
  have Z4132 := (m.pairC 41 0 42 0 (by decide))
  have Z4133 := (m.pairC 41 0 47 0 (by decide))
  have Z4135 := (m.pairC 41 0 50 0 (by decide))
  have Z4136 := (m.pairC 41 0 55 0 (by decide))
  have Z4138 := (m.pairC 41 0 61 0 (by decide))
  have Z4139 := (m.pairC 41 0 62 0 (by decide))
  have Z4140 := (m.pairC 42 0 47 0 (by decide))
  have Z4142 := (m.pairC 42 0 50 0 (by decide))
  have Z4143 := (m.pairC 42 0 55 0 (by decide))
  have Z4145 := (m.pairC 42 0 61 0 (by decide))
  have Z4146 := (m.pairC 42 0 62 0 (by decide))
  have Z4148 := (m.pairC 47 0 50 0 (by decide))
  have Z4149 := (m.pairC 47 0 55 0 (by decide))
  have Z4151 := (m.pairC 47 0 61 0 (by decide))
  have Z4152 := (m.pairC 47 0 62 0 (by decide))
  have Z4158 := (m.pairC 50 0 55 0 (by decide))
  have Z4160 := (m.pairC 50 0 61 0 (by decide))
  have Z4161 := (m.pairC 50 0 62 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h30 h50 h63 h89 h92 h105 h113 h123 h124 h125 h128
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u50 := posOk (f:=f) (i:=50) ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mpr h50)
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u89 := negOk (f:=f) (i:=89) (fun eq => h89 ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u105 := negOk (f:=f) (i:=105) (fun eq => h105 ((cell (p:=z) (x:=40) (s:=1) (by decide) (by decide)).mp eq))
  have u113 := negOk (f:=f) (i:=113) (fun eq => h113 ((cell (p:=z) (x:=48) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u28 := (R u92 Z1394 92)
  have u94 := (R u30 Z1500 30)
  have u37 := Z1871
  have u101 := Z1872
  have u114 := (R u50 Z2541 50)
  have u57 := Z2912
  have u121 := Z2913
  have u122 := (R (R (R u121 (R (R (R Z2945 u89 89) u105 105) u113 113) 121) u123 123) u125 125)
  have u58 := (R u122 Z2946 122)
  have u126 := (R u124 (R u122 (R u121 Z2973 121) 122) 124)
  have u106 := (R u124 (R u122 (R u121 Z2975 121) 122) 124)
  have u90 := (R u124 (R u122 (R u121 Z2976 121) 122) 124)
  have u116 := (R u124 (R u122 (R u92 Z3093 92) 122) 124)
  have u108 := (R u124 (R u122 (R u92 Z3094 92) 122) 124)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2186356 := ⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R Z1127 u94 94),Z2424,Z3835⟩,⟨(R u71 Z330 71),(R u124 (R u92 Z1438 92) 124),Z2777,Z3975⟩,⟨Z599,Z1751,Z3279,Z4060⟩,⟨Z875,Z2055,Z3616,Z875⟩⟩,⟨⟨(R u65 Z63 65),(R u71 Z1174 71),(R (R Z2487 u108 108) u128 128),Z3896⟩,⟨(R u1 Z389 1),(R u30 Z1512 30),Z2850,Z3995⟩,⟨(R u7 Z710 7),Z1842,Z3353,Z4080⟩,⟨Z935,Z2188,Z3670,Z935⟩⟩,⟨⟨(R u71 (R u65 Z126 65) 71),Z1220,Z2616,Z3931⟩,⟨Z461,Z1581,(R (R Z2906 u116 116) u128 128),(R Z4019 u90 90)⟩,⟨Z765,(R u37 Z1911 37),Z3434,(R Z4113 u63 63)⟩,⟨(R Z994 u28 28),Z2234,Z3756,(R Z994 u28 28)⟩⟩,⟨⟨Z183,(R (R Z1312 u28 28) u58 58),Z2666,Z3952⟩,⟨Z526,(R u30 Z1608 30),(R u57 Z3013 57),Z4038⟩,⟨Z799,(R u101 (R u71 Z1997 71) 101),Z3563,Z4143⟩,⟨Z1064,Z2348,Z3786,Z1064⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),(R u7 Z1139 7),Z2435,Z3861⟩,⟨(R u7 Z339 7),Z1487,(R (R Z2804 u114 114) u126 126),Z3980⟩,⟨(R Z647 u69 69),Z1773,Z3319,Z4065⟩,⟨(R u50 Z882 50),(R u57 Z2067 57),Z3644,(R u50 Z882 50)⟩⟩,⟨⟨(R u65 Z67 65),Z1189,(R u57 Z2503 57),(R Z3904 u90 90)⟩,⟨(R u65 Z424 65),(R u30 Z1517 30),Z2857,Z4000⟩,⟨(R u7 Z723 7),(R (R Z1865 u108 108) u116 116),Z3384,Z4094⟩,⟨Z956,Z2195,Z3710,Z956⟩⟩,⟨⟨Z156,Z1224,(R (R (R Z2642 u113 113) u116 116) u123 123),(R Z3938 u63 63)⟩,⟨(R (R Z490 u90 90) u106 106),Z1588,(R (R Z2911 u116 116) u128 128),(R Z4023 u90 90)⟩,⟨Z777,(R u101 Z1934 101),Z3469,Z4124⟩,⟨(R u92 Z1001 92),(R u37 Z2278 37),Z3760,(R u92 Z1001 92)⟩⟩,⟨⟨Z187,(R Z1362 u28 28),(R u101 Z2736 101),(R Z3958 u126 126)⟩,⟨Z545,(R u92 Z1637 92),(R u57 Z3111 57),Z4042⟩,⟨Z805,Z2025,Z3569,Z4149⟩,⟨(R u30 Z1091 30),(R (R Z2380 u106 106) u126 126),Z3801,(R u30 Z1091 30)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R u7 Z1149 7),Z2458,Z3874⟩,⟨(R u71 Z362 71),(R (R Z1497 u94 94) u125 125),Z2813,Z3984⟩,⟨Z682,Z1799,Z3327,Z4069⟩,⟨Z902,Z2126,Z3653,Z902⟩⟩,⟨⟨(R u65 Z71 65),Z1201,(R (R u50 Z2563 50) u58 58),Z3910⟩,⟨Z444,Z1553,Z2869,Z4009⟩,⟨(R u71 Z740 71),(R (R Z1870 u108 108) u116 116),Z3390,(R Z4102 u63 63)⟩,⟨Z967,(R (R (R Z2220 u105 105) u108 108) u123 123),Z3716,Z967⟩⟩,⟨⟨Z161,Z1233,(R u50 Z2648 50),(R Z3942 u90 90)⟩,⟨Z497,Z1592,(R u57 Z2922 57),(R Z4027 u90 90)⟩,⟨Z787,(R u101 Z1939 101),Z3508,(R Z4132 u106 106)⟩,⟨(R Z1019 u116 116),(R (R Z2325 u105 105) u125 125),Z3764,(R Z1019 u116 116)⟩⟩,⟨⟨Z287,(R Z1366 u28 28),(R u50 Z2754 50),Z3963⟩,⟨(R Z570 u28 28),(R u37 (R u1 Z1677 1) 37),(R u30 Z3174 30),(R Z4048 u126 126)⟩,⟨(R u1 Z827 1),Z2035,Z3577,(R Z4160 u126 126)⟩,⟨Z1108,(R Z2406 u63 63),Z3824,Z1108⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R u71 Z1167 71),(R (R Z2482 u108 108) u128 128),Z3878⟩,⟨(R u71 Z368 71),(R u30 Z1504 30),Z2837,(R Z3990 u106 106)⟩,⟨(R Z701 u94 94),Z1818,Z3337,Z4074⟩,⟨Z921,(R Z2140 u58 58),Z3661,Z921⟩⟩,⟨⟨(R u7 (R u1 Z100 1) 7),Z1212,Z2594,Z3924⟩,⟨Z455,Z1565,Z2882,(R Z4015 u126 126)⟩,⟨(R u71 Z748 71),(R u101 Z1901 101),Z3427,Z4107⟩,⟨Z973,Z2227,Z3722,Z973⟩⟩,⟨⟨Z178,(R u57 Z1248 57),Z2657,Z3947⟩,⟨Z512,Z1598,(R u57 Z2926 57),(R (R Z4033 u63 63) u90 90)⟩,⟨Z795,(R u37 (R u7 Z1971 7) 37),Z3515,(R (R Z4138 u106 106) u126 126)⟩,⟨Z1051,Z2335,Z3780,Z1051⟩⟩,⟨⟨(R u7 (R Z317 u5 5) 7),(R (R Z1393 u89 89) u123 123),(R u50 Z2765 50),Z3968⟩,⟨(R u92 Z578 92),Z1712,(R (R (R Z3259 u123 123) u125 125) u128 128),Z4053⟩,⟨(R (R Z859 u89 89) u113 113),Z2051,Z3610,(R (R Z4167 u63 63) u126 126)⟩,⟨Z1118,Z2415,Z3828,Z1118⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z1128 u94 94),Z2427,Z3837⟩,⟨(R u71 Z331 71),(R u124 (R u92 Z1439 92) 124),Z2783,Z3976⟩,⟨Z628,(R (R Z1762 u106 106) u114 114),Z3280,Z4061⟩,⟨(R u50 Z877 50),Z2056,Z3618,(R u50 Z877 50)⟩⟩,⟨⟨(R u65 Z64 65),(R u71 Z1175 71),(R u57 (R u50 Z2490 50) 57),Z3900⟩,⟨Z410,(R u30 Z1513 30),Z2853,(R Z3997 u126 126)⟩,⟨(R u7 Z713 7),Z1843,Z3359,(R Z4086 u106 106)⟩,⟨Z940,Z2191,Z3696,Z940⟩⟩,⟨⟨(R u71 (R u65 Z127 65) 71),Z1221,Z2618,(R Z3935 u126 126)⟩,⟨Z467,Z1582,(R (R Z2907 u116 116) u128 128),(R Z4020 u90 90)⟩,⟨Z768,(R u37 Z1913 37),Z3436,(R Z4114 u106 106)⟩,⟨(R Z995 u28 28),Z2236,Z3757,(R Z995 u28 28)⟩⟩,⟨⟨Z184,Z1341,(R u37 Z2703 37),Z3953⟩,⟨Z538,(R u30 Z1609 30),(R u57 Z3014 57),Z4039⟩,⟨Z800,(R u101 (R u71 Z1999 71) 101),Z3564,(R Z4145 u126 126)⟩,⟨(R Z1072 u69 69),Z2359,Z3789,(R Z1072 u69 69)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R u7 Z1143 7),Z2437,Z3866⟩,⟨(R u7 Z340 7),(R (R Z1494 u89 89) u94 94),Z2806,(R Z3981 u90 90)⟩,⟨Z652,Z1787,Z3321,Z4066⟩,⟨(R u50 Z884 50),(R u57 Z2070 57),Z3645,(R u50 Z884 50)⟩⟩,⟨⟨(R u65 Z68 65),Z1191,(R u50 Z2557 50),Z3906⟩,⟨(R (R Z436 u89 89) u105 105),(R u30 Z1518 30),Z2858,Z4002⟩,⟨(R u71 Z733 71),(R Z1866 u108 108),Z3385,(R Z4099 u126 126)⟩,⟨Z958,Z2214,Z3712,Z958⟩⟩,⟨⟨Z158,Z1226,(R (R Z2643 u113 113) u116 116),Z3939⟩,⟨(R (R Z492 u90 90) u106 106),Z1589,(R u57 Z2919 57),(R Z4024 u90 90)⟩,⟨Z778,(R u101 Z1936 101),Z3477,(R Z4128 u126 126)⟩,⟨(R u92 Z1004 92),(R u101 Z2304 101),Z3761,(R u92 Z1004 92)⟩⟩,⟨⟨Z188,(R Z1363 u28 28),(R u101 Z2742 101),(R Z3959 u63 63)⟩,⟨Z546,(R (R Z1656 u94 94) u128 128),(R u57 Z3112 57),Z4043⟩,⟨Z811,Z2028,Z3570,(R Z4151 u126 126)⟩,⟨Z1103,Z2382,Z3811,Z1103⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R u71 Z1161 71),Z2460,Z3875⟩,⟨(R u71 Z364 71),(R (R (R Z1498 u89 89) u94 94) u125 125),(R Z2832 u63 63),Z3986⟩,⟨Z683,Z1813,Z3328,(R Z4070 u106 106)⟩,⟨(R (R Z914 u90 90) u114 114),Z2132,Z3654,(R (R Z914 u90 90) u114 114)⟩⟩,⟨⟨Z87,Z1206,(R (R u50 Z2565 50) u58 58),Z3915⟩,⟨Z450,Z1558,Z2875,Z4010⟩,⟨(R u71 Z742 71),(R u37 (R Z1888 u5 5) 37),Z3399,Z4103⟩,⟨Z968,(R (R Z2222 u105 105) u123 123),Z3718,Z968⟩⟩,⟨⟨Z162,(R u57 Z1239 57),(R u50 Z2650 50),Z3943⟩,⟨Z499,Z1594,(R u57 Z2923 57),(R Z4029 u90 90)⟩,⟨Z788,(R u101 Z1940 101),Z3509,(R Z4133 u106 106)⟩,⟨Z1023,Z2329,Z3775,Z1023⟩⟩,⟨⟨Z288,(R u92 Z1372 92),Z2755,Z3964⟩,⟨(R Z571 u28 28),(R u37 (R u1 Z1678 1) 37),(R Z3179 u58 58),(R Z4049 u63 63)⟩,⟨Z833,Z2048,Z3578,(R Z4161 u63 63)⟩,⟨Z1109,(R Z2408 u63 63),Z3825,Z1109⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R u71 Z1169 71),(R (R Z2484 u108 108) u128 128),Z3879⟩,⟨(R u71 Z369 71),(R u30 Z1505 30),Z2839,Z3991⟩,⟨(R Z702 u94 94),Z1822,Z3339,Z4075⟩,⟨Z922,(R Z2141 u58 58),Z3663,Z922⟩⟩,⟨⟨(R u7 (R u1 Z101 1) 7),Z1215,Z2601,Z3925⟩,⟨Z456,(R Z1577 u63 63),Z2883,(R Z4016 u63 63)⟩,⟨(R u71 Z749 71),(R u101 (R Z1904 u69 69) 101),Z3430,Z4109⟩,⟨Z980,Z2228,Z3724,Z980⟩⟩,⟨⟨Z179,(R u57 Z1250 57),(R u50 Z2659 50),Z3948⟩,⟨Z515,Z1600,(R u57 Z2927 57),Z4034⟩,⟨Z796,(R u37 (R u7 Z1973 7) 37),Z3519,(R (R Z4139 u63 63) u106 106)⟩,⟨Z1054,Z2341,Z3782,Z1054⟩⟩,⟨⟨(R u71 Z320 71),(R u124 (R u92 Z1427 92) 124),(R u50 Z2766 50),(R Z3971 u106 106)⟩,⟨(R u92 Z580 92),(R u50 Z1726 50),(R (R (R Z3260 u123 123) u125 125) u128 128),(R Z4056 u106 106)⟩,⟨Z864,Z2052,Z3613,Z864⟩,⟨Z1121,Z2418,Z3829,Z1121⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R u7 Z1135 7),Z2430,Z3841⟩,⟨(R u71 (R Z333 u69 69) 71),(R u124 (R u92 Z1440 92) 124),Z2795,(R Z3978 u126 126)⟩,⟨Z631,(R (R Z1763 u106 106) u114 114),Z3284,(R Z4063 u126 126)⟩,⟨(R u50 Z879 50),Z2057,Z3619,(R u50 Z879 50)⟩⟩,⟨⟨(R u65 Z65 65),Z1177,(R u57 (R u50 Z2493 50) 57),Z3901⟩,⟨(R u65 Z415 65),(R u30 Z1515 30),Z2855,(R Z3998 u63 63)⟩,⟨(R u7 Z714 7),Z1844,Z3372,Z4088⟩,⟨Z947,Z2193,Z3707,Z947⟩⟩,⟨⟨Z141,Z1222,Z2639,(R Z3936 u126 126)⟩,⟨Z477,Z1583,(R Z2909 u128 128),(R Z4021 u90 90)⟩,⟨Z771,(R u101 Z1932 101),Z3437,Z4116⟩,⟨(R Z996 u28 28),Z2238,Z3758,(R Z996 u28 28)⟩⟩,⟨⟨Z185,Z1359,Z2722,Z3955⟩,⟨Z540,(R u30 Z1610 30),(R u57 Z3015 57),Z4040⟩,⟨Z802,(R u101 (R u71 Z2000 71) 101),Z3566,(R Z4146 u63 63)⟩,⟨(R Z1075 u69 69),Z2370,Z3791,(R Z1075 u69 69)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R u7 Z1146 7),Z2439,Z3868⟩,⟨(R u7 Z341 7),(R (R (R Z1495 u89 89) u94 94) u125 125),Z2807,Z3982⟩,⟨Z679,Z1788,Z3322,Z4067⟩,⟨Z885,(R u57 Z2074 57),Z3651,Z885⟩⟩,⟨⟨(R u65 Z69 65),Z1195,(R u50 Z2560 50),Z3908⟩,⟨Z440,(R u30 Z1519 30),Z2859,Z4005⟩,⟨(R u71 Z736 71),(R (R Z1868 u108 108) u116 116),Z3386,(R Z4100 u126 126)⟩,⟨Z964,(R (R (R Z2217 u105 105) u108 108) u123 123),Z3713,Z964⟩⟩,⟨⟨Z159,Z1227,(R (R (R Z2644 u113 113) u116 116) u123 123),Z3940⟩,⟨Z493,Z1590,(R u57 Z2920 57),(R (R Z4025 u90 90) u106 106)⟩,⟨Z782,(R u101 Z1937 101),Z3495,(R Z4129 u126 126)⟩,⟨(R u92 Z1010 92),(R u101 Z2311 101),Z3762,(R u92 Z1010 92)⟩⟩,⟨⟨(R Z272 u5 5),(R Z1364 u28 28),(R (R Z2748 u113 113) u125 125),Z3960⟩,⟨Z548,(R u37 (R u1 Z1666 1) 37),(R u30 Z3167 30),Z4045⟩,⟨(R u1 Z814 1),Z2030,Z3572,(R Z4152 u63 63)⟩,⟨Z1105,Z2383,Z3820,Z1105⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),(R u71 Z1163 71),Z2461,Z3876⟩,⟨(R u71 Z365 71),(R (R Z1499 u89 89) u125 125),Z2833,Z3987⟩,⟨Z685,Z1814,Z3333,Z4071⟩,⟨Z917,Z2135,Z3656,Z917⟩⟩,⟨⟨(R u7 (R u1 Z89 1) 7),Z1209,(R (R u50 Z2566 50) u58 58),Z3916⟩,⟨Z453,Z1559,Z2880,Z4012⟩,⟨(R u71 Z745 71),(R u101 Z1891 101),Z3401,(R Z4105 u106 106)⟩,⟨Z969,Z2224,Z3719,Z969⟩⟩,⟨⟨Z163,(R u57 Z1244 57),(R u50 Z2651 50),Z3944⟩,⟨Z503,Z1595,(R u57 Z2924 57),(R Z4030 u90 90)⟩,⟨Z791,Z1957,Z3510,(R Z4135 u106 106)⟩,⟨(R Z1044 u5 5),Z2330,Z3776,(R Z1044 u5 5)⟩⟩,⟨⟨Z290,(R u92 Z1373 92),(R u50 Z2758 50),Z3965⟩,⟨(R Z572 u28 28),(R u101 (R u65 Z1692 65) 101),Z3257,Z4050⟩,⟨(R u65 Z840 65),Z2049,Z3579,(R Z4163 u126 126)⟩,⟨Z1112,Z2411,Z3826,Z1112⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R u71 Z1171 71),(R Z2485 u128 128),Z3881⟩,⟨(R u71 Z370 71),(R u30 Z1507 30),Z2841,Z3992⟩,⟨(R Z703 u94 94),Z1834,Z3351,(R Z4077 u126 126)⟩,⟨Z926,(R Z2143 u58 58),Z3665,Z926⟩⟩,⟨⟨(R u71 (R u65 Z115 65) 71),Z1217,Z2612,Z3926⟩,⟨Z459,(R Z1579 u63 63),Z2884,(R Z4017 u90 90)⟩,⟨(R u71 Z751 71),Z1905,Z3432,Z4110⟩,⟨(R Z992 u28 28),Z2230,Z3752,(R Z992 u28 28)⟩⟩,⟨⟨Z180,(R u57 Z1251 57),(R u50 Z2660 50),Z3949⟩,⟨Z519,Z1604,(R u57 Z2928 57),Z4035⟩,⟨Z797,(R u37 (R u7 Z1974 7) 37),Z3521,Z4140⟩,⟨Z1056,Z2342,Z3783,Z1056⟩⟩,⟨⟨(R u71 Z321 71),(R u124 (R u92 Z1429 92) 124),(R u50 Z2770 50),Z3972⟩,⟨(R u92 Z586 92),(R u50 Z1729 50),(R (R Z3263 u123 123) u125 125),Z4057⟩,⟨(R u50 Z868 50),Z2053,Z3614,(R u50 Z868 50)⟩,⟨(R Z1123 u94 94),Z2420,Z3830,(R Z1123 u94 94)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R u7 Z1137 7),Z2432,Z3854⟩,⟨Z334,(R u92 (R Z1441 u90 90) 92),(R (R Z2800 u114 114) u126 126),(R Z3979 u63 63)⟩,⟨Z635,Z1765,Z3318,(R Z4064 u63 63)⟩,⟨(R u50 Z880 50),Z2059,Z3620,(R u50 Z880 50)⟩⟩,⟨⟨(R u65 Z66 65),Z1182,(R u57 (R u50 Z2497 50) 57),(R Z3903 u90 90)⟩,⟨(R u65 Z418 65),(R u30 Z1516 30),Z2856,(R Z3999 u90 90)⟩,⟨(R u7 Z722 7),Z1851,Z3382,Z4090⟩,⟨Z950,Z2194,Z3708,Z950⟩⟩,⟨⟨Z155,Z1223,(R (R (R Z2641 u113 113) u116 116) u123 123),(R Z3937 u63 63)⟩,⟨(R (R Z489 u90 90) u106 106),Z1586,(R (R Z2910 u116 116) u128 128),(R Z4022 u90 90)⟩,⟨Z776,(R u101 Z1933 101),Z3439,Z4118⟩,⟨(R u92 Z998 92),Z2241,Z3759,(R u92 Z998 92)⟩⟩,⟨⟨Z186,Z1360,(R u101 Z2729 101),Z3956⟩,⟨Z541,(R Z1631 u28 28),(R u57 Z3110 57),(R Z4041 u106 106)⟩,⟨Z804,Z2011,Z3568,Z4148⟩,⟨Z1076,(R (R Z2376 u106 106) u126 126),Z3792,Z1076⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R u7 Z1148 7),Z2456,Z3873⟩,⟨Z360,(R (R (R Z1496 u89 89) u94 94) u125 125),Z2810,Z3983⟩,⟨Z680,Z1791,Z3325,Z4068⟩,⟨Z891,(R u57 Z2080 57),Z3652,Z891⟩⟩,⟨⟨(R u65 Z70 65),Z1200,(R (R u50 Z2562 50) u58 58),Z3909⟩,⟨Z443,(R u30 Z1521 30),Z2865,(R Z4008 u106 106)⟩,⟨(R u71 Z739 71),(R (R Z1869 u108 108) u116 116),Z3388,(R Z4101 u63 63)⟩,⟨Z966,(R (R (R Z2219 u105 105) u108 108) u123 123),Z3715,Z966⟩⟩,⟨⟨Z160,Z1228,(R (R Z2646 u113 113) u123 123),Z3941⟩,⟨Z496,Z1591,(R u57 Z2921 57),(R Z4026 u90 90)⟩,⟨Z785,(R u101 Z1938 101),Z3505,(R Z4131 u63 63)⟩,⟨(R u92 Z1013 92),(R u101 Z2317 101),Z3763,(R u92 Z1013 92)⟩⟩,⟨⟨Z285,(R Z1365 u28 28),Z2753,(R Z3962 u90 90)⟩,⟨(R Z569 u28 28),(R u37 (R u1 Z1672 1) 37),(R u30 Z3168 30),Z4046⟩,⟨(R u1 Z823 1),Z2031,Z3574,Z4158⟩,⟨Z1106,Z2389,Z3823,Z1106⟩⟩⟩,⟨⟨⟨Z35,(R u71 Z1165 71),Z2463,Z3877⟩,⟨(R u71 Z366 71),(R u30 Z1501 30),Z2834,Z3988⟩,⟨(R Z699 u94 94),Z1817,Z3335,Z4072⟩,⟨Z919,(R Z2138 u58 58),Z3658,Z919⟩⟩,⟨⟨(R u7 (R u1 Z99 1) 7),Z1210,(R (R u50 Z2567 50) u58 58),(R Z3922 u106 106)⟩,⟨Z454,Z1564,Z2881,Z4013⟩,⟨(R u71 Z746 71),(R u101 Z1892 101),Z3420,Z4106⟩,⟨Z970,Z2225,Z3721,Z970⟩⟩,⟨⟨Z164,(R u57 Z1245 57),Z2654,Z3945⟩,⟨Z509,Z1597,(R u57 Z2925 57),(R (R Z4032 u90 90) u126 126)⟩,⟨Z794,(R u37 (R u7 Z1962 7) 37),Z3512,(R Z4136 u106 106)⟩,⟨(R Z1047 u5 5),Z2332,Z3778,(R Z1047 u5 5)⟩⟩,⟨⟨Z293,(R u92 Z1375 92),(R u50 Z2764 50),Z3966⟩,⟨(R u92 Z575 92),(R u101 (R u65 Z1698 65) 101),(R (R (R Z3258 u123 123) u125 125) u128 128),Z4052⟩,⟨(R u65 Z849 65),Z2050,Z3601,(R Z4164 u63 63)⟩,⟨Z1115,Z2414,Z3827,Z1115⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R u71 Z1172 71),(R (R Z2486 u108 108) u128 128),Z3895⟩,⟨Z386,(R u30 Z1511 30),Z2843,Z3994⟩,⟨(R Z704 u94 94),Z1839,Z3352,(R Z4078 u63 63)⟩,⟨Z932,Z2170,Z3668,Z932⟩⟩,⟨⟨(R u71 (R u65 Z125 65) 71),Z1219,Z2615,Z3930⟩,⟨Z460,Z1580,Z2885,(R Z4018 u90 90)⟩,⟨Z758,(R u37 Z1910 37),Z3433,(R Z4112 u126 126)⟩,⟨Z993,Z2232,Z3754,Z993⟩⟩,⟨⟨Z182,(R u30 Z1305 30),(R u50 Z2663 50),(R Z3951 u106 106)⟩,⟨Z523,Z1606,(R (R u57 Z2929 57) u58 58),Z4037⟩,⟨Z798,(R u101 (R u71 Z1988 71) 101),Z3550,Z4142⟩,⟨Z1058,Z2346,Z3784,Z1058⟩⟩,⟨⟨(R u71 Z327 71),(R u124 (R u92 Z1430 92) 124),(R u50 Z2771 50),Z3973⟩,⟨(R Z594 u108 108),(R u50 Z1732 50),Z3278,Z4058⟩,⟨(R u50 Z873 50),Z2054,Z3615,(R u50 Z873 50)⟩,⟨(R Z1126 u94 94),Z2421,Z3833,(R Z1126 u94 94)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
