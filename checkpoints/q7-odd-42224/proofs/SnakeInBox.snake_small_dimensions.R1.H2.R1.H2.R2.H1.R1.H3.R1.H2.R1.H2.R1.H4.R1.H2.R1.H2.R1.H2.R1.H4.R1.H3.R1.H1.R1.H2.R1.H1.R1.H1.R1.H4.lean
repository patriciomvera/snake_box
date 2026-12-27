import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1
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
private def s2368967 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 13087752250) (lf 155653) (lf 155653)) (lf 32438747504683) (lf 1744981) (lf 140203773386943)) (node (node (lf 3288604689) (lf 138553498501216) (lf 3288604689) (lf 3288604689)) (lf 16443154597) (lf 68725718491165) (lf 3277119)) (node (lf 118209782145171) (lf 69823216705591) (lf 15369789603) (lf 3441023)) (node (lf 53330676293661) (lf 936859236700815496) (lf 2023669) (lf 138548935098396))) (node (node (node (lf 10000343173) (lf 123158187999296) (lf 10000343173) (lf 10000343173)) (lf 15906218149) (lf 1540282755446358086) (lf 3227907)) (node (lf 10403094675) (lf 450613) (lf 8265136760400524181660) (lf 3342667)) (node (lf 972861642219094152) (lf 140200551866543) (lf 1108012517094375590) (lf 12886007872)) (node (lf 1335331) (lf 1925339) (lf 16980549861) (lf 1884328))) (node (node (node (lf 1122313) (lf 16913031292) (lf 1122313) (lf 1122313)) (lf 4362477615) (lf 123709622509721) (lf 3326223)) (node (lf 86321931657363) (lf 12953542837) (lf 140202833862815) (lf 3293535)) (node (lf 18143888236557) (lf 581699) (lf 8389500973) (lf 11275534360)) (node (lf 125906229436579) (lf 15906611405) (lf 8523833451) (lf 138550008840236))) (node (node (node (lf 9887797121270329483268) (lf 1867983) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 12282405043) (lf 14832853147) (lf 3326247)) (node (lf 6641530511650192507012) (lf 12148121757) (lf 123710025113761) (lf 3391859)) (node (lf 6375858207) (lf 7822338331541218279556) (lf 140203773485287) (lf 138548666662936)) (node (lf 127004935774371) (lf 114912724066449) (lf 208915598884956) (lf 139650057355316)))) (node (node (node (node (lf 1204357) (lf 123157785346106) (lf 1204357) (lf 1204357)) (lf 102816082649251) (lf 12544200348022960848916) (lf 9445881521099197104318)) (node (node (lf 10805715081) (lf 17047519358) (lf 10805715081) (lf 10805715081)) (lf 4228309043) (lf 139103053766869) (lf 3506497)) (node (lf 7896026205551422750854) (lf 69823216672799) (lf 8634112179769926238370) (lf 10201653272)) (node (lf 123705863954585) (lf 647245) (lf 2007219) (lf 12215189558))) (node (node (node (lf 13221601413) (lf 139650862661696) (lf 13221601413) (lf 13221601413)) (lf 11879702699) (lf 122610110881943) (lf 3350935)) (node (lf 12013723795) (lf 4362510361) (lf 9298167940976408625308) (lf 3424597)) (node (lf 32437539397651) (lf 7084410014100092207262) (lf 7449960491) (lf 1695879)) (node (lf 11476967587) (lf 6241787981) (lf 16443547829) (lf 100067101294636))) (node (node (node (lf 92919001325701) (lf 14228717652) (lf 92919001325701) (lf 92919001325701)) (lf 106114751783085) (lf 119311307448473) (lf 3326231)) (node (lf 117108525670547) (lf 12550840493) (lf 8265145767599913156766) (lf 3408225)) (node (lf 10478164982626875768844) (lf 1728707) (lf 139104127639725) (lf 102264782405656)) (node (lf 99517145063557) (lf 778319) (lf 17114833147) (lf 105565196386356))) (node (node (node (lf 647185) (lf 17047347326) (lf 647185) (lf 647185)) (lf 12550856883) (lf 9224371956933029675162) (lf 3375413)) (node (lf 7822230220957885309060) (lf 864793395117523100) (lf 123709890896033) (lf 3187075)) (node (lf 14966595743) (lf 1468216364241534982) (lf 1144045712696787118) (lf 98966515908636)) (node (lf 127005875298467) (lf 1008921229322190992) (lf 16980599021) (lf 13087719478)))) (node (node (node (node (lf 1335431) (lf 139650460008506) (lf 1335431) (lf 1335431)) (lf 1053944578930204834) (lf 121510599237781) (lf 141304359002305)) (node (lf 14027071633) (lf 105015642742935) (lf 123709890928797) (lf 3195205)) (node (lf 84122774184073) (lf 106115691372719) (lf 1062975421309026468) (lf 11543085063)) (node (lf 123705863938201) (lf 1695949) (lf 2023603) (lf 1597608))) (node (node (node (lf 73735) (lf 14362001475) (lf 73735) (lf 73735)) (lf 11745452199) (lf 9076798002144061571222) (lf 3178761)) (node (lf 46731190509587) (lf 1405158271735988248) (lf 53332690001951) (lf 3408215)) (node (lf 10404369013426501148690) (lf 1441187619047604256) (lf 16846266603) (lf 15033491552)) (node (lf 8338730055520019054755) (lf 100344827939109294114897932) (lf 17114783927) (lf 13423181868))) (node (node (node (lf 110511187435657) (lf 1884360) (lf 110511187435657) (lf 110511187435657)) (lf 106114751766673) (lf 1794139) (lf 3244315)) (node (lf 117108525703317) (lf 16980074669) (lf 1585320401457348688) (lf 3342691)) (node (lf 14832345229) (lf 1459208065340948484) (lf 139104127393965) (lf 13423018008)) (node (lf 125906229436549) (lf 1827023) (lf 17114816731) (lf 12080242740))) (node (node (node (lf 1302673) (lf 15436775508) (lf 1302673) (lf 1302673)) (lf 12550824083) (lf 68725718605909) (lf 3359031)) (node (lf 84023517546408279781031942) (lf 1135009372759752860) (lf 9445746397716005191840) (lf 3416479)) (node (lf 12819095703) (lf 8486466157489704943750) (lf 7449747505) (lf 13087506460)) (node (lf 92919941079177) (lf 5704933395) (lf 9445872513900345131228) (lf 116560447045686)))) (node (node (node (node (lf 873787397950718084) (lf 12885549120) (lf 873787397950718084) (lf 873787397950718084)) (lf 11879686315) (lf 9002984002601856041108) (lf 141304291885248)) (node (lf 1543675923) (lf 1107989974220161190) (lf 139103053717709) (lf 3260743)) (node (lf 119307280507017) (lf 140200686117023) (lf 131407143297191) (lf 12214255623)) (node (lf 123708011454617) (lf 1794255) (lf 1859795) (lf 14228455508))) (node (node (node (lf 1122439) (lf 1867843) (lf 1122439) (lf 1122439)) (lf 16040583343) (lf 123709622509781) (lf 3211535)) (node (lf 46732801155093) (lf 11585104751532957909018) (lf 123710025195735) (lf 3490139)) (node (lf 981886983952629915) (lf 17248559281) (lf 16040943787) (lf 1884295)) (node (lf 1315075282931302404) (lf 14027432077) (lf 8523849851) (lf 117659287601196))) (node (node (node (lf 7379454313395251101828) (lf 14362992726) (lf 7379454313395251101828) (lf 7379454313395251101828)) (lf 1466419) (lf 104576584825608357357961242) (lf 3211553)) (node (lf 99516339626117) (lf 16980123829) (lf 123710025212121) (lf 3408241)) (node (lf 2080595991) (lf 117111478853765) (lf 1135037413527748780) (lf 117657945423896)) (node (lf 1368103) (lf 53331750395921) (lf 9372081034554964132026) (lf 123157382692916))) (node (node (node (lf 1433759) (lf 15436791894) (lf 1433759) (lf 1433759)) (lf 3557072917) (lf 53332555702301) (lf 3309881)) (node (lf 100615985504407) (lf 69823350956079) (lf 1859683) (lf 3539325)) (node (lf 1318945) (lf 119310502125705) (lf 1007667) (lf 117658213859356)) (node (lf 96768366002340) (lf 14698602707) (lf 1720444884832075838) (lf 15436529718))))) (node (node (node (node (node (lf 286739) (lf 13423296570) (lf 286739) (lf 286739)) (lf 32438613270563) (lf 1531274456545771588) (lf 9445881521099734106334)) (node (node (lf 5436088337) (lf 139653010145376) (lf 5436088337) (lf 5436088337)) (lf 16443154581) (lf 123709890978005) (lf 3350935)) (node (lf 118209782210711) (lf 69823216705583) (lf 15772475619) (lf 3506559)) (node (lf 87045020344130017658339344) (lf 972888033719779464) (lf 2056437) (lf 139648446742556))) (node (node (node (lf 11074084997) (lf 15302393920) (lf 11074084997) (lf 11074084997)) (lf 7449485359) (lf 1540282755446358038) (lf 3252619)) (node (lf 12013707411) (lf 4362526745) (lf 9298167940976811344028) (lf 3490125)) (node (lf 972865490711134344) (lf 140200551866527) (lf 1108016365720617126) (lf 1597575)) (node (lf 2885984291) (lf 1053962173398220994) (lf 16980549845) (lf 16912810108))) (node (node (node (lf 1188959098322862084) (lf 17047249022) (lf 1188959098322862084) (lf 1188959098322862084)) (lf 4362477613) (lf 119311441666201) (lf 3211543)) (node (lf 99516071190675) (lf 12953542829) (lf 140202699612375) (lf 3318163)) (node (lf 51129505521691) (lf 680003) (lf 68726792233005) (lf 94568200896536)) (node (lf 99517413531813) (lf 14832738445) (lf 8523833435) (lf 139649520484396))) (node (node (node (lf 95117487743109) (lf 1884239) (lf 95117487743109) (lf 95117487743109)) (lf 12550840499) (lf 14967070931) (lf 3195179)) (node (lf 7822122132367603810436) (lf 16980025517) (lf 123709890961617) (lf 3506547)) (node (lf 10805829787) (lf 8412634141899923931268) (lf 131407411994799) (lf 139648178307096)) (node (lf 100617059377319) (lf 123709085524113) (lf 1711436586065690716) (lf 102266795671606)))) (node (node (node (node (lf 1335429) (lf 15302344762) (lf 1335429) (lf 1335429)) (lf 837765199746654370) (lf 1531274456545656852) (lf 9445881518900173848766)) (node (node (lf 11879456905) (lf 16913318012) (lf 11879456905) (lf 11879456905)) (lf 4228309015) (lf 121510733455517) (lf 3522881)) (node (lf 1253401) (lf 96111964126363120197550110) (lf 130307497435301) (lf 10470088732)) (node (lf 123708011454623) (lf 745551) (lf 2056439) (lf 12483625018))) (node (node (node (lf 11074183301) (lf 1638595) (lf 11074183301) (lf 11074183301)) (lf 11879702695) (lf 119311441649815) (lf 3449251)) (node (lf 14161207443) (lf 532533) (lf 1826911) (lf 3490133)) (node (lf 50029725442067) (lf 9371810785588751483038) (lf 109412288176133265261609002) (lf 14228185172)) (node (lf 12013838499) (lf 5436448781) (lf 16443416757) (lf 102266124582956))) (node (node (node (lf 110511187370117) (lf 14362935382) (lf 110511187370117) (lf 110511187370117)) (lf 106114751783081) (lf 123709622395033) (lf 3408153)) (node (lf 117110136283283) (lf 12550840477) (lf 9371954918371161129118) (lf 3440993)) (node (lf 10805813397) (lf 1859779) (lf 139104127590605) (lf 105563317338136)) (node (lf 125906229469349) (lf 909391) (lf 16980599019) (lf 12080144436))) (node (node (node (lf 647199) (lf 117661971955796) (lf 647199) (lf 647199)) (lf 12282388643) (lf 1810525) (lf 3424565)) (node (lf 1237015) (lf 1135012671697354924) (lf 141302345474209) (lf 3219847)) (node (lf 10671579287) (lf 127008023060679) (lf 909421) (lf 100066027552796)) (node (lf 127005875364007) (lf 1728595) (lf 17249050861) (lf 13423263798)))) (node (node (node (node (lf 1335443) (lf 12885450816) (lf 1335443) (lf 1335443)) (lf 1417261) (lf 9003002018649834406084) (lf 141304358772929)) (node (lf 14027202705) (lf 135802505322663) (lf 139103322218701) (lf 3162439)) (node (lf 119307280507029) (lf 106115691372703) (lf 1099004218327990436) (lf 11543830572)) (node (lf 123708011454621) (lf 1679555) (lf 2056419) (lf 1638568))) (node (node (node (lf 188423) (lf 14362894422) (lf 188423) (lf 188423)) (lf 12819226795) (lf 9076770979996205891734) (lf 3227913)) (node (lf 46732801122323) (lf 1531963) (lf 69825498701855) (lf 3424599)) (node (lf 87421711769747) (lf 12953575601) (lf 15906726059) (lf 1867783)) (node (lf 1351717) (lf 14027432133) (lf 16577781975) (lf 11543371820))) (node (node (node (lf 110512261177481) (lf 16913072252) (lf 110512261177481) (lf 110512261177481)) (lf 106114751733905) (lf 6376104027) (lf 3326235)) (node (lf 99516071190661) (lf 16980074653) (lf 1585320401457348640) (lf 3359083)) (node (lf 8117288054694580748428) (lf 117111747322053) (lf 1135037413930598572) (lf 10201194520)) (node (lf 6641602578041397330052) (lf 1958095) (lf 17114816699) (lf 13893009460))) (node (node (node (lf 1433745) (lf 138552693194836) (lf 1433745) (lf 1433745)) (lf 6863008549520194945170) (lf 53332555767885) (lf 3424567)) (node (lf 87421443301523) (lf 1564735) (lf 9445746397716005126304) (lf 3441021)) (node (lf 14966579351) (lf 114912455614661) (lf 893009) (lf 13423050780)) (node (lf 97318121824393) (lf 14430150867) (lf 2089087) (lf 117659958689846)))) (node (node (node (node (lf 1089541) (lf 13893107776) (lf 1089541) (lf 1089541)) (lf 11879686309) (lf 9003002017000365523092) (lf 141304157438144)) (node (lf 1812127763) (lf 1107989974220161174) (lf 121510330736797) (lf 3342663)) (node (lf 88520954912905) (lf 105015911309487) (lf 1108016365720846534) (lf 12214919222)) (node (lf 123708011454609) (lf 1925327) (lf 1859763) (lf 14362673238))) (node (node (node (lf 1237127) (lf 1867971) (lf 1237127) (lf 1237127)) (lf 8781505959783715651750) (lf 119311441764553) (lf 3244303)) (node (lf 46731190509573) (lf 11585104749883086422042) (lf 140202833862875) (lf 3211615)) (node (lf 981886983818403986) (lf 17248559265) (lf 9224444023324234498218) (lf 16912539772)) (node (lf 95119098552483) (lf 14832738501) (lf 8389615723) (lf 123156845821996))) (node (node (node (lf 24740957921293) (lf 15033172047) (lf 24740957921293) (lf 24740957921293)) (lf 3959857203) (lf 14967087323) (lf 3326241)) (node (lf 117108525670533) (lf 12953428125) (lf 123710025212113) (lf 3457393)) (node (lf 6375596059) (lf 125907571875973) (lf 1957999) (lf 123155503644696)) (node (lf 1324083581831888902) (lf 5436448785) (lf 2072701) (lf 15302295604))) (node (node (node (lf 927837191354318982) (lf 138552827412566) (lf 927837191354318982) (lf 927837191354318982)) (lf 1387137825643986964) (lf 68725987057693) (lf 3326265)) (node (lf 118208171548823) (lf 69823350956063) (lf 1594332548849745954) (lf 3359103)) (node (lf 18144022470681) (lf 114912455598217) (lf 811091) (lf 123155772080156)) (node (lf 92919873962120) (lf 14430134419) (lf 1720444884831944766) (lf 138550679928886))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 13893058618) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 58827831877675) (lf 1531274456545771540) (lf 9445881521099734106302)) (node (node (lf 9731940489) (lf 1884388) (lf 9731940489) (lf 9731940489)) (lf 1098977826827436180) (lf 139103322218715) (lf 3375425)) (node (lf 6715326495144419672198) (lf 69823216705567) (lf 15504007331) (lf 3539327)) (node (lf 88521357631641) (lf 972891882211819656) (lf 2007267) (lf 11544100908))) (node (node (node (lf 13221568645) (lf 15436611648) (lf 13221568645) (lf 13221568645)) (lf 7449468971) (lf 1540278906820018198) (lf 3293443)) (node (lf 14161191059) (lf 532535) (lf 9298167940976811278492) (lf 3375445)) (node (lf 972865490711117960) (lf 140200551833775) (lf 7315742763) (lf 1638535)) (node (lf 2886000675) (lf 1679437) (lf 16980549813) (lf 17047027838))) (node (node (node (lf 84122371432581) (lf 1638479) (lf 84122371432581) (lf 84122371432581)) (lf 3288702993) (lf 123709622493385) (lf 3227927)) (node (lf 117108257235091) (lf 12953542813) (lf 140202699612319) (lf 3342687)) (node (lf 10478164982626875818004) (lf 1614019) (lf 139104127639781) (lf 98966247473176)) (node (lf 95119098552453) (lf 663631) (lf 8523833403) (lf 100067638165556))) (node (node (node (lf 95118293082253) (lf 1884367) (lf 95118293082253) (lf 95118293082253)) (lf 12148170915) (lf 16846151899) (lf 3244331)) (node (lf 7822230220957885309074) (lf 16980025501) (lf 141302345474265) (lf 3252619)) (node (lf 10805829783) (lf 8412670172895966150788) (lf 140203773452463) (lf 11275567132)) (node (lf 127005338443943) (lf 1008921229322191048) (lf 208915598770268) (lf 105565330604086)))) (node (node (node (node (lf 1597573) (lf 15436562490) (lf 1597573) (lf 1597573)) (lf 1053937981860438178) (lf 119311307530437) (lf 9408965512754617893054)) (node (node (lf 14026940553) (lf 17047535742) (lf 14026940553) (lf 14026940553)) (lf 11437260579116744491030) (lf 123709890928845) (lf 3547567)) (node (lf 10330320810210796666888) (lf 106115691405495) (lf 1099008066820260036) (lf 1376263)) (node (lf 88521223381137) (lf 876623) (lf 2023651) (lf 12886278208))) (node (node (node (lf 13221666949) (lf 1597519) (lf 13221666949) (lf 13221666949)) (lf 12819243183) (lf 9076798002144061571270) (lf 3514795)) (node (lf 7748434236364146507923) (lf 434201) (lf 69825498701915) (lf 3539285)) (node (lf 50031738724379) (lf 1581121) (lf 16040960235) (lf 14362402902)) (node (lf 11476983971) (lf 5167947789) (lf 17114783975) (lf 105564659515436))) (node (node (node (lf 110512261111941) (lf 15034024032) (lf 110512261111941) (lf 110512261111941)) (lf 106114751766697) (lf 1008925627905638600) (lf 3490073)) (node (lf 86321931657349) (lf 16980074677) (lf 9371950412022486253726) (lf 3490145)) (node (lf 14832378013) (lf 1613893) (lf 139104127590573) (lf 10201096216)) (node (lf 125905424130181) (lf 1712335) (lf 16980599003) (lf 13087703092))) (node (node (node (lf 647215) (lf 123159530176596) (lf 647215) (lf 647215)) (lf 12282388627) (lf 53332555817045) (lf 3506485)) (node (lf 84022336846697872777953286) (lf 1135012671697354908) (lf 9445746397716005191888) (lf 3375485)) (node (lf 12819095707) (lf 7896134315035445444742) (lf 909393) (lf 102265050841116)) (node (lf 6715398561535624495238) (lf 5839167571) (lf 17249050845) (lf 12214460470)))) (node (node (node (node (lf 1597587) (lf 13087801408) (lf 1597587) (lf 1597587)) (lf 11068532859376786292748) (lf 8117540287063797563540) (lf 141304224555201)) (node (lf 7674638256168252833928) (lf 135801968320663) (lf 123709890863261) (lf 3211591)) (node (lf 88520954929289) (lf 140200686117047) (lf 9003074083391570215076) (lf 12080021511)) (node (lf 106113677861009) (lf 1794253) (lf 2056403) (lf 1376335))) (node (node (node (lf 319495) (lf 15033172035) (lf 319495) (lf 319495)) (lf 12819226791) (lf 9076798002144061472918) (lf 3326221)) (node (lf 29139004497941) (lf 34638576050203) (lf 105784551419033653416149022) (lf 3490135)) (node (lf 837756402579759250) (lf 12953575585) (lf 16040943843) (lf 1867911)) (node (lf 29140078338083) (lf 14832771277) (lf 16577781943) (lf 13892943916))) (node (node (node (lf 110512261243017) (lf 17047289982) (lf 110512261243017) (lf 110512261243017)) (lf 797232803100295312) (lf 6376087579) (lf 3522845)) (node (lf 117108257235077) (lf 12953493677) (lf 1585320401457250336) (lf 3457387)) (node (lf 1302559) (lf 125907840344261) (lf 1067481769849749676) (lf 13892780056)) (node (lf 8412490009117514285188) (lf 1712209) (lf 16846250171) (lf 116560312827956))) (node (node (node (lf 1302663) (lf 123159664394326) (lf 1302663) (lf 1302663)) (lf 1482805) (lf 68725987057749) (lf 3522871)) (node (lf 100615582834835) (lf 69823350956091) (lf 9445746397715736690848) (lf 3473789)) (node (lf 14966841503) (lf 119310502125765) (lf 1657385143260282928) (lf 13892812828)) (node (lf 97318121808009) (lf 14698586323) (lf 69827243663423) (lf 123157516910646)))) (node (node (node (node (lf 4630683653) (lf 116561118134336) (lf 4630683653) (lf 4630683653)) (lf 11879686285) (lf 9003002018649834291348) (lf 3162371)) (node (lf 3422773267) (lf 1107986125593821334) (lf 139103053717661) (lf 3195211)) (node (lf 720660063086346376) (lf 105015911309471) (lf 1108016365720846502) (lf 12483354682)) (node (lf 7084274890716363292816) (lf 1794243) (lf 1728691) (lf 15033761888))) (node (node (node (lf 1368199) (lf 1884227) (lf 1368199) (lf 1368199)) (lf 1450033) (lf 119311441764505) (lf 3260687)) (node (lf 46732801187861) (lf 12819325099) (lf 140202833862871) (lf 3244383)) (node (lf 1286173) (lf 1153027620231053472) (lf 1941613) (lf 17046757502)) (node (lf 99517145063587) (lf 15906480325) (lf 8389615707) (lf 15302230060))) (node (node (node (lf 24740957888517) (lf 15034081376) (lf 24740957888517) (lf 24740957888517)) (lf 3959873587) (lf 14832853203) (lf 3178789)) (node (lf 117110136348821) (lf 16980123821) (lf 141302345490653) (lf 3482023)) (node (lf 4228112407) (lf 125908377247941) (lf 8523735147) (lf 15302066200)) (node (lf 96218610196643) (lf 6510223377) (lf 1711436586065690716) (lf 15436513332))) (node (node (node (lf 1187857) (lf 15302656096) (lf 1187857) (lf 1187857)) (lf 12148170901) (lf 51132995575837) (lf 3359035)) (node (lf 118209782161559) (lf 34638576148527) (lf 15504023779) (lf 3383707)) (node (lf 53328528777241) (lf 972891882211819716) (lf 679987) (lf 15302098972)) (node (lf 96768366002312) (lf 14698569875) (lf 1720444884026638398) (lf 139650191573046))))) (node (node (node (node (node (lf 1106053) (lf 116560715481146) (lf 1106053) (lf 1106053)) (lf 10994736874783114616866) (lf 1531270608053633044) (lf 9445881521099733975230)) (node (node (lf 14026940557) (lf 16913301628) (lf 14026940557) (lf 14026940557)) (lf 1499191) (lf 123709890977949) (lf 3408193)) (node (lf 7895918115861830975622) (lf 69823216672815) (lf 15772442787) (lf 10200743943)) (node (lf 106113677910169) (lf 972891882211803272) (lf 2007251) (lf 12080971828))) (node (node (node (lf 10000375941) (lf 138551351017536) (lf 10000375941) (lf 10000375941)) (lf 7449600047) (lf 1540282755446259734) (lf 3326211)) (node (lf 10403111059) (lf 450585) (lf 9298154428528259072156) (lf 3391829)) (node (lf 32437673631771) (lf 140200551833759) (lf 7449960547) (lf 1105999)) (node (lf 11208532131) (lf 5436448837) (lf 16443547861) (lf 98967589650476))) (node (node (node (lf 92918464454789) (lf 1695944) (lf 92918464454789) (lf 92918464454789)) (lf 97318524526761) (lf 123709622493337) (lf 3277079)) (node (lf 99516339626131) (lf 16980123835) (lf 140202699579551) (lf 3375457)) (node (lf 10478164980977407000588) (lf 1630403) (lf 130307900350637) (lf 100065759117336)) (node (lf 125905692598437) (lf 647239) (lf 8255135803) (lf 102266661453876))) (node (node (node (lf 918828892453707908) (lf 16913129596) (lf 918828892453707908) (lf 918828892453707908)) (lf 12148170899) (lf 14967070875) (lf 3522861)) (node (lf 7822230220957683957892) (lf 16979959965) (lf 141302345474257) (lf 3449251)) (node (lf 12819112095) (lf 1630279) (lf 1076488969238724782) (lf 94568469331996)) (node (lf 127005875314855) (lf 941365585509941392) (lf 139105067180253) (lf 12214362166)))) (node (node (node (node (lf 1204359) (lf 138550948364346) (lf 1204359) (lf 1204359)) (lf 1053944579064430763) (lf 117112149942421) (lf 141304359002337)) (node (lf 11879587985) (lf 105015642841255) (lf 139103322218709) (lf 3178821)) (node (lf 88520954929301) (lf 140200686117051) (lf 1099008066820260004) (lf 1376391)) (node (lf 106113677893785) (lf 12175328519692063703106) (lf 2023635) (lf 1376323))) (node (node (node (lf 13221798021) (lf 14228676692) (lf 13221798021) (lf 13221798021)) (lf 16040468655) (lf 8191327264458147414166) (lf 3547567)) (node (lf 1220629) (lf 532505) (lf 69825498701911) (lf 3359063)) (node (lf 10404368998033204142098) (lf 4362592289) (lf 15906726115) (lf 15033171975)) (node (lf 12013887651) (lf 7315628109) (lf 17114783959) (lf 13087637548))) (node (node (node (lf 92919001391241) (lf 1867976) (lf 92919001391241) (lf 92919001391241)) (lf 97318390276241) (lf 1008925627905540248) (lf 3195163)) (node (lf 99516339658901) (lf 12550774941) (lf 1843297) (lf 3514795)) (node (lf 14832345237) (lf 46734412128261) (lf 130307497500845) (lf 13087473688)) (node (lf 125906229502117) (lf 1695943) (lf 17114816747) (lf 13423247412))) (node (node (node (lf 9961593105864873607174) (lf 15302557780) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 12550824099) (lf 68725987057755) (lf 3522869)) (node (lf 84023517438318590189256710) (lf 1135012671697289372) (lf 8302034753247350751392) (lf 3391869)) (node (lf 14966579355) (lf 8486430125394151096454) (lf 909361) (lf 105563585773596)) (node (lf 8486322024707362447494) (lf 6107603027) (lf 16980484317) (lf 13893025846)))) (node (node (node (node (lf 1597603) (lf 13423345728) (lf 1597603) (lf 1597603)) (lf 11068532859376786243596) (lf 9003002018649834406036) (lf 141304291885280)) (node (lf 1204243) (lf 855784546461073558) (lf 139103322218653) (lf 3227975)) (node (lf 119307817394327) (lf 140200686117039) (lf 1099008066820014244) (lf 12080701492)) (node (lf 123705863905425) (lf 1925325) (lf 2056371) (lf 1695912))) (node (node (node (lf 581639) (lf 15033983072) (lf 581639) (lf 581639)) (lf 16040452263) (lf 9076798001593970114710) (lf 3162383)) (node (lf 46731190542357) (lf 11585104751532957909034) (lf 105785658223678075989245982) (lf 3359067)) (node (lf 981871590655615122) (lf 12953460897) (lf 16846282987) (lf 1884167)) (node (lf 29140078338053) (lf 15906513101) (lf 16577650871) (lf 116559775957036))) (node (node (node (lf 7379382255801213173892) (lf 14228774996) (lf 7379382255801213173892) (lf 7379382255801213173892)) (lf 864788446912544912) (lf 6107586587) (lf 3178785)) (node (lf 117110136316053) (lf 12953493661) (lf 1585320401323032608) (lf 3285391)) (node (lf 2214846487) (lf 125908377215173) (lf 1135037413930401964) (lf 116558433779736)) (node (lf 8412526040113556504708) (lf 6510223437) (lf 16846119099) (lf 117659824472116))) (node (node (node (lf 1433735) (lf 15302574166) (lf 1433735) (lf 1433735)) (lf 3557187605) (lf 53332555767837) (lf 3277113)) (node (lf 118207768879251) (lf 69823350956087) (lf 9445746396616225063072) (lf 3506557)) (node (lf 8191210140627843104918) (lf 110514274869385) (lf 1007699) (lf 116558702215196)) (node (lf 792726454291169416) (lf 14295916691) (lf 1720444884832075870) (lf 15302311990)))) (node (node (node (node (lf 4630814725) (lf 117660629778496) (lf 4630814725) (lf 4630814725)) (lf 15906250925) (lf 1761367) (lf 3195139)) (node (lf 10134659219) (lf 1107989974220062870) (lf 9298167940976811344076) (lf 3244363)) (node (lf 972865490711134356) (lf 140200551866551) (lf 1071983720075411622) (lf 12885426183)) (node (lf 8265006124671624773776) (lf 1925315) (lf 9224480056518695862450) (lf 1867944))) (node (node (node (lf 1630343) (lf 1884355) (lf 1630343) (lf 1630343)) (lf 3288719405) (lf 123709622509769) (lf 3293455)) (node (lf 46732801122309) (lf 9224227823600260169882) (lf 123710025162911) (lf 3277151)) (node (lf 18143888236565) (lf 565315) (lf 68726792478765) (lf 85772107743256)) (node (lf 125905424130211) (lf 13758931085) (lf 8389615675) (lf 15436447788))) (node (node (node (lf 42334217805837) (lf 1867855) (lf 42334217805837) (lf 42334217805837)) (lf 3959840803) (lf 16846135515) (lf 3309863)) (node (lf 117110136283269) (lf 16980123805) (lf 123710025212065) (lf 3359091)) (node (lf 6375596055) (lf 125908377182341) (lf 8523735087) (lf 15436283928)) (node (lf 100616656707747) (lf 123709085556937) (lf 208915598884972) (lf 138550545711156))) (node (node (node (lf 5435957261) (lf 15436873824) (lf 5435957261) (lf 5435957261)) (lf 12148056213) (lf 68725718556701) (lf 3522875)) (node (lf 100615985488019) (lf 34638576148511) (lf 15772459235) (lf 3408255)) (node (lf 53328528777233) (lf 7969930299079227113608) (lf 1666398938913718322) (lf 15436316700)) (node (lf 96768365985928) (lf 8043744303020015894674) (lf 141304358887615) (lf 105565599039546))))))
set_option maxRecDepth 524288 in
private def p2368967 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1bcc37e86f10dce1abc36486a912fe10944e384b106ce0e041b483d5076a1a4c26b83e90dd201f405cc657017127f62cd858913fa00ec286802f119d27fe1c9839d093d27f614f803d119e0334011811c8813176c200821313f210241dd8510881311ac15085db0802128c0c7821313f2127c1d0839d0732174422d8511069a1024057850f069a10042c4858113ea0c5414d82990c1a00ec07e80f501f208dc03d856703d2006402289fb86b6113409249f58e361e242a085e50de61b9c354840307da1fcc3fc89f50fd60154221836b127927e61e085570742127a4fbc1e50aca14724fac253009e04740ff895b01ee073400c49f1855a20844f8875a93e713f428d44a985421fd2251c4a9072a128a4f8c2a10fea1e7418a85b110fa2174398883710fe27be0f384fd05320a7c29088cf01fa0db44cdc04d133527b60f3897493d715042f149e980a607f24f3c25b04f5279615681ff00aa1d2a4c4c5810b0a26224f1c5b90bf5278615087e4817302e405e818293bf048c092809f021127760f389db80aa07f232cc97f09a2134c0ab83dd06a2060c34886eb0cb118ce372863293b316b4282859e93af10cc21a83f9099527562df86a188f617821c7c6a1071d274e24e841693a312242344913853a0a6c11a891286f310c41bc8436939f0a5c14d81f10b020a124e6c9c70cd617824e5c5ab050a10762ce8418882b10542c3841c939301541c149c788ea10124e2c36b1326146c28183a2938715dc20245e38bc627063358404937f077c47149bd84a2092403d464d922e19324ddc63900dd26e6114820e936f079c14c49b582020a7234fc69f071d26ce07e8432936303f414d496386aa14322c1c5c9108621a44b185830a9622222c1c5c911121724421886912c6160c1aa88548b07164c2c1850c935f03d400c49ad889625924d5c54b0a1d26a60ef8298934f0d6c289498d89fa26324d2c995039a07ec2878513077a00941b048b5831222d24d1c0fd053925d627e897492c316fc18089610bbd265e244899693431bf4357499f8142118409b499d832a094c19e499b839a07ea4ccc169011e01ea4cbc3f5083526562d381cd06be144a4c9c4b907f210b24c8c0f900f52306460867c931f0fd4209498d837e143a4c5c4ff0a1926260f38520930f035420c498580960d641c1498381fa0dac21949818b72177a456c25b04f622b42ef416f82de119c265497f87da108a4bec5c5056d25ee2bc85fa881311d42044933831e0644410462b846e08bc0fe44098c5609ec2bc857d0bc21024335c6f30c5b1b9c354462b8cd619b4315862d0de61aac4994979807603d407c801900f6077c0dd824703ed25de1ab850c8d3b1a741c7497586d616cc290497383960a124b8c5b105350c8e15087f286430c84191807a919f09ac467496f81a212742d183f3082d25b625785fa92d70c7c14d496983c60c6c14b49678b32105a4b2c3df09ed258e2e585cd074525862fd895f91ae1bb24aec317063201ea4adc1fd034e07fa4acc47509ad255e186829a92ab077c14e495383c601ea45fc8bf04f525460df81fa929f13f4286494d8a9a143a4a5c35709fa144a4a4c4ed09ee05a40ce49478b620c9c14d4945877a0eec2f8494383ce07ea4a0c5c90be124fe2d68606927b19541c1838506aa0fa234cc6d70d3124ee1b585b3086524e61fb8418926f077c00c49358b7e1782499c4090aee1782498c1e70ebd24be2d4875c925b072c3ae492b83c22092494c5a706ae144a493c1df04d60a72492c1c71045248e18a85b10c09248600c891f868a0d1c1c1491d83c6244648883111237164414f491983be09ac14b49178d9e1bda48ac22d1227059c03d491186220a5a487c24b03c607f232ac3cd079e0e12317c62f0ca92436125807a92170e141c183b306c923ee2d385990a0223ec20c440787da101a484c36b0709241e2d78430920b1bac327490388ee102a480c449018a048247fc1c30f7923f61ab8382905f20bc00c48fb818a006247cc3f701591c76400871d003123de2258199024523d63c681990f3923ce06b8449024123c62d285ab10e523be0e581fa91db235c36348eb82de04da474c3010bf5239e037838f0c721bac34e48e587421292471c299053a05c4083440d8b32103428948e1891e105a366c6cf0d99237e26988dd8dde1bc436448db87e610ca33ac62f0ce9236623b818109a5235e37e86fa91ab13f428e48d3895617da468c1ab119f09b400c46738dce19ca466c26103ce0a6429085230a0608e42b448cb8846232638086b38dce1aca463c495090e0e8a462c62f0cdd230e1f9842c8dbf15fc2f086df11831bf437648bf915619b245ec0c507ee105a45bc5a90e4a20ac06b80d3018600642808513116e143a45dc47f0bc122e60d981fe916f0ef41b048b5832e01ea31bc6df0afd18c603780430c6e1ba4318464180360012314c06f0c521902459c47b09a522c60278750915f0d3420348ad91321bca455c62d0d5522a634388a78de21bba338c6fd0ce10756004801303a92296002806f0c3e1bac31c48a3800a188e31186208d1718bc34546a78de21a9a450c07100e60ca244fc005071e1884372869e913b123c2f8489b8742129a44cc62b0cd5225e2df85de912b173c2e883a29127079c0fe439f873e0062448c3570825223e38d82a50e41) (ReplayFast.packedGroup 6 0x16dc0f389ef0a3a0ace179855b0bf1058620f82a1109e211c3c987250fd620ac27e81e70b6a0db429040bf88d615042f286f30dce1aa437c868d0cce1bbc37886c90dda1bf437d86af01720ab410984010bb6058425189ff13f20acc2b183ed080a100c15080af017e09e41a685110cb21ff43d2876300aa0eb232cc5b9095e195e2fb856d09a10eb619f813d03ce16d40fe823d042e0eb432c84af105221a439e8889031e243c12989ef023a05c403d45118eb61cc4499879d10fa1fd402a84fd0a2224c408e456388d60ab405c81610bb6100425182b30ac61d6c36c88748ac711ac15680b902c2176c20084a30566158c32b86d90f35195e23582ad0bb610040b080b909460acc2b189ff00aa1b6440f88590e5a0c8c0c781e70b6a243c0fe81fb10ee094c0e688d10cae01ec0b8829c8db3110c2d9836b0db2127c22ec45d08b610b22b1c2a10e821d643a381e712ea1d72159c2b30ebe158c0c788248ac70a843fc88790f4203f422184db80aa048a159c5410bca1bcc37386a90dda1bf435783ed080a21fc05788250ebe22343d0818f095e015408e80eb0845058605c82ad0566058441282ad01720acc0b0846b0a8217943c680550e42206c40a844b0de61b9c35484db103e0fb44f0840503ce16d4057882303fa04944f7822d1169136e22585b306d6264c36c8385138a0e8c26d83e30ac6281421a42b388d61d8c3a082b30eb21d7c21f87550e9e16cc1b589930db227141d185350a42079c50146d987760ed41be46818b660dac27e851b086a19562ad88d2856715042f287410b721bb437e86fb0d5e0fb4150875d0e8e1d7c27e85b503ce1474290855b06ce17e421282f301d60a7a0b0c46b0a82179437986e70d521bb437e86af08020664225830b0caa058415983ed080a02bc08f812501d601540288425112a1e7c3d0836701f213f42da807b0a3608dc29042b38332112c10985db04ea1e6c02a81250246027c159889b01ce00b40158387076a155c28b8876856701542258199029e04920b0c44b0caa0c2c15981608cab1e5c02a8654861700ec01c88f685671e442258055123d058623585410bca1bbc37886d90dda1bf437d80b904ea2674150805511ee03f40cc844b024a15042ed87fd0e321fb42dc899f0bee17e40b082b30aea1fe41ea89088567084c122823f00de053c31e82f10dae0acc340830a933f156c3fc85b306d627141dd8382933b112c0cc88950b6e03f408f812300420144467829b05d70c4c188807a81730bac05c889585421e2226cc345068e0df205cc2eb017226743c682130802176c13a8613062a136444a83d307a2182244ac2130bb609d43c8889489b30c543098199067a16c4303860509b61364260822f13fa022c0928123029e027c178889b133e039c13482bf001608324cec2eb09d30ab43a042eb81720ab410985db04ea0bac2d884e9133a1d3c3a587090eaa0c544f688950c0d27b626f84c1067a2436129890c933b27b40cc8315133a0cf4125853709b613644fe45378b62182430383d30b2e14dc14c81e70acd24de2d8804f0092233c4fd829b053203d449b49fb864a0c9c03d49ed8e42206c40a85b10426208c412881709fa079c4f78055089627dc28e81fd116a180412b89df87c613d2274c61309d21d2a49fc0fd024513a6390881b102a16c4411882509fa079c4f785ff0a390bae05c82eb0c262782175c0b9055a10044f68a0313c2136c27184e90426176c13a8a070426176c13a89e113f60bac038804f13bd0bae1da83cd05d60f9c4ae824b00aa04940a7893e940f138c2748a07009e2674092830f029e0bc2503c3b509d20f3417583e70496015447b803b140b03ec03d49ed855a27b4501c2a10e8d27b605c821313c206644f68253049627f42258a0185421faa49fc60905e2226c2e9893f0acd27f627a83d1098201ec4fdc03b0072048a4f6c5db04ea066419e830f05e2054430582eb05421fba305c04f01291826305858b0c1122562e98895092a0bc2175c33d061e0c5c18c82f100f6053c175489b872e226a498c1bf039a26ba175c03b0072047205cc5db080227fc15680b90e96208c390881b0f1a084c2ed8275104a16b415087e513de0c7c17540b98bb6100410989f913fe11ac15680b90e8215042f286f30dce1aa41508747062a16c43ae87090812100c1a68517039a234448bc931053110261f687590ebe27b43a840b98bb6100410989f908d602e40d984090a2e0d342a085e50de61b9c354827908151aae35589170bc9145e28b85850a2110260d9879f081222140f3884f13eb01540fd40b98172102418a85b1110a1e7c39a8861109e079c02a829f121e07f407c825300f527c61f6842488130a843fb40b988d627c415085db0802128c0c789ff13f61c643f387ed0fde1c6c3c485410bca1bb437786f30dfa1bc437386af0d921aa43fc85ad09fa27dc20481bf039a006406089f5069a1fac02a811d01d603cc07b807b0fe601f41f6897f084a271c258836706d20e0434983d50dd202e426b49fb93e2176c20084a3031e084c4fc89ff062a16c432b84090b0a166c280829b007603f407a8019019a145c01289fa8caf176c200821313f227fc23584a313fa0a6c14c80eb007603f407a81a7003207340668023005e1e5c3c787950e1a1e6c092854107da11342f286ed0dde)) (q (ReplayFast.packedGroup 6 0x211a0d1c44312750586346867e82a31bf433e406382c22784390881b00c60b3c09dc08f1229018e0b089e10e42206c03181510ede11fc05e82ad0c821d2c3c68247049e01ec07c813b053d0546031816113c21c8440d8815055a1d2c3c68247049e01ec07c89c51232233c00c8297018207cc08e406382c22784390881b1026205438f821305e608b40a8876f08fe02f415686410e96018c3ff825b0b7e24d437686f90f1a1bf4346824f0cfa1bec33789fb00f60ae415b89e7105203e409481a30bf2157c2ae820705da20920a8c161045a2784390881b0006176c0a88821055a1d2c3c6824f13f601ec411861902ea071c27884f308960f9c1db83b30a2d054603187ff0b7e096c0b0822d05e61c8440d88130e3e084c0018475126a1bb437c86f30f1a1bf434686e7049e19f433786a900f60adc0b68151015e08740a9406382c208b44f0872110360c74031421b855a1d2a0e2c101053506e602a881682c31e34492878d13ca205a0a8c47513ce271c20581a307e2007c00281b90c3a1ba432e414f8bf215b426b413b83ce209205fc6fd0c6d02e600284fb0c4e1a0c368406393da01ea013c12f000a188c32840038172018c156874301721b5c03187ad0006176c13a82f104d202e436b80630f5a009c05f87850f5a1ed438982530276144205fc7b50e26234c17540278006176c20084a30f6a1c4c2358275017e184c27384eb09ca1f0c2dc85e10de61b9c35487850276102401382eb0a2209a4178413b8b6a1efa013c04f0c1604941e1802700cd02fe00184010bb609d40a880bf02c20cf2001c13b0672054409d846b027a000c3da87130802176c05f814f038a1394092878500aa138a0e2c13b0bb61ed438987af0f0a185c49b88930f7d04ee09d8151855a1d0a09dc46b027a000c20085db017e0cf40a787af0e261ed42ed8401017e1e14129824b00f603e408e804903e6233c14b40038f6a1c4c3d9871105e60c5418682eb0f861eac03e85b904b624d437686fd0cfa1bec4be82b90bf2278c294822502b6115403786390dd6193c331812f0006081a031c6d702a20714031824d027613a20bbc5b702060a6a09dc06304a2092412685db08020e642518275017e158c24f807b01f20b0c10d84e509ba047c0bb8461014204ea10dc2750802176c2518063049a092405f8251093e0e642b1807b058603e410f821b09b211ac49986f30dce1aa43b280bd08160d3428b879e89b316c426089470b2e181a032c45f08b6181a031c06300ca17cc16189330de61b9c35482ad0e8211ac204406580c613a403184d90bb6100425180650c2616c419e84df0a6e181c0f1859705311366274830d062a11ac49986f30dce1aa4204c2ad0e7e02f41bcc40508121d72032c2ad0ec5018e2ed84010732128c23580bf00ca0cf4161861309ce139426e89330de61b9c35480630eca02f4202840b0f261e841f583ed069a16d43cd838701fa0de2031c2750802158c03184e300aa136447b838703fe00bc4bc44e390a2213c415895280c7013c3058123024a018c07a80e680cb09d420085db017e158c1cc84a305d6019427187928ac7003c01d80070072039c08e44e3861a0c542ed8401017e128c13a804f00ca24cc37c868d0cde200c12d8562838b1e34156874b0dae071427146418b6216dc414881f0b720fb4310c9c10bc107163c681c5045a0bcc0a8876f017a1c8440988150e3e176c20083990dae02e412789fb00f620a418e81710b721ffc499825b0dda1be437e868d0cfa1bec33782b7057217e44f381290abe14a40d18825040e16d4176c1e70cca0a7437288cf0c4219020e2c1510bb609d417681510e42176c20083990dae09a418d831d00f61e34156874b0e42205402788250b6a079c0fb829d037607144d7415185b60542463c0fd085d127e387879705d5054636b8151059f0ab43a584e30f1905460a8849f1036205446387210dae11ac179878d049e27ec16788290ffe16e44cf895f126927b6127878c82a3127c36b82ad0e961e340a884e2933b015409244e38e42206c40a899c82a3064440d8815118e1c8423582f3059e05440a787ff0b7e24d437686fd0df6267c41489fb126e182c2718124933f17e42ad88250b6a079c281851c893f0b6c2ed8401093e27fc36b8721055a1d2c3c688250b6a079c4cf8247049e01ec0c280f9053a233c4e2c0cd009204724cfc1e71046071c0fc499d904a208c4a9c5b513dd1b5e50080b913c21b5c44d89531211256e2b0860492a7176c200844b017e09d4150889506161fa41268055024a23dc04f895300aa0934066895b0031264e1e883cd09e9254e0738435838a07fa217c42f0b1e10d2499c46b126a2044498c5b90bc10e661c88399094d019622580bf07c6014404a806500c623dc092809f01cd1b5e05c86d712130a843d448d384a61e1236bc5db0802278416d84a28c7b1b5c31e48d1869a0f541b38380893f0e441cc849e91370a84156874686cb0d141b246ef89b20d941c346d9827a129a357c0f7086119661f684048ac720ac392895b03fe06cc2b1884e84ef15f413b84048ac7073413d8019015e0eb2288c29b053203e44a943ad81ea04720b0c30d05e102fe0c78199094502e605c82ad08d602fc42881610a82179437686fd0df60a844278855108e1d443c987250fd620ac42584fd0b72) (q (ReplayFast.packedGroup 6 0x1ac24a5c265137d24de0e481bd0e3924ce0e4839e924b13f4290491f8892106248ac7e30b7e1fea454c2bf058a04da118c2430a820cc445485de841b08d411b8604835b08c40d6820c921709a44ab40a98152042213bc4f109ee130413b48fb890612ec27848ef85d60a6414d81eb1321234e130829c919f16dc07e88da919b09ac13683449177169c1ab85130b0a166420c48b985ae1db2457c59508591c9e25785f68a4b268446b84210e4e17da0f6c23703d904be15c809b056e0ae4292812f0c7e0e3a456c3ef08e221042f048a58ed20b6c3d340d983a2194a063c77f01b2031a449c10107f624ea0bdc12702f60512448c3fd04ce167a421c8a70bc11166096845890831bcc316840282bf21341b58874818f1dfc063866482af055c0af84d2907f16fc45d483b8b6a14140f4851c90730c042fc4837862a25c2419c2d705aa1d9a417c159057120b6133867c905713f42874815815e22ba399c85f10721ccc473481185b21e32402c54b0e590fe61fc859e9003140428a47e98b52221a3e6c261062a0a623dac867002e003400a86828d3b215c34e47b386120c1c4dd47af82fe135a3c8c0c701b219fa3b8c2d905ca1dba1d4c3a9074e102a3a7c2e305ca1d9a39dc3490696167a1ebc3d708e61342236c5270bed114e1f78453080911661f7846d095a1162394c5c509661ca22afc5c50606157c2fc472d8f2e003400b80150cb51cae1f7846d08091ca618285fa8d3b003434e46e790361b9a370c00d0dc11c9e1b3855b0a3514a617c82fb0a511c962a585450dd11c8e2e282f512d91ba63e986e88e2714b4264410785320a740b8809f020d02ae055859e8e2317144b6470b83a2269a384c0130016038a37ec96d0fe51bee2368473071d1bc6294863706d11bae1f884048dd3005c00a800d0cdd1b9e00b8015001a19ea372c3d711cd1b8e1b5851b0b3210b2370c017002a198a34ec0170d391b7636384ab09a51b6e10088a48daf1a9436386d58816135c1a683d5070d0d86289850f077a0d82369c07104a91b462d685610a351b3e3ca878f1149029e0b580a702111b0e2b085030a751b062c289668d7310bc21885b303451ade2d384ff0b3d1ad62d388908d530f041de841a8d4716242ce841a8a3f147c2c685228d3b00543464697868a106a349c5b511991a462df88ac80331cc400c46838e761a0a33fc7090cfd19f638d867c8cf71c8433d466f8e2e19ba346c72b105d199e39686668ccb1ce433246638e16198a330c7350cc1197639e865c8cb71c3c32d46538e26194a328c7250ca113762e684dc87471ca41d1464f8e4e193a1a3c03f068d0db61e7836c85db0f3c17641a3879e068a1b4c3c706820da21d1c7230745005e00b83a2801b00341d14015802a0e8a00cc83700311a0e42080188cff1d3c00c467d8fd2006233dc815003119be3e680188ccf20cc00c4665907e0062331c7710031198641d80188cbb210c00c465b8f220062329c7af0031194641580188c9f20b400c439d873a00621a3c34700310d261a4801887270e4c00c4345868a00621a5c34b0031142634185088c931a0c33d46458d061982320c6830cb518fe34186528c7b1a0c32446358d0618d2037c6c300dd001636180048c771b0c36046398dca191231bc6e50d2d18c6375869c843b1bac10e46278dd61a42312c6e90d25188e34686668ad31bc42b445638d9e158a1d8c6cf0761187e36786b48acf1b742b3461d8dba1b6a295c6fd0a55116637e84588aff1b8c2bf45698dc215fa295c6d30a55159e36a852a88b31adc22c45638d7211621d8c6a3076101be31f806e8a5318ec03740058c4a0012284c627000913ee00689a489d70d2c47d44e7923e242a018c0310c61138e2d689f689bb0fd44e844b7889226121a8c26912d1076e02a88ee81db00cc0764035806a076a19fc33f06a10f261e484b6896b0f2425a40438062010a1b4c03706d103c601980f081df00cc07742cf863e0b3a26cc5a7129513361e889988997168c4cb4361868a0d8202cc03900b1015e01c805687cf0f341f343e9879a0fa21f2c3cd07c9041e01d8106821300ec0844105807604120f7c03d03dd13261e9856683db00f40f6445587a2132a1ffc34907fd0d8e1a2836288130f4c2b44379869614221b8c3d109990dbe1e884c886db0d1c1b842ed868e0db20d1c34706dd05be1e8816e80c7018c1768455034509de1f1807a83470ab426c847f017a13740d184e90e9224d437986e70d520de20d1c4dd03460c5427341a389ba138c2dc85e10df21bcc34686e70cde1aa420283eb07da09dc3cd80fd0f42068c3c9427784ee102413d44e789ba16c4273878b126a1be437987a10f3e1a3437384fd0cde1aa44f38405081606cc1f6834d0a261e6c2c489b089cf137427389350df21bcc34686e70cde1aa44f38409881206cc02a81f903ce2142273c801100a24dc0ff81c7101513964e185e089c720443d289350df21bcc34686e70cde1aa420484df80aa215226ec2a1112a226c3f189350df21bcc34686e70cde1aa420480550fd51366150876b0eca1df40e3877f03ce07e2251c04f03fd127e309833c88c3184c25e84f088ab0b0c031440984ee22e413d43c38b660dac28d439986d6272218ec63d00dd0bb616d8062859f16c42e9860c8477079411d421d8c3e0012103c4ef0896) (ReplayFast.packedGroup 6 0x81c4de4017840e005a175c20705d504ee103813a9037081c4fd4321840e0c823f7c20712b9144610385108fa7081c4894755840e22d2349c2070d2501ee103807a8c2f104c01684168acf13f448d84fb00ad0236046809303f90f4e007800701c10f46232859e879f10ec35a43cd81d60e6e134829c840f219454487ef054a0a8440d82070fa50e462db826913610df62ae8566844f0f743d74207840e0b64433420790ca081c43485ad10c20f3c1e989f2840f29d440d85db079a0f442f982270c2e0e440cc839b0fa60df442b8003040d0e463aa8861151e0e445468a4c908f11ac498437d90c2216442383cf079a0df242cc5f30bb6089c30b8445108d1e5e1268062844f089c3e9839b90c20e461c88a8e844f089c1cd885914ea000c40d82ad0eaa1e5c0ae885c8f2f0f341e8819909e50e6e15082ad0fde1d544638443108d089e42b88650f2e0f3c1e68861044e211c1ab89cd09b10e463cb81cb14ea206c2ed839b0722294c16a855694eb218454785810b1a176c3cb839b07222a2c0e58a750aae143a53ac7971516072c5478a53108e087c53a4a8f879e0f4c4f98864951b16d44324a8b85561f4a544c79703ce089a543c5410bbd231e1e783d1118d2a161f58422950707040e88a8187ee0d2253fc3ed095e03a253ec261050929ee07a829c94f316dc4d84a778b1a06c253ac1ff00aa0abc3aa437d86ae0df2539c1bf0376155218dca41063601ea538c78d14df0a943c44a6d8a0a07a42da852094d716d40f482988bab17542e9840894d316e44b646fd8dfa1fd2472c39711c9299e2d487f6942b0d7c3514a1385e6278a4dfc475081520b6132882c8d5f0fec35740f1863a191c078499b94820a640d882330655176639d839f073a17624c1c5d50a660afa4a5c5830b4612242f84571809e04721e2c3c50ae12386008894a8ab316dc4c143cb87e62382113c3cf07a6147a0aec4750b72178437688d70e4e26841f684af08421bdc366896d044e25fc0ae83cb0066134c26880830de1154e2a983970ab119562d986549327285450946e5878a1b9213bc99304ed03fe00780fe9297004c4a546cf8e1a1b3a489ca35122513ee4cd84fa9307110c4c148ad802226fa2e3c5bd115911662e384589317169c4c548e18b462382518c5b1146126ce2db89b294cb13f44b149b58b6e26d2521c5b71485229641988a48f23033c3c846c38b9e1b0a368c5030da1272613189c886db00fc1b641a3807e068a531c45b06e1298604f812294bf16042c6836094bb034c52dc1c9050929664bc8a5793ca042252ac08900b122a61ab84188aeb01c4027810902450ece1d983e682d70afc0b588a88103020c040857494a716342c0850e80a70ab40294a0f83ce16d4492424b84a6283a029ca51149a0abc3e487cf0be6042c3ed87dd0fa61c5c0f385b509fa25d428e89bf00a6094c12582eb081203fc14c852d1236162428740538fa628b4029826d0cdd262e1ab898a94a30ab43c348e3946a238a176c03f05d9015e045805703f50c6e13481e306360a62527c59d0859011e129804703fd29361568a4b854e1f12524c21f0a5a155a523c50503c214724dfc013137d29161a6851294870fec080843694830a740b88298947f05d421b4a3d8b7217da250c397094128ee1fb8a390b3a0a1251cc1bd03920d2251bc419082e0eec1b14a35807600f414e4a3383f2022c12b4a3183c60c9414c4a2f83f2008c0fe49bf84d626fa21ac24f008e10d24d4c26b13510136026835b0701286e0f3829c80a7286c14c81fd00a60baa32ac36b078619542164a2d809a28ae0e681fe84f311d413c85e50cd6271a074c18108ee03a2514c1bd03921972513c3010e2112861d084a0944b156c2ba46ab816e11fc3558404944702dc23f862094430b943b54a1f865e237a50ec46b1389286e01c803d03f903a607484d2943311ac0bc84d2942f12bc4d088d712fe0a2c4b640ff84da0bac07f807a942b0f4c1e88602942701ec4ae833d02d2181a326c64d0219284612e8301051903fe07f829a941f014c0ff48e188722382506c26b03d20a72505c0590245282608f80210245281e336889911561bcc2724a0588fe1962501c26b068d022e0fc808b03f502d605e80b50ead27fe2dc89f988f6237a350c5b90d4126d613689b4923713f40e681bf068e14823bac31f05dd1b863ba86e0852f246c14b45238b660dac29143f98ba216bc1fc4469802e27e2050c3fd014211a24fec015001a03824fcc015001a0e8c139873a9387270c2ee429f84a6092c175807b01f20a7a4fbc0fd0b6e10f446d49ef8b5a27ba477c5b511dd27be2b283170c0927b607c812293cb04940b28120913b168c44e49d789fa27462d0850c939b07c41c048cf86d6233a4bbc5a712ed272613282670e3927162fd88ed09a527060b98108935f0fb423a89cc91bf237c2f049a5804200ac0fd499f84720caa074c0e90d91026604c80ec91bb177446e84d0933303ac0bc8122820b10cc2168173013e04122b8c5710dca17042fc4997885e10cc4eb859d02ea05da465c299053a0bcc07588cb0bf9170e2e085c293230fb4210498587e6104a2e1c5c311cd25e606a8419004a04824b8c489082d25a62e185f692cf0d644c346e587ba1b924abc367084d03a6353840481cb039400480e892a70fb420284210d4e)))) (q (q (ReplayFast.packedGroup 6 0x11ac3cf8415082e0d7c0e083f706892a2613088f10f3612bc2da8a35059a1694172878b050a1d942e282f50e46060438189c50c3e11ac23b8799082a105c01783eb07ee0d1421180eb141928fe165876493ff0b243e0496b8b6e03f442e88f10242068c025896a91e316dc07e88ed8242047c04487d29153169c45448c98b3a25ac4d9416f8b42144a08cc11902de22320ddc1bb03ee091c127807a9063059c544832a900f06f40e48018893716a443e416f82de046443f416f823205bc4124293837a072433d416f9062232408c816f01d603f407a811304c22144224849b10f212bc40382930eee0a140c089ff11e1201e257897f13421b1c46c877e89370984172887911da0a4c14285a905962ab44034293837a0724346416f9062232408c816f159a112402a887110f212bc51f880d05261c8c24d877e947f21c416688ed82ba222a24dc8ed11b10a4e13080cf159604740c2849b13620a4c51f4acf8b722afa0b7c261119204642db843d0886249c51a829b034605bc56784ab086e290c2c38a3906922b460698284959f0bcc438877f030211dc4e285b90b8a222c166880c82df0984067816e906304644188824959b0464428469786921a5a565c04f031a0472564c15d0fbd2a3e0c28a8e93630f3c4d88296947f0cac11681fc9063046411ac2ab0fb905be07e85b7146a0a6c14e86e902de077c11a811d0092013c1a48a3f00f50d0e0e881c100310d061a08343106212bc2104a2f806600dc213493385561f5a464c1190f4108f601c8a2e823316d411e8261146a23240f388d3053203d40898ac70a3a08e42048119037a24ca08cc5b503ce234c08c8942958f16142828a5b06952b161a58ac384721472464c8c90f192ace06180d30cf523263ce87a51542232411e8ab30f461e6c3b28ac18b7212bc55fc18113f12ace55980eb059a1e6c3c582f50e222af63cc8abb88921e4a559c2610b6a234c14d8a0d03d60bcc166879b0eca1e2c25781810b8a271423b879908922aca55cc4af12fd2ade3c589d50ec92ace130829b0b4a0b341958023133f030c069865a8047008c14248c98f3a1e9411e82e515662324224882f0f452326559899f03d207ac11e82e50b6a098437480cf146a11342d582850596232407a85d903a21e7a464c0cf04c20a6c464811c9567267c0f5823d0b6a098437480cf01fa110c14d811d119216a43cf499f8f3a1e942da823d04c20a6417988d301fa03ac52082e50f461e6c2578a690e06187c21383670a3e0b2c4cf456988ee02f432c43cd903e12bc0f385b51342235c2fb85770b8a108c1e687fe847b08f441088290f9226440f385b51562207c55987ff04b617142fb86ff0e06187c40b8449103a0fb4378856906ce13e42904ab3847a26440f385b504d20e6c51a820701ea022c48d88229563110c40b423d847a0aac3ec423d932208f415587e10ed2060455b87c70b8a0bd455987d7095e271423b8ab10fa92ade0f385b50736046455b8942847b264415587e115622acc3eb81e70b6a11343ea8055155e250c0fe8685047a2adc3e382f50e220cc40758179053a283408e826d019a19ba55bc1e70b6a0e6c07a8ab592361f6a559c4430f9d2ac622487ce955f12bc4d088d712fe1c8c075839b0f8d17de25781e70b6a25b42fb82f30ab60a642cd851c93232aac3c646f1895e26421e3c3c70de12aae1558786941b16d4506402380e2059c08e802300b1232606782cb050a0cac0118aaa8e2312bc38888c912fd2ab625787230e06187c4bf886e955701c402c482f8f3605743cc46e9822e126e0c687d282df0fec08080ad02de290a097c82f025d122e245849b0dd12aa60f382610a0a06f44cd4aa7804600bc1c04869802621a2552c0cb01be1cea551ca45080527de221885092ab03f421e89f703460154480812101aa25ac4aa86649543110c3c9497981fa10f44fb8979068d26f62c4859b03ce13ec4de4a03805a144a4c3c5a7130d244654c81eb122124960f38a03124a25ac14e4a9f83ce0a5a4c3c35f130d251e07c8946853f079c14f495b8b9e256a54ec1e7053e07f254dc0af02392a660ca818700f52a5e07e890a952b03dc090494d8b42071c4a64a9386aa144a548c11f024a03ec027807a951f063403d4a8d801a005400b8660951728d440d851092a3077c4a84a8980e6067a022c045024929d651a881b05320a6c0f580f900f5294e028868e945f014403d468f831a0492312c3690c4a1a3a501c04903ce0a5c14e89f3134a04ec08e49fd80922824090813b13f700ac0fb4841908224c228ac5450a2927ce2cd81e70a4228bc4b546b78b9e1ada1bac41706ea106a4e6c4fd132a26f42cf49138932244a4dec1e712d624924aec4fd06ae25dc26585450a9625724d8c1e300f5265e1fd859e92d709b4501448d891a11144b248c78b42124c463495d801a005400b86669227005400680170031243600681d286bb0d7c1ae88ef8746005400b834491c7005400b800d0cc9231e2a58940916b14042cf43cb84d225aa0a5c60f0b4612f41f98439091e0f2c483861709e2027c0a580e090d307a44714867807600fc21943cf807600f414b431b87e60f3a103c20706352196103890c853f081c14f4861840e27f2234c20708d103fe10380fe90bb081c4cb4859840e23ba006c20700190056103801490af) (ReplayFast.packedGroup 6 0x116c344849d0b22098c132872308620bbc1a380fb086a067a26dc21d09be030426d86b9054a1b5208ac0d70b460fcc4b78419082e122436b86eb0d1212742c882650862219c1a2811503921a140ff449d8bee1272344c00f0d111bae0b484548daf035c092811f007201242fb80f70dd51b5606b85a3059a288408c87e30302171436a87f30dfa12bc3f58703138a0154479861f08d603ac54284168dab168c1f987eb00aa23cc4b380f7105a127235cc0c10ce70aac15287c48c87122439244db818208742248522869f1404494421d8182087448087f0843b087426f80c109b61f94390882708ea05741508931103e1f243768671102e110c02a834f03b2190c33981ff0d0a030c069892b124119ce13f8a950525190e16580cf0ffe04840758a1089b70aac26d86430a460a9402a847512621bdc36686f30c5a057438d87f30f8a210c2558689119a07fc0fd822b0ce61dac0c086d5015e1a1609289e5011e067a339c0cf14a6279403d464389b605742918443054a1fca291c2a50fd5136e15287fa87b316a43de43c583961fda10ec6851202236434284df10ba1ae43e48771059a11dc3ff85c5060208742578711138a03ac0bc84db102d087616687ff04ba0c0417187ad0ee211dc40f821d102e01541a781d9078a0a340758123024205e405786d6878b205c2e286730e0217e42ad8823104a13f41e1434f83b6208a10ec81f04ba0c042e2871f10262064085867102a2235c22c82b912fa1ca42fc81290402080c10283d90d921a9c1e28a1101de190c10e863101760d3c48143d982521ca440f83010b8a11dc38f88131032042c2918a1101de190c3238631063a0f643d745238bf20f162ad81d9102e148c412422389ae088c1e248d98d0a2364480c2a51039236635c868509be21743e48771059a11dc3ff8ab106021714226881f00aa12bc1f68711142e271407586a502f22a6c202485d854a1a1235cc2a10d0b03043f287f110ba1f1434282e30f511a1651084770d091a2606183fb01ee048402a86b88d0b0b3408c8a2103021f8c0a7c5c504860cc4342868911ae1b340a7485d81822172466c1bd039219f242ec2ab0fc91bae13283448a2f0d6c28b40b381661baa421c5b9143e16e44f188430dfd20c60e081d10cc91c8e2c88a4e89cf1224489435f83820d7a26fc0c114e107b6290851b034e07b2211c1d10382196a1afc1d10cf9046617b82f50fc50306060835f09be030408c835f09ce1f841698a291286108a273c0c1055620a2211c0c111190d7e06087a4840f09842fb82d309390306060826106be046421180390092013c2fb84e70b6a079c28888d31482081c07a807b15522b122fbc055009200e406b85ab050a06f40e58a81146d139e1af84230182139c44280550092072c52f44e786be108c02780c104c2046427380c301ea1f4c08f44e786be108c060888500aa012401c8261039616a41e6834b06c1108e060826106be0464169849d08461a4c4a181bd03920d1a24ec0d70b5604841428a5d007606f451c83450831108e08c835f0182098442884230b0216dc1b68a5d05a60e0c27381db12a20d6c01e83448847214408c835f01820b4c211836d09170b4c4e9442381fa25ac42e89270e450f360ef89a90a02266c1cdc2bd03610b4e06180f5024103061af811905a60f342da81e7084603041cd80f509150306060848b919621f21cdc39b0245108e0f385b50e620124027842301ea03e400c807b106226a2211c5b5141a0a741368018879b21fc169c35f02320b4c2118721104e209454483cd0dda205c02a89010d421dba211c2d306be046411a85b500ea2a2446688d90b6a034424e80eb03ce16d449984af05561f7c2dc85f70e06187c211842707d60d9c4c48521082e140c24548d992660aac56487d4919b24cc25782ab0ed22b3c3ef468f80aa214224ec0d10242047c56580490fa616242ce88cd08310b4e1af811905a61c843e488250b6a2a2440f84af102e0154480876f0d1e207424e80f511b1240606088d99196208a347c4770ad21a9431689a10d9625fc4cc84d2893b015449381211202035433d42d3846a0b4c34785a309391a3e169868f0469232e0f385b51236250a347c11906be16d403a8a89093a24cc25782ab0ed20604347859d04da09ac134866f0f8e185c2e282f514391a3e0f385b5053a290414c80f50d1e0124027866f00f620c62828ac28d1f16d40f3829d01ea2ad44a1449d82320d7c2da80751512079c49984af05561f543b48aaf0d8e2362169c11906be08d42da8075151212742da81e70b0a162428e8a41053208e4169832a893b079c2da88cb01a2127441886c10b3a14745208299047201ec027868e91970aac3eb87d5095e0fb43ed81e70b6a26f446a855b11952a260f385b501fa21744da8a9f124e27f41a348fd80aa23f24e9c885070625441ad8664906303444e9439b873620c414b4077910a01544a8838507060d6c49088cd01ea048c04887d280eb00ec01e807500ee0f3c1cd832a818303d4060812090bb03f442e435f8f3a0d7c3c64a7f81861c8e069834686bf04641af80af0f422aac06180cf01a6035c39187650f3229fc3cd47238b6a03f442e8a0d068d0d7e08c87a10b6a2aac13088f1146a1e6c2578a890f4616e441785ab050a2afc3b282cb0f161c8c37f88a71262)) (q (ReplayFast.packedGroup 6 0xbd62d6895a8463098441641f7910a2774427414789fa2532081c04f03ed00ee01d810300f5017e23e805f028d08b6123807a8453072c47f422381d627c2104c5b5053106962db89a28343069401a4075855e01d2095c94506c9043e0ef81f880eb01d409581330ce60a94537832d111e03c4291844b00aa1fdc2d481cb09fa076c28981e506b61d540878124829f16cc3714133854a1d1a095c07502230a943fc409381f6048a03ac0f10be61004049807502220aac38b814f03ce1f3c225805503fa068407a80f9119604ac02a844b0265068654f813b0245053e03a8234826718ac204813300f60e5c4d283e30ddd04ae02a81e703fa16d428e883b0b360d2c14c89a5045a04ca088caab00eb024c07885f308020cb4130812b0222053c2da81e700ea0a6414e8a4101ea046428e82390eaa0cac03d804f119610242ea83a107fe0dc42cf85a50c32213c22589de829f0cb42f980f1022221441b6844b00aa122a095c09304c203c42f9832d0f3e1e4c3d085b509fa01d40a780d3018604ac32d842314d607a41cd414f8b6a16a41308133050a07ac53d84568267112c3aa811f024a03e411e412b89fa16d413080d30186108c32d81e9133504662c285930a0a297439d411184c211042db80fd11e204444938a7e8223098422085b701fa23c44d98075124e034c061834881270cb43a082ab0e8a0984049876105c61d7c2da81e705321d740e588d5047228ca049c2ab0e8a1d04049875f0b6a09840f3829d01d616e42f987510d260d9c1b5875913e21acc38085f90eba156c46a409d88e21782049c09305ee027415587c4821f1c6c0f281e10eaa298433e409d85ea024c04e82f304d2043c14c85b50469043e0498aab03ce08d204ec2ab0f8d024e17b809d029e027417a80f10126046417983cf05ea09fc087878b126e03d414b81f103c613fa087c27f079e0b343d181bd03920d443414093813a04cc10982f502320bcc13082f501e217cc196812b101e1e2c2d2828514ba030c38e81df135224642c685b7022603e40878111036207dc4dc822904ae024c1d0837109de17b427a412b84c20b343d1812b0fd20a12095c39104c2034c061868303be26a448c858d022603e40878111036207dc10482570c32024c27a8a6309ed04663a482cd0ec1027609982f7044608c43c483c505ee0464131832f013a299c142409d85ee1f9c3f687190b720bec17c80f1099e02bc06780d301861dac33e847f0342178437686f90de6235c317862d0292051432c805d00be016c294862911461b141f8812b013a239c25a846d0dbd08c6111813305ea0bcc078832d04620f342da85150bee072c3be82cb101517de51f878a8a2b09fc2ed8213027a0bbc28a81cb0f4114561e7879f037a0724330835181ea0a5c1a881f109ff1d5408e43cd84fe098414d80f5079a115e0e5842287b3112c428423184c2088c2ed813304260bd4196823105de033c14285a9101508c61308223059608c43b283d9050a16a43be43d985e6034c061866303be246408881fa84630bcc130822301e208c414285810b520f361ec879f079e0f321ecc44b109d0f36288804f032e0492118c5b908fe1784379862d04c20bcc05780d30186196411885b70b6a21e2118c29b01fa1e6c4d486668447088c11842c98b6a26da118c5b905ea1d2409982cb0e7e11fc2f086f30c5a1be43178263046202bc497828484631d4c383832f05f60be417a8149028a016c4dd8905080a115c1f88130844724b43a0413385ea04cc111880f05c61eaa111c2cd13fd053e08c82cd0ff504ce17b82f50a2a04cc08c82c90f5104ce17a82f301e204cc3d5878b0386088c061814e84470f3c13082850b0214440278197024a112c401414f879e034c38e81df123203e408881ba826709842dc82f305920b2c3b3847f0f0a0e443dc83ed0c4202bc1ec828503961ef2078c0f1065a17cc0608115855e1d6a078c5f3065a0452019c03301e104560a781150182137c09982f305ee0abc3b0874702ba09843ac87410b6e245a099c2af044603043b085b9054a05743a087470eb209842db823103021cfc49782cb026609fc3c883cd0eb904ce2db8261050a13fc1fd89b5020202b40f1829b02660caa111c2af01821d843a18475108612b4259822303020b8439f422388ea16e4383874d12621bb437c86f711ae1a2c36685f904460cc228ac74305921d2226fc2af0e89053e15780c1022a1d143ad82e50e7e11dc26f82e30e860b94166873f0e9206040a744ff837a072433f44df85ea0b343a441158556086c060c11501821ff4152882889b70d5c26c8a83083110d606a84ea843b0d5c44441b98e62035c0cf826704ca00640248a58822b045441080c1054a1fd20bcc26701860a120a6c4ff0a29045626f80c1043a10d43f287210d12035c2d5819f022a209c0a6881f09b6105c23584af0b72035c49888df0dda05e446b812514d201242fb83011391045626f821d0d1216ac21a80d70e42067c06087e5059a1ffc18084db022a105c40f846b095e17144e2817903720492344c0c1086a1a163f282a10f91136e2248816894b168c1fa897088b706fc4114435843a137c06084db0d72053415285ab01ae1c6c3fd87f30fd6067c2578449082e11ac421419f8b5628ea0a6c5ab01ae10f41f98419082e1b5c1dd814d094a) (q (ReplayFast.packedGroup 6 0x221413084db009e01c42d885a914ba05e433289a903761dd2151c2af0ebd01de2d8882504c209d439c82af0ebe1e84151872114ba0b2c14281790cca249c08980fd06da01dc42842cb83962212151c4cf0bb6186a10ec0cf043a06f40e4866484fb0c14259427794ba06f4332410384d6077c08184da843b03d41368acb09b5086e15c88c10bbd083616f81ef855620920eec35710a1067601b842682d317842a185de829b007419f414b8b8a08141be402980520efc1b2413187f603dc219411b862a186206ec47b0f2102862e282b912fa049c09486da8113282450540118bda23f44ca81bf068d001e2c180070022123c2d18445082e163c307841506a61674098889d0a5a0d641ab83f70d822214368851d068e07843cf4011888a123c003821d0829001e00884450b060284003848f0b46222435a859912ee15142a5815a8043123c2d18445128a25941ef8413130a05a2003c48f0b461114307889d029a001c06888bd00420ba4044815b128a25941ef811b070d0226307854501ba06240cb81370111037627b84f107c614e4044c0890e6a0c82044c52d0c0a16444c14021891e11142d1860f113a0664246815b0a5a11140cc848f08c2183c27884c10b4622f4491810909ee0f8c18581230fde0dec4478604800f123c2d1860f088a037416f821b000e056c0448317066a0f4c13b400785be052c24785a30c1e11144a2896507be223c209833703360fdc07080070042264c1bf89ef06d90226307808882eb0abc3a1414d8c1e123c2d185510a92056a06ec445091e168c06e81d710460bec1ab814d02b5037615782ab0e89022617a8884802302842c185a301ae037406f80cb0596183c44e82d905c60b3413f827d05a200442b1867b054619f42d886ef0e750046222848f0c1e168c44e82e703620e8c0ad85450a5a004420789d90b3e16c404483e302ea07743cf417589c206740b386088113183c27b894900e6022404781ff03dd00460088445091e183c447820d0c0a180c13b817509c20e3c0ce43a3928a25941ef8949071f02241c342e78b32141c23c42d1891e168c2228533041e056c03983df12910776008860f091e168c2228277091a07740ad85070a6606c2165c0cb01be19743d282650e7a163444440a1891e11141fa86b50142183c44440a1891e11141fa86b50b46185c1d083950b0622742aa82e305a20b9c44484bb11f6137405080e1031204d20adc3a3002e003400a83450692104a098c5a3094a105c2c78514813b171441c407f88fe177437b80b71156102a030c5bf017d0006000876e80830b2c3b7400182fa11fc05b88191026139436484d711660ab43e480410d5a18b431786f30d12052441f809d0bca17840ad807f075616ec1c786350c7e04c4000854100c1010605b847f081605f427286c909ae0d3438c881f07aa192c08582a70dae1f9440b8261008214a4412404181d60434020838708560e02272c6a7114e13921b8c4fd09b21ad44ca81bf150105a6276816906e117ee25784268bf308cc3ae445b80ea1d5a104c26904110c0e2d886fc857b0c1415c815b0bf50326064841a846709844b9421b86ae123c222889d0d6a10542a2854b07ea21820d4c6c305ea06a4105c2bd0466082a0ebc78d08b6075c3e4802b0435089618182b7044a17e210dc67b018a086a0ebc78d01960a4a079c009002603cc0eb80c30239223e2c78581091e104a0ddc1df037521a652b812090cf1fd4152882090bb16b40f6484383a207041a4482d84c2296a401c3f708ad14d629a86028fd313640e081d1068d1b5e3c682af0e8111961b7846507421b5a0d3c1a703560a623d7c26105311e462a085e4838b09b40e2422d811608b40fc474d837e07e2398c3c10aad1636222858c8e4b26a432940579252015a391c1cb10f90dc623183708e43222c2d287dc8e3b22142d487dc8e3302dc5024711869a0e02194c16706511c1e26286068dfb0c7c14c46ef84c228d22a8c4930aa22502375c9450a96275a371c1bd0392198236bc3790b3d1b5639287da8a2b0e8c00a85148d731e0424a88808d2716a4442468988ee051229cc46711d513fe42785a906c106b629c81ac88e316f423884fe813b16f404e425f84be080c4be4143828604fc202467380ea21ba078c5f3065a030407887568c33098453c458d86ae169c0e58513117616342c98501154911e630b841306a623ba013c027114611e434f44b38b8a049c259897b0571036e2ca85cb0b9a036a2a1c46f0a7f150c29f838e8bef11c41f786208baf175c2cf45ed86ae10d64948435117517560c489ec8b0b00bc1a240db86ba104a022c0d50089032606480db0cfd158e06f80cb0cfd056606981d10509026e056858f0fa500ce0ac809b006514a62da8a1a8a2b003400b873a89ff0fbc2b1417184c205c2277c5b51539108e2d3842289cf16d449244db8b622a2a1e7c5b5079d06e62db8a9682e316240dc402382e2008a08cc58d0231122e2d384da88fb166c563446d800e27f2211c5b5139910361f9897887ff16ac55241bb802206ea14fc5b5053d0f3e1358868879b16d453a43cb8b2227ca1ccc44307310f1e2db8954878b13f40b74037806e0f1a1cdc44912cd0e5e21d88ce8723169c20643518b2226f2197c1950ae10cae24784e6829b16840a642fb8c1e231a17cc5b10795) (ReplayFast.packedGroup 6 0x134032c2a10ff10136059800b0fba0aac3d0804d1116000c43883c706da0404442404d80161f743d082ab104a1ce4428805500ca013414a80f910ca07f2026c73900161f7415588250f4221440e2887900ca16c444684af06da0154143810b016611ac48e8a99023a048c057841110e2083432c89530c5a0da4365869b09a2055c31e83d5110a03b40268951012e1992032c73900161f7415588250f4221440e280550166133c0f7888d0b060c5430881b90c0a019416f836f00f2061c07c89ed0992047420884a083df1ce400587dd055620943d08851038a21e41b684af03de03ac106887101ca2212106c00b0fba25fc35886a70ad208343bf41ef8e72002c3ee82ab104a1e840e28879095e0154059846b121624744068a990b8a047409180af082221c432c86a50c5a235c3658656838b015407e81b5123a2a620dcc5b10b920c543088606829711d449a40b381662212080c85101cb112447e40b380161f7405987390556209415682a10ebe1e843fc885100aa243c4a88a99023a03e407a8865145a1992059c00b0fba040405981ef110a21443d081c7049a052c07281b780aa07fa0a5c0b300161f7416d81ee816702cc0808871001602bc3ee883d0e721cdc0f7888510a21e840dc880d04b6052c15682a111161d7c3fc861100aa0834446890f0efe171454c8477036a21e41f68659095e1a9431688d708b202fc365855f0e5206da0dcc10110e2002c3ee81ef0f7e02bc0dc82c7111506e600581b90fb902ce3df810110e202bc00587dd016620340f782c7111606e623a85410bca0ab415086f30ebe1fe431681b90cb221e2059c10110e2002c05787dd0556209444280b30296222c2d080470be2151416f88e30efe114423b814b1116002c3ee825b05421fe43d082ab104a0ab43af883d0e721cdc4288055121e2a6438981c50b8a06d443c83ed0cb212bc352862d02a2235c05f86cb044a0af40dbc7270a4e1b9426841b5888624fa0a5c00b0fba0a843fc87a105562094156875f0e7211d450385bf135e188443c83eb10a216dc22180fd00aa0374091891d099a10c2059c00b0fba02bc080887105421fe43d082ab104a0ab43af8863107a1cdc1d2814b111611d42a08691036602cc2df89af0c42223443c83eb10a20c5422180fd120e092c26389b0816711d4498866b0165052e44285a1043502ce39585c508ea150434889310c4202cc0da81b70dea15ec0a5889e84372214428854b06aa17c42c9850c83c706e443c41dd8b7a17da080c73902021d7c06280d50cca1e8444281bf00ae21420e2c88d0b06184449141a3855a1d7a0d0c00b05421f72088c75f0203002c15687dc81bb037400587dd0e72015451681ff121e19940d98a9901ea2a6c4f340e3809228aa06ec1df0e9902b61f9843d082d015e1ab84490869002e02b88250016044203bc5c511d1015e16082d705b20b54406877f11161efc2df854100ae01dc05681990bbe1bcc316841f06da221442887a10896015447e812510e2031e0578a04815b01dc02b82c1101a0b6444585bf00161fe412e82d50f7e0b5c3bf887f01ba1bb4379862d015a11ec13a88510892221438e88710f420fb40e580bf080613e452240ad80ee015c20f836d10a222143d081cb00aa092c49e4093840a02e203bc00b0ff20a9c3af405780161fe443c873910a2221415387a10ebe072c02a844303fe0cdc0498864803f0c042a085bf04ba26044b0821b0dda1be437b8127025204b40a888d70c4612d44be825f044a1aec35f86c5040a1424318831d00ba120412283db0762007c10b40478b9a172c471403b8b7e16e4406830f111900be0d08a10801701dc017800b00ee0b64445400b808e1bcc316803b0f42002c43c807704ea221438e823305ae02bc3bf8a0510e2032c06f80d70cca14040ef8056808f16fc03b82d5150e1efa005c2750e3a0984005828500770b2c3d0402f85822032005c0af00ee002c063827f05b2222c3d0802f10e211fc03b84e50dfe00ec18a80ad111900ee2db807704c21ebc14d81c503c61994023803a815b1ce417982eb13c6092c02384ab0346290c332400b815a00bc03b801300160b5c071402f805e10ec428402f805e037c065866507e616ac2db826104fe04044c288850a0220042cf83c108be14c4471410183ba2212017c3f300ee0b5c2d582610e720a1420c841705aa00bc1dd806704ee0404418888484ef16dc14d88db05d60ccc19a81a306e60ddc04a40ad93ee02b20ddc0af065d02b603b873904c229e4175819501fa048c028885080ef09d438e8825055e1d7c056807710fe098439c87a11462136c3aa804f0376087606183ac83772094157875f04c202b43d08a5d09b609dc33281df011504ae31686f30f2102b64468825015a01d443840ad80ee21fc13087390f4221442c6888480ef209426780770be603041514077904a133c130888d0b6201dc0dd85a50b060a8c172821d0f42136c52e8071009e0b4406180f505a60b34119811d0256024417383fb088602b40d1813908ce10da173c36d07021132168c26109b6013c2d28a5d0b6209dc3328285124e03f4089836d13a6214210ec5a5099e1e8413080d7050a16c439c84db078e067c11981bd00e2167c232853506f106ee41282a303761dfc3d080cf04c20874349828483771e8416587a1027a))))) (q (q (q (ReplayFast.packedGroup 6 0x1f642cd8589091a21344d3887c803311843ec817101a6030c00c887d0a020d0c2d480f101ae21b4067877b08fe1234057801f0f7615042f286f30c5a281443a815f07f209dc11a8017077a144a108c1e113e905c643e84610fb21e742d481cb050a166c24689a71099018612e8060803f11843ec80c1003e0b5c3bd401f909a1e7402a801f093603c409e84610fb2030444185db053a035c0cf844902e2105c24e812511ca004c19a8413066e0b04108862b04350a7643a80f10b7221b423f83ed0c422104057834d053a166c13388070a2621f214ec7230509007e20f87bb01e211843ec829d0fea0304441885b106a1cbc160801f10110a7619780c10f3a11843ec85b104c212cc14e8299079e03d4403808a865f11843ec80f1065e16fc1608808865f11843ec832f01ea098424d84c9098e0a12264c7bb01e213243bd832f01fa21d423087d9015e035c436847f07da27aa24dc46109361f62264c46105ae1f62263c8070f390cbe23087d910fa16a408a84c7065e1e72263c4610fb2030c1cc8018896b008414d432f84c22474197841305d6273c08e44b383421e72254c05506650c0e1348302894300fc2cf408981f202221c8c3f7086a0e42246c26504ce00620acc0cb075903c6078879c8263078c098411584c20562078c4610fb21c8c23087d911020454085848d104216940bc84a1050a297406b801901e2220c25481df0116136a254c48d10cd128623087d9091a09844334115891a0454410449f88760132246c88108c20b643ec448b879a1c1c03d44818a8a262a23ec25f01410046224801088f3068c010826b0b3d0dc6224837088c31184155882088cf06841814461855a1d6c230879c88cb0f34303430d861a09a41644461909a015419984a888bf079c12282b385660a62228c08f00f510de129860a80af0fcc005859e801f003c02b4371801e0dc221ac00f108510ce0078a8e8863003c2c24011801e0042216c00f0f2d08b6007822c8233003c08c43ad801e0eb20cfc00f033d108e0078696874b003c1d2429f801e0a7a209c00f153110460078a9086db003c1b64333801e0cca190c00f06410ffe00783fe881f003c43243fb801e17621edc00f14710a8e00782a287b3003c42b4345801e0d121a5c00f06950e76007839c87a7003c490439f801e0e7a1a4c00f06910e4e007839280c7003c03142eb801e0baa09dc00f02750f3e007881a879b003c3f743cb801e14421e3c00f09d501ee007807a865710ec2164231801e19f411885b10e7500ee00782af0cfe0cb41c9839d073e17cc060803b0b46133c223832b02b50f1623f80bd041209ec336889911561bcc4e142098af215f42f140078412001a1b8c371000d0f0e42e800687831fa400341a98352001a1dfc6eb000d053e0a780068777291c00341198232001a1d8c529000d0b261648006828f051c00343ad8916001a1d5c3c5000d0e9623e80068747232c00341ed83da001a1cbc397000d0e665068006853f0a7c003438f879e001a1bec3cd000d0dee46a800686a30d4400343798796001a1b9ca9f000d0db6488800685eb0bd4003436b929e001a1b2c423000d0d4e5368006867f0e64003433389de001a190c4e7000d0c3e4ae80068617159c00343058caa001a17dc559000d0b9e48d800685a30f0c00342cb8a4a001a151c859000d0a5e449800682bf057c003429594ca001a13bc82b000d091641d800684771b0c00342358da2001a10dc23b000d0836271800683fb1a0400341f3931a001a0f7c4d9000d07ae0f5800683cb079400341e98a32001a0f0c1e1000d079e0f4800683c70dac00341c58aca001a0dcc561000d068e28280068343079c00341118a3e001a080c51b000d03de2818006807f13f4003403d88f6237201cc521000d003e01f870f05421c5c01e8039001e07ec22b873481db1c4420140dd92ea001a059c51d000d01962d68006809b24ec003403f8e1e1c6c01f8735008f283c003403b80ea1a32010c5b5000d002e2d980078042001c026887f0166209401d861501da04440cc800b0fba1ce415087f90f420b7c0238865066603e40d185d4808f0cf4175804f0246027c14889fb01cd00860598825009a019443f4007809a21fc0598825007618540888199091e214400389ad0be6011c010888480cb04440cc87a101da1a3c092403b80ca040401d887101662094088804d10fe1e844288885036e039402a8a2d037e0db447b80f70cc90196026887f01662094088819901da01c401d88710e721e840d087f905d6175407c8049023e246406286648077222c059882500ca203401d82c30f7d00ee026887f01662094088819901da002c3ee8003007604040dc888d0a8203744c041b98c26130427841018166209439c88650f4100ee059882500161f7439c80630f7e150401d80dd8de618b406e82c50efd037605988250222002c3ee80bd054228140f187f88077013443f8111016620940cc85df130200ec24f888c80cb040400587dd00ca0444059882500161f7439c80630f7e16fc54386f9118a1e8442880dd03ed068e0f982968203002c3ee80ed009a21fc08880b3104a1ce442887a110ca01542ea806481db044402683d910fd0086026887f113a15142478111088e008435a83f511c502ce0058234812f16fc543404d80161f740d1800b0fba) (ReplayFast.packedGroup 6 0x1f6a00dc2a1054e0a1c00d87d50e8a1e1c01387cf083e0154224886901aa19bc0d180110fb5009e15282a10f921e1c1538745095e0fdc06280270fbe0b1c3e38a270e061b343e78449005e286420b402f80aa1124092402785420a943e484af13c61c1437f867502c2229c2dc87cb0d42260449888a50ed20ebc2378169058a19143e3825d12fa04bc100802e80370a9400d878d05ae0b0416c87650f161e8c350895f144d006e00d82a7004e099c065828503960a94411826701960a140e584af05ae0b6444389e30dfe229c350877c804f1d5c1c4886e80370a9415384af083e142438286ff0e060584453861f0d9a0d04517801b004e028440e887305ae1a843bb40a181421d2c3b082c10e92275416b873e8143035c1d2819f014226541cd884e8143028414282650d06211c21140a188ae06f433040278f461e3416082d7156d006e40882d9103a0a4c283877105c60a1428187ad04b209942e2825f05720adc33d812d024e04a4102801b0142009c27b4509944e29a428184fc8a0f035c282c2d90e95140e16682d90ffd13f641382c1101d13563ef82d7104d0f760bf83dd09a913ee3ed87d50e8a1e1c1b887ce89ef2714041c08309a10e4e06580df0725021e1338996810b021c042838089e7104c09244f189e21d8c157882909e601ac44444f583960d5c01f851289e71ff427882a70ec513c644485a90712072c42a81db007e07844d3865c89df168c24685f08747070c15587d486430c8407a83a283871e64437803f0b52070c0e582770a260ef442484ef09e2155c29683d109d713ac3f844f189de1d5c16c82af103911462d4803f0396144c012802d01c60d8409289e504561142277c03f0b52072c4d389f502f2078434644ed84c2251a10dc2ed0201070e276879910de070c10d44ed90de13b43f88799039e087c0d081f889db212443782a70eae1e640e78055043e07fa275c2a70ead117600581e308b913062d48672833716a4437418b8316066c03d429580420a521b0c03f039616a40ed84fb06c110be2d784970c0d0f4601084c080db112c07e80dd03c610bc0f5806c811301c404443c787ea120c35a432b84c200842cf431186ae0f1c26580148193002c1f9832a80a7014c064429581ea234a064c3110bd216842e585cd0b06032414a881680a7160c1e88053055611f623e80750fa911f60e5840680d301a423e416980d205a2050c0690141009e034802689cf01a429f403380d200ca271c0690b85138603486fa825f01a409744db80d21eca26cc06911cd133e0348630895301a4314431d80d20c72037c06900dd128e034869e806301a4018431189520c441a187928027002400981d28623128c25485e90b2616844b187cf06222802263c047034226d417643118b92172c2c5859705920c4420484c183420dea254c5e907a217342e585930b42005400b84310a19128e1e881c1039617a42e685cb0b262744218801506aa1e4a231c0790da5101e03a879887a3164c2d089ab0b9a172c2c985a1002a005c0068347868a144a06dc1c101960e4a029c0530b9617341ae8593100a2742064c6e7002a005c006803a80a7172c2e6835d0b0616542c985a113a2144c4ca854b0bce29cc0e58015068e194406d80e500a60322070c13d01c1036e2e585cd06ba16542d0854b0bce005400b800d01b6106c328844901c10e3600b890c871719642038477069a112c1bfc3e306fd0e1623183d085c3033c17083358e860abc3d6425384a6092c45881fe81e30f8c0cd801880d3217c42280690ea60abc40c8795066a0a9c3e887ed00d709840e580f080d31e541c280690fda01ac15087d1071316a40e58178870b01a43f682a1098e1f42034c069103212a43ca406d8886128c03d823d07c60e12035c03f05421f443ca84570b5207842604069855e1d4c1c6806900da0e241c5806b0e660aac3e887950342076a266c199023d132601f89768657078c19544c783b61e52260c9a70c9d12fe2258199097108962e28224857b171415e442d865a10b2098c443026110de0ca8436889b133c226444f899e113a1f4c4cf07d10f9626783e488ab133c22a436f899e0dba00cc4f5003112f62798018897713c400c44b989ee00620cbc1970031066e0cd80188313062400c418b83160062259c4b90031121e2438018890b121400c4483890600620ccc199003110e621c80188883110400c443f887e0062225c44b00310f8e1f18018894712fc00c449d8982006224dc4bb0031125e25e8018892b125400c4493892600621efc3df0031124624880188323064400c448f892e0062223c4470031123624780188917183c00c44618c2600620c9c1930031111630a801887f3111400c43c78a8a25da19ac845055a0cd43a943438b42152c14a433589520a843f6432f8016078c01c424f855a0aac3a5401980321e72123c35708920f1a060c24f048e01ea00cc0190182093443e81c703f2068419a40c1865e0cd400c882101820aac3ec81c304c2136c12784a2866b00643fa82a110ce0b543ec432f8eb6006415682af0fb20b54410429d8ba2122a082c00b03c6041211ac0f505f1086e2d4827682e309b453d415f80ca079c3e6401f84ca06f41424019803211843ec87230f39006600c875b003e0a9c157879d0fea2084078c1a10592022c175401f88c2)) (q (ReplayFast.packedGroup 6 0x1f1400d87d6809b04543d4804d0749062e0f289da81b310fc24b842f01e20f32026c18b0f820e0c3d881150f520dac1d387a707621eb406b804d03320eba026c1150f5203643e183a70f4e112406b85ab004e1ee4056845d009903661d387a707621eb406c83750e860cec017878486eb045415387a881b30ec43d681150f5203641e6831706ea11241b54375874e1e9c1d887ad022a1ea417a836b854e1d0a17ac0d700a213ca0e8c5ab06b2037c20c40d981b20e9c3d385ab0f7a036e1ab836a81b30e9c3d3818b0b5604542a982f50e62155c0f7803f03a208a406c83c301b60fdc1ba418b87620b643d64169831612ec25c849d02d10136005804c878f0fe41e343b7839607ba017c0d7005d0e0e1c187b68763045415287a8875f02fc3c2438387061e9c1d3c11512110e0e3c287bd070602bc0e585a9050a007c2cd82670ca603943d84383822a1ea43c2838308ea0a9c15082a50e861e9c3d687bd039616a41c483a70de618b4205834d0a26166c2808ad10ca507d620781f501e50e0e08a87a907060e9615087a687071e141d281150f520ebc23f85e50de60a9c31687b10e86196420587bd00aa112c0ed87b9069a00fc1c181e905a10ebe41981150f520a943d643a5874a1e121d3c2c105ae1eac41f8766874b1ef429e81150f520a843d385a9045209da1bfc05306810de611e81b486e70fb4225807300a2058c40a812482cb059403d437184c20b2208ac3710f621e1408a82238342088a026c3f3087601321b8c785004206843de835105310d2613588b4866b103c11d43098872261208ac11505561eb208ac1150f610b86560844682eb0fcc1fb858f0b5609841ed828501ae22b41ff40d98382036208ac7ad022a1edc0ba87a70892081c3c241158f4e1eb419a87b100ea1f0c08a82e103ce0c2432980c3010e1ef2184c26106121e12170c3350f0a076c3de4115866a1eb403a87c309da0454192823d063e0bbc1708433023a0a441a48a330f0904563d6833504c201d43e185b1053603d43de85a9022a1c943c2434984521e121a0c5a1094101360f1804d118605cc22a43138912263a174c3ed095e0b2a147c447099901a602e805b04ba01a211dc46103160cf2118c17d0c9a1a82111c31305d6103c4f441a98ad202f445f40878b9216c42d282e304c20a141438115038208c407a803f0536026c195808704160fdc1fe81a5035208ec2458015068611320d4c1a5128206a400a8343089a124a0d2c54b0a8a00520c4c74f0f01059e130844111e1058e03d823d032e0dfc09183670445026e13088ec804703e4130809b00b2008c25a40598b561302011c09b0046035c203402382ce026c02c80f904c20a14011811d023e012c22480750ce60704346409b89da1e9202cc4ed01f201c413080090186026c08e811f00b211243d280750385026e0388163013504ee3ed819d0f9d023e174813b0886023c07e82ab06661f3a09dc2e9031204ec17480fd051e11b446441898342069209dc2e901fa0dca047c2e90b6e03f4493827b069219ec40b8341005a00ac02480fd04f606d42218823145a145c09d808f070e26c41db83e903110d261a482e8868316dc07e892704f60d0433d8349834226d21a0c27b01fa01245588120866709841d843098b4a2972183c0c511f10bde2d58a7c85d321dc0ce884a853f16ac416429383be06f40fd42898b7e26ba13dc29f0666013c1bc82a2839b06cc057802b04f619ba0cfc197031201ea0cec0550641066e1fb834882ff084c174416987c601ea0b0c19707c600620a6c1a303c20cba097c12f054e1cfa097c2a10ed2009c1528765025e034c06186630ee61df40f081da825f1dbc0cc8773017f112c4ce40a191ae02841b487270d2a170426740a18bea04bc05f40278542006e050802700360c0417b8040825f149c1b481298c6e128a050c02700360a2c050830706120c0417b84fd095e16e423d81290d8e1b2446b88a7147a15ac2ee412988f612bc04184d1025226840ce41298b721bb42b985dc808304a41608040825322e43ff40278f9e02843ef815d0faa1f6c05087df0b72006c2578401007e04a44bb846b0a7a177414582a70dda009c4d0895682531e1c1b882a70e89028600d830105ee140c257801b05ee0c0415382a1051604bc36381290d4a0a2418383090f961c5426d84a90c4e00dc3e785fb0d66187c380814d07da0f5c271857f0e4e149c27080a0829b1f6c01f87d509f6190c4bb412f895e26844bf842706ce140c013412987ba140c0a687c881cb07344d340838106134a013c7d50e8a1e1c3e780e50fb5006e15080270f0e0a94153801b0e8a04bc3ef87c90252171416387c682530a840138787054e1d14152801b025e1f7c3e484af12da285c38186a50d8e187c378812908ee053616f8768825f0fb425785b913c611d450b87030d4a1b1c30f87cf08061344378805511a104a61f686250141009e152801b004e04a450b82d9025d04a615282a100360fb425786a50d8e04a4097896d0e06187c37883690d2a189c050847508ee13543c0412f8b72171427e4129854a006c16c80268143101420184d1074e0532013c3ed095e1c7c409815d104e1dc417182cd08ee1eb43ff85c504ba289c50b89c50e0a1a940bf8161080a02ec034401b8036009c2d5819a804f006c15087d50b4e) (q (ReplayFast.packedGroup 6 0xc74120833081d3008c1968aa10dad008e5378aab065a1b5c011826100421e4c16a80e9047a07ac14a82990cb608e412240e985aa1e4c53780211556098419686d705a6068c32d839903ce03ac07e82990f360bcc18480af01ae033c3cc800107da01d40c9837d00fa02cc2ff860102c2060423b80e90cb212c435286ad13421a2c4f88331048200da184ca6f065a1b5c55582d305eb098415942d5955629bc1308009065a1b5c06982b38f3e0a762d48457050906460c880008507013c04f857481a30344000420d85aa00020cec35b067d00462d38357002203141fb891e8263110c0058130832706740c982a10fc1082e02381a1007e00841b28995080d067642a819d0ec6082c1578828841722243d284170ff906be2488000833b1ff43d28889033a21520c9c4f10f4906260c9800082d306bc105406b84ca22d2020c3570b4e112406b89390611003e2d38a7d10061062000c765008201ac39f83a70ed200043bb877d0396003c3b9406b80820e9c3b482a700d61daa039c07305e904be224820680831dbc02082ab0ed1010602087648233035c157856282070fcc24f404180021ddc2d5877d09ea1dca000c1890ed200043b6826300821dbc03a82a50f061d94233876a808301040b4873e80830104000c1890ed2040c3c08119025e1dac106873f00021d94035c06b0ef9083609782830ed505a609784050ed504be0c4876908020a9c3b2873f0efa00fc2d4836107120784331870b0ee504660c487690206100408c878300ca04bc3b582a5054e1dbc3b2873f08c21df401f81cb0ee608341298355089605a414e84a6825f04643c181890ed20984141873f055e04bc3b7428383121da4200876503420d843be412f866a1d9208cc1890ed2040c3c080750ede046437f88a7012e20ca026c24d009904660c4876908020a0c3b58119054e04bc04e87650e7e1de42ad877d071211041dd84510cc50a0e3b281030f0216fc159877c80830abc0c480410ed104c602a814d02620f4a0c4c2ab074e1dba0bfc0d3009204920b3c261004203f40b383990506030c06983fa823301940058783025e1de2081c1030ed60a941d2876e82071d940818269061a119c3b780750f05040e2ed817f0ed21dc42d28189055e01d439f878300ca0a943b2876b034209840b88a5d0232198c05981bd020606c40dc843482ff09d43be83a702fe051c3b2446380e20dca1d3c3a70ec9101613d8764847720bc3d240b1855e1d8200bc0170475001605e80b7017602c415880050cf10fc61f880b1080900061578000839f073c114879e8477005400682af0cfd084e1a58822838f084c11d404d838e01320fac21303e9116e109846281830304026438d84260e32009c2130025082e109820a81e7084c07941d584260752116c22d009906b610981ac828f051c0264439842628ca1ecc3d90099018e031804c886b084c4dc421984320132124c2490099019e10980668867084c2ab421f843e0132217c54700990936126804c83a7084c0e942558426095212bc21304ad083e109820e885b153c02642ef84260bba178c21305e10b6e2a6804c84430884026425184a2013216ac2db0099078e16a804c81b311840328497087e078c45780d8884f104c19b818a8843110425d421b9492086a19ac461062a28c419a85368447088c427439b885a01320c3c1cb04c60a1203cc079030e10421a4c05503c6002c0a68131096e0f4a1a0c31d0d7a048e1e48082813f048c04f8124847701e418c84630475091e2d385990736091a0e1c1c30fa90c262d380d7139610d420c42e3815e1962046c2e3009901663a080590eba1d4420b874a80b30cb436b824f0e8a16942fc8059065a1b5c127874504c20684083405980b21d8c19686d7049e1d14046875085cb10bc3b1806508420b643a5842f0b060a943a382610eba0d0421082e505b21b5c3a582a50e8e0c242d282330e12072c2cc80a5140619fa184c42708420984219842f0b06169424684ef02ea167c29783490aaa2514354830911c2158a1a4c17504660d242b1443385c61082217c42100b21412213c48b088a1d8c211c0590e9510863a2824f113613a43ae8751082f088c1a843af87aa2892189c5a306250d3e2d481cb1525073e0e7804c811b078c13081a1029a0ebc04689b501162a9c33f405988b60cb412786d7054a1d143a380590eba072c1198563069e1d42203c3f307ee066c17682e7069d0f7e0e581ef0ea10f761578745054a2aac09d87c4838f071c0db43cf814609ca180c487079d085e2dc817d095e27e2034c3010bca1bb437c81510c4601a410b43558896067c1aa83df070e006424e823c81e311842e8849b01e10d2e157875c8347068c1a543db838e01321e8c7410f461d941f685410d550f3e1e784930d710f3e3da848f0dc10d461a882c885670f4401081a106a20aca0ebc2a50f91028625788d713421c9c0eb85fd0af215dc05084208617131c0d0830a876311d42ee4335893a0cd2161c2c300990ebe1e7829881e303c423242dd85ba01321d3c2ad05421cfc13d876a874b0a8416c876883af12b44b44121902e13242d385ef0a8a152c37383f5024207bc40b412183ae142c20d411f823e295409043838b320fdc21a850e86eb1fac1b5c27b0f250cee44d8a4d0e8904462968110822b21ac01387f08037) (ReplayFast.packedGroup 6 0x54c0004209892a0002102c487000106160c28000819b0334000418d831a00020c7c18f0001080e162800084030b7c00041f585ae0002067c0cf000107a62f9845483bb17cc20441938c1a064a0eac603032507463038192839318140c941c7893a064a0e2c461032506e60dc8192836313140c941a38632064a0cfc3170325065e192819283170c9c0c941878986064a0c0c1c5032505f618a819282f70c7c0c941758c22064a032c0650325059e2e8819282cb173c0c941638b5e064a0b0c5b10325057e2e9819282b309ac22f415183ea09320a7c587070500ce00480328293011c185405b80a6016a034c02100d105162d083be803b007418740ab8b5602aa035c5a900d5050e2d48186828300fc38540df81be0a7a09fc59502e904ee2d4823282130abc084412d80ea0e8a084c2a70fc902ae1c986a88153042405480aa8023091c0084047811e011c20f82ec8067031401941278936064a091c48b0325047e09d878682370aac1ee4113892e064a086c449069103c605f884e81df062c20940ed80aa110c13d87f705421f6c0e4817f066e07fa06dc44b00a2065c092402980520e0206cc501038224a205dc87b004e1fea05cc5a90a260a141a680af137d02c607a8660813b16ac1fa85cd065500d601a8000813309a42eb405b89de152c2a2805a808b03540228125054600942c4841c812f0a841ba409383d602ca048c0cb01be199a041c0b1104d01de3f887f30e321d1a039c4b3084101be0f081b080d30a6414d81eb02c9017e0cf844108210176339882280b7123422385a302b5010e1d1881c80831e6c0138788806b04f41804031824a047421489c0802b1f9403a87f0800b1e4c011878d05b21e8c0f182c10f16025c37688d7002a00143cc803100820744010803500861e6c06482970956196c0af81e70326284c3d74043883e0e3c32d81590f3d0106130858f0b2a0fcc01a838f07fe0eb43cf403584c201cc15140318f121e7c0028799008200661538740802b00143cc8031000a1e6400a843b0f2500563cf80230f1a0b643d180050f32006455d8741054e1e243cd82170326113c1c885b104c21adc2d5803f01b607bc195827f08ae17443548014806703d408f403187f21e4a00ec3f3087622a200cc00105ae008c3c6400580461e3416c81e305ae0b043d180010f16001408583d10f3600643c980d9003217cc05b85bf08fe05f40a584e503ba237c37c864b0c5e0a9c0bd81490f120f2402d805d04c220dc35e80eb0c66010c0864019816e16fc23f819312620a9c51184e50dda0fac2be86ff02a20af41128793032624c437c862f0f36006421f8305007e1e7a00cc17d0292051402d805d006600c411840058f1a0b643d182c10f160b5c00081e30032052c37688d702a21d0423f878d04ea1c343c780910f3600740c9845904fa00d43c482b104c2186433b864905460bcc273807d04be0c740028209044900d60a586f30c5a1bb446b809d00ee12ac5508068803b1e6c23f814b0de618b41f886f70d9a1be431186ed02a219c43a085bf0e1a1e3c2f9811b0f120974049803505fa0bfc00e82bb025a017c45984d10106050c09f8141095215ec1d484e709b208542b7852a80bf17cc1e486bf044e0c7200ec47f02961bcc31683f10df218bc37b85bf0e1a1e3c10182b5040a01bc02f83ef0b8e114c36f801d0171017e1e486bd0d76228c02f84ce80df1b3423f870d0f1e11c404186cf09b2017e05d805e806b097415b82b9051a080c100812d024e00d432f863b024601ba049c25d0516055c07782b70572191c31c8201025a0d02048c47f02961bcc31683f10dda26840a885bf0f1a1004386878f083e0fb44d7823b080602ec1a680910f12097436f84f90f3e16a428983c306ce27c414582b70406024a048c275050e098441b82b101d619dc212869906d100663a0878d05b21e8c160878b05ae000423f81e311ea00640c989310dda1bcc4d0862d01221e24130816705461e6c03883730f25024623f89310dda235c03b84ab013a1bcc3168793089601a63c985410ab611fc386878f0ade053c3cf80690f3616a401f81b307da2a8a00cc2d905ae078c23087a3000211fc20081c70f221bb437989a10c5a02443cd85af092e110400c84bb076a129c0788792812311841f684030f3e1e4c1a68065007e112c1b98163079a071419e822b0165023623a85e4810f02bc067865908ee0002011c79f1556021c19686d714de00042d48261019e0a1414e802305562aec23e81930b621ba41be821d00a21e4a043c023065a1b5c5508023065a1b5c55e8023065a1b5c043844b0f25021e200879b0046113423b818100ea064c1f6809914de2aac130832d0dae0df4028809109ae0f5407486f306a6267c13082f5046a1e2c49a87a30b4a023404381d5050903a631680ec8123014423b83ed04c21b24353838b080602bc1a68381012208741594099804629bc5558261065a1b5c15782a50e1a0d9c074879b05da0084225844903021e6403a847703260df403e81610f1602643d1832d0dae2aac537808d0f3201d40c9802100460984089829b05e6090c19886870f3e1a9c17180868227044c043879e82c30d9c17c830301d607a44f882cf13421b7204cc47707da06042df883f0c422afc37686f90962268434589f101d6026414d864705e6)))) (q (q (ReplayFast.packedGroup 6 0x84e16d8022828f051c01141438286008a103c8a9004505260a480228283050401141ff86a2008a0d2c1a5004507f61bf802283f71324011414f829e008a090c121004507de228802280a7014c01141f3878e008a036c06d004507c61c4802283df0c4401141df8642008a0ecc36100450756240802281cb039401140e381c6008a0e5c4c7004507261a18022838f0dec01141c183fa008a01fc03f004506fe0f98022828b051401141bd84ee008a0dbc1ef0045037606e8022835b0eac011419793a2008a09dc13b0045064e1e0802283230d7c011416f82de008a0c6c9870045062e1ae8022803b007401141858636008a0bdc2e7004505de4ca802282e310bc011416d8a8a008a0b3c513004505960df802282c707040114161916e008a0abc35b00450556216802282a7152c01141518396008a0a6c5a9004504fe2d0802282730d5c011412f8b4e008a07bc12f01ed04de26f87c8825f04bc08b408981120f62097c0230b4e04943c34029838a059c01440998046169c1fa8098824b008c01084170291045e0928117025e04c600f8004825f1d041ef8022803f008c06b803f0b4e26540e58389003e0d1a092c1170e8a1e1c01180110f9d046601183db049a07fc11e833c822f008c52582a70f120edc3f5403384f610f41cb80fd00660e6420640f18f0e1f5c07887ce821f0f9c25e410d818a03d414740f782361f22079c26b0cb503c619f8443026200b4060403b85a200ec197823703b903be0b18167030e0742060c05501820492076c79904f61fc206fc2ad00b20cea061c36f035a064a060c9e5081e03ba058c157096225fa04dc18d030a01ea02cc16100b1018607e8a09119229e4030819706f100be0328165005d023e1f184be809f07140cc817d067a05840a9845b02be09a4485804f005203d409b408787b2071c25d4061831605da02ec191019e02fa027c16102be013c0bd8119057d013e0af8230800f05ec003402f83720722011c023005e046c411403b8a5e14b4168402f80461f6c15087f700461f6c156879f04f61d72014c1270209008e011882300520b644434029805221bc0118823009e1d74427879f084e00ba014c0231046013c3ae884f00761e7c01480ed026100a602e84750046208c027875d03ea078c3c886f70d9a089c379862d0dda268433882c11016213c02a87f7080221dc01383ed010e019403084f9011e1b8c140809b13b603bc0f2811d01e603ac03d80a913e208cc1b383e10051026e19b8150811f097402a81b713ea103c19b81d902aa047407589f1051a0bf401b405d8046208c427879f03c60174027875d011e035c437847f015e1e44379862d0cb221dc06980c3029a1982047c0231046013c3ae819901e21e7a02ec02303ea208a027c2a70fee00ee3cf83710046088c41140238182026c1968023027a07dc196803b0f3e098c02e8216804707dc2d2832d00760174109826102c2008c52e808f00760cb410982610b4a297402e8197031601ec027829303aa1982047c29b135202c201dc03b01ee16ac04d832d054a008c10987f701ae098406f813f025e058453e841b06c61b8c1ca80f5060e043c086829a8077026c196803b054a008c10987f7040e0b8404740f781ee0d2c22382a50046081c3fb40f7865a084c3cf809b01820cb406b80f70bb60a943fb826105ee023c371813d01ea2b04087c16102f60a6a086c16d027103de443848909322a3401d85830f3e035c2d5884f025e01542248065021a03dc47989e50151026e1a5810f065a090c3cf81df013616ac0b881f681370cb4121810f0f3e01740ef82a50fee05c404d80f901ea085402786e305920a440fd409b8536026c0c581170ae208520b8c28514ba06f433080f502e2026c0f881170439077e01081f6823306b414c410f84c207da060c79f018207dc11485ab04c229f408c81df021e08b410c8a771481030606081f7854a1fda060c247065a01740c582130f3e03040fb424784c20b240114243819e084a08bc117031a1f4a120c6a306b2285442741db84e209bc3374113807e019413b843303720594080811305d906760e4833d030209520cac27b0f4501a60ca8068826705f40e2833c81071e8c0ce87610266020a0cec8530f46221c0ce81db03c2090a0cec853110e1e8c02a8321046904460ce81308107221c42987a30ec2090401f85a903960d3c2898277010607e40fd824d06ee044421942438b520e240a08682826706840994241855a1f7a01dc11b0ce60cb44438023054a0abc211803b025e1fda01dc67300460cb4157842301ae148c06f82f7037a00ec0eac0f50665032622e80c8821f06f408741138226058c0ea423182c208c211ec04f033f068c0cf807a8477046c4f042398ec204ce15387fa82130424099874a846b1fec15087de802f005c373423382ce0594546422b8b5200fc195410582c205f40e8401980321e22081c2a70ea1034644a8786812b10ec082402980e2104c11e802901290326081822b019102b606880ac846305ec0e441af81a206bc20a419382be05ec0c9410587e6040c064810502e607a625281e8845705cc0f4422587da100a066c04b019a049210bc17b059108562c085890796065c03d413d827a0bba0a9c13d05e1039e09e80e680cf04f40334137827a04da09cc13d027104d609e81348003) (q (ReplayFast.packedGroup 6 0x4fc05481a302e60742000c0d1000e004401387f10ff61f1419d80330fe61fac1f6801f08260e6c196800308ea015400c85410dda1bcc13c89a10c5a0f141128659069a02bc08e80eb014e27c40008367010a0e041dc83e880670cec015c0230fd5009e0088235149a0cec15080270fae1f3c01980070faa11d400f841300ca00fc02a80370f22150437686f30dea1bdc4d0862d0c3a1b3411286590162089c015403780aa001c3ea83ed08ea007c209832d00ca00fc10187c70b7e052c31086ed0de61bd437b80af134218b430e86cd023a089405880eb069a27c41b3836902020e0434d855b07aa19044ac81830a820202019c04d0f9d00ae1a680af023a03ac4f88367005300dc0808381047e0eba013c2a10676107c078401f80ca060402c40198a820232008c0070022006200ec11b0d09004600882d90676007c3e280970022001c068833b003e1f1401387f30fce1fc40e482c704021f8c2b486a508b2015425783ed13421bc455c8367003a03ac1eb84730d921b2c35380e90cb206ec1f440278046025a00fc027054203c200ec0a106d215740944011800e004400cc043021201d43f2878d004e207c01188168023004400c800500370534003803f03b207c40a881e503c2059c209834502fe050406980e30092113420780fb0239006600d853d000e00642758239029a00fc0a88167069a16e41d886f30c5a26fc05c826504ce0d140fa8141016e1d4200dc005002f05340a881bc8023001c008841f01a20cec011809701e1004600d811501760574191400f812e1f3a005c03f0075001e005802b001e001c0088021025e09840a78053019500460108053002e04bc1fa848908f207f413680110739002e00b81310015004606a82408017001c005811b0241002e0038017001605d40088447033200f402d4011800e0b64005801d0022003e3c9800f000e005c09c8449036e07240ea831307190046003817500ca003c0298017025e00fc00f801102ee0b1c10082ed028a00e4033810107ca08dc21b81b9033e01ec23481b103a10076003800b02ea01940298017025e00fc21e805705b20074014815302da11a4244818701de22f405684dd034604d2014c065001e001c029812f007e17c44a5849908d206e401781690a75002e0038017001612342238095088a066402d84b900e60c4c1d982830f25002e0058041002e10f40648793001700740038017002201a40b68045002e007c029812f007e002c02b802904e605940194069802e0044097803f037a06fc0cb8431005201163f58027109500a600b80c5087a002c0144033877607840ee822f03f100a6357807903d100761638006801f073c003c149015609d40158991029200ac00e801702fa001c2238029038a0664017833d031606bc019804f01ae003a019c017005603dc0444007829200ac3d1801d029201ac00380ab02fa019413a8017005615043c5889704b61be44628097089206dc00981a7039a196c10380450b3a01a2003c17d025e005c0198065007e09a404c815f000e242c07a80f9018605aa035c14901ee00ac3c9405983ca071a01ec127090612ea00ec149003a02ac13a89910057005c0088046803b005c0a48195029202ac00b827b004216e400e802b0a7a260437688d700b2111c0868199008a00f202cc8d7025e005c019827b0f3616e413a8021007e1c9c257855b048a040416582ed07d611240db818d03a500ae00b81fb012d00762dc8149025e005c019827b004200fc00e853d02aa05c406c879b0e5a1bb41fa88d70056111c086818d007b056432d402b8b721c9c257820d0ada00f200ec149002e09ec08b4017803a02740358059002e0aa4015805304161e32015c01d00d6014c105811702a61e4c04e806b02ea00740be802f05ba005c13a8053041604e40db8013071a132c100802b01c1032e0a9816d0a29005e00e809d00d6016401f80cb024a054c0b68016824b00740ad806a8197014c105812480d702ac00e812f00d6032c12740d98a7a05540b888970e5a02643c5409d803a0364029820b09d2058a00bc017013a0abc3e44163803a03640b1816d02a6014c105803f0f0e02743964163803a056e029820b0f0e053e029814f042d049616c8786822f07ec3c940d9803a04bc0358423019704943a0406b855a02aa00ec01d022e226c03280cb01b21e4c029812f007e05dc0a881bd035a05b40c583f5112201aa06cc0650f9e032e097803f036e032c0a080d902a2066c0f681fd04ce064a065c1b703f604e436a83f5099607f401581ab03b60f3a00ec149003a02543f58149003a0a9c1724095891a04bc0fd81f307f207240b6815a81231fac15087ce803b052410c82130f2600fc0e480950676058c00e80270322032c0f7401d8122007210cc21302a20cea109c1b70ea205240db8213055a1f3a109c2d90211073e10981fb028e1e4a0c2c1e10689032606481848293045c0558895054200443f54117913602aa07bc1fb044206da035c06b068902ae08b80ab01ed044601081488157044409781fb036e03640a081cf0336085c055853108650446010812f02920012011c1110045085e11580228227044c011405b80b6008a05cc0b90045011e023802281b30364011420b8416008a008c0110045003e007802280d701ac0114215882e008a026c04d0045) (ReplayFast.packedGroup 5 0x854004ca5109d21d12000c00b000a0004004800b05b2014c09f803f028e054400b81ad02a605b400780650246007c166820f002a006c1a28141001a121409381d111420ca4087401b80a604fc44881a4802b054401f826500dd003e004800b000e0b640218075102e002400582d902a206b409f8141021227d40bc81848017007406880010012080409f833b03320244003803f01ca112c02a80bf013e039a004c00f000a0024032800f029a0004003803f02a2005c00f8167077a002c0ec81f103c20d140a0802d0045002e000800f0012042400b814d007e05440b383bd038a078c089824b004e10ca004c00f000a020c0078017029a054401f8167077a14f400080070b72005409680090fe21f9423f85dd03c610cc379862d0fd6002c015810b00ed0026003812d002e0a9c004842303b207c40f08ab30cf6050c01980e28013005c00d847f054e05340a8803f02ce0ef400381e308660e8412986d9005613fc081816107ce002401280e3033200c419c84bc805705340a8803f02ce0d3400b80070282002c01581d903e207841cf402b8eb20fb4420401b84ea001c0e14015801e000400381f500360052011c05f0436038a00dc007003601741538422801f03440118035001e020c0038001067608ec1508199038a1fc408c80bd08fe1e44379862d140a00aa011c0d10106001c01a812d13c200d450085b9006a003c003800106760a84026802308961fc42a087f3006e11fc1f685e2806f001c05780c1016900d63c387cf0fbe1f1400781d7000e1f5423f8001065a0cec026812b0f92066400387d5017e031c078400f801e0342013c19f005d00461028209006a000c34e400f8022003c11d87ce803704b440b400f8022003c19d4011803a000419d81890896015404f80cd07a605941084001800229c4013800100360424166814d0022001c0a38151002e007c21c81f1035a054c0b681e1068a050400681f701c6113412b85eb114203ba015c02b0fe5009e0008a71003600040088065003e04240a6803f02a2059c00b800703b207c40f08345028207dc02480e3089a009c52e8263006704f410f4027829a00fc0b383bd019e026c08e8a490856040200dc01d0003000416c8001000a00040a68007007e0b040a880170036059c29e834d03ea009c3f887fb122a01fc3a34027829a00fc0a8816703ea005c003853d010611ec2f284eb0de618b405c826504ce0d140a081028003004400080330f121f143f5802701bd00ce1508032804f009c10040338022000410080d106761f3c013c01f082604fc0328007007e03940118055004e047407380a3014a07f2013c17500a6))) (q (ReplayFast.packedGroup 4 0xe00480010022003c0ca800d04f60a1c0038003009e03b43c9800b0826150400d83c50f360fb413c400384f60a1c00380ed017a1e4c1968003058609ec0058413003600540e281330896021a00ac79b05121e2a007c00900020dac0088001001209ec003800f00da00340ca8799017a11fc49886f30c5a28143cd400f80220024000800f04f61e8c13d8287000e16e423d80ed017a18841f582fb105d0046008800906d60002008c009000209ec00b87a3001605f40c7827b065a001c0068015038a04cc106802f04aa00440474015831e006c00a8475001605f413d8021007e1e6c1f6820d0032150437686f30dea1bdc4d0862d0c3a1b3405889c7044a02bc1a6801d0096047407580f913e201ec1b3807d0051007613d803f003a162413581d302cd007613d802105320a6c0f380f50cb5006e2218060802f002400081950012063c000800f002e112c066801500da16e413d80210f36006c2a089810dda1bcc4d088d70c5a0564231865b04da0a8a00dc27b065a0084031824904a20a8c07f80f2802f16e4004800104f6001c00b8475126220bc37680fd0886235c0e0401780020056143800701d9003e0048001001b09ec3c340098012093c09b400b804200fc0c080928013002c0008021001207fc0e581a105d605ec045400b8002) (q (ReplayFast.packedGroup 3 0xe1c01680e68023008401f82eb067a09540f5822f0165002e00682dd0026014c09f8021050e001c01f811f002e05f40ba800b020a104c00d819d00e20dbc1c2825904d600440ab816f036603b40d4879a802f0b1c0068287000e00fc0768477017a1e2c2e280170cd21a944f3840b03660d340b74017801a008401f82e9002e1e6c07e836c802f0034010803f11ae0ba40ac879b0cb6012c0da40158402000a009c13f004209b400981fd037a0ff40d2401183a60d140b740038002000c00880010006003c0024011801a0012007c261029a00840d0811102760374083400380020024006800313210036023805503bd) (ReplayFast.packedGroup 1 0x300020014006800e8007000c0008009001a2642001c0010012000c00a800d0f26003400382dd0026002c0cc844b088a004402883e301b6))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2368967 : (runProg 6 (evenMask 217) (s2368967,get4 s2368967 0) p2368967).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1.H4 := by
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
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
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
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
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
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z404 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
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
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z568 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z694 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z697 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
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
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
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
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1117 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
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
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1333 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1342 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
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
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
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
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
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
  have Z1606 := (m.sepC 31 (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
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
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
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
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1931 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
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
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2027 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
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
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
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
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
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
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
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
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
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
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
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
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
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
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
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
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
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
  have Z3895 := (m.pairC 2 0 11 0 (by decide))
  have Z3896 := (m.pairC 2 1 11 0 (by decide))
  have Z3898 := (m.pairC 2 1 13 0 (by decide))
  have Z3899 := (m.pairC 2 0 19 0 (by decide))
  have Z3900 := (m.pairC 2 1 19 0 (by decide))
  have Z3901 := (m.pairC 2 0 21 0 (by decide))
  have Z3902 := (m.pairC 2 1 21 0 (by decide))
  have Z3903 := (m.pairC 2 0 25 0 (by decide))
  have Z3904 := (m.pairC 2 1 25 0 (by decide))
  have Z3905 := (m.pairC 2 0 26 0 (by decide))
  have Z3906 := (m.pairC 2 1 26 0 (by decide))
  have Z3908 := (m.pairC 2 1 28 0 (by decide))
  have Z3909 := (m.pairC 2 0 31 0 (by decide))
  have Z3910 := (m.pairC 2 1 31 0 (by decide))
  have Z3914 := (m.pairC 2 1 32 1 (by decide))
  have Z3916 := (m.pairC 2 1 35 0 (by decide))
  have Z3919 := (m.pairC 2 1 38 0 (by decide))
  have Z3920 := (m.pairC 2 1 38 1 (by decide))
  have Z3922 := (m.pairC 2 1 41 0 (by decide))
  have Z3924 := (m.pairC 2 1 42 0 (by decide))
  have Z3925 := (m.pairC 2 0 47 0 (by decide))
  have Z3926 := (m.pairC 2 1 47 0 (by decide))
  have Z3927 := (m.pairC 2 0 49 0 (by decide))
  have Z3928 := (m.pairC 2 1 49 0 (by decide))
  have Z3929 := (m.pairC 2 0 50 0 (by decide))
  have Z3930 := (m.pairC 2 1 50 0 (by decide))
  have Z3936 := (m.pairC 2 1 61 0 (by decide))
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
  have Z3958 := (m.pairC 11 0 61 0 (by decide))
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
  have Z3974 := (m.pairC 13 0 49 0 (by decide))
  have Z3975 := (m.pairC 13 0 50 0 (by decide))
  have Z3978 := (m.pairC 13 0 61 0 (by decide))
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
  have Z3997 := (m.pairC 19 0 61 0 (by decide))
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
  have Z4028 := (m.pairC 25 0 49 0 (by decide))
  have Z4029 := (m.pairC 25 0 50 0 (by decide))
  have Z4032 := (m.pairC 25 0 61 0 (by decide))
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
  have Z4048 := (m.pairC 26 0 61 0 (by decide))
  have Z4049 := (m.pairC 26 0 62 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4053 := (m.pairC 28 0 35 0 (by decide))
  have Z4055 := (m.pairC 28 0 38 1 (by decide))
  have Z4056 := (m.pairC 28 0 41 0 (by decide))
  have Z4058 := (m.pairC 28 0 47 0 (by decide))
  have Z4059 := (m.pairC 28 0 49 0 (by decide))
  have Z4060 := (m.pairC 28 0 50 0 (by decide))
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
  have Z4073 := (m.pairC 31 0 49 0 (by decide))
  have Z4074 := (m.pairC 31 0 50 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4083 := (m.pairC 32 1 38 0 (by decide))
  have Z4086 := (m.pairC 32 1 41 0 (by decide))
  have Z4087 := (m.pairC 32 0 42 0 (by decide))
  have Z4088 := (m.pairC 32 1 42 0 (by decide))
  have Z4089 := (m.pairC 32 0 47 0 (by decide))
  have Z4090 := (m.pairC 32 1 47 0 (by decide))
  have Z4091 := (m.pairC 32 0 49 0 (by decide))
  have Z4092 := (m.pairC 32 1 49 0 (by decide))
  have Z4093 := (m.pairC 32 0 50 0 (by decide))
  have Z4094 := (m.pairC 32 1 50 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 38 0 (by decide))
  have Z4104 := (m.pairC 35 0 38 1 (by decide))
  have Z4105 := (m.pairC 35 0 41 0 (by decide))
  have Z4106 := (m.pairC 35 0 42 0 (by decide))
  have Z4107 := (m.pairC 35 0 47 0 (by decide))
  have Z4108 := (m.pairC 35 0 49 0 (by decide))
  have Z4109 := (m.pairC 35 0 50 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4115 := (m.pairC 38 1 41 0 (by decide))
  have Z4117 := (m.pairC 38 1 42 0 (by decide))
  have Z4118 := (m.pairC 38 0 47 0 (by decide))
  have Z4119 := (m.pairC 38 1 47 0 (by decide))
  have Z4120 := (m.pairC 38 0 49 0 (by decide))
  have Z4121 := (m.pairC 38 1 49 0 (by decide))
  have Z4122 := (m.pairC 38 0 50 0 (by decide))
  have Z4123 := (m.pairC 38 1 50 0 (by decide))
  have Z4129 := (m.pairC 38 1 61 0 (by decide))
  have Z4131 := (m.pairC 38 1 62 0 (by decide))
  have Z4132 := (m.pairC 41 0 42 0 (by decide))
  have Z4133 := (m.pairC 41 0 47 0 (by decide))
  have Z4134 := (m.pairC 41 0 49 0 (by decide))
  have Z4135 := (m.pairC 41 0 50 0 (by decide))
  have Z4138 := (m.pairC 41 0 61 0 (by decide))
  have Z4140 := (m.pairC 42 0 47 0 (by decide))
  have Z4141 := (m.pairC 42 0 49 0 (by decide))
  have Z4142 := (m.pairC 42 0 50 0 (by decide))
  have Z4145 := (m.pairC 42 0 61 0 (by decide))
  have Z4147 := (m.pairC 47 0 49 0 (by decide))
  have Z4148 := (m.pairC 47 0 50 0 (by decide))
  have Z4151 := (m.pairC 47 0 61 0 (by decide))
  have Z4152 := (m.pairC 47 0 62 0 (by decide))
  have Z4153 := (m.pairC 49 0 50 0 (by decide))
  have Z4156 := (m.pairC 49 0 61 0 (by decide))
  have Z4157 := (m.pairC 49 0 62 0 (by decide))
  have Z4160 := (m.pairC 50 0 61 0 (by decide))
  have Z4161 := (m.pairC 50 0 62 0 (by decide))
  intro h28 h52 h56 h58 h60 h64 h94
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u92 := (R u28 Z1394 28)
  have u30 := (R u94 Z1500 94)
  have u37 := Z1871
  have u101 := Z1872
  have u116 := (R u52 Z2647 52)
  have u51 := (R u60 (R u56 (R u52 Z2652 52) 56) 60)
  have u50 := (R u60 (R u56 (R u52 Z2658 52) 56) 60)
  have u36 := (R u60 (R u56 (R u52 Z2664 52) 56) 60)
  have u20 := (R u60 (R u56 (R u52 Z2665 52) 56) 60)
  have u120 := (R u56 Z2859 56)
  have u57 := Z2912
  have u121 := Z2913
  have u124 := (R u60 Z3052 60)
  have u59 := (R u60 (R u52 (R u28 Z3061 28) 52) 60)
  have u44 := (R u60 (R u52 (R u28 Z3072 28) 52) 60)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2368967 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z4052,(R u1 Z5 1),(R u1 Z5 1)⟩,Z1025,Z2117,Z3257⟩,⟨⟨(R u7 Z342 7),Z4151,(R u7 Z342 7),(R u7 Z342 7)⟩,(R u94 Z1332 94),Z2349,Z3610⟩,⟨Z535,Z1566,(R u121 Z2523 121),Z3883⟩,⟨Z774,(R Z1867 u116 116),(R u121 Z2930 121),Z3978⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4072,(R u65 Z63 65),(R u65 Z63 65)⟩,(R u94 Z1120 94),(R (R Z2191 u44 44) u59 59),Z3321⟩,⟨(R u65 Z418 65),(R u60 (R u28 Z1398 28) 60),Z2377,Z3670⟩,⟨(R Z596 u92 92),Z1594,(R Z2644 u116 116),Z3910⟩,⟨Z811,(R u101 Z1901 101),(R u121 Z2977 121),(R (R Z3994 u20 20) u51 51)⟩⟩,⟨⟨⟨Z141,Z4100,Z141,Z141⟩,(R u56 Z1191 56),Z2256,Z3390⟩,⟨Z467,(R u94 Z1527 94),Z2418,Z3755⟩,⟨Z654,(R u37 (R u1 Z1672 1) 37),(R u56 Z2768 56),(R Z3940 u20 20)⟩,⟨Z899,(R u101 Z1939 101),(R u57 Z3116 57),Z4015⟩⟩,⟨⟨⟨(R Z270 u5 5),(R Z4121 u50 50),(R Z270 u5 5),(R Z270 u5 5)⟩,(R u121 Z1265 121),(R u101 Z2311 101),Z3506⟩,⟨Z487,(R u94 Z1543 94),Z2470,Z3835⟩,⟨(R u7 Z725 7),Z1760,Z2843,Z3958⟩,⟨Z947,Z2050,(R (R (R Z3181 u30 30) u58 58) u64 64),Z4033⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4058,(R u65 Z21 65),(R u65 Z21 65)⟩,Z1060,(R Z2142 u58 58),Z3261⟩,⟨⟨(R u71 Z365 71),(R Z4157 u50 50),(R u71 Z365 71),(R u71 Z365 71)⟩,(R u28 Z1342 28),Z2361,Z3618⟩,⟨Z545,Z1572,Z2537,Z3896⟩,⟨Z791,(R u37 Z1873 37),(R u121 Z2934 121),(R Z3982 u20 20)⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4078,(R u65 Z68 65),(R u65 Z68 65)⟩,(R u71 Z1158 71),Z2203,Z3328⟩,⟨(R u65 Z427 65),(R u28 Z1406 28),Z2381,Z3710⟩,⟨Z605,Z1600,(R u37 Z2716 37),Z3920⟩,⟨(R u65 Z843 65),(R u37 Z1907 37),(R u121 Z2981 121),Z4000⟩⟩,⟨⟨⟨Z181,(R Z4105 u36 36),Z181,Z181⟩,Z1210,Z2264,Z3430⟩,⟨Z473,(R u94 Z1531 94),Z2430,Z3759⟩,⟨(R Z678 u30 30),(R u101 (R u65 Z1703 65) 101),Z2788,Z3944⟩,⟨Z904,(R u37 (R u7 Z1973 7) 37),(R u121 Z3132 121),Z4019⟩⟩,⟨⟨⟨(R u7 Z306 7),Z4131,(R u7 Z306 7),(R u7 Z306 7)⟩,(R u121 Z1274 121),Z2325,Z3563⟩,⟨Z492,(R u94 Z1547 94),Z2476,Z3866⟩,⟨(R u71 Z740 71),(R (R Z1788 u36 36) u51 51),(R Z2856 u120 120),Z3962⟩,⟨Z958,(R Z2061 u120 120),(R u94 Z3193 94),Z4037⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4064,(R u65 Z26 65),(R u65 Z26 65)⟩,(R Z1074 u69 69),Z2156,Z3294⟩,⟨(R u71 Z369 71),Z1384,Z2368,Z3633⟩,⟨Z574,Z1584,(R Z2590 u116 116),Z3901⟩,⟨Z797,(R u101 Z1889 101),(R u121 Z2938 121),(R Z3986 u20 20)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4087,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,(R u71 Z1167 71),Z2219,Z3351⟩,⟨Z447,(R u28 (R Z1415 u20 20) 28),Z2389,Z3718⟩,⟨(R Z625 u5 5),(R (R Z1630 u30 30) u64 64),(R u101 Z2734 101),Z3926⟩,⟨Z859,Z1931,(R u121 Z3038 121),(R Z4005 u36 36)⟩⟩,⟨⟨⟨Z185,(R (R Z4109 u36 36) u51 51),Z185,Z185⟩,Z1222,Z2276,Z3445⟩,⟨Z479,(R u94 Z1535 94),(R (R Z2456 u44 44) u64 64),Z3774⟩,⟨(R u94 Z698 94),(R (R Z1735 u36 36) u50 50),Z2799,(R Z3948 u36 36)⟩,⟨Z910,(R u101 (R u71 Z1999 71) 101),(R u121 Z3143 121),Z4023⟩⟩,⟨⟨⟨(R u71 Z320 71),(R Z4135 u51 51),(R u71 Z320 71),(R u71 Z320 71)⟩,(R u121 Z1280 121),Z2335,Z3572⟩,⟨Z519,(R u94 Z1551 94),Z2484,Z3875⟩,⟨(R u71 Z748 71),Z1817,(R u56 Z2869 56),Z3967⟩,⟨Z999,(R u57 Z2074 57),Z3205,Z4041⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z4068,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,(R u94 Z1104 94),Z2167,(R (R Z3312 u120 120) u124 124)⟩,⟨(R u1 Z389 1),(R Z1389 u92 92),Z2372,Z3647⟩,⟨Z581,Z1589,Z2639,Z3905⟩,⟨Z803,(R u101 Z1895 101),(R u121 Z2942 121),(R Z3990 u20 20)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z4091 u50 50),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,(R u71 Z1175 71),Z2250,Z3384⟩,⟨Z456,(R Z1470 u30 30),Z2409,Z3739⟩,⟨(R Z649 u69 69),(R u94 Z1647 94),(R u101 Z2742 101),(R Z3930 u51 51)⟩,⟨(R (R Z887 u20 20) u50 50),(R u101 Z1935 101),(R u57 Z3106 57),Z4009⟩⟩,⟨⟨⟨Z190,Z4117,Z190,Z190⟩,Z1235,Z2299,Z3470⟩,⟨Z483,(R u94 Z1539 94),Z2462,Z3827⟩,⟨(R u7 Z716 7),Z1753,(R Z2805 u120 120),Z3952⟩,⟨Z917,Z2026,Z3155,Z4027⟩⟩,⟨⟨⟨(R u71 Z330 71),(R Z4142 u51 51),(R u71 Z330 71),(R u71 Z330 71)⟩,(R u28 Z1302 28),Z2344,Z3586⟩,⟨Z525,Z1562,Z2488,Z3879⟩,⟨Z758,Z1853,(R u57 Z2925 57),Z3972⟩,⟨(R (R Z1018 u92 92) u116 116),(R u121 Z2102 121),(R (R Z3233 u59 59) u64 64),(R Z4045 u51 51)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),(R Z4053 u36 36),(R u1 Z15 1),(R u1 Z15 1)⟩,Z1028,(R (R Z2138 u44 44) u58 58),Z3258⟩,⟨⟨(R u7 Z343 7),Z4152,(R u7 Z343 7),(R u7 Z343 7)⟩,(R u94 Z1333 94),Z2356,Z3613⟩,⟨Z538,Z1568,(R u121 Z2525 121),Z3885⟩,⟨Z779,(R Z1868 u116 116),(R u121 Z2931 121),Z3979⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4073 u50 50),(R u65 Z64 65),(R u65 Z64 65)⟩,(R u7 Z1139 7),(R (R Z2193 u44 44) u59 59),Z3322⟩,⟨(R u65 Z421 65),(R u28 Z1400 28),Z2378,Z3677⟩,⟨(R Z597 u92 92),Z1595,(R Z2645 u116 116),Z3914⟩,⟨(R u1 Z817 1),(R u101 (R Z1904 u69 69) 101),(R u121 Z2978 121),(R Z3997 u20 20)⟩⟩,⟨⟨⟨(R (R Z164 u20 20) u36 36),Z4102,(R (R Z164 u20 20) u36 36),(R (R Z164 u20 20) u36 36)⟩,(R u56 Z1197 56),Z2258,Z3424⟩,⟨Z469,(R u94 Z1528 94),Z2420,Z3756⟩,⟨Z656,(R u37 (R u1 Z1677 1) 37),Z2773,Z3941⟩,⟨Z901,(R u101 Z1940 101),(R u57 Z3117 57),Z4016⟩⟩,⟨⟨⟨Z285,(R Z4122 u51 51),Z285,Z285⟩,(R u121 Z1268 121),(R u101 Z2313 101),Z3519⟩,⟨Z488,(R u94 Z1544 94),Z2472,Z3840⟩,⟨(R u71 Z733 71),Z1761,Z2845,Z3959⟩,⟨Z948,Z2055,(R (R Z3183 u30 30) u58 58),Z4034⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4059 u50 50),(R u65 Z22 65),(R u65 Z22 65)⟩,(R Z1070 u69 69),(R (R Z2143 u44 44) u58 58),Z3262⟩,⟨⟨(R u71 Z366 71),(R Z4160 u51 51),(R u71 Z366 71),(R u71 Z366 71)⟩,(R u28 Z1347 28),Z2362,Z3619⟩,⟨Z546,Z1574,Z2586,Z3898⟩,⟨Z794,(R u37 Z1879 37),(R u121 Z2935 121),(R Z3983 u20 20)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4080 u36 36),(R u65 Z69 65),(R u65 Z69 65)⟩,(R u71 Z1161 71),Z2205,Z3333⟩,⟨(R u65 Z428 65),(R u60 (R u28 Z1407 28) 60),Z2382,Z3713⟩,⟨Z606,Z1603,Z2722,Z3922⟩,⟨(R u65 Z845 65),(R u37 Z1909 37),(R u121 Z2982 121),Z4001⟩⟩,⟨⟨⟨Z182,(R Z4106 u36 36),Z182,Z182⟩,Z1213,Z2267,Z3433⟩,⟨Z476,(R u94 Z1532 94),Z2432,Z3760⟩,⟨(R u94 Z690 94),(R u101 (R u65 Z1704 65) 101),Z2796,Z3945⟩,⟨Z905,(R u37 (R u7 Z1974 7) 37),(R u121 Z3136 121),Z4020⟩⟩,⟨⟨⟨(R u7 Z315 7),Z4132,(R u7 Z315 7),(R u7 Z315 7)⟩,(R u121 Z1276 121),Z2329,Z3566⟩,⟨Z493,(R u94 Z1548 94),Z2477,Z3868⟩,⟨(R u71 Z742 71),Z1799,(R u56 (R u52 Z2860 52) 56),Z3963⟩,⟨Z961,Z2064,(R u94 Z3199 94),(R Z4038 u36 36)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4065,(R u65 Z31 65),(R u65 Z31 65)⟩,Z1076,Z2164,Z3300⟩,⟨(R u71 Z370 71),Z1385,Z2369,Z3642⟩,⟨Z576,Z1585,(R Z2591 u116 116),Z3902⟩,⟨Z800,(R u101 Z1890 101),(R u121 Z2939 121),(R (R Z3987 u20 20) u36 36)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4088,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,(R u71 Z1169 71),Z2220,Z3353⟩,⟨Z450,Z1447,Z2392,Z3719⟩,⟨Z626,(R u94 Z1634 94),(R u101 Z2736 101),(R Z3927 u50 50)⟩,⟨Z864,(R u101 Z1932 101),(R u121 Z3039 121),Z4006⟩⟩,⟨⟨⟨Z186,(R Z4112 u36 36),Z186,Z186⟩,Z1225,(R u37 Z2278 37),Z3449⟩,⟨Z480,(R u94 Z1536 94),(R (R Z2458 u44 44) u64 64),Z3801⟩,⟨Z700,Z1749,(R Z2801 u120 120),Z3949⟩,⟨Z911,(R u101 (R u71 Z2000 71) 101),(R u121 Z3144 121),Z4024⟩⟩,⟨⟨⟨(R u71 Z321 71),Z4138,(R u71 Z321 71),(R u71 Z321 71)⟩,Z1282,Z2340,Z3575⟩,⟨Z520,Z1553,Z2485,Z3876⟩,⟨(R u71 Z749 71),Z1845,(R u56 (R u52 Z2871 52) 56),(R Z3968 u36 36)⟩,⟨Z1002,(R u121 Z2093 121),Z3211,Z4042⟩⟩⟩,⟨⟨⟨⟨Z35,Z4069,Z35,Z35⟩,(R u94 Z1113 94),Z2168,(R (R Z3316 u120 120) u124 124)⟩,⟨(R u1 Z398 1),(R Z1390 u92 92),Z2373,Z3651⟩,⟨Z583,Z1590,(R Z2641 u116 116),Z3906⟩,⟨Z804,(R u101 Z1896 101),(R u121 Z2943 121),(R Z3991 u20 20)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z4092 u50 50),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,Z1177,Z2251,Z3385⟩,⟨Z458,(R Z1472 u30 30),Z2411,Z3752⟩,⟨(R Z650 u69 69),(R u94 Z1648 94),Z2748,Z3936⟩,⟨Z891,(R u101 Z1936 101),(R u57 Z3110 57),Z4010⟩⟩,⟨⟨⟨Z261,Z4118,Z261,Z261⟩,(R u57 Z1242 57),(R u101 Z2304 101),Z3475⟩,⟨Z484,(R u94 Z1540 94),Z2463,Z3829⟩,⟨(R u7 Z720 7),Z1754,Z2806,Z3953⟩,⟨(R (R Z940 u20 20) u51 51),(R u56 Z2027 56),Z3158,(R Z4028 u50 50)⟩⟩,⟨⟨⟨(R u71 (R Z333 u69 69) 71),Z4145,(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,(R (R Z1313 u30 30) u58 58),Z2345,Z3587⟩,⟨Z526,Z1563,(R (R Z2511 u50 50) u51 51),Z3880⟩,⟨Z759,Z1857,(R u57 Z2926 57),Z3973⟩,⟨(R (R Z1020 u92 92) u116 116),(R u121 Z2106 121),(R (R Z3234 u59 59) u64 64),Z4048⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z4055,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z1032,(R (R Z2140 u44 44) u58 58),Z3259⟩,⟨⟨(R u71 Z361 71),(R (R Z4153 u50 50) u51 51),(R u71 Z361 71),(R u71 Z361 71)⟩,(R Z1338 u92 92),Z2358,Z3614⟩,⟨Z540,Z1569,(R u121 Z2529 121),Z3886⟩,⟨Z785,(R Z1869 u116 116),(R u121 Z2932 121),(R Z3980 u20 20)⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4074 u51 51),(R u65 Z65 65),(R u65 Z65 65)⟩,(R u7 Z1145 7),(R (R Z2194 u44 44) u59 59),Z3325⟩,⟨(R u65 Z422 65),(R u60 (R u28 Z1401 28) 60),Z2379,Z3707⟩,⟨(R Z598 u92 92),Z1597,(R u37 Z2710 37),(R Z3916 u36 36)⟩,⟨(R u1 Z823 1),Z1905,(R u121 Z2979 121),(R Z3998 u20 20)⟩⟩,⟨⟨⟨Z178,(R Z4103 u36 36),Z178,Z178⟩,(R u56 Z1198 56),Z2260,Z3425⟩,⟨Z470,(R u94 Z1529 94),Z2424,Z3757⟩,⟨(R Z675 u30 30),(R u101 (R u65 Z1692 65) 101),Z2784,Z3942⟩,⟨Z902,(R u37 (R u7 Z1962 7) 37),(R u57 Z3118 57),Z4017⟩⟩,⟨⟨⟨Z287,(R Z4123 u51 51),Z287,Z287⟩,(R u121 Z1270 121),(R u101 Z2316 101),Z3521⟩,⟨Z489,(R u94 Z1545 94),Z2473,Z3854⟩,⟨(R u71 Z736 71),Z1763,Z2850,(R Z3960 u20 20)⟩,⟨Z950,(R Z2058 u120 120),(R (R (R Z3184 u30 30) u58 58) u64 64),Z4035⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4060 u51 51),(R u65 Z23 65),(R u65 Z23 65)⟩,(R Z1072 u69 69),Z2145,Z3263⟩,⟨⟨(R u71 Z367 71),(R Z4161 u51 51),(R u71 Z367 71),(R u71 Z367 71)⟩,(R Z1367 u59 59),Z2366,Z3620⟩,⟨(R Z568 u44 44),Z1580,(R Z2588 u116 116),(R Z3899 u20 20)⟩,⟨Z795,(R u37 Z1880 37),(R u121 Z2936 121),(R Z3984 u20 20)⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4083,(R u65 Z70 65),(R u65 Z70 65)⟩,(R u71 Z1163 71),Z2217,Z3337⟩,⟨Z436,(R u60 (R u28 Z1410 28) 60),Z2385,Z3715⟩,⟨Z609,Z1606,(R u101 Z2729 101),Z3924⟩,⟨(R u65 Z849 65),(R u37 Z1912 37),(R u121 Z3036 121),Z4002⟩⟩,⟨⟨⟨Z183,(R Z4107 u36 36),Z183,Z183⟩,Z1219,(R Z2270 u124 124),Z3437⟩,⟨Z477,(R u94 Z1533 94),Z2434,Z3762⟩,⟨(R u94 Z694 94),Z1712,Z2797,Z3946⟩,⟨Z906,(R u101 (R u71 Z1988 71) 101),(R u121 Z3137 121),Z4021⟩⟩,⟨⟨⟨(R u7 Z316 7),Z4133,(R u7 Z316 7),(R u7 Z316 7)⟩,(R u121 Z1277 121),Z2330,Z3569⟩,⟨Z514,(R u94 Z1549 94),Z2482,Z3873⟩,⟨(R u71 Z745 71),Z1813,(R u56 (R u52 Z2865 52) 56),Z3964⟩,⟨Z964,(R u57 Z2067 57),(R u94 Z3200 94),Z4039⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4066,(R u65 Z32 65),(R u65 Z32 65)⟩,(R Z1100 u30 30),Z2165,Z3306⟩,⟨Z386,Z1387,Z2370,Z3644⟩,⟨Z577,Z1586,Z2592,Z3903⟩,⟨Z801,(R u101 Z1891 101),(R u121 Z2940 121),(R Z3988 u20 20)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4089,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,(R u71 Z1172 71),Z2221,Z3380⟩,⟨Z452,Z1461,Z2404,Z3722⟩,⟨(R Z646 u69 69),(R u94 Z1635 94),(R u101 Z2738 101),(R Z3928 u50 50)⟩,⟨Z869,(R u101 Z1933 101),(R u121 Z3040 121),Z4007⟩⟩,⟨⟨⟨Z187,(R Z4113 u36 36),Z187,Z187⟩,(R Z1231 u120 120),(R u37 Z2291 37),Z3458⟩,⟨Z481,(R u94 Z1537 94),(R (R Z2460 u44 44) u64 64),Z3806⟩,⟨Z705,Z1750,(R Z2802 u120 120),Z3950⟩,⟨Z913,Z2011,(R u121 Z3149 121),Z4025⟩⟩,⟨⟨⟨(R u71 Z327 71),Z4140,(R u71 Z327 71),(R u71 Z327 71)⟩,Z1288,Z2341,Z3579⟩,⟨Z522,Z1557,Z2486,Z3877⟩,⟨(R u71 Z751 71),Z1846,(R (R u56 Z2883 56) u64 64),Z3970⟩,⟨Z1008,(R u121 Z2096 121),Z3226,Z4043⟩⟩⟩,⟨⟨⟨⟨(R u1 Z44 1),Z4070,(R u1 Z44 1),(R u1 Z44 1)⟩,(R u94 Z1116 94),Z2169,Z3317⟩,⟨(R u1 Z404 1),(R Z1391 u92 92),Z2374,Z3663⟩,⟨(R Z593 u92 92),Z1591,(R Z2642 u116 116),Z3908⟩,⟨Z805,(R u101 Z1898 101),(R u121 Z2944 121),(R Z3992 u20 20)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z4093 u51 51),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,Z1182,Z2253,Z3386⟩,⟨Z459,(R u94 Z1475 94),Z2414,Z3753⟩,⟨Z652,(R Z1657 u92 92),Z2753,Z3938⟩,⟨Z892,(R u101 Z1937 101),(R u57 Z3111 57),(R Z4011 u50 50)⟩⟩,⟨⟨⟨Z264,Z4119,Z264,Z264⟩,(R u57 Z1248 57),(R u101 Z2307 101),Z3488⟩,⟨Z485,(R u94 Z1541 94),Z2464,Z3830⟩,⟨(R u7 Z722 7),Z1755,(R u56 Z2808 56),(R Z3954 u50 50)⟩,⟨Z944,(R u56 Z2031 56),(R (R Z3179 u58 58) u64 64),(R Z4029 u51 51)⟩⟩,⟨⟨⟨Z334,(R Z4147 u50 50),Z334,Z334⟩,(R u94 Z1320 94),Z2347,Z3589⟩,⟨Z529,Z1564,(R u121 Z2516 121),Z3881⟩,⟨Z771,(R Z1865 u116 116),(R u57 Z2928 57),(R Z3974 u50 50)⟩,⟨(R (R Z1021 u92 92) u116 116),(R u121 Z2109 121),(R (R Z3236 u59 59) u64 64),Z4049⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z4056,(R u65 Z19 65),(R u65 Z19 65)⟩,(R Z1046 u5 5),(R (R Z2141 u44 44) u58 58),Z3260⟩,⟨⟨(R u71 Z364 71),(R Z4156 u50 50),(R u71 Z364 71),(R u71 Z364 71)⟩,Z1341,Z2359,Z3615⟩,⟨Z541,Z1571,(R u121 Z2532 121),Z3895⟩,⟨Z790,(R Z1870 u116 116),(R u121 Z2933 121),(R Z3981 u20 20)⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4077,(R u65 Z66 65),(R u65 Z66 65)⟩,(R u7 Z1149 7),(R (R Z2195 u44 44) u59 59),Z3327⟩,⟨(R u65 Z424 65),(R u60 (R u28 Z1404 28) 60),Z2380,Z3708⟩,⟨Z602,Z1598,(R u37 Z2712 37),Z3919⟩,⟨(R u65 Z840 65),(R u37 Z1906 37),(R u121 Z2980 121),Z3999⟩⟩,⟨⟨⟨Z179,(R Z4104 u36 36),Z179,Z179⟩,Z1209,Z2262,Z3427⟩,⟨Z472,(R u94 Z1530 94),Z2427,Z3758⟩,⟨(R Z677 u30 30),(R u101 (R u65 Z1698 65) 101),Z2786,Z3943⟩,⟨Z903,(R u37 (R u7 Z1971 7) 37),(R u57 Z3124 57),Z4018⟩⟩,⟨⟨⟨(R Z298 u69 69),Z4129,(R Z298 u69 69),(R Z298 u69 69)⟩,(R u121 Z1271 121),(R u101 Z2317 101),Z3534⟩,⟨Z491,(R u94 Z1546 94),Z2475,Z3861⟩,⟨(R u71 Z739 71),Z1765,(R Z2855 u120 120),Z3961⟩,⟨Z952,(R Z2060 u120 120),Z3192,Z4036⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4063,(R u65 Z25 65),(R u65 Z25 65)⟩,(R Z1073 u69 69),Z2152,Z3293⟩,⟨(R u71 Z368 71),Z1378,Z2367,Z3632⟩,⟨Z573,Z1583,(R Z2589 u116 116),(R Z3900 u20 20)⟩,⟨Z796,(R u37 (R Z1888 u5 5) 37),(R u121 Z2937 121),(R Z3985 u20 20)⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4086,(R u65 Z71 65),(R u65 Z71 65)⟩,(R u71 Z1165 71),Z2218,Z3339⟩,⟨Z440,(R u60 (R u28 Z1413 28) 60),Z2388,Z3716⟩,⟨(R Z621 u5 5),(R u28 Z1612 28),(R u101 Z2732 101),Z3925⟩,⟨(R u65 Z854 65),(R u37 Z1913 37),(R u121 Z3037 121),Z4004⟩⟩,⟨⟨⟨Z184,(R (R Z4108 u36 36) u50 50),Z184,Z184⟩,Z1220,(R Z2274 u124 124),Z3443⟩,⟨Z478,(R u94 Z1534 94),Z2435,Z3763⟩,⟨(R u94 Z697 94),Z1730,Z2798,Z3947⟩,⟨Z908,(R u101 (R u71 Z1997 71) 101),(R u121 Z3142 121),(R Z4022 u36 36)⟩⟩,⟨⟨⟨(R u7 (R Z317 u5 5) 7),(R Z4134 u50 50),(R u7 (R Z317 u5 5) 7),(R u7 (R Z317 u5 5) 7)⟩,(R u121 Z1279 121),Z2332,Z3570⟩,⟨Z515,(R u94 Z1550 94),Z2483,Z3874⟩,⟨(R u71 Z746 71),Z1814,(R u56 (R u52 Z2866 52) 56),Z3965⟩,⟨Z968,(R u57 Z2070 57),(R u94 Z3204 94),Z4040⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),(R Z4067 u36 36),(R u65 Z33 65),(R u65 Z33 65)⟩,(R Z1102 u30 30),Z2166,(R (R Z3311 u120 120) u124 124)⟩,⟨Z387,(R Z1388 u92 92),Z2371,Z3645⟩,⟨Z579,Z1588,(R Z2593 u116 116),Z3904⟩,⟨Z802,(R u101 Z1892 101),(R u121 Z2941 121),(R Z3989 u20 20)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4090,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,(R u71 Z1174 71),Z2222,Z3382⟩,⟨Z453,(R Z1469 u30 30),Z2408,Z3733⟩,⟨(R Z647 u69 69),(R u94 Z1646 94),(R u101 Z2740 101),(R Z3929 u51 51)⟩,⟨Z881,(R u101 Z1934 101),(R u121 Z3041 121),Z4008⟩⟩,⟨⟨⟨Z189,Z4115,Z189,Z189⟩,(R Z1232 u120 120),(R u37 Z2294 37),Z3469⟩,⟨Z482,(R u94 Z1538 94),(R (R Z2461 u44 44) u64 64),Z3823⟩,⟨(R u7 Z710 7),Z1752,(R Z2803 u120 120),Z3951⟩,⟨Z915,(R u56 Z2025 56),(R u121 Z3150 121),Z4026⟩⟩,⟨⟨⟨(R u71 Z328 71),(R Z4141 u50 50),(R u71 Z328 71),(R u71 Z328 71)⟩,(R u28 Z1291 28),Z2342,Z3585⟩,⟨Z523,Z1560,Z2487,Z3878⟩,⟨Z754,Z1848,(R u57 Z2924 57),Z3971⟩,⟨(R Z1017 u92 92),(R u121 Z2100 121),(R (R Z3232 u59 59) u64 64),(R Z4044 u50 50)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),Z4071,(R u1 Z45 1),(R u1 Z45 1)⟩,(R u94 Z1117 94),Z2170,Z3319⟩,⟨(R u65 Z415 65),(R Z1392 u92 92),Z2376,Z3665⟩,⟨(R Z595 u92 92),Z1592,(R Z2643 u116 116),Z3909⟩,⟨Z808,(R u101 Z1899 101),(R u121 Z2945 121),(R (R Z3993 u20 20) u50 50)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z4094 u51 51),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,(R u56 Z1186 56),Z2254,Z3388⟩,⟨Z460,Z1499,Z2415,Z3754⟩,⟨Z653,(R u37 (R u1 Z1666 1) 37),Z2762,Z3939⟩,⟨Z894,(R u101 Z1938 101),(R u57 Z3112 57),(R Z4012 u51 51)⟩⟩,⟨⟨⟨Z267,(R Z4120 u50 50),Z267,Z267⟩,(R u57 Z1253 57),(R u101 Z2310 101),Z3505⟩,⟨Z486,(R u94 Z1542 94),Z2465,Z3833⟩,⟨(R u7 Z723 7),Z1758,(R u56 Z2815 56),(R Z3955 u51 51)⟩,⟨Z945,Z2048,(R (R (R Z3180 u30 30) u58 58) u64 64),Z4032⟩⟩,⟨⟨⟨(R u7 Z338 7),(R Z4148 u51 51),(R u7 Z338 7),(R u7 Z338 7)⟩,(R u94 Z1331 94),Z2348,Z3596⟩,⟨Z531,Z1565,(R u121 Z2519 121),Z3882⟩,⟨Z773,Z1866,(R (R (R u57 Z2929 57) u58 58) u59 59),(R Z3975 u51 51)⟩,⟨(R (R Z1022 u92 92) u116 116),Z2112,Z3246,Z4050⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2368967 ok2368967)
