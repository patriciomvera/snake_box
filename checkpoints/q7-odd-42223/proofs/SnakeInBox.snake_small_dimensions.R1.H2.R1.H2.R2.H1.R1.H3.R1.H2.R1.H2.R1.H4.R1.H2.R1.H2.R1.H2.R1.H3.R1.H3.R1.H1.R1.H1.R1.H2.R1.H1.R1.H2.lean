import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1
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
private def s2472318 : Store4 := (node (node (node (node (node (node (lf 286725) (lf 10469531676) (lf 286725) (lf 286725)) (lf 1053944579064422562) (lf 66526426882121) (lf 8523849851)) (node (node (lf 3288473609) (lf 131953878499386) (lf 3288473609) (lf 3288473609)) (lf 105015642742935) (lf 12986944728738332016672) (lf 3293453)) (node (node (lf 51129505521677) (lf 131956697071716) (lf 51129505521677) (lf 51129505521677)) (lf 69823350956079) (lf 136904835915977) (lf 3293515)) (node (lf 3020201989) (lf 876621) (lf 110621361578709332567638062) (lf 3416479))) (node (node (node (lf 13221666949) (lf 11274838056) (lf 13221666949) (lf 13221666949)) (lf 7449485359) (lf 8255152219) (lf 140754468700348)) (node (node (lf 1812127763) (lf 13422362691) (lf 1812127763) (lf 1812127763)) (lf 335897) (lf 59930162274341) (lf 3522851)) (node (lf 4228112411) (lf 4362592305) (lf 7449976939) (lf 3277151)) (node (lf 56628003282983) (lf 15906513101) (lf 13577312605488510992464) (lf 11274616839))) (node (node (node (lf 84122371432581) (lf 109962706092076) (lf 84122371432581) (lf 84122371432581)) (lf 62125695688749) (lf 15101304989) (lf 141304359002353)) (node (node (lf 47832447049751) (lf 138551887888456) (lf 47832447049751) (lf 47832447049751)) (lf 103366643761306) (lf 108203214782563847118798886) (lf 3309873)) (node (lf 53330676293663) (lf 125907571875973) (lf 68727060930637) (lf 3408231)) (node (lf 22542605918217) (lf 62127843418185) (lf 1007735) (lf 15436144742))) (node (node (node (lf 95118293082253) (lf 123157516910646) (lf 95118293082253) (lf 95118293082253)) (lf 97318390276241) (lf 105784551419033653416149022) (lf 3195139)) (node (node (lf 972861642219094152) (lf 17046683727) (lf 972861642219094152) (lf 972861642219094152)) (lf 68723839311901) (lf 62129454243881) (lf 3473729)) (node (lf 1008894837821505680) (lf 99135754491495030974873608) (lf 132507057627309) (lf 3359091)) (node (lf 1400875) (lf 1810629) (lf 8121147447) (lf 109961363914776)))) (node (node (node (node (lf 1335431) (lf 10469687324) (lf 1335431) (lf 1335431)) (lf 90673421238059478307602444) (lf 53332287234073) (lf 8523833451)) (node (node (lf 82209907429036952849055752) (lf 548928) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (lf 12282282134) (lf 9445746397716005191888) (lf 3260687)) (node (node (lf 121506572230797) (lf 131956831289446) (lf 121506572230797) (lf 121506572230797)) (lf 96111964126363120197550110) (lf 132506789388489) (lf 3408215)) (node (lf 95119098552483) (lf 1925327) (lf 132507192058031) (lf 3539325))) (node (node (node (lf 188423) (lf 11274993704) (lf 188423) (lf 188423)) (lf 7449600047) (lf 12765696389844770185242) (lf 14093884496544902529086)) (node (node (lf 1946329107) (lf 15435874371) (lf 1946329107) (lf 1946329107)) (lf 8120705065) (lf 107598678058756990325784612) (lf 3309863)) (node (lf 86441664369572614550798358) (lf 11806208975238779502624) (lf 15906726059) (lf 3440993)) (node (lf 100616656707747) (lf 15906611405) (lf 13577312604388730732592) (lf 12214919222))) (node (node (node (lf 110511187370117) (lf 125355869110316) (lf 110511187370117) (lf 110511187370117)) (lf 62125695672361) (lf 16980353181) (lf 141304358904033)) (node (node (lf 100066162565254) (lf 15033172047) (lf 100066162565254) (lf 100066162565254)) (lf 35738222026797) (lf 130857454854310) (lf 3473717)) (node (lf 53330676293661) (lf 1026932878649892996) (lf 68726792429613) (lf 3539303)) (node (lf 128104447402149) (lf 62127843385361) (lf 1007667) (lf 16644104312))) (node (node (node (lf 918828892453707908) (lf 136351656640566) (lf 918828892453707908) (lf 918828892453707908)) (lf 1080961229026328720) (lf 139652943691934) (lf 3285391)) (node (node (lf 17044376608787) (lf 15435874390) (lf 17044376608787) (lf 17044376608787)) (lf 68723570745373) (lf 62129454227497) (lf 3178821)) (node (lf 87650737709102135901454371) (lf 110514274869385) (lf 139104127393965) (lf 3252619)) (node (lf 10994736881380318601250) (lf 14564237461) (lf 7986798679) (lf 123155503644696)))) (node (node (node (node (lf 1409392645) (lf 131951865233436) (lf 1409392645) (lf 1409392645)) (lf 6936768500368374268044) (lf 15101272217) (lf 14020088513050675347548)) (node (node (lf 10805715081) (lf 704576) (lf 10805715081) (lf 10805715081)) (lf 450601) (lf 9445746397715736690848) (lf 3522835)) (node (node (lf 8117414157133615939732) (lf 136355548954736) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 140200551866551) (lf 128108474212521) (lf 3539287)) (node (lf 125905692598437) (lf 6241787981) (lf 9372026984762366017742) (lf 3441023))) (node (node (node (lf 1237127) (lf 131952670539816) (lf 1237127) (lf 1237127)) (lf 16040468655) (lf 68725718605853) (lf 141304358887615)) (node (node (lf 10268876933) (lf 17046683715) (lf 10268876933) (lf 10268876933)) (lf 94905178124558541550665770) (lf 130307766132901) (lf 3195179)) (node (lf 12819095707) (lf 1613893) (lf 62129722712165) (lf 3539297)) (node (lf 100617059360931) (lf 778319) (lf 9445818464107210014928) (lf 1105984))) (node (node (node (lf 110512261243017) (lf 138550008840236) (lf 110512261243017) (lf 110512261243017)) (lf 62126769446953) (lf 53332690034775) (lf 141303956250849)) (node (node (lf 1677893641) (lf 15435874383) (lf 1677893641) (lf 1677893641)) (lf 8389107771) (lf 130857387475110) (lf 3522875)) (node (lf 87045020344130017658339344) (lf 1035941177416278150) (lf 139104396091627) (lf 3309935)) (node (lf 128104984289445) (lf 123709085524113) (lf 8121131109) (lf 17046757502))) (node (node (node (lf 1302673) (lf 12482797626) (lf 1302673) (lf 1302673)) (lf 417811) (lf 53332690018385) (lf 3449251)) (node (node (lf 102815008792731) (lf 17046683734) (lf 102815008792731) (lf 102815008792731)) (lf 139100905906333) (lf 66528037642313) (lf 3408201)) (node (lf 93469629776035) (lf 128107668971721) (lf 62129856929895) (lf 3449251)) (node (lf 129204227498147) (lf 12618104422856315822102) (lf 13872496543863466164312) (lf 136349643374616)))) (node (node (node (node (lf 13221568645) (lf 94569274638376) (lf 13221568645) (lf 13221568645)) (lf 8707709974640019669132) (lf 136904298930377) (lf 114852565098911132447113276)) (node (node (lf 14027071633) (lf 16107044928) (lf 14027071633) (lf 14027071633)) (lf 3691323417) (lf 6778806307) (lf 3326235)) (node (node (lf 2214846487) (lf 139654620758136) (lf 2214846487) (lf 2214846487)) (lf 140200551833759) (lf 136904835670185) (lf 3178845)) (node (lf 1026913085091496068) (lf 6241755149) (lf 1974385) (lf 10200743943))) (node (node (node (lf 40133852274697) (lf 100067101294636) (lf 40133852274697) (lf 40133852274697)) (lf 12819226791) (lf 68725718491165) (lf 140754603065534)) (node (node (lf 47830433718291) (lf 125357748158536) (lf 47830433718291) (lf 47830433718291)) (lf 105016045559979) (lf 127558718357668) (lf 3375405)) (node (lf 14966841503) (lf 11953940561512599404548) (lf 59930565189677) (lf 3457381)) (node (lf 8486285992611741450374) (lf 1827023) (lf 974965) (lf 15033171975))) (node (node (node (lf 9887797112474236461060) (lf 109963377180726) (lf 9887797112474236461060) (lf 9887797112474236461060)) (lf 91882494582086001678942224) (lf 53332690001951) (lf 1157564758855909600)) (node (node (lf 119307280507017) (lf 16643981391) (lf 119307280507017) (lf 119307280507017)) (lf 4362575901) (lf 57731273498697) (lf 3350935)) (node (lf 88521223381137) (lf 48933166964805) (lf 139104127639725) (lf 3457393)) (node (lf 1044931881915957412) (lf 8265082710607389065360) (lf 958565) (lf 100065759117336))) (node (node (node (lf 1695919) (lf 12482953274) (lf 1695919) (lf 1695919)) (lf 3422855189) (lf 53332287299617) (lf 3178761)) (node (node (lf 18143888236565) (lf 136354475212896) (lf 18143888236565) (lf 18143888236565)) (lf 138551150084252) (lf 128108608659657) (lf 3162443)) (node (lf 6778298403) (lf 8560226109437932765320) (lf 69826572574767) (lf 3187075)) (node (lf 129205167022243) (lf 1777753) (lf 17181909208) (lf 94568469331996))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 109961632350236) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 1417261) (lf 48934106505241) (lf 8389615723)) (node (node (lf 5435957257) (lf 136351925076026) (lf 5435957257) (lf 5435957257)) (lf 104465886920854) (lf 12986944727638820388896) (lf 3162383)) (node (node (lf 85837127663781805736280084) (lf 136354743648356) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (lf 69823350956063) (lf 136904835915945) (lf 3342667)) (node (lf 6778363941) (lf 12175328519692063703106) (lf 110621361574202983892762670) (lf 3441021))) (node (node (node (lf 13221798021) (lf 109962437656616) (lf 13221798021) (lf 13221798021)) (lf 3154468903) (lf 6241869851) (lf 139104060407996)) (node (node (lf 10109040946669330530323) (lf 704579) (lf 10109040946669330530323) (lf 10109040946669330530323)) (lf 991273) (lf 107598678076773038304280644) (lf 3178789)) (node (lf 6375596059) (lf 4362592289) (lf 7315742763) (lf 3318163)) (node (lf 56628540153895) (lf 14832738501) (lf 13577312605488510992432) (lf 11275395112))) (node (node (node (lf 92918464454789) (lf 13892943916) (lf 92918464454789) (lf 92918464454789)) (lf 62125695688745) (lf 139103322218653) (lf 141304359002337)) (node (node (lf 84022336846697872777953286) (lf 139651399532616) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (lf 104466155389082) (lf 108203214755541699262988326) (lf 3375413)) (node (lf 53328528777241) (lf 15369609413) (lf 68727060930605) (lf 3424615)) (node (lf 26940786647049) (lf 62128917192781) (lf 974947) (lf 16107044871))) (node (node (node (lf 95118293049477) (lf 125356540198966) (lf 95118293049477) (lf 95118293049477)) (lf 132503030833321) (lf 105785658223678075989245982) (lf 3227907)) (node (node (lf 972865490711134344) (lf 17047347326) (lf 972865490711134344) (lf 972865490711134344)) (lf 4094009373) (lf 66527500755017) (lf 3506497)) (node (lf 1335331) (lf 99135754527523827993837576) (lf 139104127590605) (lf 3391859)) (node (lf 32438747504683) (lf 1810581) (lf 8523800679) (lf 10201194520)))) (node (node (node (node (lf 10872733828) (lf 123155772080156) (lf 10872733828) (lf 10872733828)) (lf 103915460059301) (lf 66526963769369) (lf 8523833435)) (node (node (lf 9731940489) (lf 13422362688) (lf 9731940489) (lf 9731940489)) (lf 104465886920854) (lf 8302034753247350751392) (lf 3293455)) (node (node (lf 121506572181645) (lf 136354877866086) (lf 121506572181645) (lf 121506572181645)) (lf 96114251527134608588390430) (lf 132506789388457) (lf 3424599)) (node (lf 125905424130211) (lf 15705161932) (lf 140203907735727) (lf 3359103))) (node (node (node (lf 319495) (lf 123156577386536) (lf 319495) (lf 319495)) (lf 11879702699) (lf 1810525) (lf 14093884496544902398014)) (node (node (lf 1946329093) (lf 16107044931) (lf 1946329093) (lf 1946329093)) (lf 8120705049) (lf 107598678076771388835266596) (lf 3326247)) (node (lf 10805829783) (lf 565315) (lf 16040943787) (lf 3473761)) (node (lf 127004935774371) (lf 14832738445) (lf 141303419363561) (lf 12482723847))) (node (node (node (lf 92919001391241) (lf 126455380754476) (lf 92919001391241) (lf 92919001391241)) (lf 35737416605713) (lf 139103053652125) (lf 141304224751857)) (node (node (lf 1253401) (lf 15034081376) (lf 1253401) (lf 1253401)) (lf 68723839311931) (lf 1071984270166769830) (lf 3522869)) (node (lf 53328528744465) (lf 1630279) (lf 59930162339885) (lf 3309933)) (node (lf 128104984289447) (lf 62128917192721) (lf 811059) (lf 16912449543))) (node (node (node (lf 253969) (lf 138550679928886) (lf 253969) (lf 253969)) (lf 450611) (lf 1843297) (lf 3326211)) (node (node (lf 32437539397651) (lf 16107044950) (lf 32437539397651) (lf 32437539397651)) (lf 103916399599773) (lf 66527500738633) (lf 3227973)) (node (lf 11208532131) (lf 119310502125705) (lf 9298240007368016167116) (lf 3375481)) (node (lf 96218878664867) (lf 120960776175764) (lf 7986798647) (lf 125354526933016)))) (node (node (node (node (lf 4630814725) (lf 136349911810076) (lf 4630814725) (lf 4630814725)) (lf 8707709976289488486564) (lf 16711885001) (lf 14020088513050675347516)) (node (node (lf 11879456905) (lf 15033172032) (lf 11879456905) (lf 11879456905)) (lf 450585) (lf 9445746396616225063072) (lf 3211543)) (node (node (lf 8117414155484147122316) (lf 138554572243056) (lf 8117414155484147122316) (lf 8117414155484147122316)) (lf 140200551866543) (lf 136905372803273) (lf 3359067)) (node (lf 125905424130181) (lf 6241755205) (lf 8855513644349823500462) (lf 3473791))) (node (node (node (lf 1368199) (lf 136350717116456) (lf 1368199) (lf 1368199)) (lf 11745452199) (lf 68725987057741) (lf 141304358756543)) (node (node (lf 10537312389) (lf 13893173320) (lf 10537312389) (lf 10537312389)) (lf 94905178124558541550665754) (lf 129757943210180) (lf 3244331)) (node (lf 14966579355) (lf 55530505183301) (lf 68727060930667) (lf 3375461)) (node (lf 127005875298467) (lf 909391) (lf 9445818464107210014896) (lf 13422878792))) (node (node (node (lf 7379454313395251101828) (lf 139649520484396) (lf 7379454313395251101828) (lf 7379454313395251101828)) (lf 62125695639569) (lf 69825498701915) (lf 1157564759124410608)) (node (node (lf 88520954929301) (lf 15436734566) (lf 88520954929301) (lf 88520954929301)) (lf 68723570860077) (lf 1908841) (lf 3244351)) (node (lf 88521357631641) (lf 126457663250566) (lf 132507057873069) (lf 3375473)) (node (lf 128104447385737) (lf 132505178546321) (lf 991349) (lf 85772107743256))) (node (node (node (lf 1433745) (lf 109963645616186) (lf 1433745) (lf 1433745)) (lf 3959840803) (lf 53332689952801) (lf 3482023)) (node (node (lf 10604478619) (lf 125359358771296) (lf 10604478619) (lf 10604478619)) (lf 103916332482716) (lf 66528037642281) (lf 3424585)) (node (lf 1351717) (lf 128107132035209) (lf 69826572574827) (lf 3473785)) (node (lf 129205167038635) (lf 12618104419557713690646) (lf 141303956185305) (lf 138548666662936)))) (node (node (node (node (lf 10000375941) (lf 100066832859176) (lf 10000375941) (lf 10000375941)) (lf 8707709976289488437388) (lf 123709622395033) (lf 14020088509751603462204)) (node (node (lf 14027202705) (lf 16643981376) (lf 14027202705) (lf 14027202705)) (lf 532521) (lf 7181492323) (lf 3522845)) (node (node (lf 4228128799) (lf 139654889193596) (lf 4228128799) (lf 4228128799)) (lf 860289795624386718) (lf 9150666052579048063176) (lf 3195229)) (node (lf 1026915284114751620) (lf 100344827939109294114897932) (lf 62129856946225) (lf 10201653272))) (node (node (node (lf 40134926016521) (lf 102266124582956) (lf 40134926016521) (lf 40134926016521)) (lf 16040452263) (lf 12839492372788972978204) (lf 140754602934462)) (node (node (lf 47830836387863) (lf 126457259802696) (lf 47830836387863) (lf 47830836387863)) (lf 104466222637226) (lf 129757741613220) (lf 3457325)) (node (lf 1318945) (lf 13758963909) (lf 68727060930661) (lf 3506533)) (node (lf 8486322024707362447494) (lf 1958095) (lf 1007733) (lf 15033491552))) (node (node (node (lf 9887797121270329483268) (lf 12214460470) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 97318524526761) (lf 69825498701855) (lf 1157563659344281824)) (node (node (lf 720660063086346376) (lf 16644694136) (lf 720660063086346376) (lf 720660063086346376)) (lf 8389140541) (lf 57731273498665) (lf 3375425)) (node (lf 123705863938201) (lf 48933703852101) (lf 139104396091621) (lf 3482023)) (node (lf 1044928033423917192) (lf 8855446076609906966672) (lf 8523817079) (lf 102264782405656))) (node (node (node (lf 927837191354318982) (lf 123157785346106) (lf 927837191354318982) (lf 927837191354318982)) (lf 303125) (lf 12986944728738600517712) (lf 3227913)) (node (node (lf 15944730714125) (lf 138553498501216) (lf 15944730714125) (lf 15944730714125)) (lf 1564735) (lf 128108608659625) (lf 3195211)) (node (lf 3020234789) (lf 8560262138234951729288) (lf 69826438324327) (lf 3219847)) (node (lf 837765199746654370) (lf 53332287348809) (lf 16712007896) (lf 100066027552796))))) (node (node (node (node (node (lf 1106053) (lf 10469629980) (lf 1106053) (lf 1106053)) (lf 90673421238059478307651620) (lf 66526426882073) (lf 8389615707)) (node (node (lf 5436088337) (lf 138550948364346) (lf 5436088337) (lf 5436088337)) (lf 12752183462) (lf 123710025212121) (lf 3211535)) (node (node (lf 85837127663781805736230924) (lf 138553766936676) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (lf 69823216705583) (lf 128108608430249) (lf 3457357)) (node (lf 6778298373) (lf 1695949) (lf 140203907735787) (lf 3473789))) (node (node (node (lf 7231862348606289805445) (lf 11274936360) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 4228243495) (lf 8255168603) (lf 2089087)) (node (node (lf 1220629) (lf 15033172035) (lf 1220629) (lf 1220629)) (lf 991257) (lf 107598678076773038304280612) (lf 3211559)) (node (lf 4228112407) (lf 4362575921) (lf 7449960491) (lf 3375457)) (node (lf 88858040197222780681601030) (lf 15906480325) (lf 13577312605488510795824) (lf 11543085063))) (node (node (node (lf 110510650499205) (lf 11543429164) (lf 110510650499205) (lf 110510650499205)) (lf 62126769446959) (lf 16980353229) (lf 141304358969585)) (node (node (lf 100615985504407) (lf 704591) (lf 100615985504407) (lf 100615985504407)) (lf 1548349) (lf 108203214782563847118569510) (lf 3391797)) (node (lf 35736342732817) (lf 13758931077) (lf 62129722466349) (lf 3457383)) (node (lf 89464347790445215167578120) (lf 62128917192777) (lf 974899) (lf 16107233392))) (node (node (node (lf 112711552966797) (lf 126456051843126) (lf 112711552966797) (lf 112711552966797)) (lf 132503030833297) (lf 140202833862815) (lf 3252619)) (node (node (lf 972865490711117960) (lf 15033172054) (lf 972865490711117960) (lf 972865490711117960)) (lf 8389107757) (lf 66528037642341) (lf 3522881)) (node (lf 2617548835) (lf 99135754527527676485877768) (lf 139104127590573) (lf 3424627)) (node (lf 32438613270563) (lf 1613973) (lf 8523800663) (lf 13892780056)))) (node (node (node (node (lf 1089541) (lf 125354795368476) (lf 1089541) (lf 1089541)) (lf 130304812884133) (lf 15101272265) (lf 8523833403)) (node (node (lf 10805715085) (lf 647232) (lf 10805715085) (lf 10805715085)) (lf 104465886920854) (lf 9445746397716005191840) (lf 3326223)) (node (node (lf 6936696433977169445004) (lf 138553901154406) (lf 6936696433977169445004) (lf 6936696433977169445004)) (lf 105015911309487) (lf 136904835899593) (lf 3473751)) (node (lf 125905692565667) (lf 1679437) (lf 140203773485287) (lf 3383707))) (node (node (node (lf 581639) (lf 125355600674856) (lf 581639) (lf 581639)) (lf 11879702695) (lf 68725987057755) (lf 14093884496544365527102)) (node (node (lf 86321931657349) (lf 16643981379) (lf 86321931657349) (lf 86321931657349)) (lf 1531963) (lf 107598678076773038304034852) (lf 3408169)) (node (lf 12819112095) (lf 581699) (lf 130857723322538) (lf 3490145)) (node (lf 100617059377319) (lf 663631) (lf 141303419347177) (lf 12483354682))) (node (node (node (lf 110511187435657) (lf 131952938975276) (lf 110511187435657) (lf 110511187435657)) (lf 62126769446957) (lf 1135030266232406172) (lf 141304224751841)) (node (node (lf 18143619768329) (lf 15301640271) (lf 18143619768329) (lf 18143619768329)) (lf 4094124077) (lf 127558852591782) (lf 3359035)) (node (lf 53330676293657) (lf 56630687899719) (lf 110016382146554406048989228) (lf 3211631)) (node (lf 128104447402121) (lf 123709085556881) (lf 13651140118578578866226) (lf 16912539772))) (node (node (node (lf 9961593105864873607174) (lf 139650191573046) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 483379) (lf 53332690051153) (lf 3350935)) (node (node (lf 50031738724379) (lf 16643981398) (lf 50031738724379) (lf 50031738724379)) (lf 139100906021037) (lf 66527500738601) (lf 3342661)) (node (lf 11476967587) (lf 128107668906181) (lf 8855504637150434525356) (lf 3408249)) (node (lf 102816082665643) (lf 52232775721031) (lf 7986667575) (lf 126454038577176)))) (node (node (node (node (lf 10000343173) (lf 138548935098396) (lf 10000343173) (lf 10000343173)) (lf 8707655931444491223180) (lf 14564270233) (lf 14020088513050675216444)) (node (node (lf 14026940553) (lf 15301640256) (lf 14026940553) (lf 14026940553)) (lf 991287) (lf 6913040483) (lf 3277079)) (node (node (lf 8117414157133615890572) (lf 139654083887216) (lf 8117414157133615890572) (lf 8117414157133615890572)) (lf 140200551866527) (lf 136905372803241) (lf 3391835)) (node (lf 125905692565637) (lf 5167947789) (lf 9372026984762365821102) (lf 3506559))) (node (node (node (lf 1630343) (lf 138549740404776) (lf 1630343) (lf 1630343)) (lf 12819226795) (lf 53332555702301) (lf 140203773386943)) (node (node (lf 85772108734596) (lf 13422477384) (lf 85772108734596) (lf 85772108734596)) (lf 94905178124558541550600218) (lf 129757943210148) (lf 3309867)) (node (lf 12819095703) (lf 55530236715013) (lf 62129722712109) (lf 3391845)) (node (lf 127005875364007) (lf 1712335) (lf 8892402629997261095088) (lf 704519))) (node (node (node (lf 1155085) (lf 102266795671606) (lf 1155085) (lf 1155085)) (lf 62126769446929) (lf 53332690034719) (lf 1157564759124410592)) (node (node (lf 84122774184073) (lf 16107044943) (lf 84122774184073) (lf 84122774184073)) (lf 68723570860061) (lf 62129454243941) (lf 3277119)) (node (lf 123705863954589) (lf 1646665) (lf 139104127639781) (lf 3408241)) (node (lf 128104984289417) (lf 132506252353681) (lf 8389566565) (lf 92369177608216))) (node (node (node (lf 1302663) (lf 12482895930) (lf 1302663) (lf 1302663)) (lf 3959840787) (lf 53332555800657) (lf 3547567)) (node (node (lf 12483543195) (lf 126458870415456) (lf 12483543195) (lf 12483543195)) (lf 138551150198956) (lf 62129453998121) (lf 3457353)) (node (lf 55528088969251) (lf 8560262142083443769540) (lf 69826572574823) (lf 3506553)) (node (lf 102816082649251) (lf 103367511432038939215052822) (lf 140754200363224) (lf 139648178307096)))) (node (node (node (node (lf 13221601413) (lf 102265856147496) (lf 13221601413) (lf 13221601413)) (lf 3288719399) (lf 136904298930329) (lf 140754468831452)) (node (node (lf 7674638256168252833928) (lf 16912449600) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 532505) (lf 6913024035) (lf 3522847)) (node (lf 6375612447) (lf 1144019321196232862) (lf 8855486620552901755048) (lf 3162463)) (node (lf 1026915284316102788) (lf 14027432133) (lf 62129856716849) (lf 10469212167))) (node (node (node (lf 40134926082057) (lf 11543248940) (lf 40134926082057) (lf 40134926082057)) (lf 16040583343) (lf 15101305037) (lf 140203706269886)) (node (node (lf 47832447000599) (lf 131954818023496) (lf 47832447000599) (lf 47832447000599)) (lf 104466222637210) (lf 1892455) (lf 3522861)) (node (lf 53328528793629) (lf 15369576645) (lf 62129722662989) (lf 3539301)) (node (lf 8486322024707295297670) (lf 1712209) (lf 958563) (lf 15301927012))) (node (node (node (lf 86321394720901) (lf 13893025846) (lf 86321394720901) (lf 86321394720901)) (lf 132503030849709) (lf 69825364451415) (lf 3162371)) (node (node (lf 7969714099905612644488) (lf 16912449615) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 35738221912093) (lf 66528037642343) (lf 3408193)) (node (lf 123705863938193) (lf 44535120437257) (lf 139104396091597) (lf 3506545)) (node (lf 1044931881915957384) (lf 1810649) (lf 8121147495) (lf 10201071640))) (node (node (node (lf 1187857) (lf 125356808634426) (lf 1187857) (lf 1187857)) (lf 11363716799950563344404) (lf 12986944728738600517664) (lf 3178765)) (node (node (lf 51129237069845) (lf 139653010145376) (lf 51129237069845) (lf 51129237069845)) (lf 69823350956091) (lf 136905372803303) (lf 3244363)) (node (lf 55528357437477) (lf 8560262142083443769480) (lf 69826438291503) (lf 3375485)) (node (lf 1053937981860438178) (lf 66526963769431) (lf 140754200363224) (lf 102265050841116))))) (node (node (node (node (node (lf 1335429) (lf 13892812828) (lf 1335429) (lf 1335429)) (lf 90673421238059478307651596) (lf 66526963769417) (lf 8389615675)) (node (node (lf 5436219409) (lf 139650460008506) (lf 5436219409) (lf 5436219409)) (lf 12752183446) (lf 141302345474257) (lf 3244303)) (node (node (lf 103914654638235) (lf 139653278580836) (lf 103914654638235) (lf 103914654638235)) (lf 69823216705567) (lf 136905372803301) (lf 3359063)) (node (lf 88255274378863047984037892) (lf 1925325) (lf 140203907735783) (lf 3506557))) (node (node (node (lf 73735) (lf 13892911144) (lf 73735) (lf 73735)) (lf 7449468967) (lf 6376087579) (lf 14093884496544902529118)) (node (node (lf 15944596496403) (lf 15301640259) (lf 15944596496403) (lf 15944596496403)) (lf 4362412057) (lf 107598382910851810972958756) (lf 3227943)) (node (lf 6375858207) (lf 4362477601) (lf 16040960235) (lf 3408225)) (node (lf 96218610196643) (lf 13758931085) (lf 13577312605488242360368) (lf 11543830572))) (node (node (node (lf 92919001325701) (lf 123156845821996) (lf 92919001325701) (lf 92919001325701)) (lf 35737416605737) (lf 14832738461) (lf 141304358969569)) (node (node (lf 86871620378758) (lf 1695830) (lf 86871620378758) (lf 86871620378758)) (lf 4362575931) (lf 130857454854342) (lf 3424565)) (node (lf 53328528777233) (lf 15369543813) (lf 68726792429645) (lf 3506535)) (node (lf 97318121824421) (lf 53331750363153) (lf 1007715) (lf 16643981319))) (node (node (node (lf 918828891648401540) (lf 131953610063926) (lf 918828891648401540) (lf 918828891648401540)) (lf 132503030800529) (lf 123160269275294) (lf 3260675)) (node (node (lf 1269787) (lf 15301640278) (lf 1269787) (lf 1269787)) (lf 8389107741) (lf 62129454227529) (lf 3547567)) (node (lf 2886000675) (lf 99135754527527676485861384) (lf 130307497500845) (lf 3539315)) (node (lf 10994736874783114616866) (lf 14832836757) (lf 8523800631) (lf 10201251864)))) (node (node (node (node (lf 4630585349) (lf 126454307012636) (lf 4630585349) (lf 4630585349)) (lf 130303739076749) (lf 16711950553) (lf 2072701)) (node (node (lf 11879456909) (lf 1695808) (lf 11879456909) (lf 11879456909)) (lf 532535) (lf 9445746397716005126304) (lf 3457297)) (node (node (lf 8117288054694580748428) (lf 139653412798566) (lf 8117288054694580748428) (lf 8117288054694580748428)) (lf 105015911309471) (lf 136904835899561) (lf 3490135)) (node (lf 95119098552453) (lf 5436448837) (lf 140203773485231) (lf 3408255))) (node (node (node (lf 1122439) (lf 126455112319016) (lf 1122439) (lf 1122439)) (lf 12819243183) (lf 53332555816989) (lf 14093884494345342271550)) (node (node (lf 10537345173) (lf 16912449603) (lf 10537345173) (lf 10537345173)) (lf 94902964506261946789871642) (lf 130307766132933) (lf 3522857)) (node (lf 10671579287) (lf 811075) (lf 1941613) (lf 3514795)) (node (lf 127005875314855) (lf 647239) (lf 141303419347121) (lf 524295))) (node (node (node (lf 110512261177481) (lf 136350985551916) (lf 110512261177481) (lf 110512261177481)) (lf 62125695672337) (lf 1826911) (lf 141304224686305)) (node (node (lf 1677910025) (lf 15302516836) (lf 1677910025) (lf 1677910025)) (lf 4094124061) (lf 1071984270166769830) (lf 3391803)) (node (lf 53330676293649) (lf 113263121064070) (lf 132507057873125) (lf 3285391)) (node (lf 97318121808009) (lf 132506252353737) (lf 8389599349) (lf 17046683655))) (node (node (node (lf 1187975) (lf 12482773050) (lf 1187975) (lf 1187975)) (lf 417827) (lf 53332690051105) (lf 3416479)) (node (node (lf 10404368998033204142098) (lf 16912449622) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 139100906021021) (lf 57731139051561) (lf 3375433)) (node (lf 11476983971) (lf 128106595131529) (lf 1957999) (lf 3424633)) (node (lf 102815948431523) (lf 12618104422856315822150) (lf 2039929) (lf 131951596797976)))) (node (node (node (node (lf 11074084997) (lf 139648446742556) (lf 11074084997) (lf 11074084997)) (lf 8707709976289488486540) (lf 16711884953) (lf 14020088513050138345532)) (node (node (lf 11879587985) (lf 15435874368) (lf 11879587985) (lf 11879587985)) (lf 4362526745) (lf 7181475939) (lf 3195163)) (node (node (lf 1302559) (lf 138555109113976) (lf 1302559) (lf 1302559)) (lf 140200551833775) (lf 132506789159081) (lf 3490139)) (node (lf 1026915284316102818) (lf 7315628109) (lf 9372026984762097385646) (lf 3539327))) (node (node (node (lf 1122313) (lf 139649252048936) (lf 1122313) (lf 1122313)) (lf 16040452267) (lf 68725987057693) (lf 140754603065566)) (node (node (lf 1237015) (lf 123158724870216) (lf 1237015) (lf 1237015)) (lf 94905178115550791936065562) (lf 1062977070777794724) (lf 3326251)) (node (lf 14966579351) (lf 11953832472922519257092) (lf 68726792478821) (lf 3424613)) (node (lf 6715398561535624495238) (lf 1695943) (lf 9445818464107209818288) (lf 1106006))) (node (node (node (lf 42334217805837) (lf 12214337590) (lf 42334217805837) (lf 42334217805837)) (lf 91880723694654925561987088) (lf 69825498701911) (lf 1157564759124345056)) (node (node (lf 119307280507029) (lf 16107823216) (lf 119307280507029) (lf 119307280507029)) (lf 4362575917) (lf 66527500755045) (lf 3326271)) (node (lf 123705863954585) (lf 44535120453701) (lf 130307900350637) (lf 3441009)) (node (lf 792726454291169416) (lf 8855446076609906966728) (lf 1024117) (lf 94568200896536))) (node (node (node (lf 1433759) (lf 13893058618) (lf 1433759) (lf 1433759)) (lf 417829) (lf 53332555735073) (lf 3383707)) (node (node (lf 1286173) (lf 131956428636256) (lf 1286173) (lf 1286173)) (lf 138551150198940) (lf 136904835916005) (lf 3490121)) (node (lf 3020202019) (lf 7969930299079227113608) (lf 62129856897071) (lf 3539321)) (node (lf 129204361715875) (lf 12618104422856248573974) (lf 17181909224) (lf 92369446043676)))) (node (node (node (node (lf 11074183301) (lf 11274813480) (lf 11074183301) (lf 11074183301)) (lf 4228259887) (lf 136903761928345) (lf 140754468831420)) (node (node (lf 1543675923) (lf 17046683712) (lf 1543675923) (lf 1543675923)) (lf 991297) (lf 1876069) (lf 3178785)) (node (lf 2080595991) (lf 1144019320927797406) (lf 1925227) (lf 3211615)) (node (lf 1368103) (lf 14832771277) (lf 62129722499121) (lf 10470088732))) (node (node (node (lf 79790579942186610048679940) (lf 11543273516) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (lf 1450033) (lf 16980386013) (lf 141304359002361)) (node (node (lf 47830836371475) (lf 136352864600136) (lf 47830836371475) (lf 47830836371475)) (lf 855787295844155546) (lf 108203214782563847118798918) (lf 3178801)) (node (lf 53328528793625) (lf 13490495621) (lf 62129722662957) (lf 3359079)) (node (lf 1384489) (lf 53331750395977) (lf 958515) (lf 15435874311))) (node (node (node (lf 95117487743109) (lf 12214517814) (lf 95117487743109) (lf 95117487743109)) (lf 132503030849705) (lf 69825364418591) (lf 3187075)) (node (node (lf 972865490711134356) (lf 16913129596) (lf 972865490711134356) (lf 972865490711134356)) (lf 68723839311917) (lf 62129454243913) (lf 3440961)) (node (lf 123705863905425) (lf 99135754527527676485877828) (lf 139104396091565) (lf 3539313)) (node (lf 1044931881915941000) (lf 1777813) (lf 8121147479) (lf 10201096216))) (node (node (node (lf 5435957261) (lf 126456320278586) (lf 5435957261) (lf 5435957261)) (lf 1499191) (lf 12986944728738600452128) (lf 3244301)) (node (node (lf 51129505521685) (lf 126459138850916) (lf 51129505521685) (lf 51129505521685)) (lf 69823350956087) (lf 132506789404841) (lf 3260747)) (node (lf 6778331173) (lf 8560262142083443753096) (lf 110620845065368920025317422) (lf 3391869)) (node (lf 1053944579064430763) (lf 53332287348761) (lf 140754200363224) (lf 10469507100))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x247627284d71211 0x247447f84dd1201 0xff420587e6923b 0x10bc228847c8817) (w 0xf0c21a8482923f 0x13fc0d781dc9243 0x1a0c3bc86be9247 0x1b163c086c48d7f)) (q (w 0x1dfc492c7810ed9 0xc336866a924f 0x24a630386128cd7 0x1872495c6710d8d) (w 0x1da437e492d887e 0x24be00183830cc6 0xc6e03880730635 0x1b92498c31105e5))) (q (q (w 0x15741c546e58cea 0x24d63ad87389267 0x199433149378d92 0x3ac33f86638006) (w 0x1996082810300b6 0x1cfa49cc5150bed 0x24f6399893b8f1a 0x1dfa49fc4170bf1)) (q (w 0x250e36e89418f02 0x1e0a4a2c7810db9 0x12c0ee49479256 0x1d8c2e6494984ce) (w 0x18404e47638cde 0x1b4336868c9297 0x19dc3b085cc8d1b 0x253e0af807a929b)))) (q (q (q (w 0x1df24a8c18b0015 0x18543b089538f1a 0x19d436547618b9a 0x25562b1838a8d97) (w 0x1e444abc7710e15 0x13324adc3f112b3 0x1124311495d835e 0x25562aa895492bf)) (q (w 0x19de33b870707e1 0x24ec3b5496188ae 0x13ec26449638982 0x259e1f084ba92cb) (w 0x1e423b7c7710edd 0x1e2a4b4c7430ee2 0xd1c25d496b8f1a 0x25be28784b492db))) (q (q (w 0x222a3a1c7710e85 0x25ac3a94971853a 0x25d64a0875492e7 0x1c9a4bbc3e50975) (w 0x11f44bcc77f0f02 0x25f620b85fa92f7 0x1882396c72f0e59 0x141c2fa497f8892)) (q (w 0xa2409a80c69303 0x1dec37d4983850a 0x261603683830d0a 0x1d4a4c3c5770ae2) (w 0x4cc07949898f1a 0x26364b587249317 0x1cda4c7c6431125 0x10541bd47378ee2))))) (q (q (q (q (w 0x264e3d8800a9323 0x17fa4cac33d0965 0xf3c1be49978c9a 0x17fe32585fe9333) (w 0x14444cdc33d0971 0x1ac63bd86b0933b 0x2a4cfc1890015 0x1b1436e47a78f4e)) (q (w 0x268e28685fa9343 0x269641e82631131 0x2a4a2c9450e69 0xfe42fd49a78f92) (w 0x1a4c3bd86969353 0x1ec44cf883c8d27 0x26ae20f89a28d2f 0x26b617384370209))) (q (q (w 0x17ea4d7c6710e51 0x154c1c549b1883e 0x26d628c85fa9367 0x5ac0cd49b7883e) (w 0x1cd24dcc1df03ba 0x26f63aa89bb8f02 0x1cd24dfc5a9095a 0x1d6c35d4925924a)) (q (w 0x19d434d46bb8f0a 0x1a6e0d482888ceb 0x8bc4e0c12d00f5 0x27160d482829387) (w 0x271e24a84d70951 0x17ea4cfc7b1133d 0x1d6c3c249c98826 0x82435d86129397)))) (q (q (q (w 0x77c0b5800a8d77 0x181c30a49cd83ba 0x18042a48612939f 0x19bc3b685f093a3) (w 0x265e20e89968cdf 0x18724e9c1af03b5 0x77a1d1c3a50746 0x156c25a49d584c6)) (q (w 0x27662a8838a93af 0x1ea4edc18b03b5 0xb6c42849dd846a 0x97c0ee49df85ae) (w 0x278e05780e093c3 0x17d24f2c2db0fe5 0x105c4f149e78c7e 0x27a60d6807a93c7))) (q (q (w 0x1cfa4f5c5191391 0x5ac0ef473f9312 0x15744ec498983ba 0x109c211847e93b3) (w 0x27b617d8328884f 0x18824f7c33d07d5 0x2bc06e49f18886 0xc3414140dd882a)) (q (w 0xc4414349f3835a 0xb0409689dc93eb 0x115c31549dd857a 0x19b6336870293ef) (w 0x75a4fcc30f050d 0x139444c49fb8312 0xc5403d49fd912a 0x18fc31049ff8626)))))) (q (q (q (q (q (w 0x15642b4838a9403 0x281622486231407 0xaea503c52f0c39 0x1bec1c14a09861a) (w 0x283617d82869417 0x188a507c52f0965 0x15d42d04a118a5e 0x28260f68a089427)) (q (w 0x2856078830f0579 0x240a50bca0900f6 0x17243154a1982fe 0x18341584a1b8b8a) (w 0x18bc2e0862c943b 0xd8c041835e8c5b 0x8f411b82ba8c5f 0x184a50fc5270b2a))) (q (q (w 0x9b4168827d128e 0x288e30086129443 0x28961a98505069d 0x954513c3cb0b51) (w 0x28ae24a84a49453 0x115c3164a2d8ba2 0x1be41c14a2f8aea 0x8c403d465f8cbe)) (q (w 0xcfc1bd4a31812e 0x97c03d40498092 0x1e2c3c686c29467 0x28d60c584b48f17) (w 0x18724a9c9530d99 0xd1c25c4a378ab6 0x64c0ed4a398326 0x249c3094a3b8a1e)))) (q (q (q (w 0x139429d85f1147b 0x1a243a786d4947f 0x65c003819c8d13 0x6763c68706832f) (w 0x115c2d383ef0ea6 0xfaa36ac5e90aea 0x19f2383c43f081e 0xe0c02c86f90ef2)) (q (w 0x3ca37cc3c30796 0x2742520c2c3025e 0x171c30949d18baa 0x1cd43bf8a43894a) (w 0x13ec0ec47358baa 0x212c2818818948b 0x12b424a818302fe 0xd92523c4d30946))) (q (q (w 0x253a524c4f5078a 0x13ec51a494f82ae 0x18642e384a4946b 0x19c433987830e72) (w 0x3d2338c6c70d92 0x19a437f4673825e 0xd0c25d46698706 0x1bfe0d482848d8f)) (q (w 0x17d2525c41d0bf1 0xbec1424a4d8a1a 0x1bf637e8382949f 0x23f2528c3c50905) (w 0x24945164a538c9a 0x6bc1424a558be2 0x8ae11581fe94af 0x17d252cc6e50651))))) (q (q (q (q (w 0x4cc07a4a5b8a02 0x24de49b827c94bb 0xd3452fc495097d 0x1a16342806c94c3) (w 0x184a531c29d113d 0x299e2ea8a658a76 0x120a39cc9cb0e71 0x1afc03649cb8286)) (q (w 0xd34261425784ae 0x29a628784b88d7f 0x260a535c53b120d 0x25d42d44a6d8352) (w 0x2452538c61314df 0x29ae28a850f14d6 0x24ba539c19f0511 0xdea53ac49b093a))) (q (q (w 0x29de20f851900a2 0x186453cc7390949 0x29ee2ea85c90b96 0x273a53ec2cb1251) (w 0x8e44e04a7f85a2 0xd924e0c289050e 0x1e0439a4a81878e 0x1c0e38183828e6b)) (q (w 0x1852541c2db113d 0x2a1e3038a85886e 0x21b22ffc5150bfd 0x4b40958287051e) (w 0x2a2614d8836825b 0x23c2545c93b0ef9 0x227a546c86d0bda 0x26bc385412d825a)))) (q (q (q (w 0x26be0ce86ee8e17 0xd34547c35f07de 0x1da433d4a9189be 0x2a4e05b83f28cf7) (w 0x6bc26486310509 0x177c27285f0952b 0x2a6614a8856952f 0xa375c7690dd5)) (q (w 0x45232ec7790cba 0x17c254dc06102b2 0x18043154a9d8bbe 0x2a8622883ee953f) (w 0x2a8e13682d104f9 0x772552c28103b9 0x5c2553c267009e 0x7bc1084aa983de))) (q (q (w 0x14ac0fe4aab8312 0x2abe1e285a8955b 0x1ea558c04b0139 0x206a559c3170632) (w 0xfc255ac2950546 0x15bc3144ab7816e 0x3144f44ab985f6 0x1dfa4f4c287050a)) (q (w 0xedc267466f8cde 0x64425b477f8776 0x16142a985b6896f 0xa5415287d89577) (w 0x252e1e9894a957b 0x21ec443845710f1 0x1a26344806c957f 0x1852560c65f0dd1))))))) (q (q (q (q (q (q (w 0xed42484ac38c02 0x1de434f44918772 0x54603681510d06 0x1a7e23d835707dd) (w 0x2b1622f845d1309 0x2b1e2ee84dd0be1 0xbac564c1f30575 0xc401982829597)) (q (w 0x1f52567c07b159b 0x75a568c2a50546 0x6c0344ad3831e 0x12c55880e50756) (w 0xe0c33686b680d3 0x25ac3b543ab83ce 0x1bec3bd874c8cdb 0x5c22bfc3830afe))) (q (q (w 0x1344a546fb83e2 0x2b560f782ba9297 0x976132825d00f5 0x1292132c0511115) (w 0x25c4e14ad78b96 0x1b363c686cc9387 0xacc368c6e70da1 0x15cc129898495b3)) (q (w 0x240256dc5a10b52 0x1e3a279c4ed09e6 0x75a367c6cf0f02 0x19840014add8086) (w 0x1a2634483088cc3 0x189c2d1812704a6 0x2b7e31485a30486 0x15d4570c4950981)))) (q (q (q (w 0x2b961e8807a95c7 0x119a556c2371559 0xee423444678772 0x165e1dd859688d3) (w 0x16422cac3bb0b29 0xcc0de45918776 0x6de01981b6837b 0x6e22c9c3bb0b25)) (q (w 0xcc0dd41b98066 0x32601880c88377 0xf5a063c031018d 0xed41ed43d7876a) (w 0xf661da83d887b7 0x28c2029c02f00a5 0xc4431e4a318776 0x9e013803e95cf))) (q (q (w 0xce201fc32b066d 0xec423043378656 0x11861d884628673 0x1602231c3b30b05) (w 0xa406145818766 0x69601581a48187 0x28b22c1c5d1138d 0x105402449c789ae)) (q (w 0x28b62eb8a7e8093 0x2a8a53fc517154d 0x174454b4aa38bae 0x2a761fe8a9c952f) (w 0x291a510c5d71441 0xeec50f4a478bb2 0x19c62ea8670943f 0x15fa53ac32f14e9))))) (q (q (q (q (w 0x175451f457f8766 0x1be61d686f8947f 0x1a7a548c5e91521 0x199c001469f87f6) (w 0x199e343806c8007 0x1b2341c68300d9 0x1a3c044406d8d16 0x28e34880a28113)) (q (w 0x5a2094c69d0251 0x1c041c141698d42 0xe6e382839a8707 0x10a2343c7150851) (w 0x1c4c214468b8e2e 0x1a3e3b285cc8853 0x10a22e6c7670b99 0x1d6c37a44298f1a))) (q (q (w 0x1a763ad87448d23 0x222350c75b0eb1 0x1d6c1cd40898eb6 0x1bd639786f68737) (w 0x1a2a37bc72f0e1d 0x1e04343468b8e5e 0x1bce3b886f28d0f 0x1af2347c7710d1d)) (q (w 0x1b9c35746bd8dce 0x28e37380a28d5f 0x5a2094c6e70251 0x1de438e41698dce) (w 0x1a0e3bc86828dcf 0x1982380c77b0e35 0x1dec50546618ef6 0x1a9e3b486a68e0b)))) (q (q (q (w 0x1a02001c74f0005 0x1c8c03646818e46 0xe0e391838280db 0x1aaa34cc6d90d31) (w 0x1b6435b46ab8db2 0x1b5e36c86d68d6f 0xd3a1a8c3b706a1 0xedc1a9434f876e)) (q (w 0x1b6601a800a86a7 0x2a387c3b71449 0x1e8c00547138f66 0x1c5e3e8800a8e2b) (w 0x2a38dc7bd0015 0x1f04005471d8f3e 0x1cbe3db800a8e47 0x2a3a2c79b0015))) (q (q (w 0x1eec005474f8f9a 0x1d6e3e2800a8eb3 0x28823b2c5cf1539 0xbac50b47678c0e) (w 0x223c0f9838a8ed3 0x1de64d982168ee3 0x1a8c37e8547030d 0x20c20c3c65d0cc6)) (q (w 0x27232ec82d0a76 0xc4415d46a38086 0x3c418782be8ef7 0x9bc1388662857f) (w 0x9c618882c284df 0x86a3c0c3d10139 0x15ae1a380230ad6 0x7bc0c481a902e1)))))) (q (q (q (q (q (w 0x98412d8ace8f1b 0x124c319848a8f3f 0xbac03082108c67 0x4be09780c88f67) (w 0x1ede21b81490205 0x16a23ddc24d0b51 0x1bdc1f947bd8492 0x26ce32688928f9b)) (q (w 0x292219cc7210671 0x18a2390c03d0812 0x25cc2d44a0b92d6 0x288631f889e942f) (w 0x210e42189331099 0x24ce229845b1309 0x130a512c3bd0b51 0x1bcc3ab4a49892a))) (q (q (w 0x178c2ba8628953b 0x2b3e28085fa954f 0x26fa4fbc5e513ed 0x2ba6124853f078a) (w 0x189c575c95907dd 0x2bbe3068aa695db 0x27da578c4f70969 0x26f42d14af38c1a)) (q (w 0x2bde4dd84a495eb 0x31a57cc85d0715 0x31e1428289026a 0x129257dc5270b25) (w 0xbf44fb4afd82fa 0x26ec3784aff8c1a 0x2c0e1b184a91603 0x2c1624a84db0949)))) (q (q (q (w 0x2c1e18083030ccd 0xfa584c88f0715 0x25cc2d14ac19582 0x2c362f288ec9617) (w 0x18aa57bcaf70f1d 0x125c2524307860e 0x178c3134b0f8a62 0x10645674b118aea)) (q (w 0x2bbe17e8aee959f 0x1e42589c53d0df9 0x15943114b158d1e 0x2c66413838a962f) (w 0x183418285790c51 0x183422d8306860b 0xecc1d88626860f 0x46c08e862a9637))) (q (q (w 0x227c32088988237 0x2c7617d8aa6823b 0x2c7e1d683b10901 0x120a4c7c98f113d) (w 0x5d42524b21828e 0x924128883c82eb 0xfc405b82869647 0x15a446b838a964b)) (q (w 0x157444c4b278abe 0x237c1c54b299612 0x2cb60ce83f29657 0x16820bac49902e9) (w 0x2612597c3ad0766 0x2612598c7c31156 0x1d2a599c7cf1162 0x13222a6c54d0706))))) (q (q (q (q (w 0x20044c2474b8366 0x12643314b358f3a 0xf0c4c344998dfa 0x261e2d485a30796) (w 0xa6614c82a710ad 0x29c259bc9730b4d 0xfba59cc5430492 0x8ec0db4b3b889e)) (q (w 0x2bf62a48afc967b 0x2cfe30989750b41 0x2d062f284570c4d 0x2d0e49a87850c25) (w 0x168a57ecafd0a92 0x2d1e5118b4592ea 0x25ce31389730b41 0x2d263a386f707dd))) (q (q (w 0x1bdc1f84b4b8986 0x124c2328ae4969b 0x67c5274465891a 0x28ce1338a3295cb) (w 0x1d3a0fec16f03f9 0x8cc0fe4b4f95aa 0x2d4614d8b1883fb 0x184a5a9c2d110dd)) (q (w 0x9342a183291286 0x1b8635086e09287 0x275a5aac68f0f05 0x21dc4aa49d78a16) (w 0xfac2f9861c96af 0x6340ca800a96b3 0x2d7631f85f896b7 0x20ec12486d5110e)))) (q (q (q (w 0x21e41fd834d16b6 0x22141e287ad07ba 0x20744398b590bae 0x143c286887f1102) (w 0x12cc26984f70a0e 0x1c1c43d8b570976 0x175c44285d31106 0x2bc40b584cc8e0f)) (q (w 0xf14548887f09ee 0x2afc43d888107f6 0x187431f864d0c96 0xf8443c834f0016) (w 0x174c44187ad16ae 0xd1c19885d7110a 0x1c1e383833d10e6 0x21f241dc6910e55))) (q (q (w 0x1c1e3838b578bb2 0x2d6621f864d0c41 0x1c1a5afc6f70e8d 0x2d5a383c5fb07be) (w 0x220a383c7070a1e 0x2072383c7070ba6 0x21bc3838b578536 0x2d861f1861c8e0f)) (q (w 0x17e25b1c40f0bf1 0xd345964b658832 0x2da63268b6296cf 0x1f6a5b5c23d0b25) (w 0x11cc1fa4b6d882e 0x2d265a484be88e7 0x12a41b181c10985 0x1c344dd86910d3a)))))))) (q (q (q (q (q (q (q (w 0x1cfc25f41c18e12 0x1cfe49f87da86c7 0x168a52dc41314b5 0xd8c2d34b6f8a7e) (w 0x2dce14e886e96e3 0x119a5bac5030bed 0x2dde31b86390272 0xfba5b5c52716d5)) (q (w 0x2dee3928b79833a 0x70239fcb730e7d 0x18720e0c4d9092a 0x5fc58243dd87ba) (w 0x28bc1a68aea960b 0x221c43d8879157e 0xdc11f81d696e7 0x26342404b7d82e6))) (q (q (w 0x2dfe3058984931b 0x2c4a5c0c2f10c45 0x24ec3774b138a62 0x2dfa5c1c35f097e) (w 0x2cdc3164b7f8c12 0x2cde1808579048a 0x2e1643983fb10f1 0x2e1e341867d00b1)) (q (w 0x21bc2fd850316ad 0x2e2e3d6834e9713 0xa5c40e895d10a9 0x2e2c5b68b8d854e) (w 0x21bc1aa8b890be6 0x4d418e4b6d8e7e 0x7741428289045e 0x207442a836b035e)))) (q (q (q (w 0x1f6c1538297171a 0x21cc28085fb083e 0x1cfc31f886f16da 0xd3419086d4852f) (w 0x221c2f1887916e6 0xdae26f887b078a 0xfe431f886f16d2 0x21cc39f864b1102)) (q (w 0xa5c43f85fb0826 0x21ec1fd836a8dab 0x14645ab436b90f2 0x21ca36ac6d510de) (w 0xa5c43f86d506d6 0x192c440886f16d2 0x12fa14bc73f0c7e 0x12021b5caa70b8e))) (q (q (w 0x2d7c1fa46d5878a 0x2d7e0bf84a48e7f 0x4941944b698e0e 0x11d423b83f1130e) (w 0x186c309846d0842 0x21d436f878305b6 0x17a438387ab10e2 0x1ccc39b819d0b52)) (q (w 0x1086128849516d2 0x221c236c575168d 0x1c1c16d8b650c8e 0x38a23ac25109a6) (w 0x2cb437744778276 0x180c3028ac0930f 0x184c30d83930026 0x26ec4a084a3094a))))) (q (q (q (q (w 0x14ec24a84210eaa 0x140443e881d10fe 0xfec439850d0a32 0x21d42fd84d310f2) (w 0xb6c1fc870710e2 0x2b0614b888510de 0x21f440e853b08e9 0x2b3c286851910fe)) (q (w 0x298223ac297110a 0x12b2530c5e50aea 0x29c41ad8b6582fe 0x21fc281881d04a2) (w 0x24ec269860114c2 0x288c3c187370efa 0xa5c44282db0e0e 0x21fc128846c86b7))) (q (q (w 0x21f428784f7103a 0x221416d870706b6 0x2d5a1adc4d3052e 0x2d5e29d887d0a1e) (w 0x221c23a887306b6 0x2214560887b0c8e 0x21bc1fc85fb052e 0x1354571435b90f2)) (q (w 0x178c2ba8a5e9583 0x144c5c24a5f89aa 0x2204328887b0bf6 0x11f21adc3f906b6) (w 0x25ac39689f70646 0x1c1c30a877d0f0e 0xcc40e04ae38c02 0x1ff405783ef07d6)))) (q (q (q (w 0xd34571842b086e 0x21cc40e887d05b6 0x141c4378887157e 0x1c1c32285130a2a) (w 0x21ec1ad8297110a 0x70643c85e90bf6 0xa1c06f80911565 0x6741f980b713c6)) (q (w 0xd341af86570dde 0xd6c43b87ad078a 0xcc444085e909a6 0x10dc3fe80af07d6) (w 0x10ac43d8297110a 0x184c4ba8420957f 0x146443e881d0a76 0x2214383886f0a1a))) (q (q (w 0x11da571c4d3052e 0xd9424180b7006e 0x674379872d07e6 0x11de3be87830f0e) (w 0x22143838abf0c2a 0x17a4269835b052e 0x2b8c439834d078a 0x2afe2fd887b1102)) (q (w 0x17ec14b8b571109 0x11dc30d4ae390de 0x1a3403e8ab288ef 0x11642b785770c7a) (w 0xcc45488b83089e 0x1c0c3fe80af07d6 0x11dc2158433086e 0x1eac438887515c6)))))) (q (q (q (q (q (w 0x221438388770f5a 0x17ec269835b052e 0xd341e288870bd2 0x1d544dd8b5e88ef) (w 0x207429d84210f5b 0x21cc286851910fa 0x180c302886f08ee 0x1c1c55f85c70c02)) (q (w 0x134c43d8297110a 0x21ba210c8810bf6 0x704210847785b6 0x70643c8297110a) (w 0x21bc12887ad0b51 0x221429d87070b8e 0x9444374421852e 0xa5c442870714e2))) (q (q (w 0x11ea3d6c87b078a 0x1eb255fc61112f2 0xf1429d842108ee 0x2204439887d103a) (w 0x13f428084f70a06 0xa5c44281c110fe 0x7062fd84d310f6 0x108626f834d06c9)) (q (w 0x137c1a6857716e1 0x70620b81c088ef 0x2b141f7835716c9 0xf241e0819d0e6e) (w 0x1df43c185790ae6 0x9445118b4714e2 0x140c43e881d0a76 0x1eac438887509ee)))) (q (q (q (w 0x180416d835b0e0e 0x21cc2698297110a 0x220420e85fb08ea 0x221c2f2886f0ca2) (w 0x288a3d6c1c10c8e 0x2a2e29d8a611516 0x2b8e55389690989 0x6862ba83010342)) (q (w 0xf242108a9d0b4d 0x2b145764a9d8076 0x14cc0d08541153a 0x143c40e8251168e) (w 0xd342ba8a8b10fa 0x21d42f287ad10fe 0xd6c38387ab10e2 0x191c443860105b6))) (q (q (w 0x21cc2698297110a 0x220420e85fb08ea 0x21e40e0886f0ca2 0x14ec2738a708343) (w 0xa5e0cf84c48383 0x6841adc29d0fb5 0x11d611e831c8343 0x140c26747078c62)) (q (w 0x1eae4a28328899f 0x76a0d0c1a110dd 0x76a3d6c0190046 0x18523edc015003e) (w 0x15cc4c2487192f6 0x180c30948738af2 0xc0c4c245338a66 0x220604c837690eb))))) (q (q (q (q (w 0x17da4a2ca6f0c35 0x24fc1ad497b8a1e 0x28aa0d0c86f0342 0xfca1adc53b02fe) (w 0x9244a24a2b869a 0x2a7605b828894df 0x2d5e22c84511309 0x1c225afcb7b08f5)) (q (w 0x26bc1fa4b699282 0x2dc6328893e96db 0x2602571c57515c5 0x191c49f49818ca2) (w 0x2dee27b85fa96e7 0x18525c2c28f10dd 0x2e2e2168b898c0a 0x24e25c6c50f0bf5))) (q (q (w 0x2da430a4b8f8c8a 0xd7a5b4c6051542 0x2152580c4a31602 0x2e320d0c1a1170a) (w 0x2bc1f54855882e 0x2a9c2ba8b0a970b 0x2c2e58586289723 0x2e425c9c7391445)) (q (w 0xd341f74b9589aa 0x2e660078336972f 0x20604080830b51 0x86c10885530401) (w 0x68414f88828107 0x88410e84c08403 0x2e76320861c9737 0x394070812b1465)))) (q (q (q (w 0x3825cfc1af03ba 0x1322095c0e50256 0x3140714ba18b0e 0x2e9604980e49747) (w 0x11ea492c9250949 0x2e225d3c42f08a6 0x29e44e84b898862 0x2ea6052827c94f3)) (q (w 0x1262145c0c50515 0x35c1444497892e 0x2eae1e2847a8933 0x75a5d6c20110dd) (w 0x6bc1444baf833e 0x10bc229847c9763 0x180c29b86129767 0x8d411c8170976b))) (q (q (w 0x276646d89d88473 0x2bb25dbc8db12a9 0xfec22b8b490b8e 0x17ea576c34d0bca) (w 0x2b143154bb98a06 0x1df41e083c912d6 0x15e42ea86130382 0x14ec2738b0b0ae6)) (q (w 0x2a5ddc6010bca 0x201c1c54bbd8046 0x2efe28184cc900f 0x1b642664bc1835e) (w 0x2a125e1c1930316 0xb6444e4a858c02 0x107c4c14bc585ce 0x6bc2668035069e))))))) (q (q (q (q (q (q (w 0xb025e3c5030bf6 0x76a5e4c52b01e6 0x122a5e5c1d90126 0xa4442b4bcd88d2) (w 0xa3c40d4bcf8536 0x1f725e8cbcf103e 0x2f5614d8bd38542 0x2f5440f829d0fa9)) (q (w 0x2b5e56b827c97af 0xc845054bd98e6e 0x15d45118b470efa 0x38a505c6010bc6) (w 0x38a5edc0df002a 0x6cc1444bdd80a6 0x284c238862697bf 0x1df44b584d50aea))) (q (q (w 0xfaa238c7850d42 0x77a5f0c0af082a 0x1440ef4be3809e 0x1f725f3c51917cb) (w 0x13542604be98526 0x2d343a34beb892a 0x2d3622b857517d6 0x15d43be893b17d5)) (q (w 0x2fbe14e899297db 0xa745f4cbe910ad 0x2fce14e888e97e3 0x22425f6c5e317d9) (w 0xa7444e4bf5853a 0x2fe614e889897ef 0x11ea5fdc5e31581 0x250439686110b3e)))) (q (q (q (w 0x2afa5fec78f0f2a 0x2ff45a0859d0b36 0x6f25fec60108ae 0x13542524bff9312) (w 0x27443eb4c01892a 0x14ec6004c038fd6 0x18fc2fb4c058baa 0xbc01981dc980f)) (q (w 0x302e32888989813 0x303644f86451131 0x303e44c864b1139 0x2e4e29d8b931809) (w 0x304644b824d1095 0x304e428863f10a5 0x304c1268a211139 0x22441268844982b))) (q (q (w 0x1e0c39b84aa982f 0x30664de84a48957 0x2d1a5c9c5d51725 0x227260dc5d50a76) (w 0x68260ec89f180e 0x14ec5ca4c1f8c0e 0x12dc3f54b958c02 0x14bc2a1853b0fae)) (q (w 0xe861d083da9843 0x18a2611c19303bd 0x30962f183010afa 0x2252613c1670349) (w 0x67c5f54c29853a 0xbec3a982851276 0x14ec26a8b950b46 0x225a5cac5e30aea))))) (q (q (q (q (w 0xa744494c2b853a 0x186c2dd8616985b 0x186e0ce8a928c2f 0x10c617c18f03bd) (w 0x5c0ee4c3184c2 0x260c5f84c3383b2 0x301261ac29d0f62 0x10825a1c53b1686)) (q (w 0x1d9c3c180d10de6 0x64441e85430c26 0x30de30385d702e6 0x77c37980370841) (w 0x29c4309823f0f06 0x14bc25a4c3989be 0x181c2eb8c371872 0x2d0c0b98c38986f))) (q (q (w 0x181c61b8c290a76 0x30de2eb81a116a6 0x130c3e6c7cd0e8d 0x2fba61cc5e9092a) (w 0x2dc61c88951472 0x6a461b8311050e 0x137c1a68c35033e 0xd3c5fa895d1856)) (q (w 0x1ec44458c0d078a 0x17ec1fc829d183a 0x30b45f8862513d6 0xa746064c1d8c8e) (w 0x6b418b8284986b 0x7645e58268986f 0x120c4bc861684d3 0x10240a184371877)))) (q (q (q (w 0xcc1444143878a 0x245f74c3d8062 0x1bd42104c3f800a 0x130c61c8747019e) (w 0x260c2f4834d033e 0x310e1a280249883 0x30d41e28c4117e9 0x30ac2048495187e)) (q (w 0x2fc461689711852 0x3074269850f0a06 0x3076323862513d6 0xfac4a0842b0c2d) (w 0x2c0426183310e82 0xfec2f4834d033e 0x14ec24a87e71306 0x143c28187eb0fda))) (q (q (w 0xf143cd84d30be6 0xc4460f8612986b 0x2dc3a082871282 0x17a424a8c390986) (w 0x1fac29d8983033e 0x1fb426f834d1472 0xfe43f3834f12ba 0x1fcc3cd8c350bf6)) (q (w 0x1fa432287ef0c7e 0x1d1260fc7e10c8e 0x307c3cd8c3594da 0x1fcc2eb87dd05b6) (w 0xfec3f34c1f8c7e 0x1e1c39684831883 0xf144a28617064e 0x30d2622c5d705b6)))))) (q (q (q (q (q (w 0x311421b87d30166 0x143c3f5853b186b 0x1fcc3f0879b09a6 0x1fa432287ef0c7e) (w 0xa3c3ec8c1f0c8e 0x31164f58c1d0fba 0x25743f684df1869 0x17ec1f4834f1842)) (q (w 0x1f843cd8c1f188a 0x1fbc31f87f313d6 0x1f6432387e90c8a 0xfa660e87dd051e) (w 0x257621b81491875 0x30142d4819f16f9 0x1cdc35084c306ca 0x1e0c3c2893b0de6))) (q (q (w 0x2df629d84950efa 0x30763ec828f0fb9 0x15bc5a44c1f8622 0x307c31d8639089e) (w 0x2df430986070342 0xf143f385e9069a 0x27ac3f0840f0fd2 0x17e41fc85f709a6)) (q (w 0x17545ba87ed092a 0x1fbc4bd87eb0a76 0x2dda5a4c3e91272 0xd8c2d04b778ade) (w 0x17a41a68b7706c7 0x17dc2698b778fce 0x1fa41e287eb092a 0x18e25bec7e10fde)))) (q (q (q (w 0x12fc2b7859b13da 0x1b943f385e9069a 0x120c39287311276 0x10ac17887d30292) (w 0x14bc29f861d0fae 0x2d8c3f483c516fa 0x1fbc2fb84d30fc2 0x1fac24a85f907f2)) (q (w 0xf145bb4b7d8fba 0x18da5bbc49508d6 0x1fa4242863b16d6 0x188430f852f16ee) (w 0x1f845a487f316fa 0x134c4bd87eb13d6 0x17e449c87ef0bee 0x12161f48b750fda))) (q (q (w 0x2d2624282db0fb9 0x1fcc30f852f16ed 0xb142fb84d31692 0x1fb42428b630fd2) (w 0x1fac49c87ef16ea 0xfa44f587e112f6 0x2d2609b8282890b 0x14fc0c189371801)) (q (w 0x2d8e5fb8484926f 0x2d225b5c01903ad 0xfd25a4c4670632 0x1bd437b8421019e) (w 0x2d240cf84c30e8e 0x113c2078c2d078a 0x17e41fc85f709a6 0x30ac1a685e9092a))))) (q (q (q (q (w 0x12141f4897116ea 0x149c1ee4b7793d6 0x18ec31b83170b26 0xfa42cc8b750bf2) (w 0x130c0cf8b4887bb 0x17a424a870d0d3a 0x2ddc1ee4b49869a 0x2d8c5f8848517ea)) (q (w 0x30a424243dd890a 0xf761f4897b07ba 0x2cea5b1cb550c25 0xd8c2b786371692) (w 0x12542f4834d078a 0x25c46158c2d17ea 0x2dd424289eb17e2 0x14ec1fc85f709a6))) (q (q (w 0xf741f485f9081e 0x2cee188863887bb 0xfa44bd83dd1851 0x2e3c5fc43dd890a) (w 0x189a1eec3dd090a 0x2fc460e43e98c02 0x2d265f987e4890b 0xa123cdcc3f0f35)) (q (w 0xfba5bbc289026a 0xcd44974b7d88ae 0x15ec3f6492f8666 0x2fce4fb87e697e3) (w 0x1afe26c84950d7d 0x7640cf81af0fda 0x1fac4e887d704c6 0x17943c9869d096a)))) (q (q (q (w 0xfd25fbc5150fce 0xd34240870b8e16 0x26142bf80b7078e 0xc8c1808521050e) (w 0x27dc5a082fb0606 0x1e643f1859917ee 0x14bc4f587e10fbe 0xfe421684330c26)) (q (w 0x17ec3f384570bca 0x180430a8515090a 0x1fcc2eb87dd05b6 0x1fa41ee87f50c96) (w 0x300a290c9390ca2 0x1d122bfc193031e 0x15fc4e887d70312 0x2fde1ee87f505b6))) (q (q (w 0x2fdc3f5818b0e89 0x1f7416d85210afe 0xf743fa864b0fe6 0xf1c24045219272) (w 0x178c52b87ec8aff 0x2fde316862705f6 0x114c438832317e5 0xf743fa8601085a)) (q (w 0x1fcc2eb87dd05b6 0x14843be896b0c96 0x24e432887e91352 0x6bc5f844538a2a) (w 0x10cc1e38285130a 0xc8c180847d0902 0x2fdc5f982fb0606 0x1f743ef87990fc6))))))))) (q (q (q (q (q (q (q (q (w 0x1fd432587f30c02 0x1cb43be896b07ba 0x12144d485210f0e 0x1f8449c86510fd2) (w 0xc8e229851513d6 0x1fa419184570fcd 0x24e432883dd0fea 0x136424a8b4a8647)) (q (w 0x67c0d78c2b069a 0x30a45fa879b1306 0x10245fa84570bca 0x24e44b88651185a) (w 0xc8c4f583dd14c6 0xc8c5f785151472 0x2922191c79b14da 0xc8c242445389b2))) (q (q (w 0x148620786568647 0x1e6e26f857515d9 0x21a24c1c0cb0909 0x28ba4d4c293054a) (w 0x24ec4b58beb15ca 0x60c29f8c009493 0x27ac4b84ae58bb2 0x2d2e0658bd692e3)) (q (w 0x2d2a5f7c50d1391 0xbbc311497192e2 0x6b4186828497e3 0xd3e01a834e97e7) (w 0x25c4448879b1855 0xd3c5e04bf7853a 0x25c41aa898317ee 0x10b4439897292e3)))) (q (q (q (w 0x25ce300853b0866 0x2d2a5fbc5550c3d 0xa94419497192e2 0x307627d84cc9807) (w 0xa9460fc29d1135 0x2b760c78adc9843 0x307261aca571215 0x64c4d34c3b835e)) (q (w 0x25c46104c458316 0x311e1fd88ec92e3 0x312624a84d90949 0x312e45c879b11cd) (w 0x12a2626c8e30715 0x313e2ec8335030a 0x314628a86510bf9 0x314e1e284df06bd))) (q (q (w 0xb02096c12d02c1 0x2440294c5583e6 0x32609580c880a7 0x1cca62bc7330951) (w 0x8b40de4c59929a 0x6f60238a3b03be 0x1e02116c16f0371 0x684441478180c2)) (q (w 0xd4601a83509107 0x1c3a1a9c03506a5 0x236c1c5470f806a 0x2c9e2ac8b269477) (w 0x224a601c2a11805 0x2c9c4214c5b9816 0x2d4e16d8b529087 0x2b725dac5d51769))))) (q (q (q (q (w 0xb843db4add84c2 0x298626a8a608f6f 0x29b2543c2d5150d 0x13ec5e14a6d8012) (w 0x4b6048812c9787 0x2cd24e0cc3d1381 0x23545984805900a 0x2cce4708b329663)) (q (w 0xd6a59ac2eb169d 0xb844ae435b89c2 0x2d0e2ea8b4292bb 0x24ca5a7c5e91659) (w 0x175457e49338762 0x1196248846495fb 0x11da248c3b11589 0xec45ab44778bd2))) (q (q (w 0x7062ea81c0958b 0x2df2439c3b310e5 0xcac4974b578bca 0x15ae00e856a925f) (w 0x2e7a574c4f515d1 0x17a45a64b7d89fe 0x2b6e5978ada969b 0x2c1256fcb1b15bd)) (q (w 0x175c1ad4b058bb2 0x250e16f894286b7 0x2ba22b5c3450ad5 0x178c2384ae982fa) (w 0x2c6e26a8c3888e3 0x2aa2597c41d18a1 0x144c4e44b9f8312 0x5c411a831c8a27)))) (q (q (q (w 0x185a61ccb77050a 0x31762a38c518866 0x84262fc5290575 0x251c30c4c6183da) (w 0x186630385d71546 0x18622a7c54f0969 0x186617285490306 0x189a3a8c06d0ea1)) (q (w 0x27424a3c62b0452 0x15d457a4c63924e 0x20c43cd883698cb 0x23e4324891098cf) (w 0x191c44946499232 0x17043094c69913e 0xea43104c6b8b72 0x31be31f8c6d8c3e))) (q (q (w 0x12b2638c41f069d 0x13bc45e4c738a76 0x13d445c4c759202 0x20ba63acc7509d2) (w 0x31de416883109aa 0x31e626d84e91211 0x31e447f84e11201 0x8bc18f4c7798ee)) (q (w 0x31ee16d8b9298f3 0x208c4148c67105d 0x159c1c54c679056 0x85c2b0877898fb) (w 0x5ac3d9807a8ac3 0x2415f80c7061a 0x28123bcc1ef05d6 0x1e6c44b4a0585d6)))))) (q (q (q (q (q (w 0x224c44c888b113e 0x158432b85f698ff 0xafc186807b00c2 0x2417584850ef6) (w 0x1ea15fca0503de 0xb0411c8c818262 0x2417581890f66 0x83c29647b383de)) (q (w 0x1da418f8239047a 0xe2c4ff82c10262 0x24175806500c2 0xd3c268420f83de) (w 0xc442424a1f943e 0x5ac28e8a1f1907 0x85c10885610962 0x7bc17582bf0f66))) (q (q (w 0x155c63e42bf841e 0x7bc17582c08f67 0x31d4273882c98fb 0x18044fb4c758b32) (w 0x321e0d98a1e990b 0x195c643851d0bed 0xbac3d984850ef6 0x1ec13081ef140a)) (q (w 0x31f4098825d045e 0xc7a643c2bf0012 0x4c41178c83018e 0x8640b582bf18fa) (w 0xbac10781ef190e 0x1f74150881e857f 0x6342b386c6863f 0xbac15f8ad48d8f)))) (q (q (q (w 0x2412e8560857f 0xaec1608131041e 0x31e212ec1ef05d6 0x2aac3c6826113fe) (w 0x83c175800918f3 0x8bc5d2807a9907 0x195a5d2c1311386 0x17ea643c93f0ef6)) (q (w 0x105c50f8c898a3a 0x27fc0ac80de9917 0x5ac643812f1916 0x2e9410b82110f66) (w 0x83c098825d1906 0x2bc20b82bb0582 0x7bc00482eb057e 0x103c64442bf940a))) (q (q (w 0x8440b58a1e974b 0x1ea641c1ef042e 0x270c117848b0136 0x4c400484691906) (w 0x320e0f782bb0582 0x322620786470bf1 0x8660c687b30431 0x11046448c831749)) (q (w 0xaec107821904ba 0xbac0f782bf081e 0xb04107813118f2 0x7bc17580090576) (w 0xf941f08114857f 0x14041a98377174b 0x1ec049809b1392 0xddc28083528127))))) (q (q (q (q (w 0x8bc0494c8386fe 0x1212049c4131386 0xe843b4844117c2 0x4bc06e84848743) (w 0x4be4b58c8481bb 0x1e0406e8c870ef1 0x9745028c830742 0xb040988093042e)) (q (w 0xaec1078ba50012 0xbac15f841303de 0xe8604a83a081bb 0x17e23c0c4410915) (w 0xe8423487810cae 0x24c10b8ba501ba 0x9741608131041e 0x28140f782eb0576))) (q (q (w 0xe8615f84130012 0x27fc188804d0909 0xafc15d80090742 0x37606e81ef05d6) (w 0x195c0ad87790909 0xb04098809301ba 0xbac15d825d041e 0xafc0048a0503de)) (q (w 0xc440ac84848127 0x2406e809313fe 0x17e417581ef0576 0x207a049c2bf0826) (w 0x20c441b882f18f6 0x225206ec82d106a 0x1e3c12889bb180a 0xafe3008aa71722)))) (q (q (q (w 0x245a1d0c29b113d 0x24644858911057e 0xafe15f83a08ef3 0xafc3c0c29b112d) (w 0x27fe14d8898857f 0xaa444e42bf857e 0x3743bc82bf0553 0xaa441a40dd98ee)) (q (w 0xafe14d88328553 0xc4455a87799136 0x25fc06ec2fb01ba 0x14ec48b4ba585d6) (w 0xaa263dc9031222 0x86412e8c7b0a76 0x24c17581ef041e 0x20b414d88948553))) (q (q (w 0x83c10c82a9190f 0x20c2154c2eb03de 0x24c5d282a913fe 0x25fc12e81ef0432) (w 0x207a154c20f05d6 0x2e9615189ff853e 0xaa45d28a191065 0xbac0f782190126)) (q (w 0x31f40988c79041e 0xaa610782eb0012 0x9841178c8118f9 0x83c17580091556) (w 0x18cc1ef81149557 0x26c32d86530882 0x31f4098825d00f6 0x281404989c3045e))))))) (q (q (q (q (q (q (w 0xaa41758009041e 0x14bc0b980dc8553 0xaa410b82110ac2 0xbac0f782190126) (w 0x2b541078a051556 0x27fc41940dd85d6 0x6ac5cf420f8126 0xaa614d889a842f)) (q (w 0xaa21efc29110d1 0x85c10780930546 0x8c42ca409381ba 0x83e55a83de81bb) (w 0x290a10bc1b30509 0x1b2449589350f06 0x15860bf88fe87bf 0x2442319cc651801))) (q (q (w 0x1ea279c83109e6 0xd3a329cb7717e6 0x140c2668a059392 0x62c4b74aab8356) (w 0x14bc29f890512df 0x62c287826895ab 0x2b9426a8af498cb 0x25ec2908b8c95eb)) (q (w 0x246c2ba8af5120a 0x22741268ad50b32 0x21ac0d482850622 0x237c0498851051e) (w 0x148644e8aab121a 0x21aa56ac53f15e9 0x191c2334af5851e 0x2ac40e8897c98f3)))) (q (q (q (w 0x298c1de813b0fea 0x1540b885a90652 0x1d5c102820903c2 0x1cf439b86e50d7a) (w 0x934572853f0306 0x238c42982d70ca6 0x2414282fb0622 0x18fc4bf41d189aa)) (q (w 0x3206177886d18fb 0x32020e8c1a903a1 0x74629081d1051e 0x1dec640c28f10c9) (w 0x31bc30f856d03f2 0x16640e8890f0c7e 0x127c29082ef1556 0x238c31f863683a3))) (q (q (w 0x31f20fcc3bb0772 0x255425a4c6f85de 0x31bc483818b0a1e 0x14840fc809303a2) (w 0x23fc62588f283a3 0x312e3cd884092ab 0x211260bc24d182e 0x15d460b8ad51896)) (q (w 0x312e1268ad4982f 0x305e2ba8c17108e 0x46419a814f170d 0xfc410484ad0daa) (w 0x67435e89bb0e5a 0x1d4c3af87550eba 0xf141fd85a9166e 0x17642f2845709ce))))) (q (q (q (q (w 0x23a445d82d70306 0x1efc4258c1111ea 0x27ac4aa8c1711a2 0x14bc2b1811981ee) (w 0x31b4225864d0c46 0x31f604982ef071a 0xf0c2738333137d 0x23d445d81830bb2)) (q (w 0x255460b884b1822 0x14bc049811913d6 0x46663e838b0aaa 0x27c2425c23d0b2d) (w 0x6242b649bf8c9a 0x31942b649f18316 0x1e40d48aa90352 0x16641c2838913e2))) (q (q (w 0x1e41478af880f3 0x26fc08c8389070a 0x744177895f05de 0x31fa03cc5211556) (w 0x26fc2cc889113d6 0x227a08cc62505de 0x148403c811918de 0xa7c46d40799556)) (q (w 0xe145a8888e8233 0xa7c44741d18712 0x14244cd452191b6 0x26fe147885c8adb) (w 0x288a57cc1bf03a1 0x9b44a64c6585b6 0x25f43f24c6f8c1a 0x10fc24447e5854e)))) (q (q (q (w 0x31f624a87628913 0xc8a645c64f1259 0x235c3f2882712fa 0x191449f47e58a42) (w 0x1f9428a8b50991b 0x148446b8389070a 0xfec1f84385911e 0x1f962a186128713)) (q (w 0x235e2a084390c2d 0x26fa5a8c54118a1 0x31461dd83b915ce 0x209c0d785030efd) (w 0x107432b477f95f2 0x25ee467897b171a 0x25ec46d4c8f972a 0x184c14f8b490a76))) (q (q (w 0x209c2cc878f1282 0x175c1c2860f15f2 0x4624bdc8e30c02 0x234c4df81198efe) (w 0x18041c2897b154e 0x236a3bfcc5111c6 0xa7c5a48321191e 0xbfc42e811911a6)) (q (w 0x166462888e30efe 0xe143078af9104e 0x2be442a88268233 0x1dfe14f88db1692) (w 0x236e29d849516c5 0x231c2f4877f119e 0x9b430385d7070a 0x134208cc11910ee)))))) (q (q (q (q (q (w 0x234c147885d035e 0x209c1db83bb0232 0x150c5a3411995f2 0x140c263477f849a) (w 0xb6c08c482791a6 0xf2c5904119911e 0x21de1a68c5290bb 0x237a447c6a7160d)) (q (w 0x188a0fcc11903f2 0x27ac45948cf85da 0x234e32685f89167 0xbb410d48e3883a) (w 0xe143cd88b292f7 0x7e646381f903a2 0x209a1c2c50312f9 0x7441db83bb03f2))) (q (q (w 0x1934207848883a3 0xed41dc81d11196 0x466290811911be 0x74648585151211) (w 0xb6448b897f1025 0x201a0fcc2c505b6 0x2caa1dac449088a 0xed41dbc815088e)) (q (w 0x11f41c88480876b 0x204c22489168723 0xeee20989ee8773 0xb1416b8b17109d) (w 0xd061a0800a8913 0x217a290c4e90949 0x208a2f3c5e70bca 0x23fa403c5030a02)))) (q (q (q (w 0x22ea413c82f171a 0x20b2459c82f13d6 0x772463c50309ee 0x20a204ac0950136) (w 0x23a45e382a10bca 0x232e2f385e50bc6 0x291246fc4ff18f5 0x2b744d349bf9786)) (q (w 0x291619883ea93df 0x176c2f288cb11d9 0xe2e08c838a9197 0x2f1440a82db0ffd) (w 0x2c861a283ea95f3 0xb1c44e4b498166 0x31462f7888316a6 0x277c44e82e51079))) (q (q (w 0x5fc29d84a4991f 0x43607a810c9923 0x2242649c5591899 0x23c264ac8570bda) (w 0x1ea64bc90f0bd2 0x4643b4407b8232 0x277608c89dc8ed3 0x27024a7c119129d)) (q (w 0x4644f449c18232 0x2ace08c8ab293d3 0x1e7a4e1c1191385 0x464519479f8232) (w 0x2df608c8b7c9467 0x862049c1190125 0x46412e42198232 0x1ece08c87b284bb))))) (q (q (q (q (w 0x194a501c1191405 0xd0c1c541198232 0x32662f488ea8ca7 0x12bc30e4c9b9212) (w 0x10ac23f44af87d6 0x24342f488ee993b 0x32862f4885e993f 0x328e43285ed11d1)) (q (w 0x23fa2f5c5eb1941 0x2392650c8e70bd2 0x20a2652c8f50bd2 0x22d2653c82f0bd2) (w 0x203a654c8bb0bd2 0x1532655c8090bd2 0x17a444b45238a46 0x17ac651454d9122))) (q (q (w 0x328e2228b088bd7 0x320a656c5631611 0x17a44484c838662 0x18fc32388fa995f) (w 0x23ec529891a91f7 0x294e17d828291f7 0x23c42f48bc7121d 0x2d2c1ee88cb1696)) (q (w 0x232e14e8c950196 0x2d2e4618519106d 0x29962e085b914c9 0x13e627c8bb71329) (w 0x2ede2b485591475 0x183c16c83b90911 0x22642a88b288773 0x2ca6163881c8913)))) (q (q (q (w 0x325648585e911d9 0x28ea658c33f07d5 0x28ea659c5670aae 0x111c5a44cb598da) (w 0x170c2dc8c909693 0x32de2b1861c9923 0x32e643485ed11d9 0x2e8265dc4451899)) (q (w 0x194c25c4ba189fe 0x32fe0d6807a997b 0xa32501ca030c45 0x177c474428d8622) (w 0x12ea64acc950bba 0x112c51d4cc18aaa 0x21bc16787fe9987 0x22161638884998b))) (q (q (w 0x331416c82c70ff9 0x2d4c442889c998b 0x331e2c684d0910b 0x3326268870f0991) (w 0x188a465c8cb1841 0x1f9a225c5690896 0x23a2610c7f50bca 0x325e64b85e30bca)) (q (w 0x2a6c665cc3d0ed1 0x112454d8768999b 0x214c4438ccf815e 0xb6416b82c7102e) (w 0x334616287d1113e 0x334e414829b1121 0x1794544ca89113d 0x27943ee45e599a6)))))))) (q (q (q (q (q (q (q (w 0x2c36586891893cb 0x33565dc8c710999 0x325c28181af1842 0x140c28c83509843) (w 0x2c344658c2086a3 0x179c54645e58bca 0x2d1430945e58bca 0x2a364be8bd68bcf)) (q (w 0x1ea586c15901c9 0x1345864b45809a 0x6d4062807a9843 0x30f45598285050e) (w 0x335e02080e4992f 0x18fc66cc93f17ad 0x1045864cdb8bca 0xc4459a8c97015a))) (q (q (w 0x314457c8c8f05b6 0x2c6428f8ac4966b 0xfac215844708f6 0x2bc25183310666) (w 0x95412287370e5a 0x7043c187870fee 0xfec1e28a6512ba 0x20c441688230cba)) (q (w 0x20843d0882b106a 0x17cc59a8cd30536 0x17942e185c10b72 0x336c5eb850109a6) (w 0x24fc54684f709fa 0x18fc49f4b3597ae 0x336e46587dd19a7 0xfac566856b0015)))) (q (q (q (w 0xc440498acb015e 0x2be4647842b047e 0x18442d482c518a2 0x105c3c1875718d6) (w 0x2274648853b0e6e 0x226444583c519b6 0x1f7440f8893112a 0x13dc27e8501166a)) (q (w 0x17042dc8a8d09a6 0x1fb22b5c5e51196 0x1532565c7e70bd2 0x15ae2b58ca70536) (w 0x17942b5864719b1 0x6bc2818cd48ad7 0x1ea628c3dd166b 0x4ac0728025011a))) (q (q (w 0x31ae0d481cd0016 0xa140eb804b1565 0x31ae61e8c3718d6 0xfec23086e70cf9) (w 0x11fc091842700b6 0x1edc21b89ad12ba 0x2940578cab064e 0xf140e0823f18d6)) (q (w 0x4c19981730306 0x12945148ca90662 0x25f426985190946 0x19d439b86a10e5a) (w 0x1e243c187850f0e 0x2e346508a650a76 0x18942e185c10b72 0x326c65288cb1596))))) (q (q (q (q (w 0x18fc64f82db0c8a 0x276a009cc510a9a 0x2acc4f441238352 0x105c0094427987a) (w 0x24fc62888cb1596 0x2dcc4658c511596 0x15ac4658c511596 0x6cc26640138bca)) (q (w 0x213c65984ba8a9b 0x15962b284ba8ad7 0x16ca33ec0130ef1 0x5644a546e78136) (w 0x252e2248b848f6f 0x1d5c2d0856f1991 0x170c2dc84a50e6e 0x27ec4d349db992a))) (q (q (w 0x2a524fdcadd04c2 0x14fc4ed4a658a0a 0xf1460e890309ce 0x276e64a88bf069e) (w 0x12c4fd884f14ca 0x6bc3208911084e 0x299646587f1192a 0xdfc54ac3e501c9)) (q (w 0x1440ee8095012e 0x32540d784270a0a 0x252a565c8cb0fe2 0xa1451d89310746) (w 0xe8e1a78cc7196a 0x109c565804b13f6 0x32540d788cb0fe2 0x2b2e5d88c949477)))) (q (q (q (w 0x2dce46584150fe1 0x24445c2ca331245 0x27ec4278b7313b6 0x2b2c06280d9084e) (w 0x6bc3e48a651476 0x36646587f1192a 0x213c27d81831205 0x109c02589fb1796)) (q (w 0x184a51dc173035e 0x150c48183310956 0x2544888bc306fe 0x16e42828a7f13a6) (w 0x27ec42785c30b82 0x276c20a81af0096 0x27ec4278b851222 0x245c21382db0096))) (q (q (w 0x1f2456580d9018a 0x1fc464a8a3b035e 0x10fc23240d99196 0x57c03983a30c86) (w 0x109c02581af13f6 0x232c3f88c950c86 0x232c3f884110f92 0x3921d1c0d911f2)) (q (w 0x1b2c13e80a50822 0x24442a186130f12 0x57c4fd8b85109e 0x2b2c06284270096) (w 0x23e41d1891705b6 0x32540d78a3b01b2 0x1f242e085c50b72 0x226c33e88cb0fe2)))))) (q (q (q (q (q (w 0x1f9a009c5e50026 0x187a06cc7d90bda 0x191c47b43a385da 0x4c5e844658c8a) (w 0x16e60ac807a8957 0x140c465897d01b1 0x4c2f584ab0026 0x12ea009c0131972)) (q (w 0x269a06cc347032a 0x2c40724195842e 0x170e1de835e8957 0x22422e2c4491701) (w 0x4c2ef85e5853e 0x17ae02381d68027 0xde22f6c1af1741 0x188a33ec0170046))) (q (q (w 0x11244bf865913b2 0x10dc2eb88708fb3 0x2b439748cb8c02 0x28ee056874e93b7) (w 0x1de2532c1491195 0x31c45df4779882e 0x25fc48b4acb835e 0x14fc50b8afe96e7)) (q (w 0xbbc4278883049a 0x240c48b8b7305e2 0xc0c0974a179222 0x2ff463289730efa) (w 0x18040e0853b04aa 0xf1427381f9142e 0x22b446c89110cb2 0x246422b889b0f8e)))) (q (q (q (w 0x4be48185d911f2 0x25ce0d784ff0999 0x285e0ce8ab70511 0x204c0a486d50e4a) (w 0x30744b98911025e 0x23b41a788bf08ae 0x23e444d8919082a 0xfe43bc81af1596)) (q (w 0x2b2e020800a825f 0x2a5b9c2db1069 0x2e061448c3d0366 0x210e2a885991085) (w 0x1884311855f0cb1 0x2c5e1768b169743 0x15fa5dfc29f025d 0x4941f84bcb828e))) (q (q (w 0x3146151881e824b 0x27da635c12f177e 0x1c72527c1af149e 0x2e7c61e811915ba) (w 0xb6416b8cc50ff2 0x1dac2f84b9f835e 0x13ac60e889498e3 0x1054648c88b069e)) (q (w 0x6bc50b4c9b8be2 0x326a50bc89108ae 0x224c2e98a170ed6 0x31ac0d78bbf113e) (w 0x2bfa097c12f07f2 0x33224adc45712b6 0xbc5a24bbf847a 0xa0c11982ba968b))))) (q (q (q (q (w 0x15441c54c6b861a 0x11241788ba08aa3 0x326e22c83f49743 0x54234ac6950185) (w 0x11f423d811b010a 0x7cc2964085928e 0x8b6119822c993f 0x23b2119c2bb050a)) (q (w 0xbbc3ec4ca1882e 0x329620b88128fb3 0x11ea532c2db14c9 0x53c3968985077e) (w 0x21c45b487870282 0x329e30084571586 0x1daa3bccba50ef1 0x32fc1414ba596f2))) (q (q (w 0x31f43c74ca9959a 0x16e60a985b898fb 0x32ae025815901b5 0x1ec2d785ad1811) (w 0x25fc4fc86230cb2 0x32ac22489f305de 0x15742a845ad815e 0x26140a7857e8abb)) (q (w 0x1a4c061457f8af6 0x2a84050811f01de 0x1b4437b82b307ea 0x9b416387970f2a) (w 0x220c30682fd15fe 0x9fc06580f70b5a 0x28622b877907f2 0x26145bf857b1681)))) (q (q (q (w 0x60433140c38602 0x96407e827d02ee 0x1bf4360812901d2 0x18242be8383130a) (w 0x18ac50d862d0652 0x3a636586e505b2 0xe4407483030185 0x1c945d98bcb08fa)) (q (w 0xd341fa8711033a 0x30e0a484570f36 0x240a074ca730985 0x134c26c85b50ab6) (w 0x120411f83bd01d2 0x1b9434e87250652 0x15bc388870d033a 0x18ac3168b570b8e))) (q (q (w 0x1e6c4888457069a 0x2bac50682d90292 0x3294074c457069a 0x22fc1a683f90142) (w 0x3284097890b082a 0x115c5068a9e8143 0xfe4050891715d6 0x242c20a88bf069a)) (q (w 0x2866508457025e 0x18ac612857b10e9 0x2f2c1c885bb1682 0x1c940a480c31766) (w 0xfd44ab8791033a 0x15fa061c34d08ae 0x30941cb842d0606 0x288c5618a9f07d2))))))) (q (q (q (q (q (q (w 0x245c0fc86010bae 0x30c40987d90caa 0x1c943c88aff1106 0x1c240ce89571282) (w 0x115c05080b707ea 0x105445f8ca1069a 0x236445687c71216 0x6fc09783f9053e)) (q (w 0x54c03d40a18ef2 0x11c0568cab01b6 0xf4c2ad85b48253 0x28cc03d87b71372) (w 0x27cc28b812913f2 0x21bc2b78899113a 0x2bcc3168a2f153e 0x264a0bbc0510f62))) (q (q (w 0x27820c0c7b10252 0x22540918181035a 0x2b1c26984d71132 0x2e942f841818be2) (w 0x222c0fcc4e3069a 0x225c1fc84151122 0x28444d85d3025e 0x4bc22b8890825f)) (q (w 0xa7c47c40a18142 0x9660568758825f 0x2841c1c12f1125 0xfa60d681d68143) (w 0x156e4738c1711d5 0x1d6a2bfc9551201 0xb6440445ad8f36 0x23cc53088f68b5f)))) (q (q (q (w 0x2822dac50f0a2a 0x98403d40a1882e 0x18260c481d704b6 0x246204fc09f07e5) (w 0x284349c89f053e 0x1b0633786148143 0x2823bcc33118a5 0xff41f840a1882e)) (q (w 0xd341fb47b788ae 0x2a123ecc33d117e 0x24403d487595f2 0x255607080df18d6) (w 0xdd215fc29f057d 0x226a284c33d0a12 0x25fe15f895798a2 0xe461c8891f1309))) (q (q (w 0xdf24f0c2fb1649 0xc3403d49f387a6 0xbbc50a8c210466 0x29224fccc3d015e) (w 0x317c1c54a0d8aea 0x25541d28a1f0502 0x11244a58a150c46 0x140449f864b015e)) (q (w 0x25561778c3d12fa 0x14bc2cf8c9d0c45 0x128c1de8c828b3f 0xca45a2859f1426) (w 0x282411982fb061e 0xb64572881905da 0x1c9439987530292 0x27e450687f70db6))))) (q (q (q (q (w 0x20a422b883109a6 0x143441684950bb2 0x24fc32580a118ce 0x167e417897f12fa) (w 0xbf41368b1515e5 0x167c0d089f98c1a 0x143441685d9092a 0x20a44be8c67105e)) (q (w 0x25fc49f864b0536 0x261405f892e8b3f 0x128c252833302f2 0x182c2cd825507e2) (w 0x18ac19485730b8e 0x26ec4f085d90c5a 0x1c9c0ce896b0dca 0xb6436a87250e62))) (q (q (w 0x20944aa87f70292 0xfec46387a11042 0x20c440383c5166e 0x25f4269893f0c96) (w 0x2844bf882908ae 0x640458066817f 0x39408782f1071a 0x2bc4a581110876)) (q (w 0x10ac34287f70e02 0x4ec0a0814f0292 0x1b545d580e70846 0x1e54368872d0566) (w 0xbf41368af30f2e 0x2fc0d08b290c1a 0x201c1fd83c5166e 0x20a441884570b3e)))) (q (q (q (w 0x192c14d88250f42 0x134c49f80a10c1e 0x1da2033c97f12fa 0xd3439f40bf9596) (w 0x9ba2cfc6bf07f6 0x1c244dd8763189e 0x10b421986fd07de 0xd342bd857d194e)) (q (w 0x115c24a83fb15da 0x20b441186010bae 0x20d45b98829105e 0xa6c41288210f42) (w 0x195c27e85070a26 0x24fc4be84d300ce 0x31fc448406792fe 0x2c243b8852c87df))) (q (q (w 0x28243118597088a 0x2b94297883d05da 0x176450687331802 0x182e44b881f02fe) (w 0x9b4315cb151621 0x1254305886f0c1a 0xfbc28688950bb2 0x192c3078c0f112e)) (q (w 0x224422b85fb0bf2 0x182e03380a112fe 0x2b24160830f01e5 0x1c062228b090ee2) (w 0xb141718623107a 0x40436a473f8ffe 0x1af439682091756 0x14fc2d4875f0eba)))))) (q (q (q (q (q (w 0x1d8e1e2883d1646 0x1d8c17687010c45 0x1c063ff817f0e7e 0x1cfe2b485591611) (w 0x1cfc41e82e30ec5 0x303c4aa87ff0e02 0x115c269860f0bf2 0xfec5bd889502fe)) (q (w 0x22442fd85011116 0x20f439f85c48e03 0x22544a5833115d2 0x1c941c847639116) (w 0x3941f8813b033a 0x1ec058807d0082 0x3140da81b31326 0x22341438285016e))) (q (q (w 0xfec3d887af1112 0x15cc2fd85011116 0xc14579862705f6 0x1063068457060e) (w 0x9f45d580ff0da9 0x1e5c3ca86cb0e5a 0x1d8c3ff8cc50082 0xfec380886f04da)) (q (w 0x225444585d902fe 0x115c3058b7b0a02 0x17e42fd8c0f1122 0x207c4bf80a10c1e) (w 0x2fc072404180ce 0x2fe3b4825d02b2 0x227441e8c8f15f9 0x2fe05780be84bb)))) (q (q (q (w 0x4f44b58689153d 0x2a14465877d028e 0xab405f87ff15f2 0x1ec43d7888d04fe) (w 0x15f41fd84570bae 0x144c445889115da 0x13f444b84d3113a 0x25e404240bf92fa)) (q (w 0x2a3a042c601145a 0xfac4c28331078e 0x214215842d0866 0x2c541fd8457060e) (w 0x180406580f7015e 0x1df2042c26d0bae 0x2143ff8a8716f2 0x15f412e80bf10de))) (q (q (w 0xfec576834d0af6 0x222c24a889108ae 0x141c2898897112a 0x25f432b84d309fa) (w 0x227430085d7127e 0x22243d7881f0082 0x25fc0508067111a 0x20ac14d88928083)) (q (w 0x12ba020c04100cf 0x142c32c80af0892 0x2542042c0a10082 0x2fe51c89d7187a) (w 0x252c30e85550ca5 0x21405f86590892 0x240a042c0a10082 0x21604280bf853e))))) (q (q (q (q (w 0x3a212ec29f11d9 0x204c62380c3016e 0x22b43e3890b117e 0x9740df829f11b2) (w 0xdea182c04101d3 0xd0628881230682 0xd4c05f839180a2 0x30f40508085060a)) (q (w 0x2de462b40858082 0x13641a684570306 0x23b44278495188e 0x176414f890b117e) (w 0x2844a583311742 0x3a602080e9010a 0x384182c0b1134d 0x27ca1e3c0510d36))) (q (q (w 0x27e45d644af8a2e 0xe8c2ac8cb489fb 0x1ccc572884f05da 0x12bc32c8911141a) (w 0x13f461e8bf300f6 0x23b424a83c7018a 0xd4c2ec829f1216 0x10404280e900a2)) (q (w 0xd0448140858142 0x28cc0ee40e98f92 0xcf4288837a8683 0x27321e3c05106f7) (w 0x12628b8a330092 0x12227ec5751895 0x12c586404980a2 0x2ddc142823d00f6)))) (q (q (w 0x30f40d780af1992 0x144e0508041010a 0x15f60258bbf00f5 0x6bc27d8bc313a5) (w 0x141436a88be8c17 0x6bc5c281dd1222 0xbec194823f0afa 0xa140d78289018a)) (w 0x2dc4b086db0e4a 0x23b422b81af0512 0xafb 0x0))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,14794586003383372529668),(9,119),(19,9740061028098951421956),(31,1459208065542299652),(32,76775054511125075527196790),(36,72845197114704684572156038),(41,900812295256481924),(51,15033761888),(52,36724304899068945175001638352756875409),(54,14942214005766452543494),(60,75262532114492191258148977),(61,95668115996806),(64,13577312604388730216457),(65,4888526236156368524870305942093964),(66,345768926657647278673552819985111159939137),(68,128451320029296518781566984),(73,102815948365981),(74,1044950023857815697),(79,103367511405016790553763859),(80,9371954915070277001334),(81,15975105562108967944211),(95,136354743484481),(97,95043462189000368668263287061401907305476102067240966),(99,12282282136),(100,7969813179097481904264),(108,129757741424773),(110,1144046262788374705),(116,5030572432558413719957629421158500),(134,56826376431345803499569292),(140,6899906535219054903430),(141,14093884496544901898271),(142,1157564200911765568),(145,8560320675132556468360),(146,103367511432038939214995487),(148,52594508859882547132285061),(149,972864940955304072),(150,9371954884282139353214),(151,136354475016257),(161,309519165960682791220285775897),(168,1582186419313723367543556622385158),(180,130869835760325128897200163),(186,107598678076773038303813667),(187,2341803609217388777116901354153936528983811804570321420350),(192,34347329225518853371355816840735269522588977266752),(195,11419197076555677939049360733958707010131013451780),(202,9150625496539746828408),(203,125355869667493),(206,3383639),(208,16711630906),(210,10846928735012546469922),(219,819750800968704162),(220,1035923583082487970),(221,1035927981531660455),(222,41376927457355189521493255825501921413),(224,309521886228262383120697229360),(232,8597218659179732795494),(252,299617157098849205631429828681),(254,128654404575399),(256,12482781242),(263,136351657033769),(267,127006345191587),(268,8449455557608085938316),(277,1053944579265757355),(278,126455314186407),(281,8486358061202238005416),(284,105015105847459),(299,1582186420220897410657437207363590),(300,8264871014483444801632),(302,16643702849),(306,761192458859642944),(308,72544109249848856219533476),(311,1787965339372404740),(312,1148520721598988442),(325,855784545655709849),(326,1148520721598955670),(331,108205022599515166275854406),(332,12214149145),(340,16643981353),(351,16644374593),(386,1116981778298609784),(387,14093884494344469569567),(397,105015844192401),(399,11275534400),(401,136905372278936),(411,1459221259950268420),(412,14757827656764711682078),(416,72846340682231216103030918),(423,1638599),(424,136904835653801),(425,1884359),(429,13134644792563942072361),(433,2393604140929220610521119094079558),(437,63477898215840277688793395428265082942),(445,8449581673792694198408),(449,16644833376),(450,136904701190297),(452,103367511445553036632072214),(453,1917132),(456,567041827403446286853348728966),(461,128452353245149422426816524),(464,17046683689),(465,1153060608666984621),(469,2150158270771006118235230364327970),(474,128657692524572),(475,1135035763789889564),(476,9335169519906755977277),(477,1121522216062230676),(483,8449581673792694198425),(491,1080987069898653896),(492,1008921229187940496),(493,1080987069898653840),(494,140204444033176),(495,765084727490359038091123458084),(500,6752301060730723270792),(503,9372026979813892358208),(517,83571004678233),(528,812122821726039217393512292360),(531,1148518521636069520),(532,15237560095721850101786),(549,1139523418284466333),(553,108203214751036998446268454),(560,12913288357382577635358),(561,13503584176538450182190),(562,1157565308677783648),(563,15034212510),(564,17047478430),(566,2576175539736601708340871392886832),(568,7727912532637671866965966688362585),(569,6936876267617840779204269000892438),(570,1144045709810942110),(571,279805582334304714428468559919),(578,1491096),(580,139104126632000),(584,2576128491667288936085706539925510),(587,2048768509300306193827614299308036),(588,977381735594664085),(597,972865490711019653),(599,72845750530553638397550728),(603,8707908163811694452905),(615,9187550532425552830630),(633,9150666049826107293801),(636,9335169521013583585400),(638,4685981958111746334765),(644,8892362086603887812806),(649,345768926657632411000632513680030433026113),(656,881448370989410184924271812644),(657,2271899776764017556003574046359595),(665,14020088509751939129404),(678,1044962120432017571),(679,1085496718383685796),(680,139104396091596),(685,4868342873241540405890373722488897),(686,16980517101),(688,1035953265466220581),(690,1139536612960870564),(693,9150616492637751803948),(694,132506520723620),(702,185596734372365935822506799617022057287523527547125792),(703,72544035706095530641711204),(704,13503584177088541573166),(705,13134626772667739963428),(712,1144046262788374758),(713,1080995317913796782),(714,1144046262788374702),(715,1144046262788341934),(719,2393579379407945935368289813577750),(726,594260185223189373676512010313),(727,85767678861373),(730,59488003708314058966838066847687565385),(732,783714856385847430),(737,99139628415845147576156228),(738,139104060022941),(742,15938536383718563266610),(754,991318),(755,2535603292889062664220725840674864),(757,6494015113553259995269),(758,1148550411634270377),(767,1139547611097399465),(772,52292277445516784579969158),(773,1040457420286271624),(779,1711436585126035516),(780,4612140932571246993428),(781,15237690713304914911302),(789,2576168112700939608848426888577074),(790,1720444884026638398),(791,99135754527523827993837585),(793,2576153255909015721329265832493092),(804,9482743415871583944800),(809,15705350341),(814,8855464068462991482920),(815,14352044320389790793794),(816,14499438098204019703812),(817,14647012050793696116740),(818,212522434562944746281378621978594027842483066687766532),(819,14610172612439680614406),(820,14794766178158820032578),(821,15089733908562725355524),(822,3137913),(823,14056963984600561680472),(824,765084727195193116863389728804),(825,12483518615),(826,3547421),(827,15237542081323072151574),(829,3252489),(830,8560226109437932511365),(832,3318029),(833,14351918195407746891782),(834,14462598659850004201478),(835,15385134048311526514714),(837,15827855906080555753498),(838,15089787958356128956422),(839,15532708014096953131058),(840,3481929),(841,17047683198),(842,14757638469841804517394),(843,761199055593799724),(844,3350811),(845,100616656674966),(846,3481959),(847,7140254967139149959708272107266117),(848,3481969),(849,62870636635070970534658181),(851,3252519),(853,3350823),(855,3547433),(856,3219755),(859,3350827),(861,2535603292888877971567018068181004),(862,3547437),(863,108203214751036999385817126),(864,2535603294400404433199147340464188),(866,3416373),(867,125907840114851),(869,3547445),(870,3383611),(871,3137851),(872,3547451),(874,106389641527148872540430368),(875,3350847),(876,13355991172),(880,3023169),(882,3547457),(883,77380144857966264442298513),(885,3252549),(889,3449161),(890,3514697),(891,3514711),(892,2292174757820739162940198795452420),(893,1058441031329284259),(894,14610298737421724516418),(895,104465886945443),(897,15053020595190753755202),(898,14499618272979467206722),(899,1157556508693053598),(901,106692057435979169445494806),(903,15637995689),(905,109962035494984),(906,92369849450536),(907,139648849444990),(909,125355198283876),(910,89070911914012),(912,99136086609449551411879961),(913,126454709911654),(918,3514721),(919,10872717398),(922,126035128867289459990167588),(923,3449189),(924,3121509),(927,139104127131712),(929,3449191),(930,89070643478552),(933,1071984270166646947),(935,138549337817212),(936,13540261456164526620678),(940,123156175028320),(941,131952268050544),(944,309521886412797387749083021362),(946,13872514559910437724247),(947,563009331008929812),(951,3449209),(952,918837139932012608),(956,812148209537253565572877721670),(957,1148521271623344298),(959,2576175539736601717348068097490989),(960,15435874345),(965,3137845),(966,842273747243442339),(973,4685981958111478079561),(975,7010587004059828691102),(979,94568872706092),(981,13171268036693286322208),(982,1044943426788049029),(985,15906676909),(987,103367843595045949271629846),(989,111225344855152482161532973),(990,111225344855152482161369129),(998,13245293718063838445590),(1004,56829527424422941197973136213436719126),(1005,1044928033423794309),(1010,114852565098911132782395437),(1026,386269332112014665571836854288),(1027,1121524415822626856),(1043,9187514495375753642024),(1053,2892105),(1057,139104396091436),(1061,1144046262788341951),(1066,136904566972569),(1070,106389641527147773028442129),(1080,2535603292888472296343975930331168),(1081,2576145827663652890332513010057222),(1082,940910597939480907438659215389),(1083,812122821726079750340384202820),(1088,65289410742128095838478472),(1089,12483231802),(1090,16912957501),(1095,89162965020890133151481862),(1113,1121522757898141736),(1127,1139540462862295213),(1129,139104932864216),(1131,14020088508100255383581),(1133,2535603293493636268000532587053106),(1135,623996741797870960776231977069),(1137,139104932864153),(1149,1157562001888608352),(1166,1080990369707925609),(1167,106389051204313617468227613),(1168,106389641527145573267013661),(1169,8892371075659052949640),(1170,113945538629749841471488036),(1171,3121529),(1172,14020088509751603200059),(1173,3449141),(1174,140754468831457),(1175,2150185509078721673959301611405318),(1176,9408699769036830245020),(1177,2576128492272046993798200480104454),(1178,3481957),(1179,287236245069096512786018967572),(1180,140754200436905),(1181,3383655),(1182,2941285),(1183,17181909145),(1184,3416445),(1185,309521886338996882511407456288),(1186,2535588436701712380475322606780464),(1187,14093884496544902397999),(1188,8892375571561427706001),(1189,1139529466135158937),(1190,15237560108917600305202),(1191,1013405584475758726),(1193,3121467),(1195,16644374592),(1196,3137879),(1197,314472436869229936285011370006),(1198,37782916796574630708518941),(1199,139104060145821),(1201,113945612425733335698653222),(1202,1071983720276500646),(1203,129757741818020),(1204,3137895),(1205,3383679),(1206,129757741351045),(1207,1121526064956645539),(1208,69826572460057),(1209,1085494517078352041),(1210,3121521),(1211,129757741351061),(1213,76473265796097985161232524),(1214,16712007833),(1215,2031784),(1216,1121528813736173784),(1217,1490969),(1218,2150158270771006118235229424582662),(1219,12138489073641265348630),(1220,1044931881915932808),(1221,14966554779),(1222,14130642861308324216864),(1223,1157564200911634496),(1224,8560194582591139160200),(1225,10872717376),(1226,129757943210185),(1227,1139547610493493401),(1228,72846340934460285912662152),(1229,127558718398628),(1230,125907571646628),(1231,779215655341686848),(1232,2629941),(1233,136904567357641),(1234,797230050293841964),(1235,136350314561656),(1236,16644489241),(1237,136904567234713),(1238,85838345315523856779345932),(1239,2810185),(1240,136904768561305),(1241,1157564209166024768),(1242,136903694819497),(1243,136902687924377),(1244,70126110045674207448203396),(1245,3416421),(1246,3023205),(1247,1040457419816509606),(1248,100616119697552),(1249,105015240040582),(1250,855784545857069206),(1251,13134626775416653520932),(1252,16712007881),(1253,106389051208817216625811481),(1255,14020088509750529458235),(1256,14020097521898190503981),(1257,8560329682331811217544),(1258,8892375573760652378248),(1259,1139543212245196964),(1260,1139547061341757560),(1261,729669461565677654),(1262,6936818033366131671174),(1263,138550008356925),(1265,1121482629146919048),(1266,138548666146840),(1267,1148557009912398040),(1268,7010586999660439797894),(1269,16711753897),(1270,11806776430441095626784),(1271,74959784150756119700185208),(1272,72544293987523163143315619),(1274,140200283398294),(1275,14093884496543493054526),(1277,74959784150756118559260792),(1278,1080989263015518272),(1279,11275280424),(1280,1148557009912299708),(1281,139102986404013),(1282,16712007879),(1283,140754468700269),(1285,2576175539736601708340871392927804),(1287,127558718357613),(1288,139102986403949),(1291,8377207149920881549665447120142400),(1292,1117018059966849061),(1293,1720444882952634419),(1294,94905362591999278646181930),(1296,1157564209166270528),(1297,14020097521899197530172),(1298,13577744952702006001712),(1299,111225344855152483302244369),(1300,111225344855152483302383633),(1301,103367511472571335861411862),(1302,208915598639163),(1304,1076457628526428294),(1305,1085464828318040198),(1306,1062976521021759651),(1307,1153060609002873052),(1308,127558718136453),(1309,9297888682611179692156),(1310,13909408048608418037820),(1311,309521886523486867637536489532),(1312,855786744947376279),(1313,7708197100478817945883887129821220),(1314,120960775782469),(1315,107603585473683982331453508),(1317,140754200305817),(1318,1153058409174204617),(1319,945856012232382783999668133975),(1320,106389641527147773028802592),(1321,100616455241791),(1322,2454463750953957205017653802631204),(1323,127006345191593),(1324,15975173135897138167840),(1325,140754200355017),(1326,14966800539),(1327,13208440776058035019846),(1328,108203546837467422882717769),(1329,17046683673),(1330,38388006895683750492381213),(1331,14020088513050473963580),(1332,1121522214451355812),(1333,76775977073509290317160557),(1334,100616656674968),(1335,20771540473460427820853842794745536553),(1336,2535603292889062655211325952065584),(1337,12282150951),(1338,255045572327589054522597621764),(1339,9187383881097264046233),(1340,21104030021520729889866434026722926628),(1341,309517654655852345188011106340),(1342,14020088509751603241019),(1343,1085478022457639057),(1344,812120101421584147896101642248),(1345,139646433468477),(1346,114852638899398225428971549),(1347,14020088509750864994333),(1348,17047027838),(1349,21104030021522241047149961163525660732),(1350,16712007848),(1352,279805582186735269287180181572),(1353,12618253054838158581830),(1354,972885832146034824),(1355,13872496541113680330839),(1356,12214804544),(1357,66497856833785376866992273),(1358,12282282007),(1359,14093884498194169839678),(1360,103367511445551387431854150),(1361,1387177408666566676),(1362,70124745018140149356355720),(1363,14093884496544566927422),(1364,842268249215500451),(1365,136904701190307),(1366,131403183644834),(1367,111225344855152483302449200),(1368,62870636635070971071570060),(1369,1148522920622030982),(1370,12215189625),(1371,12618253054838561243223),(1372,14094388937636923261046),(1373,77380661380310575825158317),(1374,12215058553),(1375,2535603292888878138225496202870864),(1376,108203546859990918712041510),(1377,14020097521899197399100),(1378,2150175607069896720337866078683142),(1379,13872496542763753201752),(1380,1058450378654703789),(1382,12752183431),(1383,136904701649097),(1384,11275534457),(1385,6494033129601170997381),(1386,4169459613248996638765),(1387,7221300425027028199148617258532884),(1388,130870721258093759498174490),(1389,33615953909756450349054972688480033772165342150662),(1390,779215655408902277),(1391,285879952189649324631225289022997450960780896705519622),(1392,108203214782563847118823462),(1393,2576168112700828887851586105622566),(1394,1603343596663906349),(1395,1148548761762881719),(1396,287236244995291529240704819241),(1398,38387453524891685003911241),(1399,14093884491596093202491),(1400,1121526065091354788),(1401,14093884482798926413883),(1402,138550679928897),(1403,115758927359171785233547300),(1404,16912711741),(1405,1080995318115123374),(1407,14093884482798926438459),(1408,19275996696640531701773554442528407620),(1409,19275915559573569796012425065751937032),(1410,1603340847884836905),(1411,119688341966159519812812806),(1412,15705145408),(1413,2576168112700828914875934930616368),(1414,7969700589106596290696),(1415,107598678099292685909925924),(1416,14093884496544566927454),(1417,119687825596956837415600194),(1419,1139536614571597997),(1420,128656552034344),(1421,279805582444989686318442528790),(1422,14094172729670101770343),(1423,1585320401054588960),(1424,990910679035838597),(1425,94565583691817),(1427,139104127131760),(1429,138554170245244),(1430,15237542078024470020118),(1431,1121528813467279513),(1432,594245072691046850945888796688),(1433,628911625031406149845175746576),(1434,1121523313090568345),(1436,2535603292889062637183731960750121),(1437,1153061708312830135),(1438,1076460377775333538),(1439,2535603292889062664220725840838716),(1440,14093884496544365551703),(1441,37783433377474536360345636),(1442,905319193217540233),(1443,2576175539736601717350269737992240),(1444,118761014403205),(1445,9372067513853228417064),(1446,2576145825246207174060566898851862),(1447,15237474524030059462678),(1448,14020088508101597700156),(1449,12483272765),(1450,14056968488200189001778),(1452,139104932864188),(1453,125905692565638),(1454,140204713124056),(1455,292183169190877665041144479814),(1456,140754468831381),(1457,309521886412797393247043813426),(1458,107598678076773038304034857),(1459,124825944770731003712446486),(1460,20771581045703950371176675139614457916),(1461,7268809891495854506117),(1462,99438502518291394397257750),(1463,111225344864159682825420845),(1464,136905372737689),(1465,1134999469436674088),(1466,140754200354985),(1467,12282282143),(1468,15237542081323072151622),(1469,136904701681880),(1470,4888632708066948946571703683711110),(1471,2576170576490284032236265043787782),(1472,127005875159172),(1473,19608344260406572436250161416688418884),(1474,72846303851795112734556294),(1475,1582216129874555527191914881269764),(1476,14020088509750462349341),(1477,14020088509750865256508),(1478,136904567357609),(1479,140204444623017),(1480,314473646385435442613838135344),(1481,38388006967746293205008420),(1482,55313042283376089710239792),(1483,103367511472574634463518793),(1484,1459221259950268425),(1485,108203214755541699262816303),(1486,1148557009375559900),(1487,8523220013704823709757),(1489,7969817686545936883848),(1491,106390158035981287140491293),(1492,11363865449525263351844),(1493,106389641527148872808988745),(1495,792726454156722215),(1496,127005875314838),(1498,1711436585059000380),(1499,1139547061072797816),(1500,136904701575337),(1501,1416267480067549217976298903756539765817999366),(1502,108312969625734),(1504,1121523314097316009),(1505,1040457419346722981),(1506,16911933469),(1507,136904701305001),(1508,8818602116512241402012),(1509,106389051217824415410790417),(1510,76775091571272801129332894),(1511,1490985),(1512,1491112),(1513,10201071657),(1514,1245225),(1515,1376408),(1516,8539657049264386776705188592123924),(1517,972865490711134341),(1518,534850549461091679044652630148),(1519,127005875265686),(1520,990902432094724249),(1521,8560194570494699405457),(1522,8560194570494699405465),(1523,9187383869000824160409),(1524,12215058496),(1525,108203214796077944535818278),(1526,14056991003448674394150),(1527,16711983305),(1528,1139540462862295197),(1529,102816619552937),(1530,704537),(1531,1153060608600219836),(1532,16107044889),(1533,13208440776058035019814),(1534,2576175539736601658794677415632945),(1535,574473698178451860764287623304),(1536,107598678099293235598630948),(1537,16644374553),(1538,13134644792563942072356),(1539,140204713124072),(1541,1157562008532287552),(1542,1157562001888510016),(1543,1157562001754292288),(1544,1035922479879340081),(1545,9482747944760381505580),(1546,77682671163477045294276657),(1547,554657590237083075251624779841),(1548,111527686990520583122075684),(1549,314474553079809160784839671856),(1550,1040457421292904614),(1551,16643981337),(1552,7969898749689559416977),(1553,8560320671284265549957),(1554,14093884496543895527471),(1555,10846928735012747804711),(1556,15301640217),(1557,15435874329),(1558,15033171993),(1559,8560081978854747472005),(1560,1044930232648343685),(1561,1044931881915957381),(1562,9150440845105794318438),(1563,140200014897321),(1564,9371783759591598489763),(1565,1040457421293019305),(1566,1499271),(1567,1105945),(1568,684600475647549464),(1569,7563903741933061734533),(1570,1117018613012013176),(1571,1116958684795838537),(1572,107598678076772488548261924),(1574,139653681873022),(1575,13134550210374361751557),(1576,11275280448),(1577,812122821726079750339444654148),(1578,1058449279075852442),(1580,13171524772662130524210),(1581,1157562000948854848),(1582,14020088501504527933500),(1584,56826413396900891879309452),(1585,13909417057455933194285),(1586,14020097521899197530177),(1588,1157562001888378944),(1590,140754468577468),(1591,15237582626915737157691),(1592,15200662117170553880664),(1593,881451091183207301929778053156),(1594,8412616109903590531145),(1595,1080990369708310633),(1596,1157565308678693022),(1597,9298276037813899034733),(1598,115759148765143263225880626),(1599,76775645018635406198628416),(1600,126456051843137),(1602,14093884498192760496190),(1603,15302197348),(1604,17114800353),(1605,139104396083425),(1606,140204444623001),(1607,16912842813),(1608,69822845541573923271680064),(1609,9372085530455996473470),(1610,16644882551),(1611,1148544910854660240),(1612,131949382205543),(1613,846786653761943454491970101270),(1615,1071986469458370733),(1617,139103926198336),(1620,7010586999660775391376),(1621,6235706646178032681105),(1622,1139541013557977152),(1623,7986798656),(1624,990910678767403141),(1626,9445872512800162021496),(1627,1153060608197492941),(1629,1144053409278304382),(1630,128658431582372),(1632,1139539913710534820),(1633,9335169522662313795704),(1634,12483526717),(1635,1148547113099509926),(1636,130857387237542),(1637,842273747243344016),(1638,544750443698995745944300101780),(1639,626454486291830844087642300550),(1640,9372085500765759586365),(1641,140204713123993),(1643,7969714099905478402181)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2472318,get4 s2472318 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2472318 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x25ac3628a1b04f9 0x39436d86dd014a 0x8fc4e185d90652 0x77448182fb02e6) (w 0x141427c828513a6 0x15f41fd88bf00a2 0x204c5cf84570292 0x30f40d7829f11da)) (q (w 0x144c0508041010a 0x2b60568992810b 0x5da27cc69b01c2 0x54c4b58ca905f6) (w 0x604071876b02b2 0xff40fc888b00a2 0x264a0bbc5d308ae 0x1a6c07081818162))) (q (q (w 0x67455b851380a2 0x225426b85f10ed6 0x7e444587b10722 0x22442e9845707fa) (w 0x104050889706a6 0x182c5c289fc8723 0x1ec427c857d818a 0x1442be851289f3)) (q (w 0x285c3b585f11922 0xe440d7889107fa 0x21444d87b10ba6 0x2702042c0410142) (w 0xe4605780df1956 0x31ec1a68049117d 0x1bdc63283f50fb2 0x2bfc3c787951282)))) (q (q (q (w 0x10ac5f983eb1106 0x4ec0ac887100f6 0xb6c30085d70f92 0x31405b80af08ae) (w 0x3212289c9170722 0xd3417d83f512b2 0x12c02888bf13d2 0x115c3e4851301ca)) (q (w 0x245c1c880b7015e 0x24442388c648a27 0xdec02480e918f6 0x144c1fd88bf00a2) (w 0x175c3e48391018a 0xdf2238c9170c02 0x14448883bd0a2e 0x1cb445f8b1108fe))) (q (q (w 0x1df43c383fb12d6 0x524542843714ca 0x23b422b84711026 0x18042eb890b06a6) (w 0x1332238c91705b6 0x39223fcc1d11be 0xd3c1b481dd1462 0xfac664847f0e1e)) (q (w 0x2a142158813015e 0x1e3c4a08c651586 0xa2447680c5149e 0x180416d8471035e) (w 0xa7c3e489170bae 0xda604280410142 0x11c62f8866d1621 0xdec024891d1132))))) (q (q (q (q (w 0x7e4062888b00a2 0x224422b83fd02ee 0x1ec402080a106a6 0x2252024c8970c02) (w 0x22641de888b0a12 0x2c4423d81f909ae 0x224422b83fd0eca 0x25ac3b7872d06a6)) (q (w 0x10dc3be87830f0e 0x1243ff8af9150a 0x18042e980a1112e 0x21d43ff4049913a) (w 0x1d94648805109f2 0xff450b876b0efa 0x174c02481af1122 0x2141b4889b113a))) (q (q (w 0x1d62024c0410142 0x1241c140858162 0x5de28a83408093 0x182412d8ad30e5d) (w 0x6821a0c8e90ab6 0x6b45f9834112b6 0x39405b815900f6 0x2bc1c885150256)) (q (w 0x30f45c6897d13d6 0xda605080410092 0x9b457f8c7d1175 0xd040d083fb0c1a) (w 0x176403d81ad17e6 0x4ac072857f02b2 0x25f44f580af0a2a 0x12461e8b8d06d2)))) (q (q (q (w 0x30e21a0c0a10082 0x7340e9800b0232 0x11c61e836992fa 0x12402083410096) (w 0x1c4c2d687228683 0x38434d80b10e5e 0x116c122898486f7 0x24845d385a70a62)) (q (w 0x1cb43a984a30daa 0x1d043a3893b1376 0x940cf833117d6 0x58403e808d15ba) (w 0x524058818f01ca 0x116e1e28575092a 0x1cbc23fc1a90c11 0x156c475845b09f3))) (q (q (w 0x1ed445188e9116a 0x116e2bf8809118a 0x1f0c45588d50185 0x2b72061c811117a) (w 0x30c5a68c17033e 0x19dc3924509837e 0x142445981d10daa 0x2c4072813b02c2)) (q (w 0x115c05b85ef037e 0x17641bd80c508b6 0x25f426985150afe 0x1822284cb8d13d6) (w 0x2d3460b8713033e 0x30e0df80c30f36 0xbec3988c1114b1 0x6a437f84810c12)))))) (q (q (q (q (q (w 0x1c8c1e2814905b2 0x30c45981d1101e 0x31422d84570a12 0x15fc2ec837b016e) (w 0x25f44f584d30a2a 0x2845c685ef037e 0xd040208049187a 0x14bc4bd81a08187)) (q (w 0x26ec3c884a315de 0xcc45f587410e86 0x23456e8025033e 0x63c0728161012e) (w 0x6862ba84950162 0x23a42ad88eb09f2 0x25f428a857f09a6 0x1c4a0e8cb8d13d6))) (q (q (w 0x22f460b81a108fe 0x3140e883fb1176 0x15fc32b837b0bb2 0x25f44f584d30a2a) (w 0x2845c680c3127e 0xd040208049187a 0x11c02583688187 0x1040248c3d0186)) (q (w 0x74628a89d48187 0x6821a0c2ed199d 0xd043ac80b10256 0x1e44577887b0f1a) (w 0x195c2da8c170e86 0x134c28a88b711ee 0x30f449f897d13d6 0x2e3447985d911ea)))) (q (q (q (w 0x1245dc80c311ca 0x21ea0d0c0a10082 0x1d0c3c88aef0232 0x14540e685b511ee) (w 0x12c02888b712fa 0x30c47a88e50342 0x1040248bb9187a 0x14541f740c38142)) (q (w 0x30c5dc897d13d6 0x10602080a10092 0x1bfc61c82b902e1 0x58407140498352) (w 0x13042e38b108187 0x314a0d0c93b12d6 0xcc448a83f3135e 0xd341fd894b0c96))) (q (q (w 0xd060208a88839b 0x7321b4c0410d25 0x2d2c49f8391016e 0x1de20e6c1bf12fa) (w 0x1c5c3a380250dea 0x75c0cf81a908a6 0x31242cd84be86f7 0x1b944dd869d0652)) (q (w 0xbec38887090e1a 0x5cc0e4828507e6 0x584046809706f6 0x384072812b016e) (w 0xd341fd891509a6 0x12542ec81bf1696 0x5246688b8d120e 0x145432b81cd102e))))) (q (q (q (q (w 0x243c478893f12fa 0x2841a083691772 0x58602088fd113e 0xd9406f861b0ddd) (w 0x134c0b08037025a 0x24541e2834d07f6 0x195c0e681bf1696 0x23c449f897d0a2a)) (q (w 0xd041b48bb9121e 0x4b6050804111fa 0x214c60a87ab15c9 0x2ddc17d80d50c12) (w 0x1c5c0d486ff0d36 0x205c0a4812d0162 0x195c3078cd1039a 0x241c48788f1122a))) (q (q (w 0x25f45c68bb90a2a 0x227c1a08369127e 0x28402087d111fa 0x131c0b58b3c8143) (w 0x741a4412d899a 0x5864ac862c803b 0x18a2079c13101e5 0x187a0e6c87316fe)) (q (w 0x15d40d043418912 0x175c2e989168343 0xdee286899486d3 0x3ce15d80f30581) (w 0x2d921f7c0a117a1 0x7cc1c5445b8bb2 0xbac00582bb1692 0x1dc4079447f8126)))) (q (q (q (w 0x155465644f9907a 0x115c1fd8baa8a13 0x129c2de84ac8a27 0x12b612d8c60894f) (w 0x2b522adc1ab0999 0xec4316457d8aea 0xf143dd457f8766 0x2522d6c4e70a7e)) (q (w 0xf6c039809b17fe 0xd461a885fa87b7 0xa3c050829f10d1 0xdf419d83da8b6b) (w 0x105c028851914ee 0x217c3cd885887b7 0xf6c147886510ce 0x105c1c285ff06a2))) (q (q (w 0xd461f780a10b6a 0x195c1edc51512f9 0x24fc2da83ef06a2 0xa5444d43518b6a) (w 0xf6c63f45b590ae 0xa5444d8891070a 0xd44050885707de 0x215c14a889b13d6)) (q (w 0xd461f783510142 0xd4a0dec50f0379 0x25ac1b545ff897a 0x21821b5c5751276) (w 0xd4444980a1051e 0x186e3678a1c86a3 0x156a0dec0070379 0xa3c44f455b8a06))))))) (q (q (q (q (q (q (w 0x286050835110da 0x188a1a8ca6b12f9 0x172413e45698ad2 0x1a2660c85a08cef) (w 0x2fe4367c3231135 0x1f74152897117ae 0x89611284c08e03 0x1d8e5bb8a3303ad)) (q (w 0x3923b4c5431415 0x2b344f4804b02be 0x1de639c89c68edf 0x1e3e0be853f0c65) (w 0x17ac3cac29f134d 0xafc100878d0f3e 0x2442141c283018a 0xa7c485884f0ed2))) (q (q (w 0x75c0ed8a3309a6 0x1ce462445eb857e 0x213c48189d10a92 0x1da614f890b117e) (w 0x1eae2ba84d51835 0x1e34141818f0f29 0x2e42141c2bf0402 0x14ec3008a0b064a)) (q (w 0x145c4cc432589aa 0x51412583288f6b 0x10745bd414585ba 0x17e4328851c8497) (w 0xa6c41a42dd8bf6 0x1eee17a81148ca3 0x1f6649d8a7308a5 0x3a43da83251221)))) (q (q (q (w 0x14420d890b06a6 0x21c60d78cc8864b 0x39243ac24d16dd 0xa3c43148a38096) (w 0x231e14788669167 0x1fba465c3530f69 0x276430f43238646 0x2ddc06a8b8491bf)) (q (w 0x24760d787c90512 0x1ea4a8c34f12e5 0x255628b8a3317c6 0x1dfa447c88f0349) (w 0x10644d1477f85be 0xac42918a2292b3 0xcbc25145238c02 0xbac666495b8656))) (q (q (w 0x187c636855092c3 0x2a9c4b48a608aa3 0x25e635381a492d3 0xac0b282ff111d) (w 0x24ec4b58ac10c52 0x1df412a8245075a 0x288c5c987ab167e 0x13542ba853b0c02)) (q (w 0x106620c89b48f57 0x1f660ce8a930fb1 0x157c1d1488f869a 0x306c12887aa8abf) (w 0x27bc08c42518aea 0x25ee3c687c9035e 0x724cac04b03ad 0xd5463a401d874e))))) (q (q (q (q (w 0x83e0df820e874f 0x31924ccc407188d 0x17a435f49a38bae 0x12be02784ae8d7f) (w 0x31ca225c2f10895 0x2430449af8baa 0x4a600281288c13 0xf7a4e0c5e916cd)) (q (w 0x30f408c43df8baa 0x167e2f4859e8233 0xdaa197c32f092d 0x178c0d0436b8bc6) (w 0x125e20d89508343 0x290a2a8c64f0aa1 0x30f43b149518baa 0x1e3e26d878e8ec7))) (q (q (w 0x2b8a319c4d50c65 0x137c54549cd8bc6 0x27be2168b6893c3 0x15920e6c57f0399) (w 0x64c0de4565831a 0x15fe124878e837b 0x1223c7c5d513c1 0x28442d140498316)) (q (w 0x228c03d49e18aea 0x15c0f482069147 0xdda02bc3810a8a 0x151c2514207968a) (w 0xb401584c286ef 0xb654e83f48057 0x104c3f3879b0fc1 0x17542f187aa8703)))) (q (q (q (w 0x27ce3cd87e68a8b 0x24b24fccb8d0fd5 0xc8a496c64f13b2 0xc8e20787e90702) (w 0xd3c1918bc10fd9 0xa6c3ea84850826 0x1fb42a287ee8647 0x1f542fd8bb90a2a)) (q (w 0x27e416d83230536 0xe06191829b0faa 0x1fb43f489f30fdd 0x2ee446987e10a2a) (w 0xe043f989b50bf6 0xc8e14d87d50646 0x10741c0c0130141 0x276623f8a40936b))) (q (q (w 0x31dc128829b1061 0x12f42eb82db0026 0x4c31280a116e2 0x2c466b42518646) (w 0x27e64a7807b13e7 0x9c1b083ed06cd 0xccc33d89af030a 0x167412a81cd0cce)) (q (w 0x2eec22f845d0af2 0xb6c0098a9f0c52 0x27e438a41cd8c02 0xa1406281b3036a) (w 0x134c0e682fb050e 0x2b3c4be88291046 0x1e8c00986250142 0x2f4441087a1104a)))))) (q (q (q (q (q (w 0x1e0c4b586f30e6e 0x197441789a30efa 0x18944da829b1062 0x1894050825116e2) (w 0x20b2128c3230026 0x1d6a128c2510536 0x1bfc3b783618162 0xccc1bb436785f6)) (q (w 0x117408c807d1662 0x2a7c0cf857b08be 0x1cdc35f84bf184a 0x1df43c1893b12d6) (w 0xdde1a684950c02 0x1d6c22fc0470955 0xddc4e8884d0f1a 0xd9c61e8bf3129e))) (q (q (w 0x6fc16d85d70f56 0xdde00986250142 0x9b424a801316a9 0x1afc6128c268957) (w 0x1b3449d896b0562 0x12a40528a448af7 0x1ccc36185d71546 0x173656c85cc8b3b)) (q (w 0x16740bc818701d6 0x1a9c2bd8733189e 0x12540098b890dfa 0x151c5da89d104da) (w 0x12ac561842b1346 0x61e2eb82db0c02 0xfac339801d021d 0x20440ad80af0722)))) (q (q (q (w 0x12ac561842b030e 0x134c1b383771106 0x10642fd88bd11d6 0x22ac46a860104fe) (w 0xb6c2eb87ab0f86 0x18940508b2f037e 0x26d43d588c70026 0x2cbc0df85d705b6)) (q (w 0xd9e00986250142 0x1bfc3b780b10e45 0x23a426981cd05f6 0x26d420c85fb1176) (w 0x22a446887bf037e 0x1cdc379877d12d6 0x242429d89a30f06 0x4c31280a1165e))) (q (q (w 0xd9c6408323070a 0xd9e1918251070a 0x1bfc3b780b10e35 0x2b7438d437785f6) (w 0x1bf22a3c78d0232 0xac4211822312f2 0x12742a388830566 0x14cc25f85410b96)) (q (w 0x1b4434e89a31586 0x1e5c3c9877d033e 0xddc553836b139a 0x134c1a6877f1092) (w 0x10642fd88b911ce 0x175c30082db04fe 0x15d446688a7037e 0x18940508b2f1202))))) (q (q (q (q (w 0x22cc1c288ff0026 0x18944da825106ce 0x193432842518646 0x4c31280a1127e) (w 0x1d3a1b3c32304a2 0x2fcc3c6894f08be 0x21443c88aef1106 0x244c53084fd0e86)) (q (w 0x238c46088ef121a 0x2cbc1c28419187a 0xdde00986250142 0xd9c1bb88d315e9) (w 0x4c31280a1136a 0x24121b3c2510646 0x1894050825111c6 0x9461b383230026))) (q (q (w 0x2c400586c70715 0x327a1b3c65307d6 0xa1a1bbc3670aae 0x1644425852b13b2) (w 0x88c1d5437786ee 0xac42a0842302ce 0x268c2998ac30566 0x27343cb877d0da2)) (q (w 0xbf41368aef06d6 0x15d43bf860105b6 0x2d6c4b342238bae 0xddc21e8b190aae) (w 0xd3440c8223103a 0x134c2ba88290efe 0x26044be88231062 0x4c31280a112b2)))) (q (q (q (w 0x20943d185d7097a 0x26d414d8bd11042 0x194419182510c4a 0x4c31280a111c6) (w 0xa6c41742238646 0x1894050824b06ef 0x94419182230026 0xc8c4da8251171a)) (q (w 0x15344d342238c4a 0x125c5be8047069e 0x242c27f87c9123a 0xe00186948497) (w 0x106c0288a571195 0xafe11182be84a3 0x6b44a7845f134d 0x10443e486ff050a))) (q (q (w 0xc8e00986250142 0x1fc417f886905f6 0x10443b743ab8446 0x108e1d582be8833) (w 0x1da435f819f0505 0xda41568a571216 0xafc48188bf05b6 0x1fc448b825d1276)) (q (w 0x12ac61a42838446 0xda43be82831106 0xafc48189170c02 0x2c41f544978446) (w 0x12a419887950a8f 0x220c141878d0e66 0x125426c88ed030e 0x31ec427842b0496)))))))) (q (q (q (q (q (q (q (w 0x125c4d189d10c2a 0x104446c87c7115a 0x1fc400986250142 0x245c30082db06d2) (w 0x108c15f81bf117e 0xa0e13f82231206 0xa044fd8cc90ed1 0x253c03d804b01c6)) (q (w 0xda43e4830f061a 0x104415f891705b6 0x1fc400986250142 0x134c0e644978446) (w 0x92c0d784cb1222 0x125c44184ab1216 0x1bcc39b86290ade 0x22b43be878312d6))) (q (q (w 0x18041b488d90f8e 0x108c0df88bf122e 0xafc1a788ed1206 0x1fc400986250142) (w 0x6c07244978446 0x12c1ea8ab10f2a 0xc343c6894f00f6 0x13640c38883061e)) (q (w 0x31ec427824b04c6 0xa0c24b89a313a2 0x1f2446c87c7115a 0x6fc45f891705b6) (w 0x23b413f89030846 0x18940508411057e 0x6e11187f10026 0x6c141c28f10d1)))) (q (q (q (w 0x117c3ca401b8446 0x1bfc14281ad129e 0x26840a2445f8822 0x149429184911546) (w 0x18a45538c2501fa 0x25ac15982b1153e 0x9b430080130d9a 0x28b421c82db1712)) (q (w 0xafc19187f0828b 0x2a9407143238446 0x28cc4a7807b0096 0x1e5224bc30f061a) (w 0x6a4140894f17b6 0x62c3ca44a9835a 0x8fc2548c3303b2 0xacc55180f90652))) (q (q (w 0x142c24b888304da 0x1b943658aa71222 0x1df43c486cd12d6 0x189405084110f92) (w 0x1fc430082db0026 0x62c2f540f98446 0xa0405889fb134e 0x1ec02580e301ca)) (q (w 0x1f24187830d129e 0x4c31280a10822 0x1fc448b82db06d2 0x29d42e644a98446) (w 0x9f405480ab01fa 0x220c13681450d86 0x18545c483970952 0x22b419180f91346))))) (q (q (q (q (w 0xb6c1b488d90f8e 0x127c21189170c02 0xd3c61d890b11da 0x88c00d82bf0026) (w 0x1eea00dc2230506 0x30e40c58189003a 0x11c02589a70232 0xe443b780e50502)) (q (w 0x104405783eb02b6 0x3e600980a10882 0xafc00d88130506 0x6e11186250fe2) (w 0x295c48885451215 0x189405082fb04a2 0x1fc40df82db0026 0x21c419240fd8446))) (q (q (w 0x1df44b586290ade 0xda400986250142 0xafc00d89170c02 0xd4a0a2c2230fe2) (w 0x213c3da82631246 0x5144d189d118f6 0x4c31280a10822 0x3f43f8805105b6)) (q (w 0x245c00d82bf1206 0x283c4d140fd8446 0xeac19e8511028a 0x6c15f891701fa) (w 0x6e11182830446 0x32c207ec3470a8d 0x1e3442741458162 0x242c05884fd134e)))) (q (q (q (w 0x24b452b84191222 0x28417d82fd1106 0x240c3f880130c4a 0xef434442518446) (w 0x11a4585848b0b8e 0x13445bb80d30ade 0x93427e890b1702 0x6a43c6884f0a7e)) (q (w 0xd3c21f80b1134e 0x4c31280a10822 0xafc12885d90fe2 0x22fc48184e70036) (w 0x253c45143238446 0xc8c20c830f061a 0x189405084110f92 0x88c3f882bf0026))) (q (q (w 0xc7411e84d0861b 0x8f452b430f832a 0x2c407284d1129e 0xa24062830f008e) (w 0x18344b4890b035e 0x22fc3e4830d1106 0x284208834f11da 0x240c3f880130c4a)) (q (w 0x6c15f82510446 0x4c49680a084a3 0xc341288910861b 0x6c11187f10c4a) (w 0x15c5bf862684a3 0x6843a186b90f22 0x1a9c35881a5098a 0x122c5838685089e)))))) (q (q (q (q (q (w 0x1ec11f809b00fa 0x7d440981d7109e 0x31406a80d30f1a 0x10644e28883015e) (w 0xbec17e83030602 0x1f2446c87c7115a 0x1894050843f0822 0x1fc40df827f0026)) (q (w 0x15d40d481630446 0x113c0b083f680af 0xef44e2848b016e 0x5864f085a70572) (w 0x7d4427894f049a 0x1d4c2ba87c90f1a 0x6a40b8805706d6 0x242c1a684df0772))) (q (q (w 0x22fc476834f1876 0x269c0c589d71222 0x94421f841101fa 0x4c31287f10142) (w 0x68611182bf0036 0x220c136861b15dd 0x78426f80570342 0xd344eb81711222)) (q (w 0x269c48581a90316 0x9441dc80fd1876 0x104445f88ed069e 0x1894050801b087e) (w 0xafc11187f10026 0x253c1e88bcc80af 0x1f245f98b770232 0x10440a289a70352)))) (q (q (q (w 0x4c31280a1087e 0x2e8a0d0c2230fe2 0x11d40ca425182ae 0x68427e890b10e2) (w 0x6a41288609109e 0x10fc2088145134e 0x14400986250142 0x26220cac2230fe2)) (q (w 0x48a0d0c5171466 0x24440ca89030a22 0x1444d382510342 0x1f2415f8057028a) (w 0x28400d843f0822 0x88c3f880130c4a 0x6c11182828037 0x220c17e81cc8037))) (q (q (w 0xa3c434897b11da 0x1e0c4b586f30e6e 0x15144d1890b0efa 0x22b448b8c7b05b6) (w 0x139c2cc88d90f8e 0x213c50c8833117e 0x88c00d89030306 0x1ec1188cc880af)) (q (w 0xc3c0238add03ae 0x242c0d78289018a 0x1894476834f12d2 0x220c30688bf0f92) (w 0x233c44182fd0506 0x213c02b843f176e 0x240c50c81831066 0x1fc400986250142))))) (q (q (q (q (w 0x15e00d81730446 0x117a091c0fd134d 0x1f241a78c3b0952 0x18940508057057e) (w 0xa0c11187f10026 0xf8425c41a18446 0x30e20e6c90b09f6 0x6c0b986250352)) (q (w 0x104409182b98506 0x1fc400986250142 0x68415f822300ae 0x25ac57781cc8603) (w 0xc042158ac30efa 0xb6c15f81a11106 0x5cc111891706d2 0x21a20d0c0570036))) (q (q (w 0x48c17d82ff0dfe 0x28420881a1087e 0x15c3f880130c4a 0x736111829b1066) (w 0xd341b5875302c1 0x242c4a7857509be 0xd3c0b88c3b03ea 0x4c3e481a911da)) (q (w 0x10fc2088123117e 0x213c12681cd0506 0x10fc00d8173162e 0x4c31280a10342) (w 0xa6c41980570fe2 0xa6c41982b90446 0x15c0d0843f0246 0x4c31280a10822)))) (q (q (q (w 0x15aa02bc2230fe2 0x88c50c817b067a 0x48e02b801b02e6 0xa3c28289d310d1) (w 0x267448185451216 0xb6c091883300a2 0x5cc11187f1122e 0x213a091c0570036)) (q (w 0x28640bd833d0aca 0x240c0ca828282c3 0x269c0b08833133a 0x15c091843f028a) (w 0x4c31280a10822 0x6c0b982230fe2 0x39402389a680af 0xc145f987c9129e))) (q (q (w 0x852091c4110f1a 0x58600e8349074a 0x60c42781230505 0x28400d82bf1206) (w 0x88c3f880130c4a 0x204c26c81868247 0x9fc07c824b11da 0x104446c87c7115a)) (q (w 0x1fc400986250142 0x22fc48b80571222 0x88c48182bf037e 0xa0c091888305fa) (w 0x153c65e40f98446 0x5cc15f80f90a16 0x88c02b89110036 0x14428b89d481f3))))))) (q (q (q (q (q (q (w 0x60c419884f0247 0x5cc3f889031432 0x88c02b89110036 0x5cc07c856d01f2) (w 0x88c02b89110036 0x28402b8911125a 0x189411187f10026 0x17542a48a788037)) (q (w 0x102420188e480af 0x120441d836481f3 0x9541e481c0830f 0x6860598114832b) (w 0x208a00dc29d0035 0x22ea0e6c4df09c2 0x7360e6882f09ea 0x22d20fac49b097d))) (q (q (w 0x3e445b80f907fe 0x15e0c180568497 0x1b0a045c08b021d 0x14a416042b9965a) (w 0xbf60c586d8857f 0x269a17fc60114cd 0x39c08143018352 0x13ac20085f081cf)) (q (w 0x1844ee41038ba2 0x7f2088c1130222 0x2ab431c41138a56 0xc0e4c58ae683fb) (w 0x8de29582370b25 0xa12186c3cb0905 0x13c1bc430f8622 0xc763038942809f)))) (q (q (q (w 0x2464e1809103b9 0x10e021818f0049 0xc8e30885c70a41 0x28aa192c7b30975) (w 0x60c62443698dee 0xe465a7873286f3 0x22a21cbc4d3155d 0xcb419588a118a6)) (q (w 0xe9637085ac865b 0x50a1d5c18b03b1 0x155c25a41438a76 0x175c2ec89048773) (w 0xf263d98976877b 0x9c21e5cb270745 0x1d442c041fd83fa 0x138c26142718766))) (q (q (w 0x2821fbc5df069a 0x17e428e82dd0c8a 0x31e431e42dd8bf6 0x246c00d889c8833) (w 0x90c56244238622 0x32606480e088bf 0x20f223ac54912a1 0x6a4304449b8036)) (q (w 0x12ae21b86c08953 0x2dfa25ac0b31325 0x87e313862d043e 0x2e140ee80dd10e1) (w 0x18ca06ec1af00a2 0x148e2e884fd8a7e 0x9422a2c2a50fb9 0x28414a88570822))))) (q (q (q (q (w 0x227c44b85e30a8a 0x20f429188991466 0x1ec43ed89930312 0x71c0b98895047e) (w 0x71e44f8897039e 0x96c44c84fd1079 0x394095894f1466 0x71c2e8823f0f62)) (q (w 0x225c2f180a10822 0x73c0b98895113e 0x1524645889c838f 0x22620e7c9c70a5e) (w 0x31c14c42518aa2 0x264c0b5881f0fba 0x14ec3b34299803e 0x3cc501886f113a))) (q (q (w 0x2f5a27ec0a507c6 0x5b427e8547815e 0x5cc44a81970332 0x151c07944fd803e) (w 0x150c052876710de 0x264c0c6816d107a 0x13f400f8173113a 0x154625885fc8a9f)) (q (w 0xf9e310861f07ce 0x18fc1f789710fb9 0x2d6444983e71442 0x207c00982a31136) (w 0x267a1f3c54f09fa 0xa9444d44fd803e 0x1f744c9854f80f2 0xb8c43787ff015e)))) (q (q (q (w 0x13f441e82cd05ca 0x153a27ec3e7003e 0x156c44b454f8c1e 0x159626984d5140a) (w 0xf742e58057113d 0x226c2b283df04fa 0x14fc2ec87dd054a 0x153e3ee854f113a)) (q (w 0x225c1528aab1135 0x9f4364893515ca 0x17642a7886f04da 0x1f744c9818b112a) (w 0x7c0528173015e 0x2822a7c4fd07ce 0x21bc44e877b11a6 0x9ac136861310ae))) (q (q (w 0x1b2c3c1827d0b92 0x225c572873d0e6e 0x17640098385082e 0xaea2b2c8950a7e) (w 0x21bc3bd889f163a 0x1b2c13e85c904da 0x271c399873d12d6 0x15ae14a88570bb2)) (q (w 0x15b63bd8bc90b29 0x1d9c44e83e30c41 0x8f42b6886f0e0e 0x225c52b8b771992) (w 0x226c14a88570ad6 0x14fc2cc80a50aca 0x5ac0b680b5112a 0xf9c00f81730336)))))) (q (q (q (q (q (w 0x2d641e854f09fa 0x2d40cdc18b1325 0x224205ac3e7003e 0xf7c33b44fd8f36) (w 0x267c05a454f9686 0x28205ac01f07ce 0x264a1f3c9e70c9a 0x141c4ab4565803e)) (q (w 0x141e05a88990a16 0x141e2838a8d12ad 0x15ae3ee82a50d9d 0x66e00f819b0a0d) (w 0x2f5444d8b710081 0x189400982a3179e 0x13fc24b82168083 0x27443bc8896892f))) (q (q (w 0x1d9c437849715f2 0x2943d8889d0a92 0x18940508b2f1136 0xa5442b82510026) (w 0x2cbc0c4889b107a 0x2bc05089930822 0x1894020881f0ad6 0x2264009801f02e6)) (q (w 0x1060cd8895016a 0x9f4200834d0571 0x2dc445826d1122 0x1a6c53f889710de) (w 0x109c2f6877b05c6 0x6240b68857107a 0x264c3ff829502d6 0x15ac5c780af1136)))) (q (q (q (w 0x4c00f80a502e6 0x22542ec80b51132 0x66e020889f0336 0xa8c44d8c0d127d) (w 0x1040cd881f17ae 0x31c2424041816a 0xbe41f385fc816b 0x4c05a80af082e)) (q (w 0x15940c4816b0082 0x24c406e834e816b 0x85c2a68527018a 0x225c063c74b17be) (w 0x3763d8852f138e 0x2c2c06a823f1311 0x2f7c10b856f05f6 0x129444b85c70e96))) (q (q (w 0x2264272853f15ca 0x37430e864f131e 0xbe421f829510ae 0x20f40098545015e) (w 0x37644988950bb2 0x71c2d1856f0e95 0x14fc0288989047e 0x40c44c888b09ca)) (q (w 0x62c44a864f0c86 0x71a0cdc189107a 0xdf44c483d1084e 0x223a0e3c18b00a2) (w 0xd4c0e3888b0802 0x66c30e80c7112e 0x104417c843f1122 0x215c15287dd015e))))) (q (q (q (q (w 0x26ec3ab876d052a 0x224c06e87330e6e 0x10400981730f62 0x15940c588950312) (w 0x2902063c0b51136 0xbcc06ec28d0622 0x1f7442b80af0142 0x66e00982a5052a)) (q (w 0x2d444d80c708d6 0x5b40c4816b0082 0xf7444d40b58aca 0x227a063c7dd054a) (w 0x226a063c0c70e02 0x28417c8cd30336 0x4c44980c7015e 0x5b40c4816b0082))) (q (q (w 0x37454c40c78aca 0x73c27f88968337 0x222c0818890838f 0x226457288970a0a) (w 0x1b1449a876d038e 0x18a20e3c0130d92 0xbec2b7853f15ee 0x13fc10b8cc91132)) (q (w 0xfb42f841cf89a6 0x25ac49d8a5f1622 0x9464dd876d0e66 0x193c146c4890c39) (w 0x2b9215cc43f1132 0x73c44b82b904a2 0x215c2e485cb1122 0x227c0e3829504fa)))) (q (q (q (w 0xbcc469889b0336 0x294057841105f2 0x176441e82c50026 0x22720cdc4d3112a) (w 0x226444f88d31726 0x1454644840f112e 0x1f74152889b0a06 0x225405a80c70336)) (q (w 0x62c0b5818902da 0x10416281730aca 0xf7c5ec8782816b 0x1764300853b14ce) (w 0x10fc4d9861c818f 0x3745e8419b88d6 0x1040cb820b05ee 0x7c24f819902d6))) (q (q (w 0x2d8206ec89f016a 0x2d42a341998c7e 0x83444f819901ba 0x10405a849f032e) (w 0x225c6058a5a81bb 0x13bc26d84e91116 0x31c6058a4a838f 0x2840cd889d038e)) (q (w 0x83406e8625063e 0x2940b9849f032e 0x207c02082c50026 0x2d414c40dd816a) (w 0x193431f83ee838f 0x2bc4c9818d05f2 0x104009801f038e 0x73e06e8895016a))))))))) (q (q (q (q (q (q (q (q (w 0x105c1f785510335 0x37444a80b50026 0x2d45eb8625039e 0x264c0c682f88337) (w 0x7c0cd81c7015e 0x66e06e88950082 0x634258819905f1 0x2bc20b89930bea)) (q (w 0x37444a8041003e 0x2f5c0cd889f039e 0xa8c44d4041816a 0x2d440f804101bb) (w 0x2d6284861c8083 0x2f5a0ccc50f096d 0xcec1c5419b8ad6 0xe2c2b184ba838f))) (q (q (w 0x15c40fa41cf9982 0x82e2248bf083eb 0x8362ea84e90bcd 0x1842128c1ff02e1) (w 0x185a14cc6030a6e 0x261215cc54305d2 0x316a18fc2530486 0x19141c08c0d0e02)) (q (w 0x2f5a19dcc0b1132 0x105c0cd435387ba 0x2d020cdc5f91132 0x103c5bd437d8f16) (w 0x14045a188968703 0x183c4428bd712fa 0x5fc0df886f0c0e 0x2afc22f85a887bf)))) (q (q (q (w 0x31a403e83c507f6 0x1a2a1f3c625192e 0x2a449780ed08ba 0x227c32b84410ffe) (w 0xccc1f5842b07ce 0x2c3c4d781750662 0x1a8449f84171122 0x2f445eb80a50e6e)) (q (w 0x225c3c187850f0e 0x222c5a186130ece 0x1ebc446888907be 0x22140bf85d7037e) (w 0x166443786070c1e 0x66a1efc53b09d2 0x155c584419b8676 0x13f444b433b8ace))) (q (q (w 0x224c44f888b0336 0x2d742fd84f70a1a 0x10fc32680b487cf 0xf1463440b587ce) (w 0xf9e2d185a90aea 0x227a1f6ca930511 0x117e38083ef86a6 0x152c1048395094d)) (q (w 0x12de2a2889a892f 0x332226dc73f1079 0x226a0cbc19702d6 0x28e417e42838506) (w 0xbf64ce8511078e 0x3122283c28f1135 0x2a1229bc6bf127a 0x303c49f454785ce))))) (q (q (q (q (w 0x158e5ed8bdc8aa3 0x31ba15cc4370571 0x66c44d45658026 0x15b627584e70ad7) (w 0x15ee028850503b5 0x24c08a80631325 0x323c04980ad05d6 0x249c30b40ad910a)) (q (w 0x7341f3888a8b23 0xe044ac8a4b112e 0x2a402c43818336 0x1acc35a86630d02) (w 0x15e4156807f03d2 0x125c1ef8b390022 0x31c1068b0f02ea 0x8141c0889509d2))) (q (q (w 0x28435e87370d42 0x2f5c3c487830f0a 0xb942a186130d76 0x1ebc444817b0492) (w 0x66c2eb81bf0026 0x16644f889d0c02 0x175429d84e70945 0x26ec0be847480ff)) (q (w 0xf7441740c79282 0x5f642a890a82f7 0x7a63268a010141 0x682106c29f112d) (w 0x254c30941a180c6 0x265421342ad8566 0x6c44b43818352 0xb4c3f243df921e)))) (q (q (q (w 0x11d62a187bc85a7 0x15e6302842d0c21 0x5ea073c0e70585 0x19141bb81bf127e) (w 0xa7c485801b121e 0xade13682b68b3b 0x308a1d5c1a90755 0x167444b45cd808e)) (q (w 0x17ae61587ec8b3b 0x17b617681e90c41 0x225a2fac781105d 0xc3c05045fd851e) (w 0x21942fa80130352 0x2c4391846b0bfa 0xa840bd890e8bfb 0x2424485817b92e2))) (q (q (w 0xa942fe87ed0b3a 0x17d22fec5fd0fda 0x24220bec20d02fa 0x5ee3f6859d02f6) (w 0x5f6106890b02fa 0x6c3f68cd3121d 0x83448588971856 0x203c4ae88968c13)) (q (w 0x243429d817b015e 0xf140be88ff0c12 0x834485859d1212 0xa6c4db882e82fb) (w 0x5f445d889702f6 0x23a20bec20d1216 0x18463f6860987fe 0x834485893f02fa)))))) (q (q (q (q (q (w 0x186e31f80a08c2b 0x2a8c5f78561105d 0xfec36588bb13d6 0x175c54388e90f12) (w 0x2bc407861b121a 0x21fc052846b0026 0x5f4106890b0bfa 0x5f60be86110c2a)) (q (w 0x1586172854314dd 0x12c3918ab30dfd 0xf1a2fec7c1008e 0x87c2d343c7882a) (w 0x12045e5813d10e6 0x2e9c2898457086a 0xfec474421f878a 0x4c4f380a08c23))) (q (q (w 0x18b60d882848c2b 0x83448589b70be9 0x18243f686111176 0xdde28c83768beb) (w 0x109c2fe8b0d101d 0x127c29d82dd12ba 0x22ec1e280a10bea 0x24fc30d890d06ee)) (q (w 0x225c4be801308d6 0x834485817d082e 0x209a0bec59d1212 0x242c20b817d0536) (w 0x225c6408897041a 0x5ee106890b02f6 0x5f63c3873b0645 0x73626989b10399)))) (q (q (q (w 0x5ec47a864707bd 0x181c169417b8bde 0xb4e14f801a841b 0x17ac485817b127d) (w 0x2c4590417b853e 0xc8e39c8a6685bb 0x12420bdc17b112d 0x30f43d4437783ea)) (q (w 0x1f22248c29507bf 0x1f422cec491171e 0x142ce89930036 0x1c5a2cec4910012) (w 0x144c9801b1912 0x17ae24887c90012 0x17d6248897d0f91 0xc420b89e30185))) (q (q (w 0x1f2403a806f005e 0x248c0bd402f8922 0x1be25e851a8063 0x5ea03ac4bd0b2d) (w 0x131c0bd40c38b0e 0x1336266817a898f 0x5ea264c4c902f5 0x13440bd44cb8996)) (q (w 0x146e25e859289a3 0x6ea0dcc4bd0371 0x14040bd41bb897a 0x1416282817a8a03) (w 0x5ea281c50302f5 0x13fc0bd44fb89f6 0x13de27b817a89ff 0x5ea28ec4bd0a39))))) (q (q (q (q (w 0x16340bd41af835e 0x16262c4817a8b0f 0x5ea0d9c1b302f5 0x6d40bd41ab8356) (w 0x163651a817a836b 0x5ea2c9c74b02f5 0x2dec0bd459795e2 0x18265ba817a8bfb)) (q (w 0x5ea267c4cf02f5 0x2f1c0bd461196fa 0x18ce5e1817a8c37 0x5ea333cc1d02f5) (w 0x26fc0bd46739772 0x8b625e822c8cef 0x5ea1c2c38502f5 0x201c0bd4217842e))) (q (q (w 0x1a06664817a8cf7 0x5ea342cbb102f5 0x331c0bd454d8a9a 0x1a2e5c2817a8d13) (w 0x5ea34aca5702f5 0x12f464a46b192ca 0x1ad664b817a8d67 0x5ea096c12d02f5)) (q (w 0x12f4119460b8c16 0x1ae6648817a8467 0x6f2367c97302f5 0x156c0bd41bd897a) (w 0x1b4661d817a8ab7 0xcb236ccb3502f5 0x12f457d432d897a 0x15ee2bd817a8dc3)))) (q (q (q (w 0x8da0bdc19702f5 0x12f40e64197897a 0x8de2ce87c4839b 0xf7a248c4910f91) (w 0x1400487150522 0x17d461f874487bf 0xcc28184cc897b 0xce1ef8491006a)) (q (w 0xd600480050979 0xba25ec79b0e5d 0xf7438b402f8bd6 0x2400283df005e) (w 0x1c4c01984bd0922 0x1d6411b80350a32 0x124400480050bd6 0x26005800587be))) (q (q (w 0x270405b8a5306d5 0x13a005c34d09c6 0x12e2017c51707a6 0x1403d403389ee) (w 0x13e0028a30806b 0x2aca03dc00513d1 0x144e14237800a 0xf7e0028a3286d7)) (q (w 0x1842248c00516b5 0x1434544b9800a 0x5de0028176897b 0x255223fc00508fd) (w 0x141b3459d800a 0x446002811086cf 0x2ef2048c0050121 0x142dc45eb800a))))))) (q (q (q (q (q (q (w 0xb761d482dc800b 0x3ce0f7809301e5 0x2a022a3c5d70a8d 0x17641bc45b98072) (w 0x164c55c828486f3 0x27ac41545938366 0xf7441545f58542 0x24fc308c7e90542)) (q (w 0x20aa345c8fd11f6 0x182441547018542 0x6c44947138542 0x9f2345c68b0bde) (w 0x31401a42cf859e 0x15ea391c1290e2b 0xa5c005457b835e 0x24ec2ba84dd069a))) (q (q (w 0xa5e0cf84d08017 0x1d6239fc0b71381 0x4ba3a1c18f0312 0x12542b2412f8d16) (w 0x4be09788928acb 0x31c217ec41505f9 0x6bc33b468b8016 0x1d1615287e88cef)) (q (w 0x7123a5c4ff0995 0x179c356856f052e 0x92429d85d5018e 0x119400d88fc818f) (w 0x24fc14bc5ef18b6 0x19c6338827c88cb 0x158a356c2d11251 0x175c3564563818a)))) (q (q (q (w 0x18a630086288d5b 0xf1a3a8c28f1125 0x24e441543c78bfe 0x166414b87e90542) (w 0x67c187475b91f2 0x2de41e083768ed3 0x2cfc120824f1276 0x288c2ba846d0efa)) (q (w 0xd3426f85430c02 0x11b61a988fc86ef 0x4c45287b906ee 0x23e409782e50bae) (w 0x1d6c1fc88e511ee 0x1c021bbc745108e 0x22dc1bb834f0da2 0x104c3a887e910c2))) (q (q (w 0x20aa1bbc74511f2 0xde415084cd035e 0x11b23b7c12f0a86 0x11b639b87831446) (w 0xb942eb834f0ede 0x22dc09785430fd2 0x21841bb88f30826 0x1d143ad88f711f2)) (q (w 0x11b21bbc8470ea2 0x4bc2a182e50bae 0x11b41bc871288db 0x4bc47b85430fd2) (w 0x143c380446d8be6 0x11b63f4846d11e6 0xddc2368413116d 0x211c3a2875b11f2))))) (q (q (q (q (w 0x11b62fa87e886ef 0x1fa41508b8d1055 0x2e4c33945f591f2 0xa84308882b11fa) (w 0x23cc47b87e9025e 0xddc2fa88f30306 0xb943a288f90eb6 0x17ea1bbc12f108e)) (q (w 0x26dc41545018a02 0x31a2fac8930536 0x20ac1a7847506ba 0x1a844be8385148e) (w 0x288c3c187850e6e 0xb942eb86011726 0x139c0c1812f0a86 0x211c1bb85f5116e))) (q (q (w 0x14dc3b4887a818f 0xe145a188e50c0e 0xa6c415835d825e 0x22dc06388fd1126) (w 0xb942eb81830bea 0x150c1bb875110c2 0x20aa063c12f108e 0x25f4449850f0536)) (q (w 0x31e1bb80c711e6 0x17d624a8c591891 0x31e1bb80c708c9 0xe0a1bbc29f1125) (w 0x318c08140c7818e 0x135c24a805688cb 0x65c31e405785ca 0x171c49285f08c23)))) (q (q (q (w 0x1d0c06347018b82 0x1d0e28b8be48e27 0x11b23a2c04b084d 0x2e34479446d936e) (w 0x1da6097853b0eb7 0x1d8435286050e09 0x89c199828f034a 0x1fc634816504ee)) (q (w 0x29842298c49097e 0x7d45c688f3092a 0x1df43c1893b0e6e 0x6fc46488a50c2e) (w 0x137c09785d70026 0x22dc339834d0ed2 0x89c4bc476f88da 0x7d422984bf0dfa))) (q (q (w 0x2123bcc49509be 0xcc443d83eb0f1a 0x26ec4a0807f0d5a 0xd740bc87790e82) (w 0x23f4634828f10c2 0x232445284950f1e 0x175c00981bf018e 0x19cc1a68769025e)) (q (w 0x10c43ad846d116e 0xb9c3b7842b0872 0xa5c1fc88e5025e 0x3e43f44085927e) (w 0xe0c23688b7010a 0x3e661687e8810b 0x23ca14bc75110c1 0x186c0ef850f11b6)))))) (q (q (q (q (q (w 0x2e3c47b82e70bae 0x4bc30380470e26 0xa5c4fa887b04da 0x23e400980f90142) (w 0x984213412f86ee 0x284063812f06bb 0x4be07c82970026 0xe0e130825b0069)) (q (w 0x143c1a68b1b11e5 0x75c0ef88b7033e 0x314472838317ce 0x214023812f016e) (w 0x1c4c5c788f70c36 0x4c07c80a1052e 0x216063837711f2 0x6a41c08b770705))) (q (q (w 0x28438980850eb2 0x31c07c82970026 0xa3c2138860810b 0x4c13088930142) (w 0xe04050412f818e 0x31409487590312 0x202c063801300ee 0x2b721bbc12f010a)) (q (w 0x12a43ac81290502 0xddc18b82370096 0x202c06380130142 0xe741eb4129810a) (w 0x6b400280350d46 0x945c78be703ae 0x9640c7804700c6 0x23e409486ff0eb2)))) (q (q (q (w 0xddc44980a1053e 0x21440580c70026 0x21607c8297025e 0x19a063ca7b0ce1) (w 0x100c2104067810a 0x3e614f87dc810b 0x4c0508129854a 0x96628184c6825f)) (q (w 0x226a14bc4fd1115 0x4c050806708be 0x298c3fa4377825e 0x6c00980a1073b) (w 0x120a050c12f06ee 0x324a097c3bf0866 0x22321bbc5c50896 0x18fc05043bf853e))) (q (q (w 0x107c4cb861487af 0x6c44644038a32 0x107e46c864711c2 0x10c629d849506c5) (w 0x235429d84d506c5 0xa6c42a882488bf 0x11b61df88d9111a 0x17163f1829d1119)) (q (w 0x238c033446d88da 0x238466985c48c2b 0x22341df88d90036 0x24fc322845e8ce3) (w 0x6c470867111ba 0x233424a85c5111a 0x4c1df88d908da 0xeb61d983af075a))))) (q (q (q (q (w 0x53444643b3870a 0x19c0ce8725163e 0x216a0a6c5ef083e 0xfd405b80bd0d0a) (w 0x2724462824b029a 0x107c28183b1075e 0xecc3f186090bde 0x28205ec3ad0026)) (q (w 0x53660385f70c9a 0x2f605e829b1049 0x2232125c4f712f9 0xf5c49f40bd817a) (w 0xefc46c43ad91c6 0x193c05040bd817a 0x103403340a18c82 0xec63238066875f))) (q (q (w 0x19a1d9c64d00cd 0x190c03343bf881e 0xfd6327806687af 0x19a206c41d00cd) (w 0x1044033440f887e 0x107622180668823 0x19a0aec15d00cd 0x1104033415b82b6)) (q (w 0x10f621e8066883f 0x19a1e7c3cf00cd 0xf5403343d187a2 0xf361e6806687ab) (w 0x19a21fc48700cd 0x55c033441b8836 0x5560aa806682af 0x19a0afc15f00cd)))) (q (q (q (w 0x123403344418926 0x117e24780668887 0x119a033c48b00cd 0x11ac1ec446788d6) (w 0x11b6235865a87b3 0x1132243c46b0cb1 0x11ac32a444d88d6 0x11ae23586568917)) (q (w 0xa620a2c4150289 0x32c1ee42998baa 0x7f618881fc891b 0x16e2247c5e9172d) (w 0x16ec38044938812 0xf9e26f83e68b73 0xab22b0c5d70ac1 0x14ec0be42ad8c0e))) (q (q (w 0x2e2f1800a82fb 0x18820fcc5e303f1 0x67424745c5881e 0x19161df85f88c87) (w 0x177c08146478766 0x24ec3b581028c9b 0x15dc12085a68c9f 0xa408f80028483)) (q (w 0xa60d786b08007 0x1a0a08fc0bd0df9 0x2f40364655817a 0x195e05e868c80db) (w 0x1c1232cc0bd0e05 0x2f4334465b817a 0x197e05e865e8cd3 0x2e1a338c0bd1309)))))))) (q (q (q (q (q (q (w 0x2f412b4683817a 0x54605e815084af 0xc7a197c0bd065d 0x2f4589431f817a) (w 0x87e05e821e8d0b 0x47a05ec0bd0ef1 0x1c42b1468d8dd6 0x10ec32f87188ac7)) (q (w 0x189e33686268877 0x119a351c34f098d 0x2b1424746b18266 0x100422b81f88dfb) (w 0x5760ae803483f3 0x1872380c40f0c39 0x1c0e207855d8aba 0xdfa382c40d1719))) (q (q (w 0x9a21bfc517079e 0x8c41ef83830c66 0xa427d867716ee 0x13ac3604029835e) (w 0x2842434231880e 0xf3e14f889e84d3 0x532319c29b1441 0xde433946778be6)) (q (w 0x16b429f87551376 0x186c4c187f48e27 0x91423b461b870a 0xccc32f86788e33) (w 0x7d4627835f004e 0x24ec4dd86f31542 0x1c943938729033a 0x1ac22c81870daa)))) (q (q (q (w 0x125400983c509ce 0x2c0a035c34d07f6 0x40b28333004e 0x1afc0fa81a51666) (w 0x139c0ce893b1542 0xfec24a85d90026 0x1aa432a8679069a 0x9a000c7cf00da)) (q (w 0x1bbc3998421189e 0x1f3c32a86790002 0xfec24a83c509ce 0xca417d807a8003) (w 0x1f412a87d90db6 0x298c3fa806b0002 0xb640a480131162 0xd341fd886d106e))) (q (q (w 0x23c41e284950e32 0xddc40b861b051e 0x20dc33b871310a6 0x288432589150c66) (w 0xe12000c91b11f6 0x101c2f8406b892a 0x596334833880db 0x39219cc0a10abd)) (q (w 0xe2a1bbc051082a 0xcfc004455f8752 0x18ce0d786808c37 0xfb2325c20305e5) (w 0xa40d48669869a 0x57c0ab80348cef 0x1c4e0c9896c8d53 0x13223a8c18b1339))))) (q (q (q (q (w 0x15bc3404759835e 0xb3616689368eb7 0x18f23b4c0b10e9d 0x1c4c004476f88ce) (w 0x1de629d86168e27 0xfda3bdc0b10e5d 0x1dac2f885bd0f9a 0xd3427185dd165a)) (q (w 0x19b4579477f8802 0x171c4b1466d8be2 0x9b416747818be2 0x1a60348440859f) (w 0xb32033c46900cd 0xf5403742cd84da 0xeac5bb83de88d3 0xa7c44543ab8352))) (q (q (w 0x1e460238c2e8f17 0xfa23c9c41101c5 0x12c01a425b84b6 0x17321f4c0e517e6) (w 0xb4c47847958a16 0x215447647979122 0x23b23d1c891053e 0x17e23d4c5e512fa)) (q (w 0x923d5c40d0762 0x1cbc0c7805f0ef6 0x1dee02580710952 0x250466982b911dd) (w 0x22443d585ad0eaa 0x1ec647588e7108a 0x1cdc3ab85ad0f55 0x1dec422853f06f2)))) (q (q (q (w 0x1e8c47387971122 0x1c3c53b88b50a06 0x1ea4476851511d6 0x16b44de8ae48ef7) (w 0x1e5c3bd84268f67 0x12a4397477b8bca 0x1d142138b7715ba 0x74412e47b58f2e)) (q (w 0x334c12e41d19122 0x128a3dcc7971122 0x175429d86070646 0x23ba191c4d5092a) (w 0x239c43c83230f72 0x6bc3bd83310f46 0xaf44c586108f73 0x2cea308c3110576))) (q (q (w 0x15bc47684370762 0x1e0c5f5829f0c2e 0x128c39987371276 0x23bc00985d90a76) (w 0x3dc3dc861105da 0x67c3bd83311122 0x23ac0d784d5092a 0x21143cb874503a2)) (q (w 0x1ba308c7a311ce 0x394618836d082e 0x184440480050e46 0x8412d87a3035e) (w 0x1e5c3a281d10ef6 0x8dc14541d1908a 0x7440eb8add0706 0x1e5c3a285eb0012)))))) (q (q (q (q (q (w 0x1dea0e8c8450ef6 0x1034072428b8c36 0x1ec440487b3000a 0x239c448859900de) (w 0x23b21b6c8b50406 0xdb447585150bca 0x7443d1828b0f52 0x1e5c3a281af035a)) (q (w 0x18463bd80090042 0x1ea6072836b0509 0x1e8c1458c3706d9 0x2401081db03a2) (w 0x1dec2f5876311d6 0x7463cb86110e8a 0x76c0e8850304b9 0x224430887450bd6))) (q (q (w 0x23b20e8c77b0f2e 0x1a04383829f0c12 0xc3c5bb86ff1122 0xa2e0e881a90f2e) (w 0x23ac1918cd311dd 0x97419888e702ee 0x1d145bb830f10f2 0x1e5c3bd81d10352)) (q (w 0x5de3d1828b1122 0x1ed443c82c91089 0x1e5c44881a9061e 0x157c4b041d182ee) (w 0x63c2d7821b13b6 0x2114564879f00be 0x1cbc2138311058a 0x21e44fa80c503a2)))) (q (q (q (w 0x1e5c4488177058e 0x5de448817705ae 0x38e025815f01c5 0x74615785c90569) (w 0x86e1a381930049 0xbe01780230b39 0x14a42088a950975 0x694355865884bb)) (q (w 0x30044de88748517 0xf4423442af8a7e 0x1a40858440856b 0x57c025809d01ca) (w 0x17c15a809c80d3 0x1eac38b410b9862 0x1c425480b1056b 0xb1e07285ef0036))) (q (q (w 0xb1c00482610215 0x22085c0710952 0x12a408581af15ba 0x1dfc3c5410b80e2) (w 0x1444287830502ee 0x182c0eb81df033e 0x39405b810b0322 0x1c4254826101c6)) (q (w 0x27419885c281c7 0x35c4d3805f0086 0xfe403884a904c2 0x38e20880e281af) (w 0x96c0c782b5134d 0x1e4c06280350952 0x38e071829f0036 0x12a412d818f0011))))) (q (q (q (w 0x38c0af8157006a 0x42e1a784d081c7 0x55e0d489fb084d 0x30c4558837113e5) (w 0x2464213826100be 0x35a15ac89b0036 0xc1406d80b7130e 0x30c4269804713e6)) (q (w 0x26640bb834d0d66 0x2464213804701c6 0x6bc45f889b0036 0x6c48c842713f6) (w 0xad44d380471136 0x1d140ab40d7934e 0x55e44d801b1232 0x2aec1c540d781ae))) (q (w 0x20c1a282f70c82 0x109c04c805f004a 0x75c3c881af00de 0x11c0c7825b000a) (w 0x6c48c830506ba 0x127c06b81571136 0x107 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,77682855977694953697222729),(1,163424406938735201178414628868),(2,95668317429913),(4,1327236),(5,8377088290750377728064530516992073),(9,119),(13,8523808833),(14,125357748953229),(19,9740061028098951421956),(20,125906363687014),(21,13208400238713586335751),(22,846806301352297986226297430086),(23,596747854763683300060888703109),(24,8892154899028178436198),(25,1121522214451314790),(26,11678236816),(31,1459208065542299652),(32,11074183232),(33,59243748495756043683463301),(36,9371977417675251196067),(39,131403519107230),(41,900812295256481924),(43,4686036011203013943341),(44,9372081033444042580009),(51,76774907085813264256581728),(52,5192831711502435561395970506891360),(53,1121489226216284259),(54,113643491687329514818117705),(55,9150666052578913615975),(58,1144046262787883111),(60,75262532114492191258148977),(61,855784545856987280),(63,107599010140682713744089156),(64,13577312604388730216457),(65,41210124811822131747846281828261363813),(66,812122821726034709945124069384),(68,128451320029296518781566984),(69,66496823744058005491163273),(72,8560149530649933652113),(73,102815948365981),(74,1044950023857815697),(79,103367511405016790553763859),(80,17249050865),(81,15975105562108967944211),(86,76170443923776332519440445),(90,1139547610292092992),(94,32702415033070411809028937164888071762322244567074),(95,136354743484481),(97,140203907735654),(99,2535588435190407518493646237499412),(100,972877585339023496),(108,129757741424773),(110,16643522601),(113,55314739582011247040397377),(115,5760674801175557219238609412136980),(116,5030572432558413719957629421158500),(121,103366643785891),(124,10201538584),(126,1031445275443667077),(129,13872496543862459392073),(133,130855306838118),(134,56826376431345803499569292),(136,66497856896844568011686036),(137,131403183644839),(140,842273746974982288),(141,14093884496544901898271),(142,1157564200911765568),(143,1783483732595408962),(145,8892235962172203892889),(146,103367511432038939214995487),(148,1245305),(149,972864940955304072),(150,8560181062994285076582),(151,106390084249003342296588320),(161,309519165702428374188352053273),(162,120959769190533),(166,16980582632),(168,158470228893074475671022075910),(170,88521357631584),(171,74960153103653641735315576),(173,88521223381088),(174,783714856452989024),(175,88520954880096),(176,564561111473924030507882152068),(178,262472306053458114634186244126),(180,130869835760325128897200163),(186,107598678076773038303813667),(187,100616656592982),(189,8781677094369861328998),(190,1059714456840302059865380298788),(192,89070710726720),(195,2109610787560398836092710112460808),(202,309521886228262379271869661201),(203,131957435752551),(204,9187541524126652276905),(205,16711024704),(206,3383639),(208,8117414164280642871429),(210,10846928735012546469922),(213,92919941062758),(215,100616656707686),(217,100616522457190),(218,100617059360870),(219,819750800968704162),(220,783718705347706983),(221,819750800968704103),(222,75264081699544476282822759),(224,309521886228262383120697229360),(227,15705120965),(230,9187235237564978634855),(231,139103590449316),(232,11584834534455803985946),(244,77682819084258487620018294),(250,108203214796076295335501894),(252,38387859407304502142492745),(254,77380661137087606228795546),(256,12482781242),(259,534852968530387177594783252633),(261,139104060137629),(262,14020088509751938736173),(263,16644489257),(267,104465886896230),(268,8449455557608085938316),(269,8449369975469257064581),(271,285879954698489965113258796356429416505147352338898950),(273,1121466134257213464),(274,886400735498763035597200678959),(277,1053944579265757355),(278,94019519832167),(280,20771662187728113116753906963248128060),(281,7010609527556194762855),(283,140200551833744),(284,105015105847459),(288,111225344837137533896089645),(293,136904566841446),(296,70729023419972130977382563),(299,158471136067117589551607054342),(300,1121527162387898470),(301,6752296556031584272520),(302,581901035776826818241594720352),(306,761192458859642944),(308,1157564759191519329),(311,1787965339372404740),(312,311994743918519630106273644550),(321,16644489336),(325,2150158270166174219503245789028386),(326,1153060607592628288),(331,7379269648765816676416),(332,1711436585059000412),(340,16643981353),(342,309520072654889869058316320794),(343,2353039321721769691215933561217060),(347,11585104750433446215706),(348,14020088508101597437981),(351,1067482316921069722),(358,35063018196911195341299732),(359,11363716799399867949076),(361,1040449),(366,1067471872701177989),(382,125907571646617),(383,14020097521898996146236),(384,9150409312211687211128),(385,9408911437119804899483),(386,1116981778298609784),(387,14093884494344469569567),(390,106389641527147773028466705),(391,140200283398310),(397,105015844192401),(398,309520072839370821693805535264),(399,2292174755704602402217194485432326),(401,37783101291044111588491323),(402,125907236135076),(406,99139296414992465398530115),(407,30529029805961730265759748),(411,1459221259950268420),(412,139104395681965),(413,130307497238592),(416,1153060605445144640),(423,1638599),(424,76775976785270118072426605),(425,17114800280),(429,13134644792563942072361),(432,1080952981279645808),(433,2393604140929220610521119094079558),(435,8634107671771513987225),(436,129661648049189520411271190),(437,12819243169),(443,905316444572688532),(444,13134568225872584187949),(445,136905037226185),(446,11400659861782771015767),(447,72845750530552538885849184),(448,77075773301490041740353689),(449,97318390276254),(450,136900540309606),(452,103367511445553036632072214),(453,1917132),(456,13171439187774589681686),(459,111229772096250370754945072),(461,128452353245149422426816524),(462,17046896766),(464,17046683689),(465,1153060608666984621),(466,97020466443151543206682669),(467,1026913081601368137),(469,8892375604547917521059),(470,16980582553),(471,14564270176),(472,141304358969440),(473,141304224751712),(474,128657692524572),(475,1135035763789889564),(476,1058473471150235812),(477,1121522216062230676),(478,16913301621),(479,16711884896),(483,1031434826929086567),(484,125905692557461),(485,1153060605378535536),(486,114912723607648),(487,17046683769),(490,132505178087520),(491,141304359002208),(492,941364485729419361),(493,136905372278937),(494,140204444033176),(495,132503030800542),(499,7464563110583809123090600611545136),(500,534846621005620789956595359892),(502,103369909833044187369103430),(503,136899399237696),(506,141304224686176),(507,108203325431499792375685158),(513,1139547608412659865),(517,83571004678233),(518,136903761535072),(519,16980353120),(520,14563876960),(524,9482775008696860131486),(525,119310501748832),(526,139103053258848),(527,14832345184),(528,812122821726039217393512292360),(529,9298019303495060914296),(531,1148518521636069520),(532,15237560095721850101786),(536,2535593388461943308978765764886598),(541,37480611536681379310354460),(542,14832738400),(543,141302076940384),(544,9445723876418527690848),(545,9445732885817342558304),(549,139101979648157),(550,1135028615823720545),(553,108203214751036998446268454),(557,13134568226422339960873),(559,9445732885816805687392),(560,12913288357382577635358),(561,13503584176538450182190),(562,2576175541247943418765349703090221),(563,14966571105),(565,1157564759124344929),(566,1157563659344281697),(568,21103969186674342085033905772875726936),(569,6936876267617840779204269000892438),(570,111225787599528249327460393),(571,279805582334304714428468559919),(575,972881985667440797),(578,1491096),(579,1157564758855909473),(580,139104126632000),(581,1157564759124410465),(582,140204444033049),(583,12618036868861905264713),(584,15369347237),(585,99135754568056224639819793),(587,7221280614359363798183568682098724),(588,977381735594664085),(589,94566523797548),(595,13134568226422339960868),(596,6752287546632903573640),(597,20771662187728113116767417761861697565),(598,56826413392396192471875724),(599,8892303531561723437201),(602,89070979162176),(603,16644243520),(604,596752387682082005914106265702),(606,8892154895179149541478),(611,130857454583910),(612,130857454321766),(613,1071984267951915110),(614,127556637737062),(615,9187550514281664790630),(616,130855172620390),(621,139104126238764),(633,9150666049826107293801),(635,136904835899494),(636,7527118361618249416748),(637,128108473950310),(638,4685981958111477964864),(639,132506788896870),(640,136903694819430),(641,136904835407974),(642,128106594902118),(643,16643981367),(644,139104127590464),(649,106390158108042179981795401),(653,1080995317913337959),(654,8855486619451510816871),(656,881448370989410184924271812644),(657,314473344153958019305449037860),(665,14020088509751939129404),(667,287234733911822009344501006372),(674,10201538624),(675,1711437685778554909),(678,1044943977483362406),(679,20771540473460427820903393935518629908),(680,1121480428177195072),(685,1121505170209136742),(686,140754468872412),(688,37783101295542764218720297),(689,65289373781070560779034777),(690,15237582625815353139259),(692,1139531665762648237),(693,8053981248),(694,57731139051584),(700,14020088509751603503195),(701,7416415369282788204646),(702,4685981958111746195501),(703,38387674926352966432956457),(704,13503584177088541573166),(705,13134626772667739963428),(707,140203773485158),(708,132507191599206),(710,1062975417483550822),(712,1697925786243924028),(713,945856314463810666059197759590),(714,1144046262788374702),(715,1121526064956604518),(718,8892235962721959706782),(719,255046177048825342514161827862),(726,111225344823623436009480237),(730,16644489280),(732,37178933551661625973080100),(738,140754468438112),(742,8560320671284265689221),(754,991318),(755,2535603292889062664220725840674864),(757,13221798050),(758,76473745560068736626663542),(762,2474746160557608870936900035559460),(766,136904567357542),(767,1630311),(772,140754199847014),(773,1031424931324297318),(778,139104932274272),(779,1711436585126035516),(780,4612140932571246993428),(781,13490495650),(787,13909417055807807012958),(788,14093884498194169970750),(789,2576168112700939608848426888577074),(790,104465886994595),(791,99135754527523827993837585),(793,130854166012006),(801,15237474527328661594185),(802,17181909088),(803,16980582496),(804,9482743415871583944800),(805,103916332351533),(806,1693419987123494985),(807,13245307245356334637129),(808,138549740404801),(809,15705350341),(810,1751925545827958790),(811,1841997538375368710),(812,1837526928123854914),(813,1769972933713297474),(814,8855464068462991482920),(815,1751958535203815490),(816,14499438098204019703812),(817,14647012050793696116740),(818,212522434562944746281378621978594027842483066687766532),(819,1031433177661751398),(820,846806301352297991174099755081),(821,15089733908562725355524),(822,21103948896836493291947468701408149563),(823,14056963984600561680472),(824,262470491963644309505084358662),(825,136903694557286),(826,3547421),(827,6937151116301455970173678663688265),(829,1121524407165583400),(830,8560226109437932511365),(832,130853226463334),(833,188180789725234124029280960516),(834,14610330273066020192322),(835,15385134048311526514714),(836,1148547110884655206),(837,249107796535023791748814233035526306979913),(838,1463728159052103746),(839,15532708014096953131058),(840,3481929),(841,17047683198),(842,104465886945382),(843,761199055593799724),(844,3350811),(845,100616656674966),(846,3481959),(847,7140254967139149959708272107266117),(848,3481969),(849,130857454600294),(851,3252519),(852,95668317397088),(854,208915598770235),(855,3547433),(856,14966546529),(857,16643973223),(858,1148518520562253926),(859,3350827),(860,60452526727892438208004160),(861,2535603292888877971567018068181004),(862,3547437),(863,13208332683068834390054),(864,2535603294400404433199147340464188),(866,3416373),(867,125907840114851),(869,3547445),(870,3383611),(871,1085476374129746022),(872,1031433178601300070),(874,106389641527148872540430368),(875,3350847),(876,1121496923871846502),(880,1080995318114664551),(882,3547457),(883,77380144857966264442298513),(885,3252549),(889,3449161),(890,3514697),(891,3514711),(892,2292174757820739162940198795452420),(893,1058441031329284259),(894,3813571725788089092477206226161504502144958470),(895,104465886945443),(896,140754468831328),(897,140754468872288),(898,1121522212639285344),(899,1157556508693053598),(901,106692057435979169445494806),(903,15637995689),(905,129757741392034),(906,824254399589310608),(907,139648849444990),(908,279805582334304714428468699183),(909,125355198283876),(910,89070911914012),(912,99136086609449551411879961),(913,55314776475501594624000133),(918,3514721),(922,126035128867289459990167588),(923,3449189),(924,3121509),(927,15237690705058577702985),(929,8892235963821471334553),(933,8892402609102311964774),(935,138549337817212),(936,125907571646627),(940,1071984266945306726),(941,92919873527910),(944,309521886412797387749083021362),(945,8892154895179686641800),(946,13872514559910437724247),(947,563009331008929812),(948,1134996176808091772),(951,1148548759615160417),(952,918837139932012608),(956,14020088508101866258492),(960,2495035998406254342881839294382118),(966,842273747243442339),(967,314474553079777633937241219132),(968,8560081978854747611269),(970,8892362064611037618309),(973,4685981958111478079561),(979,94568872706092),(980,65288746564749356908576904),(981,140204443902048),(982,1044943426788049029),(985,34155954888309351930929197),(987,103367843595045949271629846),(990,111225344855152482161369129),(1004,8377088288029630497093519397167174),(1010,114852565098911132782395437),(1026,386269332112014665571836854288),(1057,139104396091436),(1066,136904566972569),(1070,106389641527147773028442129),(1081,2576145827663652890332513010057222),(1083,812122821726079750340384202820),(1088,65289410742128095838478472),(1089,12483231802),(1090,16912957501),(1123,131953610063937),(1127,1139540462862295213),(1131,14020088508100255383581),(1135,9445872512800631783544),(1167,106389051204313617468227613),(1168,106389641527145573267013661),(1173,3449141),(1176,9408699769036830245020),(1177,2576128492272046993798200480104454),(1181,3383655),(1182,2941285),(1183,17181909145),(1184,3416445),(1186,2535588436701712380475322606780464),(1187,14093884496544902397999),(1188,8892375571561427706001),(1189,1139529466135158937),(1190,15237560108917600305202),(1193,3121467),(1197,13134604257418583777347),(1198,37782916796574630708518941),(1199,139104060145821),(1203,129757741818020),(1205,3383679),(1207,1121526064956645539),(1208,69826572460057),(1210,3121521),(1214,16712007833),(1215,2031784),(1217,1490969),(1220,1044931881915932808),(1221,14966554779),(1222,14130642861308324216864),(1223,1157564200911634496),(1224,8560194582591139160200),(1225,10872717376),(1228,136345952133193),(1229,127558718398628),(1234,797230050293841964),(1235,136350314561656),(1236,16644489241),(1237,136904567234713),(1238,85838345315523856779345932),(1239,107599010140684363212816420),(1242,139654688612505),(1243,136902687924377),(1244,70126110045674207448203396),(1245,3416421),(1248,15237474524030059487254),(1253,106389051208817216625811481),(1255,14020088509750529458235),(1263,138550008356925),(1266,138548666146840),(1269,16711753897),(1270,11806776430441095626784),(1271,2535593389368157999788778764943420),(1272,72544293987523163143315619),(1273,972865490711093381),(1274,140200283398294),(1275,14093884496543493054526),(1279,11275280424),(1283,140754468700269),(1296,1157564209166270528),(1298,13577744952702006001712),(1299,111225344855152483302244369),(1300,111225344855152483302383633),(1302,208915598639163),(1307,1153060609002873052),(1308,127558718136453),(1309,9297888682611179692156),(1310,13909408048608418037820),(1311,309521886523486867637536489532),(1312,855786744947376279),(1318,1153058409174204617),(1320,106389641527147773028802592),(1322,2454463750953957205017653802631204),(1326,14966800539),(1328,108203546837467422882717769),(1329,17046683673),(1331,14020088513050473963580),(1332,1121522214451355812),(1334,100616656674968),(1336,2535603292889062655211325952065584),(1342,14020088509751603241019),(1345,139646433468477),(1347,14020088509750864994333),(1352,279805582186735269287180181572),(1355,13872496541113680330839),(1356,12214804544),(1357,66497856833785376866992273),(1358,12282282007),(1359,14093884498194169839678),(1360,103367511445551387431854150),(1363,14093884496544566927422),(1364,842268249215500451),(1367,111225344855152483302449200),(1370,12215189625),(1374,12215058553),(1375,2535603292888878138225496202870864),(1378,2150175607069896720337866078683142),(1379,13872496542763753201752),(1380,1058450378654703789),(1384,11275534457),(1387,7221300425027028199148617258532884),(1389,33615953909756450349054972688480033772165342150662),(1391,285879952189649324631225289022997450960780896705519622),(1392,108203214782563847118823462),(1394,1603343596663906349),(1395,1148548761762881719),(1396,287236244995291529240704819241),(1398,38387453524891685003911241),(1404,16912711741),(1408,19275996696640531701773554442528407620),(1410,1603340847884836905),(1412,15705145408),(1415,107598678099292685909925924),(1416,14093884496544566927454),(1420,128656552034344),(1425,94565583691817),(1429,138554170245244),(1430,15237542078024470020118),(1439,2535603292889062664220725840838716),(1440,14093884496544365551703),(1441,37783433377474536360345636),(1443,2576175539736601717350269737992240),(1447,15237474524030059462678),(1448,14020088508101597700156),(1449,12483272765),(1450,14056968488200189001778),(1454,140204713124056),(1455,292183169190877665041144479814),(1457,309521886412797393247043813426),(1461,7268809891495854506117),(1462,99438502518291394397257750),(1465,1134999469436674088),(1467,12282282143),(1473,19608344260406572436250161416688418884),(1476,14020088509750462349341),(1477,14020088509750865256508),(1478,136904567357609),(1482,55313042283376089710239792),(1484,1459221259950268425),(1485,108203214755541699262816303),(1486,1148557009375559900),(1491,106390158035981287140491293),(1492,11363865449525263351844),(1495,792726454156722215),(1498,1711436585059000380),(1506,16911933469),(1509,106389051217824415410790417),(1511,1490985),(1512,1491112),(1513,10201071657),(1514,1245225),(1515,1376408),(1520,990902432094724249),(1524,12215058496),(1526,14056991003448674394150),(1529,102816619552937),(1530,704537),(1531,1153060608600219836),(1533,13208440776058035019814),(1534,2576175539736601658794677415632945),(1536,107598678099293235598630948),(1537,16644374553),(1538,13134644792563942072356),(1543,1157562001754292288),(1545,9482747944760381505580),(1551,16643981337),(1552,7969898749689559416977),(1556,15301640217),(1560,1044930232648343685),(1563,140200014897321),(1564,9371783759591598489763),(1568,684600475647549464),(1569,7563903741933061734533),(1570,1117018613012013176),(1571,1116958684795838537),(1574,139653681873022),(1575,13134550210374361751557),(1576,11275280448),(1577,812122821726079750339444654148),(1578,1058449279075852442),(1581,1157562000948854848),(1582,14020088501504527933500),(1588,1157562001888378944),(1603,15302197348),(1606,140204444623001),(1607,16912842813),(1612,131949382205543),(1613,846786653761943454491970101270),(1617,139103926198336),(1621,6235706646178032681105),(1623,7986798656),(1626,9445872512800162021496),(1627,1153060608197492941),(1629,1144053409278304382),(1632,1139539913710534820),(1633,9335169522662313795704),(1634,12483526717),(1637,842273747243344016),(1641,140204713123993)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2472318 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x113c31d85ab15cd 0x6bc618859f00de 0x38c21380b7033e 0x20c4fa830f0622) (w 0x6c48c8177093e 0x20e45f80471136 0xc1410d805f084d 0x226c0ab801b1232)) (q (w 0x20e0418903008e 0x4ac012805f0069 0x20c20a8305067e 0x269c023818f04b6) (w 0x27ca012c83302ae 0x20e20a833f1102 0x109c2bd85ff008e 0x26644d801b1232))) (q (q (w 0x35e0af841113e5 0x90409385350ce1 0x1204490891f155e 0x1b6c39287530652) (w 0x204c05b8149165a 0x86c046805d01b6 0xc143d982d71206 0x1c12687c7115a)) (q (w 0xd34359807d008e 0xf1444d84df02ee 0x22fc42780d71332 0x23641980250132) (w 0x1c1c583051885 0x246404c834f0d12 0x75c047889b0036 0x20cc023808d035e)))) (q (q (q (w 0x226c00d8919084e 0x1a44629408d9066 0x19dc25d870d0662 0x1acc1a6822b0a52) (w 0xc3c0eb860b02e2 0x5dc213804b1332 0x35e34482508133 0x5c404c825d0455)) (q (w 0x25c2cc88bf00de 0x76c38780d703ae 0x30dc18784270096 0x36e44d801b1232) (w 0x294071c5d90599 0x36c20a837701d2 0x25c4d3888301ae 0x76c0eb830f0e1e))) (q (q (w 0x12c61b884f0602 0x226c00d8919084e 0x2464180830e812f 0x25a06bc89b0036) (w 0x2360128833011a 0x27c204bc2f31969 0x107422f861d079a 0x179a06dc599012e)) (q (w 0x57c06d40e98c0e 0x3d402a810e81b7 0x1d7c05786bd0412 0x36c0ac8cc30b5a) (w 0x139c0748917012e 0xb240b9824d117e 0x1764038889b1106 0x15642789030a7e))))) (q (q (q (q (w 0x1694194847908e5 0x24ac0ce86a10dbe 0xdda06dc6c30d92 0x117c06d827d014a) (w 0x5cc12680971986 0x9b42ec80130592 0x213c481853f1106 0x25434d80b705f6)) (q (w 0x1414266834b0122 0x18c42c3863500aa 0x3114340856f0dfe 0x24640d48177084e) (w 0x204a04ac89b0036 0x1aec05280fb021a 0xbd43038767055a 0x2440478095122e))) (q (q (w 0x18d402a850503ba 0x1a042b786310b0e 0x1c41648173049a 0x9b42ec84270096) (w 0x3114481853f1106 0x1bfc17d81a9109e 0x15644d801b1232 0x22fa04ac7b30821)) (q (w 0x25604a8097882a 0x254072813b0651 0x38c39e80a50dca 0x1bfc17d80551802) (w 0x220c1648173049a 0x6c48c84270096 0x240c29f889b0bb2 0x22fa02ac84f188a)))) (q (q (q (w 0x57c2ff87b30106 0xca41d288be81b7 0x1a5404882fb0a0a 0x4ec0af80db035e) (w 0x109c02582c9049a 0x24644d801b1232 0x5240a081e30d05 0xca424b82050412)) (q (w 0x1d5437286bd1376 0x93427385ad0ebe 0x1f1c04b853f0592 0x6c48c842700fa) (w 0x104434a82fb1136 0x7c04880e5012a 0x240c02a89a7001a 0x220c0468173188a))) (q (q (w 0x109c0258025109e 0x20cc44d801b1232 0x22fc512867c801b 0x176439b85370eae) (w 0x17fc26a8ae50a7e 0x67c0d781c91206 0x3418780d7188a 0x5dc126808d02e6)) (q (w 0x20cc44d801b1232 0x19f2006c025109e 0x26641f9401f87a6 0x1d1c37b834d0d66) (w 0x1744c540558d7e 0x57c31d81fd013a 0xc44488864907aa 0x1e54481405d9232)))))) (q (q (q (q (q (w 0xbc45f805d00aa 0x6bc02382670bfe 0x2dc062819f0352 0x2fcc18780d7084e) (w 0x6c48c817713ea 0x77a017c9111136 0x109c0258267188a 0x142c44d801b1232)) (q (w 0xf54208806880ab 0x109a02ec42704ce 0x226c00d89191292 0x2464324805c80d3) (w 0x176488889b0036 0x2361a6839106f1 0x1124498864111bd 0x14bc2a48917173a))) (q (q (w 0xa2414280b7011a 0x244402a8903109e 0x94006805d1332 0x226c00d891902ee) (w 0x7940b4408d9066 0x14e404f86590cd6 0xde4627827d0a96 0x12540c1826d0bb2)) (q (w 0x1d2436584d9069a 0x1d1c37b87411376 0x1d1c37b8aa10d7e 0xd34046819f0d7e) (w 0xb243e388ad1332 0x1acc427889b1106 0xbc0bb80551206 0x94006805d1222)))) (q (q (q (w 0x7c4dc402f9066 0x145c1ef859d006a 0x7c0388426803f 0x14428b8069035a) (w 0x17fc02a802f117e 0x34488801b1232 0x9601288331136 0x940d784ff00d1)) (q (w 0x36419800d1222 0x2daa012c7390d59 0x307c3f8402f8046 0x2fb417f400d801a) (w 0x104420f844280ab 0x1234429405d82b6 0x213a034c84f0036 0x15c4562408d870a))) (q (q (w 0xf141a6871906c6 0x25f4427409189be 0xe041478838812b 0x1a7a04bc0b10f4e) (w 0xfac2158845158a 0xcc41998013012e 0x67439b872d00fe 0x5cc2bb8571047e)) (q (w 0x6543be87830f0e 0x299c5a18b3f0382 0xf1424a883f0f4a 0x2d7a04bc5d50a76) (w 0xd3438c8255158a 0x10ac422894507f6 0xf1441f87a507d6 0x25741fd8844813f))))) (q (q (q (q (w 0x35e41e80af0ff2 0x2c041988333013d 0x125442283fb069a 0x35c2ea853b078a) (w 0x277c04b85c10c06 0x17cc41e83c50a76 0x24fc1d88c130c7e 0x2104424849b10a6)) (q (w 0x145428c850f109a 0x213c046809509a6 0x206414d883c811b 0x119a046c7d7011a) (w 0xa9c40c40958272 0x1a6046883d00d2 0x2fea046c4f70965 0x25e0d1835b127a))) (q (q (w 0xfaa04fc4130a01 0x22c21340d78c36 0x1740ad8a5d01ca 0xf5c2e282f3015e) (w 0x69202ec411081e 0x36e25f84c3044e 0x3a60cf8ae1035d 0x1a641e829f00d1)) (q (w 0x95a086c6ad15bd 0x16e451f4087810e 0x168c04385a0821f 0x4e60508a36810f) (w 0x19e432a80c11935 0xd9404081c3004e 0x9e1e285a10442 0x30631e81330edd)))) (q (q (q (w 0x16ca099c14f0619 0x5062cc89a50a2e 0x129a0a7c4371395 0x3443441578306) (w 0x68e1c68b0882d3 0x6962b6853f02ad 0x70e44f84891739 0x112444c80a10519)) (q (w 0x77e55784108393 0x8fc0ef87a90191 0x227c5308bf483bf 0x4a444d83530a06) (w 0xbc3d681df0fba 0x22542b680190166 0x15d41f741df868e 0x4a407481af1136))) (q (q (w 0x16d2074c013090a 0x224435f8385035e 0x1d5c0ef819f01d2 0x69439987371276) (w 0xd1c44a856d0a7e 0x60c29b40e98662 0x105c05a88950bb2 0x6ac42b82951136)) (q (w 0x17d20efc19f0352 0x17640c1860d04da 0xe1444a889f10de 0x105c05a8b5d00f2) (w 0x40a03cc0130c1e 0x22540d289bb0eda 0x30e2081c8910026 0x26444f405d80ba))))))) (q (q (q (q (q (q (w 0xafa04cc18b0f36 0xe2c177820b01e2 0x56c208805d07d2 0xd0c0c586d10132) (w 0x226c14a88570206 0xcc403481df00f2 0xd541a78891015e 0x6a404c805c80f3)) (q (w 0x82c44d829510ae 0x22540c5896f0b1a 0x224403c852f0a7e 0x29b4242405d80d2) (w 0x1a4074899300ba 0x22542ec8ae880bb 0x105c49f80b50766 0x207c5eb82a31136))) (q (q (w 0x176034833100ba 0x25c425a83bf07d5 0x226c1a9889f14da 0x1f745eb84850252) (w 0x1edc0d78a9c80f3 0x168204cc19d0016 0x1a0444a856f0a7e 0xfcc1a686d1035e)) (q (w 0x227c2138cab016e 0x1dcc0ce86a10132 0x207c42b85f10ed6 0x174c27882a3052a) (w 0x104420b83c51136 0x252c448834f07f2 0x72402e8079015e 0x11241aa80690026)))) (q (q (q (w 0x26a455e87f080bb 0x300c56887f080f3 0x27c2be88948133 0x303c4458b23016a) (w 0x1a420b893f1442 0x100c40f40e98c1e 0x17444d80e91116 0x222c4f5881e81d3)) (q (w 0x40c00680788207 0x3a602e80e917aa 0x289a081c4e502ad 0x5dc4144157849e) (w 0x4a20efc85f0393 0xddc40f41e3815e 0xa943ee82a302b6 0x308421341e583c6))) (q (q (w 0xa8c40f8129082a 0x17bc1348a9903c6 0xcc4081848883fb 0x1db44dd812917c2) (w 0x215a102c52f0892 0x135c20a80510972 0x17c409482951132 0xa8c40f8205152e)) (q (w 0x7f430e85d30026 0x11240f1889107fa 0x78c284889483c7 0x7940fe84490c3a) (w 0x1a402e80e91116 0x1b2c4dd8ad680bb 0x2a074c7770eda 0x14c070400b8802))))) (q (q (q (q (w 0x1b9c1ec405381be 0x5560aa815c83c7 0x9c43a684550cb5 0x12fc11389330b02) (w 0xae24a802b08a6 0x123a0aec2290449 0x7960ce894d084a 0x7f6195868d066d)) (q (w 0x1a2102c2370509 0x14bc29f820b8746 0x896188847e8437 0x2aba09bc13708cd) (w 0x2e6c37e42278a76 0x8a62f4834d03ea 0x14a115c70b0da9 0x19c211bc3f3016e))) (q (q (w 0x17fc1ba4125824a 0x946278806c849f 0x95e2ee85bb0f01 0x150c23a89750c2d) (w 0x6460c8806884bb 0x1a2133c4950c55 0x634034427188fe 0x241c00d8894831b)) (q (w 0x245400d819a851b 0xd945cc835e855b 0xafe31385f0856b 0x8862d482210b41) (w 0x20d2163c2a51231 0x1c92164c9050a1e 0x10dc0a4847d0c86 0xf1429d895c859b)))) (q (q (q (w 0xbce1fa870285df 0xbd632381290fe1 0x13c42e980130d15 0xc1616987dc8603) (w 0x137422b860d08e1 0xcae29f87bc861b 0x1fc418283dd0fe9 0xa6c3ea433781f2)) (q (w 0x30219bc7dd066e 0x30615e82bb032e 0xafa192c32500d1 0xcfe2ed857509ba) (w 0x77a1a1c17710bd 0x207a0efc2a3052a 0x102a1a5c85702ee 0x1a21aec3fd03be))) (q (q (w 0x7b403442118422 0x204210846283db 0x168432d86710e9a 0x69c0fb81708103) (w 0x28c38883f2834f 0x28e13a80eb014e 0x12343f78cd31225 0xaa053c5ef055a)) (q (w 0x1a743928299025e 0x1c24386819d1282 0x20441f98437059a 0x38409d8005016e) (w 0x109c03e804b01ca 0x22ac1478867186e 0xd342698c99082e 0x22f449f83b107f6)))))) (q (q (q (q (q (w 0xe1448080a711d6 0x1fbc4db897d0a1e 0x22642f782ad091a 0x12a430c80688057) (w 0x2ddc18780d51106 0x231c05281a90d36 0xd840578811086e 0xec428789010056)) (q (w 0x12343f7893f12fa 0x29c44c85ef055a 0x29e14f88988057 0xbe2075c02b1222) (w 0xbac03441f78406 0x98e131806884eb 0x1a2130c26100d1 0x63c03441898312))) (q (q (w 0xa661768068831f 0x1a2156c55300d1 0x159c03442138426 0x1960328068859b) (w 0x7fa10ac21500d1 0x80c0fd41ff8406 0xbae178806883f7 0x1a20f7c1ef00d1)) (q (w 0x155c034406380c6 0xbc62ac806885db 0x1a20f8c1f100d1 0x7ac03441f383e6) (w 0x17e02f806883d7 0x1a2030c06100d1 0x2a6c03442f99996 0xd86564806886bf)))) (q (q (q (w 0x1a21b2c78d00d1 0x80c591436d8ee2 0xdd6248806886e3 0x1a21bccc3100d1) (w 0x1b1c03442198432 0x24e04980688723 0x277a1d1c203191d 0x112c03443a58406)) (q (w 0xf464678068879b 0x1a21b3c36700d1 0x80c089416182c2 0xf4e62a80688227) (w 0x1a2088c11100d1 0xf2c03443b98772 0xf5655480688797 0x1a21eec4ad00d1))) (q (q (w 0x1bec03440438086 0xfa6254806887bf 0x1a219dc33b00d1 0x68403441998332) (w 0xfbe2f680688343 0x5ea1e4c3c900d1 0xe0c034417b8406 0x3ce07980688707)) (q (w 0x1a219cc33900d1 0x15a403440d981b2 0x48e091806887e7 0x17212dc25b00d1) (w 0x80c00f405d8406 0x80e3c88068803f 0x22034c22500d1 0x8bc108422581e6))))) (q (q (q (q (w 0xec4322422f846a 0x13dc1dc8652846b 0xbc41c543f58066 0x10761e488948817) (w 0x20c2212c1f10a59 0x32341a9444381d6 0x166414d819a8897 0x6c1ed883688a7)) (q (w 0x114c22585990336 0x6c1ce43db8bde 0x66c22583db0bde 0x634192439d8b32) (w 0xf6e14d87fe864b 0x129429084e71045 0x114e1298ac48897 0x205c246897d0fa5))) (q (q (w 0x143c2f787ff0036 0x6c11a881688ab 0x1c7211ac7ff0bde 0x181c05887fd07aa) (w 0x72c0ea8a710256 0x1fea0e5c23f0706 0x2c40048381051e 0x1a7a0eac42b07d6)) (q (w 0x20043ce88090122 0x1e1c12a819d0e5a 0x75430b89450efa 0x175426a84950396) (w 0x4c1e288150a76 0x200c19983310f66 0x6240c7871c8123 0x5840f7871c8397)))) (q (q (q (w 0x324140841882c3 0x2c4023802f01c2 0x15bc08b81d502c2 0x16841108805047e) (w 0x2ed462e8aaf1452 0x1e0c3ab85790c2e 0xc8c25187fd0e6e 0x2be43d981cb0122)) (q (w 0x105c49f84d5092a 0x205429d85d512fa 0x205c24687d319a6 0x200c1e28455101a) (w 0x17bc3ff801b13d6 0xe1411a839d1022 0x6c40b848d0fa6 0x1fda017c5ef0ffe))) (q (q (w 0x1ffa017c02f07b6 0xbe0178813053e 0x1b2048c0d90011 0xb3404840c989d6) (w 0x862070c44d064a 0xb544e7411783e2 0x72e27a8aae82c3 0x24fa0eacbf71975)) (q (w 0x75431041ef9442 0x7c61fd887683ab 0x72e12485430395 0x5c210cc9b501c9) (w 0x8620f5c1b103d6 0x153a10cc0470162 0x8d626a853b0bae 0xd9435482190e2d)))))))) (q (q (q (q (q (q (q (w 0xe8441b886d17e6 0x29f43038b548433 0x9dc10c88870493 0x175c00982350306) (w 0x110c29d889f1506 0x241c1c28495073a 0x8661d088370e0a 0x92624a853b0491)) (q (w 0x39406f804b0e29 0x9e412442558d52 0xe7422185d70026 0x2fcc44386071686) (w 0xe1410c80a504aa 0x1034382889f120e 0xe742218a630fea 0x2a0c1d0883710da))) (q (q (w 0x107c01742199236 0x86610c86928493 0xa74006898f0c89 0xe8443687f5054a) (w 0x185434942778432 0x53210cc21904ee 0x32dc62642778a1e 0x64c1a38cc11976)) (q (w 0x9a40ea80490e2e 0xe8441b886d0bde 0x20dc13b89190432 0x26d43fa40498742) (w 0x40eac5f914c6 0x12448383cf001a 0x183c1d0886d1186 0x420186928003)))) (q (q (q (w 0x1fd2024c3a1106e 0x441b89eb058e 0x752000c3a10092 0xf3c006839d08d6) (w 0x410c83a110da 0xb8c02e802e8003 0x756049802e8093 0x8ba024c2d70091)) (q (w 0x6841f581550046 0x9c400480b300c6 0x55620f809304ea 0x6861e781ef1231) (w 0xfac0f7c0af005d 0x300210cc42b086e 0x1bcc39b86a1004e 0x1df43c18785033a))) (q (q (w 0xcd410c8617128a 0xfec1a68b010662 0x1ac4788027878a 0x241c1de8a8306a2) (w 0x134c2878c691236 0x6841c284171186 0x1fd44f5897d127e 0xa3c1488293106e)) (q (w 0xf3c48c839d122a 0x63e780130002 0x24fc307839d08d5 0x6c62d893e80d7) (w 0x55457c41a18bde 0x1d42124155910a 0xd9c0c681eb0676 0x6c1ce80fd1326))))) (q (q (q (q (w 0x220f5c0010bde 0xcec06c8967031a 0x2f3c2fe81eb045f 0x17bc00d860f00b2) (w 0x2e3440f41eb8002 0x42f7801b03d6 0x574093808683d7 0x13545888aa715ca)) (q (w 0x207c1c28575092a 0x17bc00d80130f5e 0x3b40908308810f 0x10a43698a9f128e) (w 0xcbc331842b08ba 0xcd405280a907d6 0x222c13e88910666 0x5d404f85cb0662))) (q (q (w 0xa441ad8521135e 0x1a84043817f09d2 0x24ec4b586cb0e6e 0x1df43c487830f0a) (w 0x7ac44a853b05fe 0x1804307802f15f2 0x175c00987af1112 0x48600085ef0036)) (q (w 0x1a8404384e908b5 0x1e1449d896b0e6e 0x14ec17f877d0f06 0x8ec03a40878c02) (w 0xdd41ef84250b2e 0x2440f80590676 0xa3407e8653171a 0x2b41f58331010e)))) (q (q (q (w 0x48420f80af02b6 0x6c1ce806b0342 0x105c30780010bde 0x222c27e861480b3) (w 0x227440f83850806 0x16400085ef0036 0x99a035c39d0886 0x1764009860d04da)) (q (w 0x111427c407588ae 0xfbc14c8449015b 0xecc2bf807510de 0x4c44e893f1122) (w 0x6c02c806b0bb2 0x6c2a880010bde 0x1d602c80010bde 0x2b2090c09f1115))) (q (q (w 0x7a2056c3ef0532 0x4820adc44905d6 0x42f7801b00ea 0x227405a828c80eb) (w 0x48600085ef0036 0x1d620b805900ea 0x48620b80590241 0xfec28981010901)) (q (w 0x1cb4448820908ae 0xbc3af875d0d7a 0xdc4024853f0656 0xf14277817f00ba) (w 0x1262f7801b0ad6 0x12042e580ff04f9 0x26ec396844b0a26 0x1d7c3aa875d0d96)))))) (q (q (q (q (q (w 0x115c1e285d906aa 0x2634183405d87f6 0xfbc56d886f027a 0x22242158435085e) (w 0x6c2b582210f5e 0xc34341018bde 0x27dc1f880a9024a 0xcd42e585c704fa)) (q (w 0x116c22581750666 0x6744b586cb1376 0x144c39287310e4e 0x168412985730202) (w 0x32c02e85a90442 0x17641aa8013037e 0x1ebc44484ef02fe 0x17bc00d856b078a))) (q (q (w 0xada001c3fb08ae 0x19ac0e280fb02ce 0xc7c01d81470112 0x18341e2865910e6) (w 0x1a1a01dc0ab0152 0xb3c5a0803b01da 0x25ac36586af060e 0x1cc4393872b0d9a)) (q (w 0x115c00985130e4a 0xec167405d8c1a 0x1b2c35783071682 0x1cc439586cd12d6) (w 0x10bc30680130e4a 0x21cc1be403b80ba 0x120407f813d059e 0x174217803b1796)))) (q (q (q (w 0x176400185310a7a 0x1ebc44484ef02fe 0x17bc00d856b078a 0x331430683fb08ae) (w 0x6c44880ad10de 0xa4401780130bde 0x24fc1d9804902b6 0x1d4009806b0002)) (q (w 0x17bc00d889d0242 0x187a001c0590002 0x1254367403b89b6 0x16611e84d08093) (w 0x81202ec3fd0cd9 0x19ba035c0350362 0x1d62e7820d09e2 0x20cc044c39d0885))) (q (q (w 0x2ae00d889a8153 0x110c41a8c051059 0xe0c0c78210815b 0x3ee0e5889881db) (w 0x3fe12383711131 0x3ee44580fb1139 0x362080c39d0a0d 0x13d4445412185da)) (q (w 0x9b434741259132 0x3920a3c0130c0e 0xba026c04d02be 0x106c0264115822a) (w 0x56e0f185b0809b 0x80a033c3d700cd 0xe0a0aec26309fe 0x6240d4838116ee))))) (q (q (q (q (w 0x139c39a875482bf 0x59e16f853f0b5a 0x1c8a008c0110df1 0x6f4023837904b6) (w 0xba0bac50f0322 0xa744f241a184ea 0x71614d8b72837b 0x3c43a7806301da)) (q (w 0x24c16281f307a6 0xb6401782db05ae 0xd7c17c41cb910a 0xbc0498a3b076e) (w 0x2741cf8b2a83c7 0x12c1af815904c2 0x2760498a3b00c2 0xd403181ed01d9))) (q (q (w 0x7a604980f10e9e 0x2740f483b50221 0x6f451d81cb038a 0xb5c16288850126) (w 0x24e16c802f05b6 0x24c16b83cd0715 0x257a04ec2d9005e 0xb5c162809d05e2)) (q (w 0x24e04982d9005e 0x294204ec44507e5 0xd4c3f8411187f6 0xa7c00d8001053a) (w 0x431f893f037b 0x71614e85ef0446 0x17bc11183530001 0x1eac00041cb853a)))) (q (q (q (w 0xa742f7822303d3 0xa6c22141eb8396 0xb244be4203873a 0x3d4045806a848f) (w 0x6ec002856301ca 0xfd41ef84250b1e 0x3f40048653031a 0x14bc21582190776)) (q (w 0x181c2eb8613145a 0x2e3405785ef1106 0x4ec0884005882e 0xdc19880e50432) (w 0xf141fd842110ee 0x26ac2fe88231052 0x2e3410181eb0536 0x1bcc39681cb082e))) (q (q (w 0x2bc00287830f0e 0xa7411180010126 0x162f781eb0396 0x1b640af81750e9d) (w 0xa3c002886b0ca2 0x71414e82230002 0x91a002c5ef0396 0x7140e5849f0536)) (q (w 0x25f41cb88228117 0x9340e589ab10aa 0xa6c3c286a10a86 0x175c10181eb041a) (w 0x142f788830116 0x105c5c68bd0800b 0x105c034408b8396 0xf142a188c080d3))))))) (q (q (q (q (q (q (w 0x20d2057c5a70b46 0x16f42e3829b0fca 0x1d5449d89410982 0x10642b780af0ea6) (w 0x4c2fc85fd039a 0x67c4d583110126 0x9344fa80c5061e 0x7ac002808b00d2)) (q (w 0x88c00081c50396 0x105c101829d0bde 0x160e588550396 0x30400481f706f1) (w 0x143c36c84270dfe 0x92a034c311073a 0x1c18780730372 0x8ec18182c2800f))) (q (q (w 0xc4435a8035045a 0x1c4fa80c5061e 0x5bc520400780d2 0xc3c4fa80070012) (w 0xae441a40078622 0x2bc3aa89410536 0x23c1094069849a 0x1b8428d8069022e)) (q (w 0x314035876f0ade 0x26ac017839d050e 0x40f5800705ee 0x6c40b581c5000a) (w 0x72c0d481b3039a 0x80c14e85ef0446 0x20d42eb831c80d7 0x105c02983c90536)))) (q (q (q (w 0x80c03582fb0502 0x220c4d5802f0292 0x72c0f58005000e 0xa741118001038a) (w 0x8b40b581a90bde 0x105c42a80090bfa 0x2b141c440538396 0x1f2c45788c111de)) (q (w 0xe340ce89410572 0x15c41c586db0dba 0x1a429683290aee 0x5c40c684b1049a) (w 0xbc0a480930026 0xbec4be84d30bfa 0xa2405b8b770e0e 0x14c142820500fa))) (q (q (w 0x105c42a8009127e 0x72c4d58001000e 0x1414e85ef0446 0x1ae0e281eb0406) (w 0x181c54389530561 0x784328826d0bae 0x14c14282fb00d6 0x220c42a802f0126)) (q (w 0x7ac0028001000e 0xa742f78223038a 0x44447740078396 0x250439682b91182) (w 0xbec19486dd0dc6 0x15bc00b812b0832 0xb74126806912ce 0x2c4215844d01c2))))) (q (q (q (q (w 0x134c00380fd068e 0x105c42a893f12fa 0x88c00080931356 0x7140e5829d0bde) (w 0x1401781490406 0x72c42a8bd103d6 0x1e2aa852c800b 0x298200bc29f10ad)) (q (w 0xaa029c5db0c9e 0x3ac279402b873a 0xe3d5800280d3 0xeaa021c05f0085) (w 0x14fc081405f8a16 0x1f6165832280d7 0x89a022c0450105 0x1744064408389ce))) (q (q (w 0x23e2ea817c8117 0x3a2057c5df08c9 0x2e405140b78bb2 0x1762ef805c8147) (w 0x12aa060c3a302a9 0x173c36040c98b9e 0x3a62e8823081c3 0x792063c5d9018d)) (q (w 0x135415740f58bd2 0x45e2f1830c8207 0x110209dc5db057d 0x18fc000406780ce) (w 0x57e320800082ab 0x20b5c3110001 0x30c000416f8c62 0x5d62c280008187)))) (q (q (q (w 0x20bec58b0001 0xc5c000418d8632 0x6ce18a80008363 0x20dcc3130001) (w 0x161c00041bb8b1e 0x72e1d88000838b 0x20e6c6390001 0x18dc00041e18c76)) (q (w 0x631e800083cb 0x122a0f5c6250b29 0x189423541f78c4a 0x81631284868407) (w 0xba078c0f1005d 0x41c01741098212 0x84e223802e820f 0xba032c065005d))) (q (q (w 0x56401742238892 0x2ce059802e82b3 0xba031c063005d 0x54c017406180c2) (w 0xbe175802e82a7 0x192a113c0f70899 0xffc1b440f781ee 0x20611080808463)) (q (w 0x21ba013c0cb004d 0x9bc5d440cb82d6 0xcc419a84a107d6 0x25604a81e48477) (w 0x624123c18f1325 0x92e0ac80348313 0x81c4c981b10c59 0x17fc1b9836f018a)))))) (q (q (q (q (q (w 0x2f5a103c0e501be 0x10fc52642539356 0x104c4cd804107d6 0x104c127850d067a) (w 0x89a127c50d067a 0x266c02083eb0752 0xcf4286824f06f6 0x2f5a130c413016a)) (q (w 0x9a60df8267875a 0x8c201dca210075 0x1d1c37a8085019e 0x28c33086a501b6) (w 0xec017829910de 0x1ebc0c1818502f2 0x4c24a84d51112 0xd3420483c50526))) (q (q (w 0x66c32389711122 0xeb44f5888b0fba 0x21ba051c269103e 0xec10d802f059e) (w 0x2145728c0101a2 0x176436186ef0e66 0x22444f5888b078a 0x66c32389711442)) (q (w 0x9a440f83ad0fba 0x113c016403b8146 0x12fc0cf856f03ca 0xec0ce893b0d7e) (w 0x10245108891069a 0x27ac445864712e2 0x12540cd84d51306 0x207c1d687dd0026)))) (q (q (q (w 0x143c016c89504d2 0x99c51085f70a06 0x53428182668077 0xefc05a802c8147) (w 0x146414b402d8146 0xb4134881f0336 0xb60a680a30076 0x67409f87250da9)) (q (w 0xccc1148ac50ce2 0x1754041807f0af2 0xee26f84950a76 0x2d7a03fc41717d1) (w 0x2d445628671085a 0x2b145b640a385a2 0x1ac400040b5856a 0x1684162856f057a))) (q (q (w 0x5ac05a854116a2 0x7d401d80a310de 0x1d1c3c3875d0e76 0x105c3ee83f91112) (w 0x32bc1e2802d113a 0x222c3cd834d09be 0xefc448819b0826 0x1ebc32b86ed00fe)) (q (w 0x1164115403b8462 0x66444a40a3827e 0xcc440f852f0a76 0x7c439082410442) (w 0x14bc0cc40b58ea6 0x7f2068c2410442 0x1cb455081f5025e 0x1d4c3ae819d1276))))) (q (q (q (q (w 0x3c066881f01a2 0x7c404287210662 0x227420b87dd07f2 0x32bc1df83c5005a) (w 0x222c1a6819b09be 0x33644a88910826 0x1d5c262821d0b4d 0x15dc37786f31276)) (q (w 0x34421880cc81a3 0xf14016889d0aee 0x66c26f8caf077e 0x2244209888b069a) (w 0x4fe0b58000819b 0x2d4423d8b53089e 0x1ca437889410866 0x8340f3414d8de6))) (q (q (w 0x74415985bf04e6 0x4fc4378b530c0e 0x61c077830b089e 0x52c34c86b70dae) (w 0x53433886590072 0x9fc3cd88890f5e 0x33405c80bb00fe 0x2a8437889410d9a)) (q (w 0x1bbc49d81f5033a 0x137c6578891069a 0xfe43798729029e 0x105c3ee802d113a) (w 0xefc209888b078a 0xc7c14540398336 0x13142d3849d0a82 0xe42b784bf0b42)))) (q (q (q (w 0x24ec3ab8aa103ea 0x1ebc37786f3033a 0xb444e83f91112 0x137c65783bf078a) (w 0x104c445834d0336 0x224405d807f04fe 0xe606684170fba 0xea03fc0bb0145)) (q (w 0xd3403f84df0926 0x224420b87dd195e 0xfe41df84131116 0x2704377403b8336) (w 0x104c44588910076 0xe4210403b87f2 0x1f7444883f9019e 0x104c44583c5082e))) (q (q (w 0x2d201cc19b077e 0xe401d80d1169e 0xfe465784df069a 0x227420b87dd1122) (w 0x104c44583c5005a 0x133a01cc19b077e 0x6bc34a820302de 0x260c01dc39d0c12)) (q (w 0x28e20b8bd280ff 0xd3c051807f103d 0x104c01684170fba 0x78201cc039077e) (w 0x1ac415e407f8d62 0xfa406a8a6c8147 0x2d634d86ff026a 0x2e5402a823f175d))))))))) (q (q (q (q (q (q (q (q (w 0x543ee814318d2 0x22740cd80b10166 0x10401c85f9005a 0x5405a8992802b) (w 0x66c05282350306 0x56445802d113a 0x181c227813f10dd 0x10ac137876116be)) (q (w 0x15bc2b883eb023e 0x27bc1988333066a 0xf141fd8b0106c6 0x22441a6878f18d2) (w 0x4c44487af002a 0x14ec24a84d50bae 0x222c0cd802d113a 0x4fa00ac0390bf2))) (q (q (w 0xd8415e851b0d62 0xe8c1018bf302d6 0x5416280c1110a 0xe42fc802d073a) (w 0x2c2407883d2802b 0xfac0218213006a 0xd341fd8b010662 0x18c0c783dd1122)) (q (w 0x13542eb80390166 0xb444e853b092a 0x264a021c19b078a 0x22141d1804301e6) (w 0xb416280c1178a 0x1212021c88b0072 0x22443008c69004e 0xe43d7804316c6)))) (q (q (q (w 0x125426a85d70026 0x66c016889d0a76 0x5442b826b1116 0x9c49f8484804f) (w 0x14742fd4015802a 0x127c01c839d002a 0x41c0a28206802b 0x10ac21b8bd7014a)) (q (w 0x8b430b82350586 0x8cc1428c69058a 0x2f3c0b585fb0bf2 0x5401c86ad10de) (w 0x2c1439b878302fe 0xb444e853b103e 0x15d408640278336 0x1d5c0138601012e))) (q (q (w 0x1ccc39b896b0f06 0x4c3d7881f160a 0xb444e853b09aa 0x5600a89eb0336) (w 0x9e303826d16c5 0x5ac09f81970575 0xf601e80848087 0xfaa02ac22f07d5)) (q (w 0xf22042c1ef0492 0x13842b080550082 0x225401c8b8d103e 0xb444e819b002a) (w 0x1561c783930662 0x25e02080150839 0x5444a80391719 0x2e61dc8b088163))))) (q (q (q (q (w 0x224205dc16b0399 0x7544c940cd83e2 0x222a068c0b3019f 0x2c45eb40ef849e) (w 0x10dc1e1825c820f 0x138408381ef0006 0x25c1d180b1103e 0x25e016889d0336)) (q (w 0x66c1e083c301dd 0x972077c015112a 0xb444e819b09c2 0xc5e9410d81de) (w 0x2c440f810d0866 0x2cfa058c02d113a 0x1094437856f0c0e 0x24584833b03aa))) (q (q (w 0x10ac21c83eb068e 0x5444a85d70072 0xb444e8541071a 0x138405880ef012e) (w 0x185a04bc19b103e 0x150404b839b0f0a 0x3bc02a802d113a 0x1e1c30b40978336)) (q (w 0xe64016889d0a82 0x2242086c19b012e 0x207c0cd87dd007a 0x5444a824f1116) (w 0x3bc08686f50006 0x94c066888a807b 0xf430b87830de6 0x5444a80970732)))) (q (q (q (w 0xb444e819b0a82 0x64405c403d80aa 0x2254058803d0a1e 0x89201ec38d002a) (w 0xe8c58480558242 0xe3401e82c5110a 0xf600a8895005a 0x2c24329821307d5)) (q (w 0x5444a803900aa 0xe8c4428bc5058a 0x22141d180d1005a 0x225202ac02d178a) (w 0xae204bc01504c2 0x17e400183e712ea 0x207c07f82a10fba 0x12ec534852f0676))) (q (q (w 0xb444e8039073a 0x25c4458015112a 0x2c602083e50336 0x1041f28a6917ad) (w 0x2c40f78015112a 0x3ec09082368163 0x1bbc379819d0eae 0x27bc08f86eb056a)) (q (w 0x22441e2834d07f6 0x138400189ab1116 0x66c1ce8889103e 0x22742eb80130072) (w 0xf400a8895005a 0x2e3428f80b100aa 0x41c00a88950072 0x543298894807b)))))) (q (q (q (q (q (w 0x15841c8809080ab 0x134c28783c5103e 0xea404b84b31116 0x10ac584843d0426) (w 0x22740cd805507d6 0x5444a8039005a 0x207a00ac03d0162 0x19cc5e8403d8ce6)) (q (w 0x8441b582ba80ab 0x740598023022a 0x3cc0f9861b0692 0xb145e288850746) (w 0x27a048c387005a 0x116c01e4097802a 0x5401c87830e6e 0x66c016889d0a76))) (q (q (w 0x6e40b581b68163 0x15b405887788173 0x22740cd80971116 0x24444a8331005a) (w 0x140c40f40b187c2 0xd3c2b684c708b6 0x227429d80151116 0x92a066c19b005a)) (q (w 0x394001812b086e 0xa4442b81b517ae 0x131c2688503103e 0x5401c802d113a) (w 0x1cdc0d240d1869e 0xbfc11f8783042a 0x7142958527168e 0x8c00c80d10ade)))) (q (q (q (w 0xd2400e856d0042 0x10ac04880971116 0x66c44a853b0162 0xcc4016889d0bae) (w 0x4b200cc015070e 0x241a7858d0a9a 0x7600a84f70b2e 0x13dc00e85270d45)) (q (w 0x641a3833d002a 0x116a00ec6530033 0xe4339881f004a 0xb444e853b002a) (w 0x222c44a856d0336 0x5ac10b89928043 0x1543398bd7010e 0xe4016889d0336))) (q (q (w 0x2254010886f002a 0x22141d180ce8047 0xcc4011802d178a 0xd14584401d803a) (w 0x640e38019003a 0x3cc05980088033 0xb145e288850746 0x4c407680b8803b)) (q (w 0x2416082bb00c6 0x76016801c8047 0x144c0e2802309a1 0x207c0bf808f0e5a) (w 0x18c098889501da 0xaec448834f0242 0x24584836d0582 0xfac079842b0426))))) (q (q (q (q (w 0x2f1444283a3003a 0x22740cd82c50182 0x6400a8039005a 0x5aa00ec0971116) (w 0x14ec4a2805517fa 0x3b444a82bb074e 0x542eb812103e6 0xb444e842b003a)) (q (w 0x9241fd819b078a 0x2c2404b888b1122 0xfac08480f10426 0x962011c0190072) (w 0x3ec289881f038a 0x1e143c386a10e5a 0x66c1ce85430c2e 0x10ac00e888b002a))) (q (q (w 0x92404b834f1122 0x84c584802d113a 0x9600c803907d6 0x2c240d0802307a5) (w 0x6401c83eb0426 0xccc0664023804a 0x1bcc39b86a10102 0x2ff422c84510ade)) (q (w 0x2afc59f87830f0a 0x15b43038a2d128a 0x8c44a886f0a76 0x2c2428f80250242) (w 0x92410983c507f6 0x175c0cd88890f5e 0x25c445802d113a 0x22441f5842b003a)))) (q (q (q (w 0x2b12011c0190072 0x217423d817f161e 0x1a84396881f0442 0x1e143c383850e6e) (w 0x50c30b87dd0f06 0x23444a853b0ada 0xf141fd838d0752 0x66c44487af044e)) (q (w 0x54016889d0bae 0x10ac00e80971116 0x6401c889107d6 0x1560018bd4804b) (w 0x9401c8015007a 0x15440f40238046 0xd3c01180090ab6 0x114a031c097002a))) (q (q (w 0x251455f83330486 0x147c29d86070042 0x754584889510de 0x9412e8213064a) (w 0x49403183c507f6 0x8c004855b103e 0xfac2158891069e 0x66c1ce88890f5e)) (q (w 0xb444e85d70072 0x25c4458019002a 0x5fc01e4021803a 0x29400e8039018e) (w 0x66c016889d0a76 0x10401988950ada 0x222c00c80150042 0x54339401d812e))))))) (q (q (q (q (q (q (w 0x8645eb40158072 0x7400a881f00aa 0xb444e80390032 0x224200cc0dd002b) (w 0x7600a889b152e 0x8606280d507d1 0x17c44e80571129 0x7e4180889905e6)) (q (w 0x9fc0df834b0802 0x8e00a889b0ba6 0x38c0c185230195 0x226c3a8857b112a) (w 0x60402080a5002a 0xf9466081fe804b 0x944033402d82e2 0x60c29f80b707c6))) (q (q (w 0x1d444e802d112a 0x75c04d889909a6 0x21bc01a876303b6 0x5ac0d880d301aa) (w 0xa1434d849916ee 0x6a42ef8041014a 0x7bc17185d30302 0x9fc0df834b0802)) (q (w 0x7aa016c0151136 0x5c436782390a56 0xb4011869509a2 0x6a40208355069e) (w 0x9437f40238302 0x75c28b823f1132 0x8c445805103b6 0x8e0c081a90082)))) (q (q (q (w 0x2264012c2f31139 0x8c0108288805b 0x12da010c1810352 0x18040704023802a) (w 0x16442f840338bb6 0xf608088688073 0xf4020c29f1531 0x6c40e6403d873a)) (q (w 0x6600c881e80ab 0x188431188430409 0x102c10540638446 0xaea033c299013a) (w 0xa7c44e407583da 0x21e06181cc8103 0xaf2030c0610069 0x1d2046c1a101e2))) (q (q (w 0x6cc04640758372 0x2460898284811f 0xa1a04bc1b10509 0x72c322409b82d6) (w 0x84c0328114813b 0x240c0aa893e80cb 0x2254169829d0fd6 0x2ce28d86948163)) (q (w 0x7340f2818d08cd 0x225414f80b08173 0x31e0b583608163 0x54c01a81a100e9) (w 0xab429640cb82b2 0x23423340cd82ea 0x2360d0816b0086 0xd403d82390e35))))) (q (q (q (q (w 0x314025804703a6 0x1ea023c0df01ca 0x5640a980350362 0x7bc20b897d008e) (w 0x20b4481801b10c6 0x1fac14d829f051e 0x26a023c895053a 0x7a4481404b8e7e)) (q (w 0x2254614829f0fd6 0x3461698894819f 0x31414440cf819e 0x21f2062c1af097a) (w 0xec4a0804b02c2 0x4441a787250e4e 0xa3c431817707f6 0x241421b83bd1172))) (q (q (w 0x11c06781490162 0xa743f58c870056 0x2fc64389eb112a 0x45201dc0d1112a) (w 0x11e047807500c2 0x1fca030c0151135 0xa6c030407585ea 0x6ec02a408f8546)) (q (w 0xa7c04e883280ab 0xb0a058c08f103e 0x24605d816b0122 0x1842ef85e10695) (w 0x25e0d68096817f 0x4a4010841104aa 0x33e03080b10082 0xe2068c5e500c1)))) (q (q (q (w 0xa0a069c4e50a76 0x6fc001800d801a 0x27403c40d58162 0x5a206ac27f01aa) (w 0x2c40df80d5013a 0x2c60258694813b 0x27604e829f019d 0x1a2067c0c30eb1)) (q (w 0x1a62f7803b09ca 0x78a06ac29b0031 0x37621181a106c2 0xd8406580651631) (w 0x1960d081ef02d6 0xfec10c832714a1 0x26bc33d83310106 0xe7441a803b015a))) (q (q (w 0x20e2698089082e 0x2b633d8495028d 0x134c04485d5155e 0x1ab43c286a10f06) (w 0x16842928ac481bf 0xf141fd86d5025e 0xc9c15880ad01c7 0x20a406f82450642)) (q (w 0x1b34350872d1452 0x1df43c187850f0e 0x220c13686070d5a 0x2f444be84d300ca) (w 0xec2ea87a11042 0x22400c8b73013a 0x1f5441a839d0cba 0x26a032c0d51066)))))) (q (q (q (q (q (w 0x181c100813f026e 0x27c0818b430ade 0x60c0b3882317a2 0x27401d85d500ca) (w 0x20cc044801916e6 0x39a032c0d5106a 0x20c33d827b045a 0x5ac14288290222)) (q (w 0x1e0c39b86750292 0x1e1c39687850d42 0x1e24147881b12fa 0x197404484370c2e) (w 0x27441a8b73073a 0x4141ca86648137 0x6140bc827b00fa 0xec08880830cf6))) (q (q (w 0x19d40a487a11042 0x1cb43c187370f12 0x1a842698a290f0e 0x2dcc21b86170f0a) (w 0x20d41ce865d0112 0x220c41480830306 0x1a84396897d0136 0x1e0c3c287870e6e)) (q (w 0x197403284370c2e 0x1f5401d8833073a 0x645b9809d106a 0x19600c829f01aa) (w 0x1f603282a70031 0x19403e829d103d 0x11e065804680cb 0x187465181750171)))) (q (q (q (w 0x30c04a808680fb 0x20cc13380648107 0x23c40f829f011e 0x5ac06380b280cb) (w 0x21bc0d080bb17e6 0x743b689410d5a 0x1842cc804106ba 0xff406940878a76)) (q (w 0x21c21b80d105ce 0x174400a859908da 0x6fc05f889d00c2 0x7bc02340878fba) (w 0xdb406640478342 0x3ac02382131612 0x23e4c485ea808f 0x14428b87430432))) (q (q (w 0x1244a64095882a 0x3843b58095069e 0x2fc03085d10eca 0xc2024c1bf0fba) (w 0x25626b856d04ca 0x1042f2835d0092 0x21bc442826d0c0e 0x1f7444e8061008e)) (q (w 0x11e04389a501d6 0x17fc4458415095d 0x5ac34a80b100f6 0x3843b5860710de) (w 0x6fc05f80610eca 0x1042f2835d012a 0x2694023843705ce 0x2274030808701d6))))) (q (q (q (q (w 0xec03282a50fba 0x2162023c09d00c2 0x23434a4049936e 0x126024808782d6) (w 0x1e1c193872d0221 0xcc410c8617128a 0xf141fd834d1602 0x23624a853b0baa)) (q (w 0x23402480271105 0x14ec2cc85d50686 0x125420b80930026 0x6fc1478169070a) (w 0x36c1ac82ee804f 0x19fc37586a7007e 0x9ec4d6839500b6 0x128c514818502f2))) (q (q (w 0x19d439b86a1180a 0x1e243c187851276 0x10dc0a486170efa 0x17541c28495004e) (w 0x5a404980130a76 0x1f9a013c1bf051e 0x1a8439682b101c6 0x91419083270d9a)) (q (w 0x7043be87850f0e 0x9b43038a7d032a 0x1f7c049853b0baa 0xbba01fc3c50f32) (w 0xfc44180871882 0x27ac01384850fc2 0x6fc04e828f02d2 0x11c01d859900ca)))) (q (q (q (w 0xa3c1c28168804f 0x13540238065037e 0x1f8201fc03b004e 0xfc3f8804993d6) (w 0x19401d802709ce 0x5a2013c047053e 0xac0df803f851e 0x10dc170861680b7)) (q (w 0x9c14f805a810f 0x2b12013c04700ca 0x10ac046c47b0266 0xcc4199857107d6) (w 0xfec26a8b0106c6 0xf1424a8719069a 0x166c4f68000812b 0x2e0c227846f0ade))) (q (q (w 0x10ac1f583311522 0x254298853d011a 0x1c641a683fb09aa 0x1c92000c3c5092a) (w 0x26e1a683fb0fb2 0x1b6c04680f50875 0x25400085310a7a 0x374441826d0136)) (q (w 0x4c45787cb03de 0xfec20b80930bb2 0xf1424a89170e32 0x604d8000811b) (w 0x18ba04fc0b50ed1 0x2b1436286f30476 0x1b7c34285310856 0x44436a89210dba)))))))) (q (q (q (q (q (w 0x26c000891f012a 0x1c640468149013e 0x23041e283fb069a 0x27ac20b849509aa) (w 0xa3c4358177070a 0xac00985d90126 0x19404e803b122e 0x1fcc45787cb008e)) (q (w 0xa74023829f004e 0x13fc0674001808e 0xae0c4857a804f 0x14bc30e816f0d29) (w 0x15bc0e285a11946 0xac44583c50d02 0x139414a8857035e 0x2a5c3b986a10fba))) (q (q (w 0x182023c06107fa 0x28c021408d852a 0x91a021c29902d6 0xdc05e81db02c6) (w 0x1084199806f033e 0x3d40f8834d07ee 0x544448355078a 0x6fc05f85990ba2)) (q (w 0x1dd437a876b1276 0x125403083fd152e 0x1144c940378076 0x4ac04b803507d2) (w 0xdc445841500a2 0x84021886f04da 0x11c2ff808d10ae 0x27401d87dd1122)))) (q (q (q (w 0xa942cc800100ca 0xc6c0e6403580c2 0x5d40a085b707b2 0xf2c30e84451946) (w 0x3ac42189a504fe 0x1f442b4037823a 0x3ac421811d006e 0x2740328001006a)) (q (w 0x5a201bc28f006b 0xa7419b81bf075a 0x40328037053e 0xa3c0304001806a) (w 0x82400885a8806b 0x8d435e87570c0a 0x1cf439b85711686 0x2b9408188c11142))) (q (q (w 0xe144db87b309aa 0x60c2ec824d0a7e 0x1fcc0b380488023 0x60c01a81690022) (w 0x27401d83a5053a 0x1840008065037e 0x46030806500b6 0xe8c0c1835d021d)) (q (w 0x4e00984e50a7e 0xec04e8001113a 0xd6008829f0022 0x17442f885b91479) (w 0xdc26b8026806f 0xa5442b834b07fa 0xd407583a30306 0x227401d80010a92))))) (q (q (q (q (w 0x6fc05f809d0022 0xa7c008854500ca 0xeb401f40118022 0x440328027837e) (w 0x18414e833700c2 0x7a01bc29f006b 0x4032818d0362 0x88c2cc81c28087)) (q (w 0x222a022c0370022 0x10541f685a106ae 0xcc434083eb0ade 0x1a84572806b035e) (w 0x1db43b9819d1376 0x14fc54b80410ed6 0xff4022889900d2 0x27411181ef1122))) (q (q (w 0xec01a80110002 0x1940df8037017e 0x4401b85448023 0x1e0c0434011806a) (w 0x2b943d988c10e6e 0xa3c0b4838513d6 0xec013805b0a7e 0x403281bf013a)) (q (w 0xa7c14e83370022 0x135c2ee8a54804f 0x1c403d40358ba2 0x10c0e6817d003e) (w 0x18400080410bfe 0x3ac0af802700a2 0x2740af808300ca 0x12e200fc06501d6)))) (q (q (q (w 0xff40108415006a 0x152414a88570696 0xec0c1801f113a 0x18400081bf013a) (w 0x19402880eb004e 0x7e01380610a8a 0x152417484370071 0xe61ae8034806f)) (q (w 0x184021c53f0306 0x132402781dc808b 0x6bc1bb80478256 0xa5405b8857014a) (w 0x139429f818305c6 0x1054028850500c2 0x22441fe8a970093 0x1842a2804500c2))) (w 0x19404e803b003e 0x7e01380110002 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,15301853228),(1,16711360608),(2,16711983169),(3,1139541563380900010),(4,1327236),(5,1022593785491989468757877252169),(6,16643981352),(8,15301853212),(9,76166938866737749491982381),(10,2039872),(11,12214804534),(12,1376320),(13,8523808833),(14,1693415589076992064),(15,15302467710),(16,824251650810224704),(17,1245248),(18,132499473432640),(19,15301853249),(20,125906363687014),(21,60755274705158550235643948),(22,68177237901376),(23,139100904849436),(24,8892154899028178436198),(25,38388007003775639376035900),(26,4464598511229095051300),(27,20771641897890264323739536282716839965),(28,4464598511229095125028),(29,1867876),(30,1974454),(31,136347495440424),(32,1491065),(33,4464621029227231977517),(35,4706053869227399745548735501893734),(36,62643946484164473356829496945039220765),(37,1022594996483866932142093819977),(38,905307647674294368),(41,38387859393793703528816713),(42,1153050709505466494),(43,4686036011203013943341),(44,891817741325221990),(46,314473344264642985150927847483),(47,1085493416559976611),(48,983104),(49,76473708522432410681704476),(50,15302197374),(51,140754468429868),(52,131956697145449),(53,13134626778165298102317),(54,113643491687329514818117705),(58,83571205996568),(60,16644489368),(61,855784545856987280),(63,1153025968614391905),(64,16912449657),(66,972885281919991836),(68,16711024680),(69,13872496543862459473993),(71,8560176556096189931656),(72,9445575239485258448941),(75,100617059377278),(76,16644374680),(78,1032288),(80,17249050865),(83,16107118704),(84,92367030714408),(85,16644038776),(87,314474553374916524219818278957),(93,1153052359041409150),(95,84120626004008),(96,138552961400893),(98,8892154895178813997158),(100,2535603294400404379152103252656157),(107,990910678767517844),(108,129757741097004),(116,2535603294400404365641304639086652),(117,16107511920),(123,103916331442205),(124,10201538584),(126,1031445275443667077),(133,130855306838118),(139,2576165636216287402776824765931579),(140,842273746974982288),(141,14093884496544901898271),(142,1157564200911765568),(144,129207985283116),(145,8892235959972845002796),(148,1245305),(149,972864940955304072),(156,139104396026076),(157,314473646680619379888812179544),(160,633898146676459621266194169900),(168,158470228893074475671022075910),(171,111225344855152483302219793),(173,633898146676459638310974324833),(174,8892091835986595332140),(175,141304224686206),(178,262472306053458114634186244126),(181,105015911309438),(186,132507192090750),(187,100616656592982),(189,8781677090521435914285),(206,3383639),(209,15704105024),(211,1058442131042238627),(213,92919941062758),(215,100616656707686),(222,1245249),(227,15705120965),(228,100615582302248),(231,139103590449316),(234,102815276302364),(239,10268647510),(248,99136086636484344456749124),(250,108203214796076295335501894),(251,1157563659343356001),(252,38387859407304502142492745),(253,837765199679471661),(254,3911160153072286081028),(258,1157561459783229537),(263,16644489257),(271,285879954698489965113258796356429416505147352338898950),(272,13577312604388730732591),(273,16980353052),(279,125908912963628),(291,761199057607065644),(292,14831845404),(296,113643491687329515422097481),(298,65288746551240207293907040),(299,37178933560668825362038822),(301,6752296553832225243180),(305,132503030800428),(340,16643981353),(346,6653432566578965880628686281580614),(358,130307497500716),(361,1040449),(377,16980516960),(382,125907571646617),(386,10201587736),(406,99139296414992465398530115),(412,139104395681836),(415,314473646680619381538012512344),(416,1153060605445144640),(421,689098026283089960),(423,1638599),(430,8120967257),(447,72845750530552538885849184),(453,1917132),(471,14564270176),(483,1031434826929086567),(488,1139540462862295084),(500,6752269528935523483692),(519,16980353120),(520,14563876960),(528,812122821726039217393512292360),(545,16107044904),(560,12913288357382577635358),(571,279805582334304714428468559919),(580,139104126632000),(613,1071984267951915110),(621,139104126238764),(635,136904835899494),(637,128108473950310),(639,132506788896870),(642,128106594902118),(665,14020088509751939129404),(674,10201538624),(675,1711437685778554909),(686,140754468872412),(690,15237582625815353139259),(693,8053981248),(705,13134626772667739963428),(708,132507191599206),(713,945856314463810666059197759590),(732,37178933551661625973080100),(742,8560320671284265689221),(754,991318),(767,1630311),(788,14093884498194169970750),(793,130854166012006),(806,1693419987123494985),(809,15705350341),(813,1769972933713297474),(815,1751958535203815490),(819,1031433177661751398),(820,846806301352297991174099755081),(824,262470491963644309505084358662),(842,104465886945382),(843,761199055593799724),(848,3481969),(854,208915598770235),(860,60452526727892438208004160),(874,106389641527148872540430368),(890,3514697),(896,140754468831328),(899,1157556508693053598),(905,129757741392034),(918,3514721),(933,8892402609102311964774),(941,92919873527910),(1057,139104396091436),(1070,106389641527147773028442129),(1090,16912957501),(1131,14020088508100255383581),(1177,2576128492272046993798200480104454),(1181,3383655),(1184,3416445),(1188,8892375571561427706001),(1197,13134604257418583777347),(1205,3383679),(1214,16712007833),(1215,2031784),(1224,8560194582591139160200),(1225,10872717376),(1234,797230050293841964),(1245,3416421),(1279,11275280424),(1283,140754468700269),(1308,127558718136453),(1311,309521886523486867637536489532),(1356,12214804544),(1360,103367511445551387431854150),(1370,12215189625),(1379,13872496542763753201752),(1398,38387453524891685003911241),(1415,107598678099292685909925924),(1416,14093884496544566927454),(1448,14020088508101597700156),(1476,14020088509750462349341),(1477,14020088509750865256508),(1485,108203214755541699262816303),(1491,106390158035981287140491293),(1506,16911933469),(1529,102816619552937),(1571,1116958684795838537),(1576,11275280448),(1617,139103926198336),(1632,1139539913710534820)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2472318 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (w 0x215c0b5807f0121 0xd0403080f7052a 0x9c008800102be 0x11603280eb013a) (w 0x227201bc5d1006d 0x6fc05f8037008a 0xec27580110002 0x18400f888b080e)) (q (w 0x8c032809d004e 0x10c01d4011804e 0x18cc42b403780c2 0x16842b78061052a) (w 0x2fc12887730d42 0x14fc27585d1037e 0x1842a283c500c2 0x7c4458011006e))) (q (q (w 0xec0328001004e 0x311c45f4001813a 0x7e1728a3e8023 0x9e000801b0ad5) (w 0x22441fe8a070069 0x227417980a10446 0x4169803b0306 0x14406240358886)) (q (w 0x1a5417d805c806f 0x46443780370d72 0x215c1a581af1292 0x174440f84ff052a) (w 0x10e00082d30076 0x9401380350886 0x4a4221800105a6 0x9601382a3004e)))) (q (q (q (w 0x6401ac0371115 0xd201bc2d30082 0xf40ef8019015e 0xec02b82e505a6) (w 0xa8c22181290002 0x10a012c027004a 0xd601d84d709da 0x264201ec2a50609)) (q (w 0x1444dd85830662 0x17fc445876d0a2e 0x207c02181f90be2 0x176c2e881df006a) (w 0x4169803b0306 0x110c07c835d0546 0xd601382a3054a 0xb201bc0370001))) (q (q (w 0xb601a800105a6 0xb8c01b80af03bd 0x110c000803b00ae 0x94013802d0546) (w 0xb61528074804b 0x9601380250251 0x9e20282ab1121 0x400dc01b00c1)) (q (w 0x35a01bc295006b 0x1244b582230b26 0x16e43b584150042 0x215c1ae801d0252) (w 0x1a42ed8505006e 0xe4169889d0b32 0x9429f80010306 0x222c00c803b006a))))) (q (q (q (q (w 0x5ea00ec00105a6 0x8f4399886f0aca 0x1ec03581a717e6 0xfac06b8331038e) (w 0x4a40108255009a 0x227440f840f075e 0x9401a803b0ba2 0xd400b800105a6)) (q (w 0x416980371116 0x7601a82a3003a 0x46c0a88ba70ce1 0xf143d789330daa) (w 0x55c1108333054a 0x1a844ad806b161e 0x1dcc4b589bb0e5a 0x16e43b5876d0eea))) (q (q (w 0x14fc203808b078a 0xb4c2cc80690ba2 0x401a85db0306 0x1a52021c03b004a) (w 0x14c0d6834f00b2 0x841a5841104aa 0x9401d881f10ae 0xd5400082d3006a)) (q (w 0x10c01680370086 0x7401a82a3006a 0x943078012803b 0x4e00e80350076) (w 0x392016c9ff0069 0x6bc2828051008e 0xa7c02b888b0042 0x5c01680130822)))) (q (q (q (w 0xd4000801d052a 0x9c00f40138076 0x176c01d8013060a 0x743008025006a) (w 0x2bc2f240138002 0x401a803b05ca 0xd41518013003a 0x67c12b813a8027)) (q (w 0xc40ee856f09ae 0x14428b84570282 0x215c1a588430142 0x1744009889d1116) (w 0x2aa00bc0010076 0x7600080890252 0x67420085db0cd1 0x401d864d0ed6))) (q (q (w 0x13fc2c484ca803f 0x8412a81ad003e 0x5dc1a784111116 0x4055844305a6) (w 0xdfa00fc01d0112 0x145c0288123011e 0x4c2218263003e 0x2aa00ec01d0822)) (q (w 0x7404480010082 0x7e1698000803b 0x2a414f801d103d 0xb4c011401d803a) (w 0x4c26d40258002 0x1c04383810a804f 0x6bc039807700f6 0x5dc010805304aa)))))) (q (q (q (q (q (w 0x222c00180ab0076 0x4c208802707a2 0x4169889d081e 0xc00080ab0082) (w 0x28fc5f98884804f 0x5dc010840104aa 0x1044169888b0082 0x183c00180ab0bb6)) (q (w 0xec01380010c02 0x200ec01d004a 0xfa41234027807a 0x8412a812b04b6) (w 0xebc00982d30082 0xc00080ab00a2 0x207a001c01d004a 0xa8c000800305a6))) (q (q (w 0x2272001c0010036 0x18a00ec00105a6 0x1a5c0ec4025805e 0x6bc27f812902ba) (w 0xb60098c5104c6 0x4ec445856f0281 0x4a40ef845703f2 0x314401684d706ba)) (q (w 0x7dc02085d10026 0x430085ef0006 0xec29d80a70a5e 0x4ea016c29f003a) (w 0xff422b86b90eb6 0x6bc094834b0056 0x9fc01d85d10026 0x400e86010082)))) (q (q (q (w 0xbe0018c510546 0xcfc44581231131 0xd2c1fe845703f2 0xbc01c81730252) (w 0x174400982a318a2 0x10413f80030076 0xb4000801d0c02 0x42f78025053e)) (q (w 0x400d80030026 0xce41028066804b 0xb600180130002 0x64074802b1115) (w 0x745e28601086e 0x9400180130076 0x226200cc0010bb6 0x1cb4350874b043e))) (q (q (w 0x1dd43b9856f12d6 0x1ae42f8813b0ed6 0xff422b888b069e 0xd2c30681af0056) (w 0xb4151886f103e 0x17bc01280130032 0x42ed803b0ba2 0x2a643d7827f0006)) (q (w 0xd740194019804e 0x9400e8bc5086e 0x5a00ec0030002 0x7e408b8899134a) (w 0x21bc40f834b07fa 0x74307802d0546 0x2a6413f801909ae 0xec2e885ef0026))))) (q (q (q (q (w 0x222401380030002 0x6000801b003e 0x6ac3334003893e 0x13ec51c8009069e) (w 0x2009c00105fa 0xb3400040178a16 0x760c980008033 0x200fc18b0001)) (q (w 0x330400040258ca6 0xae07e8000804f 0x2016c1cf0001 0xf1c000402f89ee) (w 0xce2e680008063 0x7f201ac7130001 0x17c00040378006 0xee09c80008073))) (q (q (w 0xad201ec0d90001 0xa400040038006 0x1600280008053 0x2003c0070001) (w 0x8bc00040438242 0x1e40098ab48003 0x83c0098832808b 0x52009c079008a)) (q (w 0x5c0754005800a 0x7c00e8008802f 0x6600c838a803b 0x1403c80290131) (w 0xa6014897e808b 0x6602180190079 0x25f2009c0290025 0x4e0228013005e)))) (q (q (q (w 0xa00cc0190011 0x151c0404003869a 0x11845cd84768053 0x171c09e871f0ce2) (w 0x2174241847b0cb6 0x2d442998b8b0192 0x137404082e7086e 0x25043b5893b078a)) (q (w 0x1bd4196872d0eda 0x17742e982510eea 0x592017c013080e 0x2e2429988d7024e) (w 0x25ac4a086291622 0x15d42ee876b0eda 0x1dac00580130c02 0x42ae400b8026))) (q (q (w 0x1c0b681fa8003 0x5d402a80270176 0x15740208ca307c2 0x226400a889b023a) (w 0x560ea8018800f 0x224200cc1bd0045 0x207c018888b03f2 0xb4c00980190036)) (q (w 0x14bc01a401b8bae 0xe4025886f0d5a 0x222c448829510ae 0x4c00c881f0062) (w 0x1b43b5876d1282 0x2fc018888b09c6 0x110c2eb889b103e 0x6e00c80130036))))))) (q (q (q (q (q (w 0x6e00d829f007d 0x4c40f80311115 0xc445a40238032 0x4c00c840707fa) (w 0x4201ac3fd1052 0x6c01a80a90062 0xa8c008c0130032 0x77a008c0110552)) (q (w 0xa6c006401b87fa 0x5444240359136 0x17943748002802b 0x14cc5a88b8b0cbe) (w 0x250426e860f002a 0x2b1c3ba86f50eda 0x4c01183c51112 0x54014802e802b))) (q (q (w 0x1ebc40f80230062 0x2b1c3b689410c1e 0xa00ac0190026 0x52001c013078a) (w 0x562eb8011053e 0x224432f86e90005 0x2e2c14f88890046 0x54172853316a2)) (q (w 0x1db43ba89410dea 0x4426e85d7158e 0xa8c00c801b0026 0x226c14d800d0007) (w 0x28400040038006 0xa7c0028003113a 0x15bc5764001814e 0x104222815b0392)))) (q (q (q (w 0x5c27180070912 0x227401d80a10062 0x14001881f0046 0x640098001014e) (w 0x9c0d14001853e 0x7d4198800f006e 0xd3421081f11542 0x14001889d0696)) (q (w 0x640098023078a 0x24ec37a8295003a 0x9443b58775033a 0x207c01185d3080e) (w 0x4c00084dd0bba 0x34000c2a3053e 0x444d829b000a 0x9540204001800a))) (q (q (w 0x2400f8003834e 0x924042802b004a 0x640008411103e 0x97c0198992800f) (w 0x95405380170072 0x207c00084110082 0x2c04b40098032 0x100412a8009158e)) (q (w 0x222400385e50082 0x2274011881f0ba6 0x6400084110182 0x8402040078026) (w 0x6440f80070013 0xb40018024800f 0x103c0158993003e 0x2400c80010822))))) (q (w 0xa8c00c881f000e 0x1401a4001853e 0x2 0x0) (w 0x0 0x0 0x0 0x0))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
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
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z360 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z441 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z506 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z554 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z560 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z600 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z659 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z667 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z728 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z993 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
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
  have Z1182 := (m.sepC 23 (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1408 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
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
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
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
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1876 := (m.upC 36 0 [37, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1931 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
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
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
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
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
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
  have Z2541 := (m.sepC 49 (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2564 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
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
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2772 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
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
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2919 := (m.upC 56 0 [58, 60] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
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
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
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
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3486 := (m.bitC 16 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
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
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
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
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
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
  have Z3841 := (m.bitC 56 5 (by decide))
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
  have Z3897 := (m.pairC 2 0 13 0 (by decide))
  have Z3898 := (m.pairC 2 1 13 0 (by decide))
  have Z3899 := (m.pairC 2 0 19 0 (by decide))
  have Z3900 := (m.pairC 2 1 19 0 (by decide))
  have Z3901 := (m.pairC 2 0 21 0 (by decide))
  have Z3902 := (m.pairC 2 1 21 0 (by decide))
  have Z3906 := (m.pairC 2 1 26 0 (by decide))
  have Z3907 := (m.pairC 2 0 28 0 (by decide))
  have Z3908 := (m.pairC 2 1 28 0 (by decide))
  have Z3909 := (m.pairC 2 0 31 0 (by decide))
  have Z3910 := (m.pairC 2 1 31 0 (by decide))
  have Z3916 := (m.pairC 2 1 35 0 (by decide))
  have Z3923 := (m.pairC 2 0 42 0 (by decide))
  have Z3924 := (m.pairC 2 1 42 0 (by decide))
  have Z3925 := (m.pairC 2 0 47 0 (by decide))
  have Z3926 := (m.pairC 2 1 47 0 (by decide))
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
  have Z3939 := (m.pairC 11 0 13 0 (by decide))
  have Z3940 := (m.pairC 11 0 19 0 (by decide))
  have Z3941 := (m.pairC 11 0 21 0 (by decide))
  have Z3943 := (m.pairC 11 0 26 0 (by decide))
  have Z3944 := (m.pairC 11 0 28 0 (by decide))
  have Z3945 := (m.pairC 11 0 31 0 (by decide))
  have Z3946 := (m.pairC 11 0 32 0 (by decide))
  have Z3948 := (m.pairC 11 0 35 0 (by decide))
  have Z3949 := (m.pairC 11 0 38 0 (by decide))
  have Z3950 := (m.pairC 11 0 38 1 (by decide))
  have Z3952 := (m.pairC 11 0 42 0 (by decide))
  have Z3953 := (m.pairC 11 0 47 0 (by decide))
  have Z3954 := (m.pairC 11 0 49 0 (by decide))
  have Z3955 := (m.pairC 11 0 50 0 (by decide))
  have Z3956 := (m.pairC 11 0 55 0 (by decide))
  have Z3957 := (m.pairC 11 0 59 0 (by decide))
  have Z3958 := (m.pairC 11 0 61 0 (by decide))
  have Z3959 := (m.pairC 11 0 62 0 (by decide))
  have Z3960 := (m.pairC 13 0 19 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
  have Z3963 := (m.pairC 13 0 26 0 (by decide))
  have Z3964 := (m.pairC 13 0 28 0 (by decide))
  have Z3965 := (m.pairC 13 0 31 0 (by decide))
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
  have Z3982 := (m.pairC 19 0 26 0 (by decide))
  have Z3983 := (m.pairC 19 0 28 0 (by decide))
  have Z3984 := (m.pairC 19 0 31 0 (by decide))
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
  have Z4000 := (m.pairC 21 0 26 0 (by decide))
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
  have Z4002 := (m.pairC 21 0 31 0 (by decide))
  have Z4003 := (m.pairC 21 0 32 0 (by decide))
  have Z4005 := (m.pairC 21 0 35 0 (by decide))
  have Z4007 := (m.pairC 21 0 38 1 (by decide))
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
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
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
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4068 := (m.pairC 31 0 38 0 (by decide))
  have Z4069 := (m.pairC 31 0 38 1 (by decide))
  have Z4071 := (m.pairC 31 0 42 0 (by decide))
  have Z4072 := (m.pairC 31 0 47 0 (by decide))
  have Z4073 := (m.pairC 31 0 49 0 (by decide))
  have Z4074 := (m.pairC 31 0 50 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4087 := (m.pairC 32 0 42 0 (by decide))
  have Z4089 := (m.pairC 32 0 47 0 (by decide))
  have Z4091 := (m.pairC 32 0 49 0 (by decide))
  have Z4093 := (m.pairC 32 0 50 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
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
  intro h26 h28 h64 h73 h90 h96 h105 h107 h109
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u73 := negOk (f:=f) (i:=73) (fun eq => h73 ((cell (p:=z) (x:=8) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u105 := posOk (f:=f) (i:=105) ((cell (p:=z) (x:=40) (s:=1) (by decide) (by decide)).mpr h105)
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u92 := (R u28 Z1394 28)
  have u37 := Z1871
  have u101 := Z1872
  have u41 := (R u105 Z2064 105)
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
  have good : Claims4 f s2472318 := ⟨⟨⟨⟨⟨⟨(R u1 Z6 1),Z3966,(R u1 Z6 1),(R u1 Z6 1)⟩,(R Z1075 u69 69),Z2231,(R u57 Z3106 57)⟩,⟨⟨(R u7 Z340 7),Z4061,(R u7 Z340 7),(R u7 Z340 7)⟩,Z1384,(R Z2460 u64 64),Z3378⟩,⟨⟨Z667,Z4154,Z667,Z667⟩,Z1562,Z2681,Z3668⟩,⟨(R u26 Z881 26),(R u37 Z1876 37),Z2830,Z3875⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3985,(R u65 Z70 65),(R u65 Z70 65)⟩,(R u7 Z1139 7),(R u37 Z2284 37),(R (R Z3207 u122 122) u125 125)⟩,⟨⟨(R u1 Z398 1),Z4079,(R u1 Z398 1),(R u1 Z398 1)⟩,(R u28 (R u26 Z1408 26) 28),Z2560,Z3486⟩,⟨(R u7 Z719 7),(R u28 Z1611 28),(R u37 Z2703 37),Z3754⟩,⟨Z924,(R u101 Z1934 101),(R Z2880 u64 64),Z3899⟩⟩,⟨⟨⟨Z178,Z4005,Z178,Z178⟩,Z1186,(R u106 Z2368 106),Z3292⟩,⟨⟨Z512,Z4112,Z512,Z512⟩,(R (R Z1498 u89 89) u125 125),Z2616,Z3550⟩,⟨Z768,Z1754,Z2767,Z3786⟩,⟨Z973,Z2023,(R u57 Z2919 57),Z3930⟩⟩,⟨⟨⟨Z287,Z4043,Z287,Z287⟩,Z1220,Z2404,Z3319⟩,⟨⟨(R Z596 u92 92),Z4130,(R Z596 u92 92),(R Z596 u92 92)⟩,Z1516,Z2654,Z3617⟩,⟨(R Z808 u96 96),Z1841,Z2795,Z3833⟩,⟨Z1023,(R u106 (R u105 Z2148 105) 106),(R u57 Z3003 57),Z3948⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z3972 u107 107),(R u65 Z26 65),(R u65 Z26 65)⟩,Z1102,Z2241,(R u57 Z3116 57)⟩,⟨⟨Z360,(R Z4065 u96 96),Z360,Z360⟩,(R (R (R Z1391 u89 89) u92 92) u123 123),Z2482,Z3386⟩,⟨⟨Z687,Z4158,Z687,Z687⟩,Z1574,Z2685,Z3718⟩,⟨Z891,(R u101 Z1896 101),Z2839,Z3879⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z3991 u107 107),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,(R u7 Z1149 7),(R Z2299 u41 41),(R Z3233 u64 64)⟩,⟨⟨(R u26 Z446 26),Z4093,(R u26 Z446 26),(R u26 Z446 26)⟩,(R u28 Z1412 28),Z2565,Z3505⟩,⟨Z728,(R Z1630 u64 64),(R u101 Z2736 101),Z3760⟩,⟨Z945,(R u101 Z1939 101),(R Z2885 u64 64),Z3906⟩⟩,⟨⟨⟨Z182,Z4011,Z182,Z182⟩,Z1195,(R u106 Z2374 106),Z3298⟩,⟨⟨(R (R Z545 u73 73) u107 107),Z4118,(R (R Z545 u73 73) u107 107),(R (R Z545 u73 73) u107 107)⟩,Z1502,(R (R Z2642 u113 113) u123 123),Z3568⟩,⟨Z774,(R Z1761 u97 97),Z2771,Z3792⟩,⟨Z1000,Z2030,(R u57 Z2925 57),Z3934⟩⟩,⟨⟨⟨(R Z298 u69 69),Z4047,(R Z298 u69 69),(R Z298 u69 69)⟩,(R Z1232 u96 96),(R (R Z2434 u107 107) u109 109),Z3324⟩,⟨⟨Z600,(R Z4142 u107 107),Z600,Z600⟩,Z1520,Z2660,Z3632⟩,⟨Z833,Z1848,Z2799,Z3854⟩,⟨(R Z1049 u5 5),(R u106 Z2158 106),(R u57 Z3013 57),Z3953⟩⟩⟩,⟨⟨⟨⟨(R u1 Z40 1),Z3976,(R u1 Z40 1),(R u1 Z40 1)⟩,Z1123,(R u106 Z2262 106),(R Z3179 u64 64)⟩,⟨⟨(R u71 Z365 71),(R (R Z4071 u96 96) u107 107),(R u71 Z365 71),(R u71 Z365 71)⟩,(R u28 (R u26 Z1396 26) 28),Z2486,Z3410⟩,⟨⟨Z701,Z4162,Z701,Z701⟩,Z1592,Z2689,Z3724⟩,⟨Z903,(R u37 Z1907 37),Z2853,Z3883⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3995,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,(R u71 Z1165 71),Z2339,Z3246⟩,⟨⟨(R u106 Z481 106),Z4101,(R u106 Z481 106),(R u106 Z481 106)⟩,Z1469,Z2580,Z3519⟩,⟨(R u71 Z745 71),Z1712,Z2754,Z3764⟩,⟨Z954,(R u37 (R u7 Z1973 7) 37),Z2906,(R Z3910 u96 96)⟩⟩,⟨⟨⟨Z187,Z4015,Z187,Z187⟩,Z1200,Z2383,Z3307⟩,⟨⟨(R u28 Z560 28),Z4122,(R u28 Z560 28),(R u28 Z560 28)⟩,(R u26 Z1507 26),(R (R Z2646 u113 113) u123 123),Z3596⟩,⟨Z779,(R Z1814 u97 97),Z2781,Z3824⟩,⟨Z1009,Z2055,(R u57 Z2948 57),Z3938⟩⟩,⟨⟨⟨(R u71 Z320 71),Z4051,(R u71 Z320 71),(R u71 Z320 71)⟩,(R u57 (R u26 Z1245 26) 57),Z2440,Z3333⟩,⟨⟨Z628,(R Z4146 u107 107),Z628,Z628⟩,Z1546,Z2664,Z3653⟩,⟨(R (R Z859 u89 89) u113 113),Z1861,Z2807,Z3861⟩,⟨Z1056,(R Z2193 u41 41),(R Z3073 u64 64),Z3957⟩⟩⟩,⟨⟨⟨⟨(R u65 Z65 65),Z3980,(R u65 Z65 65),(R u65 Z65 65)⟩,Z1127,Z2266,Z3183⟩,⟨⟨(R u71 Z369 71),(R Z4075 u96 96),(R u71 Z369 71),(R u71 Z369 71)⟩,(R u28 Z1402 28),(R u57 Z2497 57),Z3449⟩,⟨⟨(R u7 Z710 7),Z4166,(R u7 Z710 7),(R u7 Z710 7)⟩,Z1598,Z2693,Z3742⟩,⟨(R Z914 u90 90),(R u37 Z1914 37),Z2859,Z3895⟩⟩,⟨⟨⟨Z159,Z4000,Z159,Z159⟩,(R u71 Z1172 71),Z2349,(R (R Z3259 u123 123) u125 125)⟩,⟨⟨Z497,Z4108,Z497,Z497⟩,Z1475,(R (R Z2591 u113 113) u122 122),Z3527⟩,⟨(R u71 Z751 71),(R Z1737 u42 42),Z2760,Z3780⟩,⟨Z966,(R u101 (R u71 Z1999 71) 101),(R u57 Z2914 57),Z3925⟩⟩,⟨⟨⟨(R Z269 u5 5),Z4038,(R Z269 u5 5),(R Z269 u5 5)⟩,Z1205,Z2389,(R Z3315 u96 96)⟩,⟨⟨Z581,Z4126,Z581,Z581⟩,(R u26 Z1512 26),Z2650,Z3613⟩,⟨Z795,Z1820,Z2788,Z3829⟩,⟨(R Z1018 u92 92),Z2059,(R u57 (R u26 Z2955 26) 57),Z3943⟩⟩,⟨⟨⟨(R u71 Z332 71),(R Z4057 u107 107),(R u71 Z332 71),(R u71 Z332 71)⟩,(R u26 Z1296 26),Z2453,Z3351⟩,⟨⟨Z653,Z4150,Z653,Z653⟩,(R (R Z1552 u90 90) u96 96),Z2676,Z3661⟩,⟨(R u26 Z873 26),Z1867,Z2815,Z3866⟩,⟨Z1067,Z2223,(R (R (R Z3101 u92 92) u122 122) u123 123),Z3961⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3968,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z1076,Z2232,(R u57 Z3110 57)⟩,⟨⟨(R u7 Z341 7),Z4062,(R u7 Z341 7),(R u7 Z341 7)⟩,(R (R Z1388 u89 89) u92 92),(R Z2461 u64 64),Z3382⟩,⟨⟨Z675,Z4155,Z675,Z675⟩,Z1563,Z2682,Z3670⟩,⟨(R u26 Z882 26),(R u37 (R Z1888 u5 5) 37),Z2832,Z3876⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3987,(R u65 Z71 65),(R u65 Z71 65)⟩,(R u7 Z1141 7),(R u37 Z2285 37),(R (R Z3209 u122 122) u125 125)⟩,⟨⟨(R Z410 u41 41),(R Z4087 u107 107),(R Z410 u41 41),(R Z410 u41 41)⟩,(R u28 (R u26 Z1409 26) 28),Z2562,Z3488⟩,⟨(R u7 Z720 7),(R u28 Z1612 28),(R u37 Z2710 37),Z3756⟩,⟨Z926,(R u101 Z1936 101),(R Z2881 u64 64),Z3900⟩⟩,⟨⟨⟨Z179,Z4007,Z179,Z179⟩,Z1189,Z2371,Z3293⟩,⟨⟨Z514,Z4113,Z514,Z514⟩,(R (R Z1499 u89 89) u125 125),Z2618,Z3563⟩,⟨Z771,(R u106 Z1755 106),Z2768,Z3787⟩,⟨Z982,Z2025,(R u57 Z2920 57),Z3931⟩⟩,⟨⟨⟨Z290,Z4044,Z290,Z290⟩,Z1221,Z2408,Z3321⟩,⟨⟨(R Z597 u92 92),Z4131,(R Z597 u92 92),(R Z597 u92 92)⟩,(R u26 Z1517 26),Z2655,Z3618⟩,⟨Z811,Z1842,Z2796,Z3835⟩,⟨Z1025,(R u106 (R u105 Z2150 105) 106),(R u57 Z3010 57),Z3949⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u69 69) u73 73) u97 97),Z3973,(R (R (R (R u65 Z34 65) u69 69) u73 73) u97 97),(R (R (R (R u65 Z34 65) u69 69) u73 73) u97 97)⟩,Z1107,Z2242,(R u57 Z3117 57)⟩,⟨⟨(R u71 Z361 71),(R Z4067 u96 96),(R u71 Z361 71),(R u71 Z361 71)⟩,(R (R Z1392 u92 92) u123 123),Z2483,Z3388⟩,⟨⟨Z696,Z4159,Z696,Z696⟩,Z1578,Z2686,Z3719⟩,⟨Z894,(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u109 109),Z2841,Z3880⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3992,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,(R u71 Z1158 71),Z2329,(R Z3234 u64 64)⟩,⟨⟨(R u26 Z457 26),Z4095,(R u26 Z457 26),(R u26 Z457 26)⟩,(R u28 Z1413 28),Z2566,Z3506⟩,⟨(R u71 Z736 71),(R u37 (R u1 Z1666 1) 37),(R u101 Z2742 101),Z3761⟩,⟨Z947,(R u101 Z1940 101),Z2890,Z3907⟩⟩,⟨⟨⟨Z184,Z4012,Z184,Z184⟩,Z1196,Z2375,Z3301⟩,⟨⟨Z546,Z4119,Z546,Z546⟩,Z1504,(R Z2643 u113 113),Z3570⟩,⟨Z776,Z1765,Z2772,Z3816⟩,⟨Z1003,Z2031,(R u57 Z2927 57),Z3935⟩⟩,⟨⟨⟨(R u7 Z304 7),Z4048,(R u7 Z304 7),(R u7 Z304 7)⟩,(R u57 (R u26 Z1239 26) 57),Z2435,Z3327⟩,⟨⟨Z605,(R Z4143 u107 107),Z605,Z605⟩,Z1534,Z2661,Z3635⟩,⟨(R u65 Z840 65),Z1853,Z2800,Z3858⟩,⟨Z1050,(R (R u106 Z2169 106) u122 122),(R u57 Z3014 57),Z3954⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),Z3977,(R u1 Z45 1),(R u1 Z45 1)⟩,Z1124,(R u106 Z2263 106),(R Z3180 u64 64)⟩,⟨⟨(R u71 Z366 71),(R Z4072 u96 96),(R u71 Z366 71),(R u71 Z366 71)⟩,(R u28 (R u26 Z1397 26) 28),Z2487,Z3424⟩,⟨⟨Z703,Z4163,Z703,Z703⟩,Z1594,Z2690,Z3733⟩,⟨Z906,(R u37 Z1910 37),Z2855,Z3884⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3996,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,(R u71 Z1167 71),Z2343,Z3247⟩,⟨⟨(R u106 Z484 106),Z4104,(R u106 Z484 106),(R u106 Z484 106)⟩,Z1470,(R (R Z2588 u113 113) u122 122),Z3521⟩,⟨(R u71 Z746 71),Z1724,Z2755,Z3775⟩,⟨Z958,(R u37 (R u7 Z1974 7) 37),Z2907,Z3916⟩⟩,⟨⟨⟨Z190,Z4016,Z190,Z190⟩,Z1201,Z2385,(R Z3312 u96 96)⟩,⟨⟨Z573,Z4123,Z573,Z573⟩,Z1509,Z2647,Z3609⟩,⟨Z785,(R (R Z1817 u97 97) u107 107),Z2783,Z3826⟩,⟨Z1012,Z2056,(R u57 (R u26 Z2950 26) 57),Z3939⟩⟩,⟨⟨⟨(R u71 Z321 71),Z4053,(R u71 Z321 71),(R u71 Z321 71)⟩,(R u57 Z1253 57),Z2444,Z3335⟩,⟨⟨(R (R (R Z647 u69 69) u73 73) u109 109),Z4147,(R (R (R Z647 u69 69) u73 73) u109 109),(R (R (R Z647 u69 69) u73 73) u109 109)⟩,(R (R Z1547 u90 90) u96 96),Z2665,Z3654⟩,⟨Z864,Z1863,Z2808,Z3862⟩,⟨Z1058,(R Z2194 u41 41),Z3095,Z3958⟩⟩⟩,⟨⟨⟨⟨(R u65 Z66 65),Z3982,(R u65 Z66 65),(R u65 Z66 65)⟩,Z1128,Z2267,(R Z3184 u64 64)⟩,⟨⟨(R u71 Z370 71),(R Z4076 u96 96),(R u71 Z370 71),(R u71 Z370 71)⟩,(R u28 (R u26 Z1405 26) 28),(R u57 Z2499 57),Z3458⟩,⟨⟨(R u7 Z713 7),Z4167,(R u7 Z713 7),(R u7 Z713 7)⟩,(R Z1600 u96 96),Z2694,Z3743⟩,⟨(R Z915 u90 90),Z1931,Z2863,Z3896⟩⟩,⟨⟨⟨Z160,Z4001,Z160,Z160⟩,(R u71 Z1174 71),(R Z2354 u42 42),(R (R Z3260 u123 123) u125 125)⟩,⟨⟨Z500,Z4109,Z500,Z500⟩,(R (R Z1495 u89 89) u125 125),(R (R Z2592 u113 113) u122 122),Z3531⟩,⟨Z758,(R u106 Z1749 106),Z2764,Z3782⟩,⟨Z968,(R u101 (R u71 Z2000 71) 101),(R u57 Z2915 57),Z3926⟩⟩,⟨⟨⟨(R Z270 u5 5),Z4039,(R Z270 u5 5),(R Z270 u5 5)⟩,Z1209,Z2392,(R Z3316 u96 96)⟩,⟨⟨(R Z593 u92 92),Z4127,(R Z593 u92 92),(R Z593 u92 92)⟩,(R u26 Z1513 26),Z2651,Z3614⟩,⟨Z797,Z1829,Z2790,Z3830⟩,⟨(R Z1020 u92 92),Z2061,(R u57 Z3000 57),Z3944⟩⟩,⟨⟨⟨(R u71 (R Z333 u69 69) 71),Z4058,(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,(R u28 (R u26 Z1302 26) 28),(R Z2456 u64 64),Z3353⟩,⟨⟨Z657,Z4151,Z657,Z657⟩,Z1553,Z2677,Z3663⟩,⟨(R u26 Z875 26),Z1868,Z2817,Z3868⟩,⟨(R Z1070 u69 69),Z2228,(R (R (R Z3102 u92 92) u122 122) u123 123),Z3963⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3969,(R u65 Z19 65),(R u65 Z19 65)⟩,Z1098,Z2233,(R u57 Z3111 57)⟩,⟨⟨(R u7 Z343 7),Z4063,(R u7 Z343 7),(R u7 Z343 7)⟩,(R (R (R Z1389 u89 89) u92 92) u123 123),Z2462,Z3384⟩,⟨⟨Z678,Z4156,Z678,Z678⟩,Z1568,Z2683,Z3675⟩,⟨(R u26 Z884 26),(R u101 Z1889 101),Z2834,Z3877⟩⟩,⟨⟨⟨Z87,Z3988,Z87,Z87⟩,(R u7 Z1146 7),(R u37 Z2290 37),Z3211⟩,⟨⟨Z440,Z4089,Z440,Z440⟩,(R u28 (R u26 Z1410 26) 28),Z2563,Z3500⟩,⟨(R u7 Z722 7),(R u28 Z1617 28),(R u37 Z2716 37),Z3758⟩,⟨Z938,(R u101 Z1937 101),(R Z2883 u64 64),Z3901⟩⟩,⟨⟨⟨Z180,(R Z4009 u107 107),Z180,Z180⟩,Z1191,(R u106 Z2372 106),Z3295⟩,⟨⟨Z525,(R Z4116 u107 107),Z525,Z525⟩,Z1500,Z2619,Z3564⟩,⟨Z772,(R u106 Z1756 106),Z2769,Z3789⟩,⟨Z993,Z2028,(R u57 Z2922 57),Z3932⟩⟩,⟨⟨⟨Z293,Z4045,Z293,Z293⟩,Z1224,Z2418,Z3322⟩,⟨⟨(R Z598 u92 92),(R Z4140 u107 107),(R Z598 u92 92),(R Z598 u92 92)⟩,(R u26 Z1518 26),Z2658,Z3619⟩,⟨(R u1 Z814 1),Z1843,Z2797,Z3837⟩,⟨Z1028,(R u106 (R u105 Z2152 105) 106),(R u57 Z3011 57),Z3950⟩⟩⟩,⟨⟨⟨⟨Z35,Z3974,Z35,Z35⟩,Z1120,(R u106 Z2260 106),(R u57 Z3118 57)⟩,⟨⟨(R u71 Z362 71),(R Z4068 u96 96),(R u71 Z362 71),(R u71 Z362 71)⟩,(R (R Z1393 u89 89) u123 123),Z2484,Z3390⟩,⟨⟨Z699,Z4160,Z699,Z699⟩,Z1590,Z2687,Z3721⟩,⟨Z897,Z1905,Z2843,Z3881⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3993,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,(R u71 Z1161 71),Z2332,(R Z3235 u64 64)⟩,⟨⟨Z477,Z4097,Z477,Z477⟩,Z1447,Z2567,Z3509⟩,⟨(R u71 Z739 71),(R u37 (R u1 Z1672 1) 37),(R (R Z2748 u113 113) u125 125),Z3762⟩,⟨Z948,(R u37 (R u7 Z1962 7) 37),Z2896,Z3908⟩⟩,⟨⟨⟨Z185,Z4013,Z185,Z185⟩,Z1197,(R Z2379 u109 109),Z3302⟩,⟨⟨Z551,Z4120,Z551,Z551⟩,(R u26 Z1505 26),(R (R Z2644 u113 113) u123 123),Z3589⟩,⟨Z777,Z1773,Z2776,Z3820⟩,⟨Z1006,Z2052,(R u57 (R Z2929 u41 41) 57),Z3936⟩⟩,⟨⟨⟨(R u7 (R Z317 u5 5) 7),Z4049,(R u7 (R Z317 u5 5) 7),(R u7 (R Z317 u5 5) 7)⟩,(R u57 (R u26 Z1242 26) 57),Z2437,Z3328⟩,⟨⟨Z609,(R Z4144 u107 107),Z609,Z609⟩,Z1535,Z2662,Z3641⟩,⟨(R u65 Z843 65),Z1858,Z2802,Z3859⟩,⟨Z1051,Z2175,(R u57 Z3015 57),Z3955⟩⟩⟩,⟨⟨⟨⟨(R u65 Z63 65),Z3978,(R u65 Z63 65),(R u65 Z63 65)⟩,Z1125,(R u106 Z2264 106),(R Z3181 u64 64)⟩,⟨⟨(R u71 Z367 71),(R Z4073 u96 96),(R u71 Z367 71),(R u71 Z367 71)⟩,(R u28 (R u26 Z1398 26) 28),(R u57 Z2490 57),Z3427⟩,⟨⟨Z704,Z4164,Z704,Z704⟩,Z1595,Z2691,Z3735⟩,⟨Z909,(R u37 Z1912 37),Z2856,Z3885⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3997,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,(R u71 Z1169 71),Z2344,Z3257⟩,⟨⟨(R (R Z487 u73 73) u90 90),(R Z4106 u107 107),(R (R Z487 u73 73) u90 90),(R (R Z487 u73 73) u90 90)⟩,Z1471,(R (R Z2589 u113 113) u122 122),Z3524⟩,⟨(R u71 Z748 71),Z1728,Z2757,Z3776⟩,⟨Z961,(R u101 (R u71 Z1988 71) 101),Z2908,(R Z3923 u107 107)⟩⟩,⟨⟨⟨Z247,Z4034,Z247,Z247⟩,Z1202,Z2386,(R Z3313 u96 96)⟩,⟨⟨Z574,Z4124,Z574,Z574⟩,Z1510,Z2648,Z3610⟩,⟨Z788,Z1818,Z2784,Z3827⟩,⟨Z1015,Z2057,(R u57 Z2951 57),Z3940⟩⟩,⟨⟨⟨(R u71 Z327 71),Z4054,(R u71 Z327 71),(R u71 Z327 71)⟩,(R u57 Z1254 57),Z2446,Z3339⟩,⟨⟨(R (R (R Z651 u69 69) u73 73) u109 109),Z4148,(R (R (R Z651 u69 69) u73 73) u109 109),(R (R (R Z651 u69 69) u73 73) u109 109)⟩,(R (R Z1548 u90 90) u96 96),Z2666,Z3656⟩,⟨Z868,Z1865,Z2811,Z3863⟩,⟨Z1060,Z2195,(R (R Z3099 u122 122) u123 123),Z3959⟩⟩⟩,⟨⟨⟨⟨(R u65 Z68 65),Z3983,(R u65 Z68 65),(R u65 Z68 65)⟩,(R u7 Z1135 7),Z2268,(R (R Z3205 u122 122) u125 125)⟩,⟨⟨Z386,(R Z4077 u96 96),Z386,Z386⟩,(R u28 (R u26 Z1406 26) 28),(R u57 Z2503 57),Z3467⟩,⟨(R u7 Z714 7),(R Z1603 u96 96),Z2696,Z3750⟩,⟨(R Z916 u90 90),(R u101 Z1932 101),Z2869,Z3897⟩⟩,⟨⟨⟨Z161,(R Z4002 u96 96),Z161,Z161⟩,(R u71 Z1175 71),(R u106 Z2366 106),(R (R Z3263 u123 123) u125 125)⟩,⟨⟨Z503,Z4110,Z503,Z503⟩,(R (R Z1496 u89 89) u125 125),Z2594,Z3534⟩,⟨Z762,(R u106 Z1752 106),Z2765,Z3783⟩,⟨Z969,Z2011,(R u57 Z2916 57),Z3928⟩⟩,⟨⟨⟨Z284,Z4040,Z284,Z284⟩,Z1212,Z2394,Z3317⟩,⟨⟨Z594,Z4128,Z594,Z594⟩,Z1514,Z2652,Z3615⟩,⟨Z799,Z1831,Z2793,Z3831⟩,⟨(R Z1021 u92 92),(R u106 (R u105 Z2144 105) 106),(R u57 Z3001 57),(R Z3945 u96 96)⟩⟩,⟨⟨⟨Z334,Z4059,Z334,Z334⟩,(R u26 Z1313 26),(R Z2458 u64 64),Z3372⟩,⟨⟨Z659,Z4152,Z659,Z659⟩,Z1557,Z2678,Z3665⟩,⟨Z877,Z1869,Z2824,Z3873⟩,⟨(R Z1072 u69 69),Z2229,(R (R Z3103 u92 92) u123 123),Z3964⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z22 65),Z3970,(R u65 Z22 65),(R u65 Z22 65)⟩,Z1100,Z2240,(R u57 Z3112 57)⟩,⟨⟨(R u7 Z344 7),Z4064,(R u7 Z344 7),(R u7 Z344 7)⟩,(R (R (R Z1390 u89 89) u92 92) u123 123),Z2475,Z3385⟩,⟨⟨Z681,Z4157,Z681,Z681⟩,Z1569,Z2684,Z3716⟩,⟨Z887,(R u101 Z1892 101),Z2837,Z3878⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3989,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,(R u7 Z1148 7),(R u37 Z2291 37),(R Z3232 u64 64)⟩,⟨⟨Z441,Z4091,Z441,Z441⟩,(R u28 Z1411 28),Z2564,Z3501⟩,⟨(R u7 Z725 7),(R u28 Z1623 28),(R u101 Z2729 101),Z3759⟩,⟨Z944,(R u101 Z1938 101),(R Z2884 u64 64),Z3902⟩⟩,⟨⟨⟨Z181,Z4010,Z181,Z181⟩,Z1193,(R u106 Z2373 106),Z3296⟩,⟨⟨(R (R Z541 u73 73) u107 107),(R Z4117 u107 107),(R (R Z541 u73 73) u107 107),(R (R Z541 u73 73) u107 107)⟩,(R u26 Z1501 26),(R (R Z2641 u113 113) u123 123),Z3566⟩,⟨Z773,(R u106 Z1758 106),Z2770,Z3791⟩,⟨Z997,Z2029,(R u57 Z2923 57),Z3933⟩⟩,⟨⟨⟨(R Z296 u69 69),Z4046,(R Z296 u69 69),(R Z296 u69 69)⟩,Z1227,(R (R Z2430 u107 107) u109 109),Z3323⟩,⟨⟨Z599,(R Z4141 u107 107),Z599,Z599⟩,(R u26 Z1519 26),Z2659,Z3620⟩,⟨(R u1 Z823 1),Z1844,Z2798,Z3841⟩,⟨(R Z1046 u5 5),(R u106 Z2156 106),(R u57 Z3012 57),(R Z3952 u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z3975,(R u1 Z39 1),(R u1 Z39 1)⟩,Z1121,(R u106 Z2261 106),Z3158⟩,⟨⟨(R u71 Z363 71),(R Z4069 u96 96),(R u71 Z363 71),(R u71 Z363 71)⟩,(R u28 (R u26 Z1395 26) 28),Z2485,Z3395⟩,⟨⟨Z700,Z4161,Z700,Z700⟩,Z1591,Z2688,Z3722⟩,⟨Z902,(R u37 Z1906 37),Z2847,Z3882⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3994,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,(R u71 Z1163 71),Z2333,(R Z3236 u64 64)⟩,⟨⟨(R u106 Z479 106),Z4099,(R u106 Z479 106),(R u106 Z479 106)⟩,Z1468,Z2579,Z3515⟩,⟨(R u71 Z742 71),(R u37 (R u1 Z1678 1) 37),Z2753,Z3763⟩,⟨Z952,(R u37 (R u7 Z1971 7) 37),Z2900,(R Z3909 u96 96)⟩⟩,⟨⟨⟨Z186,Z4014,Z186,Z186⟩,Z1198,Z2382,Z3304⟩,⟨⟨(R u28 Z554 28),Z4121,(R u28 Z554 28),(R u28 Z554 28)⟩,(R u26 Z1506 26),(R Z2645 u123 123),Z3591⟩,⟨Z778,(R (R Z1813 u97 97) u107 107),Z2780,Z3823⟩,⟨Z1008,Z2054,(R u57 Z2947 57),Z3937⟩⟩,⟨⟨⟨(R u71 Z319 71),(R Z4050 u96 96),(R u71 Z319 71),(R u71 Z319 71)⟩,(R u57 (R u26 Z1244 26) 57),Z2439,Z3331⟩,⟨⟨(R Z621 u5 5),(R Z4145 u107 107),(R Z621 u5 5),(R Z621 u5 5)⟩,Z1536,Z2663,Z3652⟩,⟨(R u65 Z849 65),Z1860,Z2806,Z3860⟩,⟨Z1054,(R Z2191 u41 41),Z3052,Z3956⟩⟩⟩,⟨⟨⟨⟨(R u65 Z64 65),Z3979,(R u65 Z64 65),(R u65 Z64 65)⟩,Z1126,(R u106 Z2265 106),(R Z3182 u64 64)⟩,⟨⟨(R u71 Z368 71),(R Z4074 u96 96),(R u71 Z368 71),(R u71 Z368 71)⟩,(R u28 Z1400 28),(R u57 Z2493 57),Z3443⟩,⟨⟨Z705,Z4165,Z705,Z705⟩,Z1597,Z2692,Z3739⟩,⟨(R Z912 u90 90),(R u37 Z1913 37),Z2857,Z3886⟩⟩,⟨⟨⟨Z141,Z3998,Z141,Z141⟩,(R u71 Z1171 71),Z2345,(R (R Z3258 u123 123) u125 125)⟩,⟨⟨Z493,Z4107,Z493,Z493⟩,Z1472,(R Z2590 u113 113),Z3525⟩,⟨(R u71 Z749 71),(R Z1734 u42 42),Z2758,Z3778⟩,⟨Z964,(R u101 (R u71 Z1997 71) 101),Z2909,(R Z3924 u107 107)⟩⟩,⟨⟨⟨Z267,(R Z4035 u96 96),Z267,Z267⟩,Z1203,Z2388,(R Z3314 u96 96)⟩,⟨⟨Z576,Z4125,Z576,Z576⟩,(R u26 Z1511 26),Z2649,Z3612⟩,⟨Z791,Z1819,Z2786,Z3828⟩,⟨(R Z1017 u92 92),Z2058,(R u57 (R u26 Z2953 26) 57),Z3941⟩⟩,⟨⟨⟨(R u71 Z330 71),Z4055,(R u71 Z330 71),(R u71 Z330 71)⟩,(R u28 (R u26 Z1290 26) 28),Z2450,Z3341⟩,⟨⟨Z652,Z4149,Z652,Z652⟩,(R (R Z1549 u90 90) u96 96),Z2675,Z3658⟩,⟨(R u26 Z869 26),Z1866,Z2813,Z3864⟩,⟨Z1062,(R Z2196 u41 41),(R (R (R Z3100 u92 92) u122 122) u123 123),Z3960⟩⟩⟩,⟨⟨⟨⟨(R u65 Z69 65),(R Z3984 u96 96),(R u65 Z69 65),(R u65 Z69 65)⟩,(R u7 Z1137 7),Z2269,(R (R Z3206 u122 122) u125 125)⟩,⟨⟨(R u1 Z389 1),(R Z4078 u96 96),(R u1 Z389 1),(R u1 Z389 1)⟩,(R u28 (R u26 Z1407 26) 28),Z2541,Z3469⟩,⟨(R u7 Z716 7),(R Z1604 u96 96),Z2700,Z3752⟩,⟨Z917,(R u101 Z1933 101),Z2875,Z3898⟩⟩,⟨⟨⟨Z162,Z4003,Z162,Z162⟩,Z1182,(R u106 Z2367 106),Z3291⟩,⟨⟨Z506,Z4111,Z506,Z506⟩,(R Z1497 u125 125),Z2615,Z3545⟩,⟨Z765,(R u106 Z1753 106),Z2766,Z3784⟩,⟨Z970,Z2022,(R u57 Z2918 57),Z3929⟩⟩,⟨⟨⟨Z285,(R Z4042 u107 107),Z285,Z285⟩,Z1215,Z2401,Z3318⟩,⟨⟨(R Z595 u92 92),Z4129,(R Z595 u92 92),(R Z595 u92 92)⟩,Z1515,Z2653,Z3616⟩,⟨Z802,Z1839,Z2794,Z3832⟩,⟨(R Z1022 u92 92),(R u106 (R u105 Z2147 105) 106),(R u57 Z3002 57),Z3946⟩⟩,⟨⟨⟨(R u7 Z338 7),Z4060,(R u7 Z338 7),(R u7 Z338 7)⟩,Z1341,(R Z2459 u64 64),Z3375⟩,⟨⟨Z665,Z4153,Z665,Z665⟩,Z1560,Z2680,Z3666⟩,⟨(R u26 Z879 26),Z1870,Z2829,Z3874⟩,⟨(R Z1073 u69 69),Z2230,(R (R Z3104 u92 92) u122 122),(R Z3965 u96 96)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
