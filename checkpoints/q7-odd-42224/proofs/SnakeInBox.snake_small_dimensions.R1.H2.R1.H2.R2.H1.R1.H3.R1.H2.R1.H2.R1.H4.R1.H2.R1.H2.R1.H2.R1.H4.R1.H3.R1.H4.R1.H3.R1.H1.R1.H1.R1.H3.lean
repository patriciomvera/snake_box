import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1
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
private def s2266286 : Store4 := (node (node (node (node (node (node (lf 141839281831940) (lf 3506535) (lf 141839281831940) (lf 141839281831940)) (lf 6644097059) (lf 69823216705567) (lf 62129454243913)) (node (lf 148437157003280) (lf 128105521160359) (lf 15436792007) (lf 7583965233)) (node (lf 100615582834835) (lf 16040452267) (lf 712787) (lf 3260675)) (node (lf 121506572181645) (lf 855785096552431766) (lf 69825364418591) (lf 3424565))) (node (node (node (lf 10000343173) (lf 3391859) (lf 10000343173) (lf 10000343173)) (lf 368677) (lf 140200551866551) (lf 7315742763)) (node (lf 11879456905) (lf 58827831861283) (lf 8560226109437932765320) (lf 974899)) (node (lf 1261025489527685140) (lf 62126769446929) (lf 12618104422856248573974) (lf 3195149)) (node (lf 6375858207) (lf 94905178124558541550665770) (lf 1144036915530088606) (lf 3547567))) (node (node (node (lf 40134926016521) (lf 1245208) (lf 40134926016521) (lf 40134926016521)) (lf 56628540137507) (lf 106115691421881) (lf 132507057873069)) (node (lf 1677893651) (lf 59927477755949) (lf 6241755149) (lf 8523833435)) (node (lf 7969822190145161576584) (lf 132503030800529) (lf 119311374549144) (lf 3490073)) (node (lf 35736342749209) (lf 4094124077) (lf 1013431976446263456) (lf 3375445))) (node (node (node (lf 24740957921293) (lf 1523770) (lf 24740957921293) (lf 24740957921293)) (lf 57727112241189) (lf 5167980613) (lf 132507192090855)) (node (lf 85772108734610) (lf 3288719403) (lf 62128917192721) (lf 17114710238)) (node (lf 102815008776339) (lf 1387141673934684180) (lf 6241755165) (lf 3309863)) (node (lf 123705863954585) (lf 12684992669) (lf 108203214782563847118798918) (lf 3277151)))) (node (node (node (node (lf 10872832132) (lf 3178861) (lf 10872832132) (lf 10872832132)) (lf 11476983971) (lf 96114251522628260181950494) (lf 7584161833)) (node (lf 11678236816) (lf 6789194545579406164104) (lf 57729259986953) (lf 132507192107185)) (node (lf 118209782161559) (lf 1450033) (lf 5839151123) (lf 3350935)) (node (lf 8117414157133615939724) (lf 855785096552431766) (lf 140202833862875) (lf 3359031))) (node (node (node (lf 11074117765) (lf 3277175) (lf 11074117765) (lf 11074117765)) (lf 95119098552453) (lf 140200551833759) (lf 16040943787)) (node (lf 14027202705) (lf 129204361732267) (lf 181426532859980) (lf 811091)) (node (lf 101715094462613) (lf 132503030849709) (lf 122060287959238) (lf 3211535)) (node (lf 12819112095) (lf 105016045559979) (lf 6510321697) (lf 3342663))) (node (node (node (lf 9740205152083120300036) (lf 131951865233436) (lf 9740205152083120300036) (lf 9740205152083120300036)) (lf 100616656707747) (lf 106115691389089) (lf 132507057627309)) (node (lf 15944596496389) (lf 90673421238059478307602444) (lf 15906513101) (lf 1941725)) (node (lf 32437539397651) (lf 450611) (lf 6241869851) (lf 3277083)) (node (lf 53328528777241) (lf 4362575901) (lf 811043) (lf 3490133))) (node (node (node (lf 9887797121270329483268) (lf 131954818023496) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 10920688686960707141640) (lf 5167947781) (lf 132507192058031)) (node (lf 1237015) (lf 3154468903) (lf 114912724066449) (lf 8523751521)) (node (lf 981886983952629915) (lf 65425170161687) (lf 14832853149) (lf 3457321)) (node (lf 123705863938201) (lf 35738356244527) (lf 108203214782563297027211302) (lf 3440993)))) (node (node (node (node (lf 2483101701) (lf 3285391) (lf 2483101701) (lf 2483101701)) (lf 2751766563) (lf 140200686117051) (lf 132506789404841)) (node (lf 3288473613) (lf 8560118009301034123400) (lf 12101532530700077006856) (lf 1085498367919587536)) (node (lf 118209782210711) (lf 35737416605737) (lf 186922480205844) (lf 3522821)) (node (lf 2214846491) (lf 101717107875993) (lf 140202833862815) (lf 3359035))) (node (node (node (lf 13221798021) (lf 3416479) (lf 13221798021) (lf 13221798021)) (lf 94569275629700) (lf 1581121) (lf 62129722712109)) (node (lf 1812127763) (lf 129205167055019) (lf 15705260236) (lf 8523800679)) (node (lf 119307280507017) (lf 106114751766697) (lf 999917878962077846) (lf 3326223)) (node (lf 14966579355) (lf 104466222637210) (lf 123710025212065) (lf 3490121))) (node (node (node (lf 110511187370117) (lf 102266124582956) (lf 110511187370117) (lf 110511187370117)) (lf 127005875314855) (lf 7121298999747529801888) (lf 62129856929895)) (node (lf 1677893637) (lf 103915460010125) (lf 13758931085) (lf 2089087)) (node (lf 10404368998033204142098) (lf 3959873587) (lf 14967070875) (lf 3440927)) (node (lf 53330676293657) (lf 106115557187741) (lf 7315431461) (lf 3424599))) (node (node (node (lf 95118293049477) (lf 1835104) (lf 95118293049477) (lf 95118293049477)) (lf 10920940892388331913224) (lf 13691822212) (lf 140203773452463)) (node (lf 30238650343447) (lf 7449600047) (lf 132506252353737) (lf 211114689167456)) (node (lf 85837127663781805736280084) (lf 11437512784544503578646) (lf 14832738461) (lf 3309867)) (node (lf 106113677861009) (lf 35738356211743) (lf 130857454854310) (lf 3391845)))) (node (node (node (node (lf 2483200005) (lf 3441009) (lf 2483200005) (lf 2483200005)) (lf 3020234789) (lf 140200686117039) (lf 131957033582760)) (node (lf 10805715085) (lf 32438613270563) (lf 119310502109321) (lf 1085497268139327664)) (node (lf 963870386419851410) (lf 62126769446957) (lf 12618104422856248672326) (lf 3227913)) (node (lf 4228112411) (lf 101717040758936) (lf 140202699579551) (lf 3277119))) (node (node (node (lf 40133852209157) (lf 3441023) (lf 40133852209157) (lf 40133852209157)) (lf 30239724216359) (lf 4362575921) (lf 62129722466349)) (node (lf 10403111059) (lf 1053944579064422562) (lf 6241755205) (lf 7986798647)) (node (lf 6789122479188201341064) (lf 132504104607917) (lf 119311441666201) (lf 3277079)) (node (lf 1318945) (lf 1548349) (lf 123709622460577) (lf 3260747))) (node (node (node (lf 110512261243017) (lf 102266795671606) (lf 110512261243017) (lf 110512261243017)) (lf 1035923583082487970) (lf 869299194036617376) (lf 69826438291503)) (node (lf 237589) (lf 8707709976289488486540) (lf 8707854109071898083468) (lf 8523735103)) (node (lf 120407194837147) (lf 1387141673934684180) (lf 53332555816989) (lf 3522851)) (node (lf 88521357631641) (lf 12685107357) (lf 1603340847549022244) (lf 3359067))) (node (node (node (lf 918820095555379332) (lf 2080894) (lf 918820095555379332) (lf 918820095555379332)) (lf 128104447402149) (lf 179227241021511) (lf 1144045712696983726)) (node (lf 47832446984211) (lf 12819243183) (lf 1080987069898653896) (lf 3187075)) (node (lf 103914386186381) (lf 105015777091751) (lf 69825498701915) (lf 3359023)) (node (lf 7084274890716363292816) (lf 34638576148527) (lf 1908841) (lf 3539301))))) (node (node (node (node (node (lf 1204357) (lf 3539303) (lf 1204357) (lf 1204357)) (lf 87650737709102135901454371) (lf 69823216672815) (lf 62129454243881)) (node (lf 1302673) (lf 128105521160357) (lf 1646665) (lf 111225344864161882050265136)) (node (lf 118207768879251) (lf 12819226791) (lf 745555) (lf 3285391)) (node (lf 6936696433977169445004) (lf 104465954168998) (lf 12913153249393756520478) (lf 3473717))) (node (node (node (lf 11074084997) (lf 3539315) (lf 11074084997) (lf 11074084997)) (lf 3020201989) (lf 140200551866543) (lf 109412288176133265261609002)) (node (lf 14026940553) (lf 10994736874783114616866) (lf 8560262138234951729288) (lf 1007715)) (node (lf 1261021641035644936) (lf 91882494582086001678942224) (lf 122610110881991) (lf 3244301)) (node (lf 86441664369572614550798358) (lf 94905178124558541550665754) (lf 1843297) (lf 3211591))) (node (node (node (lf 40134926082057) (lf 94568469331996) (lf 40134926082057) (lf 40134926082057)) (lf 56628540203047) (lf 106115691421873) (lf 15906726061)) (node (lf 1946329107) (lf 90671650296583557193433100) (lf 7315496973) (lf 8523833403)) (node (lf 7969822190145161560200) (lf 132504104607889) (lf 123159866572952) (lf 3522841)) (node (lf 53330676293663) (lf 4094124061) (lf 1013430876934635680) (lf 3391829))) (node (node (node (lf 24740957888517) (lf 131954281152576) (lf 24740957888517) (lf 24740957888517)) (lf 26940786663433) (lf 598085) (lf 140203907735787)) (node (lf 83572884127876) (lf 3288719399) (lf 12396716473473078755344) (lf 17114710206)) (node (lf 120409073901723) (lf 169328817504276) (lf 12839366271999406604316) (lf 3326247)) (node (lf 123708011454623) (lf 864795044787617948) (lf 108203214782563847118798886) (lf 3318163)))) (node (node (node (node (lf 1089541) (lf 3244397) (lf 1089541) (lf 1089541)) (lf 93469629776035) (lf 106115691405495) (lf 7047028777)) (node (lf 1187857) (lf 8560118009301034123428) (lf 12101532530700077023300) (lf 132507191877809)) (node (lf 100615985488019) (lf 26941189365801) (lf 5570600981) (lf 3449251)) (node (lf 8117414155484147122316) (lf 104465886920854) (lf 123710025195679) (lf 3408183))) (node (node (node (lf 13221601413) (lf 3449251) (lf 13221601413) (lf 13221601413)) (lf 94569275629730) (lf 7084410014100092207262) (lf 130857723322538)) (node (lf 7674638256168252833928) (lf 102815948431523) (lf 1794253) (lf 811059)) (node (lf 119307280507029) (lf 106114751783081) (lf 999917878962077846) (lf 3244303)) (node (lf 14966595743) (lf 105015911211163) (lf 12986944728738600452128) (lf 3375433))) (node (node (node (lf 92918464454789) (lf 1277980) (lf 92918464454789) (lf 92918464454789)) (lf 127004935774371) (lf 106115557171377) (lf 15906480301)) (node (lf 1946361877) (lf 130304007577771) (lf 14027432077) (lf 1941693)) (node (lf 50031738724379) (lf 483379) (lf 104576584825608357357961242) (lf 3326235)) (node (lf 35736342732817) (lf 35738221912093) (lf 7181492323) (lf 3539285))) (node (node (node (lf 95117487743109) (lf 1638472) (lf 95117487743109) (lf 95117487743109)) (lf 10920940892388331929636) (lf 565253) (lf 140203907735727)) (node (lf 17044108140563) (lf 4228243499) (lf 132506252353741) (lf 8523751489)) (node (lf 981886983952621714) (lf 65424633159703) (lf 15101305037) (lf 3522857)) (node (lf 106113677893777) (lf 35738356244511) (lf 131407277777095) (lf 3490145)))) (node (node (node (node (lf 4630585349) (lf 3309935) (lf 4630585349) (lf 4630585349)) (lf 3020202019) (lf 106115691372719) (lf 128108608430249)) (node (lf 2214731785) (lf 8560118009301034107016) (lf 119311039013063) (lf 1085498367919587504)) (node (lf 819742003801809042) (lf 26941055115281) (lf 1531274456344330260) (lf 3547567)) (node (lf 2214846487) (lf 106115288604825) (lf 140202699612375) (lf 3440955))) (node (node (node (lf 7231862348606289805445) (lf 3359103) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 1368103) (lf 4362592317) (lf 7315742765)) (node (lf 82814444134824463330082835) (lf 837765199746654370) (lf 1679437) (lf 8523800663)) (node (lf 88520954912905) (lf 97318390276241) (lf 122060220711062) (lf 3358995)) (node (lf 12819095703) (lf 855787295844155546) (lf 123710025179345) (lf 3162443))) (node (node (node (lf 92919001391241) (lf 105564659515436) (lf 92919001391241) (lf 92919001391241)) (lf 127005875298467) (lf 869299194305118384) (lf 69826572574823)) (node (lf 204821) (lf 130303739076749) (lf 15906611405) (lf 8523833455)) (node (lf 10404369013426501148690) (lf 3691405331) (lf 122060556427418) (lf 3178785)) (node (lf 53330676293649) (lf 12953559227) (lf 1603340847951921220) (lf 3473751))) (node (node (node (lf 112710479093893) (lf 1884262) (lf 112710479093893) (lf 112710479093893)) (lf 97318121824421) (lf 1630279) (lf 1080995317913796782)) (node (lf 47830836387863) (lf 91277957943850287122169894) (lf 123709085524113) (lf 1729451533659799616)) (node (lf 85837127663780156267462668) (lf 11437512780695877238806) (lf 1008927827197264028) (lf 3440941)) (node (lf 123705863905425) (lf 69823350956087) (lf 1071984270166769830) (lf 3424613)))) (node (node (node (node (lf 4630814725) (lf 3457393) (lf 4630814725) (lf 4630814725)) (lf 2751766533) (lf 140200686117023) (lf 128108541313192)) (node (lf 11879456909) (lf 58827831877675) (lf 128107668971721) (lf 1007735)) (node (lf 1253401) (lf 35737416572945) (lf 12617996332616565440534) (lf 3293449)) (node (lf 6375596059) (lf 105565532782744) (lf 1008928926708973726) (lf 3350935))) (node (node (node (lf 40134925950981) (lf 3211649) (lf 40134925950981) (lf 40134925950981)) (lf 56628003282983) (lf 4362575905) (lf 7315497005)) (node (lf 84672462880915) (lf 1417261) (lf 7315497029) (lf 7986667575)) (node (lf 7969714099905612644488) (lf 132503030833297) (lf 123709622395033) (lf 3375385)) (node (lf 18144022470681) (lf 4362575931) (lf 1013431976714764496) (lf 3293515))) (node (node (node (lf 756688309946753156) (lf 1490998) (lf 756688309946753156) (lf 756688309946753156)) (lf 1035927981531652258) (lf 869298094524989600) (lf 13503521126143666995246)) (node (lf 172037) (lf 8707709974640019669132) (lf 1712209) (lf 8523604031)) (node (lf 102814874558611) (lf 169328817618980) (lf 6241869853) (lf 3211559)) (node (lf 106113677910173) (lf 106115557073053) (lf 1603340847951675428) (lf 3244381))) (node (node (lf 918828891648401540) (lf 101716705222823) (lf 127008023060679) (lf 1974385)) (node (lf 47832447049751) (lf 16040468655) (lf 1008921229187940496) (lf 3195139)) (node (lf 121506572230797) (lf 105015777091735) (lf 69825498701911) (lf 3178801)) (node (lf 8264866511433774596240) (lf 34638576148511) (lf 7584161895) (lf 3359079))))) (node (node (node (node (node (lf 1335429) (lf 3359083) (lf 1335429) (lf 1335429)) (lf 11208532131) (lf 69823216672799) (lf 57731273269289)) (node (lf 1433745) (lf 128105521225897) (lf 40136939708425) (lf 132507192107241)) (node (lf 100615985504407) (lf 16040452263) (lf 679955) (lf 3293443)) (node (lf 8117288054694580748428) (lf 104465954168982) (lf 12913288357382577635358) (lf 3506485))) (node (node (node (lf 13221568645) (lf 3228023) (lf 13221568645) (lf 13221568645)) (lf 303109) (lf 140200551866527) (lf 16040960235)) (node (lf 11879587985) (lf 10994736881380318601250) (lf 8560262142083443769480) (lf 1007699)) (node (lf 1261025489527668744) (lf 97318524526761) (lf 122610110881943) (lf 3293453)) (node (lf 10805829787) (lf 94905178115550791936065562) (lf 53332690051105) (lf 3227975))) (node (node (node (lf 9740061028098951421956) (lf 102265050841116) (lf 9740061028098951421956) (lf 9740061028098951421956)) (lf 10847144907794660253730) (lf 106115691421857) (lf 16175177933)) (node (lf 1946329107) (lf 90673421238059478307651620) (lf 14027432133) (lf 8255266875)) (node (lf 1269787) (lf 7084346957107568115856) (lf 1794139) (lf 3195163)) (node (lf 18143888220177) (lf 33539064438813) (lf 843875) (lf 3424597))) (node (node (node (lf 42334217805837) (lf 1572928) (lf 42334217805837) (lf 42334217805837)) (lf 57727112241161) (lf 4899512325) (lf 132507192090799)) (node (lf 85771907383428) (lf 4228259887) (lf 123709085556937) (lf 17114579134)) (node (lf 120409073868947) (lf 1499191) (lf 15101305051) (lf 3375401)) (node (lf 88521223381137) (lf 1564735) (lf 108202919607636519910162470) (lf 3342687)))) (node (node (node (node (lf 872488965) (lf 3309933) (lf 872488965) (lf 872488965)) (lf 1351717) (lf 106115691405487) (lf 62129453998121)) (node (lf 1140957193) (lf 8560081976655523119240) (lf 99135754491495030974873608) (lf 132507057856721)) (node (lf 118208171532435) (lf 35737416622125) (lf 186923151409220) (lf 3482023)) (node (lf 8117414157133615890572) (lf 106115288719529) (lf 140202833862871) (lf 3506487))) (node (node (node (lf 11074183301) (lf 3187075) (lf 11074183301) (lf 11074183301)) (lf 92370051022980) (lf 9371810785588483047582) (lf 1941613)) (node (lf 1204243) (lf 129204227498147) (lf 1925325) (lf 679987)) (node (lf 88520954929289) (lf 132503030849705) (lf 122060287959190) (lf 3260687)) (node (lf 10671579287) (lf 855787295844155546) (lf 123710025212121) (lf 3408201))) (node (node (node (lf 110510650499205) (lf 139648446742556) (lf 110510650499205) (lf 110510650499205)) (lf 100617059377319) (lf 106115557105825) (lf 1080994218401956012)) (node (lf 1946361877) (lf 130303739125925) (lf 14832738501) (lf 1810621)) (node (lf 32437673615379) (lf 417827) (lf 14967087323) (lf 3490077)) (node (lf 53330676293661) (lf 4094009373) (lf 6913024035) (lf 3359063))) (node (node (node (lf 95118293082253) (lf 131955757547606) (lf 95118293082253) (lf 95118293082253)) (lf 89464347790445215167578120) (lf 112713432342661) (lf 140203773485287)) (node (lf 30238247673875) (lf 4228243495) (lf 123709085556881) (lf 8523620417)) (node (lf 1286173) (lf 11437260579116744491030) (lf 123709890863261) (lf 3195179)) (node (lf 123705863938193) (lf 69823350956091) (lf 131407143297191) (lf 3514795)))) (node (node (node (node (lf 2483134469) (lf 3342703) (lf 2483134469) (lf 2483134469)) (lf 303139) (lf 106115691372703) (lf 132506789159081)) (node (lf 3288473609) (lf 1400875) (lf 128107132035271) (lf 1085498367919390896)) (node (lf 963857191877664914) (lf 62125695672361) (lf 186923151294484) (lf 3178761)) (node (lf 4228128799) (lf 105565532897448) (lf 122610245099679) (lf 3473723))) (node (node (node (lf 1122313) (lf 3383707) (lf 1122313) (lf 1122313)) (lf 30239321546787) (lf 4362592305) (lf 7584194637)) (node (lf 10134659219) (lf 1053937981860438178) (lf 6241787981) (lf 8523800631)) (node (lf 119309428007061) (lf 132503030833321) (lf 123709622509769) (lf 3490067)) (node (lf 14966579351) (lf 103366643761306) (lf 123710025179297) (lf 3195211))) (node (node (node (lf 110511187435657) (lf 131952938975276) (lf 110511187435657) (lf 110511187435657)) (lf 127005875364007) (lf 869299194305118368) (lf 62129856897071)) (node (lf 1946329093) (lf 6936768500368374268044) (lf 14832738445) (lf 8523833407)) (node (lf 87421711769747) (lf 3959840803) (lf 1810525) (lf 3359011)) (node (lf 87046200935750735069642768) (lf 103916399599773) (lf 1603340847951921188) (lf 3490135))) (node (node (node (lf 112711552966797) (lf 1966192) (lf 112711552966797) (lf 112711552966797)) (lf 101716168335525) (lf 56630687899719) (lf 1144046262788374702)) (node (lf 47832447000599) (lf 11879702699) (lf 132505178546321) (lf 211113749512256)) (node (lf 85837127663781805736230924) (lf 11437512784544503480342) (lf 1826911) (lf 3457325)) (node (lf 123708011454617) (lf 69823350956079) (lf 127558852591782) (lf 3457381)))) (node (node (node (node (lf 78582687194285503361908741) (lf 3482023) (lf 78582687194285503361908741) (lf 78582687194285503361908741)) (lf 335909) (lf 105015911309487) (lf 131957033337000)) (node (lf 14026940557) (lf 32438747488291) (lf 8560262142083443769540) (lf 974947)) (node (lf 10330320810210796666888) (lf 62126769446953) (lf 12618104422856248672278) (lf 3326217)) (node (lf 4228112407) (lf 1531963) (lf 1144037465621479582) (lf 3408193))) (node (node (node (lf 22541666230281) (lf 3244417) (lf 22541666230281) (lf 22541666230281)) (lf 56628540153895) (lf 4362477601) (lf 13429734148749316948012)) (node (lf 1220629) (lf 59926672416811) (lf 5167947789) (lf 13798732086115580952630)) (node (lf 7969822190145161576596) (lf 106114751733905) (lf 123159866687688) (lf 3408153)) (node (lf 35736342749213) (lf 35738222026797) (lf 1013431976714764448) (lf 3342667))) (node (node (node (lf 900803498022609028) (lf 105565599039546) (lf 900803498022609028) (lf 900803498022609028)) (lf 1384489) (lf 1613893) (lf 13503584177088541573166)) (node (lf 86321931657363) (lf 8707709976289488437388) (lf 62128917192781) (lf 115457101795695841518534718)) (node (lf 120407060603027) (lf 169328817618964) (lf 6510321741) (lf 3227943)) (node (lf 123705863954589) (lf 12953559213) (lf 1892455) (lf 3277149))) (node (node (lf 918828892453707908) (lf 97318121824393) (lf 14362935495) (lf 62129856946257)) (node (lf 10256632915856673923090) (lf 11745452199) (lf 1080978823225868432) (lf 3227907)) (node (lf 121506840682637) (lf 101717107859607) (lf 53332690001951) (lf 3375413)) (node (lf 2617548835) (lf 69823216705591) (lf 7047274569) (lf 3408231))))) (node (node (node (node (node (lf 1335443) (lf 3441003) (lf 1335443) (lf 1335443)) (lf 11476967587) (lf 96114251527134608856825886) (lf 7584161865)) (node (lf 1433759) (lf 128105521160329) (lf 44535120453641) (lf 132507192107217)) (node (lf 118208171548823) (lf 16040583343) (lf 6107619411) (lf 3326211)) (node (lf 8117414157133615939732) (lf 101167352037526) (lf 123710025195735) (lf 3522869))) (node (node (node (lf 10000375941) (lf 3252619) (lf 10000375941) (lf 10000375941)) (lf 95119098552483) (lf 140200551833775) (lf 15906726059)) (node (lf 14027071633) (lf 102816082665643) (lf 8560262142083443753096) (lf 1007667)) (node (lf 84122774184073) (lf 106114751783085) (lf 122609976533143) (lf 3162383)) (node (lf 10805829783) (lf 94905178124557991190806554) (lf 6510338081) (lf 3260743))) (node (node (node (lf 9740205143287027277828) (lf 105563585773596) (lf 9740205143287027277828) (lf 9740205143287027277828)) (lf 10847144912193109418018) (lf 106115691389105) (lf 16175177901)) (node (lf 172051) (lf 90673421238057828838834188) (lf 14832771277) (lf 8255135803)) (node (lf 32437673631771) (lf 8855234388183685070992) (lf 6376104027) (lf 3244315)) (node (lf 35736342732825) (lf 4362575917) (lf 876643) (lf 3473749))) (node (node (node (lf 9887797112474236461060) (lf 139650862661696) (lf 9887797112474236461060) (lf 9887797112474236461060)) (lf 57727649128457) (lf 630853) (lf 140203907735783)) (node (lf 85772108734596) (lf 7449485359) (lf 132505178579145) (lf 140203706269886)) (node (lf 981871590655615122) (lf 34638307581975) (lf 123709890977949) (lf 3408169)) (node (lf 106113677893785) (lf 35738356244535) (lf 108203214755541699262988326) (lf 3408225)))) (node (node (node (node (lf 1409359877) (lf 3211631) (lf 1409359877) (lf 1409359877)) (lf 24741763391523) (lf 106115691405471) (lf 132506789404873)) (node (lf 2214731789) (lf 8560118005452542083208) (lf 12101532526851584983048) (lf 132507057660081)) (node (lf 118209782145171) (lf 62125695688745) (lf 186923151409172) (lf 3514795)) (node (lf 1302559) (lf 106115288719513) (lf 123710025162911) (lf 3522871))) (node (node (node (lf 13221666949) (lf 3219847) (lf 13221666949) (lf 13221666949)) (lf 94569074278532) (lf 9371806279240076607646) (lf 7584194667)) (node (lf 1543675923) (lf 129205167038635) (lf 1925339) (lf 13651140118577370775602)) (node (lf 101715094462601) (lf 132504104607919) (lf 118761685827734) (lf 3293455)) (node (lf 12819095707) (lf 104466222637226) (lf 123710025212113) (lf 3457353))) (node (node (node (lf 92919001325701) (lf 1376296) (lf 92919001325701) (lf 92919001325701)) (lf 127005338443943) (lf 106115288670369) (lf 1957999)) (node (lf 1677893637) (lf 130303739125901) (lf 15906480325) (lf 15839494332)) (node (lf 50029859659795) (lf 417811) (lf 14832853147) (lf 3522845)) (node (lf 53328528744465) (lf 106115557187757) (lf 7047241797) (lf 3408215))) (node (node (node (lf 112710479126669) (lf 1753174) (lf 112710479126669) (lf 112710479126669)) (lf 10920940888539839889416) (lf 13691846853) (lf 140203773485231)) (node (lf 47830433718291) (lf 7449468967) (lf 132505178579089) (lf 7584096321)) (node (lf 15944730714125) (lf 11437512784544503578662) (lf 15101304989) (lf 3244331)) (node (lf 123708011454621) (lf 35738356211759) (lf 130857454854342) (lf 3375461)))) (node (node (node (node (lf 4630618117) (lf 3408241) (lf 4630618117) (lf 4630618117)) (lf 3020234789) (lf 140200686117047) (lf 131957033582792)) (node (lf 5435957257) (lf 32438747504683) (lf 128107668906183) (lf 1085498367650955440)) (node (lf 963870386419859607) (lf 35737416605713) (lf 1761367) (lf 3211529)) (node (lf 2080595991) (lf 105565532897432) (lf 140202699612319) (lf 3522875))) (node (node (node (lf 22541666164741) (lf 3408255) (lf 22541666164741) (lf 22541666164741)) (lf 56627600613411) (lf 4362592289) (lf 7584194605)) (node (lf 10403094675) (lf 1053944579064430763) (lf 7315529805) (lf 7986798679)) (node (lf 119309428007049) (lf 106114751766673) (lf 123709622509721) (lf 3211543)) (node (lf 14966841503) (lf 104466155389082) (lf 123709890961617) (lf 3244363))) (node (node (node (lf 110512261177481) (lf 1409068) (lf 110512261177481) (lf 110512261177481)) (lf 819750800968704162) (lf 869299194305052832) (lf 69826438324327)) (node (lf 1946329093) (lf 8707709976289488486564) (lf 15906480269) (lf 8523735135)) (node (lf 102815008792731) (lf 3959840787) (lf 6510321755) (lf 3457315)) (node (lf 87046201075363972919820304) (lf 12685107373) (lf 1603338648525766692) (lf 3539287))) (node (node (node (lf 774704907479523460) (lf 139654083887216) (lf 774704907479523460) (lf 774704907479523460)) (lf 92919941079177) (lf 179226167279687) (lf 1144046262788341934)) (node (lf 30238650327059) (lf 11879702695) (lf 132506252353681) (lf 3162371)) (node (lf 121506840682651) (lf 93696104730988573316399126) (lf 53332690034775) (lf 3522861)) (node (lf 123708011454609) (lf 69823350956063) (lf 130857387475110) (lf 3506533)))) (node (node (node (node (lf 9463472261) (lf 3359091) (lf 9463472261) (lf 9463472261)) (lf 2751766533) (lf 105015911309471) (lf 1925227)) (node (lf 10805715081) (lf 58827831894059) (lf 7969930299079227113608) (lf 974931)) (node (lf 10330320810210796666888) (lf 62125695639569) (lf 12618104419007622332438) (lf 3178765)) (node (lf 6375596055) (lf 67624193450027) (lf 1144037465621446814) (lf 3440961))) (node (node (node (lf 40133852274697) (lf 3277185) (lf 40133852274697) (lf 40133852274697)) (lf 30239724199971) (lf 11806208975238779502624) (lf 16175177963)) (node (lf 1677893651) (lf 59926403964941) (lf 7315628109) (lf 8523833451)) (node (lf 7969822186296669536392) (lf 132504104607913) (lf 123159866687640) (lf 3424537)) (node (lf 53328528793629) (lf 35738222026781) (lf 1013431976714698912) (lf 3342673))) (node (node (node (lf 1155085) (lf 131953878499386) (lf 1155085) (lf 1155085)) (lf 22542605918217) (lf 5167980613) (lf 13503584176538450182190)) (node (lf 86321931657349) (lf 1433647) (lf 62128917192777) (lf 140203773386943)) (node (lf 120409073885339) (lf 169328146415636) (lf 6510321693) (lf 3260711)) (node (lf 106113677910169) (lf 12953559197) (lf 57731273252903) (lf 3211615))) (node (node (lf 385041) (lf 101716168335497) (lf 15436677319) (lf 62129856946225)) (node (lf 10256777044239291965458) (lf 12819226795) (lf 1080987069898653840) (lf 3252619)) (node (lf 103914386137229) (lf 105015642742935) (lf 69825364451415) (lf 3391797)) (node (lf 2886000675) (lf 69823216705583) (lf 7047274537) (lf 3457383))))))
set_option maxRecDepth 524288 in
private def p2266286 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xd244b74a258a9e0ec244fc4f5113d288e03681829443192434a4a1f87ca115a50ec60f0cce1a5a50dc39308b528664838089064e115a50bc47b0a5128561af876904d5284e0d980ba8a171aa428585d69423040c2964a0f8a02143a506c385070604144804a0b849a0e0a504c6970d32134c31284b0940f00b40724a0583660222501c54d0a51280626684c70939233e22a845b0366233a4ffc415082602224fec349114127ee19e88ce93f3109c214808893ef13cc2e049f5821205024f9c053015527ae4f585d893e30f441d849ef8a02147a4f6c6a10d3e273a4f5c45d094d27a631482b493cf089c15582d493cb089c12582ab0415278e12786690be127861a089df80ae0a424eec6670c1e17c24edc5070aee14624ebc06d13ad2766496893513af07940c646f7905a1bdc00049d580b20a4238cc8270e31274e33385ee91a70e3446949d18662114a4e7c35d139b22a428749cb89aa01e23dec7bd0951272606989c0938f08743048270938b08cc1c549c38b8a17fc3d9899d0ba92706092877f06b926fe1a583bb06b926f61a4837293770e1c1c2830311a926e628084630a221fd42e949b78d4a143a4dac0f101da223a4d9c21d11c1266e231899a93630d7c468c6ad0a1d1da64688768935f03d435d8370875b055c1d649ad88ea179a3bdc337064e02223a1c77b01011c4e38987428e531ca404049ab8efe04924d4c475134f17142f049a5911a0d824d1c0b702d526860d8816a8e1b1c343b4499f84a20e0a455c10f070d1ede3db84a88f8722ac3e1499d8fe21d9a4cdc5c50ba52666084852e8b4b1694090499788c6181c2ed4995846609aa4c9c03504e126460e88120912302e4448498f81b226362af89869317175c35485109313118c45e498788c614524c2c1090709260e084898187220e124bfc20d06bd25f6069851092f70f7c0f386cf09ae06324bcc33f0d3104b6096828892ef185434c47b984920e0a381c4a90e061ee24bac23907f20dba448c1ad02d51d063f687408e7f0e1c1c180e907ca048421f88910e7d25ce1e0897285b70f5c15782da92e70d2c45048a583c222924b8c109070d25be35c823d06dd1ece2ff823d04d5138611e860504dd137626e84e10952019c3d9882d0e3d25b606983628f9b20d43e6423188160ec2115c22b000a08c24b5c1f1067a0e4c22c4409810210243ccc72d10221e624b4c1ab12cf02940444965820e14b24b1c66312c318fc348495f8cc217ba4aec5870a51256e0828088865b0cb4044495984a217d24abc47b0bdd255620b88f092a70d0c197808892a313d4044494f882e1b924a6c0a505f6022237cc6f90f6612a24a5c10911d525261a583bb06b5251e2e285d4928b0dc41b780f90486250e120888e928320bc37d493f8902184c23e493d8a02147249dc48f012e122a49cc0d306ba1ab428849378d860e8249ac06d125924ce35186a71263175c415c88d06b51f1641587c4925f1ad41fe8370925b1d34044892b82ae107c1d8474d854e1d32494c3030521249e23d8532924b1ed4254474d883a0eba387c70f0e99248e1dd88ec9243108c2128088923f1e1c1b0491d8b1a1b9248dc227041524661138288922f0aac1da48d9881a236248ac2a7081a0eba47ac1a911e9244e33586e2922323ec430490f88460eba486c4e50b85242e2b781e9121313c429d85c290a30f1c1dd8850920f106420d8088920b0a4410282929207102c1c24901849a022247fc8a90a2123f61ec83b091f710841c248f991520d8247bc3e5076123d617f80888f3b1e741b148c7866a231a0fcc5bb0b8606ac0fc48f388520e12478c6670dc523be0d586e48f4f20443d348ed87ce10fa475c47b0a5d23a644a85e691cf105c1c248e588b606a422948e384920e1a470c34906bd237e20b86e291bb22342eb48db86920dba46cc40f01111fd63fa881d0f8d234e12688d291af0be446ac1a90111234e209838091a31c343c1474f8e261d3a3bac81d0ee9233e1958088902f205c3f8c8310fe123361498291040a08ba465c4a50946131423848c98aaa1b3a463c6470d31231623d85f491871cdc3a2c82f0e891e063c0882b0ee5218e4618331066a218a461c853067e21521acc3c911860d643cec8810f39230e1e4843e8edb20bc3b648c189e2129245fc39310c922f6280851091770b242ec87730fe720ac3f948b98a7221ba45bc33f0d2d1d7e408875e8ecb224c3b248b58362059a459c1210f131e2441a873a916302042548729105e1ed2457c0e901751fae3f687ea8f1f1c4c3c74833906a20ca41cc1ad0172044a3e8c83910561f423c3c7130f0d22b6091877f8efe22ae418873c91531f243c248a7841a0a4a452c1f30111207e40f86ae914702040248727105a1c52398c06d05b91c2604087090e61228610b835a913f01b4055489d83c607dc044489b8682014c1484899843a0d6a3e4c70f0f91081e16e82d9040e0ae244bc4f70b7d2026404863c912b1fbc3fdc8350ff5224e41a8788912320ac3cf488f8002020437d882f0e511c8e0ba817100d2052439186ff80021bf637f86fc911b1e0c445c81d0fe922261a4835c910f20c43e14885810602142154883800212a437e88270f6d1c2e3858780910320c43bf477b8e4e20b43bd41ed83da0774044487f8dbe1a5243ec61104a20a4243dc4630a19) (q (ReplayFast.packedGroup 6 0xd72586c1d113912c2e18183050dc52c2627384d8960b118c30589870fea176a067c2fd1609006e0678013024a1cf4440888706be006c4be4aff844a0d7a009c01100262bfa583c15b07612bd64d78af50f352c1610482b4865b0d041964b03819a071c1e4812112721cf2580c34907e60dc233ec4630b8a1adc23a89b9117a1f043e387fb0eaa178433e848a927322044438938954f087455386ab0d522bfe47f835e95fb05c40ba819900d21c843944aa7843a2a9a52bc4f1094d256e2de85c30b22295a12ac38f13fe0e0c1c2825512b52bae3198aea8a0f141c284888295f7086418a86371385288619d84ef14412be633786e295ef193c2f047c38a221f0c091474b874602c41d083a30c4205443a587bc95eb1ebc3c64af3821e23aa578c7550f8d2bbe0a381bb02e115e60a585788e630cdc3984aed8a0a1442575c5c7151d0bbe17782e704d51ed617387b4943f0c2450f497586a225d256ac35101e22b52574c6a90bcd2b9e33186e095cb1edc2e486fe95c71db43944ae18c1e094c2f842eb87460bac1514adf832e0e8a108c5c904212b7632885e095b7083c11a826a95b311dc2f34037806e087c1384ad78d4a1b143638ac10f792b561fd8370956f2ab455b86350f412b4e123826a8ba318d431785d10f7a1c1c28280c10a212b461898270959f00f40e28124959b192c2584acb89e216fa564c09b08b52b1e1a58a64880b10142018728842308442ea4ac59576143c561cac10fb91f8e3de870706aa1f8a560c50f097214423eec7030fba158a55fc6fb0eb52af6281814b0ab62aec2a541c18382067c0904abb8a06151c2874ab981a626fa2bcc5030aae15e42a547378e6e03fa0ebc75303ad2ade55685db08ce1e8255ac3dd15412ace00280e295631d741234aaf816e038a556c62f0b8e1752555c5030aae143a554c6b310dd2a9e2eb87f90fee1e1c3e4835f0d5a25f2552c14907491c9e10b896d0f061dd43c28a6b05920b1403280630e4d2a8e16482c500ce0a6c37c871e9543116c22a84150ef52a7e1198a9d81d20e2a393c0d306960a6414b829b0f6e1ef437f87090a0a052407587269537118c3e4888b13151e963d2881b08ee0d7c2f08a998eae1e0a54bc3f507ee1c1254ac5c50bfe1752549c7f10f592a463fc85d6951f08642ea4a8d816a0452545c5011322147439dc7cd0e752a26066855f0a1d2a1e22e85d6950b031c06d888295070bec3394a8188c6175a53fc7050f4a11e22d2c0f50a021df43c287cd0e821f242d24a7d81d20db22d2c79b0b4a143a53dc60b08c6262a53cc1af036e154a53bc3dd14eb191c3674a7390460d7a538c62d0d9d183610e835e839f00f40e781248087010c306827094df0a642e6872e94db141407680b294d70c4c03082c894d3215432284b094cf14142874a6581a60d72531c637132d2986074892e949b182c526400180021dc41514a5b8472296a52fc5750dc9297614b888e94b708d44da4a598c5a17524f8c083068d250610c8270925b1ad41b749258cda17ba41ac1ad01720462418c4f70d3120be1ea8730905b19b4315482986660c94044482788160f3c1c784510ef604141c2482586921f641ae882391021e2a410c5870aa50ede21083b6903b057c4f8481b869a0d3c37f481182c608c2403c7d50761201621083ae8fff012c05543ad879e0c9c19b83ac8fdb171c40f47e38b92207a1d6c8d9075a02223ecc34906e11f560b280088f770b6432084b08f630f54496479b8d762502383c79b0e0d1d8e3cd87628e971e6c3a5471d8f361c72254c7e3095102063f1808080031f8c00047258fc61c9238dc7e30e351c0640887008d7b209c35e475d904e1d723d2c8270f491e8641789248df720bc37d4721905e1c82388c82d0e21080e3d08202803b1e8400e476b8f421daa3bbc7a10eed1cd641887348e4f1fb439347af8fda1f523bcc7ed0f611cae40e872a8eb3207440d4757903a1ffa3aac81d0f5d1cce41a87328a9720d42a542f3906a0bca397c8350e5d02ce41a80b28d7b209435e475190521af2357c8230d5d1cd641086ae8c47201c3114733900a188a2a5c7d90a9512a63dd84a885e71de417942038eb2080a397c75504051cae3ab820283471d440d140b38e6602ca393c7350165020639780808e231c9c04047058e56020200ec7110039000638280008e031c0400047078e0e00024a2c6b7128928361c88a0c926b0f5449a497b8ae225ea4f8c40b13e1278630a89e085b7190c16d492f86a224ba4f1c61113c527a618089e894af13cc0444a558ca6294e2e285e294a3105c22c49418a0203d428e472d8e5a020239bc00112821cda10dc34f069a086c37f46fb8df60002527c04b05112936231848e94970ab416b47978f421e5a3c8c8350f21235e05288d694931aac2ea4a47821e0e12522c5890dc9290e355835e948316342788a3f8a6a16ea40fc835103d0ca619d8329011128f615583ae913f015444f4747855a082a37ec15100021bf43a347b58952196c3da882f101d28ee088838491a323441ae44d389a6135416c4a398a6e14b251bc66b0d2928d6084852a946701640a14a3187aa28be15783ae945b131c2698694945716042bf88b09453142c286475381021c9c4168752850f0a1c24f47998cda1b8a298c47b0a61101e203879901011cb6408872c944f) (ReplayFast.packedGroup 6 0x85c1b14c0b87221ee2604c56f07b21b3a603c047180b1c64382492d86a224b2601c0b907153006205845497ff087413748e98b8a11d4474899a97fb20ac2ea4bfb8622085c1624bf9843a2a14446894897ef08744158a8497eb0f1c1a48bf3972208844154beb833a048248bc005000e04a40714765847a28521bac7650f650db61ba86a106d919263bf81208557192448b8bc9055510b63f88a84875b0fcc5f642ab87aa0aac21682d9075a2faa5f8c6f70e292fbe069884097db1ecc3b28a2697d71b3c2b7887510ca2fa6377887095632ac454b4a3d8692216a216c3d5085a28f25f3c2d905aa18b410685d4935f12542f884808c930aac1ea83af076a06bc2168917065219223ddc349135d10b6155891707aa01d403684b111b224841da81af0f6210b45bd830705a618aa324c2d90c921eea496c3fd12592f963bf8362922f0f540af891694330f6c0c4806d1431299e069850e818303045334be38d2e13243494be182be0622409c63f0d9d103604088128563103415883ae9363221c4d84bdf85061a4a5eec15f07612f6e31383ae97b30b6415784b0940b116c22a82f9014228125ebc38f07091d4e2c685370b7907563a981d48f131e241b84bd587ca1b924a0c60b1281264e2ff85c5043a1c344458a850bae18b422e8699094e0c244c94bd18bfe2f425e9c78f0ff12c0635a8b0097a3171435c823d13662a642f34bcf855e1904330862a979b157c06c8501139d2f2e0af855294db03045364727879a1c9a5b1c61116c52efe35b8bbe8923181c248401381b6004a55ec6c715792c9e1c68b2695e300145784b3f87922cfa33ec6010cf9252e29c894a935317ec4d445798d8e15e2537c35514dd29b61a98a6c949f0ccc527499b8bfa266a1bbc6b506ed1cc61ed873094d32f245344b558c1e2d525e4c64315990e9e0a2817b074e0a5416c4add8a06141438387a90f7a11dc56e4a738692034c5398372978f26bc5e2c78f0d5d2f0e2a685a08ed31da41ad4bc18b8a140423a84630bce1d5e3ab8510977f11d428085c50bfa118c2eb87ef0fee1f343bc87c90a3e123c28880e9006a02f409f49cd81b2157c4e68360977b0abc1da4bbb87760f9c4124bb981ea2c4a5dbc465044a175a5cac5c50bfa1752403c3e10c861b3a0b2c165000e000c2578807172a0ed25dac22110ad2ece23185109763102c1c14a4f8452293a5d7c90310c1125e29984970a592ea65cc828b044e0022462c2510c262312593cba9164e27fa51dc9ff1476022220ec24d083a0e0a5d6c3df175715c43674b91844218dc5c849d187ba2742025c33d00960a4a5d4c45308aa0cac5a6424b849617c2396c30d0e591cce14d8732974f043c29949ad8bfa17144d6446188c211944414ba5870e06cc1c14ba388421b8a311c6510536188a248c46309be12444c345b58b6a16cc0554ba18f5e1fda5cfc637044226945c84b9d93a6199c23e85230dc12e6e126842707052e66145802305212e16199804b04520a4a574cae90a3d02e605c8b84972f133c2384b9585fe0ad25c9c40b08a5244e20c8912972317142fd85d494ab1ac452a4b8f897a22c2477c089120e23bc22c4b8d8c4a19e21bbc35107fa0dda5c5c5c50bf6178a5c4c05905251d2602b82928e5b1cb43a488b102a21b141d14b8781be01cc0c24b85835a04525c1c5f1092e17da14fc7b7053e1c125c0c6610bed29265248360804b00942384b398c162ce25bfc003000e08b20d2c1a512cd2df6322863f09612dee17f830304152de61e283a2949719045254b4196820dca05fc21d069e02fc1af4b778a222dd635485d296e709441c34b7184660a225b7c101070d2b962e38ae496db194c2f14b6b87260cf419589ff01120e26082838896d32d24478895308322542521ca430bad2d9e33884190dc52d961c8810502812d8e1c882510522050c09f81a706592d863ae870485c70b9c17185e296bf09441c8897096bb0d6c35585d696b703644c44b59843a176a5abc66716952d360f58b4c96ab19844ab4b538cc217c25a8c6610d252d3e2398b2a969b076c0444951943a2d244a84a1b83ce286a59dc41708aa114c59d894c969716343704b498cce1b840db86e2968f0d241ad4b45866a1a4a456c0f50692034c4568a64968708e411a888e9683097c0914a938b1a14a22bec5d31526122a2bbc57d0aee22c23abc7570f8d2bde2ba8af6967f032c0e389ab93560d8a59eca4906b52cee0d383849673118c5534b37863a2cd6304821d04d52cce47f836287ef0fd41fb88b084370d8c10d835c96630084016828e95e308a403882dd05aa189c15c449195e2124207ec0af01f92cbe2fd86b10ca6269a52ac5fb14a926a6359865313512cb607481b902812c46129838a8a432c4429048b391661f6238fc4cd08e10466388871f00cd02d605a81189657140428c48a7914e175a594c6a90bb12a5634c869105f619e2542c21d152922662ab855d15091d562fe85c50ea91f4e1a488988eab1f3c3e987f10eaa1d5c2eb848f04be179a073c8a9130d0386070800301cd2c9e0f58b25867a116a591c5010a1e1464590c8870f9d2c7e06985a513652c763d787848f1b1f243c64b1b81a6209258cc7f50a192a9e0698aa6962f207c3be4b158a3a1cec0904b1383920482588c7af1001010e18e804295ef2bdc3704b0f9152))) (q (ReplayFast.packedGroup 6 0xf1c1dd884b10ae2184624892106660b344358c2108c61f2c3e387870e26222c1af8125041a00d441782930c5a17e42e942cd92420ccc4f2861300ae11ec5c28293124a0024611815b076a0b343674c4990e223c4623c6ef10e93116044815711f9308e2b48acd8ae212c246fc36b02361a7c35088df14ca1e143e48c2110d61bbc43a88f116920cb4213895091bf09441dc83c9078e0eec46f884b10ae21842108a2f13ca1ec454983b10666308c0af8acc980721bc35b887296d3164c5be4a9388420e2a46fc3b9077621842108c0307610dae4278b6906d630fc10e88df10de247420b8b3910b621ac35c8535152621ca46fc6a10d6e1aec439885b082e237c4aa8a450cda21d4258856b01a60d7c3c1888b1186215c1ee890c96d321c461580d3056a21e41b5869f0d3a1a8410e835f0f0a1e0c3e4888b1512299c425855507be1b3c31685d5150a182443a8b6910e5310e2788916942f14d450b4be78a6a2a4e23d8a92966f13ac2584a3f8ad624462b284b086d71a84427821d122230fc069835f0f06222c3c287c9167221ac34f869d14ce15541b5887509e21cfc2ea862d122e21cc35b886f0b1a28fa48bc6670c1e1a4239fc5f90bfe21cc33386e10d2216245be436b909e219461f821d0d42034c1af878311161a7c3c287c914ce155448b870d0e822ce4435811b07360c744618b3510ae08cc48683e11096071c090873f06d5245e1dc83c70d9e215c323891693a7199c3078956922330fc08d839b0d3e1a84427886510e20744069821d16720d7c435877d0f0a1e0c38587910e821f24386888b0f3e30dc0928a8901d2212c1b58911166e215c18889d3087e21cc1f285ff132b26541c04b378d3a1a6c35083e111f60e1443083e513f210fc1d0806d0612099c14a8be693a7074418886ef087e21d41f288f092230eec488436b909e216c35c86bb06d621cc437847b13a62cdc43a4c418c8a139c34849d38c1e274a61fc2b510f130f64fc86e50dc6166461dc66b01112cee59d88de986b07b44ad491f81720ec248dc21706221da2462c6670be11cae11b872a913b060c0c6854f02d51f0e527891b00110ad661d88650f861ad442d8c350d6221cc15a884f04a20e0c209889d174a27ec359886f118a21ac34f86a108b62ad40698c210772215c3e58221123d30ee15a884f0d6221cc35a885b186a1acc4378251115630ec462886b0d3e1a844bf8a64987709441e383c90776215c425886113ca1ec461cca4f00111f0e43882b5109e1ac443986b310de1ad442d88c510d6094461a838701d21a7c61087cb0e2630dc3e18864986f034c4c84c35986a0ad442786b510b60e3443286b110e61acc43788c510d6046c34f869d0d42034c61084630f961f1c3c3888b14ca0d7c4df83b9078e0f24106886110ae212c2b78c370bf20a142e9862d105e1ec261bc74d04a224d43d881ed066606240c6828d016e00840714c35856a213c35a885b071a30be613886492ff22a461047c381a61ad442d86b110e60ad442782510d6621bc34f86a1070e2e9446280e913f621ac2318c210f861f2c01a878712fe0a22614c3df08b5113e05180a905210de61bc8456856b30a435986b50d621a7c350886510e621bc42d80d3056a113c4388c2f10ae085c1af87850f061f244458a8910960f7c59c886b118621d4307847b12ae17d43348b4d08ae0de422d48c38d3a230a617c21d185221941ee80d30d3e1a841af87850f061f244458a670aaa29dc48bc875121b1a74367862d119318242ea444f81a61ad442d86b310de1ac44398c2910ca097408d869d0d42113c42b83dd043a0d7c59c878310d6222c23d8535121a23ac29488750c12175431686cf0b62115c1bd8ab4889f034c35088c8856b034c35a885b0d6621bc35888731852219435082b510e2113c42b88c9842e0d7c359886f0d6221cc3c1888b04ba046c34e8b3910d6243443a88c38c6e1824547444f967221ac29a88eb02221dea15acc2910ca0ad4430844f10ae0ce4306c6e910e9113e18480d31852219434f8217078225cc4f687850f0615542ae855f0aae1d043e48775039e25f442583df08d629c455142b581a61ad442d8c2910ca1a7c35083d308160ad45178bdb10ae085c1af87850f92232453342b58d6a216c614886501a61a7c35082b510962a243e587870c190ad620583d3075e0bd4118881d02ae12c42b8877b019e0ad45d8838b122e113c044809b031905460588151118603fa486c47b0a6a183c5aa84f112ba30bc25884a508da13344868c33813e016a618c62d18122182616c473091d30a661686b510b61acc43786b110e61bb44388c2918620ee41e483bb078e212c43088570e9a0aac59c81ed10d61ec4579847b09e601b4004818d009a00bc24f4c318d3e1a8453287850f9230c422e897c98631acc43786b110e61bb44388b3910d611ec61786eb10e930be30784f1093930b6359886f0dda21c429a8c2b967221aa614cc270aaa15bc42580d3079227b23b4c6a10ed209c2613c6ed10e130961c2885a9847043c3d88009045220ba610c46312f9307e22e84a0983b1c1c3d44c1b87a60eba60cc3d30761305e1c68382982b03d458d40eb88ea1462059c0eb016512d625a88b088a30e3c0f3845096c32d841234c138e32011a608c5c90e5d1dfe091877f1365303e1048256981b) (q (ReplayFast.packedGroup 6 0x1df43c2878310ea1e443fd870f0e1a222c61e808b06d211ac435853909ea015424f84730e22212c0e6855f01b205c419d88570622246c1358359008e08ec0cc8c04867705d4045862d0d3a1a6c35082bb067601a434a87250c9e20342f2863d046608ec3108a9315fa0e84430471182a22104435808b0d420d6c385879f0f061c343778875113e215c188891b04d6011c119823b0e2a0e2c38883e5038610fa44fc33b03ca227a3afc3b907920f1c1dd884b10ae2184155874d04b22a4a3a8c51b109e219435e8151108204243a888710b1a28e23a8c151108224c428b83650da217743a8875f0d361a8410e86ef06b621d43be87830cce23c461e87910e1a1b841f284210b2621845be83a1052a20b42588a2109de215c3488311052e0a642fc8ad28ed31a4439fc0a90d25146e43286bd109e0874601815110821a74350893f10e224c41ad87831116146c1b4887510d613c439f8a59122d146e3508151108224c41ad878311161df43c8869d0d360c7430487e90ed21174231803510d6175429d862d0a36127c25385eb0dc21b8c2c483e50842109c43088a512b60e842b582951269146e27284f313f2146a498c3c91262212a49fc84f043a21bc601815110821a7c35085a30dde21d433388f1045a2d2437083e5084e27e41ad859b0f061c2c2a6855111161e7c5e68369109621ac0f289510612026c21f81850b5202f44e7493187720f1c1dd893110ae21846118421145d24d641684b08a37291428d86e292630f1c1dd893110ae218406f80dd05560022498c3b9078e0eec42b89d910c1249612985f491bf27e4506487b88fe2662417c4630fd31a7435089308fb707940a146bd8d7a21e435a885a8f631a7c43d46bd82a21af443c88410d621acc1c8887310de09444b8473187222dca35ec865109e13b40a8884110f21acc437853702121ac443986a10d7a08741ad878311160daa1b4c69d06d11af61dc83c9078e0eec425885710c224d40f4856f055606240c6815b01be0022276c4ed10c90dae34e88eb06d513b6613887886d721ac1b4c60b150108b61dc83c9078e0eec425885710c20aac32387b1067601b441782d9055e308c4eb80df04590ad6523800882a313b40a882b510f20da460188730b1a1ae44a7885a86d313b40a882b510f20dac08d869f0d420da45f3886b18421f2c3c38a65077221e42c686e1123a2d9c33686670822241c43087e90786212a1b4c86f0d760da442d44ed89da21cc35c885b10ca054415a887918061634398869f0d361a8448e83e50842109c4fc80d314ca2184045877d0f0a1c2c3c8870f0f921e7c1d183a1184221ac29a84f30b8216ec0dc81ed0aaa15ac2b2843f1096144c25882e115de052c233861f116113b6276873102a21a8453287850f92216c35d886f056a21e434f8c2117ce21aa2b1c5f7127e17c228dc66d096113b60a88c3f06ca177439885a3056a1a7c34d86a109da145c48e86bd07ca10844fc87db01a62994430808b0efa1e144f687910f920e841d18ac10a920a7c0a3856289db21940a88c3f06d60944398869f0d361a840698a6513da1df43c2870b0aaa1e443e4879f12fa117427683e5084227e443083a3028a237c309805709e6129c4ee851b0be221d436f85bf0aa606e404c84b1087e1364325831910ad237e34f8c2110d5146e3368b8289db1a7c4378731187e1a8453287850f9225f422e877d0f9a05441b582510dca1b8c52285750b2219b433884b1011213b4231886b0c26015c2508473153a146a423c5f90c0e17cc3338874900f19b42fb473182a2201c15a88790e620daa403c2b510f2219442d83c9078e0eec35d884b10ae2184437856f100e30242c6864b179612c2166c2cd108b0f241dd88448fd315bc0f686cf0b7e13b4054809d0c9a06340c48af1155d1cc6398886486d3094420b8c16859b21741e1884682a330fc1b5887101a60b3443986b910b60544432836913da157c42587c587be2c9a0a8c2cd10e61ae442d8c030a2e30fc069887106d61a6c350873114ca27b43be87850abe155c3c88741186e1f141f2842110c20e8c0cb81508f8b21c4350836b187e0b3443986b910b61cc453287850e8230dc0748c0302361f1423f85430a5d1f161b586ef10ea30f41a084f50c2a1b945b486988e630ee41e483c70776212c42b8861084228bc15587b1160e0ec4199800902be08a4258864b105d0b3661f80d310e20dac34f86a1059a1cc453289ed0efa1e142af88930f92212c61083df10d62d9c593861310b61aec437847b124a17d446f82330dca14cc1f28a7c8e630dac61f80d310e20b341b4885b0d7621bc1dc811b0d3e1a7435089e510d6308423187cb0f8e1f143c3888b0fd20d7c106822110ae0cc450c8411120e21841e1884b0e6218b432385d30c0e21d250ccb6711e21b9422b88750aea06e45a684df1096157c2d549e596ce0ee4309847b124a237c372841b0822241c4fd886107860f044258857169a308c578806d14322abc0c648df8b32164c04484b100ae13a425084cf099a1b3a1b4c3b9071a2cea166cc3f10e20dac12e869f0d4221940e8801b11be216c1668b0d14ca1e1438587410f921e7c61b8c2101e20da4377886b087e21d4184809512a20b7c45142cd987e21c443288df10b61aec437811b072e0744069836b0d3e1a7435083b90792) (ReplayFast.packedGroup 6 0x216c0978183120e0cec07486a1043a0da41ad835f077202f4502814286d30f9435d886f0efa1e0c449888b06da0da4119886b08f617dc36f852886770544420801502821f6c050805508b621ac1dc84630675060e097882f10b61aec437801502a221041368b670ca2115422c88f10dca146c1ee88750b32050c42b89fb017a213c35e89b2825f0544420826d105e216c35d886f0ea621c400a8b670ca210c435088bf109e08740978135117221ac1b484630c161fe43fb87e90f0e1f241dc835f131e1ec4423884b0aaa1b3c0c18411120e21844eb83c110ad060e37188f10dca115c336864d0b321dea097c01502a221041368b670ca210c445f884f043a20bc42d86bb10de1d4c34e887b08361044483844103060da41b5886b020604a409789d308f621d430485d708ba14a4486849f0b2613a404e889d0ae5060e00a826d10f6104443084470882241c1f2815110822d9c3288431117e213c10e869b0d421fbc3fc87910f0e0d6c1af8973078602f442b884b00da275c0c186c9074d0dae1b5884e90f700540a8884104da2d9c21888bf109e0874417885b0d7621bc34e86e311e21b9433688750b26166430484b10112211c4d9878311160da42eb836b10d61174097852709d2127a423c0bd01b225ec4254817902e1a0a417c01502a221041368b670ca20e3c55a885704422cec1ef884b0772255443a841708b21a845eb810513f6036442783610d7b2234461463981b2212a28dc4590dca02842cc8088857b18e403282c884db054442080150d3e1a8443c86b50d66216c437838f02121794430882f156a215c1e0822104da14e443584630d7a27fc3ed851a84db088400a815110821ad442d838f0d6621bc2f2886107820424417869d0d422f5c0a0813d07ca27fc01a8053017a0154427838706c221ac119877d0f06182c3c8870d1116175449b82bd04d920be0f889ff17ad20b61a186988fb702f406c813910960284614479584a22dac1484725882e04245eb46bd82a2210435a885b0d6621bc0848bd7002919460f881df011117960848902802b054435e80151082219442d86b90d7621cc43785e50a7214dc43886ef10ea199c5ce87510e4a2df41dc83c70d9e194442b45e5802a216c35d886f0d7221cc0a888410d7a179443887538b1a1b843368671114a28fc3a9475f8c222d123a8c5930dc117962f2801510b61aec43786b910e61af438888750cce2d24370859316fa1c942f886910d262c2c05480888e4b005442d86b910e617e4308860f109e21ac10e882e8e231bbc43246519692199c3288329145a12c232acc23109519463368643105a005c37186e1055206dc21545e5802a216c35d886f0d7221cc43286bd07720f241e383bb1096215c43085e50c8e194443a45e58bca1b3a328c69d0c5a192c32184b10b2614a4239847b10d6181c26f857d88c615f22f2c01718450d7609e8143020e014c044433b8d3e1a8447f835c823307940444017855e20b200ac6bd02a22104432833b072204640848387002e09240a8884102322d7c4398391021223ec43085390a6e21ac43888df07760544420869f0d42022c02985d31096073406c855f0a1e1f243e587850fee1d3c1b08175002a266c110821509861c8a2e9c1e502720a8606f80dd0011005e0a88841023204241c888df00a6050400b829f83e621c200bc1511082046446f8b5f002e21ea056cb7d0d29005e0a88841072204640848059028206e409f80bd04662d7c43988fb10c20eec04580a503ca212c00b820d052617e430a88751332157c23980ad137d0a7634f869d0ba61fd428940ad8d3e1a743be87850ff61c3c3e485e502e205d428986550ca2052c0a38b8e802f05444208391021201640a081e510960294053808b037204fc05e824904661a7c34e869b0d420d843be87850f061e443fd870f0f92222c3888009056a02b41f283a30742157c0a581470a2605d425e8017053e1bfc14e82a111611c4605e8059005a00bc149849f0abe17e430a847302e221d42f2814b028e1954098cab70e510466098887102a22104601871104a221bc1c8869d12621c94082810111be022c02981f309761cc442b887506321d4429d812b10d611f440386070c6e118c4dc88bb01b2017c08c884a8ea30544420839118061c9408288df00a61cc443a8251020212ec42b81f3010a1c443508143017a0d843c1888b0ea2298c43547518c26256c598856f01c904c60a88841180604c4388c25107220e1c12883910202237c02984bb176904c60a88841180624c41c887110e4a041409886ef10ea1cc6196887c8e4b1cc46014711980609440a8884107221a7435088df0e22014c435847d108e118c2eb87f90fee1e1c3e48361131e02f43ed884a8e2305444208c0304a2237c1c8869f0d42184c02c8291089e0294253814308ba02f428dc8ff06c10fae1c8838682331a6c350816d184606140c6814507b22184448854502320d8406d80c70a360e8c1d283e907d60a64447451b8d3a1e4c3ca87f30eea17642338aa282331a7434d86a10efa1e0c3c8877511160e8c16485d907d20fac25e8017023112ee52783331232002219dc8650d7a146c3a8815110820424427875f067621c42c68537123a14ac21389f908fe22944fb433b90e6054442081090d4208742ff87e917ee0d6c377845d0976)))) (q (q (ReplayFast.packedGroup 6 0x10c4276853b0a6e21ac43789ed08c611d41d687ab0f821fbc247893b12a22edc2eb8045042a2fc21d6c4750b8a00543e687fb0dad08b62eb888d0a3506f642781bd10b60fcc5548439075906f642080150da210c4276884f043a12d42ff85c50bba1bac43a822d0a361df43c1870b0ff61c34445879f043e2a142eb862d08ba118c43584f11326272c4858841002a1b4421884ed0dd621d443584f10c5a212c4cc8473134e193c36c86590d2a0c24138843f0396304c0de49cb8da210c442084ed0dd621d4278886f0902140424f803500a2015413883090622215c2bf886118120f5c3678a230aca272c5ec457f8d861c9228dc94906c6218405e80d9109607a4604859d16f912d62ff85c50a7614dc435886f08ea118c28086bd0bae1d2c07587ef0fee15fc2c087fb0ef226b42f0848b127608ec32b84b4863726a413883110636146a4d4c03b13512aa63e98823144d25be2e28bc512dd1d8e3b18814953b159c25849a78bf2269a548c251071529f629a85308f131e243604a758a6a11fa523c58712a928661508a46940b0d443618a19125926fe06c83c9111123a6233863514091a7e1ec83d7108509ce280869e819309e4139401d819200723a5c5fd0e9518c635b88e88c4718c431149038d72240a264c4c709921b3a34fc69f15b91e9600a87a486d7182c1b544658d762f1a139c25104e50076232801c8f3b0f1c3ce4725802a1c923cac38d0f291cc629d8730824f0e4409345218d6e148234ec3d50d3923a62fe88e8875b08741d646238d8a188a459c0151165209600a8824869f0d3c4df49038bfe240a1d3c6b3074d29ce35d8c14938708744e14a65802a2eea4f2c6b713c9296600a8a72935f26bc23e4a53802a2c6a3a1c3d90e85274e1eb89d281d71adc075482f80ae20ba4d6c6b71359246e1ea891a8bcb0e3c2f247d9802a1f6246dc01511b5206e17e8c0e8ebb1aa4289426982220222100c75d0e32206c023881f040209a2360c1c7019a04820e0c1c1157622c235fc6bf0d8226de35289b6948f0634038800894732224516c8a9131128a61a48a64944715ac32586ce943b118c18889410c7610fc020819303aa22c406c8a1c944315bc1f086ce943b156c2894a19874207fc1224273849a09cc111c6970d3218fc33c401d80c6088c01c801d1521283630a832d0e920934145410b8216055405d47498c2a0cb43a48088856b1ee415a47318a6e11f41b4412784a20e1c5d281270e61230629d8059118204fc084848090f721ec46646d781d61b5c2f04a0596ea144a4fbc107028127b62fe88729183185446040eb8a0203aa4f2c5fd1781134e2e285ff151d0086010802f14ad081e26984d5145a0c04103473b93de1cec09149b7958626da4eecba5065a0a223cbc7970f95276617685e28f7f1c743df428d806a0a324ebc505103d1e7618882170f3a10fa4e9c643055e0b5a3a1c56917c10c8e3a183229363119c28a4919910226c21a6c6ad069a0d3c61086fb0e2e012245dc34f123112e625c88ba937f031c5878950937323745a349a980822d0a1bac37512dd0dde09f80e906ed25560af85690aa507f60fe824491ff036c23588ff12a9256e06d846b12aa22a428a4919818e24624aac0db15fd25460638aec927f0a3c2fa8035185916761ec859c8e6b153450844b7896e1be2369c6d30e6924d63e0850c92630f8453a491b82b62ef425849198a0a273a486c07105b5240e11e8a52913f232c01884a2843f087c44f490181b22222468c4bf0a8e2b92461cc1d08f122ee25f85da8b3b057c2ce489f88d6175a44ec71908d6011a44cc22106c521ee1c8832d068204144dd8b64905f1854417472586961c92423c6a70d462ff2290c9ad08ea1482417c4f509492026084813f027a027c4dd46f98df2202212cc3d704b1147e34b8874815f1424057851e8fd3089c41482888eaf140423187571351076602781d9064a08a43edc24d05111ec6376886483b3013c06f875502720764044475580a6079409c411983b204623a9c90107011d2e2e284631632175a392cb1712911af623187548d37220444388d084b31a6c12c46a1878e2fea34ec15b1446022234dc38b04120eba2cec569030d09661c583af05fa0962292c55f01b2283a28dcae3054506f60de81cb0e090e9e2bd8b2a86db1674299436b88c61fc4443821d0bae0dac53d85c70b9222621b5c4630fe2221c514898686d3094430885f486bb08742318b3284030804123433b87920d8a14ecadf0e95008e0118031094109b6554887882a3105c4b588de8097123c49d8044802b054400a88410096300c43986b10d7221e4392885a830713d450e412f84a22daa025c151108200541368b670ca220bc42d86bb10de04bc02588b910d6118c0c1841b0822241c14e80bd01b21f6c425810307be2b2444e429d802a1a7c35085110f961e1c4d9884f13f6116c1dc83dd176a0d820c1c01502a221041368b670ca220bc42d86bb025e012c45c886b08c621bc3a9887108aa23c437283dd07be21d42cc852510ae212c31b860701121f6c2af829c809700540a8884104da2d9c328882f10b61aec097886f0ea621c435081830836241c19d810306d2213c4fd835d08b602f41dc83dd07be215c42580e5044200b41b0804b0f0a184c3e4898f10d50da600a8151108209b45b38651105e) (q (ReplayFast.packedGroup 6 0xd3c069843912da1df43c287830e161e443e687410f921dd43cf8a6712fa2b042aa846b07ea212c35f893110ae0fac0dc843d159615d428e80ef07ee21841a5857f0746152457243f7981218b45be82c900be1d0a1f5c9ab024210fc07983ea87eb1404010896d0f0a1f244be846b14ce15540698ac10e161e7c3a086eb10ea064c24181c7167e1b042ad843f01de03cc572857f10c20fac42b864709690fae04a879d061a228a1d6c1930dda21c429a886f0a021b4413686eb10ea13c4010811b08620f942198437086a1b6c1a780d312da26ac58a877d0f0a1e0c01a80e90f9a1f243868b2b12fa11cc22e84a10bf21854427839b13290d3e10e8221109e215c30a88c6869b0f646048bdd16f90c6e32383d7145e288c3678a2509610b861248008840311ec579860f124a1274252800908da00920e0c21d06c506f654384a2832708040c9886b004210c461786eb01a621d421c8463037a21841f686c306962ae43be87850f221f241d18515028a1554367882116f906f62188c2f0dd621d421c802110d6080423189390e7a2ce40c982e110961b040e080e910ae191c36781bd08fe14bc2d6853285c330245238b7c84030ee4010886b086230bc37580d304020c6c43083ed0d860d2c55c877d0f0a1e0c38587910f92222c3cf83a307420d3442b83e11096071c0a389c1087e00fc1708322869b21842d1886b05760a6c1f1816d01a608842318c210a2a1aa428185d90c761f7218dc201077221ac01083d707b2215c42581c1838e034c37580150442118c59f8363127200e401f87850f061cf441b87c91116308428a834d13161a9435485030ac217f42ec863307ee0d6418687b503821b720c9cc27004221bc435819310c208b6280897f1571064e116886f004221ac375850110ea308421c87cb0f0e25b4106822110ae0cd432383d71446274c0c9422d909e08064358b390041065e10e8948824f032c4d540fd9072154a058c0cb104900ee32986010bc1008637588750da210c442084ed004221cc01d884f0c2203f429d84f101621a4434b8b7d065a15940f0890881fb1b44218884109da1bac43a8439004221cc01d884f0c2221ac07e885b024e088442b8647118e1d7c27b84eb0cc219a404484b1114a15942c586cf0b7a0f8429b884b10de036451c412790820054368843109da1bac43a80210076213c07e885b07e610e443986110a361df4449883311b608cc0cb81270d462d4c2f8864f0cd202c436e88a509d615d425885650b79049e0cb88410da210c427686eb10ea10e428d877d1126008401d884f01fa216c58080e907e6236c11988730c22049c4378b530be214b40588587166d049e42086d1086213b43758875004200ec42780fd10b621ac23184390a0228e40938638832f2104368843109da1bac43a80210076213c07e885b07e610e428d877d1126236c11988730c2214dc23e85f4824f2104368843109da1bac43a84390a361e0c44585d90afe30c207ec8730c22049c398825116c60fac0278109020211f449280088077008443986eb10ea00543688431108213b410e84390a361df43c1870b0e1a1dd43cf803b10d614ec278860f008a02c4348862d16fa191c2b28857121216ec16481b903d222942c3843f10960b7c43786d514d6018c2808a9707e60802058c6610cd2229451f85c2808b0c2418886990083191c42b403b90821b4421884ed0dd621d410e84390a361c2c3cf878311161c343c287c90efa1e44449802110e6168c30584631266176c116862d0d561aa42e385c90076216c1f988db160208e450e8857037a21841d183a10162065c18d403b90820054368843109da1bac43a860b043a10e4231822d0b92171c35486ab0a361e0c44585db0c5a24cc385879f0e1a1e143e487790efa20cc3e68791004221cc1b2804501fa04240208857037a21841f683a3133211cc36c85c70d52118c10e860b0bb603640a581490a2612dc25c848d00762b920decbcf07ae288c0c9c9110d9d0106231860b0dd60c444a0826b006a01040c9843f037204ec05e85130aaa170c2de84f70aea163c04486dd05be196c3b1824683270fd455840fd8b92171c35486ab08c6176c00a884110de26241a7850d11fe036437f87010aaa12e4468884b0f6e1ce449e81e90a8a03f42de818f0b41011642088750c16087421c8463045a17242e386a90d56146c3c1888b0bb61c2c3cf87850f921df43e680150a6e0d3c288850d11fe21bc37f8701097223444058739127a18f407e8311033a064c21f40218dd621d43688431108213b42ee85c5037a011442d8439091e0eb402c861509e2295c463845d10ae08845a3877d0f06224c4458b010bb203a43168691152a12b43328471114a008409d43ad8da2210437588750bba1714247843109da10e4435847f13da118c1d689b910de088442b86470dae1df444480d90db3288442546d791262c04074852e896b0f5c367448f886213b421c853b0a6e21ac43789ed075910e61dd83c70792218442b884b0c8e30221d6c463137228e411080d910ae212c3238a20808b1bac43a86d10862210427681bd0bba0e4402283ad00b2185427888c1118e008443d43ad808a21040de839104ba1774435847f13da118c4cc886f177e11d41d68225042a1eac3e0804b12a22fc2022c841037a09742e285dd0da2) (ReplayFast.packedGroup 6 0x310c435410f8b4600e443785010cf6006c01f80d3002a008424088730b8a043c427821d0bfe0704553877d08ce010c21088610e4a1b1436387a110761bc2021c6e50dc615d43278042821f0d6427b80d3021e10844308ab9045a1e1443587c900ae185460f88bc821f0d0452286e516fa15d42f4843d10d5010e3e687fb0a3a2a7c2f140398072010c022cbe910e9010e0698039003610c42c680450086285c48e842110ea21ac43084630c0e2ae43c287830f92222c610898b16ee140c10a82250ba1010e2c680150aba043c48e86e113f2109c210837b06fe21d4439864f0ce621842e285fb0c522ae43be87830ff61c3444585e1172211cc42b85290f8614d4427886b043a010a022c58d01a6046c42d8a2914a61df43c2878301d2224c3bc87c91116157453e853311b621d41cb886b04661b842f58b3908c6181c427898b041a24fa01cc1ed003621c40e88039187a011433388f10ea210845be886115721c2c3cf843f0612060c349886b0c222ce442740458036034c0f68871007230f404581d10862046c43985c504c6120c27a834f135625b43be87850f061c2c3c887410f92222c3cf8c37087210fc074842106120eb42b0849710c218b43648b7d008a0d2c2ec855308d6051402483a30e3a2b5a1d6c59316fa21fa131c0d310e2046c2a1847f10d614bc23180e912720eb201cc1d1003610c408d885b072e0fa41a4877d0e162c34449879f006a236c21f823304c60c2442782910c2a184401c41ed8b1a2d5c2ae891d03662d2c335808901d22b9c0f68a3f109629044358463160507b60f683eb153a225a2f4c4f512ed158629685330ac2150c24986988b6b235c04f82908aff02244fc86710dc50d664fc83588abb157429945618a66125c23f455d94ea14b2079cab90efa1e143e480d30e821c2c3cf87910696006c42b887110de07445868c371556140421f809501de03cc560872c89131b1436389b688cb08844cb44378aba26c221ac3490696216201fc03f10dd0bce14b82f2886706a421543f780ae12821f4ca2910b500fe539885a8073216c4358873002a034c51483490efa2704449803f0072064a1dbc42107050d562e28464869b176423586fc8037008400d887886370d2c4e741f98c962eaa00dc437086607e41fa80d3002a14041fb83e50862046c42d84350dca1b8c2ba8b1501d203bc0d8886107d22ae41a5877d0f0a1e0c4e0801b0f9a1f243ba888b006a2cac45e8ac108e6121422e886b063621d43778871069a0a061c2838b05020e6a1a6c4a10b66128a18dc34b002a0f9433d88f110e6171440f86c50d8e0e7c44188b109520854046880d18220b0c2ef863d0ba906c628b811b091223ec549887309020e6c13f8281049a09ec18d83d907ae0d341db855103620d54044859b0006158443a8673095a01f42da88cb0cfa21aa18dc805063618a4339456196fa20c228dc80511f60e6c549824d0a360d34371431b8762201437286e30aa206c41a6831b0b3507e621b886f086607e228dc3af055e122433986e287df1b8c4988663184507e62b080d307ca10c41f786ef10b621d421c873d11021a6c4b68ab90aaa157c430822103f110e661e86e50b261b8c33184b109de2df408d851a87df15841f280d3002a0fbc1f88349145227043be87850ff61d043e4812115560d9c3778bd50dc621d42c985990c9e198c333866b096221cc04484b3011622c438485cb087115861f2891d10e1146e09080e9070a0e2c1cd828104f61a6221cc7a9087112e631483010ce512de281850e896b182410c826a841f083c11b8a6e891f164c4aa448d8abe05c2244ca91073623ea1fbc1a107ed06560ca8bea887b262459080ea887317a42f1848908ed0fde0ca819d16290fd606983f3945203d432443ed8efa1f343cd43eb83da15b444b43ad8e7a26421acc6e50dc6164461d406f80de06121aac55111690d3631480ce86772ca4289426d86aa0a6449b420181b20cea0fcc69f10261b3c3238a6917ba210a0c9c36f06e2090c12089b480431bac43a81930042080442d83f3184e13c40fc884b0ade24c442b834f087229cc5a3886f0e1614d43cf85c30b7606e42c3843f16fa0eb20fcc6eb10ea064c42d86b5184e13c41f98021023610c40b681c7019a0e5c1a7834908722d1c1ac826d0efa0c2444987fb06de08cc0fc88570c8e1a6434a86150c1e193c427890310e507e6278811b08621e741d6884f16fa27842b281f884db14d43c480f510dd0806375887503260084136834d002a309c06984390b4613c41a7896d0efa1e1438588330f921e7c100884b0ade24c42e185bb10ae06e42ba879d087e213c18486150d2e193c35f86dc8403008461386eb10ea10e40c984f1069e25b4385879f0f06222c3be87fb01a60d3413681c7087e0fd4437820110e62cfc2e28309002a00d41f588570c8e1a6434a85f90c2a193c2f18263109d0fae3ce83ad109e18b430a89ea875b0c2418886990c2a213a1a6c6eb10ea064c0108c2709e20d3c1a6843912d90d3601081930dd621d413683e507da21843688c2709e20d3442586db0f0a1f243a0877d0f9a0d3c0698015023610c459f86c1006a03a41d6886f117a2cac22e8473093d0eb6100838507160e6c140824d04f6088a136c6eb10ea064c24180210da21bb443884f10a6a21bc1368501075a))) (q (ReplayFast.packedGroup 6 0xf3c3ce46058fa61e0c386877d112608742e286050bfe20144dc46058b8a0874302846313710d76280835c825b1944126812d11a51a6e41b869a92130e44480c10111f523c630a8b888e27184c02c871291d709441c689e113fe1d7a46ec4cd098e129a468c9130111232e1c989d4918b0864531485990b223060ef8952916b18442f941a5871a0692452c4730bc12266330862a912f184419f863f0cc21a4a1d6c26d07590916496892f048a03b455f435b86960f0c1ad48958cce184443fc6e30dc21a4c3b481b712420be44fc842a90fb044c43dc1b3034e115a439c8d9076106961e9840b075e08c42448b9305ea069242cc82108a6104c328484387a613b241bc75f00a627fa418c9ff08b120be1e6889890430e3c406c45508b60d0c4ff480b81d21a8a403c2330be9201623580948feb011c03387210e2d1fa618487b28f870e443af47b58722094414747a987860d821b9c95101b62b9217bc7cd0ff62ba2172c45505ee069c4b34095847a0d2400a8373144e06743d98bff05ca025460342e3847a17141a4801501a629644708bd1142a03d4078877d0f0611dc3fd870d0f520b8c5ff803d0e111e762a483e903be1dea3ccc2f704ad0eb61e283ac8f2b0f34606478981962c4a1b6c999021214dc1b643f78c2a13d41fb45dd8cd6106437344d18bba13423c0c5dd150512e62ee84b8887710ec439428f851e21ca3bcc8c510e51d8e4af887284471774111424b849621ca3afc99f10e50da61b4887284b3177412c412f825e21ca3a8c5dd1805005e00b88728e631d7c439472d922e21ca392c80710e51c7649288728e271e5443945638ac621ca298c53110e51c0649388728de3252c43946ed970221ca375c95710e51b6e58888728db32d5443946d796a621ca36acb4910e5095612a88728d832b8443946bf93c621ca352c95910e51a8e4758872849f093c43945ed8bda21ca129c25310e511ee23d88728cd319a443946718ce221ca336c66d10e51986330887284a3094443945eb8bd621ca308c61110e5184e30988728c37177430d460f8c1e21ca339c5dd0ce5096e2ee825a8bef17dc43945f38be621ca2f8c5f110e517d62fa88728bdf17bc43946678cce21ca33bc5dd0ced12062ee84808cf3177433c46198bba186230bc5dd0c2d11fe2ee847e8d3721f4439465d88ae115419883988c930f0c48044cb899613f231ec0b703f918e611081d08c030e4c1e983e908aa0cf446c45d1871e30022aec05902121574469865087370e6c1cc85c988160eba2bfc05311bd158602c83930525157629c89f48a93116c22a833711b114be22a851908b5146e46c8c448a330d0c46c44ed87260fa2270c3df1435134627a80850c2a1a5c5c685e888a30f7c22844bd86960e9225ac4a1026e127224bc14914d9123e07881bb024107460e88a628913116c22a841513f5121628e851901de230a093c1c9024d10ee3078b50851f0164309828e887314a44ae859309d9103609a81290a5d07f62a889a0805700ac2688470802303d40698349002a1f043e588930f9a1e1c38987bb06e627bc1af8123024206541768b410022024c451808108ea1d840fe43ef802a0d2c361881e87d7085c18a83610f020b22081c1030a5d0fa622d845303e223621d6c6c3074624dc0a3814914b90e164d6889517290a1e143849c816303d4058425f8c760b2425e85da83fb097c0fe43598dc60bfc315434f81962ee218fc52308f90c3e4d9878311161c34305821d0b8a2f4427084850bad0ade46e836085030c7c18788b084e313d434b4263856e082a116c34b04420f041ad41f987520bfc15941f386c21fcc35588c883db12ac257864c83a31fd44c441c78a3a146407d8a7e83830c5425a41b184921fa20cfc99d0bb5060e0cf87d8821f07cc32884ec81e7087413840b9881a1972037c649111101161108b46808708845ca401b8042006c43c4039849a109c1c5401b8072006c1e4884a8037010c01c83b90862046c1dd839b10c20114437801b10b623ec210891e808b010c4278b3910d600e41dd8861078e215c02288710dde21d449883ef184610944908ae7065213d41d640458b1a14d4370891d0ade0c1c61a404380720ee4218811b07920f1c1dd884b10ae2184021886f008a006e01c80d3003610ec07a88b2808b216c210892b160e0fbc08a851a8087123c0fc82ab0962246c0048229121900fe10688e08073008443c80f3008a00e4437850101e621d400d803f01a600542d18043084227e4430808b15720d2c116831b0efa1e1438588ff0f221f343a087c90f3e2b04037881f074617242e38549110603bc0a48ac5127901be00d8ad709121c740e38125087e0c74024404390de140406980150862046c52286e50aea164402188730f3215fc51f84b100de0e14548839a80df21bc08d80e901722a3458a81b9038e01bc42540438dc61b94437850101a60054218811b0b8a17ec021877d0fde2ae45c8886110ae06c41eb891e81e7006c01c803f01a6005408d886f021e21c429f80f310c210844788481030621ca079c10f10e200e4437850101a60d2c18d8bcd0aaa212c49880f2830710c408d86e50dc615d43358663151610f4074886b05020e141c5839b04fe20bc252808909ce165c258410f807221bc00d803f021e199c47886e1084216244308b7d045a) (q (ReplayFast.packedGroup 6 0xe4422f875d056a27fc20b837f13c227d215ac15100fa21ac02c845f020a27ec2284151825a04bc2e2807d10d615744378059041a212c0a888610a02036413e877d0f0a0fbc3e488790a4a105c1b64151825a0ad4205884b00fa21ac02c8a0708be0e240a8887888bf0e44469865102710e2603e886b0aba21bc280812f0ea203a41c4857b0a4a2c8428e438980b20db60fa853b0d350ad603e886b0aba21bc02c812d041a0e4408088d30ca2134409c80bd01ba212c29287cb0f0e2ebc13ec34b0f5101f6096820d025e0e44241847f00fa04242f288d304fa238c4308651028204e429b80bd005a0a8400482b51096239c3aa8ba707ca105400a834b0786157c43c808b06da15d41b086c30a8a1df43c2879110661f241d186dd0a2a051c32b865908be22c203ec12d041a04bc03e80e910de1d44168c47513de2e840ebc5c50bfa2a0203ec39111a6194413e814111a619441c8827d027202f4097886f00fa0e0411989e480fb21bc1c4839111a6194413e813911ce21e405e812f00fa1d5c43a407d93fe0cf409688d30ca20e4413e8139005a075c2dc89f305a205fc03e4389890614f213ec12d072209dc02989ff070104b61c4886f07221c4c096827d028212240a889f50a6d1e5e45c886a89130e44097812d09121c4c13e8139067e23c422c840b052617e405e83b910d621842e2846306960adc110844387ba215a1c4c12d0e260e4413e8139017a0e24119812f088613444f2886a80fb01f426a899c84fb0e24096839100a609f441844d180b214ec0a04443825e04b4244815107221e5c2218459067e27d2221c9ff088613444fa47978a2e1c4c09683910f2e27fc029853d02811e5e4c08713871209343894389825a12241c889f113f6110c1c44713820a0dfc4b58088825b0cac096469b872211645b289fa89c315342cd425587822e7a097c39104a204bc270825505111386270825580a60952270c2550116083412883910f8625c41f284170ffe089c097869b05da1c4c43b886910be21b442a834b078213843cb884901b623e45ad487789c207423ffc251072225c43e18417070e04041f2825503e20214045820d025e1a6c17687130012002c016802904521ffc0a18a050cea12b425784f9112216dc0c2879703a321ac4378857109603640e8479790d2217c436887710aa21241a58b5b0f2e244a502c2510ac527d643a86e910f127c61c88289025a014c41849ed853e078404443e385760f8a4f5c4f30111278e49385bd08671b8437289f912420c1c21949d5853e13cc2e0469d89e6170a18bc317061a1c121eac3d501ba2c1c4908423084a079434e4531921614c411980e91379273e2df85bd09e215024cec4ab09d616fc0db85a08127024c451475d8a7628ca284c50901f21472195c32b0ca1009e0c380270311101e1c68489133a078c4fd845283af0e3419f899d08a5048e09081d702450d9e44087f116b90bb61c68251176101be1b382ed019622243c28741091e048c0378093080d197e32f868282c321cc0b0808881af035c235875d043d272e46c8456937b00544de49b989e207a429d85c28eab27fc5058a3a8217040406e8755021602224dbc2330be124e629a8938936b23641d7493989e2163449c85dd127e17024d8c34109a1269e17c8af89343185419f8a08933f022c0c945078a0e14724cec9ff03ee12224cac7911225264e0a4814b1105264623e85ee92ef0cd44bb498585ba0b5c04c88f492ff11ec30e45bb8a6a16ea4bec3290d2925be0f181f70111146e1e988130ae60ac428d496789e212922dcc4f70b7220c22b3c1ef0ace16fa48ec615123925861e7854908a607dc46c495f8aca25762b584b080ab04241c781f5028201544ff8984926313c4307853508f6246c49885c3094a2804012491b83ee078c48d47e18f4e1f824acc2ad0c860b5a0ebc09303ad255e2df831f0b85255627585c292a314045608a2a904307dc4ff4087810e27c2402c8051041252e279849e927f078c044493989e607dc2e0493188f614d424e492b89ee241a493c5bd014e16ea492c58d15cd247e2b586ce923b13c434c44c5894a128c26284b0923702244a986690d2d245e29d81f50b85244e1e283ac85c717fc17141938d72064a438c3fd1409071e35d81c690b31ae44b7412d872604b234dc3930d3520161c7885888cb18dc232403b8d6200ea2d1c615100915761c7855c89130e342444045878e0112087c085021d14f62d1853c8a87168c2a1453f8b4614fa0fdc5a303f515ce2d1857289f7168c27d44ff8b4613fa27cc5a309f1166e2d1859a8b3f168c2cf45c18b8221c22dfc5bf10e116f62de88708b7716ec43845c38b8621c20fbc1f710e107760ee887083c3078443841e383c621c22c3c58710e1159e2b388708acb159443841f583ea21c229bc53710e114d629a88708a7714ec43845b38b6621c22dbc5b710e116e62dc887089ef13dc43844f389e621c2278c4f110e116c62d888708b5f16bc438458f8b1e21c22c8c59110e1162e2c588708b131624438458d8b1a21c2275c4eb10e115b62b688708ad715ac43844e589ca21c20f4c1e910e115be2b788708b5b16b443841ef83de21c2488c66112c113b61e9833f09d9243619f8456921711ec2fa48cb84a225c241bc7d31532240a402c33f1195005e32180168f3b) (ReplayFast.packedGroup 6 0x108409588df01d2041411982510902042c435802110f2297c290402389ea008a018c03910ae213c03e8865004221e400585170722013c10680a5076e04ac119825104ee09e401884810c6e0e1443584a30dde14ea052c039009e02940038003045d0296427807d10ca008443c88df00a600e442b8861077a013c10683190016145c1c880150c6e0294004802d023204e4074813f0eba21ac0e88501132e118c0b687ef0ff21fdc3e687770f9224f416282c90a1a151c14d84c10fb9046603e8865004221e446f86ef053d029642b807d10ca008443c88df10c2002c0528015077a0c642808118814b01f4432802110f20924005851711be158c32783910f7219b436f80a50c2616d4227812d18461bbc2df412d90c20d2c42b8865077a08344258a0701b21d741b088a90a49029643286ef041a0744435860710ae18dc4328319053e15bc2df84db102e265a027c039109e01f4432802110f2002c28b8391009e2e6c095812d04a20a3c5b7847d014a0022096c00b0a2e1d4442b807d10ca04ac43083bd0a02008443c88df06320462095c07d10ca008443c839112020b841db41198c6e08845c887f90eee0b243fb87c90fde1714045834b025e207c06d80d90d8e2a8c23384c10a1902963928262809f213c03e8865004221e446f884f001600e408c886b009e215c1c8812b04a20a2404d80a5095611bc01980bd0c7102960018083109e0e4403e8865004221e40958251076e05ac00585170072046423e87250962215c0278289014a04b411081d10ada2e1a096c13f109d04ae427813f053e213c01c811910d6002c23a85170ea2013c42b8391025604e407489ef0f9e1fc45c8412b8016215c03e8865004221e41c880bd025a04ac47d812f10c104b628084750a2e1d441b680e913de1f3c4438bb28233013c03e8865004221e4005851707221ed4240813f0a76237c14f894b005e050a01cc84f072204cc09680390012013c1148205023227b40a8813f10e9054619a88f0827f01f4388411990d608a4027812d0722081408c884b001604fc144823304a203644f2413f825a01f44328335105221d437781e08073213c01c800b0a2e0e4403e8865004221e45b78251025a237c14f886b02020ccc029853d027e02f40a84039909e04b4080807d10ca008443c80390232212c46f829f1212218400581b1041a149406c88a904f906c6427807d10ca008443c88df025a040401c829f072223cc3a48c46825b04cc03e8865004221e40058517072204b4080890911be218402983330ba604e40a0884b017a0efc0d8853d0a4a07342af87cb0f0e1d3c13e8175041a017c149849b13e504ce03e8865004221e41c8857f056904b600481330012013c03e8865004221e41c888df097608cc128886b001611d428b8751072201f4432802110f2237c5c285f9009e06c429e8141028603a415082f7025a212a099c07d10ca008443c88df04521ed41c8804f040a01f443280830e92311c09942b5800e092415a43258b1215942df42cd8ef2199c30781d988fa17da0d8c1d9053e07841c8802103621d4c4fc887883b3076401088df10f106c61c88101020a02240d88205045200220ecc1d907220b341288b6f09750b3629d886b0722020c0d8800b026600240808b6f027208cc05e89e483b30e441b68101010606c40ec8251187107661c8836d0202020c0d8800902670ccc0994151977e27941068b7082672e1403580ab09e60542087c0590a76259a085c3f700621d22056c14b028e22c2005c39110de002c29c80ad08fe232a056c86f001614e420f832503b204242998575036e043c085802110d621e442586df0b2602b2087c86f02120e44471800910de0424299804f064a06dc2ba886f001614e420f81d907220424471802110d621e44fc86df0b26174c42580ad815a1f9c443898e815b157c0e686ef0b5621d426d832d0159002e437899910de002c1c8810911c600245088389101225c412889bb014e079404580bd04660c940d488d70372107c0ec810f004221e442588fb0dbe157c43081330bf217ec28f41338b8a0d2c00a847f08e6179c40187fd0f0e1d3c44387f106c208341108215044a283439188e910e9002e4378999064a0e2446b839110de2024099802d052617e4005897104a204244dd81e5011602f411981a90372107c0ec810f08e611fc506802110f2212c43a85c5002a23ec2af85e710c2200c3fe834b025e0b321c4c32510de04241c8814100b2014c4b8824d04a20e24044441f864a21bc08483910a6e25c4126825106da26ec04484d1071306dc23f8a3486db014c14f8140864b260c43742cd8f0e1d3c44387f106c223a410a872283b301f4432410f864a042403e839103b221744c188fb083a107c433808900a6043c0a087b10a6d076619283910212238c03e839d07820b340ec8852864b0e4408488e3064a214442281d982160764004432587920e440848983083e1074044805311f6043c09c832500422132192c3910212238c15042b591be2e9452781b10011095623e86a482170e444b8824d0215081619287da82a313dc30b412f86960952096c7c10a4901f60a8812d025e171403e886b0aba21bc28082b50542081411385a310ae21d45c887ef06da105c205887907de21821b6c151056a302c15042b582a2079c03e886b00b2))))) (q (q (q (ReplayFast.packedGroup 6 0xf5c42b42298452215a113c22710ad0cd619a885686170cdc42b42f387b6215a01ec03d15a10bbe3fd82ef061608ec13182f287e70f944cf88d8838b14dc2de40b1860e19ca009c501019a0d441e183f3016222b40e281bb07f2004c45142a78ff21f2c06c8a7a83a30a9c42b41a183a2210a0c1c1a103050b5616a885686270c5418980b8801f08f4481821d10061e1c3c7876b1366003c04a43dd819a2b3c2878ac10ab622c219cc64b07ba0ce41038a76882b27fc22943f188f617da1e7c351103d0efe2c385bc877b13cc2a042938b8a0a4a1dbc465111a08b21d4c3c117e50e1e278860f12350a4e4cd82e50fdd04b61a5812c84cb183c375423f87f208fc46d42618c7e18942fb897f0be106a61c382610bf208f412e887900422194304860b10ea21ac1328857069206a4420833914ee0f7432383a908761a4c34c8c230cd2139c27a86510962022422b854d081e06cc380829283530084432833906ca046c1cc83b714ee0f74323845308761a640d48c2309e2029c0fd43b78042219419c83dd08b50eb6278891687231f4436e42658c1621ac2fc823d04660994485886e84cb0e1c43c802110ca182443a823d0bf2182c435834904ca08d41198501072223fc1d483891096079c2bd83ad0fae1e1c11689b310c202f42ce897b0dae12c21d6c6b5074e142446143a989e207d429d891112be170a1c8c84117de03d43bf4389879a2f321c3c23d0bf208cc304877910e90e1607a80d30e75003616182c5001a130c3fa434f869e032c5f2436d86960f0c5e6425b920a096a1a9c4cd11ba17ac24f43338b221702195c5cb0c450bfe321862b05fe0abc21542f986a20ff449b40ff81fe1cdc39c85cd046e1e9c56c42f78b9a08dc5b642ed956a215a172c6b708ea1f343fd8af701d50b8619c885685a30f3c42b42b585f21b8a150c3cf12290a4e425886110de0f0c027428f93d20acc17e85f0851709740054289819620ba025c4e30f7e012a0e9c6330c761e820e1c1c303a61ca213cc5570a1909be28285031105098e17889d884ab1b54333869312a621fa011c02310b509461e286c316f209b44c9424d8e7e13ea0ecc2530d820762124c7870fe22922117c2331379084e005885a840b2aac44142039146100c0c941d1865618020e3c96f0b7a170c2c889ea836319ec43186150d2506b62bb81c6834f0fc41b841a58cc618ac1d486e282a320e4296400f801e0064137413f86a6275a08cc4550232114a02ac1f50a76015422a845b082e10544ff80a913aa2f0c2e1413985ca114a08cc1e312a5032630e8990815f17744b785be807308f44de40318022308200ec3510759002e427800b007204640578139049a0e3442080310192215c09f812b082e007209fc0d3034a21840648857027e1f1442583c3069609341c6815114a2253c47780a7013e1a641498b7d041a164c0c8c04f10dd054606981a510c2032442b813f0f8a212c126838d003a088c22c80a70112069c0d5855f07860d2c110827d009e1e1443787c9130e14cc296849310d504fe1a585f90c2a21ac2e284630259007643c81a510c21f1442583c307ca27fc04589b1003a21aa064c38d07ba27443238ab5167627fc4c280a7019100c601881a510c100c643a884101a60e34018841713a204bc42b40319082034c018412b825624fc22c4139815e046401c800b109e2fbc60b84170816218409c803190ea04bc01888568273102c430834b13fe0e344f087c510d617142fe8463109604b41e18857056e2ad41ee8647041a2612099c5870aa504b61e08221056d04ae0fb8458803b032c1a585c5044217f41b0801d132a1df208cc00b10820464021411f835a154a08cc84f00720cc442b833f10ea2e443fc81a50f0e08b4430410f8b1616fa057c00b014b010c42040398016210401c80438036219201cc84f008600e44354043871a0944309875f071a10544ff89fb13bd00e6005884f004600e442b82ed0086218202ec7850f061f244458b7680870d2c11083c117de26942324039871a09441c184170cf600c61ee89f5080d008e42782510016210443a861100460cd400d8865071a23ac5d488ab04a9008e42b884f0016005443a861104a221045f7801b10ca0e3417688eb067e2184148828b17321d7c1e0834b070e00d4106805d07ca105c0748361011621e43be87850d861e4441987410f920e8c1d0811f03220a5c14d87090fca205432d86dd12a22aec2d385828017213c0188875001609443088118801700e4427807d10ca00c443a802110f2002c28b83910902010c43580590c2a046412680230106237a027c52501b223e2011c615065a1d2404480231199010e427803900620294027800b0a2e1d4442b807d10ca21841de8475021e08cc4d688010f5e276c4d688010f5e1ff43f888030f0e17f423a85c504420d2c0218bb706c218ec31980af0f7a1c1c14c8202821f213c1c8807d10ca008443c800b0a2e00c443a87510255029643a800b0a2e12043a8807d10ca008443c8391021e21ac052812b91be0e1c02980e913ba0834168411980fa219401088790722226c46f410f8c2a043a052c2330016145c3a8885708ea26b43fe8801110e1fc43d785010c62118c4c481d701d618ec319850d015e006410985471105013e43a807d10ca008443c800b0a2e0e4447d841d076e) (q (ReplayFast.packedGroup 6 0x2be057811901c6212a0e3c63f1132206c37641438a6e163c4b241198ade0f7c40940e3815e18fc06c80e310c20f4c36785550286087448c878b0ece046408d880510b60d244d9895b0f0e0a9c4358095034b13c43078910823318fc1e986cf0aaa036408c8143043a24643b3873d04ba0ac44b7861f10820e6c1cc8b39154e2b3c31482af081621ac233882f08ae13c43c2830912a61a443e4826b031e183c25b823b1161050e1e9863f056225bc08c86cf0aaa10c4005884f10b6225c45f80eb121a0d24420886b12b6118c1f9878d0a29038e057863f0c3e006443c83c301c621040a1820d043a0884005844305c2216c16b8ac7052a1df43c882f882870f0c1a580d9086219ec1b0877d0f0a1e0c3e4888b157a262c2338703107e1bd2075c33f1239038e05780d903ea187c07184bb08860b84209855508b6115c42d839307ca222418d884f0f0e140410e82a7155221bc36c886a81c70d2c06c822106c20adc3be87850f0621ac3e4888b09e20eb455e898b0aaa2684233846b018a143c42787b70dfe2b9428082990e5e21bc11b8930815f2df4258856b123e2eb425d83b907a6212c4308221069602bc1d6886b01b20ada057c56b123e0f4c430834b097608845d6884b077212cc00c88791082032c1b0877d0f0a1e0c3c887410f92222c05780d1157a09443d083fd07fe100442d8729159e002a057c5c70c661752056c0cd1579012e1d08b79052e02b200cc0e30096191400c8589096100660758019015e24ac37240eb8d92012e0d28019009607d4071832512ba00640a1804b015e0eb42c8895301121a5434c86670dbe25ac30d404b8032012c0d2814312de071c05780eb0b22254c48e884e838f069400c814312de0c94071895c834b069400c404b8032012c0d2c4f7120e1b942c888d08097012c00c80e3028625bc192895d01d702bc2e1858d0a81012e2788019028625bc192872d12721d44420843101c61b4433d804b01d616b436783b907a60f7c42586f3019a20f441f84b1096621bc430821b0a020d2c3be831b0b6a156c38140eb8032038c4ae80ae809700642788143009603aa0a1c32f146d03ae044896f0665012e00c84f101c602140fb81c7064a257200cc01901d6012c2b584eb12aa050c4f680a48097012c07184b0828719ac15a86948097006402540eb80322df4025c5890aca278a00cc1430b122df405281430b1a16b400c889504aa17e416682330b2216cc33385a70d2a0c2429d86cf07720884435884f08c609ac1b387668033050c2c6886f028616343a8853b023615d433d886b087a11d407587cf0d7a1fc4025801903ad050e071814309d613dc2db86e50dc219ac04481af0aa612c20c2c5c50bfa15f20a1c8650286038c00d8841053e257c2df414381c6257c21985be81c7198c370863f0cc618ac2c886630c7e0d6434a832d134e169c49280e3059a206c1298ba30565038e07185ad0cc618fc1ac86950b22269c04480a112d20cb44a989630b4e2494240861b093e16e438f800505662e8c1ca81430149038e331863f06b21a542c889a70112026c4b4832d12a6169c4b18925102618ac37181a503f210ac1f18007000a07640fe861b030a26e407143598b2218fc27b8359011118862ae822905a9173e0108864898b1aa42e78510856f118c1b082b70f0a1aa43e48bb2887314e402c86150db211ec21c84c48c030fdc04445f181b220ba2f5c78704f9179e25487708003188400041e983d2212a2eec3310886116a179c2f31095174e231805c877f15941df45cd8556212a2e5c63d0b7d0af618a8217057915de0f7884a86b7218410e835a8a43130422b42e58c2a09c208cc2e5023109ee2bb827b0a41126e0fa849a8b832d0c59a45b58d8a1fb2209c38f08860bb43288413064e114a297c30713d90fb61f68a288a33170c2df85870a8112fe23f86be85cb23640fb852e834f03ec0d34291852214641f4429387fa1b0c42c429188aa23041f4400f8bfe003a025c5fd08c6171423a85b505ca0a4c25f87ab1276012c245425b84b60a42018c50100610b8e10e82e28217020c2f483f702162e5a156c2ad0c5516e6017871e818b1414062850e81a311ac068898a8b6b14042e2846305ca24d219ccbd309a50bfe19c885685770bfc42b428f85760a3a0f6c2bb03d9081e10388568b4f25f442b43d587aa215a2cec96110ad15fe4bb88568aef256442b40878576021a00bc01710ad15b63ce88568abb20a442b45579542215a2a4c73110ad151e32e88568a7b152442b42a18542215a0fcc2bb03f114863a388568a3f2f2442b451d977a215a286ca1910ad14264e9885684b3096442b42ab8556215a0b2c2bb02c9138e52588568987274442b40cf8576033a260c77b10ad12ee53b88568937209c42b449393ce215a244c2bb13d10ca6194885688df28bc42b445f9462215a16dc2db10ad11463a68856889f231c42b441f85762332036c06d10ad01ae035885685530aa442b42cf859e215a165c2cb10ad0c9e1938856855f0abc42b42ad855a215a169c2d310ad1076321885687f30aec326407180e2215a1f0c3e110ad0cc6198885680ef0aec03b407b857601ea1a2c2bb06890d1e15d834685670aec15942d985b2215a03ac07510ad0f6e325885684570aec11542d785ae215a16ec2dd10ad0f5e3208856866f) (ReplayFast.packedGroup 6 0xbfe43584b108c600643228589131e03643e587c70f0e222c2c682ff066e12ec17084c909aa1a6416e85f9041a290a2c6c0190c8a16244c787cb0f0e17c22c4c3df0a7a1b3a249c5550abe113e1ef86ce84e3183c13843f7884222d20fcc3b50aa216fc04e84930c421f52075c56504ba173c00583d303421b3c0f680eb03f10e5e212832d084602241f184f500ae0b941e3844f084218b412d82210b8a015c27a885b072e01143c1888b0bb211741fb84a70a7212022c3c06d0311147610e882b16b106be15784af0a3a0ebc0d781668afb0f8c26545738946127402b84fe8ae308dc4c9456f8c9e132a2b5c15b0a3915a625f84f10bee0ad423e452b914a14aa2b3c06d015501d603a82dc816313c405884ea8247100c091456181be037400441dd8b7a249c0ee808887af0f5c2d341fb887a132a0b6c16d03f515760b6857281cb05b4072407982da01e203bc16d00ed059e0b6816682d305b40b440e182da03820c4c1891095062e0c5884a830f061c42543e187c2212a0eec1dd109515062b7884a83b7076c425406d80da212a0bec17d109506060c0884a80e301c442540df81be212a0bfc17f109507ae0f5884a83cb079442541e783ce212a1ecc3d910950f461e8884a87bf0f7c42540dd81ba212a03ac075109501ce039884a8a7b15c4425415f82be212a0bbc177109505e60bc884a82f705ec425415982b2212a0abc157109505560aa884a82b7056c425442f8da210ba28dc6d10b3d145e36886768a1f1b4433c450d8da219d227bc6d10b4113c6370887889d71b9443c44cb8dc621e2263c6e710f113162c88878897f19b443c44b78b2e21e225ac66f10f1108e2118878884b109443c441b883621e220cc41910f1109e2138878885310a443c449f8b2621e223ac59910f1117e33888788823104443c4417882e21e221ec66b10f110ce33188788843199c43c43ff8dbe21e21f1c42110f1012e1e2804a812b087404a42738d5209ca00ec3c500390d0628d801882170d04085429386a20a4a103c4ad040d0c4e00d860484f7089c13d42e785ce0c4a153c21d054d0e1600a838487530d2c1d443678abe0d9a1acc35106b1088e3628222834f1aec0d342bd879a0af2171cb3905c50bde35882f686a7131c1a942798a0609e202ac38f00a90b961a082e485ff12b417f43d58a7627521e4c2d10a790f1e1a085e88777005c5a343878c7e22621abc09d09950cce301885b01b20e1a18dc58910f10446088858f0a590aae26d85aa802f005c00d8840802f0f2442583bb078e0ee4199808300da218415582af083a0b6c22f82d9041a0f94184855d004221e400b831b064b216c5f6884e85570c941e383bb0792212c199886103ca01b43a18acd078e0eec1e4884b066621841ea81e505560ee42864333877621841e4884b078e0ee4199815706ae0222199c3c90666212a1d6c6a90d560ee422183df04422734425417182e205d40318992833f21ac0ae8463033e09aa10bc0d90016085c430827d0f06222c00c846510e90e1e1a48217062a1d921b3c0cd039205d20efc517090601643cb88bf0ac227ec0ef89f686b30f9c1b7406b81061574035822905b90d5e01081d183a221e2199c8fd0042248443c4325804221e20e8c1d1121d0c6e210846e859b0abc31542b58b1a21e2158c0cb0f290a7e292898f0f2d095638288b10dfe0a6c1ab8aa480cf1c84033424d849a1a42129c6870d0a12d20c6c18d1095094633483030be506961e081a4844718cc399421b925a208c32441f985a20eba0f7c57b1645076627a882c838b1e2442041a58fa6208c4964185903618aa0aec60b10d5040608080ba82a315a4425410f95d6220a077c1510aa503ae0e8896f0a8d038e00381150db502be1d083a30546052c2f340278b0e071200cc67b015e15142b280e3086212ec00c802703a620ec37a4019803221e40758841015e159407184bb02ba21841e08ac70f0a1f243be86c317de151427880ef070e17141f78501021e21ba077c7cd069600542e185bf0a6a15d44378501127a03bc56088ff0b6a1f8a0aec0af0aca038c0758bef097608840ae85f111c2212c40e885a82bb02bc2b280e307a61b3c316802709e212ec11080190efa1e0c3e6888b02ba251c1e985f90bfe213c19f89b1116e088c18089b482bb02bc2b280e307a61b3c316802709e203ac4208387126216fc43785750aa21e6c118885a804f02bc2b280e301d62fbc25d8221004e21ac4258463105e046602e87850f061f2444584c50bb1044e1e989ca821f161c2dd4027815e159407183df03de043c36780eb097612ac00c851909ee1a3c01384570aa2057c0ac815d13fe273c2178113073212fc29940eb815e159407181f5075a046429b847d01d60f7c367810f0c5a04d40c385510ace136c34686870bde21bc4358475030903ae08c8537015e159407183ad01d612ea087c0e3015e1594367845b12a61a3c0874119815e159407183ad03ea12ec25583bf0b8616f427b8551004e03ae425807b90de03ac435402787be0624013807a81d7036451685f081c700642e78878815f006443c85cf015e17e45be80e3067e03ac34c886b09d612c42fe889681c72df405785f90032213c2ff860b10d613c41c381a512621a64258886f12a615ac48f83ad0b7e26741dc844b108215d40da83ed1849))) (q (ReplayFast.packedGroup 6 0xbe00184210996106c4a98419011200fc258801900061084265841b09e2166c208841712a61064044803f003e09c444b863f1026071c12686950aba148c29385f90146029c22d8399027602f406f80dd00120ab4017805187822182017c86b147a088415b401f80061084265841b12a61064044841709e200642208445003e1844017859b007e09c4258863f038e1a54291852701460504435884f1672210201fc64509de1a52017c0030842132c1ef84430836254c20c808904e213c424f807a803f000c21084cb0836254c36586928007007c01f860f0bde000c01f847b07be0f4c08e8018803f000c1ef83d3007e0064017801f0cd200fc27a808909ce198400183df07a6006425880510b2a0472028c0230cd200fc00f84f50112139c33084b100a2000c1ef83d302c20062028c1b5023d007e00186cb0cd2000c1ef844307a600fc307801903b21a642c6844b003e00bc01285f50466014429f8a3b018d014629c811c803f00fc307800308860f7c01181d90b1a1a64226844b0cd202241e98019005e047451d801f00ee2c2422e8051094a14e4430884f10b6210455381a90349014624c805b0206041c072813c803f11b426c801f094100be23d811c8047000c2aa83df08860f4c1dc803f0c1e0064011847b005e14e4420886103920334563834b0442270448c8785006a1cf43f387c902421454074845d0e0212842ba82aa805f280c500855c804721bc00183df08860f4c1dc801910c20d2c159400380a2008c020803f000611ec239802f00310146028809f0106058c439409f803200fc001847b0a36027c011804100a21b242a9835302bd027e0118041007e000c23d847300a212bc00c8805005e17244088165019e0454205838a805f21bc43083a7163a08b2011c03f000611ec028860f003207642c886cf0a9e21cc08e400380a212ac01f860f003217d42f78669013e000c01183931036095c002847104a607642c886cf011226d42a6802f0d1607ba017c025026e1282011c03f0c1e17bc33480030ca2027c2fa82330522116c170833f018d000e04f803f0c1e17bc33485f500a2045c19f800304fe09dc47287488007006401f860f00a212ac2f7810b0d0e009429f85f5095e010406786c9013e045c19f825d046619ec2508b97005600bc001887d0a6615441da818b0046086c430410b807e183c2fa80510bde027c08b8669003207642c886cf0a9e1534085887302c1045e33484ab0c1e006412b8399000e0014238811703b21b3c02d854d0946128429f868b10fa1c0208bc6890d0e116c61984a0813f00fc30785ef0cd217d40288545095e12ac00c880506d2210408b84bb0d9e033c31686890d0e1724012853f0272082429981b90356022404f81eb0942033422e884f10c20f3411089ab154e099c393420986f2203209cc37f06fa04e2012c49d004a129208bc03f0c1e17bc3348051003205442a786c90a9a08c40ec811d04d21c02085c33f0412042c43d80888217020c0858393022d082619f84ab140614e443e8003021a11c430041ef80ba06cc0b0c533023b21bc1b6886080bb114c22b86510731014601f860f023a0144001805d0ec612c4273864518820764367858d0cd21334250805b100a095c2fa405d823a00fc307805d0bda3104258863f070e076421d8341051e0b8202ec11d00a200fc30786d7096200fc273860f0c8a1a4434c832f05c21b3c26681d90b1200640b0805d0d4e0bf208ec03f0c1e00640f7847b04121b5c25884e70c8a16240ec86cf0d321334170811d06a728f417ec47b071221ba159c221009d082630782090bda0e1c62084b083df00fc30785ef007e183c38e86610962139c32281d90b1a1a6417085f5046608244da80c7909e21840d2885a80bb193c01f801908e611ec2f681ee80a300fc307800900ba031c36b8051096107be08e886f10c2216c359857b074e0ff41c84051807e139c30786450d320b8436784d50aaa1a442c681d908da162400c822b0bea11cc08e8015056601441a98033017a07bc45c42b3909e21044378b1f10b5047601f860f003220144ff8841071614fc0e480cd01d2129c01a811d0e7a220414440c78c1e031c27a84e70962198431f838706821a4c17e82b305c1031e3078019122212c4322846d0b1a1a6434887990bda201429f849c80bb00fc30780190db211ec25884e70c8a162423686910942163434c8669006a0144170890b04ae002c42080cd043a07241e689aa807f031c435805d0956006433d884f00460cfc1a483ad0b1a164427d80d9131a0a9c04e87cb08860b743c3803e875b0d2419f801908c6010415383df02320bfc5f7411980820884316811911c10a9e11080d9131a0f3447c405d90d6031c0ae801900ba16442c9821d1672263c23182a7075a21022c9c05d01b216461ef81510d9d0176316804100ba163e05e8bef08c603640f38b5907be05443fc81870f0e057c4b9886080bb0104110862d0032118c59c805d160a21044d9855f10b60f7c40244ad82be08c217fc39303ce116a063c86b05fe18fc00c84ad0cc209342fc8897109e2ce42318493043a0dac42087670f5a031c4c387cb075b1f1c3c3888b1366175c42d83ad1009031e231863f0cc2225c06c80c707be201442d81c708e6293424584db0d2a0c244a9826b031e26a22c6c61112f1) (q (ReplayFast.packedGroup 6 0x21aa100c3310b3907f603685870c7a06320f0c45508a6078c4a641dd8aee0f4422b4105820a2f5a025c637043201ec42387930ee60e8415e829b0095075625f84ca826b13cc48b40dd85e615dc208841b007e1064260845b00da06342c380dd026a07f40ee41cb90de21ac30e847d08c217d407c822e836721ac0ae84630a390586615884e82830bcc42d808f871e0582034c14100d2219400d8841003221d412e800b10b6023c29b805b055a257c5fa84be811f01a4432825d0016216c0a0801910ea023c43740a582b213c405281e10365023e35d83190c6e006c420801704422fd402283490efa1e0c44987751116069c16282c908ca21ac047806300c205641f2836f06e20ba40ff80f9111d056627584cb098a0292047c0450e161e7c420826710c2248c14b808f03a9050603488650036210400c88750516005400b815901b2216c4df877d0ff6050415a853700b613ac156864f07ca257c41284bf01d217142fd852a8283006c420828b02b2216c4df870b0f3e1df444980d9002e006443a886f0a0228e4435853b00b20804240829108ba119c23584a3056621840a08249050a0a0c0e542b3802a0d242e2881f112629942da83590d8e03e4120888283970d240d384eb01620f94284894510c20c840e589228493006c420828b10b605644df877d1126005c06c886f147221ac100848100b214ec148845d04910a464df85010f0a1f2406c851084930c6c26282871296139404484b1096a0aec26542018a76184c10084f1014a12fc0f0895f0b79080642d8349002a131405284cb07ca26dc1b7415980320f842a086cf083a0f6c258831b0aa6057c0ac84f109d602c422f842a83a310843088696823b1a7c08e81d1011106f63eb82490f9d06ce0d984d0828710842a44069909e219400d80691081029629d845f097e27b4044895f0d3901a60348865014a00640f481bd056a0f5402d84eb060e050c04441bd90d6052c3c1888b043a1e143e480d90a6e118c2eb86a90a261554156414b843a0802034c865014a005c034853b056501a643280a5043a08043c287c901b200640f487830e1a222c43789890eea005c00d8069062203cc135814b06ca21d45c886370d4229ac1088b5905d2091c235876102e71c6c023414b843a08043c1870d062203cc13587850f9203644c487750efa224c00b801b10ea216c31b8349034e08e428e8a6b113a1c12034c865014a087410087850f92036400c81e90f061c34445886f13121404387877d0f9a005c00d82b710d621d418e80f3006a01a42ad8ab70f46052c2e284810c3206f20a5c015057211e42ba8b2a80d300d443a80d9043a035c474851308ba01a42408619094501a615c84c5052203644f68089011613cc02385c30e2e257c3668721156e09c40348861029605ca15cc4f109d60f5422f842901110ade00c8875043a08043c1870d01b21df4449870b0f3e005c18e80f3006a216c1ca814110c2299459688ec82830cdc0e889ed028203a441a88f70fb10ace437886b01b20d7203fc717101e011c03f80970cbd0ab615a805b0b7a14bc275429188be01da147c4b500ed076e1088484814b076c05240ab88f602aa0edc84f10ca006414781db03d3182443a41db862208640f482910a76099c430822d0f061c34445875904d608cc43a863703b50a460f4854110ea005c18882190c6e01ec3b982c900be0a443fc846510d50a4600b82190f0e0d8c4a480bd10c20f640c6428f909e006443288750c12087418e81e9051e1e0c386826b04661d6444582910a76076c316854107c21b3a0edc609150a15042e185bd09b60ad40ed8682851f08744a4828f0d3e2182148c3e103d2005c43a886b052218b418e8609043a0a3c3c1870d111609ac0eb82330ad20aae4af86ce851f087400b8363129202f443081d1023a0a3a148c609043a118c4cb851d0ff20d2c3c3886106c61a7c0e8811d017a0a3e044806d0a82063208bc11d03a2045c0c6427f884607ea13bc41107a20eba138c3e308dd09a636388b084cf15041ec86cf03d2006429d85bd0b86131426484f307f202242118bda84af1894375407587b601d2129c15f0b0e062446c82cf07650936208811382be0ec202bc4eb020e115a00fc5650662101c150896f0a8e044c53c81f909e6015c00f4005800a0ae431042098822132a0dcc0d3037107be341864f0215076e32789af0bed009e2b281f5004d076625b85510982161c01f8456838f00fc27541b98022283a0bdc2e109c60b5c16e82a902fa06040bd806d00e2022422b8a13001106d62a0844e834b135416e418b863600ba0c2c557104204e20b2c08903d6115a0b1c87302ae02220b0c55703b607ac2608414827b07ac044413988a61154193896e826f07dc592411f867a00fa08ec4250d3e055c1d8411780da022203cc3e5099500a616c82d7005201e208ac4f50d29042e20b84ca820f13144fd4103856a13aa072c8750c0e21aa055c4bf030a17da026c04d09d202aa06fc34308b1028e21084ca813f105c22c40839402009200ec3fd003a11a4025407b8e161fcc59e4077884e132a02dc2b509e100fe20d8419011100be20b84ea803f0b3c0554003803e000c21084cb0836254c20c808904e2105c20884f1005e153424f84bb0d9e11f431685ef0bf21844028886b109e28f4110858f056d) (ReplayFast.packedGroup 6 0x16430a82270452237400487350ab9015e43a8335008209741f086cf0a7a0544258800b0866015c34986950996185444284fa80b701ac432405787c2173402b856b0011015e038822905b5010e24f870080670f842e68033083a015a006c84f0086219402d800d000a0f2c0e68311029603642af87850e161c3c3cf86ef091a05d421f806300c201941f2806f00d2132a037c19902961e0c445870d0efa1fec00a83cb04320c442e285ff0626098c1358aeb0ae21022034c42110e90036002886500b61bbc4208017002a08ac10c831110ea01bc034800d0caa1b3c1ec88610696065c3be87850f061c2c3c387c90e1a1dd4445879f00e612c42a28083090601dc2e285ff09a6083c177821f01e62bac12f81d311061c5c0e18505008e10fc357808d073e0b0a03bc4210c1e01dc3b483450d25020e10c815d04be020a039c6cf043200142598083013a17142ff85d704d611741198b0900be01cc0bf817905860a54105810100110276210860f1881020e0ae886b08c629ec13c83730bad003600b821906220a3c219862b0afa132c14a886107ca10a41a5819701121df43c1808b0ed21e4438687750bf20e84079893308c60032034c017002a18b43658b7d00d221841a5819717f206cc3be84210c1e1bac3e684f10bde21bc2ba8b4e80df005c1888a3d10b62284189877d0e161084449879f09960f9446d843f046a08e40e185a91176256c37d405b90ca001400a805b02961df43c287fb0f92263c29286ef10d6210414f806f10ea21bc02081090de2266429685c50bfe11cc23a85e10652193c34984950b4d01be00b885b10ea21bc189842104c9016e002886500b601ac1f0821d002e21d402086cf02a214f4258827108660a3c43084cb0c560d2c0cb83e508520a543be832907ae02243c8869309ea0e842fc886b08c624ca035c6ef000901a61f1811280b70f8400b86ef10b621d402086cf02a214f425883130842132c27881b70575015e25f82cc8067158432a811703ca0472002c06900320014019887500ae0f7c041844307a6218402d896f088a0384066812e80b701a4002803300d6016c041406b805e041c04f405b80de015c1f283df019a0f4c4308443003221d405082b500b60edc035886b0a6a16f2037c06f08b1020e0348005006621040d0805707be21840fa85dd00fa088400c887501b209f409787831116119443580a509a21d7426282b50169015e09b803f013900ce0348083021600cc02b83d307be21842218005003208841a580e31082032c1c18233060a04ac184884f03d22852071c02f098a042c0fa809f05f60224054801910ea042c430821701b201ac48b40e188be132a041c06900ae038442083d307be21842218019010503860ac803380d200fc045841707ca015c1e983df0066110a02bc00500d2015c04ec1e10995015e0348411007e07dc002845b0152026c009830b0116105c1f28033803221841e2884f10ea07a421a804a802715040c685cb0311001603480050882040c1e9803304ba0f7c430839310820e34009400580d200cc1c98841071a097404e8103000a015c430801390de216c018801280af15dc02b406f849227ea002c069013a040c0198005072621041c68431073a0384066886f10b603d411083cd104a01bc52c40e189d6041c0ee409d80d200cc002839310820e3400c83e50822112404e86cf01420ad402d85bf0c4a03ea050c86f10b60144539409d80d210440198005072621041c6801910ea15542a08861019a037402d806b92be04bc25f400580d200cc1c98841071a006422180a1056a040c208841b007e1064224806b0d9e249c2df862d083a14d404e80e5000a038443080cd10b621ac2e9864881c3161c557818c80d70284081803f083610441f28443072621041c685410aca218407081690d9201ac2a0895f10b609ec1e18a53115e0022050c443072621041c680a101c61b3c275831b0a3d02861c98841071a00fc22480ad01420e4c1c6884101c7155406ec86f0372216a056c3e50aea21bc42d8a3d15e9028649383bd0b7d00ce00c806901ba0e3c420826700660f7c1e988610107213c43a8289062a18dc3be87850e4e1f2405640339082099c034802f098a105c081810b031600641428167019a2184019812f10e900ce0348841082e062c0858103005e131413382850032059c04186cf0c4a0fe426b84cf0c5a21841e28169019a0384115857508be038c4b7808908ae02840198009017603a4427886f043a07a400a81bd1279020e0348417010607544af408380d200bc2d785ad04ce105c08180190c3212040418217842e21aa142c0190a8215dc0da84570c4a1e041fc80e309ae12240c68189075e268a133c069082e062c017844304ce147c36740dd81ba0e62133c4c50b62148206ec0dd02b1059e1d883af02ce001c244415980d207d41338019109e21d442d821d062a18dc4e1815909d6187415a847d100e067a133c0690886115c2608249898a13aa117c0190a8206d42df80fb89920fe206ec39900d203742088861088200fc04583e50032213c43a885b03d20d6c1a880d9002a0f0c3be87850f06012c4128aa911261f24445836f01f613c41ea84bf0366257c53840fb856a0c6c437851f01f603e43678b430aaa035a06ec41110c200fc00c8541073221d406e83b7026a)))) (q (q (ReplayFast.packedGroup 6 0xc43a86370096210414487850f061f2444588c90d522a22025c11b003600e4006800310ea182418a8637000e0f34110800500f620643b98a6b05920b14031829500ce21841ad834b05320a5c025805d0f060f9438684cb0382271c32782470d061d8426f817280cf00342088c1a80bb18dc11083cd13fa1e0c44588c90d521c340e082390c122bac18a8adb0efa0d2403d87730592018c15e8a6b0f26211c025899307ca0fec27582550aea15642a54007801a00e4001801b0442001443a8637062a1824003807910c201441a5805d10822fbc4b6807b0a3a1e143b9846708d61d043e481cf15562a8a02ec34b0236019a003c00d07be006c01c800310ea182412e800500ba2fbc1cc8841082e042c0ea80e10c9e2a9c32a846b0d9e0fe426b806b10c20e6c0b1848903d6001c0c6406b8c120c5431b822107820d2c116807b07d61e143c188190f92222c3418aab15d6137202ec00d071e216c1a481e7023600e4001887507be006c12e8221000a019c430841103aa13ac070805d0caa021c1a3824d0136166c0c680bd081a26cc23d87850f0621ac3e4888b14f5019e30483150c6e08841e0822d076e01ec28e878310321dcc233846b0e1a222c16480f315d60234033807e8037006c03580051082084c14487850fd61f2438787410efa224c1e68221069e0d2406581c90abe0a9c1b3848d139222ec4ad848f1556018402288a30e8a1bec11f81528037213c006821300d621041ef8039000621d431b8221000a034c03b877d0f061694449888b10de265c00d886b0c26242c119824f14b2236c07483e50e02115c23a813c80d700e40068003012e01ac430841103420f4c1f4820908aa021c4a6406b80d6213c1a583cd044200e40068431000a0a9c027886b10de1e5c02c861308f6227c0ef40978726213a048c41b09c213c2034c45308b607ac01f405b8abe03340628204807301a402d800d000a02441e685ff044200542e2884105620724065877d0f0a1e0c44987fb0e1e1c34445803d15d62a3c5c8862d0c7600e442d84170216193c2f18237012e218460c81450919025e42082b10f0a1c3c06581c9079a124c0b84039955220dc01c82f1033a02e2048c00d00d2016c42080830cf62bec1d4885b10c2042c25c827681070f7c43a806505c6216c20b810b005e10cc32a86cf16fa1a2425b816480d301a4427407988220f4410484eb08aa114c0d5894c80d30014006805b00d20884145807900fb21ac42d83ad00ee2fbc24980e680d301a403cc87517221fe43c3822100ef084c5f788e080d3084c1a48841044200542e28bef11c21df43c285a511261f2443784371556019403784f109d6193c1f28411007e0dbc1b888610116090c07882231161019620c81fa800f001c559405b80d217fc02d800d000a0194435863717220c5457d84df0fe6216c40c81ee80cb21ac03280738442157c15386ad0e9501961ef81e7044221d4402885b06d601943b387e908ad01ae006805780ae213a034c05b001a0014435884f04260d24153805680b7016c006806b00d101c620d803f12a60452035c01504420f34035863717221fbc3fc87f30f9a1fec3bb884f062a2bec15e82c900c6216c20b838f021600bc3278575171608cc11b8bb10702218407481090656141c437406b879a120c08d884f00d6216c43a8071087a042a038c38f082e194406f8105011101ae11083490fa6003c554877d0f062fdc449870d0c6600e43d9819d05cd01a602d800d00d2079c035885b15f6213a035c417071e0f7c22a4069801a016c2418875109e046c1ef880510b6003c32784cb00cb0f9420880511551006e19e89fb007e006a02dc05b10ea003403e885b00ae08841e68b9106921fe43c380d906c1016e006805700b20e4c03e833f0c2a005c12d800d00fa216c21e84c7067e1854349839308a623c4106800506920ee45be849f0321015e0f3839307be115408f82fe80a70b1c0b783a4808b1c5c3ef80490b0a025c2d5400d801a219200dc47509d5005e494825a801b006c420801700ae0034002825d008a084c1a482a7071221ac4378439188d011612e821301b2157c1108015079607345fa83bb069221d43be87850e160a9c1c488930e1e1e7c435886f091a05d40318061008a21844918359028e05241868942808b18541cb827f00de13aa00bc8650036210402b800d000a016c432825d042601143be889300d21f6407488db0f06222c3e68221002a014c241861500ca090c120801710de1e5c035843d0a5a01be24f847516fa0f1c0444017808a1df444987d90e161e7c1a480170a02069c07c88ff0dfe1bec18b81c3087d01ae2e284cb09e215d40db832d0d2618b45be85d5093e177c595886e80d30f941f3886107b201e421986550d9e0ec40af8b7c80cb185400a8421014610e427882e510de15d40db8089165611cc128405384ba084c43581d70c221084051824b09e20f942b081b70fb2236c19680e9046607445f183f709f6029c18f80530275016e432806b10e9015e006800510ca016c02b88750082050c12e821300ca0cdc43080170d7207342af89bf01b21df43c2870b11261c3c3cf8359091a05d44918243028e024419140658036210412e82130692005c0e68875066a01043678555137e03645e6878510de1c3c3e48175053e263c02f886b05ba) (q (ReplayFast.packedGroup 6 0x3541a580050d860f341108a850fde1fe43c8820f0eee014c37f8a6b052e244c2008704802300441e68221000a008443288750032000c2af85c5005a17fc01788610be21e143c1870f0f92222c29284d301ae2bac437863b006621041b38a8900b60afc356872a8067046c2f2805710b500be2ff85c501b20884002827d025a1df43c1846708d6083c1f7857911161414087402d90ea0064008800500422194001807310d6157c06c83cd0442213c109834911c2013c3be878510de224c3a0870f005a2104247836712b6049c0308202805b185419f800500420e4c0d0879700b2168c0ef8861083e08cc0168376802300fc42d8005004221941ef801110ea000c40285ff10822a9c233846b0092102c1d88033005d01262e2800510c201444b9834b17ee1df4319820f04de0fba021c01910e900fe0088365000a008443283df04ba088443a8003007208f40f380c7007e0f945548a27064a0b0419c403f88ae0ec4019c15712a500461098349000a00844328875109e0cfc005822100320f7c00182ff0b8a210403e8bef00ee1df43c2878311261f2444584371556004401788d907e60f1c2358118805f0f7c22b83b102ee057c5be86ce80231e44449834904420054002886100a21b0c1fe892f07460a7409f826d15aa0d32006c0971081001e11e85c50692182410e89b3142a1df43c187fb1116240c33f88c8800b012c003800d00220014019821d01b20034002855f007e000c0218417108200bc0e4857512321cf43b387e70f1216ac07488750d02271459a4043801a00fc00180d900860012022c3c3043a005446d8975035208d428e85d5108e119c2e380ae8087157c10e884110ea216c304834913662464553895b0f0a1e0c39e876708ce1f24445848f159e03045558aad0502170201fc0050abe087406c8015001a17142ff88410072072420b810b1232193c3fe873d0bc62a7c090403990b60b8c42040338066002c427885b0662157c06c84431082037401c820d042a00fc0ea84eb093e147c25881a50d9d00fe1a4855f12b607241f28411007e22cc430808b01da0f0c32486f713921e1438a87c9131e012201cc3490abe256c0dc81c911c224643c2873d0fce1f240928121091e263c28a8437155600d402280e910d611743d0861308f6010c30f84a1099212c2019c84f0516213c109855f00ba19ec19880d9088600e410682250066115c26584eb097206ac16a809902d900ce1a4841110c219243be88930066210201cc5fb06921714470877d0f0a1e0c44987c91116263c2eb846b108200e4019856e80bb0cc422188751082010425d80dd00ba01f42a1847f041a280c16e84d50ab9017603283c700de071a025c00d000e0044002804b00ba104c42d800310ea18242af80d9043a110c4d9877d0f0a1e0c44987910e1e1f24445852501ae23a4556806901c213ac3288457098211d443740698692157c06c83e5082200fc46d8861011608d411c83c30e4602bc0df826880bb012c08d800500ba019e2af805680bb0034003841310b5015e06c85ff13660c3c3be87850f06224c3e4870d1116035c04a404b800e003404b884f0bba130c0f8803e80670f944cf803e80570bcc047401b85e60cc417f40118022001c0068005003600ac00182f317de21d4019885b082e00bc0ea80e10caa1b3c28f81d9096e04f2019c6091082097410e801506ca26cc1cc877d0f0a1e0c03c88930e821f24445886112ea2b540e78aab026100ae006801b0006087412e800705e600140f3814110ea1824015886b0c3a137c1b584630f161d9c3d6848b08e617d411988db143e09aa015c41304ba00ac36486550156075425f80908057120c00188750c1200cc430814103ce087400a82f30d9e147c0ec84eb083600fc260808b00da01a40c680bd025226cc021877d0f0a1e0c43788930f9a1f24445850112ea10dc55681ac8037087400a8007001a0bcc00285ff003621045f782e31672020c42d8aa70cf6042c23584670c9e12e42e4886106960d7c3be87850f061fec3a087c911162e2c0e78aab155a08ec11b88b1110609cc0a680b280370974003800d000a046c0a0801b10ea00ac481800f06d61ff2015c349043a193c26583e5144e0dd43c5867f0859006e00681e7000e0bcc02082e10976115c32a803f08661da4038861a8023003400382f3000a006c33d80570056084c005884f10822fbc1988069002221ac2a1803110de012c2aa853d0caa124427c81d5006a00fc224856680971b3c28f849f01dd00460058841109e184c00884cb09e21bac0564011909e184c0058bef1082084c25f86550d9e0f6c28f804b10de14fc00888bd0b4a117403b8573041a11cc2f6828d0709012e24f80fd008500ae00680070036015c427800b000a2104006800706622fbc33d82f310b628f402584b9005611fc43585430cfa21bc294849f07fe147c22b86cf02fa0b62025c2f300d2132c10484f107ca00fc224808b00da07f42aa86c912b60b740c9820d12321e2a015c483001a001c179833100d22fbc420867b000a193c25c8039041a0b5c03a82d5083a147c036802b016213fc24f84810a7e0a1a01cc5fb0b8a23843c287830b4a1f24445843715562ab406887a50f6d006e179843110ea213c431804100d212ec32a817b08662f7a003c0070036088401c800d000a) (ReplayFast.packedGroup 6 0x4e446b83c88017002c109800d000a0084432884105a2213c28f833100321594075801f0b3a112446c840f10d607e401883ab026621ba005c01900160034002802110ca2104168884f06621b3c10082a10aaa257c06e82af0a1218ac10682750506145c03b890b0f0a1e0c43580e515350006430801d000a1b0c0108865001a2104066821d06b60f0c59c834b0efa1e143c187910ff61d043e4888b0002110c00c81e90a3a1754108846708d61aa42e38011004a00bc507802910e900be1a583c30ab612a43b8899305d612f2012c467000a1b0c0108865001a25bc16f80af08020f72000c00d000a0084432834b0ff61e4459c83c3019a18b422180190d9e247c0f485550aca035c5078001004a21d431a862f00530014361802110ca0034435886f10b614d40c281110982115c1f2837b07461a8c17b8992804b00140108865001a078c4b781f7098200a415484b080030054002879111260f0c006821b092e25d417c8235000100760028841019a0f0c563877d0f0a1e0c44987910f92222c00c8875004a1554507821304360be417481ff005a0074122822508d60cea016c6350c5e00461a583c3000a1b0c00683fd04360be41748010804b006443a800d000a0084432844307862b1c3c1888b0efa1e4444986cf042618b41fe821b05f229cc00e82e903fe21c4122875b044a11ac3b685d90b8e0a8a00ec00507fa266c012401b855e06bc1d78b7f088e142200bc38f05d9004e02485f4802307fc0574003909e0014010886500060014306800d000a00844328443002221040058331008212ec24980dd002611fc2a1807d1406083416e84d50aba05ec2584013800a0084432800d09760104221833103620f1c2bf84e7002e19540098665098623542ee4017801a00142ae8029095e0c0428740138976010422183310caa09ec0bd86650c5208a404482d9001204340aa8181017500464278011000a0084432800380061832008c01108c617f42e280050042219400683310906025c109801310ea185c00d80d90abe263c24887c7006a222c4534013801a0014010886508860cc41d684bb09da081c00d84c30bba07c447a8028802300140108865001a1ba404b8875109e21ac00582e10c2a110c0018059002e114a006c00d10d6004401688c50ff21e1c00e8b39108217c400880050dd2008443281f507be00bc42d838f0ba2115422d89ff0152026c009402f801a21ac00880050dd21504010886507be23143fc87870cf6097430e8315043218dc4d980bd033e0634119835712ae17d2016c033000a00844328213109e00344358011044211941a487ef0ff21e443c3807703ea068443080510d860ff41b083a3017a03640a283df0a82061a00ec01d001a21ac008863713361fe43b58315000a17143f787fb007619ec07287f31032194c34184871281007600880050c6e0034435899b0fde1fec52a82130482213c01088650ff21e1c41987910d6217143298221069201dc0d0886100a21b0c09783fd07de0e8c09f80d901b61b74281819b0df9003601b83cd0022003418a82190906001401088650c6e03640178773058a0a54016801d10b600f4241803701b20074008863704320f3418a802f0ee60b2403182c514d61e4c002834b04fa0a5c14c89130f0610043868b6116690076008863704320f3418a802f0ee60b2403182c514d60af43c98609000a27f41a48a15108e14743be8783047208d4449870d1116271c575801d054a1dbc3b8876d0e321bfc04084a9080a011c07b814f0376060c0d1402d80220c5410c8637079a03640178773058a0a54002802110ca0ccc016803d90c20f4c2e4402f8e1607ca012c5c5000a194c1a886c30d6a1e443fd8833005e0e8c59786dd0a06051c23b87e10b0500361098037002208841e6834901b20d843be87831126222c5c8800d006600140108865109e184c01b83cd0426120c0128841007a21bc29a803f10c20f4c09b86eb11b20782012c02110ca07d40d084d114c22182006c84f002200dc1e682130692088406c83610f06222c5c886130efa224c24180050042219433d800d006600f4437853508f600fc43083d3009614c448f86cf0b5e009201fc80b125d00f61a480050a020fb453988ad07ea23fc2c08403012500de019803f0022182418a821904ba19ec002802110ca06d40f6854107be15dc31b804f00a621045f7803710b601544308051069625cc03d83eb142a1e0c3b9805f0e1a222c162818d031200f41088297016e05ac0c78b6080ab0f7c008867b036a07b42bb8005081608c42e481dd17b6055c17a822f019e14341f884f6806f097410c8365069223841cc8a150efa1e0c22a88930e1a0f943ec803d006e296a029c0110cf60014010886500aa04d448b84e507f2189c31289b5018e08cc2fb8261135d013e0088609062a0864002802110ca18dc3298a8515f61fbc3fc87f310b61fec3c3876b1032015417b8a550d06210411d84db017e00f401b85c30b7e1bec29a84f7031e1ca201fc0050042219401981b50a820f7c2bb80110cf6213c1098221007e21045f780770efa1e143c188930e82222c5c88613009621bc3dd80f5032a048a025c6eb04ae242c024c3050a1900fe43288bf026a233c268403380221ba4002402f8d860f3a00ec01d000900b61108a85005a17ac3fc402d8186))) (q (ReplayFast.packedGroup 4 0x6d4129851e800f002c0068001000a008443280110936216c06c89b30f06222c10e825d05a2006443a81e90ada001c55680130036257a009c0050042219400c878311161df4449800d043a097424d885b05a207d4367862d0a3e176c1088545004e072c29d81350b7a15444394011801a0004002802110ca07d400b800d000a0084432801105e62184005825d000207d400c8541036a147c20e802710de140414980130a7604d42de85510b16061c0c484c1011215841698b7b08ad004e002861d019211f40094011801a0004430800b000a008443281f506b61df43c188930f22222c0088017802e216a008c00b001a0d2c00283fd008a00b4021400b801a0004002802110ca07d404b85dd109d0006000884100160034002802110ca034c00a85770426004412e821d167200640da886102c207a4316851f069600741af886f0efa1e143c185010f9a1f2444588ff0b6a2b1454281da80170034002802110ca0d241b28841000215dc17980190a8206d42a3851f07b60f941298a7910c2130421786c308b6021418383030732002c00e886f0ac614041aa401d8a6a0efa005c4fd0a310006002802110ca0034000800b00230b4442d8451081617244b7845708de0b2c155400b90820034002802110ca0004066800b04ba0d9416883990b3a) (q (ReplayFast.packedGroup 3 0x3a4005886106b60f0c1b6878511761c3c57780fe8017102c12c40098002001c08d800d000a008443280030dd221d425d80230caa171435885ff043a187c5538bef167200e4233886b00122184361834b06be1df43c1881f1116140c37c8a848013110c22885cd0462102c256815b02ae058c2378009098201b40f5804d0961001e0008003000a0084432800d1082001c374841310ea216c25d80670045001e00680150002000c10e8841000a0084432844303ce1ba40158875147a216c17084bb0046115c2aa85c50bfe0f94513878b12321fc41b5850b0da6003a000c00d00020014010886503ea004400382d10a82) (ReplayFast.packedGroup 1 0x4001825d000a0084432800d000e046c004855f019a1ba443a84bb00461ac42ff821d167200e41718aa7123211ac3fe873d038a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2266286 : (runProg 6 (evenMask 217) (s2266286,get4 s2266286 0) p2266286).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1.H3 := by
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
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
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
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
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
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z451 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z494 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z505 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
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
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z567 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z568 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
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
  have Z611 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z612 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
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
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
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
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z769 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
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
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z865 := (m.upC 17 0 [16, 19, 21] (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z880 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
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
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z993 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1014 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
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
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1091 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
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
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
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
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1360 := (m.upC 26 0 [30, 10, 58] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1462 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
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
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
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
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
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
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1610 := (m.upC 31 0 [30, 29, 63] (by decide))
  have Z1615 := (m.upC 31 0 [30, 23, 63] (by decide))
  have Z1616 := (m.upC 31 0 [30, 15, 63] (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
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
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1731 := (m.upC 33 0 [37, 49, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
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
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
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
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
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
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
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
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2445 := (m.upC 47 0 [46, 63, 15] (by decide))
  have Z2451 := (m.upC 47 0 [45, 63, 15] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2617 := (m.lowC 50 0 [51, 48, 54, 34, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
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
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2772 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2879 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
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
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3024 := (m.lowC 58 0 [59, 62, 50, 42, 26] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3213 := (m.upC 62 0 [63, 60, 54] (by decide))
  have Z3215 := (m.upC 62 0 [63, 60, 30] (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3221 := (m.upC 62 0 [63, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3285 := (m.lowC 63 0 [62, 61, 59, 55, 47] (by decide))
  have Z3288 := (m.lowC 63 0 [62, 61, 55, 47, 31] (by decide))
  have Z3290 := (m.lowC 63 0 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3338 := (m.bitC 1 5 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3483 := (m.bitC 16 3 (by decide))
  have Z3486 := (m.bitC 16 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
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
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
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
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3853 := (m.bitC 58 2 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3888 := (m.bitC 63 1 (by decide))
  have Z3889 := (m.bitC 63 2 (by decide))
  have Z3890 := (m.bitC 63 3 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3933 := (m.pairC 2 0 59 0 (by decide))
  have Z3934 := (m.pairC 2 1 59 0 (by decide))
  have Z3957 := (m.pairC 11 0 59 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
  have Z3964 := (m.pairC 13 0 28 0 (by decide))
  have Z3965 := (m.pairC 13 0 31 0 (by decide))
  have Z3976 := (m.pairC 13 0 55 0 (by decide))
  have Z3977 := (m.pairC 13 0 59 0 (by decide))
  have Z3979 := (m.pairC 13 0 62 0 (by decide))
  have Z3996 := (m.pairC 19 0 59 0 (by decide))
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
  have Z4002 := (m.pairC 21 0 31 0 (by decide))
  have Z4013 := (m.pairC 21 0 55 0 (by decide))
  have Z4014 := (m.pairC 21 0 59 0 (by decide))
  have Z4031 := (m.pairC 25 0 59 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4047 := (m.pairC 26 0 59 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 59 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4126 := (m.pairC 38 0 59 0 (by decide))
  have Z4127 := (m.pairC 38 1 59 0 (by decide))
  have Z4137 := (m.pairC 41 0 59 0 (by decide))
  have Z4143 := (m.pairC 42 0 55 0 (by decide))
  have Z4144 := (m.pairC 42 0 59 0 (by decide))
  have Z4150 := (m.pairC 47 0 59 0 (by decide))
  have Z4155 := (m.pairC 49 0 59 0 (by decide))
  have Z4159 := (m.pairC 50 0 59 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  intro h28 h44 h60 h64 h122 h126
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u123 := (R u122 (R u121 Z2930 121) 122)
  have u125 := (R u122 (R u121 Z2931 121) 122)
  have u113 := (R u122 (R u121 Z2932 121) 122)
  have u105 := (R u122 (R u121 Z2933 121) 122)
  have u89 := (R u122 (R u121 Z2934 121) 122)
  have u58 := (R u122 Z2946 122)
  have u124 := (R u126 (R u122 (R u121 Z2973 121) 122) 126)
  have u114 := (R u126 (R u122 (R u121 Z2977 121) 122) 126)
  have u106 := (R u126 (R u122 (R u121 Z2978 121) 122) 126)
  have u90 := (R u126 (R u122 (R u121 Z2979 121) 122) 126)
  have u62 := (R u126 Z3158 126)
  have u128 := (R u64 Z3264 64)
  have u5 := Z3893
  have u69 := Z3894
  have u3 := (R (R Z3933 u60 60) u124 124)
  have u67 := (R (R Z3934 u60 60) u124 124)
  have u26 := (R (R (R Z4031 u60 60) u90 90) u124 124)
  have u33 := (R (R Z4097 u60 60) u124 124)
  have u97 := (R (R Z4098 u60 60) u124 124)
  have u39 := (R (R Z4126 u60 60) u124 124)
  have u103 := (R (R Z4127 u60 60) u124 124)
  have u42 := (R (R (R Z4137 u60 60) u106 106) u124 124)
  have u50 := (R (R (R Z4155 u60 60) u114 114) u124 124)
  have good : Claims4 f s2266286 := ⟨⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u3 3) u5 5) u33 33),Z3791,(R (R (R (R u1 Z18 1) u3 3) u5 5) u33 33),(R (R (R (R u1 Z18 1) u3 3) u5 5) u33 33)⟩,(R u1 Z827 1),Z1569,Z2653⟩,⟨(R (R u7 (R (R Z317 u3 3) u5 5) 7) u39 39),Z1005,(R (R (R Z1817 u67 67) u97 97) u103 103),(R u64 Z2879 64)⟩,⟨Z522,(R u71 Z1171 71),(R u57 (R u42 Z2067 42) 57),Z3323⟩,⟨Z696,(R Z1388 u89 89),Z2401,Z3566⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3835,(R u65 Z63 65),(R u65 Z63 65)⟩,(R u50 (R u26 Z882 26) 50),Z1592,(R u37 Z2710 37)⟩,⟨(R u71 Z366 71),Z1041,Z1867,(R u57 Z2922 57)⟩,⟨(R (R Z569 u28 28) u44 44),Z1202,(R Z2195 u44 44),Z3373⟩,⟨(R u7 Z725 7),Z1469,(R Z2434 u103 103),Z3620⟩⟩,⟨⟨⟨Z160,(R (R Z3957 u60 60) u124 124),Z160,Z160⟩,Z932,Z1633,Z2783⟩,⟨(R u42 Z444 42),Z1091,(R u37 Z1914 37),(R u57 Z3117 57)⟩,⟨Z597,Z1227,(R (R Z2273 u106 106) u124 124),Z3437⟩,⟨Z764,(R u26 Z1505 26),(R Z2486 u128 128),Z3707⟩⟩,⟨⟨⟨Z261,(R (R Z4062 u60 60) u124 124),Z261,Z261⟩,Z974,(R u50 Z1724 50),Z2833⟩,⟨(R (R Z489 u90 90) u106 106),(R u7 Z1132 7),Z2031,(R (R (R Z3258 u123 123) u125 125) u128 128)⟩,⟨Z637,(R (R u26 Z1313 26) u58 58),(R u42 Z2347 42),Z3505⟩,⟨Z791,(R u126 Z1546 126),Z2615,Z3754⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u67 67) u69 69) u97 97),Z3810,(R (R (R (R u65 Z34 65) u67 67) u69 69) u97 97),(R (R (R (R u65 Z34 65) u67 67) u69 69) u97 97)⟩,(R u65 Z849 65),Z1579,(R u50 Z2660 50)⟩,⟨(R (R u71 (R (R Z333 u67 67) u69 69) 71) u103 103),Z1017,Z1828,Z2889⟩,⟨Z529,Z1182,(R u57 Z2080 57),Z3328⟩,⟨Z702,(R Z1392 u123 123),Z2411,Z3572⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3855,(R u65 Z67 65),(R u65 Z67 65)⟩,Z902,Z1598,(R u101 Z2742 101)⟩,⟨(R u71 Z370 71),Z1053,(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u39 39),(R u57 Z2926 57)⟩,⟨Z575,Z1212,(R (R Z2217 u105 105) u123 123),Z3384⟩,⟨(R u71 Z739 71),Z1475,(R u64 Z2451 64),Z3651⟩⟩,⟨⟨⟨(R Z164 u3 3),Z3976,(R Z164 u3 3),(R Z164 u3 3)⟩,Z945,Z1638,Z2795⟩,⟨Z451,Z1102,(R u101 Z1934 101),(R u126 (R u122 Z3201 122) 126)⟩,⟨Z605,(R u57 (R u26 Z1239 26) 57),(R u37 Z2285 37),Z3446⟩,⟨Z771,(R u26 Z1512 26),(R u57 (R u50 Z2497 50) 57),Z3713⟩⟩,⟨⟨⟨(R Z270 u5 5),Z4110,(R Z270 u5 5),(R Z270 u5 5)⟩,(R Z991 u28 28),(R u50 Z1731 50),Z2839⟩,⟨Z493,(R u7 Z1141 7),Z2050,(R u64 Z3272 64)⟩,⟨(R Z649 u69 69),Z1360,(R u126 Z2365 126),Z3512⟩,⟨Z797,Z1555,Z2620,Z3760⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3823,(R u1 Z38 1),(R u1 Z38 1)⟩,(R u50 Z868 50),Z1583,Z2680⟩,⟨(R u7 Z337 7),Z1021,(R Z1844 u44 44),(R Z2906 u128 128)⟩,⟨Z538,Z1193,(R (R (R u42 Z2141 42) u44 44) u58 58),Z3338⟩,⟨(R u7 Z707 7),Z1428,Z2418,Z3589⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3875,(R u65 Z71 65),(R u65 Z71 65)⟩,(R (R Z916 u90 90) u114 114),Z1606,Z2757⟩,⟨(R u1 Z398 1),Z1064,(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u103 103),(R u57 Z3010 57)⟩,⟨Z581,Z1219,(R Z2221 u123 123),Z3390⟩,⟨(R u71 Z746 71),(R (R Z1496 u89 89) u125 125),Z2465,Z3658⟩⟩,⟨⟨⟨Z182,Z4001,Z182,Z182⟩,Z952,Z1653,Z2807⟩,⟨(R u42 Z455 42),Z1119,(R u101 Z1938 101),Z3211⟩,⟨(R Z621 u5 5),(R u57 Z1248 57),(R u101 Z2317 101),Z3463⟩,⟨Z777,Z1529,(R u50 Z2560 50),Z3719⟩⟩,⟨⟨⟨Z290,(R (R Z4150 u60 60) u124 124),Z290,Z290⟩,(R Z996 u28 28),(R (R (R Z1763 u97 97) u106 106) u114 114),Z2850⟩,⟨Z499,(R u7 Z1149 7),Z2054,(R u64 (R (R Z3285 u60 60) u62 62) 64)⟩,⟨Z675,(R Z1364 u28 28),(R u126 Z2375 126),Z3524⟩,⟨Z801,Z1559,(R (R Z2642 u113 113) u123 123),Z3776⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),Z3828,(R u1 Z43 1),(R u1 Z43 1)⟩,(R u50 Z877 50),Z1588,(R (R Z2695 u114 114) u124 124)⟩,⟨(R u71 Z362 71),Z1028,Z1859,(R Z2911 u128 128)⟩,⟨(R Z545 u67 67),Z1197,(R Z2191 u44 44),Z3353⟩,⟨(R u7 Z719 7),(R (R Z1444 u90 90) u124 124),Z2427,Z3610⟩⟩,⟨⟨⟨Z156,Z3883,Z156,Z156⟩,Z922,(R u64 Z1621 64),Z2769⟩,⟨(R u65 Z424 65),(R Z1075 u69 69),(R u37 Z1910 37),(R u57 Z3014 57)⟩,⟨Z593,Z1223,Z2258,Z3427⟩,⟨Z758,Z1500,Z2479,Z3666⟩⟩,⟨⟨⟨Z187,Z4034,Z187,Z187⟩,(R Z966 u67 67),(R Z1657 u128 128),Z2824⟩,⟨(R u42 (R u26 Z459 26) 42),Z1126,Z1957,(R u64 Z3220 64)⟩,⟨Z629,(R (R u26 Z1309 26) u28 28),Z2333,Z3486⟩,⟨Z785,(R u126 Z1536 126),(R (R u50 Z2566 50) u58 58),Z3733⟩⟩,⟨⟨⟨(R Z295 u69 69),(R (R Z4166 u60 60) u124 124),(R Z295 u69 69),(R Z295 u69 69)⟩,Z1000,(R (R (R Z1788 u3 3) u33 33) u39 39),(R Z2858 u103 103)⟩,⟨Z509,(R u71 Z1163 71),(R Z2058 u103 103),Z3318⟩,⟨Z686,Z1372,Z2385,Z3536⟩,⟨Z805,Z1564,Z2647,Z3783⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z3792,(R u65 Z21 65),(R u65 Z21 65)⟩,Z833,Z1571,Z2654⟩,⟨(R u71 Z320 71),Z1011,Z1818,Z2882⟩,⟨Z523,(R u71 Z1172 71),(R u57 (R u42 Z2070 42) 57),Z3324⟩,⟨Z699,(R (R Z1389 u89 89) u123 123),(R Z2404 u39 39),Z3568⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3841,(R u65 Z64 65),(R u65 Z64 65)⟩,(R u50 Z883 50),Z1594,Z2722⟩,⟨(R u71 Z367 71),(R Z1046 u5 5),Z1868,(R u57 Z2923 57)⟩,⟨(R (R Z570 u28 28) u44 44),Z1205,Z2201,Z3375⟩,⟨Z728,Z1470,Z2435,Z3644⟩⟩,⟨⟨⟨Z161,Z3961,Z161,Z161⟩,Z935,Z1634,(R u126 Z2788 126)⟩,⟨(R u26 Z446 26),Z1097,(R u37 Z1915 37),(R u57 Z3118 57)⟩,⟨Z598,Z1228,(R (R Z2275 u106 106) u124 124),Z3439⟩,⟨Z768,(R u26 Z1506 26),(R Z2487 u128 128),Z3708⟩⟩,⟨⟨⟨Z264,Z4075,Z264,Z264⟩,Z976,(R u50 (R u42 Z1726 42) 50),Z2834⟩,⟨(R (R Z490 u90 90) u106 106),(R u7 Z1135 7),(R Z2035 u39 39),(R (R (R Z3259 u123 123) u125 125) u128 128)⟩,⟨Z641,(R (R (R u26 Z1314 26) u28 28) u58 58),(R Z2353 u62 62),Z3506⟩,⟨Z794,(R Z1547 u90 90),Z2616,Z3756⟩⟩⟩,⟨⟨⟨⟨Z35,Z3813,Z35,Z35⟩,(R (R Z859 u89 89) u113 113),Z1580,(R u50 Z2663 50)⟩,⟨Z334,Z1018,(R Z1839 u44 44),Z2895⟩,⟨Z531,Z1183,(R u42 Z2126 42),Z3333⟩,⟨Z703,(R (R Z1393 u89 89) u123 123),Z2412,Z3574⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3861,(R u65 Z68 65),(R u65 Z68 65)⟩,(R (R Z912 u90 90) u114 114),Z1600,(R (R Z2748 u113 113) u125 125)⟩,⟨Z386,Z1054,(R u101 Z1891 101),(R u57 Z2927 57)⟩,⟨Z576,Z1213,(R Z2218 u105 105),Z3385⟩,⟨(R u71 Z740 71),Z1487,(R Z2457 u44 44),Z3652⟩⟩,⟨⟨⟨Z179,(R (R Z3977 u60 60) u124 124),Z179,Z179⟩,Z947,Z1643,(R u126 Z2799 126)⟩,⟨(R u26 Z452 26),Z1106,(R u101 Z1935 101),(R u126 (R u122 Z3202 122) 126)⟩,⟨Z609,(R u57 (R u26 Z1242 26) 57),Z2299,Z3449⟩,⟨Z772,Z1514,(R u57 Z2499 57),Z3715⟩⟩,⟨⟨⟨Z285,(R (R Z4111 u60 60) u124 124),Z285,Z285⟩,(R Z992 u28 28),(R u50 (R u42 Z1732 42) 50),Z2841⟩,⟨Z494,(R u7 Z1143 7),Z2051,(R u64 Z3273 64)⟩,⟨(R Z651 u69 69),Z1361,(R u126 Z2369 126),Z3515⟩,⟨Z798,Z1556,Z2626,Z3762⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z3824,(R u1 Z39 1),(R u1 Z39 1)⟩,(R u50 Z871 50),Z1584,Z2683⟩,⟨(R u7 Z339 7),Z1022,Z1849,(R Z2907 u128 128)⟩,⟨(R Z540 u67 67),Z1194,(R (R u42 Z2142 42) u58 58),Z3339⟩,⟨(R u7 Z710 7),Z1437,Z2420,Z3593⟩⟩,⟨⟨⟨Z87,Z3880,Z87,Z87⟩,Z917,(R u64 Z1610 64),(R u50 Z2760 50)⟩,⟨Z410,(R Z1070 u69 69),Z1905,(R u57 Z3011 57)⟩,⟨Z583,Z1220,(R (R Z2222 u105 105) u123 123),Z3401⟩,⟨(R u71 Z748 71),(R Z1497 u125 125),Z2466,Z3661⟩⟩,⟨⟨⟨Z184,Z4002,Z184,Z184⟩,Z958,(R Z1654 u128 128),Z2811⟩,⟨(R u42 (R u26 Z456 26) 42),Z1121,(R u101 Z1939 101),(R u64 Z3213 64)⟩,⟨(R Z625 u5 5),(R u57 Z1251 57),(R (R Z2325 u105 105) u125 125),Z3469⟩,⟨Z778,(R u126 Z1530 126),(R (R u50 Z2562 50) u58 58),Z3721⟩⟩,⟨⟨⟨Z291,(R (R Z4159 u60 60) u124 124),Z291,Z291⟩,Z997,Z1765,(R Z2855 u103 103)⟩,⟨Z500,Z1151,Z2055,(R u64 (R Z3288 u62 62) 64)⟩,⟨Z677,(R Z1365 u28 28),(R Z2377 u106 106),Z3530⟩,⟨Z802,Z1560,(R Z2643 u113 113),Z3778⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),Z3829,(R u1 Z45 1),(R u1 Z45 1)⟩,(R u26 Z878 26),Z1589,(R (R Z2697 u114 114) u124 124)⟩,⟨(R u71 Z363 71),Z1032,Z1861,(R u57 Z2919 57)⟩,⟨Z546,Z1199,(R Z2192 u44 44),Z3357⟩,⟨(R u7 Z720 7),(R (R Z1446 u90 90) u124 124),(R Z2430 u103 103),Z3613⟩⟩,⟨⟨⟨Z157,Z3888,Z157,Z157⟩,Z924,(R u64 Z1622 64),(R u50 Z2772 50)⟩,⟨(R (R Z436 u89 89) u105 105),Z1076,(R u37 Z1911 37),(R u57 Z3015 57)⟩,⟨Z594,Z1224,Z2267,Z3432⟩,⟨Z759,(R u26 Z1501 26),(R Z2482 u128 128),Z3668⟩⟩,⟨⟨⟨(R Z188 u67 67),(R (R Z4047 u60 60) u124 124),(R Z188 u67 67),(R Z188 u67 67)⟩,(R Z969 u67 67),(R Z1658 u128 128),(R Z2829 u39 39)⟩,⟨(R u42 (R u26 Z460 26) 42),Z1127,Z2011,(R u64 Z3221 64)⟩,⟨Z631,(R (R (R u26 Z1310 26) u28 28) u58 58),(R u42 Z2336 42),Z3500⟩,⟨Z787,Z1540,(R (R u50 Z2567 50) u58 58),Z3745⟩⟩,⟨⟨(R Z296 u69 69),Z1001,Z1799,Z2859⟩,⟨Z512,(R u71 Z1165 71),(R Z2059 u103 103),Z3319⟩,⟨Z687,Z1373,Z2388,Z3545⟩,⟨Z806,Z1565,(R u50 Z2648 50),Z3784⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z22 65),Z3801,(R u65 Z22 65),(R u65 Z22 65)⟩,(R u65 Z840 65),Z1572,Z2657⟩,⟨(R u71 Z321 71),Z1014,Z1822,Z2886⟩,⟨Z525,(R u71 Z1174 71),(R u57 (R u42 Z2074 42) 57),Z3325⟩,⟨Z700,(R (R Z1390 u89 89) u123 123),(R Z2408 u39 39),Z3569⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3853,(R u65 Z65 65),(R u65 Z65 65)⟩,(R u50 (R u26 Z884 26) 50),Z1595,(R u101 Z2729 101)⟩,⟨(R u71 Z368 71),(R Z1049 u5 5),Z1869,(R u57 Z2924 57)⟩,⟨(R (R Z572 u28 28) u44 44),Z1209,Z2203,Z3378⟩,⟨(R u71 Z733 71),Z1472,Z2439,Z3645⟩⟩,⟨⟨⟨(R Z162 u3 3),Z3964,(R Z162 u3 3),(R Z162 u3 3)⟩,(R Z940 u3 3),Z1635,(R u126 Z2793 126)⟩,⟨(R u42 Z447 42),Z1098,(R u101 Z1932 101),(R u57 Z3123 57)⟩,⟨Z599,Z1229,Z2276,Z3443⟩,⟨Z769,Z1508,(R u57 (R u50 Z2490 50) 57),Z3710⟩⟩,⟨⟨⟨Z267,(R (R Z4076 u60 60) u124 124),Z267,Z267⟩,Z980,(R u50 Z1728 50),Z2836⟩,⟨(R (R Z491 u90 90) u106 106),(R u7 Z1137 7),Z2048,(R (R (R Z3260 u123 123) u125 125) u128 128)⟩,⟨Z644,Z1341,(R u126 Z2358 126),Z3508⟩,⟨Z795,Z1553,Z2617,Z3757⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z3816,(R u1 Z36 1),(R u1 Z36 1)⟩,Z864,Z1581,Z2666⟩,⟨(R u7 Z335 7),Z1019,Z1841,Z2897⟩,⟨Z532,Z1184,(R (R (R u42 Z2138 42) u44 44) u58 58),Z3335⟩,⟨Z704,Z1425,Z2414,Z3578⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3866,(R u65 Z69 65),(R u65 Z69 65)⟩,(R (R Z914 u90 90) u114 114),Z1604,Z2753⟩,⟨Z387,Z1056,(R u101 Z1892 101),(R u57 Z2928 57)⟩,⟨Z577,Z1215,(R (R Z2219 u105 105) u123 123),Z3386⟩,⟨(R u71 Z742 71),(R Z1494 u89 89),Z2462,Z3653⟩⟩,⟨⟨⟨Z180,Z3979,Z180,Z180⟩,Z948,Z1646,(R Z2802 u114 114)⟩,⟨(R u42 Z453 42),Z1109,(R u101 Z1936 101),(R u126 (R u122 Z3203 122) 126)⟩,⟨Z611,(R u57 (R u26 Z1244 26) 57),(R u101 Z2304 101),Z3456⟩,⟨Z774,(R u26 Z1517 26),(R u57 Z2503 57),Z3716⟩⟩,⟨⟨⟨Z287,Z4143,Z287,Z287⟩,Z993,Z1751,Z2843⟩,⟨Z496,(R u7 Z1146 7),Z2052,(R u64 Z3274 64)⟩,⟨Z652,(R Z1362 u28 28),Z2370,Z3519⟩,⟨Z799,Z1557,Z2639,Z3763⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),Z3825,(R u1 Z41 1),(R u1 Z41 1)⟩,(R u50 (R u26 Z873 26) 50),Z1585,Z2692⟩,⟨(R u7 Z340 7),Z1023,Z1850,(R Z2909 u128 128)⟩,⟨(R Z541 u67 67),Z1195,(R (R (R u42 Z2143 42) u44 44) u58 58),Z3351⟩,⟨(R u7 Z713 7),(R (R Z1442 u90 90) u124 124),Z2421,Z3594⟩⟩,⟨⟨⟨Z141,Z3881,Z141,Z141⟩,Z919,(R u64 Z1615 64),(R u50 Z2765 50)⟩,⟨(R u65 Z415 65),(R Z1072 u69 69),(R u37 Z1907 37),(R u57 Z3012 57)⟩,⟨Z588,Z1221,Z2254,Z3408⟩,⟨(R u71 Z749 71),(R (R Z1498 u89 89) u125 125),Z2468,Z3663⟩⟩,⟨⟨⟨Z185,Z4013,Z185,Z185⟩,Z961,(R Z1655 u128 128),Z2813⟩,⟨(R u26 Z457 26),Z1123,(R u101 Z1940 101),(R u64 Z3215 64)⟩,⟨Z626,(R u57 Z1253 57),Z2329,Z3477⟩,⟨Z780,Z1534,(R (R u50 Z2563 50) u58 58),Z3722⟩⟩,⟨⟨⟨Z293,(R (R Z4162 u60 60) u124 124),Z293,Z293⟩,Z998,Z1773,(R Z2856 u103 103)⟩,⟨Z503,(R u71 Z1158 71),Z2056,(R u64 (R (R Z3290 u60 60) u62 62) 64)⟩,⟨Z678,(R Z1366 u28 28),Z2382,Z3531⟩,⟨Z803,Z1562,(R (R Z2644 u113 113) u123 123),Z3780⟩⟩⟩,⟨⟨⟨⟨Z61,Z3830,Z61,Z61⟩,(R u50 (R u26 Z879 26) 50),Z1590,(R (R Z2699 u114 114) u124 124)⟩,⟨(R u71 Z364 71),Z1034,Z1865,(R u57 Z2920 57)⟩,⟨(R Z567 u28 28),Z1200,(R Z2193 u44 44),Z3359⟩,⟨(R u7 Z722 7),Z1447,(R Z2432 u103 103),Z3615⟩⟩,⟨⟨⟨Z158,Z3889,Z158,Z158⟩,Z926,(R u64 Z1626 64),(R Z2777 u62 62)⟩,⟨Z440,Z1080,(R u37 Z1912 37),(R Z3024 u60 60)⟩,⟨Z595,Z1225,(R (R Z2270 u106 106) u124 124),Z3433⟩,⟨Z761,Z1502,(R Z2484 u128 128),Z3670⟩⟩,⟨⟨⟨(R Z189 u67 67),Z4050,(R Z189 u67 67),(R Z189 u67 67)⟩,Z970,Z1712,(R Z2830 u39 39)⟩,⟨Z467,Z1128,Z2025,Z3237⟩,⟨Z632,(R (R (R u26 Z1311 26) u28 28) u58 58),(R u42 Z2340 42),Z3501⟩,⟨Z788,(R u126 Z1541 126),Z2594,Z3746⟩⟩,⟨⟨(R Z298 u69 69),Z1002,(R (R (R Z1813 u67 67) u97 97) u103 103),Z2862⟩,⟨(R Z514 u3 3),(R u71 Z1167 71),(R Z2060 u103 103),Z3321⟩,⟨Z693,Z1375,Z2389,Z3563⟩,⟨(R u1 Z814 1),Z1566,(R u50 Z2650 50),Z3786⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z31 65),Z3805,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u65 Z843 65),Z1577,(R u50 Z2659 50)⟩,⟨(R u71 Z330 71),Z1016,Z1825,Z2888⟩,⟨Z526,(R u71 Z1175 71),(R u57 Z2076 57),Z3327⟩,⟨Z701,(R (R Z1391 u89 89) u123 123),Z2409,Z3570⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3854,(R u65 Z66 65),(R u65 Z66 65)⟩,Z891,Z1597,(R u101 Z2736 101)⟩,⟨(R u71 Z369 71),Z1051,Z1870,(R u57 Z2925 57)⟩,⟨Z574,Z1210,Z2214,Z3382⟩,⟨(R u71 Z736 71),Z1473,(R u64 Z2445 64),Z3647⟩⟩,⟨⟨⟨(R Z163 u3 3),Z3965,(R Z163 u3 3),(R Z163 u3 3)⟩,(R Z943 u3 3),Z1637,(R u126 Z2794 126)⟩,⟨(R u42 (R u26 Z450 26) 42),Z1101,(R u101 Z1933 101),(R u57 Z3124 57)⟩,⟨Z602,Z1231,(R u37 Z2278 37),Z3445⟩,⟨Z770,(R u26 Z1511 26),(R u57 (R u50 Z2493 50) 57),Z3712⟩⟩,⟨⟨⟨(R Z269 u5 5),Z4078,(R Z269 u5 5),(R Z269 u5 5)⟩,Z989,(R u50 (R u42 Z1729 42) 50),Z2837⟩,⟨(R (R Z492 u90 90) u106 106),(R u7 Z1139 7),Z2049,(R (R Z3262 u123 123) u128 128)⟩,⟨(R Z647 u69 69),Z1358,Z2359,Z3509⟩,⟨Z796,Z1554,Z2618,Z3759⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3820,(R u1 Z37 1),(R u1 Z37 1)⟩,Z865,Z1582,Z2679⟩,⟨(R u7 Z336 7),Z1020,(R Z1842 u44 44),Z2901⟩,⟨Z535,Z1189,(R (R (R u42 Z2140 42) u44 44) u58 58),Z3337⟩,⟨Z705,Z1426,Z2415,Z3579⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3868,(R u65 Z70 65),(R u65 Z70 65)⟩,(R (R Z915 u90 90) u114 114),Z1605,(R u50 Z2754 50)⟩,⟨(R u1 Z389 1),Z1058,(R u101 Z1901 101),(R (R u57 Z2929 57) u58 58)⟩,⟨Z580,Z1217,(R (R Z2220 u105 105) u123 123),Z3388⟩,⟨(R u71 Z745 71),(R (R Z1495 u89 89) u125 125),Z2463,Z3656⟩⟩,⟨⟨⟨Z181,(R (R Z3996 u60 60) u124 124),Z181,Z181⟩,Z950,Z1649,Z2806⟩,⟨(R u26 Z454 26),Z1112,(R u101 Z1937 101),(R (R u126 (R Z3208 u125 125) 126) u128 128)⟩,⟨Z612,(R u57 (R u26 Z1245 26) 57),(R u101 Z2311 101),Z3458⟩,⟨Z776,Z1528,(R u50 Z2544 50),Z3718⟩⟩,⟨⟨⟨Z288,(R (R Z4144 u60 60) u124 124),Z288,Z288⟩,(R Z994 u28 28),(R (R (R Z1759 u97 97) u106 106) u114 114),Z2847⟩,⟨Z497,(R u7 Z1148 7),Z2053,(R u64 Z3284 64)⟩,⟨Z657,(R Z1363 u28 28),(R u126 Z2371 126),Z3521⟩,⟨Z800,Z1558,(R (R Z2641 u113 113) u123 123),Z3775⟩⟩⟩,⟨⟨⟨⟨(R u1 Z42 1),Z3827,(R u1 Z42 1),(R u1 Z42 1)⟩,(R u26 Z875 26),Z1586,(R (R Z2694 u114 114) u124 124)⟩,⟨(R u7 Z341 7),Z1025,Z1852,(R Z2910 u128 128)⟩,⟨(R Z544 u67 67),Z1196,Z2170,Z3352⟩,⟨(R u7 Z716 7),(R (R Z1443 u90 90) u124 124),Z2424,Z3596⟩⟩,⟨⟨⟨Z155,Z3882,Z155,Z155⟩,Z921,(R u64 Z1616 64),(R u50 Z2766 50)⟩,⟨(R u65 Z418 65),(R Z1073 u69 69),(R u37 Z1908 37),(R u57 Z3013 57)⟩,⟨Z592,Z1222,Z2256,Z3424⟩,⟨(R u71 Z751 71),(R (R Z1499 u89 89) u125 125),Z2472,Z3665⟩⟩,⟨⟨⟨Z186,(R (R Z4014 u60 60) u124 124),Z186,Z186⟩,(R Z964 u67 67),(R Z1656 u128 128),Z2817⟩,⟨(R u42 Z458 42),Z1124,(R u101 Z1941 101),(R u64 Z3219 64)⟩,⟨Z628,(R u57 Z1254 57),(R u42 Z2330 42),Z3483⟩,⟨Z782,(R u126 Z1535 126),(R (R u50 Z2565 50) u58 58),Z3724⟩⟩,⟨⟨⟨(R Z294 u69 69),Z4164,(R Z294 u69 69),(R Z294 u69 69)⟩,Z999,(R (R (R Z1787 u3 3) u33 33) u39 39),(R Z2857 u103 103)⟩,⟨Z505,(R u71 Z1161 71),Z2057,Z3317⟩,⟨Z682,Z1367,Z2383,Z3534⟩,⟨Z804,Z1563,(R (R Z2646 u113 113) u123 123),Z3782⟩⟩⟩,⟨⟨⟨⟨(R u65 Z62 65),Z3833,(R u65 Z62 65),(R u65 Z62 65)⟩,(R u50 Z880 50),Z1591,Z2700⟩,⟨(R u71 Z365 71),Z1038,Z1866,(R u57 Z2921 57)⟩,⟨(R Z568 u44 44),Z1201,(R Z2194 u44 44),Z3372⟩,⟨(R u7 Z723 7),Z1462,(R Z2433 u103 103),Z3616⟩⟩,⟨⟨⟨Z159,Z3890,Z159,Z159⟩,Z928,(R Z1627 u28 28),(R u126 Z2781 126)⟩,⟨(R u26 Z443 26),Z1086,(R u37 Z1913 37),(R u57 Z3116 57)⟩,⟨Z596,Z1226,(R (R Z2272 u106 106) u124 124),Z3434⟩,⟨Z762,Z1503,(R Z2485 u128 128),Z3696⟩⟩,⟨⟨⟨Z247,Z4061,Z247,Z247⟩,Z973,(R u42 Z1723 42),(R Z2832 u39 39)⟩,⟨Z477,Z1129,Z2028,Z3257⟩,⟨Z635,(R (R (R u26 Z1312 26) u28 28) u58 58),(R u42 Z2342 42),Z3503⟩,⟨Z790,(R u126 Z1542 126),Z2604,Z3752⟩⟩,⟨⟨(R u7 Z305 7),Z1004,(R (R (R Z1814 u67 67) u97 97) u103 103),Z2863⟩,⟨(R Z519 u3 3),(R u71 Z1169 71),(R Z2061 u103 103),Z3322⟩,⟨Z695,Z1384,Z2394,Z3564⟩,⟨(R u1 Z823 1),Z1568,(R u50 Z2651 50),Z3789⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2266286 ok2266286)
