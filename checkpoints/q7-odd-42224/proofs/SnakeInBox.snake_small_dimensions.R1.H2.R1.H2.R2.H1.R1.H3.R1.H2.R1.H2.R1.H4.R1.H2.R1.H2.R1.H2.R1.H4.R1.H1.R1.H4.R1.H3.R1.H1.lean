import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H3_R1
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
private def s1798905 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 14020102025499227553852) (lf 155653) (lf 155653)) (node (lf 53330676293661) (lf 1638472) (lf 53330676293661) (lf 53330676293661)) (lf 12416622745) (lf 123709622493337)) (node (node (lf 918820095555379332) (lf 3162391) (lf 918820095555379332) (lf 918820095555379332)) (lf 99517413531813) (lf 106115557073053) (lf 53332690051105)) (node (node (lf 99516339658901) (lf 3457353) (lf 99516339658901) (lf 99516339658901)) (lf 1053937981860438178) (lf 125908377215173) (lf 925801)) (node (node (lf 120407194820755) (lf 3187075) (lf 120407194820755) (lf 120407194820755)) (lf 62126769446957) (lf 62128917192781) (lf 132507057823917))) (node (node (node (lf 4630683653) (lf 70926889525345) (lf 4630683653) (lf 4630683653)) (lf 106113677893777) (lf 94902964506261946789871642) (lf 68725987057755)) (node (node (lf 3288604689) (lf 3326241) (lf 3288604689) (lf 3288604689)) (lf 3154452519) (lf 106115691405471) (lf 141302345474209)) (node (node (lf 1252017190694215698) (lf 3490133) (lf 1252017190694215698) (lf 1252017190694215698)) (lf 103915728511147) (lf 99135754527523827993837576) (lf 132506789388457)) (node (node (lf 121506840682651) (lf 123155503644696) (lf 121506840682651) (lf 121506840682651)) (lf 132504104607917) (lf 6107603027) (lf 7584210991))) (node (node (node (lf 22541666230281) (lf 3195139) (lf 22541666230281) (lf 22541666230281)) (lf 6644080675) (lf 35738222026781) (lf 105181121531399715726917660)) (node (node (lf 5570207763) (lf 3522861) (lf 5570207763) (lf 5570207763)) (lf 97318121824421) (lf 96718788228421268288241696) (lf 1876069)) (node (node (lf 84628054252200188107210760) (lf 3424613) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (lf 8707709976289488437388) (lf 8560262142083443753096) (lf 16040960235)) (node (node (lf 1302559) (lf 105564391079976) (lf 1302559) (lf 1302559)) (lf 33538661720085) (lf 120960776315076) (lf 141303419347153))) (node (node (node (lf 756688309946753156) (lf 3293449) (lf 756688309946753156) (lf 756688309946753156)) (lf 55528357437477) (lf 68723570745373) (lf 139103053652125)) (node (node (lf 46731190542357) (lf 3211583) (lf 46731190542357) (lf 46731190542357)) (lf 8560118009301034123400) (lf 9445602264933595545760) (lf 129757943210148)) (node (node (lf 7969714099905612644488) (lf 3408241) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 16040452267) (lf 7315628109) (lf 62129722466349)) (node (node (lf 12819095703) (lf 116560312827956) (lf 12819095703) (lf 12819095703)) (lf 1564823) (lf 794713) (lf 8657903705)))) (node (node (node (node (lf 1204357) (lf 141304224653533) (lf 1204357) (lf 1204357)) (node (lf 53330676293649) (lf 1736788) (lf 53330676293649) (lf 53330676293649)) (lf 106115288703145) (lf 123159866572952)) (node (node (lf 385041) (lf 3375385) (lf 385041) (lf 385041)) (lf 125906229469349) (lf 139100905971885) (lf 106389051217826615441096736)) (node (node (lf 117110136316053) (lf 3244363) (lf 117110136316053) (lf 117110136316053)) (lf 1417261) (lf 117111747289221) (lf 860201)) (node (node (lf 981886983952621714) (lf 3416479) (lf 981886983952621714) (lf 981886983952621714)) (lf 62126769446929) (lf 62128917192721) (lf 139104127590605))) (node (node (node (lf 11074084997) (lf 8657969217) (lf 11074084997) (lf 11074084997)) (lf 123705863905425) (lf 94905178115550791936065562) (lf 68725718605853)) (node (node (lf 11879456909) (lf 3309861) (lf 11879456909) (lf 11879456909)) (lf 11745435815) (lf 12819325087) (lf 9445746397716005191888)) (node (node (lf 10671546515) (lf 3490135) (lf 10671546515) (lf 10671546515)) (lf 130303739125925) (lf 114912455598217) (lf 131957033566376)) (node (node (lf 121506840682637) (lf 94568469331996) (lf 121506840682637) (lf 121506840682637)) (lf 132503030800529) (lf 1744981) (lf 16108085422))) (node (node (node (lf 9740061028098951421956) (lf 3285391) (lf 9740061028098951421956) (lf 9740061028098951421956)) (lf 11476967587) (lf 68723570860085) (lf 139103053766869)) (node (node (lf 10134659219) (lf 3391797) (lf 10134659219) (lf 10134659219)) (lf 128104984289447) (lf 141300197744829) (lf 55531981545509)) (node (node (lf 119307280507029) (lf 3359079) (lf 119307280507029) (lf 119307280507029)) (lf 7449485359) (lf 181426532859980) (lf 1941613)) (node (node (lf 6375612447) (lf 138549740404776) (lf 6375612447) (lf 6375612447)) (lf 11363464594523139899412) (lf 120960574849172) (lf 9445818464107210014896))) (node (node (node (lf 900812294652559497) (lf 3326221) (lf 900812294652559497) (lf 900812294652559497)) (lf 29140078338053) (lf 106115557187757) (lf 9298167940976811278492)) (node (node (lf 29139004465157) (lf 3350935) (lf 29139004465157) (lf 29139004465157)) (lf 58827831877675) (lf 1613893) (lf 1062977070777794724)) (node (node (lf 7969822190145161560200) (lf 3359091) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 8781505959783715651750) (lf 14832771277) (lf 68726792233005)) (node (node (lf 1318945) (lf 105565599039546) (lf 1318945) (lf 1318945)) (lf 35737953542185) (lf 729113) (lf 206716776677432)))) (node (node (node (node (lf 1089541) (lf 140754468831420) (lf 1089541) (lf 1089541)) (node (lf 106113677910173) (lf 131956697071716) (lf 106113677910173) (lf 106113677910173)) (lf 864792845361676440) (lf 6241869851)) (node (node (lf 1433745) (lf 3522841) (lf 1433745) (lf 1433745)) (lf 125905692565637) (lf 9298010295745849426076) (lf 106390194929469984315408416)) (node (node (lf 117110136283269) (lf 3178833) (lf 117110136283269) (lf 117110136283269)) (lf 59927477723173) (lf 1026937276964839556) (lf 7047258185)) (node (node (lf 51129505521685) (lf 3539325) (lf 51129505521685) (lf 51129505521685)) (lf 132503030849709) (lf 132506252353741) (lf 9298240007368016167116))) (node (node (node (lf 11074183301) (lf 141304224686273) (lf 11074183301) (lf 11074183301)) (lf 8264866511433774596240) (lf 104466222637226) (lf 68725987057741)) (node (node (lf 14026940553) (lf 3326247) (lf 14026940553) (lf 14026940553)) (lf 26940786663433) (lf 35738356260913) (lf 9445746397715736690848)) (node (node (lf 13745439023113) (lf 3244383) (lf 13745439023113) (lf 13745439023113)) (lf 103915460010125) (lf 128107668971721) (lf 7449976939)) (node (node (lf 121508719730837) (lf 123155772080156) (lf 121508719730837) (lf 121508719730837)) (lf 8855301943827497287824) (lf 51132995510293) (lf 62129722499121))) (node (node (node (lf 92918464454789) (lf 3416479) (lf 92918464454789) (lf 92918464454789)) (lf 24741763391523) (lf 35738221977629) (lf 139103322218709)) (node (node (lf 1220629) (lf 3522869) (lf 1220629) (lf 1220629)) (lf 101716168319113) (lf 141300197744801) (lf 13134568226422340206660)) (node (node (lf 88520954912905) (lf 3195245) (lf 88520954912905) (lf 88520954912905)) (lf 4228243495) (lf 15705260236) (lf 68726792478821)) (node (node (lf 4228112407) (lf 105564659515436) (lf 4228112407) (lf 4228112407)) (lf 103366442524836) (lf 1540279456575832086) (lf 9445818463007429755056))) (node (node (node (lf 9887797112474236461060) (lf 3260687) (lf 9887797112474236461060) (lf 9887797112474236461060)) (lf 88255274378863047984037892) (lf 103916399665309) (lf 6510338139)) (node (node (lf 83418980732527781374738436) (lf 3522881) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (lf 96218878664867) (lf 46734143692805) (lf 1612349146718289958)) (node (node (lf 10404368998033204142098) (lf 3252619) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 62125695688749) (lf 13758931085) (lf 132507057873125)) (node (node (lf 35736342749209) (lf 1523770) (lf 35736342749209) (lf 35736342749209)) (lf 3825639465) (lf 5973385289) (lf 8389615723)))) (node (node (node (node (lf 4630585349) (lf 2105473) (lf 4630585349) (lf 4630585349)) (node (lf 123708011454623) (lf 1966192) (lf 123708011454623) (lf 123708011454623)) (lf 67624193466427) (lf 14832853147)) (node (node (lf 1140957193) (lf 3440925) (lf 1140957193) (lf 1140957193)) (lf 8412526040113556504708) (lf 1432179870104141854) (lf 141302345474265)) (node (node (lf 1237015) (lf 3375445) (lf 1237015) (lf 1237015)) (lf 90673421184014633310388236) (lf 57729796874309) (lf 7584161833)) (node (node (lf 85837127663781805736230924) (lf 102264782405656) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (lf 106114751766697) (lf 132506252353681) (lf 9298240007367613317292))) (node (node (node (lf 1122313) (lf 141304157569216) (lf 1122313) (lf 1122313)) (lf 8265006124671490523280) (lf 104466155389082) (lf 51132995575837)) (node (node (lf 7674638256168252833928) (lf 3244331) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 89464347826477860678582308) (lf 35738356162593) (lf 6778806307)) (node (node (lf 48930482233353) (lf 3490145) (lf 48930482233353) (lf 48930482233353)) (lf 8707709976289488486564) (lf 972891882211803272) (lf 8255299691)) (node (node (lf 8117414157133615939732) (lf 1277980) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 3959840803) (lf 12544200349672429617172) (lf 111225898279995991730552880))) (node (node (node (lf 92919001391241) (lf 3547567) (lf 92919001391241) (lf 92919001391241)) (lf 55528357404707) (lf 68723839311901) (lf 139103322218653)) (node (node (lf 29139004465171) (lf 3178813) (lf 29139004465171) (lf 29139004465171)) (lf 6789194545579406164104) (lf 141300197695649) (lf 130307766132901)) (node (node (lf 101715631349897) (lf 3244399) (lf 101715631349897) (lf 101715631349897)) (lf 12819243183) (lf 7315529805) (lf 62129722662989)) (node (node (lf 10805829783) (lf 1409068) (lf 10805829783) (lf 10805829783)) (lf 1564857) (lf 5973385289) (lf 811091))) (node (node (node (lf 95118293082253) (lf 3391763) (lf 95118293082253) (lf 95118293082253)) (lf 125905424130211) (lf 139100906021021) (lf 123710025195679)) (node (node (lf 99516339626131) (lf 3227973) (lf 99516339626131) (lf 99516339626131)) (lf 102816082649251) (lf 11953868503918762827780) (lf 7584161893)) (node (node (lf 102814874558611) (lf 3449251) (lf 102814874558611) (lf 102814874558611)) (lf 35737416605737) (lf 8707854109071898083468) (lf 130307900350637)) (node (node (lf 35736342732825) (lf 138551351017536) (lf 35736342732825) (lf 35736342732825)) (lf 4362543129) (lf 53332287234073) (lf 8255135803))))) (node (node (node (node (node (lf 286725) (lf 14020102025499227422780) (lf 286725) (lf 286725)) (node (lf 35736342700049) (lf 123159530176596) (lf 35736342700049) (lf 35736342700049)) (lf 12953526441) (lf 119311307448473)) (node (node (lf 918828891648401540) (lf 3211543) (lf 918828891648401540) (lf 918828891648401540)) (lf 95119098552453) (lf 139101174472877) (lf 53332689952801)) (node (node (lf 117108525703317) (lf 3490121) (lf 117108525703317) (lf 117108525703317)) (lf 1053944579064430763) (lf 117111478853765) (lf 7584161865)) (node (node (lf 120409073868947) (lf 3219847) (lf 120409073868947) (lf 120409073868947)) (lf 35737416572945) (lf 62128917192777) (lf 139104396091597))) (node (node (node (lf 4630814725) (lf 70926889525313) (lf 4630814725) (lf 4630814725)) (lf 123705863938193) (lf 94905178124558541550665770) (lf 53332555816989)) (node (node (lf 5436088337) (lf 3359011) (lf 5436088337) (lf 5436088337)) (lf 1324083581899038754) (lf 12953575599) (lf 123709622460577)) (node (node (lf 87421443301523) (lf 3539285) (lf 87421443301523) (lf 87421443301523)) (lf 97318390292621) (lf 99135754527527676485877768) (lf 128108474212521)) (node (node (lf 121506572230805) (lf 125354526933016) (lf 121506572230805) (lf 121506572230805)) (lf 132503030833297) (lf 5704933395) (lf 1648379043718709294))) (node (node (node (lf 40133852274697) (lf 3227907) (lf 40133852274697) (lf 40133852274697)) (lf 2886000675) (lf 68723839311931) (lf 123709890978005)) (node (node (lf 1812127763) (lf 3178801) (lf 1812127763) (lf 1812127763)) (lf 92919941079177) (lf 96718788228421268019740704) (lf 57731139264581)) (node (node (lf 84628054252200188107194376) (lf 3457381) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (lf 1433647) (lf 745549) (lf 15906726059)) (node (node (lf 2214846491) (lf 123156577386536) (lf 2214846491) (lf 2214846491)) (lf 11363464596172608782372) (lf 990910679573102740) (lf 141303419314385))) (node (node (node (lf 900803498022609028) (lf 3326217) (lf 900803498022609028) (lf 900803498022609028)) (lf 29139809902597) (lf 95507501207548606221221916) (lf 9298167940976811344076)) (node (node (lf 29138736029701) (lf 3244351) (lf 29138736029701) (lf 29138736029701)) (lf 8560118009301034107016) (lf 9445602264933595480224) (lf 1062977070777794724)) (node (node (lf 7969822190145161576596) (lf 3441009) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 12819226791) (lf 6241755149) (lf 68726792429645)) (node (node (lf 14966579351) (lf 125356405981236) (lf 14966579351) (lf 14966579351)) (lf 1368215) (lf 6510288921) (lf 8657772601)))) (node (node (node (node (lf 1335429) (lf 141304224653501) (lf 1335429) (lf 1335429)) (node (lf 87046200935750735069642768) (lf 131956428636256) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (lf 106115288703129) (lf 1794139)) (node (node (lf 385055) (lf 3408153) (lf 385055) (lf 385055)) (lf 125905424130181) (lf 139100905971869) (lf 106390194929471084095537184)) (node (node (lf 99516339626117) (lf 3260747) (lf 99516339626117) (lf 99516339626117)) (lf 59926403964965) (lf 125908377182341) (lf 7584161893)) (node (node (lf 1286173) (lf 3441021) (lf 1286173) (lf 1286173)) (lf 91882494582086001678942224) (lf 12396644407632368042000) (lf 139104127590573))) (node (node (node (lf 13221568645) (lf 8657838145) (lf 13221568645) (lf 13221568645)) (lf 123708011454617) (lf 94905178124557991190806554) (lf 53332555767885)) (node (node (lf 14026940557) (lf 3211559) (lf 14026940557) (lf 14026940557)) (lf 11745419427) (lf 864796144299262110) (lf 8302034753247350751392)) (node (node (lf 86871620378770) (lf 3359067) (lf 86871620378770) (lf 86871620378770)) (lf 130303739125901) (lf 128107668906181) (lf 128108407095464)) (node (node (lf 121508719763613) (lf 102265050841116) (lf 121508719763613) (lf 121508719763613)) (lf 132504104607889) (lf 51132995624981) (lf 16040935598))) (node (node (node (lf 9740205143287027277828) (lf 3293443) (lf 9740205143287027277828) (lf 9740205143287027277828)) (lf 11476983971) (lf 68723570860077) (lf 121510733455517)) (node (node (lf 10403094675) (lf 3424565) (lf 10403094675) (lf 10403094675)) (lf 128104447402121) (lf 106115691389089) (lf 59930430971941)) (node (node (lf 88520954929289) (lf 3408231) (lf 88520954929289) (lf 88520954929289)) (lf 3154468903) (lf 1794253) (lf 62129722712165)) (node (node (lf 2080595991) (lf 1376296) (lf 2080595991) (lf 2080595991)) (lf 11363464596172608667668) (lf 6376022039) (lf 8892402629997261095088))) (node (node (node (lf 1155085) (lf 3162383) (lf 1155085) (lf 1155085)) (lf 55528894341157) (lf 106115557187741) (lf 9298154428528259072156)) (node (node (lf 46732801187861) (lf 3408193) (lf 46732801187861) (lf 46732801187861)) (lf 32438747488291) (lf 46734412161093) (lf 7449894951)) (node (node (lf 1269787) (lf 3391859) (lf 1269787) (lf 1269787)) (lf 1450033) (lf 15906513101) (lf 110016382146554406048989228)) (node (node (lf 18144022470681) (lf 123157785346106) (lf 18144022470681) (lf 18144022470681)) (lf 35737953542169) (lf 53332287332425) (lf 206715166064696)))) (node (node (node (node (lf 872488965) (lf 140754468700348) (lf 872488965) (lf 872488965)) (node (lf 123705863954589) (lf 138553766936676) (lf 123705863954589) (lf 123705863954589)) (lf 1531963) (lf 6376087579)) (node (node (lf 1433759) (lf 3195163) (lf 1433759) (lf 1433759)) (lf 125906229436549) (lf 1564735) (lf 141302345490653)) (node (node (lf 7822122132367603810436) (lf 3211601) (lf 7822122132367603810436) (lf 7822122132367603810436)) (lf 59926403915789) (lf 598087) (lf 7047258153)) (node (node (lf 51131384602653) (lf 3383707) (lf 51131384602653) (lf 51131384602653)) (lf 106114751783081) (lf 132506252353737) (lf 9298240007368016167084))) (node (node (node (lf 13221666949) (lf 141304224555201) (lf 13221666949) (lf 13221666949)) (lf 8265006124671624773784) (lf 104466222637210) (lf 53332555702301)) (node (node (lf 11879587985) (lf 3408169) (lf 11879587985) (lf 11879587985)) (lf 26940786647049) (lf 35738356260897) (lf 9445746396616225063072)) (node (node (lf 18143619768329) (lf 3318163) (lf 18143619768329) (lf 18143619768329)) (lf 130303739076749) (lf 119311039013001) (lf 7315742819)) (node (node (lf 121508719730829) (lf 125354795368476) (lf 121508719730829) (lf 121508719730829)) (lf 3959857203) (lf 12544200349672429731908) (lf 111225898279995991999184976))) (node (node (node (lf 92919001325701) (lf 3449251) (lf 92919001325701) (lf 92919001325701)) (lf 29139809902627) (lf 68723839311925) (lf 123709890928797)) (node (node (lf 15944596496403) (lf 3359035) (lf 15944596496403) (lf 15944596496403)) (lf 128104447385737) (lf 106115557171361) (lf 13134568226422340206628)) (node (node (lf 101715094446217) (lf 3244397) (lf 101715094446217) (lf 101715094446217)) (lf 7449468967) (lf 1679437) (lf 59930565189677)) (node (node (lf 6375596055) (lf 116559775957036) (lf 6375596055) (lf 6375596055)) (lf 103366442524820) (lf 1540282755513368598) (lf 1007715))) (node (node (node (lf 9887797121270329483268) (lf 3293455) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 88255274414894044026257412) (lf 139100906021045) (lf 53332690034719)) (node (node (lf 86321931657363) (lf 3547567) (lf 86321931657363) (lf 86321931657363)) (lf 102816082665643) (lf 55530236715013) (lf 1612345847780524070)) (node (node (lf 87421711769747) (lf 3375481) (lf 87421711769747) (lf 87421711769747)) (lf 35737416622121) (lf 15906611405) (lf 139104396091627)) (node (node (lf 53328528793625) (lf 116561118134336) (lf 53328528793625) (lf 53328528793625)) (lf 3825639449) (lf 48933972287513) (lf 8389615707)))) (node (node (node (node (lf 1409392645) (lf 8658067569) (lf 1409392645) (lf 1409392645)) (node (lf 88521223381137) (lf 2064508) (lf 88521223381137) (lf 88521223381137)) (lf 67624059232283) (lf 14967070875)) (node (node (lf 2214731785) (lf 3522845) (lf 2214731785) (lf 2214731785)) (lf 1368103) (lf 1432179320012783646) (lf 123709890961569)) (node (node (lf 17044108140563) (lf 3391829) (lf 17044108140563) (lf 17044108140563)) (lf 90673421238059478307651596) (lf 44535120437257) (lf 62129453998121)) (node (node (lf 88521223397525) (lf 105563317338136) (lf 88521223397525) (lf 88521223397525)) (lf 97318390276241) (lf 1008921229187940496) (lf 1957999))) (node (node (node (lf 22541666164741) (lf 141303352131776) (lf 22541666164741) (lf 22541666164741)) (lf 1335331) (lf 1548349) (lf 68725718556701)) (node (node (lf 1204243) (lf 3309867) (lf 1204243) (lf 1204243)) (lf 89464347826474012186542088) (lf 70922862583841) (lf 876643)) (node (node (lf 84628054144109948558278664) (lf 3514795) (lf 84628054144109948558278664) (lf 84628054144109948558278664)) (lf 8707655931444491223180) (lf 1044949476249731208) (lf 7449960491)) (node (node (lf 8117414157133615939724) (lf 94569274638376) (lf 8117414157133615939724) (lf 8117414157133615939724)) (lf 3959840787) (lf 121510599237829) (lf 111225898279994892218925104))) (node (node (node (lf 110511187435657) (lf 3178761) (lf 110511187435657) (lf 110511187435657)) (lf 55528894275619) (lf 33538661785629) (lf 139103053717709)) (node (node (lf 46732801122323) (lf 3244349) (lf 46732801122323) (lf 46732801122323)) (lf 8560118009301034123428) (lf 141300197630113) (lf 128108474179749)) (node (node (lf 119307817394313) (lf 3285391) (lf 119307817394313) (lf 119307817394313)) (lf 16040468655) (lf 5436448781) (lf 62129722662957)) (node (node (lf 12819112095) (lf 102266661453876) (lf 12819112095) (lf 12819112095)) (lf 1515687) (lf 729173) (lf 811059))) (node (node (node (lf 112710479126669) (lf 3490067) (lf 112710479126669) (lf 112710479126669)) (lf 99517413499043) (lf 106115557138605) (lf 14967062686)) (node (node (lf 117108525670547) (lf 3342661) (lf 117108525670547) (lf 117108525670547)) (lf 129205167055019) (lf 11953940561512800755716) (lf 860261)) (node (node (lf 120407060603027) (lf 3473785) (lf 120407060603027) (lf 120407060603027)) (lf 26941055115281) (lf 1712209) (lf 139104127639725)) (node (node (lf 53328528777241) (lf 1572928) (lf 53328528777241) (lf 53328528777241)) (lf 3825541145) (lf 6510288921) (lf 2072701))))) (node (node (node (node (node (lf 286739) (lf 14020088513050138345532) (lf 286739) (lf 286739)) (node (lf 53328528744465) (lf 125358553464916) (lf 53328528744465) (lf 53328528744465)) (lf 12953526425) (lf 123709622395033)) (node (node (lf 918828892453707908) (lf 3227927) (lf 918828892453707908) (lf 918828892453707908)) (lf 125905692598437) (lf 139101174472861) (lf 53332555735073)) (node (node (lf 99516071190661) (lf 3162443) (lf 99516071190661) (lf 99516071190661)) (lf 1053944578930204834) (lf 125907571875973) (lf 7584161833)) (node (node (lf 981871590655615122) (lf 3375485) (lf 981871590655615122) (lf 981871590655615122)) (lf 62126769446953) (lf 53331750363153) (lf 139104396091565))) (node (node (node (lf 9463472261) (lf 70926889394241) (lf 9463472261) (lf 9463472261)) (lf 123708011454621) (lf 94905178124558541550665754) (lf 68725718605909)) (node (node (lf 5436219409) (lf 3391779) (lf 5436219409) (lf 5436219409)) (lf 96218610196643) (lf 12953575583) (lf 141302345441441)) (node (node (lf 10268893331) (lf 3359063) (lf 10268893331) (lf 10268893331)) (lf 103915460059301) (lf 99135754527527676485861384) (lf 132506789159081)) (node (node (lf 103914654638229) (lf 131951596797976) (lf 103914654638229) (lf 103914654638229)) (lf 106114751733905) (lf 745555) (lf 132507192090799))) (node (node (node (lf 40134926016521) (lf 3252619) (lf 40134926016521) (lf 40134926016521)) (lf 87650737709102135901454371) (lf 33539064504365) (lf 139103322218715)) (node (node (lf 3422740499) (lf 3244337) (lf 3422740499) (lf 3422740499)) (lf 128104447402149) (lf 96718788228420168508112928) (lf 59930162520133)) (node (node (lf 88520954929301) (lf 3506533) (lf 88520954929301) (lf 88520954929301)) (lf 3288719399) (lf 876621) (lf 16040943787)) (node (node (lf 2214846487) (lf 125355600674856) (lf 2214846487) (lf 2214846487)) (lf 11363464596172608782356) (lf 120960776315028) (lf 141303419314353))) (node (node (node (lf 900812294115631236) (lf 3178765) (lf 900812294115631236) (lf 900812294115631236)) (lf 55528894308389) (lf 95509714830349899516968988) (lf 8265136760400524181660)) (node (node (lf 46730922074117) (lf 3277119) (lf 46730922074117) (lf 46730922074117)) (lf 1400875) (lf 9445602264933327044768) (lf 127558718357668)) (node (node (lf 7969822186296669536392) (lf 3457393) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 16040452263) (lf 7315496973) (lf 68726792429613)) (node (node (lf 14966841503) (lf 131953475846196) (lf 14966841503) (lf 14966841503)) (lf 104465954029718) (lf 729161) (lf 206716776808536)))) (node (node (node (node (lf 1335443) (lf 141304224522429) (lf 1335443) (lf 1335443)) (node (lf 87046201075363972919820304) (lf 138553498501216) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (lf 101716973658265) (lf 6376104027)) (node (node (lf 148437157003280) (lf 3424537) (lf 148437157003280) (lf 148437157003280)) (lf 99517413499013) (lf 139100905906333) (lf 106390194929471084095471648)) (node (node (lf 117108525670533) (lf 3293515) (lf 117108525670533) (lf 117108525670533)) (lf 59926672416805) (lf 954875284611965060) (lf 62129454227529)) (node (node (lf 18143888236565) (lf 3473789) (lf 18143888236565) (lf 18143888236565)) (lf 97318524526761) (lf 12396716465226405969936) (lf 130307497500845))) (node (node (node (lf 11074117765) (lf 70926084087873) (lf 11074117765) (lf 11074117765)) (lf 123708011454609) (lf 105015911211163) (lf 68725987057749)) (node (node (lf 10805715081) (lf 3227943) (lf 10805715081) (lf 10805715081)) (lf 95668787273890) (lf 1581121) (lf 9445746397716005191840)) (node (node (lf 1253401) (lf 3277149) (lf 1253401) (lf 1253401)) (lf 97318390243469) (lf 119310502109321) (lf 131957033337000)) (node (node (lf 103914386137229) (lf 105563585773596) (lf 103914386137229) (lf 103914386137229)) (lf 8855234388183685070992) (lf 46734814781461) (lf 1974385))) (node (node (node (lf 9740205152083120300036) (lf 3326211) (lf 9740205152083120300036) (lf 9740205152083120300036)) (lf 93469629776035) (lf 68723570860061) (lf 139103053766813)) (node (node (lf 10403111059) (lf 3473717) (lf 10403111059) (lf 10403111059)) (lf 97318121808009) (lf 141300197744825) (lf 57731139018789)) (node (node (lf 119307817394327) (lf 3457383) (lf 119307817394327) (lf 119307817394327)) (lf 4228243499) (lf 1925325) (lf 68727060930667)) (node (node (lf 4228112411) (lf 98967589650476) (lf 4228112411) (lf 4228112411)) (lf 103915996881045) (lf 1540282755513466950) (lf 9445818464107209818288))) (node (node (node (lf 24740957921293) (lf 3211535) (lf 24740957921293) (lf 24740957921293)) (lf 55528357404677) (lf 139101174472891) (lf 9298167940976408625308)) (node (node (lf 46732801122309) (lf 3440961) (lf 46732801122309) (lf 46732801122309)) (lf 58827831861283) (lf 55530505183301) (lf 7449665575)) (node (node (lf 32437539397651) (lf 3506547) (lf 32437539397651) (lf 32437539397651)) (lf 26941189365801) (lf 14832738501) (lf 110016824881924623630434348)) (node (node (lf 35736342749213) (lf 125356808634426) (lf 35736342749213) (lf 35736342749213)) (lf 4362543157) (lf 6510288981) (lf 1693423835615526968)))) (node (node (node (node (lf 1409359877) (lf 1153060608667254972) (lf 1409359877) (lf 1409359877)) (node (lf 106113677910169) (lf 1867876) (lf 106113677910169) (lf 106113677910169)) (lf 34638710399027) (lf 104576584825608357357961242)) (node (node (lf 11678236816) (lf 3244315) (lf 11678236816) (lf 11678236816)) (lf 8412490009117514285188) (lf 35738356244527) (lf 123710025179345)) (node (node (lf 7822230218758660702340) (lf 3244369) (lf 7822230218758660702340) (lf 7822230218758660702340)) (lf 90671650296583557193433100) (lf 1646665) (lf 57731139051561)) (node (node (lf 85837127663781805736280084) (lf 92369177608216) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (lf 132503030849705) (lf 123709085524113) (lf 8855504637150434525356))) (node (node (node (lf 13221798021) (lf 141303419248833) (lf 13221798021) (lf 13221798021)) (lf 8265006124671624773776) (lf 855787295844155546) (lf 68725987057693)) (node (node (lf 14027071633) (lf 3457321) (lf 14027071633) (lf 14027071633)) (lf 57727649128457) (lf 70922862583869) (lf 827491)) (node (node (lf 18143619751945) (lf 3408225) (lf 18143619751945) (lf 18143619751945)) (lf 130304812884109) (lf 128107668906121) (lf 7315742763)) (node (node (lf 6936696433977169445004) (lf 131951865233436) (lf 6936696433977169445004) (lf 6936696433977169445004)) (lf 3557187619) (lf 12544200349672429731860) (lf 111225898279995991999184944))) (node (node (node (lf 110511187370117) (lf 3482023) (lf 110511187370117) (lf 110511187370117)) (lf 55528088969251) (lf 35738221912093) (lf 139103322218701)) (node (node (lf 29138736029715) (lf 3473723) (lf 29138736029715) (lf 29138736029715)) (lf 128104984289417) (lf 141300197728433) (lf 13134550210374361710628)) (node (node (lf 119307280490633) (lf 3309933) (lf 119307280490633) (lf 119307280490633)) (lf 7449600047) (lf 5436448837) (lf 68726792478765)) (node (node (lf 6375858207) (lf 125355869110316) (lf 6375858207) (lf 6375858207)) (lf 101167217803412) (lf 1777753) (lf 1007699))) (node (node (node (lf 86321394720901) (lf 3326223) (lf 86321394720901) (lf 86321394720901)) (lf 95119098552483) (lf 103916399599773) (lf 6510338079)) (node (node (lf 99516071190675) (lf 3178821) (lf 99516071190675) (lf 99516071190675)) (lf 102815948431523) (lf 55531042086981) (lf 1612349146718060582)) (node (node (lf 102815008792731) (lf 3408249) (lf 102815008792731) (lf 102815008792731)) (lf 62125695688745) (lf 14832738445) (lf 132507057873069)) (node (node (lf 53330676293663) (lf 125357211287616) (lf 53330676293663) (lf 53330676293663)) (lf 35737953443865) (lf 5973385241) (lf 8389615675)))) (node (node (node (node (lf 2483134469) (lf 8658067553) (lf 2483134469) (lf 2483134469)) (lf 106113677893785) (lf 34638576115739) (lf 1810525)) (node (node (lf 3288473609) (lf 3178785) (lf 3288473609) (lf 3288473609)) (lf 25841275035683) (lf 12953575611) (lf 141302345474257)) (node (node (lf 1677910035) (lf 3424597) (lf 1677910035) (lf 1677910035)) (lf 90673421238059478307602444) (lf 57729259970569) (lf 7047028777)) (node (node (lf 88521223397517) (lf 109961363914776) (lf 88521223397517) (lf 88521223397517)) (lf 132503030833321) (lf 1080987069898653840) (lf 7584211051))) (node (node (node (lf 40133852209157) (lf 3162371) (lf 40133852209157) (lf 40133852209157)) (lf 2617548835) (lf 35738222026805) (lf 68725718491165)) (node (node (lf 1543675923) (lf 3391789) (lf 1543675923) (lf 1543675923)) (lf 89464347826477860678582280) (lf 96716463925156082222497824) (lf 811043)) (node (node (lf 84628054252200188107210772) (lf 3375461) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (lf 8707709976289488486540) (lf 1044953874296242312) (lf 7181459499)) (node (node (lf 8117414155484147122316) (lf 98967321215016) (lf 8117414155484147122316) (lf 8117414155484147122316)) (lf 1482805) (lf 119311307415701) (lf 141303419347177))) (node (node (node (lf 110512261177481) (lf 3211529) (lf 110512261177481) (lf 110512261177481)) (lf 29140078370853) (lf 68723570810925) (lf 121510330736797)) (node (node (lf 15944596496389) (lf 3309885) (lf 15944596496389) (lf 15944596496389)) (lf 8560081976655523119240) (lf 7121298999747529801888) (lf 130307497435301)) (node (node (lf 119309428007049) (lf 3309935) (lf 119309428007049) (lf 119309428007049)) (lf 11745452199) (lf 6241755205) (lf 68727060930637)) (node (node (lf 10671579287) (lf 105565196386356) (lf 10671579287) (lf 10671579287)) (lf 12819161239) (lf 5973385241) (lf 679987))) (node (node (node (lf 95118293049477) (lf 3178773) (lf 95118293049477) (lf 95118293049477)) (lf 125905692565667) (lf 106115557138589) (lf 1843297)) (node (node (lf 117110136283283) (lf 3375433) (lf 117110136283283) (lf 117110136283283)) (lf 129205167022243) (lf 11953940565911115702276) (lf 7047258185)) (node (node (lf 120409073885339) (lf 3506553) (lf 120409073885339) (lf 120409073885339)) (lf 62125695672361) (lf 53331750395977) (lf 139104396091621)) (node (node (lf 35736342732817) (lf 116561655005256) (lf 35736342732817) (lf 35736342732817)) (lf 12953526453) (lf 5973286937) (lf 68726792364093))))) (node (node (node (node (node (lf 141839281831940) (lf 14020102025498287898684) (lf 141839281831940) (lf 141839281831940)) (node (lf 53330676293657) (lf 131955623329876) (lf 53330676293657) (lf 53330676293657)) (lf 12416524441) (lf 123159866671304)) (node (node (lf 253969) (lf 3277079) (lf 253969) (lf 253969)) (lf 99517145063557) (lf 103915996946589) (lf 106390194929471084095537232)) (node (node (lf 117108257235077) (lf 3195211) (lf 117108257235077) (lf 117108257235077)) (lf 1053944579064422562) (lf 125908377247941) (lf 860233)) (node (node (lf 981886983818403986) (lf 3391869) (lf 981886983818403986) (lf 981886983818403986)) (lf 62125695639569) (lf 62127843385361) (lf 132507057627309))) (node (node (node (lf 10000343173) (lf 8657969249) (lf 10000343173) (lf 10000343173)) (lf 106113677861009) (lf 94905178124558541550600218) (lf 51133398294557)) (node (node (lf 10805715085) (lf 3178789) (lf 10805715085) (lf 10805715085)) (lf 11342766243) (lf 12819325103) (lf 141302345375905)) (node (node (lf 10671562903) (lf 3408215) (lf 10671562903) (lf 10671562903)) (lf 95119232770189) (lf 128107132035269) (lf 131957033566408)) (node (node (lf 121506840682645) (lf 1245208) (lf 121506840682645) (lf 121506840682645)) (lf 132504104607913) (lf 679955) (lf 16108085482))) (node (node (node (lf 40134926082057) (lf 3260675) (lf 40134926082057) (lf 40134926082057)) (lf 11208532131) (lf 33539064504349) (lf 123709890977949)) (node (node (lf 82814444134824463330082835) (lf 3375413) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (lf 97318121824393) (lf 106115691421873) (lf 59930162520101)) (node (node (lf 84122774184073) (lf 3539301) (lf 84122774184073) (lf 84122774184073)) (lf 4228259887) (lf 876635) (lf 130857723322538)) (node (node (lf 4228128799) (lf 131952670539816) (lf 4228128799) (lf 4228128799)) (lf 11363446580124630417428) (lf 118761551593620) (lf 9445818464107210014928))) (node (node (node (lf 900812294652502148) (lf 3244301) (lf 900812294652502148) (lf 900812294652502148)) (lf 55528088969221) (lf 106115557187765) (lf 9298167940976811344028)) (node (node (lf 46732801155093) (lf 3309887) (lf 46732801155093) (lf 46732801155093)) (lf 32438613270563) (lf 9445602263833815416992) (lf 129757741613220)) (node (node (lf 7969822190145161576584) (lf 3482023) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 16040583343) (lf 14027432133) (lf 59930162339885)) (node (node (lf 8191210140627843104918) (lf 1474612) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 1515577) (lf 5973286937) (lf 206716776808504)))) (node (node (node (node (lf 10872832132) (lf 140754468831452) (lf 10872832132) (lf 10872832132)) (node (lf 88521357631641) (lf 1835104) (lf 88521357631641) (lf 88521357631641)) (lf 106115288604825) (lf 6241869907)) (node (node (lf 1302673) (lf 3490073) (lf 1302673) (lf 1302673)) (lf 125906229502117) (lf 7084401006900703232156) (lf 106390194929471083827036192)) (node (node (lf 117110136348821) (lf 3342667) (lf 117110136348821) (lf 117110136348821)) (lf 59926672416781) (lf 1026932878649892996) (lf 62129454227497)) (node (node (lf 51129505521691) (lf 3506557) (lf 51129505521691) (lf 51129505521691)) (lf 106114751783085) (lf 12396716473473078755344) (lf 139104127393965))) (node (node (node (lf 13221601413) (lf 141304224686305) (lf 13221601413) (lf 13221601413)) (lf 7084274890716363292816) (lf 855787295844155546) (lf 53332555767837)) (node (node (lf 11879456905) (lf 3309863) (lf 11879456905) (lf 11879456905)) (lf 1384489) (lf 35738356260921) (lf 9445746397716005126304)) (node (node (lf 18143619768341) (lf 3211615) (lf 18143619768341) (lf 18143619768341)) (lf 130304007577765) (lf 128106595131529) (lf 1925227)) (node (node (lf 121506572181645) (lf 116558702215196) (lf 121506572181645) (lf 121506572181645)) (lf 8855301943827497320592) (lf 51133264076821) (lf 62129856946257))) (node (node (node (lf 84122371432581) (lf 3350935) (lf 84122371432581) (lf 84122371432581)) (lf 1351717) (lf 35738221977645) (lf 123709890928845)) (node (node (lf 84672462880915) (lf 3506485) (lf 84672462880915) (lf 84672462880915)) (lf 128104984289445) (lf 141300197744817) (lf 59930162274341)) (node (node (lf 119307280507017) (lf 3457387) (lf 119307280507017) (lf 119307280507017)) (lf 7449468971) (lf 1925339) (lf 62129722712109)) (node (node (lf 6375596059) (lf 102266124582956) (lf 6375596059) (lf 6375596059)) (lf 846777897163456660) (lf 1540282755513466902) (lf 9445818464106941382832))) (node (node (node (lf 42334217805837) (lf 3244303) (lf 42334217805837) (lf 42334217805837)) (lf 55528894275589) (lf 103916399665325) (lf 1826911)) (node (node (lf 83417800140907063963435012) (lf 3473729) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (lf 10994736874783114616866) (lf 55531042054213) (lf 1612349146718289990)) (node (node (lf 50031738724379) (lf 3539315) (lf 50031738724379) (lf 50031738724379)) (lf 35737416622125) (lf 15906480325) (lf 110016824868412175078228012)) (node (node (lf 53328528793629) (lf 131953878499386) (lf 53328528793629) (lf 53328528793629)) (lf 31339638497305) (lf 53332287332377) (lf 1693423835615526968)))) (node (node (node (node (lf 2483101701) (lf 139104060407996) (lf 2483101701) (lf 2483101701)) (node (lf 123705863954585) (lf 138554572243056) (lf 123705863954585) (lf 123705863954585)) (lf 34638710399003) (lf 14967087323)) (node (node (lf 1187857) (lf 3277083) (lf 1187857) (lf 1187857)) (lf 8412526037914533249156) (lf 35738356244511) (lf 123709890961617)) (node (node (lf 7822230220957683957892) (lf 3342673) (lf 7822230220957683957892) (lf 7822230220957683957892)) (lf 90673421238059478307651620) (lf 44535120453701) (lf 7584161865)) (node (node (lf 85837127663781805736280076) (lf 98966247473176) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (lf 132504104607919) (lf 132505178546321) (lf 9298226494919463764140))) (node (node (node (lf 7231862348606289805445) (lf 141304157569248) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 8265006124671624741008) (lf 103366643761306) (lf 68725718556749)) (node (node (lf 14027202705) (lf 3522857) (lf 14027202705) (lf 14027202705)) (lf 89462576903014139050622984) (lf 35738356228129) (lf 7181475939)) (node (node (lf 48930482233365) (lf 3440993) (lf 48930482233365) (lf 48930482233365)) (lf 6936768500368374268044) (lf 1044953874766045380) (lf 7449960547)) (node (node (lf 8117288054694580748428) (lf 138548935098396) (lf 8117288054694580748428) (lf 8117288054694580748428)) (lf 3557187603) (lf 12544182333624451366932) (lf 111225898279995991998988336))) (node (node (node (lf 110512261111941) (lf 3514795) (lf 110512261111941) (lf 110512261111941)) (lf 29140078338083) (lf 68723839311917) (lf 123709890863261)) (node (node (lf 46730922074131) (lf 3522875) (lf 46730922074131) (lf 46730922074131)) (lf 128105521160329) (lf 141300197695665) (lf 13134568226422339960868)) (node (node (lf 119309428007061) (lf 3211631) (lf 119309428007061) (lf 119309428007061)) (lf 11879702699) (lf 6241787981) (lf 68727060930661)) (node (node (lf 10805829787) (lf 131952938975276) (lf 10805829787) (lf 10805829787)) (lf 103366241058964) (lf 6510288981) (lf 1007667))) (node (node (node (lf 95117487743109) (lf 3358995) (lf 95117487743109) (lf 95117487743109)) (lf 99517145063587) (lf 139100906021037) (lf 1576312652513886238)) (node (node (lf 117108257235091) (lf 3195205) (lf 117108257235091) (lf 117108257235091)) (lf 129205167038635) (lf 55531042021381) (lf 1908841)) (node (node (lf 120407194837147) (lf 3424633) (lf 120407194837147) (lf 120407194837147)) (lf 62126769446959) (lf 15906480269) (lf 139104127639781)) (node (node (lf 18143888220177) (lf 131954281152576) (lf 18143888220177) (lf 18143888220177)) (lf 4362543145) (lf 6510288969) (lf 8255266875)))) (node (node (node (node (lf 2483200005) (lf 8658067521) (lf 2483200005) (lf 2483200005)) (lf 123705863938201) (lf 67624193450011) (lf 53332555817045)) (node (node (lf 5435957257) (lf 3211553) (lf 5435957257) (lf 5435957257)) (lf 2751782947) (lf 106115691405487) (lf 123709890896033)) (node (node (lf 2080579607) (lf 3473749) (lf 2080579607) (lf 2080579607)) (lf 97318390292645) (lf 99135754527527676485877828) (lf 132506789388489)) (node (node (lf 103914654638235) (lf 116558433779736) (lf 103914654638235) (lf 103914654638235)) (lf 106114751766673) (lf 696403) (lf 62129856929839))) (node (node (node (lf 40134925950981) (lf 3187075) (lf 40134925950981) (lf 40134925950981)) (lf 2885984291) (lf 35738222026797) (lf 105180088500219139439820828)) (node (node (lf 1812111379) (lf 3457325) (lf 1812111379) (lf 1812111379)) (lf 89464347826477860678565896) (lf 96718788228421268288241712) (lf 7181459491)) (node (node (lf 84628054252196339615170568) (lf 3391845) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (lf 8707709974640019669132) (lf 1044953874766045320) (lf 109412288176133265261609002)) (node (node (lf 8117414157133615890572) (lf 102265856147496) (lf 8117414157133615890572) (lf 8117414157133615890572)) (lf 31339638579221) (lf 121510330671253) (lf 132507057856721))) (node (node (node (lf 110512261243017) (lf 3227913) (lf 110512261243017) (lf 110512261243017)) (lf 24741763391493) (lf 68723570810909) (lf 139103053717661)) (node (node (lf 29139004497941) (lf 3326269) (lf 29139004497941) (lf 29139004497941)) (lf 8560118005452542083208) (lf 9445602264933595545776) (lf 129757943210180)) (node (node (lf 6789122479188201341064) (lf 3342703) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 12819226795) (lf 7315497029) (lf 68727060930605)) (node (node (lf 12819095707) (lf 109963242962996) (lf 12819095707) (lf 12819095707)) (lf 1564839) (lf 6510288969) (lf 1666398938913718322))) (node (node (node (lf 112711552966797) (lf 3195157) (lf 112711552966797) (lf 112711552966797)) (lf 125906229436579) (lf 139101174472885) (lf 53332690051153)) (node (node (lf 86321931657349) (lf 3408201) (lf 86321931657349) (lf 86321931657349)) (lf 837765199746654370) (lf 117111747322053) (lf 7047258153)) (node (node (lf 102815008776339) (lf 3539321) (lf 102815008776339) (lf 102815008776339)) (lf 35737416605713) (lf 62127843418185) (lf 132507057823949)) (node (node (lf 53328528777233) (lf 125357748158536) (lf 53328528777233) (lf 53328528777233)) (lf 12416622761) (lf 123709622493385) (lf 14020102025499227553884))))))
set_option maxRecDepth 524288 in
private def p1798905 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xf4a606c4e90a412c5603f833e916b2c5445a4c0b8bda300242ac855116930260468911130221aa603c829162130163c78bc098070d5c1814c0190560804588cb110fd92ffe2cf87eb159616d25fec75b14312fee144840907a12fe614783d697ef03845ef4bef8b061a42428cbef10a225d43f54bf588822fca484c9090a912fce0fc84c097e320a450c4bef923624fc5f14a939526246a459caeb11652fb62cf85b297d71ad43684be989de1c3436b4be78bde081c09e4be581d618bc5f04be38daa1f642db4be18bd613bc2dc4bdf83f62f625eec4e90b712f6e2f98bd9808e050a5ebc21d037d2f5612783c697a7039c2db4bd18be22f3e38387ea979b1c2c50c4bab97561fa25e5c26b14292f260a582d8978f1c943e847ef97561fba5e2c25f057d2f0e21f84be921724b4424c5491092242a5e0c07f06812efe1ae824b060d2ef602385fd175a2ee409f4bbb8fda04f45dcc97d176f24ec4474bb58a0a1b92057ca2d05be0b6c1ac80af0129214e46588cd10a621544c58943176720143e986d2975f11145d74bb188ee0bdc19f4baf876629ea543c217150d2eb62fe87ec975728dc1e24ba98da61f4c4004ba7946e0f0a5d2c6490b912e8e07383ca924b264c4924ba1893a10ca5cfc45d07852e760658b9b8c3206125ccc227074a103c2724b9788ce0f425cac08d093621c44ad88e497271c2c3ab87e5172328ec400487d81660252078c00701e220f44c0887c971f0a4413e800e971b11fc4094b8b8516142c3724b89849e0f0a1cac39501292e1e3b886de970b20ac59c4b8380aa140c29e490587560e5c04a483f907e24142a44b81876610f41e14b7f8d6a1b4a5bec98310812dee1c485890f75299e1d98449079208e65338800846708cc047823896f3027404d84c296ef1cc439b86d096eb167c2e74b738a42027c28f4b7181ce17cc1e287dd0b6d2dbe38e87ee96db262c5b5c97912392d3e1cc8b4e96d30494093800f012a0a9c13a838d05b12d9e4178ae496cb1f5c4014b63894e2d2404a44a785e6129a5a8c2f316a12d8630e85c896bf05e40674907920e15225aec46f0865129e253843096b70a241ea4b5996221fa25abc6f70fc92d5639e842a96a727d43be89f696a305d404a4b4f84ea0b625a6c5ed0fd12d2e17a8436969305d42548432968f20ac3f44afd893e2bf25a2c2a907c92d0e0eb8b2d886610dc0ed8b2c96830e3404a4b3f88f2204a59ec2a9094e0f9259dc65f090a204a59cc5e10fd12cde30986110d192cd658b8b0096670b8412382e296632a3c2db4b2f873a0a141714b2d86be0252595c27905bd2ca651b87e6964f09ec1eb4b258f161b82591c27b16312c863be86e0963f1d2430e880e963b0e743c287d0963715bc2b6880e963312241e84b1792861f9c58ac85512f52c4e42889750fc92c4652c84c4961f23c42624b0d8fea200a585c96713192c2628086e4960f0a9416e4b05952e0f1a581c2a705b12c0635a86fb0da92bfe52886d490af215c4be4afd8942025257dc94312ce247a578c2a915e12be60078af7854e0f9257ac93b131d2bce1ac81db01292bc625183e495df0e4c15482e09137216444d48bf92ce22fa51cca39127d2bb61c9809492c31eec36b896115d7262449f4ad58bda2b5456c4ae985c60b841238298945310345148ae784ee0f42572c7851021159e29f853d0ace1442571c69110a624da570c5db15bf167c2db4add8f020e842c988350fa12b6e38588290fce29be52c84c291e323c453787e695b318bc2f685b89127260c44948bd931222f256bc0f507a52b5656587ea95a71e2c4084ad1946a23aa567c60301ee0592566c5b71597292c4ba4ac98df620ac3f34ac790522b162ed87e895871c043f34ac18a021b7a55fc5930d6525064bc8940957b1814115816695770e9c3e4488191ea26044404ab982120f4a55bc7a1156b1e74559c08d0a9221b44c189069563197c4094939927624e249ac68b130e262449a4aaf81fa0f4a556c62f04021a2a555c3f509852aa61e88aa787a603f45164aa592f225da551c1f909892a8613f8a9f8526003a54ec65f102d2a6e32b86470aa12a6640e87e8952f21644684a9591922a4e4c4888a95231d244004a8f94ca233a546c0f70b892a2e31d88029513093c1714a8784520252542c9690fbd2a0e046804d10d6260442d4a81821e0f5a53fc0790681213e046884f10e929f631a868a94f709741e14a7980f202e253bc26b078529d61d084e294e70864116809494e323443f58a6f90b225fa536c4e90b6d29ae3c0828f0dc129a61d98805078a299e521898a94cb215c4904a6387660f12530c341067a09241834a5f9312261a4a4c993129129762f6882b14b90a56004800d052929763f58a5b898229664bb897911d9295e003808d1082260c4364a55800e2116422884294a71b4c528c8cd149f259c4a14a4d90b223c232dc6490cb61542525c9891235292627a8a47800e15244218971121129162a7866a9487214c4654a418fea200251fc801147b1f9c51dc987147326244ba4a3792ea28d64c488c8918721ac4c088c2946711d4216833c9463088c1098094945f120411284e2945b09dc143800e945709240074a29881a0f441e9828701ea003a513c5810c661a42512c623144719c43454a218a02170250fc6fb0e02284250ec381097d) (ReplayFast.packedGroup 6 0x25fc109899312f223cc50788d311da24dc44884c102821a6c0a18347023a033c071800f0476093400382e51082210c4c1897110da238444a808d093602943fa83b308522cdc0b84c73989e215e44788570fd131c606f845f0bf6207431a8a95189e2bd45b24c6f8fa22862636c0cf18d728b41ea4c6988de0f5a633c2650e1e0afa54ac143152a0f1262ec3b3087a0f12269c4d318ba31962f489a698bb134c0498a8715f3178450744d395f2134c0ed81d918ba318e37b86fb0e02285450c877d0dc20b4416183e498c3017c62ec70913952be60ed81d907ce0f9457c89a71723017c10a89cb07ee27ea57cc3e707e60fe41fd89e713f6272c23f82c307a11b8e1f989a68d4f269c296c05f1395134e296815902a2134a296c6a71276223c34d852c8d4f25f43f5452d934e07a401c80af0286279c07380df141226e432f85c50a5a172234dc1e9007203440a88143134d134e26989e703ae076c3f5897f11e62344448809303d21a6c353805f041e2a1c10a89cb1372283c4fd843308a220ac4f88b1107662ebc5c083850fde27641278265143203ac3c28a151412140438f86e28d4f075c0ed81d9015a07a401c89a718a6313c50489b9019e197c0de802515f2018234dc4d313ce07640eb81db0fd625fc47988d1112207a401c869b134e313c4dc80cf091a11e44ec89f1175e272c02b8af88d3710ec0e0809300be083c5438215139626e450789fb180220ac1bc838306e62764046847710de27c44b883b31702210c3f7801f04a6036400344d38fd625fc4798891012602bc02f8151041e2a1c10a89cb1372283c4fd83d308761224118cc01045f0de44ec413b8b0a148a057c4d3015e00a41ea80af09a60b4c0f48039134e0f9c0a183fd07ce00ac00580ad13f604ec21d82311436207c34d846f08e208cc117809303b6075c4ec81e916b210e41b58381060228643a187450f961a9c3e4469b93f600a40158231143610ec1f389a713e21fd43728a151722276424389b901c22824119802b0b921a6c2e34b91903e1d944008b6d930e2d164c48a5b92ea1fa249fc70b0eae2e443f64231934e122c4dc823301c2282432885c8827700a41eb40af89a60b4c05681e90072269c030813b02820ffc057419f94b61fa2057c119015a2db449f8093168a0aa411780af07a6067c067413b815a018403184d303d200e44d383e707f227ec5b6811903b204ec62e824f05020a241e989d9142a10ec23e846708fe1bec4dc823113e2286c07087f50eca28245bf85ff0b8a250e4a1861d12ce26344024b6d815a2bc449fc09503b614be1f282c307a9134e05681e90072269c0688027028604ec03083e707f204644fd8af114e6025450781db07ca2bdc161800f07a203f421d846708fe28244f88a1b0c5a167c3fa881d05af30fc5b6880285a702b40f48039134e0b4c0688027028604ec03083e707f2046416589fb15e20f9416ac4a501290b4e056852f0072269c49f853505a6018401482d709a60b5262fcc59174227c262cc4491619134e0f489a713960fec0a186f718a603844f389b909a60f5a62bc4431481134e0f4843b09a6316216bc2d718ad3166245848713f6286c4ec881f189b0de458842d783d2314c16ac5c714110b4e29a86f703d200e416b82d305aa1c9450c8c5d02820f544f38c53189e28244dc85c30cbe31340d481ab143631644fd4c5d87e6315a49fc0ad0a5e00e40318069002200a401282d705aa315c4d381e907e6314c6278143028228244dc80d5023224fc4fd821115e2025249fc93f0356172249fc9a707e6280437b81e9127e286462c8c5b143531661f988290fda25dc4bc898b11da114c26284c1180e0ddc1c481d113b202341a0833710ea1d243a188e9100e2004487861d0fe61fc43fa81bd0a9227c40be85538aa6154249fc6f70e4228543f5897712ea25e44c4898b127e316c50d881f18b1316e32f85c898b31ad42298c2316fe1b44400825b09da1fcc3f88a4698471d243b28c2298af0f544f34c4f87e6037c0a14ae3904e160c3f68ae312ed313610e82210a5e00e437b8211012a089450789a703d21c8c3928535142a286441385fb0fca25fc4798891189e0344626813a989f08945078827043a269c2fd87e512fe23cc44881e9189e282462989e718ab11f41e74c5387e6039c0a14c4f844a283c413821d134e17ec3f28975131224fc4bb897913160884108809503d2170c30e865f0356286c1e78757100e279c5bf83c1189d14be015852f00c52f561f982a915e2128c08c84df027a20644478bbb12761bdc4678bd505b53146110848107662d8c4f84c4f904e0fcc2fd870b1776313608c8af0989708945074c4981fe03cc0074c478fae1f6c4028b0b0da531162cf85d909de16dc57d86d0988711c41e84c418d761af45234c3f8c5a16d2616c039185930f63ea85b4987711245314c3987d60f2a61bc4ef17d530d6464891b18670f1c618c7dd0b6930be4028b6d0b6930b614d82bc9857144c3794c29873e0e3c04a48c391860232613c1fb0d212c2e5858942984b11ec1e84bdf8bf22f7a57acaf5111d22364bc888c98470d044ec4c21821e26e260fc97f0286216642c8890980f0e041fc8c06983b0fac4fd4c1b90da023260cca950285305e2fd83f90702300260ac47f1571304e52883c898232e9c3f54c0f821e)) (q (ReplayFast.packedGroup 6 0x26aa63ec71304ca304256ec71f15ba283a0adc59f0bb6056c3f445ad8fb216b436a469f8e921ba2296c07918e906ce34f8c85036627ea1dfc7dd077e16d20d9c1b30a5a117430e89a7140217c463e840518f6272a63ec45d07e22dbc4bb897f12f223cc4c588d116ca2b1263dc5f10ff616a4646861d074e1c1c3f2897712ea25e44c4898b1236200c62c87d513e216d424e80eb18f613720d9c52d061218743fd83bd1032207450789a7140208ac63e89cb081e0e9c27384e5074e08ac24e84a3094a124404a81b30b3231d263ec5f1103a283c115881908ba09741f8871d18fa1fac1d9897513e22624202849d186a13840758c7b88d626e2296c45d0c3a14b440c881d141e269c11586050b261ac430b8c7b124210146444c7b88ba1bdc392871f1396285463c83f118f5322611583a7120a272c0f1825d07e2058c2cf85db01a201a41e5452d8b5214b422e861d0ff625dc4bf897911e6262c4688b65100e1d944d38a15191a1c7c56289cb081e017c1d38b3305c6093c14583c9001e034462fc12502bd2b161f88a7a8a5b269c2968ac492431f3c3e885730e821542296c3f10bb61f9429685db0b3e0f9c3fd85a9191a18746448abd02be199c06881b1034616d4490893b131e317a646c21d0456199a644c3f11912272a645c031022d322637b83e7074e2ccc17181250df6003c1458a14990b321450c4c878ada15a429b4c858c3a117440d875f100e261c4c489750bb6320e38087e499030fc45dc4c7f894a128c04a4c7d8e3a17c46084c7b8eca311c42983c298f309ac12e89c495db0e945764c77924a25ca5b6cb6d100d31d602c80b8948b15345224c7388d610ca638c81d0bda1f92637c97712ea25e44c4898b123631b640187d50b652c4e589898698c7167c2e84c618eca1d7c5084c4f8b061eea611c3c3119226244ba8a989773206c336c7190fcd199e336854b0ccd1a7e22e861d0bea039c1f98af113f61a7c507490f8fd228ec4874b9196da200a34fc3f301ce17d430e869f119e24ec4908b378b3e16d234fc45d0c3a0f141e58c3b0fae1f7412e8c2f0b6a1d243af891b131225d43f487eb10321bdc50c8b370b321a7c4f889cb15fa100c1d384e4966f1f441d389ca95e320745d5881d16ca28ec54c4a8785161b82518c27505ea0cda4b1c3a900ba0b8249bc3b308920f22487cb65175523e62d286710b99226640e87e4912301e410d81be911f260441e800690bf25c447c48438e161f92353c05f05c11a6e4bb897912c5134e08c85d087b725c442f415b959616ca0acc40315e105463fa8c59100a206c3a48c6e815f0f14034ca8f0b6901562ba8080804b015450081d703b6076404980ad03d2134c34d8a0f108601a44fd80af02b605441078159137200941ed8064887303ac50443db95ee033c00742d388262e52119c7e912ea262448d80eb18622eaa012c82b0382002c00880290056009402989cb07ee1c743f68c0112ee0dac1c2837907060dcc4bc8a1913b2023449b889910d6260443282330b86282431784390d22286c2be878500e60d040cc848901d6279a119c3f710560704049861d08721a4450d857b0f0a0d0419d8477101a0c1c0d5c7450f9902be34d8a0f00d227ec41588430126015450084d3015a07a401c89a700c608cc1fc8027005200ac01283db13ce2d643f4836b12ee25fc4bc88f3131622441698c531412316c50d85c90c3a06ac403874918461ba450a406990861a6c507809300aa280426981db03b202b40f48211042a26e44d3806300d2009c01486a713ce02bc487888f08fe119c49d8a1b13e2263c40e88758fea18d440146a780720fcc63886a71435210e02a80ad0876210c4f3887513f608540318069004e00a4487c409079d21d642189e70d36283c04980551402134c4158875134e0fe41ed4875887601540568151041e05644dc83cf08aa00a44ec828100c9210e42189f1087602b45a1486d88a627ea421c447087a26e410889fa8d37024c02a8a0109a6085c10c89fb146226e434d8a1b015a269c1fc806903b607640f486a713ce02bc447893b12fa2f3a353c039189e223c49d897d18c61faa34dc9a707f207a401c881f07b631cc4f344d38bfa17dc4d38061950e283a02ac1c1012607a42698a1b00c2015402f820f150e08544e589b9141e27ec22c86350bc210e640e8a9916b225dc1c1837312f202344c5893710ea201c401869111d21fcc3f8855905a3243c2a44055934e018402a84d314360b444fd881f0bd20f6e42b80ae85a3269c030805509a6286c0498a73141e17ec54c8bb9015d018602a84d31436075c0ed81d901260f9c5c889a707f20fec2f489fb139602bc539805718da2bdc4458a0f01a2003c4c480fd123628242cf8c3e80ab279c02a83f307e21a9a02ac4d31436018410789b901262a1c5078635103a01540ec81d702a2033c00782d113ce076c63083e50fce092c4bb843912f227c44c58c5880c30b440ed81d9012602b41ed806100160ab41f243db93ce134c50d8039134e0f6c4fd881f05a2015c0eb81db03b22bdc00785e9019e1fa45dc869a85a3279c2698a1b007205644d383db0822015c16843db812607a41088a73137231c450742d182b2269c2f483db13ce134c50d81d703b2070405681e90072018420182d113f6207c2298b5918e61fa44dc897312ee) (ReplayFast.packedGroup 6 0x29e2112c78d0ef215420d9c171000e211444a41a788ea06ec2168336819306cc06489d8830f0e941c984e1022f084404a40c98c3a069c4fd80c907420e6408b8745030e0cd455e41878192045c30e87fb0b52199c1c7839f05aa061c40c822485ab086404a42258dc6232a0c3c0c907420cd4064838f073e045c234861d05aa2a6c27041518196061a08bc3bd0b521fec33380c907320e3c64683a1073e0b5404a8117066a18745174117824e101423484e108660f9434c817f055a058c005811681931fec2d486670c3a03240a8822510322da4656891b1192269c1f98994919307a44d38a730bea039c1f98159119204644c4888b0279246e3fd85a901920544112881916d213941f3840313292326464891a97ab25fc4ba88f31312234448dc91b15bb30c41e24995995a1fec2d486670cfa269c19a89f1139626542fa83b315ba31f450a4b698cce11a42718c9114e619ac1798b638ae615d419e46a18bea3222112c0c90c3a08943508745157b32b465089ab133203ac2fa890e8d4303240a887fb0b52199c30e84690d422a6e1f388cb934e26e42fa80e708be243a112c0c902a21fec2d486670c3a100c11286a189ba1a8426f422588d208920a8c7fb0b52199c30e849d195a089424e8819066a269c4f88c7f0bea039c1f9859918762324465898912f225d44c587eb0dee0542112c9a713e20fcc65040c98ff616a4333861d191a101406484dd09ca11a440c869d0d32327c1128a2f939627c41f88ca0844b1014272883510320ef42d48225080a1a4c02f8abd02d22da40198538844b016463a816702d201dc092811681930ef42d487fb0cce127463f80c9044a26564e589f1137228041f880eb0be21c745388c3a844b12743fd85a9191a291433383bd0192089419a8c9f0d27286450085f10e2e2c4a19ac81b143108962518405106a16642738c750f560cd43e641af92ea2d5a0d3c1a713f612040d783a107320e3c1cf82d5145e187411286930e8b0fcc1f889948d27286440d8c59130e26444c488f312ea234461d80e719022652112c225080a138434c86930e8a0252517c1af194627c23a2c12703ce068c0b141af8902089430e81af145e137440c83e7080a1d1462c899111e623444dfcc3b01ce269a3a2c9f113d62a6a0d7c481044a187424981af07ce0fcc1f884e710321a7429683b30fea112462c89851326234c212842302d60b945b187f5036a0cf419b80d10e92093c533452d893a26644df852d18fd06be2498481044a18740d7881b0e8a0ecc3fa844918b226144c8899311e6234c4688425187605ac06881b516c701e463f4745893a27c20d7ca1917aa11243fa822509022d8c249861d106a139c20281af100a1d2441a848115361d1463f41af88921fd41d989851322264c47988d311a2108c61d83c305ca039c12781af0f020ce25eac49d0902062c4f78c8518fe20d43ba874580f216643e6874506792d8e20184e715e320d450c4a3b80be05a2505c47513d70bdc218466394761ffa0d3c5a90ff627ec24086630f5a069c1cc839f13d60f9c1f983f1132a31fc6468af093d70e7c1c787ad09021fec30e809518fe084450589eb192e101457849eb84221eb424087fb13d62bc641b84e094170e7c2408b62835f265413289a2834f069c0d749eb9036100c2028a0b13d626844e183b30892039c38c87ee9417206c50580e7121e11244df87190fda2c4c4ba8989123630fc3ea87ff0eba1d346554a0b9036266464c89948cc727ec33183f114160e841cc89c69417198c0d3c9fb0bb61fec2d483e707e60fc424081a709ba3234110821117aa26520d3c7fb0b520f9c1f981a7090231fc110807909ce269c3fd8c7f044220dc40c83f107ce272c4f88c750892165c63d8a00834f120424e81a709b9198e4fd861d0cc606bc1d08a0b196627ba0d7c9fb0bb606bc40e8a0e835f198c24081af0ff616a430e8c51191a2bc2649c5690ae61f32628c4dd080a2bc650789f1134e11240738af097ab02540f48403090231444d380e717a906be0d78c7e9913039c5a246638902198c1cf8b62986b099450846638ff616a4240849d1922198c2b9861d077a2f0412781a709c613742018405192e30d440c80d1168930d60d384810cc615d42b9833d178209242b48c93194e322414b4b45968a30d265bc987131225d46414cb588ea2d8a644cc89068132ce40e8c59130e26244ba85ed153132c63c086e8991300a46444caf8e221faa656c45f089226aa655c91b186a16d413182530b4616845234ca98b5a16ca0d3c221034e324a44ec08d10d6260444e4ca7836a0d040bc8b8e994b1e0414286e899470e7c1c78481012a2bf40ba843505ee2a6a650cc59132223cc46889b901d630ea64fc61d18b227c264ec11902c503263028c8d0b2a016c05c8c8900f201dc30b86b1099a2af40b480c9022d326e41f88f4835f1fec2d4866709020244110839f00f206bc0da86190cc615342b98a3314c121c64ad887099331c645898c58835f06bc3f44c938cce120464981a1042202541798434835f25d44c4891b12ee25e44c5861d01a206bc61a85b5049e1f541a087490ffd325e2f685f51341325613289d49927324464985730cc5324e3338c910cc615d40da8b510679324630c843294f3165c53c4c8f80f206d2644c0b90aea01e43354c859536))) (q (q (ReplayFast.packedGroup 6 0x333451a89750fda1c64668c9fb199f20c450c4ccd87660f145d783c708760994665c9d9142a33263c58816998f17d41fd87e912ea292c60d8cbd108204744944cc58706080c2614cc383e2074c09e4cc18b4218342da4cbf81ce3172364cc990d9132f64358c1b11ea21042d185b50b6e157427d4cbb913a0832659c3b904aa1ae42d688c88d931b243ee83b9077616dc27b88408d931b2464f8cb317c51b2612a82671082168c46486c90b6d32e664f86d7196713d44834cad851a0f3a655c7591211329e2418c7c994712944824ca18b1a1a3a64fc74b0d6e1b4a64cc5a10c3e16d264ac039028532363bb88169913122c4094c858daa251c4a28a9714ca0f1c3ee8bd298fb139c27084a5185131ee2f98b9298e7097464a4c7193ae314e3be880e9863163441f8910938703843178c311385314657588fe9863222c5258be0982f098436949b1840e07e44d84bff924a22225fbc5ef01c218bc2da4bc38876205a5dec0db01da291a5d8c485037d25861be875b0b0625825c9c71509de2f8a5c1c78510292df6020820502852dee023871b057d01b61bd806d06392da62d185b496a3039c1e24b4f82d62da25a2c27b07a12d0608581be965f03e41e94af386f22f0a577c3810f752a2654489a9087e26aa571c6e50dc215bc2864a89888211544e74a67811e0eb2530c261057d28be23a8079066d26861bb874d1565267623a8a7e93270e6c5a0498985ea09d4153824c930f03dc092812302be2cf402c8094930712742348405130613741c78c29024e26024c1c399081e13723c8c50b006a1e441a0498187ca10c417a82ac92f317842f489a092e317942f4899c926f05f449b496f876a0edc52a496d8ae615bc2e4496b82ea12a421a496780a202e24b2c469071e0e7c4a8495b8d722322091c12302fe033a4a8cafd012a05d421a494f900e2004314863d0fe224224a6c619086d060e0c1800e810300bc0404271911e295445389090ec609c249dc33d0eea1542499c81b172524ae2fb898692531c744bc48e98fea299a426c8e91099237e47488de916323a445848a191d22282434c8e910d1218e47488628a9324cc2a4408d92660232003c933000d21864998860908f256c42348ad92e222b2442c9711109241e4c189069083260c42048f793062542479c98311ed21fe4c1887e90d7260443548b791e622da460c8f3118121e64c4887890ef262443b486f931221ba439c93b10e5243649d8928920724ec481473f92ce1cfa480c96712c922964b3894c9147259c480461593261852122c9930489031e4c980c68fbf25b43ef487b92de1f7a43cc96b0fbd1cfe4a7873e8c2b24ac30a4549921a1522122c8a3048921de4528244818f21dc063487390f6031a437c879018d0236439808c90d721ac046484b90de0232003c84b000d211e4238006909b213400349c38bd62fda4dfc5db17fd24fe40d893e930f1c5c571498588aa305a4bcc3fb177922662f0889892ef17d46294963905a2dea49bc49d18e52476392896291a7180c5c148d18ef62ec2438c6fb16fd1f061f68b808d9b1c8459743bf88062bba0d3c1a70f82176c43883f3137218ec07583bf133231644c58979123a2cda349cc3d10050efe65689f1145e31644c3899113162624479897912ea234448e89370b72093c58986cd09d21bdc50a83bf0dd2017c3c0869290e3176c656897713711f064fd8469169e1f021dfc3e70fca0efc37b8a8907911f063e088d310e2117c4bbc63b01d6243a438c1a713711f064fd8469080a2d12296c87101190cae0038b7d1105069e4fd80c90b520ef4240852d06560f9c26e81a70f810cae296832b11a717d44d3432b8a5a0cac3f4897f11e6234446948d7876e0ed41318a5491a726fc4f847c18902128c2528c7f00f206ec0df80cb022a062400580310a9e1f02195c52d13f603242d483bd093a0caa420c841000d1f061838336834f12040d38afc8a5b27ec06488d709020f9c26e84e707e21fec5a88c7f0946129403c8891037603cc07f81890a96153c530800f0a5a20d43c88b8f066e092c57989ca8a5b01e4249812d09020c243fd88370f8214b463a89c308921fd41d9862d0bda31644c289871322262c4c9898911e625e4469897511a22474212842302d625dc5b4c0d103712d462408b4f87ce2d1624e84dc91af27ec24080c9080a1374249849d0946129463f8079112206ec07981890a9e29843a488d713e12bce02c8b4e957b1c4c38c8a1091af0ecc3fa84491002261c4c8898911e625d446887e91876112406885af037231640b58991084a23cc46b4a739326234a34cc62d0bda2d12059c0b315e510be3ed86d2865711d4505832b157a01fc193855102fa10ba195ca7306561a620d3c079034e2af60df81bb006205e408a49778c5a24dc61f85b918e208fc2d186cd004620f60038271107a260445349698c6e189422483b3175603b406d85ab08921fd41d987e912e625dc4bf899312f223cc4b4898b11a21f7c40083c304821ccc5234a9b8da61f6c1e34a858e3a1faa53cc39b01290cae23a832a8d3311d434c81bf03760cdc0be81790e8604542a880270ad602e2539c475132b0ce41a082f500fa246e00788cb82f210ca464c99315090e461d18391012922560b88428908b0bd4218432b865610c234cc47503762d4419b42d580b6) (ReplayFast.packedGroup 6 0x204c23f848919ae26c44fd85f507f61c643f68975149625fc42c8b550c8126c6245847f087617d433e89b113f5335e1be838513a126c64d88b10800300044f84a9b8e921e2c4f68265153533364b78908998f09543694bc387fa0f425aac0410406050a000c001134d07fe0ff869094df11044b1c201098122f666c8cd691270ae400b82bc866703e4085800e80d7210452a8c1b0f3e2422000cccd0002034407080d701ca01ac1fd85f512b620cc38c89fb0fda0e1446e897f12f622dc48089b9091606fc40b83d711260ccc2bb802d012e020a449c81707ae1d2412787b505720d4c53743198e7610aa035c0e101a20fec2fa88bd19a21c643f6897b120219cc40b874906320df43dd858900d50c6633989b913b20c640df406b81c222f433985f507f6334438c87ed12fe22dc07280d701a201ac09a82bf049e0f5a339c47f091626b2035ccd10e321fb44bd890112fa24e44bf88b71182205c3a487bb0f6a1604121806a86330ccc1eb424387fa0f4a035c749077a26b41eb81bf049e01ac19982b913a20d4c18c831d0e76224c12182d114aa187c42586730d1522f62fa80e101a20fec10388bd0e261fb44b1897f00820e0c45b82bf1622093c21d83d6917b2d5445e8379198d22f626288eb117a26e424581bf102e0f5c0358749049e0c746634b55887e331a4b1c0d101c2035c07285f512c6081c1fd87ed12e625d44be8aeb12722d541bc88db102e0f5c3a4824f17861f4c6638cb30dae29542d884f509de24542c68690998f236c6654bc3902e1d243698cca96ab17d41fd87ed12ea2bac4bf8a4d12e6039406b8b11098610ec21f84950832125c60d88411966332a4b1c20707f617d438c838511ba1ec43f68b11092a25fc4bd843b116e240440b874912c60f5c12782b914df306c42bc29f1081000666683fb0bea0004020885712b620cc38c89fb0fda080c60f485787f617d442b8b7c80030fec2fa800112b61c643f689751066292c32089fa906720cc507495b943224b64178a0e8c8317d432088dd87f6125c0f887b08c8317d4320859f19b123662ab85550b7119062fa83fb0e321fb44bf897b120222dc526897311b2167c0fc8a73070a16d42db86c90c821fe4308892d15e612fc21d88170e921ed44ad834f06a610ac15e83b90776011c44788dc92b71b241de886b114e237402384ef16f60af414f8272925b0e1436481f914e60ef424a84b310d6306c45388dd008e13bc5bd82bd047a210413983bb119210a4375830b0f69237648888f509f6162c3dd87490eb6205c46dc489091626a2320c3850c82236c49687b50a5a1d245e18cd291b71904496852d0f3e212246cc5f507f61c643f6897f10b225ec480838517b61ec45888495087621ac40b89110e92162c3dd400187f617d4000892314ca293442c897d0fda1c4c38c8cd1040e050c15a84c5087610fc66548778f1628423d8c719070a29bc3f6446586ea0d441aa82b90d9e1ed2000c5f519320ef41fd87e912e625fc4be8a73149a216449c800103e62f6c09e814303a2074c08d81cb00761a3c345862f0c56119426183850b1a24544898a55120e0ee43fb82ed085511963f4897b120225d4575897f116e25cc5398cd10e3221dc3eb87d30faa1fdc2db82d1107e237c42688f509f6095436987b10eb60ae42328243084121de53988770fba10ac212889305a20ba41768465000e2372449c8df109a0b9c232487794e616dc36288770772295444788db11ea13ec64f874b04c2119421382b30e761ed243bca7316aa2322362c2d1107e213447a83b912b613ea000c5f507f61fa44bf8a4d0002081c3628373092a130a362c5f507f61fa4103897f10b2050c01d8bdb17ce25cc64c886b1836212c47a859f19b21b143fb89068d8b32642db8cd9120e13ec35b88c9023a0d2e1dc8a54800b13ec57040018bea0fec3f4897b12020ef46688719000a0dd436283fb0bea1fa438c873d06ea25fc4bd8901116e25d464c80010fae1f4c3ea85b719b21b24168883f11ea13ec3d0834b0f6a213436782eb053a21da39ec37512f624044bf88b7008e160c15e83530f710d2e2fa8c9919b220fc47a82d111be0fec3f4897f116e1c641ba85b70d922fdc2da897b120221644b98a7309f61e843dc87b50d0a1b3c3ad813d05721194061834b06a21082000c7190bea0fec3f4859f00011b163cf87b50e921d3c40b847f09122742000c37512fe25ec48088b712e632642db8cd900021b2436288c907722954447890911ea1e7c3dc87b50b061d2c27d46c586ea25ec48086c48d9300ec01182be80030dd44bd890112e600041dd88c90d8b1b1439b87330f691b161ba897b120220fc47a87a10f721ed42c186c509f500162fa8c99183600143ea87f719b2241a002c5f507f61fa44bf88591836224c04688e710d6236438c897b120225d457588b712e629cc64c86c9000a1cf43ee83b90b6a16dc5fb8cd9093221040118171120e00ec15f814306fa1a143ce84650f661cd4213473d8bea0fec3f489730e3225ec480859f112629cc64c8bf7119233640b889070e6e1cf439984290f6a0df42324005800a00046634cd98b6a15742db4cd7909224b432046158b4205bc3138cc10c29333666680e713cd33361fd85f5199a279c1fd85f5076610f45d54cd583e2125c2604cd386e6125425f4ccd93ce)) (q (ReplayFast.packedGroup 6 0x467989fb07f617d43f6897312fe22dc42c897514961ff452688a719a6335467a4cf792121ae452a4cf58c6e189431d87fd14e61fd40b8cab3109614b43998735112e33d406b80e514aa05c41dc842899eb29cc2fa83fb109614b444b88950b6e23241dc83bb14aa05c401d86c9084e12e40a148958fba168c44a4cf387f617d43f6897514be00043fa880119df110c4fd4ce18742069a612c5130a451ece4f887b3134d2f8e1478c2496fb338426e4abf95d6292c27b826717c51ece00087b3157e2822003c44907661fd44b9897f12ea29cc54b8a5f175e30ec1e18c591002035407182530ac2001c52a88bb121218442148425069a0bba4f9c9f316fa25fc676c5e90fd92df622483b3149a2a5c6698cd5114e30ec1e18c1b01aa038c5be4ceb98362df61298840957f0fec2fa87ed12fe2a5c5aa89d78892279a3e2c443089227723d9c0010f6628241fd87f50bea1fb44ba8a5f0f8a2afc4eb8802906b20d45074abf957e1ff45be88b88ed71dac673c54912a92df6068844d089610ec4dc89fd13b12bc65fc89d8957f0fec2fa87ed12ea297c3fa87ff13af18b44eb49fd865a06fa4ebcaf1141d1f161fd85f50fda1f144fd40c38776030a485c5a10b6522e61fd89be8f8b25d452f897f149a0fec3fa844319a62004401863b0ac218943e28cd51566229e1c1886f840613123e2c7490eaa1d443e289d9090e26e23e2ca15143227644dc828f07ae042c37386e10f8a1c7c5e0850c8f6700044eb87b314110cb603c83fd18fe0cb231fc90b0c7d1ece1fd87f50ff617d43f6897514be21bc49f880110061d7c31d87ad142a20e439f873d88fa11ec4d4400597b6050c01d800485630fec2fa87ed12ea297c3fa87ff0c4a1ecc67482b0865b315419684dc85db25d4525897f10b22df417681f30e7921be226844b087633b439f8abe8f6718dc3ae87fe863301041c3813f181233cc36483188f3f0e1c05187ba8e770fec2fa87ed12f624044b98a730f6a21bc675873b077210ae0e381c308551cfe1fe824307a20a4c147827f001e03e44d4473d92ea292c2dc8c9912fe22dc559883f06ea1cf447a8cf2863325fc45b897314e6295444788411172229c1398b7b06ea0e1c60d82ef03950bb664c8c9b19e10ac61fd85f50fda25fc42c814300762f6c4ba8a4b0562001641f88f500090ac61fd85f50fda25fc42c814300822eec5ed897b120225cc539831907721afc176873f0f3e072c43589110b161eec15982b10489072e0e881cb08550c661fd85f50fda25fc42c8143008200ec5dd8bdb12f624044ba8a4b12e629cc6738375197a27f40e881cb111e23d448884fb0b1616dc3d987dd06312afe6778abf142933ce36484fa957f113421d83fb0bea1fb44ba8a5f0fea1d5c3ff862d0c4a18dc55f8c9f87f617d43f6897515d6331c4bf885912fa25cc4378375070e32ec0e281c3125204fc01d82b30da6327c36b87db0fb221cc3624cf197b6050c2dc803b09f533be50a8ce987f617d43f6897514be1fd43ab87ff0c5a189431b83fb0bea1fb44ba8aeb198e33a406b80e50b621b4435b8a4699d30fec2fa87ed12ea2bac6748cc78d72331a676c7ad0ff620e2437c3fb0bea1fb44bd890112fe21644ba87bb0f6a028c67581c5038624a409f858b0076245452a83bb0b4621ba675c20d1976227c3cf890699d30fec2fa87ed12f624044ba8aeb12fe21644b98bdb1776050c01d804119ce0dd415986d3193e1b5c3ec8ab313fa1b12673c7bb0f6a162c48a891312222954483811b0f3e21aa4ebc7ad0ff6275a536c0d114d9000600089ca99cb296425f4ce383f2301a670ca7f18fd337e1fe8ca389ce328c2704bc580762f1266ec2031095336e28686e6862b09441738317062a15940384cd78076099c15f4cb98faa1fdc3fc8cd905a131ee03e803698e32954604c2bf047a0af25a9c07f0af12afe06882428003000450d4a9b85421bc2501cc9f19721d6448340c3818610a241bc67d106d27f62fa80d702362eea4ebc4ad107127463da87bb06a61fbe604858a80030004504422f8fda2eb42ea85fb13fa2afc5014001934e000411787ee91b713a437347ef87f617d43f789ef102610ec62989ed0e261fb446d897f13b62a5c1328ba291b710ec1fd847f0912122c4f489cf13560de446d47ef87f617d438c87ed12fe25d454b8a4b15d6204c21d89d113b6039c3f78ba30fba093c132825d17a627b44e784e915361b9a4e8c43b0e320fec23f8489091627a466b89ab11b707e4588487786f60afa339c5510f0627da320c78f0aa108be11780e101ce279c46d8812845f1c2411746158f0a21da117c641102610ec11783fb0bea1fb44bf8a9716a908be409880f08fe1224245822f0e2618545a98713102610ec1fd85f503f219cc5ac48dd93ae1df44ea467386f231c44ea4615936a1df44d9422f901e1d24409848908fe0fec2fa87ed12e625fc4ba8a4d14962bac11789f70ce627443be89f504c22f8c3698c7b09ea13dc3ed87d30fb21adc30a86c502da0474437422f891210ec46d81f9045e131246dc48b137119062fa864101ce038406b80e513ce0fec38c87ed12fe22dc5268813087611fc244867311b6335c46e8cd31622080c09a8c1b057e094442046418bea0fec38c87ed12fe2a5c320881308762d564f389b187662d42320c3fb0e32) (ReplayFast.packedGroup 6 0x1a044014d17870608242624d158cea19c455948a5914a247a689c7d30da1344661c83c301c625ba687cc1b109621044b780d50789343621783c296ff1d5c1328b7e99d708841088c7f19d5342e3688d098fa61ffa034c0e700d226444c58a9716d62b72034c0e716ca200c5a887d500d1341e3a889088f8b13bc3e24d058e1e099415c4d038e9a340a4d0c37713422acc681c7f11001235e1e588d707890b5e2cf862d05ad24d649a88029a0307ec53e4cff817a0482612c703184933f63e986638cc61f9267dc02101e133e633a8b9499eb04241ea4cf389d21b42677c47b178533b622b84be99d730a426f4ce98b061a3a671c28116312ffe5ff86de90cb21ac43280709957167c2e6474b8e9632aa64fc4f312dd32163ec86ee98e319242e24bbd927a1ad43e3c9490ddd0d6e3e887c706b61eaa315c0df17bd187e30f862b17792ffe01a850c97f713ec42688fa97b7160c38d87b89557081c5554b7184420e942734b558b3e16d42e68a4b124d2bee3688afb0b651f1607387c4952707e42da8a9302792cc646488c696432a3c5d14adf820e03dc0074ab781fa04440074aa388fe2f0a544c81110261dec32d4a7f9512338a53ac5cf17fe04f24fec47f17f527ce3be881093af09dc00749af87ea0e145bd4997932e0f5a4cfc5f71801265e2e486dd102d184e3908b2080e71784600401b8c26065c0ca801b00e526360fa84c08e6f110c39b48ef8f762404477430186ba0c024b4c0e30ffa050c4458a3514960f1c0118bd2917709bc1e347fd802e00643fe430184960c021cac3a9072922a6140846f07a1228651a8a4b16e1227e0188112912f13a429c489584c633aa3e2c3ef04ca1f143ed87d90ffb2cc41e347c584ca32123d9cb2907891e7e08185c481bb00ec06e81428e7f037c22383c4800b1d4c002473d8b4a169c52341cb85ce072a39dc11f023a295a39bc43b08a6115c22c89db139e26ac1e8827b06660f4a364c3a10902138a2d7c3bb0eca293c4c6880088570e8423d84e687771d9460b431989de1c5418ac6d10fb216ca177c3f501c207e45ed42eb8bba2b7a158c48701f20f5a117c385154507162ee8b3683871cdc46441718f761ed42c48581156d000e3848002818717b43168b908117081c31686910b6615542c64007873e29fa002c6b7182d000e4f88001000600144cf89970e8a1f9c4bf8975152e297c61d8c590b5e25a2002c00300021fd43d983fb0116030c4f083b3089205c4503822f12e625fc4ba800714e62a5c52f8baf187620044e980df000a12044d7417187f633b422487f512ea001c52f874d1001030e00183fb0bea1fb44bf8a9716aa000400189d681170fec04589f313c1022e3e283fb0fea17d43f6897312fe25d45398a4d116e216454b8a4b14be26c41068803100227743128637114e334c66a81708007000c4d34087838a074c345400380062822002c7f50e6a1d5421189d3092629d2001c3fb00021ecc2fa87ed12ea0bac15880030116001404387f514be030a043c0e501ae0fec2fa87ed12ea297c10684ad149625fc42c88b7118225cc53987f50ffa18b43128637010e1d541fd8909038601041bd8c708387228418a400587f617d43f6897514be1fd400280c3900610ec225873a800b022c1fd85f50fda25d452f820d056212b43fa87fd0c5a189431b80870eaa17d41fd87ed12ea292c4bf8859116e25cc5398909000a070c050804118120afc09f830b04be030c52a42ed8776168c43c408b87f617d43f6897514be0834045427386a60d2415c420d8fea1134545408b85621d94043c73d0e75000e001875f01c21d5c39e873e80071d743af87570e9a12b41fd85f50fda25d452f8a4b12fe216445b897314e60ef43fa808710060bb42da85b9089a1f742d085a3107e000c47a8318800717d42dc83fb120e152441f889f117623d4678820d01161e7c21584fb00060bba043c5f507f61fb44ba8a4b0eba1d7c3ab874d095a25fc42c88b712e629cc1de87f50ffa18ec31686250a9221240e188bb1152225c044808700820e1c60482bf05de09cc44a86c90b6d070e2fa8907000a27f444f85b7041a1f740e381c3084927f62fa8907113e0fec00289fd007608340e2813e93fb241c41f8005113e23d4106879f09f50ac61fd85f50fda25d452f87f5100210ec22582b10e7524a635b86d08f3f0fec49481c517b51cee1fe84e713b20e8450c42b187f617d43f6897514be1fd43ff86370c4a2004226844b087612b4575873b0562035c072873f198e291a158c3fb0bea1fb44bd890112ea297c3fa87ff0c6e18943168801089a25cc49282b1120e1e7c44f820d039207145ba49b38fb21bca39dc3fb0bea1fb44ba8a5f0fea2004226844b087612b464f873b0e7f03444d9873f13a926ce4fe873f13651cee1fd85f50fda25ec480897514be1fd43ff86370c4a18b4400844d087612b4158879f0e760dac1fe84e6993f0fec2fa87ed12ea297c3fa87ff0c6e18943168801089a2bac67486b7193e16c436842eb87f617d43f6897514be00043fa8cf319de200a122c3b904aa1ae414e82eb0489228648488a101ae039452a83b905ce10a40e6842291430b442fa83fb000a07140e381c3027e109c212803b05ce0eec426431585a222844348909109e08341b6800501ae039418a8a54800b17d41fd800499e7)))) (q (q (q (ReplayFast.packedGroup 6 0x21c26c8c9fb12a325444f3422584fa089419f49519b2223ac5758951142924ee17a8475086210dc0ef8e3516960e4449d4e3785ea11d421b4e3580f232d2719cb4b08ea197c6fc88169c631dec2a8493b867a1e1c49d4abd84f6360a37ccabd138a1be44e34e2f94a20f2a716c7570dad38ae4088573102504ee022813a9c5306e40de80a70105389e51a8a5f16ca0f12712c0e912dd388e2468cc8969711d40be8b4a9c4335ec1e34e1f81ce16d25bdc0e5157d2da606b8b68916b1c645d688b516f52ee65528bb89c3b127c21a4e1b8cb2204a70cc28f1b05385e527887086170ecc22e897312fe25d45398a9714be10a41e1830b1001198e31685ed0cc5385627785f11af92c16582897e9c2705f40dd4e1180fa0d02707c205008205024aec08d12b9383624f82fb08610c563b284ef062936165258a5f1b09382e5258c329c131dc43704e0785e60cda702c17d0865380e3a1843084e309941384d1188a63442700c7631bff18c44034dfd903e1f9a6dcc1011b712fa6131825314a9227635a8d39182d082e44e820a916722cc5f44a618e2a29826e8c475086536060be81bc997f19244074a93881e01640af49a190462682045c5ef011529fe0708a9292c30c244b0471b84c21c6a3c8c5090f211ec641487b08e7f0fcc39f479987d632fa3c9c7930a9a1e624d0c3891341022e412808a92c3062c53f432d88f60cb2232c70f08c91c6e38d89608f2300bc3c84ceb890233aa3fec0ed0ff9261e203898683bb0a2c0ee42d78bae0b5a5bfc4031ba125463828b7e8f630fdc3d840c3903a030a34cc46b12a102b640e8698804b02b40124d4587de36021dfc403077d21d622688749a53209469443b98f0e35120e5c3b903951cfe1d9873e914f0fd44534c378dfa30da6dfc7231b7d001e24080069bf7176c5ba4b43811e2d0a6fcc77b0c81237641989fa8c2b185446e412381ee048a040c571010137de23a81bf037201f40bc800e9beb12fc26284951be708244254df18876114c2278ccb14352f7630e8bdd0dbd092e12582ac952718ec5494def85e610c26f6c6170cf537ae22789d8914b1ad42cf85130bb213bc37988a50b6d37a62ec85130b3e1ad437e84ef0daa24f44a28925120629942e885210b6e046401c80d102c9379e082828707a9379617b8436804b009411a4de38ef620426f0c5830e06147a6efc513140115962b2819696172c2c4024ddd89e609bc36a4dbb8bde2094316845300d108be1fa822e864b1ad437e86d280ef01dc004803500520c9418f8329086602e42bc81a103092df62408b7c990b24944a48c850ba12e6e23684331736205a0eec7230a0a07746dd86e89bb70e946d04dd98f160d026ebc5010e461b7a6eac10d1ba703ec0074dd1830e2dc463f4dcf8eee20421dfc3bf05520e4c6e7802905b5373e0488063077d061e0c384de9b9b161410486909b9711d40bc81bc98571bf435a8c2a9b9335fc68d4afb89da13cc523490d8fa61f5457d47df8ba224343ef4dc78b3e18ec0708c2e9b8b12244084c13921a25124a0c75b04d6304c6d54315900a262c5b58941062931b65258a5f18d9370e4818c249b83171c2e2856d0a1d26ce1cd805105060b8a440c9b30ba1077602b85050a75033606681dc89f716d42d9808701da036c27d8881024136fe02b8dbd85160b8a6ddc56b0b3936e623883d29b6f11cc2194db58ade14426d9c47d048536c626e8369022d36be2e280fd001d36b624e84de9b571ad437c86d2983b30744f34da9890e0f3a6d3c7410f55369635a86f90de1368e02f82e29b43017417141dd83ba04aa6cfc1030c06170a01ec0e3007a050a6cec06502cd366e0b1802702cd36664678a4314ca262c3494d978c7607123e2c5f30e2a1f1253cc35914f1365622f845113f1364e1f584c097cb28545008a0917ca279a6c8c4531b1f0e141f484be90fb075c43e4d8d808e17e40a14d8b93e211344dc436386be0d8c1264d8984fe0f426c3c40b15ad361661e87fe9b07121c5404d8184ca0edc06a83c69aff1fc43a888009afb16dc3ec86d09af71f6c6b387ea99ef1adc67b4acf824a2b3a6bcc26b0eb621c26bbc635103a117c1f980df0bf6243a6bac6fb0fcd34763148d1c9a0f117c1e583c301b203a43eb83b516ca295440086290c7a341a6b9c26b0eca2e7c3eb88009ae30ae445a87ea9adf157c47ac88f11ea13e26b6c0eb137d35ae45a82be9ad32d941e14d6794721b4a6b2c61d137d358e22883ed105617b431782329ac323b455287e89abf02745ca4d5d880e049c0b34d5b82d207640b24aff8b8a170406884e915fe0f2a6acc3470d221a2c05281d510950d261a483450de12e9e3ed871304ca2e9c3f34d57905e2c726aac25b04de25bc4208d5381b20f126a8c3c30fb61b526a6c2651a99353e12d8a549a9b09ac1c54d4b89de2b826a4c6610f06205a08bc221022d351e1d3840905b535161ce8bc09a870a243094d4181a216e21b0c3610f5534fe14483d09a7b006427e4d3b8e121f9a69cca390fd534de11e83c29a6b1fc43aa88009a67081c41284c49a63144c2e94d2f925e19da696c6210c62241a695c4e90b8134a610385ef0c5a1a2a693c75104aa291a692c0d10285348e06b80e51081348608185c298a31b44628851e9a3f188468ec7f31005346e40188010ac2346631089088d03) (ReplayFast.packedGroup 6 0xde45d78ee904ba3b8c15c81f504120a845ca4eef8cbe3bb62468b928df3113c37c4c8f82f2323c04a4eeb8efa1c7c3704ee9889e0de425f4ee78e261f92772c43b09122764771c3f71dc30de42624edf88760f3a763cec707a93b261fb85d50c0e2804607871d07aa121c1278ec913b13b7622187f501853b6e6078db9090e27c457989d8966f18bc0758b369db312345584ed787e21fa44bf8a970fba169c5d583c304c6094c0784ed583da07f44254ed397d23892768c3b701b22eaa767c47719913b3667f8121018a2eaa712ce2507853b2e1bc899e9d930de46b84b939726204a654ca590fd92e4e40b878510751ae61f683f71379187e2778aeb1496099436a8be117261adc35c861e97c313bc5758a4b19522f82763c08f03b6057c014806496bf04945af4a8f951e0f2a762c45107953b0e12782bf06f22764760c27b051a003a75fc52116e6012275ec0330dc93aee2418ad280f7198403d81be941b207c4158a0c9d7319842a84eb78ef21b9a75ac2d519691d863b08eb380de0c72758c50b05221b9a757c227042a0252756c49309813aae07f8c7a964b0a145924ea988ee2042753c3831be90b561d1821b05a92cae1538b2a80eb0a2c03a8036809f013c0b44ea380b63a8a752c05b01293a8e10d81689ceb204c7158811137239d44ec4ea1887627ec228844f087a26e44ec89f10206197c4488cb49d3f1cbc5594e9d83aa2e5274dc48516fd3a663bb86e69d2f157428f4e9585520252749ce8d0dc93a460dc81bd03b2029c11b4e8f88f210ca746c5070aa13a2e737800e9d0b0e147424e8992ea1fb2743c5030b8519ce4fb87730ce53a1638c8b109d07283c32c89b897df20b45f74e8183a2050273fc3471a1d39f641284c09cf30e0473c4e7b86d615ec3e84e79840e20b42624c79891a2b4a639cc7918e626ea73bcd590981294e52983c29ceb19347184e7393b2365622e8a1a96c706d40df8619031126de03f833716c600c40df49ad9b2a26dc22989ac90db21b450d4be781ce0fac5f34e7188f22ac2737c5c100661712736c0d5109939ae30e88169cd31c3c3694e678d16155c3474e6589de2f4a731c43d0981398623b88169c83122c7204e5f8a26378272ec4e90a7528762278a1c9cb7082472cc389098907fe2c481fe9caf0354071884c834f0e640d340698c5a01a272ac5130b9937fe3ae8dfe9ca71d744034e518fe62aca727c4871c8139363ae863d100d392e3af8800845f11641174e4988162ae2723c0cd07c93916202821d09b9390e1328e209c4b38941e54e41820238d271fcbe9121138f620083d49c7709741e54e3588020f4a4b1c45112c5385e0528ab29c2311cc1e94db1809636461ed884a9a8f038c0a18017079533961478c68992f0de46994c35850638425b8c10f1b652d2e1e5861d0876205258bc3450575227e23f8bc3113e090a56dc1011b6528461bf8ab293f31bec58b8870938b0fe40fc85e916b125ae1fc84be92a31c841448d469073385c46646f986f2097418b46998cc20cbe3268550830f11ac5b88afd030d045623a82f51c6a28444b58153022a124c422422583a204f20a9c3910f0e0cf208ac4751c6a0bd44b589f91422153419787fb138a2d2c11286f90f4e04540a9827b066e0cfc1b589cb0e9215cc2b5883913f60cd450c8a1514120fdc6fe8adb12ea07a40df8c3501a2040464b8a0f0c5a36120a9c9cb02a6254450c4115893a04520a9cce513ed045617a84751c6a259419b827b048e284419e856b16c62714005800d1b620da434c8117017206fc0a98114942311d45a582f51c6a1544422843702ea284419e874707220d643d44a1188ea38d417a843702ea27e44e582f5142209ec126847507be2112508ca1108ea2d2c4228493065e0bd471a82251c7633966728d909c7711d424e8844942328445a585510eea11d4422849d13ed28465a585510eea286423a8e3505ea10dc0ba89f91422272a4a8c82312a128462568b4b0aa21dd43a484751c6a0bd421b817513f2211419787fb044a284417a827b1c670f7c1264c358cf61aba508cc35142137e60688d849867039c31685ef0ffe26444c58a9716d630ca672c82313f524ee06d8840911f223c42d432f865e24ec50c432f88ea2d2c17a8e351bf211d45a582f519ca0cbc3d68a1b08620d6471985510f521d1a71bc0ed01b60cae1958cfe9c67198440b4ce588ea2d2c17a8e3519ca0cfa6fcc33d19cb37e450d4a7992fe2a5c7104a318032146c47a49c588ea271442249f9932628c24e4ca391601271671989c51276127441c49c59c6a11d471b81df138a29e451849c5957a38d423a8ab112762d2c17a82250df22714127833706d625944fc8493186a26f44e489c11036114c1f684bf14b237f261ac49313ce0fc41328a131c7a27d24fcc9c7186a27924e2cabd1c6a11d4558893b16960bd411284931c761d2419e836b12ca27144e38a1713ca27dc1f48453103e339469d49c588ea2d2c17a8e35044a2af43a4833d12ca124c4fc89e3142627144fa83e91c7b114c40d8d3b14b2363a4fcc47516960bd471a82251c6e24ec3a4833d03be0d6404a80b712ca1be43ab89c913f20fdc4148d3b0d6a25d457586d509d21ea43a385510af319742bc4e3b88ea2ac424e8a1189261be44e58a1b066a36444f289f714220fa46fe8e399472)) (q (ReplayFast.packedGroup 6 0x592295c2a70a55234e02f8725072a234c7794ef780be3bd628087230a793bce599800e9dd30494079816494a71f5c3e98a529dcb175c5564ed387d2113c12e8ee915a20f2a756c3f7070608245ac4d0582ea34126a9ced3076e354a73bc6b50dfe0eea731c5010e3e14da6f5c44f1c7534f623983d0984b197c246881695831c7c5604857840211547714737814a1a3a2adc503006d0d6642b8882835f113c770416b89d23782061c75b13b101d606189fb141e101c2ea882b00ea279c612860300be28242cf816b01a203d40808105145a26e4007862f054e06ba0b5c0c300ea279c203816b024a31aa0b5c0c300ea279c20389fb141e20ac61286031412017c28a85d502be07a41ac89b90c5e0f4c1ea843b049e0a041448a2d13b2285406786fb02d6075c3f2823512fe25d44be809711362bac49c819710e21a44512855b0eb61d4c618435993f620ac20385d51c8236e450d89f106b218b439b87f50dee2c4e5898802984b283c2ea8a010c0e1c1c289810907aa093c140828913b2285435a87e512e625d4492894915d623e461586ef0daa21c41a984ed0eb61d4c0b8c90712ae1e8a03ac9fb141e20ac06184070baa0fb43f4897f149a01d45048603140205c41958103020e03dc4dc800f040211447568af682e3175441583ed0fd225cc4928a090c06280428988f90e0e25ec480897d120625242038119024a049c0a785d30ba2321433a87dd0fb21bcc14d8171049e37ac608800f089e14ac4ec41719402144c38382d905be0dac1ca8a190e4e160c0b88de10f3a1b04612855f193634f26f5c3ed049e0a0c6f58c10865720ac1f687e912e6249428988f90e0e25f4481897f152e29344a48407025a398c4dc820108a23b44260849307ca0a6c37987db0fb21af41e285cd0ba203a433a832a9cc7144c504812d0316077473b803913e214842918b8118ba1554011891d187f169c05e85d0923b3104078823d0de501d64fd8a0f105617541f687e912ea2bac525897f152e293406184070b52167c6b18607137201d4068814901fe03cc62e85b5187e003c4f8861d14360a9c57b8b3d095211e404a8813123a20ea03ac05f13f6101c0ee8125024e0f8c03a800f0a56276476d8b3316560e547314edb8e4a1c8c731ca19132735e450a452b84ea264c16c407580ea285429582e105be0e541418c7b943235e44ec452b8e4a14ac50c8d7913b20a0c63d41dd880e37cc0af81e91d2a083c59e868113e2124c73140758a0a01d40ee83951b7d3a566f98e949d97210445582a2835f16d416f8a4b035d3b261ea8eb981ea04140074359880e04046f9815f041e1a041ef83589d4f0a6c1f24e95841e025273bc407020637cc59e8b5f1cee12a404a4e8f84d2295273bc4071be62bdc340820f02be014c0074e3f8a2614826f9c0590436057a6d8cdfb15bb31dc3f44a0d87da358425f46819d2a0f921acc4ab06b20b82061c9cb13f6283c06184010baa20ac1fb87090fda25fc4ba897d149a297c4818939141a2824301810907a6280421d851302762b7450d86811372080443a899f14fa130437ac37319f11a063018a010a2604241e9843b0e12283c41585d507ee1fb44ba8a5f12fe29340968edb1b723b2424389f1054227643fa84970dea1a047714add88760fdc720848913723b2c4ec4a0d93961c244fd8a0f105617541fb87ed12fa24e44ba8a5f149625fc52680c30b3e26b450d862d141a26e4100845910ea29f452e84c5068e0e0c67c4a0d9436272c3848a0f105617541fb87ed12ea297c2008db913e21cdc58649ad9056100472089b9040218bc2da80d11dca0f4a37ac97312fa249448185cd0ba604ec2d38db08d7309fc00743918f020e441a0424b946a292c56e415786ba092a061c9fb141e055c50680c313ce1ae42ea89ad0fd225fc4be8a4d152e24e44e58a1b13721c24100863518023b447698e768187279c4e58157141a1ae42ea87e912fa240c4bf8a4d12e62524492818b025a030c4368a090e123b5c3018a010a2617342e8813b0cea3b34443852d06e60a8425f83550de9030e2ea87e912ea297c4368a1b018618b471387090fae1fc43f9815b100e036c608855f1c7d055e0ab89fa9b6314b4698c8870241341610781b485ab205c409877d1075055e507815702321ae42ea882b05aa279c4e589b90e1211446b18ed10fd23004504897312fe0e0c1b98603124a2a5c5008ed30a26212c33a85d285ab20ac0ab814d0292049c09286b90baa279c4e587e912fe25d45268a97116e2bac77889d9091a34c42ea8cb5022a37dc682865f09260b543034d3193e22d8c3e0807d00f2093c007809505560bc41264d05822a37dc505869882af055c5074c798136082a0abc6b90baa20ac4f389cb0fd225cc4bf8925149a2a5c0ab89b9040211446b18ed11da62d642608a0907060dcc301884b140219d40e88d3082af1ae44f389cb105617543f4897f149a2a5c45b8ef113b23bbc3038a0918f2124c0ab89f1087a31743e08497092a036c5f48ea71095055e24684a7196a3a3c5058981043601e40be81571d7206fa63cc82b0fd225fc5268a97116e3bc44ec897515d61c2416a8cb513e210f462e87c119a6297406d8be903ea37ca16ac515025a025c16a883b143231e41c287b1142a07d41328c671a0a2c0400c82a11b613bc6384882b089e) (ReplayFast.packedGroup 6 0x3c1278b0289a7017c4eb89e7080e05940b48d5b024a08d405a853f0a723b6c28189d90a56003a195c9d713ce114410083ed105628042fb87070fca25cc4bf8513124a293426084930656101c06880f7020e2eac00787dd09a62bda195c9d713ce0fb4415845104021c1c2fb87e512fe2934260897d12722a5c4b98949124a144c768899f0b520cac08c85d10fba1f642e28bab07861bcc30e80e9047a29546ac435993f601d4012820f13ae279c1ac81030316275c4f383ed141e20ac20385a915f21614500805f1d463bd477481691ab6025450a81e911a60aa437d8b1114320dac1c082d913b209d4141800e8b0b0fb45c2897f152e25cc4a48925105604b43838513065604642e887dd0fb2169c5d583c30de6007c11e80f0841f00944fd89cb041e100408483d30876283c57c858513721c241fb882b08761fb4600897506f2297c4ec848908de286c33fc87513e116161fb882b080239046dc8e4f143627c44ec8a990fea0de4756897f12ea2d645268a5f03ea334c69a880309f734b460d420f841e279a1accea110d9083e4fd8a0f1056272c1f48d3b12fe25f45268a9712722be4107803906b2280427d86ec86b327ec1f48a0f105634ec4be8939120625fc54b8a4d12e62494384851302761484291857d0b0a26e41008451098a13046a983731ab2212c33f83588b0b13a450789fb07d220ac69d8973124a23e44bf8a97116e293477889d912ea297c4a48709004a16a403a812d0316040c77785c3143621b430e8ed71c4e2d942e880bd004224741e1420f93f60fa4507882b1a7625f449c897f152e293410785150b0a1bb64dc820108a213142608e851aa63ab41b98d59122a212c31986751941161610784fb93f6283c1f4882b1a7625fc54b88b7149a3bc44ec897515d61c2401285a900ea04b40c58eef10da13ec50a8265160230441e583b5076e33ea27dc1030a02171a107c9fb07d2283c4158d3b12fa240c4bf8a97149a25cc4928709140217dc289813b041e26e41008451098a13046a98373109619d41acc1d10ba5083e4fd8a0f07d220ac69d897f152e22dc5268ef113b225cc49280250b5201d4096818b02063bbc4368ed70b9a174433a81191d9a0584443820f043614b41a18094804b009450442df9bd2285207fcc5d13e204546f589d881df1bb43dc402593f6283c03a882b06b2101c07f80ef137218bc16f805f004a28042f687070fca25cc4ba89251496167c28985b518c6034464e42df81fe279c1ac8075080e3bcc5168a0f01de26e431785ed13f620ac2cf84fb01a204142da800f14960a9c4ba8b5705bd13ee07f89e706b201d427d40ef93ce17b44fd882b025a062c7208a1b0c5a161402f8a010b3e1c1c28987e512e625d44928a4b0ba217342da85b303a602f40108cff01de21fc4414585820213ee2038ef318d507761c08b5881ff27ec507882b0bda0fb43f4897d120625d45258973124a358c4dc8359080e01d4096859f01fe00e402f8a010e0e144c2e68c630a4619d408c867f0b0a16d40688cff02c6221c74a83430a5903fe03a835913f6283c6b189b90b3e20ac2f683ed0fd225fc54b84071dd213ec30e862d1436077406880ff18ba003c4f8898908f2276416a844f142a145e13583ca83bb0fb43f4897515d625fc54b8a4d12e6249420381dd02d2356c08c81e90436174404a85130552280428b89d91db6113c170836b16b1145e1548cb5071a27c416c824f0f8113ee2cf85ed0fd225f449c8975149625cc492815b0b6a034427d435993f601d41ac86f513cd13ee274816502d204640f485d10d22145c27d46f5941e20ac2f689cb07ee1fa44be893912ea297c525897f149a1c2444a89b904022ab42cf89ad143621d422c8ead18161bd452e489593961c242008a0f105617b41fb87e912fa24e44ba8a5f12fe22dc5268973124a04047208a1b0c5a167c0ad84e9112a00e472789d906f233b422b82bd06a23b8c7568807100634d40fa87691ca122560b28169023207a42e886910a2613ee2bd8539140113ae669889486b327ec5078d63137220ac2f689cb07ee1fa44ba8a4b12fe22dc54b8a4d00ea04b477889d909d6167c1ac8a0100b632d44f8843d0f8231747568cd304a6099413180db199621042d984fb0cea306a44bc125001d13ee2cf897d127225d45258973124a2dd4343855509f513ae09689cb06b228042cf89fb105617b41fb87e912fe2a5c45b8a4d1de227646b189b912ea2bac2758897142a09945c08b0113e213a429e8eb50e51225e4ec897d127225d452586c11df2003c09280f302c207a466586910b6615ec44b4ccb93b218743168a1b091a332a275cd63137220ac2f683f70fd225fc54b8a4d12e6249411d81151df627c408c843d0f8231746fd8ead19a6098c06d867514ad0d662cf89fb105617b41fb87e912fe2a5c45b8a4d1de21c244be890312ea292c4b98949124a144c30f88f90b9a318c33a8efd09d613c41ac83b701b62eac2da843b10da18746654359988204841ac86f29dfb17b40ad867f0a3d3bee3848d63137220ac2f683f70fd225fc54b8a4d047604544f8843d0f8231747568cd304c6034406d8161108207a460d849714b93be62828eab85223aaa4ebc4071df23bcc4eb4ef980be014c08483d505123702451c8a312f5275e08483d51bce275a779c0f5024a))) (q (q (ReplayFast.packedGroup 6 0xb4e1fc82d3068e17d45ac4889914a35fc55986370ec6201a169c2d30bea307c0e881d5027a37ec4444c1f8bea0b4c209849b11ca14b45ac87e9013a307a424ca5f114a200c4038c6d0fe2157c42442d385a607440ea85f51b6137ee4928dfa93531c4c3f642d393520b4a621c6371ca526a62fa89a913960e0c5ac49a98bea1fa44ba8a5f135222963f988a4935326a452f85f5188631b4403855f1df9310e4d486371df926a652f80d11e8235fc4ed89a91886275277ec413120e238424d4e439dfe2e8a4edc28107fe0f3a4e7ccf70da926ae4f789ab13b6372c5d189cf049e09ac30989ec9b97196472142a5854a0932693c90b19ee1b5469386d081f303e46e58efd1e013b5e0de8efd0371390e4178b828c2b1d2430a87131c852ffe5ff86e0950f1df476b8721150d2cc61d98b3118753d5e7a98f5581da09a41e54f5394aa25bc12b8b9e9ea31c442f287e4921718944854ec581d63b127a7c7110be213bc3f3897514963d362db87dd17553d2e1328ba70da91f1e3e389729e930bb452a4f4789fe15427a2c76315653d0e1da88409e8311c423789a89e7f09945c04c1998320f2a621c28907fe310a3aac7690eaa0b4279ec4711501163e43589110b1d3ce622983eb1e713cee35d86ee9e73344479bcbe901aa235a79ac10d037d39be7378dae8b9b18342d285cc96a716443c38b529e67221c287856f06752c263918b089e630aac1f24e87820e3a1a797c82f18a53cae2858f2a9e5b0e0c7864f2b820e170a794c035001d3c9e12b8a469a63211c698404f820e013a792ce910cba192c4e44f23820a0a4c1ea49ff8e0e1bec4ff4f218ec61b4278fc4731b6e0ffc1e883d315ce00c4065800e9d8f338c1ff830107c922ce13088b29d5b1d2440b4b4f8fb61b42212cb4f084928461b78a109bd311746f440778a9601da49dc0ed1275067e1f5819e97c317ac5f0430b8fea0c2a6b9c45d1ae53a161fb8e84974f0fc45d346a187e61a8259bc5d7166d284622b8a1080ef023c03b461f8e2a187a0f0c1e11d8d2b462278ad0913b20ac75646ff8dfe2272688c3eb1a21198e40e866290cb02644324c8f88ea323a742c8291d0922d61fd88b49bef04546fb4003855e000a780c4751e012dd61f48b749817209460541af87d206ba72dc82d1cb53bee23a8efa9aab12346aa4da988f236a26dcc4771b712d7e07d8b5e9de7100477949c988ea27226f3c40d1bcd3c763268e229b770fac6dd4a93844e2a4a443c571110d3c6e02c82d89e33036c78bc3b707893c5638c82bc9e271ed43dc85590b153c4623984011c6a10c456b8d3d020a28aa787c3891e1b07f4262419f83f2067a72cc0e70bea1fa44ba8a4b12fe2a5c5268bab17461f7472c80230b6d3c2e0fc80e1027939661da8e589987330c6608ab29e13080c5ac4ec1881a3b0245ec7d511793c1e2fa87e89e0b18dc3b187fe9e071e147544e5992de343c4d78e5899bb196459f4af5851a31a2545c1f901c22bd454549af83e23372459c8b3135d04e609c813511b21fba780c1791df606e277fc02312dd0ec617983b08fdf010402387ee9dfb01e45964efb8c8e195c4e44af595ea04f2666ca5f1a06333277cc031001d3bc63e787d10ee61eaa6d0c725072a368415482da825304a40b980ce9b431c941ca8da101293bbe32a880e9db701640b44ed78e421df436f4ecd84c20c5a550c4731a7a2b5c5504ec1850233ea545c45915153ad62f887e48bb3167c2ec8e54914b189440146fd8dfa2292755c6b50dfe305a751c59f0bb616d24ddca2d1d8226ea750c27f0dc13a460bc8e91019d0396237828f07a100ee072803a87230a441c84e9588e20f3a735c0470e3a0afa28dc6610a3522f645e8c3c9ccb15cc1a04e5187fe0f4a432c01310c9338e1ff8ce29c270de4530491795ce0cca431c3510de1146e3c48816813f17bc2dc86910286027c46c851b0b1a01344318916942334d45084e0b84ca09743b54de994be34d466643a3996a0e8c4ce42dd80720b7201dc03b0285333651a8e27078a18946664af988f22be26f2c85f09f12b461f5837904ba12f45688c389187204c71588c29b731dec17b83389b53193470948c3992219921c5c8c3071535563308d3f8f1e205a65eca351c15223e00b80e704ca010402382531979046e026811b111d34b63ee83b5076e3994420885d009933fe4b783c28e6f157439b4cfb820236a2665c38319951a7e127869e99cf014c2858eaa99970dcc5594cad9b12003c0828293079d327607a83d4950f2a1c2864aef9836212c6aa8e248e1b1c343ad858315dd31ae2068d3e96eb113c53d443788622dd421b4c0b8402116426048d38ab2234a5c1c48d17052dd60ef818496af0414656461f8bd6187a57cc813155b38ac408864d14bb1dcc2a849c982f237942a849ad88f23324326866100fa0a4446885508a07159c01a853c84cf099c28148939126012a48ec28d07ad234e673876c833f11440cf48959d1a1722443c02f0a1d220e1bc8cec90ff13d40ad87378ac21b5a37ac0a304151bb63c58ea88b0b028439b450389ee1b52269ce6b0d150d662448bf886572f4427789c8841f13bc58040759b8200d42e3402593f601d4012820f13ae279c1ac89b908a2283c10083ed1056101c195805f15f22e145ac897f12ea0dac54b8aeb09a6034407b81070796) (ReplayFast.packedGroup 6 0x56e6b08af281af0e1438c8ca9097d033626084bf03e2310c45289a0803b293452f84bf0a3222945084013802612cc25884af096a10ec2ee859f003a286c24988490fd225fc4ba897b10b222dc5258901019a035c22080e108a211547858bf713e20bf40a18ae119b2279c4ec811912b61d243c5877b08622854763870b13961eec23287ee81af004c257843b003a286c24989b901ae279c073844f087a0bf44ec89f10ef61e3c35f40d79372177400984af096a1fa44bf885912e612cc258843b0b3e007450d858b139600ec0cc89f1083210fc20a88c913b2035c3c586b51429035e4dc8d550bba1fa44be893912e6167c17e8817183a034406b861d0c9a1a44345835902b615442aa8671142a13bc39786c4833326e42c589cb092638140cc87491c06154428d878f142a1bfc4ec4199892626e4702858b1396205c60e866103461542066c0130876007450d84930b52230c48b881313e2038407389b913ce196418d40898916162a009c01d14360fe400989e7011207e453f8829143203343a487850efa276450a826b10722e8a066c01313ce02240fc8a7f07f2206407385dd0b3e007450d880f0c3a35b470f80af0dee248c1d98a9713e22e8c754824f13b21b845e5408987f2167c2ee801313ce039c176801d143626e406687490112245c23c848d13e2276424a87990766233c4668a3517562edc53288bf12ea12ec4bb813d17a633643f58969023a147417340cd8026279c1fc801d14360bec40c882b1d06203a009c3f90bba007450d80cd03f203844328473091227c44ec81dd1432004c30e862f141e256c629880f142a1d2404c86ff139502662ee86fb0d6a1fac622897f12ea280442c8a4b0b261c940a182eb00723972009c49507f2167c2ee80e105da07e40e289191246216444d8f0b02862fec0cc841f02de1074009809900de0d2c4644865819a03840fc83f90bba167c00e8a1b05fa245c40c87e910ca25d44e58a4b19c62fdc4ec81dd12b5245e00e8a1b07f20bf44098e2b0c3a07145258975170a2b1c5078a190827191452e42fd8bba204440b88190c3a296a066c3f90bba007450d84930b5204b44dc848b05fa20643f4897f1182104c40480cd0b16272c00081e910c9162e72883ff122d03363a4848b1b6e10c47018e05019a0b942a88ec70a361e3c3c189cb142a276450c83851d99104e2ee83f913720bf440c87e912fa24e4424801d1436122c60e8817040e1874330864d16b2056c34586910aa20d1c33880a50aaa3a7a17ec01d1436122c1fc8e1b191238ac4088a0f0c9a2e142a8897f0ee61dec5268a191cf22762044c5f510321fa44bd890112ea292c4bf8a9701ce007450d8bab17aa3d347218a8314ea157448a89af12b612e404442fb81ce007450d85f50fd22eac5ea83b30c3a29d44f8881703f22d020d1c61d0926104c6db843111962d240d182fd05f60f5c0078095049e162c04b8a150e261fb44bf897d116e24e415c868b06a23a7260ec9b91d06122c40b4bfb83f203840ca4b539b962862541c5f515052d0623c89b89507081c4158a74918710ec21f84411ce921967428a190efa1e1450a89d90e2631320eec82903b9123e38887eb1472385218dcdb708e6230c0be8e2b1022380c2a842e7887a0ef42568309091e062c4328a8306360c74173826b17f52a0e04e837915052b761358a8b9af6304253fc5dd14eb039c1f587e917563584262897f07660d1c42c82251abe25da461c473118524762448ad29117122c70d486f9052080c1c48b588b4316842da48698e1e098415c401d895a1fec00e89e710da21a41d9865690d3124c00e89e7095a30744f887b79b76283c07387fb095a21b42fa881f121e195c3f4861d0c4a18dc31d83b5076e25fc4ba89b9152e292c5d18f4d004613a46668de9148e28644ec872f16a611d435fce050aa1195e07383eb0bea207c5d542ed83aa0bb2112c1c7044916de54b8f38896f2294523434b95661afc39d42ed838e074453a401d803a17d41fc881f13e2125424b87e913e21fd4221881f07f217d42d4812d12e625fc4ba84b7149a216452f820d114a200c40089b90c3a18dc2db89d9090e167c17681e90006272c1ff828107a10bb64ec84c50cae272c1c1803b1996212c39988c905da0d2a32bc2af07fe0a041c583cf013a34922dbc81f07f234d4508886f156512de40f83f912fe25d45268a5f114a340c6218ab3134221ba1fac3f5192d0b4e56e8caa803b207c00e40718216247200ec01d08ae116421d849313b226e442288cb001e042c57a401d89260b4c0f481f9040e00747a080710861007616984b70972080c0f881f90826124c5ca834d003a11c44dc401d8bea1fa44ba8a5f0a3234d44528a4b12fe23042cf8207040607c40fc84311372241c16888cb125e21a433b801d1b621d243b2812f142a16dc2c584e914561b9a2c5c10b05260f5a28cc637111501c650789d91372211417b8e0511961544007865700fe2d0200ec31b062e007403842d387f20b4a044c08906aa1edc3da85190b15296e0e28a4b14b5222e3b4880685a717d444585f516b20b4c1bf85f508262e54424c1d103aa36c2169c41305a617d41fc884911170d1c5ac48498bea0fe453f81d10c76126c44588e5098a21244754a7f95161f5453f488b8c76038424d88e51092222c0a1809d0a59)) (q (ReplayFast.packedGroup 6 0x18fa08dc3c501aa3d4a00ec765002709ac192400187f2007421d8013095a04b400089e710da039c228844f087a26e44ec89f1022a17d408d82af082204e4783897f149a2a5c42c8cb5094e01e40d1867d040e2aac5f387b112ee0dac08c8a190c2a0acc4c083a30d4228cc30e8ed705aa00c414b41a380260074256800113ce21b422889b9089e276409c811b1e0e25fc5268cc512f6240445b8a9712ea17d40738a0f1d06372c6f88a1904ca1f143858b7b0f620e141e3896f122a26bc1398f12827320ac4148b53141d046e00e800113ce10f44f8844f13b211444dc84ad10da10ec4e58cb50272081c00e843b095a00044f3886d08a2113c4ec843d13e2272c4dc8cb5027217d45a3897f10b22f9c4ba8aeb14962a5c526882b0736025c0738013098625dc0d1899d0e921e2c3c28a1514321c2c6be848f06ee388415a84f70235068e4e580e7049e0a141e38a150fba34b400c8bd282730e6c4dc8079022a283c7418223037636a40bc800f050630d4468864081f309bc6a7408b822a3c744d689c9001d000600e8013011627c42218a1b118620640008a0f040e3c1c4bf8a4d098617d40008a0f040e007404589f10886286c4618819095a10fc4ec843b1726187422089b90112272c783897d12721a2c4ba8a4b15d6355432685510e5e0e0c1b980f901a20d641eb8a15049e1c4c2d685b309ea345207cc01d011627c42218a1b088226e404489cb06e60e0c0008a0f11862064256843f13b210ec5c9861d040e17d4783897d12721a444ba8a4b12fe21646aa864d0aa2236417540018bea007404589f10886286c4618819088226e400985a9025a19f432c895b0112272c00081e90f61022e00e843b0026022c4dc81f908b2038422a8a1b13b203e450785ef19c6272c3d88a190f0a0bf207cc01d011626e422c8a1b08aa27640fc843b00262d9c50c85f50f62338c4e5408b803a10ec256812d0116286c09c89d9022a35540388333001e03e4748864d139104e60458a1b0112272c00983790272283c415831b155504e60458a1b0112272c1bc85f50316007421d80130cfa222c60e881912b61d243d8871903e21fb44bf897512f622dc52589010f761ed40d183d7049e04e415f41a38116286c44588190112272c33e895b0e320de40c58c1d0e9217d43f6897b12021eec4bf88b712ea292c00987b1040607c400e843b01a20ccc46c81a3142a0bb46c441a386f2068c4e8886885db286c32c8a150a3632342a883d91c0904e61398138811717d400e843b0026207c22b89d9022a0bb4507833319ca28544ed89cb0e261fb44bf897512fa293449c8aab198a34a41b9808b0ea21d8c68a408b94be2bac52580130bea081c3d887130c5a207c6c287ff198e0c643ea8d231226022a176c11501f201c4007411b84b6046a175c01d08761cbc3bd8cc309a50ad664c886b1836216c5018d4b002e0132053c1bd014e06e20e2cd090da503363ff87d31cd101460288283006d00761fc801c813317d438884ef0fd622844ba401d8bea004c00e8a1b0132279c07384af141e033440c88291432104c0e289b903f20bac4e58ad113b211dc3c289f1101e1e641d9861d14862a545ea88ed0fd60ad425e42eb819a20a450c88190132279c2578a0f01ce007450d85f505da28541758a010b261c946ab89d904d62e8c51a897508390bb61de80e70b52184c543824f164212ca0e2c0cd1052286440c809913ce12bc50780e7003a286c2fa818b0cb233746e58c5313e227641768a150766233c54b826b0b3e29946088bd305f61b0c43d40cd8132279c2578a0f01ce007450d85f50026067c5d58a0d069626e41d981f113e233740e2895a8133007450d85f5002602644e580cd103220ac4148a0f1432222c20989b9091207e407089d906f212f447588ed1496223455282ef140212cc50a87130fd512ce797877d0e3e2f72066c0991396007450d85f50026035c257834b141e256c0fc888b1371026600e8a1b0bea004c0668819105620a45078a191a86222c50a89b903f2038425985930e4a02641b584bd11da2a9420e4099941e350c50a888b0fa21d244dc80e10132283a209c3bd1022104c40944b385d6280220ec6fb0fd50bae38887eb12ea292c57582ea819b007450d8089137207e41a5401d8bea004c40f80cd1396107450a801d13ce28343f4834b06e625fc2db89ae883b207c2fa80130e261fb44bf8975149a297c26084bf114e07c41b98888803b107400985f5103e03344e580d714321c7c00e84b194d62762158c2b1001d107600985f5103e03344e580d7143210744dc85a914022dbc4bf8975149a297c26084bf114e220c0f8836b06e62764444848700e228543c0828f1782336a066c41d1372207c2fa8013055e12c44f38657141a1fa41a5801d0fae0ecc1b5897f12ea03340f8820313b227c454b8a5f07161edc5d18801068612a41278749133a0252258c41d1372162c24389d9003b207c2fa80130fd20d2c4bf897503e20072257c20710560d2a232c0e11b2d107e2cb8bc6883b07e440f834a883309ac60843bd8f063bba1a5c01309820c6e52c8f0685f71fdc3fc88bc85db0ef45d1879913de26ac6298c7285d71c442778e15163e16e2173c7f516610336009897f12ea293452f80cc838b0ddc72c41a38eb622ca07cc1791df603e20ccc1d30ced) (q (ReplayFast.packedGroup 6 0x6861d9844507e61fa44bf8a970786095c5268bab19aa234424a836f12d501de23a85690ae601f40ba81a1185226dc1a08a3305e601dc04a45098a1215e2138cd7f01aa35cc5b28803100e0f0c45d87f304b609c2688c81f0fd1342640f8453175530f631d80eb08be29dc1e488cf148629944c58c2f987a201253bc7d70fba30ba528ca7714a235e22d0c6250b4133f66b8809d057533ce1478eb69177038c45d49d1990228dc4e849db990225fc4ed8a9704c60f0a4edc97514be25fc54b87f517f6200412989da988f1fd41d987111e9e17c46fe8a3f01da304412d89da94f71fa45d5897f12ea03b406d8a9714be3132429c76510a6311c53d4ce98c76176c1194ce5889e3b4476a8e8f1c492d4e3fa8b5299bb0d9c3d5424b88be18ec1254cdb81be1d443b1881f01aa0f1461c83b504de1b2c5238dfd0c52389c4ba4ccd8602391a616c40509ba0dac614812702be30b41f24cc58906260c2538eae885f29dc135875b085d330e2dd85bf02d132c61358e20931f127421840cd931e25140664caf94ca30f2655c4831bc532a66798ba497df13f40108023079113ee24b849509f6316225cc37709722fbc674862103aa2aca0a6ceaf029a056264bc6031ded31e62418cc898e70e145794c6d950631a60be8e2898bf03b47a68023079531367a9825e988b017c20782e2986b03e44844c2388da204a0cdc19b1091307e27384e1073e2bf260ec49d15a22e8260cc5fb07e6081c22781dc97f70ecc22483c2966311ac5fd8221022e2bf45984bfb89c2139c1d58afc89ef0fcc3888d7b09ed2f9e1d9826b09ed107e2cb80910e4a1f3c6d3841e97bb11ac24e8e4497a7014c6de42b5854e0ad25e5c11710920bcc0ce833c88530ecc21444eb9a2e13aa5e3c38b1e72212a5d9c3ed078a0ed41e5882b040e04f40a184c116b2074404e80171cfd2ec651b8b3897270a6c1264b6f8a960bbc0be802d1c512d9e349897496b71fcc31087fe96a7112c7254b418e261b1259ac6170cd52cc61cb84de9457119c1fe8b9704860a1c0658a2a82af3c446db84311e3e055c7234b2189ce13842528aec963f18ec7514acb81ea317a25dcacb1d4512d62fd84bb096a302a585c71309663a22579c20108a2131252cc5fb1532296418c4add80fa3cd2568c403054e391a563c475109206ea4edc97f152e30ec1d9897514be200c2b08973096e16ac4ed4a878a02197c6cf4a83991a142c5d285508d0b040c5d841a38fce25ec480897514be1d7c6818a3f100e1eec3f98685034529fe45b8a4d097e0ae415f81c706a231e2259ca5f15d609842594a7581f23442535c7810921296e5758a5f1765294e21d8e34942308140208691014a0afa506c65d09fe367a501c0f10a2630fa4edc7331191274638c881b07e2117412e89d081ab035478b44b79e3212da4e8c75f173e1f5c51f49c1822a31246fb433782f20cda4ddccfd0da5183e4bf8a9707e60ecc2248b510a3325d452f89730fea0ecc62c8d7f1002158431f86c70c1e232212fcd350a322294484425184a2097c52348bd8c6a208445e49af8a160a4c373497992f239da4d5c4e709be089c57e49819b3636724bcc765161525a61d98829087a0fb43d9495d9a0634747268ab313423c3249ac44f0a2d24663858adc922f0e0441487ed0d361eea489c9c1133627d42f488ef87f61bfa46cca390da1234600f83c11a1d230e12e82b88217042c461468992261634344479984ba1e62461cb2f1b12003a45ec75f08c2201a459c7f10ea21ffa349ca4b14be1a4a37ac7b50f761e8437a48a188da2042445cd35100e18c448448898f3a3cea441c70b104e1f9a43dc3b304d611141e1486995fa380a432c2f712ca0cf2424c475022e0bcc70e48398402115426247ef87fe2d6a3e2c5d512f2194473747b78df62cd21a5c81f07661fd476e8b81187621d4400826f04b603c4363834a80d317bc0344799808e30623c8c3f30eff209c5d546c58bf61faa361c5fd195d16de3ab881b0b6d195e385881b0fcd19066688ab08c271c2c1f987e68b6f1c2c1f985af94a628fa2d6ca370795162e2a5854f0f29156e46e881287771c541dd42fb81f60bea296c0fd18d1147631a881d162513de38884f587e617f460844d38bf60fcc61144c3905625f449c82070bf61a2c0ea852d11ca1a444ba8a5f0986110c24d44c3900e200c2ac87f1156512ee1fc84590bf612d469983470c6a081c41584bb12ea25f452f89391a3a201c4018d010d2215643f881d51c2d12ee1fc85fb153112d64768aa515310bf617e8bc289671d945d441d9903e220a0adc3f702b504ae0ec812a895f1fd42d7448f8252003a209c72105c510461148eaf00490ef628987070de50e8e0e38e8086b325743d1434b8182232219bc0a71659046e08d82691a2109ce2fd820708ae207c3f48b5912fe25d44be837f06de293454b885914be24e418c8d3504e6212c5ca811b01c630ea139c20703aa0894733868b04e6038c06a86211e4d0c6e3bf87d08633081c73e42fd955e26ea17dc4751e490bbe3258d8080af0a0c03e805685db11d403e80370f220bdc19b42eb8ef21b8211fc23f14a9015e02b855a85ab1c94142850119610ad613c82da8567160c1c08e790e0623ba14bc9090fe6346a08dc96f023509ce412820708ae2e7c68887d71212188449a41a38aae) (ReplayFast.packedGroup 6 0x117c67440af88be02ba48cc75b1231103e2078bc8842b101410a41ed888207b268cc4051b2d329632f8cc88c570fbc3154685843a1a121fac45707e91c36416870c8d4f1c9435342fd87fa0bf263bc40f1ce92f3e1138d2c9643100c5904b5587d23cfa208c0910821283e3908ca48cfb180c743402590620092303c67d0c0d08d633e82348cd319f433446658cfa1992304c67d0c1120ee33e883a8b3719f42cd459d8cfa1672333c67d0ccd1ac63588a0e8d571aac50746af8d5e283a356c6ad141d1aa63548a0e8d671acc50742298452283a116c22d141d084e1098a0e842f085c50742198432283a323c647141d19163228a0e8c87190c507422b8456283a352c6a5141d18163028a0e8d3b1a7450746958d2a283a34bc697141d1a8e3518a0e8b33166450745958b2a283a2c9c593141d19e633c8a0e8b231644507464f8c9e283a32ac655141d194e3298a0e843f087c50742238446283a32cc659141d18063008a0e8ca3194450745ff8bfe283a417c3f10e261f9c4ba8aeb04ca2d52012c82f00492d56409880f08761d245d386d2934303445aa4193832606441e2423988ba08e23c3c58518ee2f9a35fc8270bee320a353c3a70d4d172e2fe8bce8b0b179472a44fb9ab218c468c44b9904a081c2fd8d3b14b222743848b5916260d1c3f984c288a7114c41283eb0bf61fa44bf8a4d1cb61884318820712fa24e442c897514be2d6452c8bb3052e12e44d080e307b601341d142fb8f8230d472140a58d221a2c0528d1485db05f46e842b3984a355471842738afa18c434842379db2197c4ec8c53101e28643a4882d0565027650d886d17d100964fd80251d3a283c41582370bf61fa44bf8a4d152e216404e89b908a2037c5d9409d813a286c11b80011412197c1398eed13b109ce11b80011412197c507882b0bf6081c0128e9d0fd225fc5268c19089e068450c8d9313e2124c23c88171a921dcc35f4237804a269a04ec025134e27ec0008a09141e27ec0128e9d04e613ec1768a0f13f6081c0128e9d0bf620743f4897f10b225f449c8a4d152e114c5d980d101aa25d452f897316b229641a38e9113b22f1c04b8585013a02940a086910c3a1884318823713e21fd41d987c11c8630d439985cb119108de23a811505f637dc007823700fa05d40de44fb85da2864507881d0bf627ec10380251d3a1fa44be893908a629642498e91092e075413989f10d1e276423a811505f6282c2bd8e05001e154403e87870a110bb650789fb040e009474e85fb103a1fa44bf8859149a2a5c2298bb301a225d452f8b5906d629641a38e910ff61eb41c08d03070a396c27d89f113b2272c5ca811505f60e8c007803905060bb261acc350ed53a761f983ed13353a460128a0f1d0b26e46bb89a685f311a417c4e07849e1b9a6d1c47b04852bd60888af48f27394c56e821117961e4c2e44cff85ee263a5f4c7570e1e09942d748d791ae2fa40768cfe92cb11a410881171852381a18fc31f12c9276e22483b313b52d8e0928b6297933abc1548bc902b1311e1408cee965b2a5c39f42fd861211ec17e40a7814e2cb40dc4519988e1c443f3897f0a323a125dfc7251b450cee5df833a9d1f042473f4e8992fe183c742ca970f8104a6094809484e31c2c3ab800108a6184c2db8a3f12fe25d4137825b0fa62a5c5758a5f0da20354138855d11e93a0617b8779067d336e66d8a3e9cff0ffc1ea4e7d8e421b82617ca5f1496118431d8c2e9cf30ff41ea4d678fa6359c3f24de58e16206c3f38a3f12ea1f4c5758a5f0da21b4c4038e4d129e008c31d8de4976b1c8c5da4e75844e3b6a297c40102b22a4c7578c7f0a5e057a733c45d0eca09ac37d85ae9cbb09ac37d8a8a9cb30d543d14a7b88ba29ea353c40f0d4d394e4b28c29064605d45634e4b88be18ec4034981824e2602721c44914810c5631d83149c77122c55842159b2e08544824e2781c226fa710c4011e452b3656687ea980f11546034bf587f235845fa4c6d8c92152c6364d2b95161b5c2ea8d2a9c3f037c3d94d9d8806367270ecc8d1c37146c2a84e178e121faa70ac7a50129380e26e880d09c937ee75781669bd3100c15382d905b614d43934de3890620c45724dcb8766111c1e14dbd88f22a726ddc3ed0df62ca449a4db78d6a0fb43f3897312fe25245268a9703da2bbc24a8349097d07b624b81ed098119b6414866c969725fc54b8975169632f26d3cafd08653676236849d08622e845908dad06ae21f26cbcca309be128c7574d8598fe139228bc45b0a2d328e2028ca291870df446144cf881e133c5768d81824e0f926bec4dd086605d45764d7b889e2934262825d14fd357e227842e9aaf049c04a41fd889e0fb4561897f149a0e042628a1d038e25cc4a4870101d607f44b487b3172a1f6c6a7c7a110c526ae22383c8827f047409f4881924a252444042f9983e26ac10a8c28854b0be41524d2d874a31d2694c00d05ea045421b4c1588163052692cafd012a2d0c26e4793821a142c01a802b0f2630a41764c69992215425b6c81d0c5a17b45b640af81d618ec2ed859f015d2f9e2f28bce946717d43f5496b88b638ea0d0c3f3088a06841bf8f0891a320645584611888a2f9a27ac4450766097438e84f48af311e46344553974a3a642a9430b92ea297c22287f51002316418586110ea9)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x365e40f8a1b105620641f689b91d0611e409c881513b21d242278a8a9a932824676c651101d04de41483ed087a0e040d0813709891f1e3838be70a261f1a340c5930a7108fe21e86fb1b6d063600f84bf09820ddc0c68ed5047e1082286c8291bfa25fc52681a319d90d7e126835f0a9a143474c435f98060c0c16c809101260d7c0a3868099bf088c04a4cad87fa11f4085c10b1b65324e2458810990f0ff42338cdf1b5a2d0c4824bf38c8a19542a843a98752107a5ebc26d09e61b525e1cc7f045a2c825dcc3fd1786137c2708c4b0432227c5768294931b125c4c64b6f889a347259ac10117ad2be624383fd18d529a624e846f07fa307c26f8b43185128f622c8bf2947315d473249a1843208b404a49818eae2ee44c587ff0fa6195c51c8e6892f311fc51448698eca27e2429c5930a7d1f8e2cc86b08f7f102c39acad719591b1e2358c4b09c51a8e2cc86a31b091ae63fa8a688c8f312c32386ae8d2b207451e88748cf31c946cb40bf803e094c70587350852108c0e680bf03650e5e2348c1f09be08b457e423181f21b1c1db88c901820f12059c0b31bde21f20f3c5610e621daa053c17d014d05463228550811f1c243d289a710d208c404788f71d0e27ec0a885db141214043298d9e82a3023c47b85d5046221a43d289a70bb628242808151143232044f381090b8d0546256883510a5023e11888690f4a269c3fd82af0fc627ec202822b0fca1fac40c833507e208544f3847b08ce11f44dc8e2110a628044bc8601141218ec047854b010a079c34a861b0cf224142728c7f0172053c0aa815083cf388410a847b08fa152c04286010a1a08ac20286b918fe13944828397024e079c1f28619055a1abc57187bf0dcd1ae61158599075602e4357814f02aa18640a8c3d5019e1ae2047c22b011e0544048859907561abc522866b0f56324a0a8c40518fe01942728905024e079c0a8815e811f1014337867b011e049c03285131342057a4bcc22b080a2346468890509ca31fc2cc86b31bda1ac2468c08f1301214e4fd822b0ff6181438f85930d661ac47318c87166908c643487a5134e285438982310fc627ec1158ee70fd6206419a83f1042a279c21d847b08ce11f44ec89f113721fd442988d10b261acc30e897891a328544298a01062a234450448538c021814504831514011f8e40f83f70fd908c611884af8bb62822118ca150e2623dc2ea88690f4a269c35a8e8713f6101411584af0fce206419a82150b2608c421d86b30c3a190c3f189e710a627641d084e5094a19ea3f1c22b10320cd42c986b30c861c4c11884050212058c093867a895f285438983f10fc6279c55c847b08ce10ec4ec84af13e123de2f28a0091a30424205807507a921a640e85e10e121f923d2c3fb0d5317a470b464188fa312c66f46159c123a4a218c64314410f6632786430aa108c62c98e910d5238c4358861d0ca6190c10c89b90aa2241404a87a50f9a1dd44ec846112f2214c3fa89e713e2119c434419593f62864668877d0c2a204423f89e682db286c21f89b90c2a279c5728a09143205b44f88473032a27ec6688b8d10221dcc32d41958c2a279c2398713087e26e45728a0907f628640fc819513b21e147308af50c92196c69482f7001e10c41ec8aae832b0de422a8b1118022064696416d8e26286c30a89e715ca28241fd816d087611fc24489fb13b207e41bc8b1118022064328880f0e921bfa0b6c71314362b9450483fb143205b432d8813102e33444968785088208c20b6c71307f61cbc3b98811102e2064668892d0c3a1fb40fc844112fe25d44be8c01149a216444d8aeb12720de41c1837303da03743488c1b109623dc3208cc714aa05b406981948c8315643b6443f8c2a279c5728a0907f62864245810f1c76190449683d7040e23446a48a9d0f0a1df43b989d9142a15441bc871316de2c4421f89f08c2b2b9450483fb143200942f4861513723b6457c8ab10cbe27644f8843b18a609741d98a15165f1c4c608461587f6185451a89751c2d185606f8a19004a0fec4b5873f0c2a276475489f095cb286400089fb19a22cbc4ec848315c92cbe00089fb0bea0fec59789e708fe20443a4877d0dfe2852597c70901ce09742fa83fb0fd62c144ba8b4b0fb62bac3a4877d182e2852072c9f101ca276256cc47d165d298e0758ad9149625d44918a971ac627ec2f687e91032209c50c877d13e6228421d8a6313e1208e64d84f8834720a422b84c5038e1d7c4ba897b14be24043da81a306aa208a75bc385105213125d8c82b17621f02627c82d189d2a3e36f86e109d2093c54785b8960b039c5828a32855b091c1564de590663792651c1e90d65299e0498a66842b08546514ceb9d462b8431784e90c0a31f62ca853898d733ac63e469381a2206c00585a9190625d4006811318d610ec349863b13711e8631d8a4b185e16e43a488da86e31e841b887b896cf17b440e862d16ce1f9274fc807049e3b7a748c595045a1ac2743c3f71bf932761448c9c9ceb08ac0b14bd987f62f62718c5910c9e1aa26f2c655102937464148c829b2f164c3e84d9390520e1445a4d2d8ca2204a4aec60504561aca411c82312b933a63ab8de490a7097442940cd8eae0332670c4ad19c1069e25681a698db32946364b6f8c962dba2bcc54b0af131ce1f48c729793) (ReplayFast.packedGroup 6 0x20d44ec83af0fea10ac2888a01074e0ffc00589a71b8e282455481ab049e0a2414383cd142a3704388851d064a25b428785c9128621c228ec8350d450c963e6879b0a262ef419241ab87fe002c73f811101fa003c15382d9049a018c048859906061d0c0d543af8e921d941d78a148a2320d41d387fb07fe002c4d387250b2619e43e787490e8233743d584df01260aa46d08951079a1e5c4b68dc7141110ae0058c6485fb002c4d385e910361fd417e89d9196e2d4a17ec3ff0016269c15782fd17c6282450a85f5126510363fa83ff0016269c157840d0856276417e8be3141228542f78932881b28643fa881d10ea262c5b58aa5081a28043838898881b002c4d385fb074e0ffc392851d0df628546df87ef056a003c07e840c8857002c4d388bd1042262c55285fb190510362328a088813102423f8aa8875f0a2473e43598ca626e2190c473154e34f218ac8350855041623e840915b22b9c516833318a9002e190810514020c5450d897913f61a4c50485f10016285438884ef0d6a144c1ad8dd1075e252c49388ff18561bbc2ec8c6316e6147c1a981d30b1e15141ac43af8d2628242cf810514020c5450d8879137217c40058a1509de292c57585b30fc230da1adc5130d6a13bc4b9897512fa24944a48aeb120617646318c2b0dde30dc5b9851f03a60d4c5bb87af06b10c860828a01062a286c43c89b90d2628242f8800b142a1c4427789210c5e3ad44ba8a4b17d904160058a150d262824206805f0642175430289210b3e1bec33187e5020a26e44ba897d13f618bc5258aeb1272080475185b30d220344274857b07aa14ec12782810e4a21c45fe89d886431a4c50485db121a017c6f38a29001610341ad8567020a3bcc3f28725145a003c4ba83d5054e292c068810105b209344dc832106ae33ac1d7435b80be379c349800b103226ec49087250a82164c6da85110a9a0d6a490c82b103a24824ddca19066a20a4490ca1b12f227ea2a0c7250b261502454ce9f1375198e3498a09001628542068101115221e450d881d0cc61fd46b389f1049e3a52486c00b11ef1bec50a48a98016285476089d90eca286c43cc48b14511f863a486931412002c50a861d0c7618bc50d8a29101e1224061895a88e30d4c1ac4315945210ec3498a09001628543888315137211c4243847d13e227644fd87f50eca207c400898b154a3ad218aca2908761a4c50485f10016285438884ef0c761f844ec83150eca24323f0ca2908761a4c50485f100162854388840d115211ec4f889fb0fea207c58946939d1e0a044ec8a2d049e002c50a885113ae27ec2ea86010c0620ac50086fb0d6a144c7a8897312ea25ec492894915d6240447c8c2b0dde21c438683530ece1cc40b8435f8a3a26e2005c40d0512002c67a8a088017103400585a90fc20a24710800f10f22b8a005c7e100163884007400b8e4628042f88721143216a45148289081a002c1ea81010d26286c5508489054e0d7a43cc05f165504162048851145a21e40938aed1cfe28b408281471606003a43cc851145a10242978105001e2bdc1538c7f074a3c6a428c0f5024a14ba16bc7210f5a286c31685ed10a2078c1f383f3134e2f4c15a800f024a056409489b901d6366416b8b670fae1c1c1e48a01049e2efa094c12501e637cc0944851943610ec739845f08921e0467089b9179627c2011c02300420f2a3f0c40d193912be50d83ed095a21b440f87e104be205451a8975095d205678c8f568fc3286c1f6898b154a12be2ed8d1085f700044d380330f5a0fb425687e912fe25d454b8a4b14be04e450d886d114a3c6462f81e30c3a18ec31b89b9043e12bc06885ab189a297c01987ad13b237dc4f883b30fea390c17d873310f112be1f687e912fe2a5c4ba8a4b18be297c00089a7175631744b789f104be27044ec41e38fd225fc54b8f1912ea297c4528b9118de201c5b287f10abe0f0c53d8c3482730094629877d10221874741843b046500ce1f688191056207c50d8aff139612bc0198a1518a61df439088110c3a1944741843b141203ac5474033895e2bfc4e5881f143620ac40c83ed0fc2282400089a702722804302803282730fb440c882b103e286c25787e114121c4427787eb12fe25d454b8a4b15d6078c42889d90f0a04e440a89b908ee03ac62e89f090a309ac2278d5083c7187474180eb0b7100ce50486c10b261c9402f8b1d0a822764274826b10a21acc35886550c8a248428883950066078c0b04851843e26e407586fb10a11f863288813101e10ec3a487851cba2762257caff1396206440f8a1b10561f8450a84af04d627641ce87850cf223da3f0c7e1103e286c41588191b3d12be3f085d5103e286c415881907da12bc328880f10261d243c18773087615446388d2b01a238ba57fc819103e286c41583ed0e1235242ea8d971b5a285435a8db314121944409843b15fd36ce2ed8d489b5b2064415881f14361c246cfc3ed18a618743288e831ada28226cbc24f04ca28546298651141217c47758a009a932064415881f14361c241f687eb1a92099412e8a1513b2314c569861d0ca23a0c21d8a0901d62f526a4c8191056207c50d870907da1fac4bf8a971a92285462986511d063b145044d4987da1fac4bf8a970f8227c44ba8aeb1032207c50d882b10e2365c3a48ec51a91)) (q (ReplayFast.packedGroup 6 0x12344ec82890876197c504865902da0fb41c485ed168e28544bf871f152e2e24704428982da1dcc40741a58b2610320b6c6990512164c20689a702da312c4fd800114122ac42ff81a50b8631c47a3416d8d320a242c9840d134e314c50a87ad0ff60ccc3598a090baa00040b689fb1396121400589e7004a1a64409440d843e181435943b98016279c1f6842a85130a241dc89ca85131a6464489e7170627646298a1504d610344f883b3088a10b45048b3b051110b62f683f1165d0ee634c8b3f077210ae74d89fa87731a6464489e713e2314c50a84ad07720a2450443b98d3232244f38c53142a0fb401983b9146e2d32206c699167d0ee61f6887b0f822764127848d17060ee4197438980660fb45a6897f152e113c43d840d13e211e4408428987120a2432f89b887130ddc4fd803307da203c3a48389085627621c4c3891db226e2215c26b13f110364ba8aeb12fe2a5c3b9877b14322764190c70b085d0a264fd8d6314120a241bb820108a200cc1f6861d167225fc4be8a4d152e24e45798963064227641358e2508550e261908a3512ea1e144418a1886ef009441d4321881a0c843c2877b1432196c3858827102610ec23b848313e227ec1f68201161e220c1bb838912fe2bbc526898c864310344078ea9102218744f8843b090627ec1f6803316aa08043e08c5d1396036407c8321140217dc3f48b5912fe25f452689391ab229ba190c03307da10b41908bcc885b08043f38b0f12fe25f4526893914de10ae2f08d58881b286c14486351aee20744fd89a7064a0f9c17c89f118b2262c55286fb1131102640e85f70e222c4a1ffcea913b10ebe06f845f0c7617d45ea8a32866717fc1ec86b2864b0c944fc825b04de1bec22f87e7147e25d43eb87d30fe21fcc5758a5f0f661b444038e4b01b2157457d88f4864b399c22f87570ea21d8c1d786cb064a1f9a144ca1b07da00cc73389d905120ccc1d7cd7512fe25d454b8a5f1a0d0cce3b187510eae0fb422f86cb1bfa0c964ba8a5f1a3a30d41db80d90f650a2601983ed1436117c4fc825b064a2804674828914310c961f6845f0e2237f451f89750fae1f4c3f887f315d61ecc36880d915f50a2613289cb14360c2437d828886430e7401287850cf2358c50482d511ed0a2601983ed08a227646fe897f152e0a244d3800101be28241e282d50fae336c50a428987da37f44ba8a5f12fe2a5c01989d9073a1c9402f840705c61b341278d071429090602f8a00845b27ec2508c2915fa127c234811700f20454116854d0a9e219417b89c90ef61de43ba8a2f001e286c50a8a19066a093c14180710062272c4f38df707e218744c0422d822a27ec57e8079093e045c2508c2908d206d4216817902fa003c4db8550836b04544fd8469036a2b1c19989e70482154432e8661045909066d4864b045b286c0648a08844308841168eaf1d0906ae32d8c78826f12745d08e451c8d00ce0198bf0820b1fc440087330e621f1a044c00b13ce0fb404480250e421df462989f30cbe196c328843b137238246eb824f14021c1c4cf85f706d630443e487db0f361f1a044c00b13ce0fb42568a1910521c043f3897312fe25f44a48a4d152e240c04489f1020a27642278381143a2c3c0e381e9048204dc41d88391ce226e209bc0d10016279c3288137035609e414589b9001e037c4c389a684830f141e587db076a0edc134884711ca353c24d41378ca2002c4f380d1035626e406f89a7161204dc50041ab88f231b470e418d991a154209bc60102d2170c2f2851300723032082c6ed1d9e20ec32840898016279c41483ed0e021f9c4bf8a97149a25cc4a48a73076610f44b4808913b21e2c14287c1184a007c4dc81ed1e1e03640c68b09092a280460d8841048208f41de40898702002c4f3843d10520fb42d489690fce2c3c4b9897f124a293454b84bf026e1f0424a824f04d2095c5848a010016279c1f685e519ca280a005c00b134e0ffc082800114120a0450d8ce301120c844ec89b9035628546a18a190e0217a44b041ab8502286c14488190d82041400589a7000228241ff832119c620ac41486511432203c3c1877305fa28b473f8111001e0a9c0d58c03049906ae082800b134e000450486c1051220ac1408a1b0ca220a450c8819101e1e0c17e8a2d1cfe044400782a707fe0c8467182db0e4a06aa17ec009001a03f473785c90bfe143a144c1050016269c0008a090502286c04489b903f20ffc19089f119c62764554843b051239fc127827707f21bec3e287eb161e27e43db8bf512fe0dbc1bf87530ece0c3c274849711362acc2e4816f0c3a065a144c1050016269c0008a09022203f400782a707fe2aa41e680d10502286c04489b903f2338c4ec843b07f21bec3f38b0f12fe0dac1c0885905b60b6450c80390e4a25c40a1428185fa0a2450a828113b21d94127800b134e04141fc881f13f10bf61ff800b134e04140008a09155210ec73f80d1021e044407e89b9001e07e415383f9103e17a44e287e906d625fc16c8859192904164fd810513f60c9450d82fd08ce2e84515898e864b26e44fd800b134e10244fe8aa314122854127832513f611fc2ee859f17ee247c5258a4f12ea0ebc40c8c8319a10ebe408874910e10c9623f89fd19c623745e18bb885fb27ec4dc8d8b188e27c417e8a19081a) (ReplayFast.packedGroup 6 0x13540a685d5103214bc0af8a930072014c00780551c0620c42e48a1f09d21f944be89031c7e280202ac0950246101c094849100aa17242878f330a9a0c1a02ac407025202540c080550a9a0cea0aac4c9080e2bdc0ac848f09aa202c28882890f7a181c171805300b2055404a896d0a1e17240078181880e04a406781810cd1123e26a84070a5a0b6c15a82e317a60aa402c814f02aa02542978ae30dc2202c007848f0a22048c535452d880e13240a687210a7614b41f285110dce0b2c419815f0b7a181a296c40709aa14b229dc72110161442296c14f07c60b62288c8370c022822284c2890c0a1c9a27bc445128113664f18a1313da275463088e889af0cd450d44cd904e2862265c40705b2103c02c8d848943194440b449f891a19445d28d2d0a1e1a9456e440989d22d3a118c5131d7d066e20487110c621f9c51f897312fe25d43a88a9714be066c1188d1a887f17fc51044378bd2344221ac6010ca61e7a217c6010b89097e4bf8975152e297c40a825e885b17b431681e28857113c1f687c1131a095c52a82ef1be908a611485950d6110362ca86b28763097438e8c1085df0dfc1b7884a806f11d4285807d006e0bbc74085510f1a142458a8bc101620ec21cfc5ff0b261aca1c9c54b0b221abc0f2867a868339ac023836d06f632ec0a0433f8c02194454643298c0a28ea193c3931d5d0c8e0888a82863f0a2c5da42f980be180c0b44289906a08ac272422d8c02275a110c61d1b9a194210cc0251e05075e201883316422f0c10c8aed09bd071620183a7038a20d426f41c5906a2f0a0dac5f70fc9067627484ef141218043298d20833716bc3a88a3515d6297c1e18d51193e0a5a0c1c83f10b505f6135876509ed05e641a8aba820f1fec224845f1ce627c401389b8819b3a0c2ad40cb87662b12059c8b3198e1ffc3e986d104ce292203bc00d001201dc01389b908d212744f58433094e060c0bf80cb012a1544614824313ce34fc50d822109ba138c1f38819064a2f2450a8895141101de2348027093a3244059810702f2279c03b8a0913d60f640668a1b137210cc253817f012a35dc110817c820f34a400740b382f2279c03b8a0908d212744f583d90166033450d802713720a441418a1513960fc40834179816601dc504846907fa2bd413d828882bb117c1f88d68816702cc2348ba0820f207419240b380ee282401384690c3202cc57a852d001e0bd421b40b38c32033450d80771412009c4dc846913ce05e41ec85510ae615b42ba833f06820bd461483a1016605fc00788371aee307c4d38107006e05742e3417988d233fa040c2f708d21de474083390dce0e7c04040cd88d201dc5048cff0cb501de30e8027137211a4256807702f22a8c4f380cd1032237466888090336272c1cc8db9068215d40ce8550833717b407583f10e322d3456a897509d232f413286e71429033606680271372187403b81791546279c075846915a60be450a89a70bea0fcc6ce89cb04ca1c4c65e8975146503360bc84ad019a009c0bc85a908d2066c7158665033b18645d0419b833628541f380271372187403b81791546279c2568cd10e1635b20cdc3e700ee05e455189e7004e26e423484ad0f162b4c46e88db14c505e603b85a9004e12b450d81790192279c5cb846909ae13346488a390cd505e650d84ad019229a44f340778b52187401384ad049e01dc50d86670192279c005828f13962854389808f12ea2bac52f8a69103220d450c8757038901de127861d095a01dc0bc881919a2067450a828f0336279a0cec24f004e26e4234870b0336279c005828d04f6272c0078d87134e038445c419b8d4205f64c189a682f311a44508329131d033646e86550c8a32ac2a8407780ee11a426c84cb1c56228465585510652186421a4077849e1874013846900ee206426880cd13ce1a8466289a6819b2d747088b43173901de2348e2b114232ac2a883291299009e2348cff08d201dc72980cd0336009c2a8817d158e01e46d34027822a01fc0dd817902ea003c01889b7004e0d04179856b01720252066c0771ca604542348df7043a212462581d71796045c0ce89a702f205f41798965001e15440a9828d05220a0c3c78a1913ce28544e58a1b0f2620840668a0880ef01dc2b989370aa101de03b884908d212b4116800715fa265421a8323036908b6256822d00ee11a421a8327063d01de0be80770aa10c7e234831f179612b40da4077822a05e403b800e819b0fbc2f7862d01ce09943ab80cd195e30ca1dccad716ae2d1400743898f16122440b865b19e616fc5fc4289955e003a0b6c7ad02da00944f3800b139624b41c48a09077228042fb843f05110ee60b6802513ce043c00589cb091624b43d685e1087e269c5068603153a31c452e438982da00944f387ad19a20004144ce41134d05b6206816d077227ea0b6c40d102211e44f8848d13b20a244f38033085610340b68515101e197c33086990cb228245a6838912fe285454b8baf17fe1c844e5442b85120ccc4f3440d8512279c0b687490efa1dcc3c28a150d322764409843b090a11e44fd89f107660fb413583c3119a293c00942899912122c556416d940205b43b982891926279a144c40d13f628040b6877305122042206ca0102da1dcc1dcc48510210cce1f883b913950a2623c89f10766))) (q (q (ReplayFast.packedGroup 6 0xb8400985a900a6093c0d3800f051600b463f850909ca13743038725106e20642368485137203ac061402d851600b429886070b321c9a0d3c00f029a175400e801300a6093c2038287051600c414189e3058e273408c8127035a2bb44ef82e10e4a0ca44f2882719061d6c71c401d87c60072016c02d12cd00761ef801c82472fcc40740c3943226e44f883271905007602982c705523abc20382c109ba0f34061801d13cd030e1538c49137100762038053058e0aa475782c109ba0f34272881902ce175401880d1058a0a9c009801d0482048a00ec819049e18bc00e8837090611b44058ae90dbe13a42dc892314962a5c4ba820f190627ba00ec81910620b5c50d81a70531004e0098a090186014c203801d00620b1c0938aed07c60b82061c053080e091c5998aed009312946c0401d85b2003a009c053080e1bdc16780130e4a1c8c00e8a090c062b3c024853905960b6c0078c770206034426689d700a6093c13a8227093a05141788a150186014c12785e113ca27bc4da87e5064f28dc10742f190e228520a2c4cd0289089e11384071732137441b880d0b810b6e2ce85690b810b2e30185390456165463f80550d3a1702164c407059101262038acf0c061c8c3928053058a0b3c37b84e91e52149c27f824904ea0124029824f099a2854580814595d625d416540d9876613da024c40704560b6c6ae8cc302061aac042867b179e153c63f80950f4e0da200ec287006a00c4141801d140e28144f089d31af22bac4ba804904560ca2024c5e1104e210a00ec6030cfa0b6c63b85390ad21672009ca0914020b64009800f0bca1bdc029824f095a0abc11d827504f209dc39387ad13b228544f38049042a10ec0a289f107660c9c06c8c11127a26e400e8333143505160298279059e101c24e8af709ca05340a28dc081b31ad42f2851300a6093c25682af07660c9c463893d07922c044388ddd01a203642768753058e291c08c82f0864f0ecc35a851314e6252461586ef06a60a8c45688e312b21e8c3fb82e9084610a40e68498860f08ac14488350fc631fa009ca0100a6101c1438031058e0b6c4f385f70232014c14587270f5a0a0c0188a1513b20124009814d00e9012640c8ccf1ea2286c4ba8aeb0039004e029828b142a1ad4289828313b21eb40168011059e1bdc203812d055e0854272843b092631fc24e809712ce27c42bd83b305e20c1c02487f705d21d4c2118013149e2352024c5131212241c1ed89570092148c47e8881190a0d4c3d1430789da1d9c62842f18ff216943ef42e3910211c464242db845618040b442d9824a03dc16342cb8bc21f92164c1591bf50b1e20381591d5e057a107c3b3135506b62898c631826083a094cc7f074a014c0ac8eaf080e06640af8031038a20d428e8c75066206b4094419980a6101c161805918fe0f92094c0850aea0e4a029c40703320b2c0948241058e014c16c815f02ce18041ef80d105361394164833b142a282437e8a00858f0b640cc8053080e01641638d848483017c30281668253014c0cc8b21080e04a412082db09ca0e9c50c42db98fe131c20f8a1885970b64154805305950b6602981991642101c2658aed098e3602165c12707ba2e6404a424182520664029840714320e9c26584e5054e31fc1ee805915260c1c0b341298332014c2038241099613941538c7f07ba2a4c2f081288483014c0cc8b21080e2bb4263812715ee0f941638d5d02be1754094cadf0e021eb426687e512ea292c75c812883330c9c2074055880e13946ae8aec80a7015402982a91d5e06641f184070482059a0ccc05500a60aa40cc8eaf054e0a6c40c84070a2a1c1c2f282a50232059c6cd82cb001e03dc5048ae30fca0d6c50a42a58bca144c383888112e61f920ccceaf080e31dc6ab816280a7206420384cf05b6103c16c86f70072017c029805918fe0f9426e8119024a049c0a3843b07aa02540cc8343055e279c500800f0a26179411d82a5049a1f944f882f112e625d43fa89d9124a220452f8b130ba60a8c721860d11621d520ccc6f7103212b45008a1b0bca20cc66887e50b06370c4be418185962b8a02ac14d0baa2064203805503021804419819909ba31fc02c82d905c60a9c1ee86f702be03443f289751436292c6248a09091f2c7c4dc4199830220cc3008605106a05342ea8819080e2bb4267812705920b1c0af851101a2066419dcebd15c5066650f87e512ea292c5008d4b142906060a684070302066457684cf024e0a9c163815f060f2b7c303419980aa053420384dd18fe01641ef82d88303101c0c083a7177d0606301805f029a1754203818115da133c09382a702be20dc55181990e0228620ccc81902a90606301805f00aa05342ea8819080e137462282d918fe0f7437b82a7152620dc55181558fca25d4525812993ce2824624812880ab175420384d500aa180c3028c45177e1bdc40c883708fe12143f289751496279c5048129966e26e202ac407099213542ea881900aa16a43038123851220cc500843b0e0e3ad44b98975124a286c52f88a5143217642898c431a06241c631892f0331015620384d50baa20642478055029e0b64171829b0dee1f944b98949140230ac50a4055891e101c26484d502aa015430382891066144202ac40709922bdc56f86010992101c1f28af702b2) (ReplayFast.packedGroup 6 0x100477289b902020f520a4c6751a2a21ac35b885b04ce012a07ac82b07ee0de41b9838313b22c6467d8a1b13721a546058cf91dc9031e2008d1716f210ec24983cf02920f92029c9cb0e260fdc0498401025a12b4127814d1402014c2ea860510561fb44b9897f12ea252452688b715d621fc35a887104ce1d2407a80c7023204940a48db11d8619d4338814f14a6345a0a7c04b10ba216c483886b0e622a6a063c401018e057c20882351c82393c50d8e7713b103d601c8ea50a6614d40a782bf05760dac1c2829b14320f941b387ca80a7272c0a68a01049e1c4c36085a907ee014c07a81250bb61fac4bf8975116e2bac76180390a061b04580872909d21a0207ac0530126272c0a68a01049e1c4c36083f70802031c0b18165043e00e475285db1c6a1ad44dc83431c2e25fc4ba8a4d116e2bac76182bf0576099c05d829507060a7c420846f0912306c4f88a1b103e07b2063c71301a2040475c83cd137209ec4ec85db137e1bfc30e863b0e92205c50d405393960534500871307ee20ac2f687ed12fe22dc06389cb0e261b041fb8093080212b4029803900b63b0c07a829502c6393c11a405382ca059c0808052818f272c1fb85ed0e2620ac3f6897d127225d4575897f116e29344b98093029a280412786c10b5204640928ec30072167c6d8887f0cea19c428186b50f6e27e4394826709d214e42bd87c30b2e02541a181551566241c68b820919fa2de44708691053e126c20b85b1148e105406341558e9200143a889d91b8a286a0a6c24f07ee0caa049c401024e024c0aa8a0902120f540ac849303b612a40f0814d02c5056615683e482ab10044e583f7024e024c0aa83e50536176c2cf87091c2e0ab44bf83d5116e03440808acd137e26e4274863b0c5e286c10b8b1913b20de415c82bd04c200e450a81670dca1b9c302877d0e59055620089cb092612a44f881550bda20ac1fb8edd02b6286c4ec84890771055620084a913e207940ed849313960fdc09385db0e120554302816301a204044df89b90c3a110431d86ad1436206406b895a82ab272c2ed8e1712ea292c384859f038228040f0878701a23ae466081390cee2b3411d87f70d7624c42788f48829b1754302882b13960fdc5a3897f149a27c40ad8a6f13b2393c4dc414b91e213020a2c8b105a104e666c8cc10253241c697412380be181442940f388421f5c21340e987662eaa067c6bf0d361c32044c5130bca2f9c4b9897f124a2a5c2e887dd0b4e0f140748925110232142e883531d961f7411e8c1080ab0fb4500802d080e04b415780bb024a04a401987e712e625fc4ba8949152e292c04480f300aa27c462e8b81019e007c2f280f7047a20f41ad80f0819f049405d8013080e0abc07480cf01ee0a6c11e83e51d96077c1a184aa81ef0ef461586bd107903ce01980bb07da034407b80f3141226e42f8812281130fb40198a010112034407b80f31b7628244dc8a150be212bc6b181fd02722862044c129024a101c04489f100ab0154067408987da00b401987e712fe2a5c526812501760024500840710f631745c08a15049e007c12b842b109a0c2c50d8089141217c407582fb1372286410f8a1d02be124c0c083e482530494500802d080e0164094803313b210440af816701a203dc07985d51b7628244dc8a1503fa358c17d8a188253016409280bb07da101c1578309006610443f3815f02ce25fc4ba80d101ee03cc2ea8a97149628244dc812388a23b141e28c5f1e9e0ed441e4075876a317c41e405582fe2cf404a4053882208d2016c7071401007620382a704f2093415a8357072a0e7409383e509523824181401380a6004c02f801d04f227fc014c4070026017c0cc8119028e014c166814b00b231fc272801d04f20b0c0248095029e01d4504824906d21e6c40c85db0fca25cc6ef8c84803b014c0098199024a00a4007401380a600b4164812502523be4094802d0592049402980130516003a009c02d080e004c00e8053049e0154353812280ab00b42038169043a07a402982c9024a04a4794801300aa00740248aed05c21bdc39385390af617b426687e512fa24e4348862f137104a600e840700922bb417081290e4a014c13b827904ea015437b81448187030c50a4129880e014c13c8013005a093c091c2df14010156016801d080e012457682e100a608ac091827900aa1c9c1838289106a19ec30b8c7f0b321aca02ac40700a600b411581690592049400985a9024609dc6458129080e08ac0b48055164231fc0d8840c8253004c2ed801d080e012457682e10e4a014c1158169059204942d4827719162f7413c827501a21bdc127881910661f9426c897515d6030a091c053005a101c11581690062225c164402d803a101c0248aed05c21bdc00980530baa05340d3802d10a204940ac82c707ca0344079849d02521ea40aa86050e4e0a1436c82ff0e8e048c2488b2110321f944ba8a1b1496123a091c83302450556094801d080e069c0168125058e012442885d515da0b8437b80130b5213340aa4129834e00b42038125003a0f9400985a90d4e181c09441a7803a101c0248aed05c2004c2d4805304f2069c35386070a120f8409441a780a609dc13c8275003a101c0248aed05c21bdc3938605028b28540a280c398f6279a016c14d0baa0074203804915da)) (q (ReplayFast.packedGroup 6 0x283416c8b3b0a9a0b7c41883e70a96197c54e8577001a134425281bf037603ec0c4400d8a9a152c2e48dd5025600343d382ab037613740c48ad114cd0aae08b84db05560da2095cc0306060c1426e8f31001a04aa16fc3e71742263c24e8ccc85b3283411385e109fe276459d88191062316c068810f021a03ec00782db05b227c216dc81901d2279a16cc5e113b236f460e851b0e922864641897515d60b644f186ff13790b664c989d8859f1c2c65840098012282209bc51b1b9e0cba098c3b3076100d62018137093a35f200fc66f0d5d002600489fb003e00d41f889ca806b004c371401f890a0f9c60789e6801327640048479091612144f489dd003e00d44cd81030c0231c409889f70ce6009467641319336180432f81030b8631c4098887b13ea3a343bb81b391ba33b2098ca3512ea179438b87ea806b276400484850916277423c89e9076610ec32f818b0bfa18444fa828713ee1c5c3f58c1112e625fc4be824f04ae09a45398925152e240c1e280d501a2395c47d81310366144c01a41b38766151c17487f70852108c0e681b2826327d4274855317dd00d628f85210afe04c439e85d0803f121424589dd08f227a41d9843b0cbe007c4cd85f90c2227d414389f70efe034428a86090b89007e1d9865f031604b42ef801f13ea1c4420c401f8bbe0a1c4fb88270e2e1dfc3f28c1112e6007c12b89251405002601a80090151084654e810f18b61b7454040a996e2279a004c035059e0b6454e865f12da00246468a831c52316c74686dd0af205ec00782110d0a020c04883031c6602a2108c65f0a2a25b40048c8d18b63a343048c7080132cec418858b0cbe1e542e485150cbe221c28781bf037a002410881171c1a062216ccdd5020600d416789d905b22a745588749103220c450c8717036a1a6c2c188270f760df44e58c1d13e10b6606885f701d2206459d4035806a2774167837715610b5e13586d6806b197c08785c90a2a2a0401a8a9d0ade1b7428742cf844e27ea166c10f0b9103a622280e885972ac44968a9d0cbe043c16589970f290b2e2b785770b861a940df42c983f624aa163c635184d0b163f9862117210b0e32b87570e1625d451f8aeb1a250b062ff843083871ce40e142b791263c52010c4f9004200640a142b58cb23222156c6fb1a722c020cdc81d0fea11240cd42a791661ffc3b182d085331fd43f4897503ca297c548428b903a18d45c84287804a314a141c5ab119109de3f882758fe62422126c7d90b463c8469342498e2206d45f08974845311fc121414f8b3e1814048805b029e29b40b440b78456181427084e7094a31fc05b82291bda1aca09bc98f09b6045c1ae8136848f20d433c4241906a312c329839e847b3cdc5fd40a98cbe121434281031c8a02a45418082844f20cc696420f9c9a083a10bc7f50e32320451f874903c9083e22f8d1d1aa6340c48441e592fe2a5c7038bfa83c3229c68741df86a22e520edc6ef0de60d4c15141c18eee36f20d8c0d51d960ed469b41ad8786354468683b5076e008c6b741a7868e011c1c183a3172906662c985ff1cc506062f385130b9a174472a8907023e34ba0bfc82d18e5059e32485c082cb023c50d415b8c0239d20aac21f0c02194c356414d90623bc20a4c835134213920a3cc7f09920ea207ac4831bb1031e2348e470865024e41a87210b3201ce3e787d10e82337200dc62300361a2a01fc40113960fdc01f8a0902122ae41ea843b01261c240638a1b1c8212244dc89d906f201cc300833f0ca23ca42e140c7849e10ec1fb881f011e25fc4ba8a4d15d6297c06389d9051e393c2378a15137227c46bf8ba916de3cb466981ed1e89031e047897f116e29344ba881f07ee0de40ec8493080212cc15c8a150536388444b83e48127100408483d507ee09fc50a827b13b21c4c1bc810908020f541278ab90876011450d80531c82178406340538c02194463885c309d21edc40c882919da2c6c52e8a18808b207c434403f939610040298a15012600fc1ea81011372167c2ed83d108760f5406883f70e12385c4df8acd12fe25ec2ae863b0c4e13a4526890114361b9c69e8b190e921df44f889d914320de441487b51e1e334c0f68ab4807f38841fb824f051e09fc4ec800f06f202ec2ed80f50c0a280438e8a851ae225cc4bf8925116e0afc28985d905420a7c01f804518c6074c52b40f59de600e43848d6b1c2d024e0298a151c42272c20085ed0126093c147827f13b23ae400783791c6a049421d882b07ee2e145ac897f03d2293445b815f097e00e42498ea7056d024e1fb840107aa034408089b90c5e12ec5c240539396014c04983f70bda1c4c41587ed12fa24e44bf8a4d080203d41ea83d1020210ec063cc011371024e04989cb00a6031c38986c107ee10040a68a010bb61fac4ba814909d2053c0aa814707ca0aac764414788020f540a3853d0a72164c394415588020d8c76440d787ee20a406b414f812a3a9463e414d87ee17c42778a8512ea0526525840115c203441ea40c78e260fdc2ea80c706b61faa063c5d50e260fdc2008a010c0a20ac3f6897f12fa293449c80f5018e09844ec8b1919f6286c4dc84591801031e2008713140218141fb85d510561fb44bf8a4d12fa24e407a897515d622dc096887f1ae20afc14d80c7029a0a840a4414d9056) (ReplayFast.packedGroup 6 0x276219cc33913b10e4e3ba89d886d31e144ec43678f1627621b1c47713b10d7623789d884f709ec4ec428d851a2762148c29113b10d4e1cd89d886770e744ec433389022762198c47513b10cbe24389d8865711ec4ec432795d637e4454430b87ee115c58540a78c9a029a15ac83305690106020887684d31da47a9827681d30fcc39f8a37146500d62358034815b117412f40ab87660fcc22580aa813f17ec1f98a9912fa24e44ba8a4b12fe216440e80e7015a18b44bb8017013d02ae2fd881d1532134c074830b04ae09a4736402f8b861acc01785710156020a18ac6530b890bce56989d885630bcc4ec41078ff6041c436416184fe3ca2058cadd157a0ac2015c6010ca6040c35985c302c214a4058802b00c905c63fa844d16de200440187310c7a05c2188c31513b10c362c9871f0fa10c1e3be8cec860b207468d43018e921e2c18087b4860728cc504430186fa276217fc48913b10bc642e804b18362c5c63342e18e8a2ca406542df98f22762026c46d00990b6e564897515d625fc54b86fb018a09ac22781ac817f18c405f42d997aa2f42147c28f13b10b5e1cf8970859b2c8c4ec42c999922762154c78113b10a164fd8a1913ce30644d3427d88c212ca136c3a108d2138a12cc59312b908e63af8239173d093613e89d8845b0a144ec4209994e27620d4c7150be613bc5258aeb16f609342d94185874227620c1c46913b105363a4875b07fd02ce3168a4b15d6297c5b48b5b016503d65088c30818f120c4ec40c38e7e27c205ac04d03ae100c009800b134e27c44f380c310620e9c0b68b2109be26e42518c7f016a053437b873f07e628dc36240c38806286400589e7009a27c41d98013134e075c25685e3018626e426683f30e02320c4bf8975152e2bac063844513b20e640ab83c7049e060c3c58c7901ea06a45be41838016279c06189b90026269c0eb85e314321334641897f152e01344f883b307e625d457584ad0e02031c22289d902ae0f1c1278a4b12fa25cc50a86b51176096c0c18a090b3e232465c841b109a04744394183942a0e6432f8a9d0e921b4415984e90b822e946f48dd482af039c1e08a09194a197c50a8ead1b55031e1f98bab16a203445048009194a285435a8c2505661d2465440c38026269c0eb85e31432002c4f3804d13e20ecc22380df0f2101360eb84030026367424e8157131e2e8401a8e47009a0824180854d0a9e1ddc646861d0cca375c4dc89e7134e333c50083f305910136201849d1b3a055c418881903ae287c2f087e512ea2bac0618d9d0026100c24e8ba11c8e075c1548035183a0e6426e8d2503d22d0c67182af012e100c009849d018e0a6c418881913ce269c66789b9142a01dc1f985fb1106037c007818512e625fc4be80111366182c4a4885912721c9c6d28143144e14543ce81830099082663c8399050a03d42ba849d1b7231a20e1cc9b09f9011635a8f5112ea2bac104897f149a3b8c4b98949185624942f28711161e0dfc12c8711161e0dfc1b5826d13ce3d444b9894912fe25d45758a4d1dc6179461586b50412144c3778925018a1b04438804516021d2427481c3047608b4166892d143508b67a887110bca0d6c504826d13ce03141168ab70ca21722166c79b0a2a1f24005872a84db1ad47a8897515d608244bf8a4d1dc625cc4a48c2b152e24942f2871104d60fb41e18b0f076a0dfc0e1422d9ea225cc4a4897f12ea2bac5268ee30e2217941ad8a090d6a08246158a5f124a08b458781dd06fe285c3b28ba904b309640e1422d818a0fe413689c7045a2692136c6b51ea225d4575820912e62524615897b120224942f2871107021d6c43887bb04b2161c0e1423188e634b20abc47302ad08263888bd6819f07d41048c1a818b1c442fb882b0fca25cc4a48c2b0d6a144c3778353124a23e411884ed12ea2bac0678171000a03120e1c5130dde0d4c0ed8ecb115e169c04685d103a61612062c7110bee20ac3f28973129230ac35a85130dde0d4c49288f9046213cc276897515d6033c0b8875310e2096476585a7038603142e842318d6a1c442fb882b0fca25cc4ba8aeb124a1b54368826104da1d4c3b382cd0462241c28988f88463081c2fb882b0fca25f4481885d04610b3e1aa8862859b1ad438885f710561f944ba8aeb0da21b54188830d04b209b41308973129225f44818b1107f2144c16542a386a20a8a165c1db1d7e218445742ab8cb2388a0ddc88b10023d4c3eb82690785062612f8f0681b3084c66f400d90321fb42fd88dc8013003400440cd81a2040c74e87b2801b12144fd4009801228045048ab1031603340dd81890376003450489d910620aac06c8a190cbe2a743a48831103217242e284e90baa287c641897505962bac5f589e2859725d45758a150e160b5a06cc9d90556276440c88311432040c54e87490f2a1d0c4c789e701a20b2c1f989a301b22662165c2cb0bc203a2165c9ed13321c2c13588830bf629e2155c9e7150e140462d82ab01a2197c2f08c8d05b6154449b89f085571d146ea8279161106ee5048b711412043c10889d9153a1d247208e511225003650484ff001a2ac40dd89d915622064506899b0bd213fc2a6865f0bfe0b2c49685c3153a146c4ee89f701a21d244fa83f3108628dc16741bb825606261bb89dc8257197c166400d89fe)))) (q (q (q (ReplayFast.packedGroup 6 0x27c40138063837634d47a98269060901161d98e430fea316405f8bfa807b0f2c61d8044807317a41f987ad007a282400080e713f600e44e58ae514361e944bf8975152e092c5d189b11372011612e8043804e27c201cc03d14120fcc01c8a15008628d44ba86fb0605010e1f98a15013228043928593000227ec1d3883501ce2e8c0d6826b0746286a01cc03d141200044fd83a701ce010c01c8043007a28241f98a3512ea2f42021c04313e21c8401e8a09000227ec1d3883501ce17a41f98a010b26091c3e787490efa1dc450d8cdd0f561b1c1b289b90c7630f453b824f05ba2a52021c03d141200044fd83a701ce17a41f983b313622a544678bb714ca04f402182470e921df450d86b90b4218dc2cf811d05ce1ff4620404387e600f450489b1146a25d45e88a00807b0fcc0508a01008a2854021803d13f603dc4f883b300c609041e24063906a28044f884f513960e9c3908143025a034406f89b90ca6312c5c58063036e020c04885990fa21f3c3b887aa8287164418d40638e422e2c031817702e6003c13c861480c7194c3908b8b18960e9c41a85c90286186c0bd8647001e166413c809500c62c1a0a1c721106a19ec74686af0ee2166470a817881ef00f44fd883501ee034406f89b90ca6312c23581b902ea127448286c681ef00f44fd8043008a28540508a010bd20fcc3cc89cb074e090401c40d9874e1c8420183bf029100e62f483f30796093c01c8bb712fa172a01ccbd90286272c01c8403082500f602180a1140217a41f9803316b20de40d087e906fe0dbc4bf8a4d10b2130401e8b9507e600cc3f4897f152e07440d882a48087011450a80a1140217a41f987ad05520a8c4fd803316b21fa41b5897312fe25245268a9710b2130401e804301a2037c4dc816d143603dc4f8833101b103de1f984c1068e03543d687c119aa2f1c1c181b101ed0366329811507c2036419b82b1001e01f419e42a3808a285415480a114020fcc41a8491030a286c10989b901be0a8c61d83cb13e2093c24e826d1342060c158833885470fcc1204213906a124450d83f30ca6009c4f8821301a230ec120ca3512ea172a109cc4b106a0f3c120807918fd01160508a010bd20fcc36086c312e625fc5398a97008a27ec41a815308d2061450d82131372194c6258333004e0f3c4f8849307661fd42128c3a8427037c1cb41538e220fcc308826b02fa27c45458a1b08da1d242504045814228041f986c312fe29342f4803316b21304022849300660fcc361897f10b21eb402180d101be26e4329816d14363a244f8833107c20eb4702821301b21544158807f02a5010e1a38bd902860894021838a8483312c19981be835b20d41f98c3b072e27c44dc846b038902862d485e907e6066450a80a10a2a1bdc39287eb139625fc4ba8265152e2bac0d640a1833228542c985e907e6028415184e90482286c0128cbf06d209ac15642418142066450a85ff0b2617a41f9833b12fe25d45268a9714be0e4c06f89b9048227ec40f8e89098235cc17689f0872721642f483f3028600e429f433b8332107450a42a38bfe14da050c199142a17fc2c985e907e61eb437d86b50a7e14dc3f5803909d23d1c4b9897f055a1cbc4a48a9710b2099412d826f04d603540a189cb1cae295442083930676257c46288ab0cf2091c1518819014227ea1cbca1507e60f2c061851704ca0e5c20189ca895f209468f83b30fea2e0462e8c59017e390a255ca3501aa209451a8a5f14ea09da254c16d1435129e28e87d084ef372470082768237115c08d42ed89260bb224fc22b11a10d26047897514be25fc54b843b100618d44dc833308fa11ac4f380cb13e101ce03984e4829727ec4d380291395028637d87e712fe293435a84bf02960d240508d4c8547396415186f089371c8470441518656112c4098e2b02a10c2613d8f28805f0c2401744919d762762058c0b113b109b613689d880130c2400442ab855627620abc15713b1009e01389d8891f34fc4ec448d923a27621cbc39713b1020604089d887730ee44ec448995f2276203bc07713b106ae0d589d8890f3ac44ec448395122762240c49f13b1015e02b89d8806f00dc4ec42198432276223dcf0313b10e261c489d888ef368c4ec447599ce2762239caf513b10bb617689d885670acc4ec4471984a2762237cc6b13b111a66f189d888bb2d144ec444b99562762224cca513b1111666289d8888333844ec443395ba2762218cc2d13b1109e60289d88847388c4ec429586120a52210c52b13b1107e59389d880a301444ec42eb85d6276220dca0f13b1022e04589d885ab0b544ec44199c322762038c07113b1105e76789d8882b39844ec44119aaa27621c8c39113b1103e4d689d8881b323c4ec43ff9db227621f3cb2513b1054e0a989d8822b04544ec43e3957a27621f0cdf713b10f7e42289d887bb33bc4ec43d59b0627621e8cb8f13b10f3e36489d8879b2f8c4ec4007800e2762196c32d13b10f264c489d8878326744ec43bd930627621d8c9eb13b10eb650589d8875322444ec43a5894e27621d1cb1d13b10e8665a89d880f301e44ec438f871e27621c6c38d13b10216184808485ef0bdc4ec439d8ef6276203ec07d13b10bd617a89d8873712344ec439987322762041c30901050e5618483ac867b0cf44ec407f80fe) (ReplayFast.packedGroup 6 0x28243d6803913ce00142fd8041013e01b44ba8a5f017e01c450a876b01ba10ec19788070c6a26e206ec041055200e44f387ad000a17ec04f897f10b2002c4e583fb01ba121c007841f0962034438f8d8d1401037607e8af080e31eb401c89e70016272c1fd80050bf6010404f897f10b225f449c806d141202fc4ba8aeb116e293438980dd0cea01c40b989fa8223044407e845d001d01c600589cb07f612d466589b91a662aac19783e300e2110c249800f119627c206ec00b13961a3c53e868b13721874197810f0b9213a406e8e0f0282011c61840dd8016272c08e811f08ee0f5c4fd824f1996335c4e740bf8f5a00e44f380050bf6010404f897f10b201b42a4895512ea2bac00589cb07f6286c3b6816d071226e450a80dd0e26331c0b88a46813f002c4e583fb011e286c17f8ae514120e242418a15103226a2036c0050bf600e44f3800b139601b450d87a5103a18844be8939144501b602080050bf600e44f3800b13960fec3d6816d05fe2b944dc8a090712120c50a88190e261fb44be89391449010601c89e70016272c0368a15013e286c3d2897f149a02fc4fd8041195a26e2037c3fd0215010601c89e70016272c04f8a1b0f4a25f449c897514be25fc44d8005103a17ec31a8461058e340468e8d35100e1564020837b06da0c3c55981cf032d0106002809f143600e44f3800b13961e944ba8a4b0c6a297c40e846110061f545fb8a09100e17ec4be8939058e156469a8d1d107e24443a4897f116e01bc0368a1507f61eb438481431402163438f85010082093c374414387f62f6473580d304a1027e01c89e700da285400285fb0016272c1fd87ad02da06544dc845506f21c24600406f80da2854002803913ce002c4e583fb0f5a22345db88ed12fa023c50d816d032a26e441584551dc101b6002803913ce002c4e583fb00da2edc4be8b4080db01bc3b28a1b000a17ec01c89e7028601b442a897b013d050e01c89e700de1d9450d816d137200143d687530ece002c4e583fb0bf6037457282610e26027c4bf897512fa2bac49c88b70082050c5804171823a034c09e41438042208c47986230ce21a2204fc00b13960fec5a0406f8072279c00589cb000a17ec477406d8016272c1fd804717b2384c068822913f5001601c89e70016272c0368a1b0f4a05c44bf8a4d017e27ec41a8005190e27c2002c03913ce002c4e5806d14361e944ba8a5f15d625fc42c8171028626e4230809f0fea01bc50a8765100a18f4314800480df01b450d87f500de00e44f3800b139605c43d2897f149a02fc4fd897514be22dc44d885912e629cc0a189b908c2027c1fd812d033228044b8804717b203740a080d101a605d430e83d9100a1cbc3b4817702de065c18783131cd505de38e83fb04a2291c0208e6b03960db455941758332280441a800b13960fec1fe8e79135e093c13f8daf1cd617241b586db094d01be01c89e70016272c0368a1b02e21e944bf8a4d017e27ec4ba8a5f15d621640a189b908c2027c0968749100a187431e8629000a28540cc8a0112e22f6406885c90dba39e2002c5a907f61c4c1308005182e1b5c484885f0bd203740108cf701a62f62036c171028626e401c89e7013e002c4e583fb125a08c4328830719da34b44f88b8d142a1d243c18773087627ec13085510c1601b44a38eaa80db0de452688c1097a01b418e8317092e125460d806f05d2241a0b8c03913ce027c0b88a1b125a0bfc69641718072279c04f817102e70cac12183dd022203f413d800e82e327ec2f4803913ce002c4e5881f07f61e944bf8a4d028626e422c84c5013e002c4e58373103e1e944bf8a4d08b2229c4ba8a5f1a3a0fec51e87ad02e62e5442787f502e22e44400863d05a21d443998a1503321f1c5004173892625fc42c8a4d0016272c66a822513e2069c068835d14020ec42ff83d90b89050e01c89e7013e002c4e583fb0ca605b40878a1b0f4a25fc2f48a4d16e227ec05f841907aa28542e4824f09d20ab205fc81f08ae3b8a04fc03913ce282400089fb106a027c32089b8813f00e44f380998016272c3d68ae51436018e3d289751496119201cc0390876041c50d802502da26e422d8369102100e61f987ad0bd200e404c89cb017e286c6bb8a99013e26e44bf8a09152e216406a814313f6351c54c897514be25fc54b881d058a1eb4031802713e2390c62c8bfb0c6230d43a88a1505aa05ca031c81d00c505ce54c897d127225d452f897f152e20745008273029234d47a9829682931c841d3841b045a0ccc15485070936001c19c859b06c21f2a0a1c3f30bd200e405f8a1b153225fc54b80d512fa24e44ba8a5f10b2293404c881d13962d6418c84ab176628540718721028608b415486e0828734d47a984fa817f00e42f483f302da26e406f80bf13f620ac5a38d6112fe2a5c42c8bb2817f05b44dc8099139600e42f480f7119e02fc5328b37141103de39f804d13e102fe1f98a3512ea1fac37d8a150efa375c050c5cb1401026601c85e907e61eb404c8a1b02da26e406f80a1032a285413285ad168102864158b5906f22eac10c83b313e102661f98d77153220744b9897f12ea25f41628a73149a2a5c42c8a5f1272020c4fd8b5906320dcc1c18f39095e130c42589150c6207540d38ca081070fcc06a8d771372207401e80e3008a)) (q (ReplayFast.packedGroup 6 0x1c4c40e85fb00c61fcc5ad8765004e27c40368a090b42242c09a8cb30d9e0aec69182bf068a306a036c20713f607ec5b889b880c727ec3d2897512e601044f38713103a17ec03687650166018a036ca5f149627ec01389f10fea01b4504862d16f62da478288b3054e21341228ab280db2dc44fd406396e22822020c7a512ea297c4bf8a9712e629cc1fd881d0bf6041c1628082807700e450d80050076285403689cb07f61c4c3d2897f12ea2a5c575804113f6018c4f3810704ca34341e58bfb0eca037c4f880271371018e0028039143600ec03689cb008227ec3d28975142a07a4031861d00e2019e41a871307fa321c1888d8b04c21d9452d4063800a00e450d803b00da272c02089fb106a1e944ba8a5f12fe22dc54b897314e628541fd81e900ce26e40f581f700c628241cf8a01008e27ec0f483fd0622023453040638072286c03680631395019e0028039143600ec03689cb00ce01063d2897f152e0fec50a81e90002207c0fc8041141226e403980bf13ce17a4185832f016206fc2e4807f05fa0c22036c03b142a00e450d800503d20a044f383f300da27ec0fc8041086e01ce4dc80011412207c1f9897f12ea3a2454b8a5f13e235cc1f08115066210cc6e9406d874e20d401c8a1b0502279c08383f30076285400281e9025a071420184e5028e1274500897113e205f4361833312fe2cb44dc403b825a01cc5048199010227ec01d89cb074e03640498c7e807702044fd88350072286c00281e907f61e944bf8a97010a26e401d89e701be30ec4b589f1093a09b201dc12d00e628240cc897107f62804023803914361e944bf8859000a07a401d808113f61c7404289b9013207dc0f5897514be22dc54b897314e60ff4188808d178a01b204cc0d3027d023623089fb106a07a41b5836d109602344278d5311ce279c24c83fd190e13944f884a518fe1fd42cc86af0cf6182c3aa8805031e18f407982e915650216002807314120664500812d12e202044fd803914361e944bf88b710b22a5c4b9892507f6062c65689e7020e084c0428ac504ba04bc3ee83410392173a040c12d00e628240cc8971140200ec00283f903f226e404089cb0f4a011c4bf897d152e240c04c85c9017f0344086810f01f6279c07f800e81330664500871d09d20264290409f822a27c204cc1991bbd020600283f9025a01cc504819912e200ec01c8a1b0f5a0a044f381071a2225fc54b8099049e30e406880810b910266390800500e628240cc803914361eb4372808189d204b44b883f90502279c688897d120625d452f8973020e07c4101881f14021c1c28981050a4204cc17140738072286c04080730132279c1f98707075d01ce040800113f620d401c8a1b000a07a450085930e3e11945258975011e01cc4e54081800227ec41a8039143600140f489b90102280403885930e3e279c1f9810701ce01cc4e587a5146e00f2039c3a7080601ca040c9b9000227ec01c8a1b025a145404089e707e6039c1208085820e30ec01e89f11396127406c40818002019e03889fa8077019c50480391436001402089fb0076279c00589cb0f4a25d4525807108ca26e2038c8350c8101b645b800b1396302452a82bd0542212a033c005008227ec01d89e70016272c3d2897f116e0fec0cc83d914021dc4023871d00ce0dac15f824f00e1019e002804113f620d401d89e70016272c3d2897f116e25f4481864307b20664500812d12e201b43b881e900ce01c637385bf1cf1019e3278653001604b4147829304fe1b6c0428067001e03f41fe85c709ca1a5c05c8c7e80db1c74023877107f618545c3824f09d239ac73d8524808300040fc8359141100ee1f98039143612b40648a090332194c1ec8a01048226e406f80391436041c1f9873f079627c41278081093625ac4e54039800a1eb40b689b903f207ec4fd88dd007228242fa8ae501c2272c00583a713ce0fcc01d8a1509221df41868c5308b6280430e82d880771eb401c8a0915ca272c002816d137207e44fd81fb038a1eb401c8a0915ca272c00589e7000a05b44dc81f913f611b44f886fb01d100e6002816d137207ec0fc88dd13f607a4096865108d20c1c1cf8d2d05ae2e3450a8a010876054c4f340058f5a00e44f3800b139600142fd8041013e25d44be8aeb127201b401d854300e2286c0b682ff15ca26e4504863301ba120c50a88190e261a44469855517d501c6036803b0f5a00e44f380050bf6010404f897d127225d452f8aeb1496002c4e5881d0c621a442ac8555100e1ffc21d87d50b66282406e8a150e26342a036c03913ce0014020806d141202fc50d881d00e102fe39782ff06d2196c40b40718072279c0368a090f5a00142fd8041013e25d452f8aeb0016272c3f88071142a1c4c3a88929116613a430e863518421722038c041000a17ec01c89e70016272c06e870908760cbc1af406d8f5a00e44f380050bf6010404f897514be002c4e5800115ca27ec50d881d0c5a22cc50a828f07b900ee3d6803913ce00142fd8041013e25f449c897514be292c4bf88b710b2002c4e583fb00da2424168885f11be01c40008ae50076286c40e862d0d222da452380bf0ed633c440387ff01c21fd423140bf8c5a20742fd83fb0e2606a412a80f480e30104002803913ce28240388819103a286c17f848280e3) (ReplayFast.packedGroup 6 0x25fc45b837d178a25ec4808859191a205c756878906021eec19185510b1205c45128ba501a203f45dd800f023e08ec03540678016272c4d3800514321c6400689fb000228241c48067137207e42f48c068063002c4e589a7000a286438c800d091a00c44fd80011412019c4dc898503f233b460387890eee25c416085508063002c4e5800514321c641fd800d08fe2e346e7861d0d32196c4dc8e271411003600589cb142a1c4c0188a01012202a44fd847f017613bc07780f5134e0fec5728047001a112c4098e2b0d3215444dc89c30c890036419800d114602ca077ca150062280405d84ef015227ec048800b139603bc40c8ccf0e3620ca077c00b139628541308091017600c450085f109de02a44fd847f0e26204c408861d0e921b5c4a28a650b72034411440bb8122002c50480bb01e6269a05dc091015227ec23f80311402285400589cb000a286405d826106fa22d440c84cd1a5902ee0028a190016272c0188a01008e0fec04880a913f611fc50a8713090620cc006897f12fa216448180b309d202ec09589b881770fec5ef81fb01a22d8449540a9812200c4500800b1396285438983f70102269c4b880050002286450488291b262eb4127826112fe0bfc42c83d701a2043c5ec81f913710246005809113f602ec50d809113f6207c00589cb011e25d452f897f149a00c45008a15000a000450c8a090eae364c1178c57049e26e479e89f08123002c4e58091003e2822048c00b1396286c0478975142a1c4c04883350152102c07a84b308762ae2054ca1b0122002c4e58a15134e0fec06c83351432002c07689ca8123002c4e5808f12ea2bac0188a01142a00144d3840b021203d41dd87d3012220741a483d28123102c41a80838c02127a018c00b1396285404880ff0062286c054808e806300c45048a15012203fc4fd800b139611fc1138083134e0fec0028100810700c450480911c9227ea018c5a901de26e450a809101fe27ec00589cb0e26007c23f8aa30452020c018829501a218bc2f681131d46292c4ba87e51032085426640ef942a024407f89fb0016272c5b88a09003e05b407782b50203286426680ec81ff27ec06c80f5134e001400589cb07f61c4c1fe8aa304520b34146800f01fa28242fa80ff001a1fb4266815081ff08a40688aa3049e0cac4ba8aeb10e21d246b2881681eb0cac20583b881b30cac00589cb07fa007c504811108ed02460058a150122282400080bb807e269a04ac655091d024600589cb07ee02044d38005143220a40768081134e001450c88290016272c1c285a907ee1c4c0488a1b02ca1d5c4bf897512f6293445b8aeb14be24041178c57137227c41f18f3d08e6003c12780bb012a0afa048c081134e001450c88290016272c1fb84ad0e260bfc241883b0bfe194440b848f0e920e742a8816709d234ec35a88d88103002c01f406789160842032ce771429007e50d82af011e25cc4ba892514be036440c8335103a321c002864113e2362c4d389b90fea0854115863b100a0cac0338749142a007c13f8ea11c7a1c7c0688a010be21e8200fc005134e3884115864107fa16a475c800f1cf2020409281630c0a28040328091075616640ac87cd19ba1764522801e81b3286c047897514be0ff406c8a15079a03d44d380050bea28643af8b5313e2119c121810b01a230bc4dc40f587fa2b6c4dc820d13e2119c6c48eb90485036650d808f07fa02a419580d9143200141dc89a681b3286c1fe808f0e2602a44ba8a5f0b521eb43ab80f5137218ec06c832713e217b42fa8085134d03d61958a1b011e25d452f8489004e20dc4f88c4b0fea1ffc30e8003166a040419640a992ea2bac73b403b8e2603d450d808f12fe25d454b8a5f04fa00ec6b989b9015227ea07ac005134e1c4c157816d137203cc4f380250fce25fc4178a4d152e196c32880e10ee6228442b89fa81e700fc60a89fa81df0fdc1fd83f113f6269c4f38101045103b63ad826113f103864f882651b9503762268b0c81b3113452040d3906633b2060cd030f5a085c5fd8e4318b21404127875d0c7e1cb430582eb1d1902f642583db018202f41fb87091d6e0e1410585e1187e173c289868301de0ada05bcb8104c6094c6698cd503c102ce2c185f70a4902c638083810a1902ae2e6863f0aae3a5a04cc20b0236212a00ac25d1bd62dd40d782bf002a0edc09a80f0812b1c643ab87bb198e38b44c087371461024e1fb897f149a07641bc87190345023678c88a51886340c46b8908810b08ac1de408390660ff455180b7052a227a040c401159501ce12983b5182101c64ba8a4b029e0252036c81f07da097c688406983a604a2031c6250c6e0fb41d98d111a1225cc06d80ed18820a0a020c405018e082475784a3071e137a01dc457096500e64018b65100e1fc470583c2800b1eb40028039143600ec10381fb13f626e40318a1500d2272c0208cad13cd01a60318a15000a00ec0fd89b9040e27ec01c8a1b103a07a414089e707e6041c0348a0900da02ac4f8846b006a2c82036c2d50291018e002803b03f626e410389fb0072286c40e85fb00c6272c14089e707e6041c3f4897f12ea2a5c52f80d51ae609dc01380f917f627c2031c039143600ec00281f3040a081c4fd81fb13720fec3d2897512e61eb402089e714be2bac525897f116e))) (q (q (ReplayFast.packedGroup 6 0x9450480211a3e00c43d689d1106e0ccc23740319372002c4f38107007a286402289f108d62f745a48904804b023c4ba8a5f12fe2a5c00589e7020e0fc4056808d08822862010c00b13ce041c1f8808f12fe2a5c01e80d10c020c5200dc9b90016279c08383f1011e25fc54b803d12ea297c157800501ce286450489d117d2340c0138a1513e21fd400d8d1b0181006e1f7823c8033204c6e7865a801b002c4f383f1001a286c00d8a19000a00944d3802112fe2a5c00c8a1504ca00c410a89fb1d8a282401d84828063003450d802112fe2a5c00589e707e20384132843b06c60f2c01d84388033003450d801b143200844bf8a970016279c01283f1050e1df4408861d087600643288a0901d608cc2f883cb1402093c7754019801a286c00d8a19004225fc54b800b13ce0fc43be8025102210ec6a982870c3a1c244be8939120625cc4928005007e282432d872f158228042fb8ed100e6144c47c813b121215f434385230a3e19d400c8d3105c5008600589e707e234ea00dc00d1436002c4f383f10e321f9c4bf8975152e21645258aeb003610ec228844708b627ec4f88445093a01dc4d383b107be003c06f8011003e285416481ab0c3a26fc504401f8016279c06f871907e209946a283c70fb60ed44b786d30daa21343a4874b0eb223ec30585511bca011c31585fb03f6008200dc00b13ce0fc438c87e712ea2bac4bf8a97001a286c00d8a1501da09940708d0d07960d8c3a480eb01be28244d384a1088a0ddc0a6401b8016279c1f887190fce25fc54b8d53116e29340068a1b003627ec6c78eb70062124c76a8cd306a227c446183630761006e0068a1b0016279c1f887190fce25fc45b88c1152e062c00d80cb06fa09744b588c313e2037c14d846d093a263c4d382e5080a0c5c1f280490e9204945cd401b803e002c4f383f10e321f9c4bf8a971aa600e4484800d14361b044a9897b120225f449c889b12e629cc3b7849105be20cc30e85e110ce002c4f381ff003607ec0f789a7109611141ba89f10f6a05bc3fc834f0851011e2f680eb193100e60068a1b0016279c1f887190fce25fc4608a970e5e00c44fd80390356124416f8a091066187401f40398016279c065837d04ba1d3c4f8831708da0b944c74031801a286c00589e707e21c643f3897f152e354c45b8a4d02fe363c75b84931daa334c1a889f11186105c1b18c91012a154200fc00b13ce0fc438c87e712fe2a5c6a9891512f6240452685430062285400f89fb02fe363c79683851d6e3b541aa8f130afe1ee2018c3f10e321f9c4ba8aeb04ca2e9c3a586d2803f002c4f383f10e321f9c4bf88c10072003450d801f092200c44198a09007f17b41194031801a286c00589e707e21c643f3897f118200e400f8a971aa625f449c80310b0206ac01f8375070e212c0f786750d1900fe1b385810016279c3f3897b120225f4481897f152e1eec3dc855f0f361d1c17b89f11b96093c2f08e5f1d321404500403986fa09743b040319066034c248874906fa0974759401f8016279c1f887190fce25ec480897515d618e431985610aae157450487bb1e960df41c28a1506ce06ca006c00b13ce0fc4047845f12fe25d454b8a5f041e0abc50c8005134e00344fd8405003e187431a863b106a08ac504839f0105007e00689fb143200144d3808f12ea297c4bf8a970016279c0ae80dd04ba27c41de8183074a3aba006ca190016279c22f808f12ea297c4bf8a4d12e625241f88325142a00341b98cd315e612fc26289f106aa007c40187d30e120b3a00fc00b13ce0fc4047897f152e25cc4a4861d0c7606440c98a0912d61f6c00f400d8016279c1f8845f011e25fc5268f2d143225d452f8a971aa6253c68e889b12e625241928a151daa212c0d784c103da07344f8800d0072242430e863503ce1ccc00f863b1411007e00289a70c0206647958a8d1402003c38e82f5049a2e4c378400d8c7a1592005c00b139600c450d808f12fe2934033800d13f6207c01f89a7000a08bc50c400d8062286c02389a7000a0cd450c800b1396023c4ba8a5f001a0ff406c801f16a628244f88467172e36245578a9e808f011c018800d0016272c205801f14120424300815b0b8e38f4092816080cf019c4dc800b007e2b6c4fd40679372002c4e580311436023c00689a7000a286403389fb00022824049841880cf32b40064047808e27ec1fe8067134e001450c806b008e27ec0188a1b103a002c4e5808f12ea297c006810b137221d445e80e480cf01ac02389fb0816019a035c04713f600c450d881d0016272c047897514be11f4233867f1371011e00589cb0062286c047897f152e293400683f70102269c25a800107ea26e4504828f065e02fc1eb40318062002c023803f13f5019e39a800c808f00c4006847f0f7d00c600589cb134e0fec0028a190e3200c40338833008e01ac4dc862f1c4d01ae033847f00de0032023c0311032002c4e589a7000a286438c83fb00ce20cc2fd87ed12f624044be8939120625fc45b847f001a1b04504838904220df44dc8bc503f6289c0358a01008e24ac2c18bdb0166188c3dd8731038501ae00680670a0201ac32d8e9904fe0a4c00780fd045101ae006850100ce11fc1c482111372269c0028a190062206400589cb0e320fec41985fb0fda25f449c81fb144e) (ReplayFast.packedGroup 6 0x279c22d80150e32008c00d8a088047002c4f383f101d6176c538896a8037002c4f383f10ca233b461187890eee27c42a880cb058228d4500897517cd005600589e707e2116c50a89190bb62824696846d13e20ecc52840118f5a135a006c00b13ce0fbc06f896b146a25d43544009801600cc4f3400781be26e2001c00b13ce00344dc800307d2001c4d38005000228641c2800904ba113c0088a15002a286c3af802300361f5c4008991149a2a5c4608a1d035e229c37c81f1069a026200dc75f173e08e44668a430fe61fc445f898b063a201c2b1863e802b002c4f3844f134e00045048005143200544f882af0e320b8200ac1c11b7a11e43c4855118da381406884931da5004600589e70006003400389a70012001400d8a188013001450c80011412002c4f383e9095a26e40088a15013a00241cd800b13ce0fa45aa80bf13e2029c15940119372004401b89b8802300045048011002a23b45528164802b0004504800b13ce0fa405f8015004a001450c8385006100de0008a09002228d44ba8164806302dc26289f103d20f82011c38507d234cc4758a3514be3ce46818dff052d005600589e7000228240088a1b004a0fa430e84b90ca500461cd8448800f000c0068007002228544dc8025002a002c4f383e9095a19b44bf8975152e297c01c8a1b011a28240818023006200dc4f8403987360bcc1bb82aa806f25d452f800b13ce276c7218a090e92142c0f2403185221eb4157800b13ce103c01b8a1b011a2822012c4ad0016279c21e886d13e2104404540238016279c1f480150cda25fc52689b91b1e124c01189f10662045448d4023802a1c14096800b13ce0fa4336897f152e1f04129826312d20ecc1c28b0f149a363c0e3897b120222dc4b989b90046345c04d80a305561bd478a87b914361d743a686eb0fea1cf4464402387d219b44bf8a4d19a62a5c3e08d8f038e25ec48088b712e6249410580bd09d50046001800d000e00541c2812d0016279c1f484ad13721c3c132809d0736008c21e89f1022a0e841d28b491892029c04b821b00f60ea420685510c3a196432f800f073a0eb4504801109260ddc33682490bda1ec44bf8b4b1ae207d445b80db05e2319c420804b053a3642011c007001a002c4f38003002a04b40118a0904ca1c3c1c283e90cda2e9c587897f12ea293454b88b714fe2bac1e18f190c3e345c0fa8267076a210417840239372002c4f384ad07d20274132870f070a04b41ff83770cda2c3c53f897e802b04b400589e707d212b44dc8a1902da286c436808f12fe25d454b8aeb14be005450a8265174e1c4c6a88d7f07960f0c3698023076a0edc3b184b701e100564dc8a1902da286c047897514be25fc54b897314e612b400589e710da0fa400a8a01004228240818025095e27c4198811516be003c03e8d050721009650484351371008650c800b13ce10b42f882fa802b286415484ad0016279c0b6886d14360fa45608a09085a176c17d40078016279c00183e9001a113c1bc80071436008450c808f12fe25d40568a4d152e22dc52f8a0916ea35cc3eb83b5142a200400a87490e3a2b0450040218016279c4e88a1a800f00344dc816d14321c1400689b9000e28240b68a1900060de400589e7089e097409683e9004228545438a010cda2c3c2f2897f14fe035c44e8d71176207d40ef4021801a26e40b68a190006002c4f3801b87d203b2003c00d000626e40b68a190e0a001a004ca3512ea19b2003c00b13ce26e40b68a1906f204b41f480071af60022003c00b13ce05b450c83e9000e00264bf866c800f0de4227825d07d2293454b88b71b1e13145ba8f191eaa0ae41a88f43019d000e00689b9055e002c4f389fb07e2006c50d848502da286438c87e712e625fc4ba8925152e22dc5258aeb001228240018405043a001c0768baf118628544f8829b0a3624dc5ee849d131e0f942a884e106ae046414f82a1191a23742f0859f0b9e0e5430e85b50cea025c49d8c1a800f27ec10e840515d600245048a4b02da286438c84850016279c1f88027008227c446e83b3000e2854132861f078e2804068843118fe129402d807916c6057a003ca090bda0874202816d14321c64242800b13ce0fc4211861d0d32001c12683d118920494218815f02c6128c2528ea50c0d001e1b3821d090a001c74c8c7f09d235042184003801a26e44fd801b1436002c4f383f102da286438c87e712fe2a5c45b897515d600245048a4b134e039c2fa8021004a009c4f880030766187434c8b050b72093c13284e91d322852012c00d13f6006c50d89b90016279c1f8816d14321c643f3897f152e22dc4ba8aeb00122824242825d01da2ebc3508a1513e2187428d89370319008600689fb0036286c4dc800b13ce0fc40b68a190e321f9c4bf8a97116e25d457580091412121408b802101da2ebc50a89f10a3624dc70685508043045c1a1816d14321c642fa800b13ce039c1f881e917761f9c4bf885912ee312c4be893912ea292c01389f107662c14132888f142a021c30e8422801305b450c871913f6121400589e707e216a432f8009004212144d3800b13ce009c4f883b302da28641f88449142a09941e18157078d008610e8103075231fc218401b8016279c1f889b90ff6023c083897312fe25d45398a9714be006c4d38405043a)) (q (ReplayFast.packedGroup 6 0x176c00d891912b5007e00189cb001a013402989fa803726e47418b3e802b001450c800b13ce0034004870b0c2625d4575801517460f0c686832114120ecc3a48651082a27c200ac0090016279c00180051432184c4ba8aeb0e1600344e5843b03ae27ec21e800108a2357c4f88a0913720e84159822300f236a2008c003000a286450a800d1396002c4f3826b002a10ec0eb89fb087a000422889f1141226e41d0801100ba088c2ca835300f202e200ac5e90016279c50a826f04d6096c00180051432003400489cb0e16184c4bf897510b22bac00a89b91d060e6c0eb89fb0002282400885ff08e20acc3a485c502ce102406640158016279c00180051432003400489cb01be03dc4fd81f910de067c587813d068e1cea008ca150e16002c4f3826b07fe237400880d1021a03ec4b4809f001d004650a800b13ce09ac1cd8651049e004403f8427037e06f41c6887c80230acc2408c70801b002400589e71436041c00689a7000a0fcc50c8011140225c43f4897f12ea2a5c52f80d51a06005450a85b7058624fc07c84ed04e9005600589e71436041c00689a707e6002400889710fd225fc54b80d512ea292c00186c1002a28240c48b5100ea2e8a00ac015001a269c0028a191436002c4f3810700120fcc00889710fd225d452f8d0312fa240c4bf8a9712e624945008717003626e432985a90016279c08380d501a2038c28980ab1006201c62c826913e20e8411183e08037001450c8a1b0016279c08383f30fd225d452f8d0312e624945d5890f0fae1f7440085610301005600689a7000a286450d800b13ce041c00483f3002225c43f4897514be340c4b989251402037c7268bab121e1f740c04011800600344d380051432002c4f383f31436041c00489cb0a2a004450a8723002a26e406f870115860ebc3d9897f12ea28243eb8a9714be1404400869f079500560048a1b001a269c0028a190a2a004450a801513f600045048653087d00560048a1b001a269c0018005143214540088a150016279c1f989cb0806312c561897514be00545a989f1006a061a00ac4030e4608b41cc83331bb631fc26e40118016279c1f9810704e2184c19285b713f626e4307826b0085003600589e71436041c00480031396004c20389fb07da0034302805f0022285419289b9043e0ca46ae81031892282421085db00d9004600189cb001a017c302800b13ce004c4fd83ed080e286c0048c970e462cac5048bc9063e26e4774800e801b003400589e70006272c00989fb07da286c0838009140217943f48d09121e25cc4ba87d70fb60ed4492894914be20042b0802d0a2604140ed85cd0289003600589e70006272c00989fb07da286c083800901a200444f88015140217943f4897f12ea2a5c52f800d142a0c946b989b9043e06741f082c30c3a194c0f18a08801b002c4f380031396004c4fd83ed0012286c00a8a010bca1fa44ba8a5f12e62494068801113e2041c0168513020a003450485d90042318c62188a500d100362038601001a2cf408c85c501120d6200ac0d10016279c00189cb002627ec1f6840714360024302805f0652087c4dc80eb064a282477a8a148023002c4f380031396004c4fd83ed080e286c00483b30022285400a8c970652282410f80af1371005600189cb0012286c00989fb0fea002c4f383ed020e28042f28b910c3a018c2178a088023002c4f383ed020e0c944dc8519043e0ca4500400d80c205a40b180591aad0026006801113e2206400189cb0016279c00489fb1d36075c00989b90876031c4d3800514320fcc39f88cd146a293c4ba801514121944676874900362854135870b1a55006e00589e707e61ddc3c485510582028200ac0031396004c4d3800b13ce0fcc0028a190e0228ca008c8190006272c00589e7001a3674008400d8016279c0068011806627ea006c0031396004c00d89a68007002c4f38003001a004401989fb003e27c40428c650029007e011800b13ce00cc4fd83f10022003440c82af0766007c50d8335011e00140c2897f134e2a5c202822b18760a240688c7f02d2016c24f40238016279c01989fb07e2004400688190baa00544f883b3003e286c19a808f000a06144bf89a71a322a5c30083331876282407589b8803f002c4f383f1018e01042488227134e285450482650e262c1200ac00b13ce00cc4fd83f10022003440c8027010a12740c189b9134e0ec400280df1432135c38c8491044e1fac50a8a0912fe25d454b885914962bac55f801e8023003440c800b13ce1334019881d000a27ec50d8041134d003600689b90022133440e84a8802300344dc800913f6206400889a7000a005426b401b800a135a008c00d137200244fd8c4b10320abc0088a090206194c015860102aa00bc093867b0c3606da008c00d001227ec00589e71032006c6ca8010803726e400ac4851d06204a008c00913f6101400689b90016279c40c80111402135c59889f107e2176c09840119436206426b800b13ce03240d2400d801227ec40c800d134e004450c80150036282438480228037101415786010036286c0478975093e2bac0cc80648037180420282af0ca2096424f40158016279c0088a1907e200344d3800913f6206410a845b04ba207450d870908da27c41d985e11821004600489fb10321eb400884cd0016) (q (ReplayFast.packedGroup 6 0x28541d0822d06a60f02002c0011436002400389fb104a002c4f3810707da178400a800d140225fc4be8a4d127200144dc828b04022bcc4b186350fe209cc1a380a4800b002c4f380090002286c00389fb104a000c4e58011000a269c006897d1206005450085e107da16a40838017142a01540078a190162397c00984e9053227c2007c00313961c8400e8b8b001d004e23a8012802f004400289a70206002c4f380090002286c00389fb104a000c4e5800d12ea297c00a8a01080e0fb40cd8d7313e20f245af83310742003c10d80790752013c2dd8050802b000c4e58011000a269c203800b13ce001c4fd83ed0002286c0048825020e017c64b800d159e28544b98975064a297c4dc834b1ae6040c4f8805700270f2400740058016279c00389fb07da000450d8009104a041c0018005040e17ec52c8a191a2221bc5ac82c512ea0d1c52f84c31a06114a008c0011436002400389fb104a002c4f38a3512ea00361f68b38800f000450d80090006272c00989a7000a2864410800b13ce041c41b85fb07e61fa46bb82c512fe25d44dc8a9714be2dfc06a83330ebe06ea000c007134e001450c800d142a000438580108003003400389a7000a286400489a713f60004504882d142a001400589e7050a0ddc30983ff090625fc4dc8363152e030a006c007134e001400480031396002c4f384cd0bf60fcc3f4897f149a2a5c42c800d1372037c39f89f1009a27ec2288bb2801b002c4f380031396001c4d38005001200341428038801b121405a4007800e002400189cb0016279c00989fb06ee00cc1f685e1168e25fc5268a97001a285464b8a091ac626e401c844f1eaa3c6421589f1167e11e409b400d8016279c00189cb000e004c4fd80090bc20fb45a3897515d625fc54b8a4d00660ddc203800d1372358c504801513e20b6c1b18482802b180c4dc896315e60d1c228805f18ba07b40688aef05f2356c04b8234801b002c4f383ed02da28643858d5f0736204c408839d0d31001e0038a1514021c44004800b13ce00444fd8377018a005c5048015001a286200bc0090016279c1f68ac90e2217dc1ad40158016279c1f68ac912fe2934019848307fe10ec1b189b91cb608fc4f8400d942a002c4f383ed159225f449c8975149600cc50080c50bee05b41b4847b1372203c4f88be5044208fa003ca01001a002400189cb0016279c2fb87070a2600444fd8377006600640da843b12fa240c00389a700aa00544dc816d0cbe040c50c816b0b91005600189cb134e101c004800b13ce1c1c01981b512fe29341f6800d1da20224600896302320744249812115ee221400782ef06ce121a003c00b13ce1c1c01981b512fe216454b8a4d003210ec1f68237000e2eca008c00b13ce002400189cb095a013405a814b13e210ec242800507e60ecc4dc84cd1c3d003600189cb0016279c5048707001a00a402680b5134e27c424280e9137100364fd8513001217ac00589e700660fb45e887071ac60b4c4b9897f12fa25ec4dc8949149a240c480816d0072286422783810b0637844448c4f1cb60dc42af8d14801300544d38011001a005c00488dd00022824328843e801300544d380051432004400680090016279c1f987010fce25fc54b801f13f617a400d401f8006272c00a89a7001a002c00f89e6802f000c00a89a7000a2864008800d0012272c00589e714021c0c00b83f312e21f9c4bf8a97003627ec00fce9b009a030c4dc401b8016279c1f986c1000228243288ced1be20d9c0d081dd13e207e400d4017940200544d380051432003400886c10012002c4f388dd07d600045048bad12e219444bf8df1149a2a5c42c886f003e005c4dc401f934e0004504800b13ce0fac15581a1143a27c424984790382381470d401787d6037c39f819f138a08941a38b94802b003400886c10012000c4e5800b13ce04b400989fb07da007c4ad8701158600544b9897f12fa28244a48a971206194464b8601067e37c45008f2b0bca144c007823b0b82171427480d10a420f2c5d580170fb60b2a00fc00313960044006800b13ce004c4fd83ed003e28640b68287060e1c8409189b90c3a28240168d6c803f002c4f380031396004c4fd801107da00343608701002a28243288c970c0233b46f88a010e920d9c2f2891703ba15ec65140158006272c0088407002627ec00680090016279c00a8a010c0a017c3918b2b0a7a14141f3800f03fa3ba44dc40158006272c00885db0b3e002c4f38009002627ec1f68ac312ea292c4b98949124a1c04096800d0d82144c3c38c631112074c09c80eb1c6e26e474183b5055637c412b8c108023000c4e5800b13ce004400a801307da27ea00ac01100161b8c4f34011942a004451a8975001235d2008c00b13ce285400680090006272c00889a70026101c4fd801513e23174068801f1412176c07587e9137205b410f8a1906521c2c1ad8a00803f19442174015803e00840118a0880232854008801480470034328800313960f24300833f1d15008600f800d06c60e9400189cb009a27ec0048001134e101c03085db0fd225d452580211a962804302805f1aba01c2010c00b13ce034407589b91d060f8200fc00d0006272c00589e704d621ec00a89f1134e01344fd893501a2002c4f380031396003402689fb089e09ac00f8a0901d6) (ReplayFast.packedGroup 1 0x16279c00189cb0012000450d8107000e27ec4128005141218b42eb83ed1dba2db46b181e300da27c43a487571372)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok1798905 : (runProg 6 (evenMask 217) (s1798905,get4 s1798905 0) p1798905).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H3_R1.H1 := by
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
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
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
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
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
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z441 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z451 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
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
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z494 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z559 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z568 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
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
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z668 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z694 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z697 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [5, 29, 45] (by decide))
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
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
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
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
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
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z918 := (m.upC 18 0 [19, 16, 22] (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1034 := (m.upC 20 0 [22, 16, 28] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [29, 5, 53] (by decide))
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
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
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
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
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
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1408 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1448 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1451 := (m.upC 28 0 [29, 30, 60] (by decide))
  have Z1457 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1463 := (m.upC 28 0 [30, 12, 60] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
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
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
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
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1607 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1610 := (m.upC 31 0 [30, 29, 63] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1616 := (m.upC 31 0 [30, 15, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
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
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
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
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2130 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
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
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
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
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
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
  have Z2506 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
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
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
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
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2772 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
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
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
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
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3069 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3071 := (m.upC 59 0 [63, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3281 := (m.upC 63 0 [59, 55, 47] (by decide))
  have Z3282 := (m.upC 63 0 [59, 55, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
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
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3479 := (m.bitC 16 1 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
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
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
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
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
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
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3937 := (m.pairC 2 0 62 0 (by decide))
  have Z3938 := (m.pairC 2 1 62 0 (by decide))
  have Z3940 := (m.pairC 11 0 19 0 (by decide))
  have Z3942 := (m.pairC 11 0 25 0 (by decide))
  have Z3944 := (m.pairC 11 0 28 0 (by decide))
  have Z3945 := (m.pairC 11 0 31 0 (by decide))
  have Z3948 := (m.pairC 11 0 35 0 (by decide))
  have Z3951 := (m.pairC 11 0 41 0 (by decide))
  have Z3953 := (m.pairC 11 0 47 0 (by decide))
  have Z3954 := (m.pairC 11 0 49 0 (by decide))
  have Z3956 := (m.pairC 11 0 55 0 (by decide))
  have Z3959 := (m.pairC 11 0 62 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
  have Z3964 := (m.pairC 13 0 28 0 (by decide))
  have Z3965 := (m.pairC 13 0 31 0 (by decide))
  have Z3971 := (m.pairC 13 0 41 0 (by decide))
  have Z3973 := (m.pairC 13 0 47 0 (by decide))
  have Z3974 := (m.pairC 13 0 49 0 (by decide))
  have Z3976 := (m.pairC 13 0 55 0 (by decide))
  have Z3978 := (m.pairC 13 0 61 0 (by decide))
  have Z3979 := (m.pairC 13 0 62 0 (by decide))
  have Z3980 := (m.pairC 19 0 21 0 (by decide))
  have Z3981 := (m.pairC 19 0 25 0 (by decide))
  have Z3983 := (m.pairC 19 0 28 0 (by decide))
  have Z3984 := (m.pairC 19 0 31 0 (by decide))
  have Z3992 := (m.pairC 19 0 47 0 (by decide))
  have Z3993 := (m.pairC 19 0 49 0 (by decide))
  have Z3995 := (m.pairC 19 0 55 0 (by decide))
  have Z3997 := (m.pairC 19 0 61 0 (by decide))
  have Z3998 := (m.pairC 19 0 62 0 (by decide))
  have Z3999 := (m.pairC 21 0 25 0 (by decide))
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
  have Z4002 := (m.pairC 21 0 31 0 (by decide))
  have Z4008 := (m.pairC 21 0 41 0 (by decide))
  have Z4011 := (m.pairC 21 0 49 0 (by decide))
  have Z4013 := (m.pairC 21 0 55 0 (by decide))
  have Z4016 := (m.pairC 21 0 62 0 (by decide))
  have Z4018 := (m.pairC 25 0 28 0 (by decide))
  have Z4019 := (m.pairC 25 0 31 0 (by decide))
  have Z4022 := (m.pairC 25 0 35 0 (by decide))
  have Z4025 := (m.pairC 25 0 41 0 (by decide))
  have Z4028 := (m.pairC 25 0 49 0 (by decide))
  have Z4030 := (m.pairC 25 0 55 0 (by decide))
  have Z4033 := (m.pairC 25 0 62 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4058 := (m.pairC 28 0 47 0 (by decide))
  have Z4059 := (m.pairC 28 0 49 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4064 := (m.pairC 28 0 62 0 (by decide))
  have Z4070 := (m.pairC 31 0 41 0 (by decide))
  have Z4073 := (m.pairC 31 0 49 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4105 := (m.pairC 35 0 41 0 (by decide))
  have Z4108 := (m.pairC 35 0 49 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4130 := (m.pairC 38 0 62 0 (by decide))
  have Z4131 := (m.pairC 38 1 62 0 (by decide))
  have Z4133 := (m.pairC 41 0 47 0 (by decide))
  have Z4134 := (m.pairC 41 0 49 0 (by decide))
  have Z4136 := (m.pairC 41 0 55 0 (by decide))
  have Z4139 := (m.pairC 41 0 62 0 (by decide))
  have Z4146 := (m.pairC 42 0 62 0 (by decide))
  have Z4149 := (m.pairC 47 0 55 0 (by decide))
  have Z4151 := (m.pairC 47 0 61 0 (by decide))
  have Z4152 := (m.pairC 47 0 62 0 (by decide))
  have Z4154 := (m.pairC 49 0 55 0 (by decide))
  have Z4156 := (m.pairC 49 0 61 0 (by decide))
  have Z4157 := (m.pairC 49 0 62 0 (by decide))
  have Z4161 := (m.pairC 50 0 62 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h58 h63 h91 h123
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u123 := posOk (f:=f) (i:=123) ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mpr h123)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u27 := (R u91 Z1341 91)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u122 := (R u123 (R u121 Z2930 121) 123)
  have u125 := (R u123 (R u121 Z2935 121) 123)
  have u113 := (R u123 (R u121 Z2936 121) 123)
  have u105 := (R u123 (R u121 Z2937 121) 123)
  have u89 := (R u123 (R u121 Z2938 121) 123)
  have u59 := (R u123 Z2999 123)
  have u124 := (R u123 (R u121 (R u91 Z3029 91) 121) 123)
  have u127 := (R u123 (R u121 (R u91 Z3038 91) 121) 123)
  have u115 := (R u123 (R u121 (R u91 Z3040 91) 121) 123)
  have u107 := (R u123 (R u121 (R u91 Z3041 91) 121) 123)
  have u5 := Z3893
  have u69 := Z3894
  have u3 := (R (R Z3937 u63 63) u127 127)
  have u67 := (R (R Z3938 u63 63) u127 127)
  have u33 := (R (R Z4101 u63 63) u127 127)
  have u97 := (R (R Z4102 u63 63) u127 127)
  have u39 := (R (R Z4130 u63 63) u127 127)
  have u103 := (R (R Z4131 u63 63) u127 127)
  have u43 := (R (R (R Z4146 u63 63) u107 107) u127 127)
  have u51 := (R (R (R Z4161 u63 63) u115 115) u127 127)
  have u60 := (R (R (R Z4166 u63 63) u124 124) u127 127)
  have u99 := (R (R (R (R (R Z1817 u67 67) u97 97) u103 103) u107 107) u115 115)
  have good : Claims4 f s1798905 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z3180 u58 58),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z774,(R (R Z4113 u63 63) u127 127),Z774,Z774⟩,(R u91 Z1423 91),Z2262⟩,⟨⟨(R Z295 u69 69),Z3422,(R Z295 u69 69),(R Z295 u69 69)⟩,Z901,Z1540,Z2439⟩,⟨⟨Z478,Z3656,Z478,Z478⟩,(R Z1072 u69 69),Z1752,(R u60 (R u51 Z2652 51) 60)⟩,⟨⟨Z638,Z3866,Z638,Z638⟩,Z1197,Z2025,Z2792⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3278,(R u1 Z44 1),(R u1 Z44 1)⟩,Z798,Z1468,Z2332⟩,⟨⟨(R u7 Z342 7),Z3475,(R u7 Z342 7),(R u7 Z342 7)⟩,(R u51 Z924 51),Z1582,Z2477⟩,⟨⟨(R (R Z514 u3 3) u27 27),Z3713,(R (R Z514 u3 3) u27 27),(R (R Z514 u3 3) u27 27)⟩,Z1104,Z1842,Z2686⟩,⟨⟨Z682,Z3953,Z682,Z682⟩,Z1223,(R u57 Z2070 57),(R u51 Z2813 51)⟩⟩,⟨⟨⟨Z158,Z3319,Z158,Z158⟩,(R u1 Z821 1),Z1503,Z2353⟩,⟨⟨(R u1 Z396 1),Z3534,(R u1 Z396 1),(R u1 Z396 1)⟩,Z997,Z1629,Z2541⟩,⟨⟨Z571,Z3778,Z571,Z571⟩,Z1128,Z1870,(R u101 Z2729 101)⟩,⟨⟨Z705,Z3984,Z705,Z705⟩,Z1305,(R (R Z2164 u105 105) u122 122),Z2899⟩⟩,⟨⟨⟨(R Z188 u67 67),Z3357,(R Z188 u67 67),(R Z188 u67 67)⟩,Z877,Z1520,Z2375⟩,⟨⟨Z453,Z3608,Z453,Z453⟩,Z1021,Z1655,(R (R Z2589 u113 113) u122 122)⟩,⟨⟨Z594,Z3827,Z594,Z594⟩,(R u71 Z1171 71),(R u37 Z1913 37),Z2769⟩,⟨⟨(R u71 Z748 71),Z4025,(R u71 Z748 71),(R u71 Z748 71)⟩,(R u123 (R u91 Z1386 91) 123),(R u60 (R u43 Z2229 43) 60),(R u60 Z3069 60)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3198,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z778,(R (R Z4139 u63 63) u127 127),Z778,Z778⟩,Z1431,(R (R Z2274 u107 107) u124 124)⟩,⟨⟨(R u7 Z305 7),Z3432,(R u7 Z305 7),(R u7 Z305 7)⟩,Z905,Z1544,Z2457⟩,⟨⟨Z482,Z3665,Z482,Z482⟩,Z1076,Z1756,(R u60 (R u51 Z2656 51) 60)⟩,⟨⟨(R Z651 u69 69),Z3875,(R Z651 u69 69),(R Z651 u69 69)⟩,Z1202,Z2031,Z2796⟩⟩,⟨⟨⟨(R u65 Z64 65),(R u60 Z3282 60),(R u65 Z64 65),(R u65 Z64 65)⟩,Z802,Z1472,Z2339⟩,⟨⟨(R u71 Z363 71),Z3495,(R u71 Z363 71),(R u71 Z363 71)⟩,(R u91 Z948 91),(R u91 Z1591 91),Z2482⟩,⟨⟨(R u91 Z531 91),Z3722,(R u91 Z531 91),(R u91 Z531 91)⟩,Z1109,Z1857,(R (R Z2695 u115 115) u124 124)⟩,⟨⟨Z693,Z3961,Z693,Z693⟩,Z1227,Z2117,(R (R (R Z2857 u103 103) u115 115) u127 127)⟩⟩,⟨⟨⟨(R Z162 u3 3),Z3324,(R Z162 u3 3),(R Z162 u3 3)⟩,(R u65 Z843 65),Z1507,Z2361⟩,⟨⟨(R u65 Z415 65),Z3564,(R u65 Z415 65),(R u65 Z415 65)⟩,Z1003,Z1636,Z2551⟩,⟨⟨Z576,Z3784,Z576,Z576⟩,(R u7 Z1139 7),(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u39 39),Z2753⟩,⟨⟨(R u7 Z714 7),Z3997,(R u7 Z714 7),(R u7 Z714 7)⟩,(R Z1313 u58 58),(R (R Z2168 u105 105) u122 122),Z2907⟩⟩,⟨⟨⟨(R Z192 u67 67),Z3380,(R Z192 u67 67),(R Z192 u67 67)⟩,Z881,Z1528,Z2379⟩,⟨⟨Z457,Z3613,Z457,Z457⟩,Z1032,Z1712,(R Z2593 u122 122)⟩,⟨⟨Z598,Z3833,Z598,Z598⟩,Z1177,(R u101 Z1933 101),Z2773⟩,⟨⟨Z758,Z4050,Z758,Z758⟩,Z1405,(R u60 (R u43 Z2233 43) 60),(R u60 (R (R Z3075 u58 58) u59 59) 60)⟩⟩⟩,⟨⟨⟨⟨Z35,(R (R Z3206 u122 122) u125 125),Z35,Z35⟩,⟨Z787,Z4154,Z787,Z787⟩,(R Z1446 u124 124),(R u37 Z2285 37)⟩,⟨⟨(R u71 Z321 71),Z3439,(R u71 Z321 71),(R u71 Z321 71)⟩,Z909,Z1551,Z2461⟩,⟨⟨Z486,Z3689,Z486,Z486⟩,Z1094,(R Z1763 u97 97),(R u60 Z2661 60)⟩,⟨⟨Z665,Z3879,Z665,Z665⟩,Z1212,Z2051,Z2800⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3305,(R u65 Z69 65),(R u65 Z69 65)⟩,Z806,(R (R Z1495 u89 89) u125 125),Z2343⟩,⟨⟨(R u71 Z367 71),Z3506,(R u71 Z367 71),(R u71 Z367 71)⟩,Z976,Z1608,Z2486⟩,⟨⟨Z548,Z3753,Z548,Z548⟩,Z1119,Z1861,(R u37 Z2703 37)⟩,⟨⟨Z697,Z3973,Z697,Z697⟩,Z1233,Z2135,Z2875⟩⟩,⟨⟨⟨Z179,Z3331,Z179,Z179⟩,Z865,Z1512,Z2367⟩,⟨⟨Z440,Z3570,Z440,Z440⟩,Z1010,Z1642,(R Z2562 u58 58)⟩,⟨⟨Z583,Z3811,Z583,Z583⟩,(R u7 Z1146 7),(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u103 103),Z2758⟩,⟨⟨(R u7 Z722 7),Z4002,(R u7 Z722 7),(R u7 Z722 7)⟩,(R (R Z1336 u89 89) u122 122),(R (R u43 Z2194 43) u59 59),Z2911⟩⟩,⟨⟨⟨(R Z269 u5 5),Z3386,(R Z269 u5 5),(R Z269 u5 5)⟩,Z887,Z1532,(R u43 Z2383 43)⟩,⟨⟨Z462,Z3619,Z462,Z462⟩,Z1050,Z1727,(R (R u51 Z2616 51) u59 59)⟩,⟨⟨(R Z621 u5 5),Z3854,(R Z621 u5 5),(R Z621 u5 5)⟩,Z1186,(R u101 Z1938 101),Z2780⟩,⟨⟨Z764,(R (R Z4064 u63 63) u127 127),Z764,Z764⟩,(R u60 Z1409 60),(R u60 Z2237 60),(R u57 Z3110 57)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z3264,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z794,(R (R Z4164 u63 63) u127 127),Z794,Z794⟩,Z1451,(R u101 Z2311 101)⟩,⟨⟨(R u7 Z335 7),Z3454,(R u7 Z335 7),(R u7 Z335 7)⟩,Z915,(R (R Z1578 u27 27) u63 63),Z2473⟩,⟨⟨Z493,Z3707,Z493,Z493⟩,Z1099,Z1830,(R u60 Z2665 60)⟩,⟨⟨Z678,Z3944,Z678,Z678⟩,Z1219,Z2057,Z2805⟩⟩,⟨⟨⟨Z141,(R (R Z3312 u124 124) u127 127),Z141,Z141⟩,Z810,(R (R Z1499 u89 89) u125 125),Z2347⟩,⟨⟨Z386,Z3521,Z386,Z386⟩,Z992,Z1614,(R u57 Z2497 57)⟩,⟨⟨Z564,Z3762,Z564,Z564⟩,Z1124,(R Z1866 u99 99),(R u37 Z2714 37)⟩,⟨⟨Z701,(R (R Z3979 u63 63) u127 127),Z701,Z701⟩,(R u57 Z1253 57),(R Z2143 u58 58),Z2884⟩⟩,⟨⟨⟨Z184,Z3339,Z184,Z184⟩,Z871,Z1516,Z2371⟩,⟨⟨Z446,Z3598,Z446,Z446⟩,Z1017,Z1651,Z2580⟩,⟨⟨Z589,Z3821,Z589,Z589⟩,(R u71 Z1163 71),(R u37 Z1908 37),Z2765⟩,⟨⟨(R u71 Z736 71),(R (R Z4016 u63 63) u127 127),(R u71 Z736 71),(R u71 Z736 71)⟩,(R u123 (R u91 Z1374 91) 123),(R u43 Z2225 43),(R u57 Z2926 57)⟩⟩,⟨⟨⟨Z287,Z3403,Z287,Z287⟩,Z894,Z1536,Z2412⟩,⟨⟨Z472,Z3635,Z472,Z472⟩,Z1060,(R Z1734 u33 33),(R u51 Z2648 51)⟩,⟨⟨Z631,Z3861,Z631,Z631⟩,Z1193,Z1957,Z2786⟩,⟨⟨Z770,Z4077,Z770,Z770⟩,(R u60 Z1413 60),Z2241,(R u57 Z3124 57)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z3181 u58 58),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z775,Z4133,Z775,Z775⟩,(R u91 Z1425 91),Z2264⟩,⟨⟨(R Z296 u69 69),Z3424,(R Z296 u69 69),(R Z296 u69 69)⟩,Z902,Z1541,Z2444⟩,⟨⟨Z479,Z3658,Z479,Z479⟩,(R Z1073 u69 69),Z1753,(R u51 Z2653 51)⟩,⟨⟨Z644,Z3868,Z644,Z644⟩,Z1199,Z2028,Z2793⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3279,(R u1 Z45 1),(R u1 Z45 1)⟩,Z799,Z1469,Z2333⟩,⟨⟨(R u7 Z343 7),Z3477,(R u7 Z343 7),(R u7 Z343 7)⟩,(R (R Z938 u3 3) u27 27),(R u91 Z1584 91),Z2479⟩,⟨⟨Z520,Z3715,Z520,Z520⟩,Z1105,Z1843,Z2689⟩,⟨⟨Z685,Z3954,Z685,Z685⟩,Z1224,(R u57 Z2074 57),(R (R Z2830 u39 39) u63 63)⟩⟩,⟨⟨⟨Z159,Z3321,Z159,Z159⟩,(R u1 Z823 1),Z1504,Z2356⟩,⟨⟨(R u1 Z398 1),Z3545,(R u1 Z398 1),(R u1 Z398 1)⟩,Z999,Z1631,Z2544⟩,⟨⟨Z572,Z3780,Z572,Z572⟩,Z1129,(R u37 Z1875 37),(R u101 Z2736 101)⟩,⟨⟨(R u7 Z707 7),Z3992,(R u7 Z707 7),(R u7 Z707 7)⟩,(R Z1310 u58 58),(R Z2165 u105 105),Z2902⟩⟩,⟨⟨⟨(R Z189 u67 67),Z3359,(R Z189 u67 67),(R Z189 u67 67)⟩,Z878,Z1521,Z2376⟩,⟨⟨Z454,Z3609,Z454,Z454⟩,Z1022,Z1656,(R Z2590 u113 113)⟩,⟨⟨Z595,Z3828,Z595,Z595⟩,(R u71 Z1172 71),(R u37 Z1914 37),Z2770⟩,⟨⟨(R u71 Z749 71),Z4028,(R u71 Z749 71),(R u71 Z749 71)⟩,(R u123 (R u91 Z1387 91) 123),(R u43 Z2230 43),(R u60 Z3071 60)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3199,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z780,Z4149,Z780,Z780⟩,Z1432,Z2276⟩,⟨⟨(R u7 Z314 7),Z3433,(R u7 Z314 7),(R u7 Z314 7)⟩,Z906,Z1545,Z2458⟩,⟨⟨Z483,Z3666,Z483,Z483⟩,Z1083,Z1758,(R u60 Z2658 60)⟩,⟨⟨Z652,Z3876,Z652,Z652⟩,Z1205,(R Z2033 u39 39),Z2797⟩⟩,⟨⟨⟨(R u65 Z65 65),(R u60 Z3283 60),(R u65 Z65 65),(R u65 Z65 65)⟩,Z803,Z1473,Z2340⟩,⟨⟨(R u71 Z364 71),Z3500,(R u71 Z364 71),(R u71 Z364 71)⟩,(R u91 Z954 91),(R Z1603 u127 127),Z2483⟩,⟨⟨(R (R Z541 u67 67) u107 107),Z3733,(R (R Z541 u67 67) u107 107),(R (R Z541 u67 67) u107 107)⟩,Z1112,Z1858,(R (R Z2697 u115 115) u124 124)⟩,⟨⟨Z694,Z3964,Z694,Z694⟩,Z1228,Z2124,(R (R (R Z2858 u103 103) u115 115) u127 127)⟩⟩,⟨⟨⟨(R Z163 u3 3),Z3325,(R Z163 u3 3),(R Z163 u3 3)⟩,(R u65 Z849 65),Z1509,Z2362⟩,⟨⟨(R u65 Z418 65),Z3566,(R u65 Z418 65),(R u65 Z418 65)⟩,Z1006,Z1638,Z2554⟩,⟨⟨Z577,Z3786,Z577,Z577⟩,(R u7 Z1141 7),(R u101 Z1891 101),Z2754⟩,⟨⟨(R u7 Z716 7),(R (R Z3998 u63 63) u127 127),(R u7 Z716 7),(R u7 Z716 7)⟩,(R Z1314 u58 58),(R u43 Z2183 43),Z2908⟩⟩,⟨⟨⟨Z247,Z3382,Z247,Z247⟩,Z882,Z1529,Z2380⟩,⟨⟨Z459,Z3615,Z459,Z459⟩,Z1034,Z1723,(R u51 Z2607 51)⟩,⟨⟨Z599,Z3835,Z599,Z599⟩,Z1182,(R u101 Z1934 101),Z2776⟩,⟨⟨Z759,Z4058,Z759,Z759⟩,Z1406,Z2234,(R u60 (R (R Z3076 u58 58) u59 59) 60)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),(R (R Z3207 u122 122) u125 125),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z788,Z4156,Z788,Z788⟩,Z1447,(R u37 Z2291 37)⟩,⟨⟨(R u71 Z330 71),Z3443,(R u71 Z330 71),(R u71 Z330 71)⟩,Z910,Z1553,Z2464⟩,⟨⟨Z488,Z3690,Z488,Z488⟩,Z1095,(R u51 (R u43 Z1773 43) 51),(R u60 Z2662 60)⟩,⟨⟨Z668,Z3881,Z668,Z668⟩,Z1213,Z2054,Z2801⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3306,(R u65 Z70 65),(R u65 Z70 65)⟩,Z807,(R (R Z1496 u89 89) u125 125),Z2344⟩,⟨⟨(R u71 Z368 71),Z3509,(R u71 Z368 71),(R u71 Z368 71)⟩,Z982,Z1609,Z2487⟩,⟨⟨Z551,Z3756,Z551,Z551⟩,Z1121,Z1862,(R u37 Z2706 37)⟩,⟨⟨Z698,Z3974,Z698,Z698⟩,(R u57 Z1242 57),(R Z2138 u58 58),Z2880⟩⟩,⟨⟨⟨Z181,Z3333,Z181,Z181⟩,Z866,Z1513,Z2368⟩,⟨⟨Z441,Z3589,Z441,Z441⟩,Z1012,Z1644,(R Z2563 u58 58)⟩,⟨⟨Z586,Z3813,Z586,Z586⟩,(R u7 Z1148 7),Z1905,Z2760⟩,⟨⟨(R u7 Z723 7),Z4008,(R u7 Z723 7),(R u7 Z723 7)⟩,(R (R Z1337 u89 89) u122 122),(R (R u43 Z2195 43) u59 59),(R u57 Z2923 57)⟩⟩,⟨⟨⟨(R Z270 u5 5),Z3388,(R Z270 u5 5),(R Z270 u5 5)⟩,Z889,Z1533,Z2386⟩,⟨⟨Z467,Z3620,Z467,Z467⟩,Z1051,Z1728,(R (R u51 Z2618 51) u59 59)⟩,⟨⟨Z626,Z3858,Z626,Z626⟩,Z1187,(R u101 Z1939 101),Z2781⟩,⟨⟨Z765,Z4070,Z765,Z765⟩,(R u60 Z1410 60),Z2238,(R u57 Z3111 57)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z40 1),(R u60 Z3275 60),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z795,(R (R Z4167 u63 63) u127 127),Z795,Z795⟩,Z1457,(R u101 Z2317 101)⟩,⟨⟨(R u7 Z339 7),Z3458,(R u7 Z339 7),(R u7 Z339 7)⟩,Z917,(R (R Z1579 u27 27) u63 63),Z2474⟩,⟨⟨Z494,Z3708,Z494,Z494⟩,Z1100,Z1831,Z2666⟩,⟨⟨Z679,Z3945,Z679,Z679⟩,Z1220,(R Z2059 u103 103),Z2806⟩⟩,⟨⟨⟨Z155,(R (R Z3315 u124 124) u127 127),Z155,Z155⟩,Z811,Z1500,Z2348⟩,⟨⟨Z387,Z3524,Z387,Z387⟩,Z994,Z1616,(R u57 (R u51 Z2499 51) 57)⟩,⟨⟨Z568,Z3763,Z568,Z568⟩,Z1125,(R Z1867 u99 99),(R u37 Z2716 37)⟩,⟨⟨Z702,Z3980,Z702,Z702⟩,(R u57 Z1254 57),Z2154,Z2885⟩⟩,⟨⟨⟨Z185,Z3351,Z185,Z185⟩,Z873,Z1517,Z2372⟩,⟨⟨Z450,Z3601,Z450,Z450⟩,Z1018,Z1652,Z2583⟩,⟨⟨Z590,Z3823,Z590,Z590⟩,(R u71 Z1165 71),(R u37 Z1909 37),Z2766⟩,⟨⟨(R u71 Z739 71),Z4018,(R u71 Z739 71),(R u71 Z739 71)⟩,(R u123 (R u91 Z1376 91) 123),(R u60 (R u43 Z2226 43) 60),(R u57 Z2927 57)⟩⟩,⟨⟨⟨Z288,Z3408,Z288,Z288⟩,Z895,Z1537,(R (R (R Z2434 u103 103) u107 107) u127 127)⟩,⟨⟨Z473,Z3641,Z473,Z473⟩,Z1064,(R Z1735 u33 33),(R u60 (R u51 Z2649 51) 60)⟩,⟨⟨Z632,Z3862,Z632,Z632⟩,Z1194,Z2011,Z2788⟩,⟨⟨Z771,(R (R Z4078 u63 63) u127 127),Z771,Z771⟩,(R u60 Z1414 60),(R u60 Z2242 60),Z3158⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),(R Z3183 u58 58),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z776,Z4134,Z776,Z776⟩,(R u91 Z1426 91),Z2267⟩,⟨⟨(R Z298 u69 69),Z3425,(R Z298 u69 69),(R Z298 u69 69)⟩,Z903,Z1542,Z2450⟩,⟨⟨Z480,Z3661,Z480,Z480⟩,(R Z1074 u69 69),Z1754,(R u51 Z2654 51)⟩,⟨⟨(R Z647 u69 69),Z3873,(R Z647 u69 69),(R Z647 u69 69)⟩,Z1200,Z2029,Z2794⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3280,(R u65 Z62 65),(R u65 Z62 65)⟩,Z800,Z1470,Z2335⟩,⟨⟨(R u7 Z344 7),Z3479,(R u7 Z344 7),(R u7 Z344 7)⟩,Z944,(R u91 Z1585 91),Z2480⟩,⟨⟨(R u91 Z522 91),Z3716,(R u91 Z522 91),(R u91 Z522 91)⟩,Z1107,Z1844,Z2692⟩,⟨⟨Z690,Z3956,Z690,Z690⟩,Z1225,(R u57 (R u43 Z2076 43) 57),Z2836⟩⟩,⟨⟨⟨Z160,Z3322,Z160,Z160⟩,Z833,Z1505,Z2358⟩,⟨⟨(R u1 Z401 1),Z3547,(R u1 Z401 1),(R u1 Z401 1)⟩,Z1000,Z1632,Z2547⟩,⟨⟨Z573,Z3782,Z573,Z573⟩,(R u7 Z1135 7),(R u37 Z1876 37),(R u101 Z2742 101)⟩,⟨⟨(R u7 Z710 7),Z3993,(R u7 Z710 7),(R u7 Z710 7)⟩,(R Z1311 u58 58),(R (R Z2166 u105 105) u122 122),Z2903⟩⟩,⟨⟨⟨(R Z190 u67 67),Z3372,(R Z190 u67 67),(R Z190 u67 67)⟩,Z879,Z1526,Z2377⟩,⟨⟨Z455,Z3610,Z455,Z455⟩,Z1023,Z1657,(R (R Z2591 u113 113) u122 122)⟩,⟨⟨Z596,Z3829,Z596,Z596⟩,(R u71 Z1174 71),(R u37 Z1915 37),Z2771⟩,⟨⟨(R u71 Z751 71),Z4030,(R u71 Z751 71),(R u71 Z751 71)⟩,(R u91 (R Z1388 u89 89) 91),(R u60 (R u43 Z2231 43) 60),(R u60 (R (R Z3073 u58 58) u59 59) 60)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3200,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z782,Z4151,Z782,Z782⟩,Z1434,(R u37 Z2278 37)⟩,⟨⟨(R (R u7 (R (R Z317 u3 3) u5 5) 7) u39 39),Z3434,(R (R u7 (R (R Z317 u3 3) u5 5) 7) u39 39),(R (R u7 (R (R Z317 u3 3) u5 5) 7) u39 39)⟩,Z907,Z1546,Z2459⟩,⟨⟨Z484,Z3668,Z484,Z484⟩,Z1089,(R Z1760 u97 97),Z2659⟩,⟨⟨Z653,Z3877,Z653,Z653⟩,Z1209,(R Z2034 u39 39),Z2798⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3284,(R u65 Z67 65),(R u65 Z67 65)⟩,Z804,Z1487,Z2341⟩,⟨⟨(R u71 Z365 71),Z3501,(R u71 Z365 71),(R u71 Z365 71)⟩,(R (R Z966 u67 67) u115 115),Z1606,Z2484⟩,⟨⟨Z546,Z3746,Z546,Z546⟩,Z1114,Z1859,(R (R Z2698 u115 115) u124 124)⟩,⟨⟨Z695,Z3965,Z695,Z695⟩,Z1231,Z2126,Z2859⟩⟩,⟨⟨⟨(R Z164 u3 3),Z3327,(R Z164 u3 3),(R Z164 u3 3)⟩,(R (R Z859 u89 89) u113 113),Z1510,Z2365⟩,⟨⟨(R u65 Z424 65),Z3568,(R u65 Z424 65),(R u65 Z424 65)⟩,Z1008,Z1639,Z2557⟩,⟨⟨Z579,Z3789,Z579,Z579⟩,(R u7 Z1143 7),(R u101 Z1892 101),Z2755⟩,⟨⟨(R u7 Z719 7),Z3999,(R u7 Z719 7),(R u7 Z719 7)⟩,Z1331,(R (R u43 Z2191 43) u59 59),Z2909⟩⟩,⟨⟨⟨Z261,Z3384,Z261,Z261⟩,Z883,Z1530,Z2381⟩,⟨⟨Z460,Z3616,Z460,Z460⟩,Z1041,Z1724,(R u51 Z2613 51)⟩,⟨⟨Z605,Z3840,Z605,Z605⟩,Z1183,(R u101 Z1936 101),Z2777⟩,⟨⟨Z761,Z4059,Z761,Z761⟩,(R u60 Z1407 60),(R u60 Z2235 60),(R u60 (R Z3077 u59 59) 60)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),(R Z3208 u125 125),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z790,(R (R Z4157 u63 63) u127 127),Z790,Z790⟩,Z1448,Z2299⟩,⟨⟨(R (R u71 (R (R Z333 u67 67) u69 69) 71) u103 103),Z3445,(R (R u71 (R (R Z333 u67 67) u69 69) 71) u103 103),(R (R u71 (R (R Z333 u67 67) u69 69) 71) u103 103)⟩,Z913,Z1555,Z2466⟩,⟨⟨Z490,Z3691,Z490,Z490⟩,Z1097,Z1818,Z2663⟩,⟨⟨Z675,Z3940,Z675,Z675⟩,Z1215,Z2055,Z2802⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3310,(R u65 Z71 65),(R u65 Z71 65)⟩,Z808,(R Z1497 u125 125),Z2345⟩,⟨⟨(R u71 Z369 71),Z3512,(R u71 Z369 71),(R u71 Z369 71)⟩,Z989,Z1610,(R u57 (R u51 Z2490 51) 57)⟩,⟨⟨Z557,Z3759,Z557,Z557⟩,Z1122,Z1864,(R u37 Z2710 37)⟩,⟨⟨Z699,Z3976,Z699,Z699⟩,(R u57 Z1244 57),(R Z2140 u58 58),Z2881⟩⟩,⟨⟨⟨Z182,Z3335,Z182,Z182⟩,Z868,Z1514,Z2369⟩,⟨⟨Z443,Z3594,Z443,Z443⟩,Z1015,Z1647,(R Z2565 u58 58)⟩,⟨⟨Z587,Z3816,Z587,Z587⟩,(R u7 Z1149 7),(R u37 Z1906 37),Z2762⟩,⟨⟨(R u7 Z725 7),Z4011,(R u7 Z725 7),(R u7 Z725 7)⟩,(R (R Z1338 u89 89) u122 122),Z2223,(R u57 Z2924 57)⟩⟩,⟨⟨⟨Z284,Z3390,Z284,Z284⟩,Z891,Z1534,(R u43 Z2389 43)⟩,⟨⟨Z469,Z3632,Z469,Z469⟩,Z1054,Z1729,(R (R u51 Z2619 51) u59 59)⟩,⟨⟨Z628,Z3859,Z628,Z628⟩,Z1189,(R u101 Z1940 101),Z2783⟩,⟨⟨Z768,Z4073,Z768,Z768⟩,Z1411,(R u60 Z2239 60),(R u57 Z3112 57)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),(R u60 Z3276 60),(R u1 Z41 1),(R u1 Z41 1)⟩,Z796,Z1459,Z2329⟩,⟨⟨(R u7 Z340 7),Z3469,(R u7 Z340 7),(R u7 Z340 7)⟩,Z918,(R u91 Z1580 91),Z2475⟩,⟨⟨(R u43 Z497 43),Z3710,(R u43 Z497 43),(R u43 Z497 43)⟩,Z1102,Z1834,(R u60 Z2667 60)⟩,⟨⟨Z680,Z3948,Z680,Z680⟩,Z1221,(R Z2061 u103 103),(R u51 Z2807 51)⟩⟩,⟨⟨⟨Z156,Z3317,Z156,Z156⟩,(R u1 Z814 1),Z1501,Z2349⟩,⟨⟨(R u1 Z389 1),Z3528,(R u1 Z389 1),(R u1 Z389 1)⟩,Z995,Z1627,(R u57 (R u51 Z2503 51) 57)⟩,⟨⟨Z569,Z3775,Z569,Z569⟩,Z1126,(R Z1868 u99 99),(R u37 Z2719 37)⟩,⟨⟨Z703,Z3981,Z703,Z703⟩,Z1288,Z2158,Z2896⟩⟩,⟨⟨⟨Z186,Z3352,Z186,Z186⟩,Z875,Z1518,Z2373⟩,⟨⟨Z451,Z3603,Z451,Z451⟩,Z1019,Z1653,Z2586⟩,⟨⟨Z592,Z3824,Z592,Z592⟩,(R u71 Z1167 71),(R u37 Z1910 37),Z2767⟩,⟨⟨(R u71 Z742 71),Z4019,(R u71 Z742 71),(R u71 Z742 71)⟩,(R u91 Z1384 91),(R u43 Z2227 43),(R u57 Z2928 57)⟩⟩,⟨⟨⟨Z290,Z3412,Z290,Z290⟩,Z897,Z1538,Z2435⟩,⟨⟨Z476,Z3652,Z476,Z476⟩,Z1067,(R Z1737 u33 33),(R u51 Z2650 51)⟩,⟨⟨Z635,Z3863,Z635,Z635⟩,Z1195,Z2022,Z2790⟩,⟨⟨Z772,Z4105,Z772,Z772⟩,(R u91 Z1421 91),(R u60 Z2243 60),Z3178⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u3 3) u5 5) u33 33),(R Z3184 u58 58),(R (R (R (R u1 Z18 1) u3 3) u5 5) u33 33),(R (R (R (R u1 Z18 1) u3 3) u5 5) u33 33)⟩,⟨Z777,Z4136,Z777,Z777⟩,(R u91 Z1428 91),(R (R Z2270 u107 107) u124 124)⟩,⟨⟨(R u7 Z304 7),Z3427,(R u7 Z304 7),(R u7 Z304 7)⟩,Z904,Z1543,Z2456⟩,⟨⟨Z481,Z3663,Z481,Z481⟩,(R Z1075 u69 69),Z1755,(R u60 (R u51 Z2655 51) 60)⟩,⟨⟨(R Z650 u69 69),Z3874,(R Z650 u69 69),(R Z650 u69 69)⟩,Z1201,Z2030,Z2795⟩⟩,⟨⟨⟨(R u65 Z63 65),(R u60 Z3281 60),(R u65 Z63 65),(R u65 Z63 65)⟩,Z801,Z1471,Z2336⟩,⟨⟨(R u71 Z362 71),Z3488,(R u71 Z362 71),(R u71 Z362 71)⟩,(R u91 Z945 91),(R u91 Z1590 91),Z2481⟩,⟨⟨(R u91 Z525 91),Z3718,(R u91 Z525 91),(R u91 Z525 91)⟩,Z1108,Z1856,(R (R Z2694 u115 115) u124 124)⟩,⟨⟨Z691,(R (R Z3959 u63 63) u127 127),Z691,Z691⟩,Z1226,(R u57 (R u43 Z2080 43) 57),(R (R (R Z2853 u103 103) u115 115) u127 127)⟩⟩,⟨⟨⟨Z161,Z3323,Z161,Z161⟩,(R u65 Z840 65),Z1506,Z2359⟩,⟨⟨Z410,Z3563,Z410,Z410⟩,Z1002,Z1634,Z2548⟩,⟨⟨Z574,Z3783,Z574,Z574⟩,(R u7 Z1137 7),(R u37 Z1885 37),(R (R Z2748 u113 113) u125 125)⟩,⟨⟨(R u7 Z713 7),Z3995,(R u7 Z713 7),(R u7 Z713 7)⟩,(R Z1312 u58 58),(R (R Z2167 u105 105) u122 122),Z2906⟩⟩,⟨⟨⟨(R Z191 u67 67),Z3375,(R Z191 u67 67),(R Z191 u67 67)⟩,Z880,Z1527,Z2378⟩,⟨⟨Z456,Z3611,Z456,Z456⟩,Z1028,Z1658,(R (R Z2592 u113 113) u122 122)⟩,⟨⟨Z597,Z3830,Z597,Z597⟩,(R u71 Z1175 71),(R u101 Z1932 101),Z2772⟩,⟨⟨Z754,(R (R Z4033 u63 63) u127 127),Z754,Z754⟩,Z1394,(R u43 Z2232 43),(R u60 (R (R Z3074 u58 58) u59 59) 60)⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u67 67) u69 69) u97 97),(R (R Z3205 u122 122) u125 125),(R (R (R (R u65 Z34 65) u67 67) u69 69) u97 97),(R (R (R (R u65 Z34 65) u67 67) u69 69) u97 97)⟩,⟨Z785,(R (R Z4152 u63 63) u127 127),Z785,Z785⟩,Z1437,(R u37 Z2281 37)⟩,⟨⟨(R u71 Z320 71),Z3437,(R u71 Z320 71),(R u71 Z320 71)⟩,Z908,Z1547,Z2460⟩,⟨⟨Z485,Z3670,Z485,Z485⟩,Z1092,(R Z1761 u97 97),Z2660⟩,⟨⟨Z656,Z3878,Z656,Z656⟩,Z1210,(R Z2035 u39 39),Z2799⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3304,(R u65 Z68 65),(R u65 Z68 65)⟩,Z805,(R Z1494 u89 89),Z2342⟩,⟨⟨(R u71 Z366 71),Z3505,(R u71 Z366 71),(R u71 Z366 71)⟩,Z970,Z1607,Z2485⟩,⟨⟨Z547,Z3752,Z547,Z547⟩,Z1115,Z1860,Z2700⟩,⟨⟨Z696,Z3971,Z696,Z696⟩,Z1232,Z2130,Z2862⟩⟩,⟨⟨⟨Z178,Z3328,Z178,Z178⟩,Z864,Z1511,Z2366⟩,⟨⟨(R (R Z436 u89 89) u105 105),Z3569,(R (R Z436 u89 89) u105 105),(R (R Z436 u89 89) u105 105)⟩,Z1009,Z1641,Z2560⟩,⟨⟨Z581,Z3806,Z581,Z581⟩,(R u7 Z1145 7),(R u101 Z1901 101),Z2757⟩,⟨⟨(R u7 Z720 7),Z4001,(R u7 Z720 7),(R u7 Z720 7)⟩,(R Z1335 u89 89),(R (R u43 Z2193 43) u59 59),Z2910⟩⟩,⟨⟨⟨Z267,Z3385,Z267,Z267⟩,Z884,Z1531,Z2382⟩,⟨⟨Z461,Z3617,Z461,Z461⟩,(R Z1046 u5 5),Z1726,(R (R u51 Z2615 51) u59 59)⟩,⟨⟨Z609,Z3841,Z609,Z609⟩,Z1184,(R u101 Z1937 101),Z2778⟩,⟨⟨Z762,Z4061,Z762,Z762⟩,Z1408,Z2236,(R u60 (R Z3078 u58 58) 60)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),(R (R Z3209 u122 122) u125 125),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z791,Z4163,Z791,Z791⟩,Z1450,(R u101 Z2304 101)⟩,⟨⟨Z334,Z3446,Z334,Z334⟩,Z914,Z1556,Z2472⟩,⟨⟨Z491,Z3696,Z491,Z491⟩,Z1098,Z1819,(R u60 Z2664 60)⟩,⟨⟨Z676,Z3942,Z676,Z676⟩,Z1217,Z2056,Z2804⟩⟩,⟨⟨⟨Z87,(R (R Z3311 u124 124) u127 127),Z87,Z87⟩,Z809,(R (R Z1498 u89 89) u125 125),Z2346⟩,⟨⟨(R u71 Z370 71),Z3515,(R u71 Z370 71),(R u71 Z370 71)⟩,Z991,Z1612,(R u57 Z2493 57)⟩,⟨⟨Z559,Z3760,Z559,Z559⟩,Z1123,(R Z1865 u99 99),(R u37 Z2712 37)⟩,⟨⟨Z700,Z3978,Z700,Z700⟩,(R u57 Z1245 57),(R Z2141 u58 58),Z2883⟩⟩,⟨⟨⟨Z183,Z3337,Z183,Z183⟩,Z869,Z1515,Z2370⟩,⟨⟨Z444,Z3596,Z444,Z444⟩,Z1016,Z1650,(R Z2567 u58 58)⟩,⟨⟨Z588,Z3820,Z588,Z588⟩,(R u71 Z1158 71),(R u37 Z1907 37),Z2764⟩,⟨⟨(R u71 Z733 71),Z4013,(R u71 Z733 71),(R u71 Z733 71)⟩,(R (R Z1339 u89 89) u122 122),(R u43 Z2224 43),(R u57 Z2925 57)⟩⟩,⟨⟨⟨Z285,Z3401,Z285,Z285⟩,Z892,Z1535,(R (R Z2406 u39 39) u63 63)⟩,⟨⟨Z470,Z3633,Z470,Z470⟩,Z1058,Z1732,Z2647⟩,⟨⟨Z629,Z3860,Z629,Z629⟩,Z1191,(R u101 Z1941 101),Z2784⟩,⟨⟨Z769,Z4075,Z769,Z769⟩,(R u60 Z1412 60),(R u60 Z2240 60),(R u57 Z3123 57)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),(R u60 Z3277 60),(R u1 Z43 1),(R u1 Z43 1)⟩,Z797,Z1463,Z2330⟩,⟨⟨(R u7 Z341 7),Z3470,(R u7 Z341 7),(R u7 Z341 7)⟩,(R u51 Z921 51),Z1581,Z2476⟩,⟨⟨(R u43 Z500 43),Z3712,(R u43 Z500 43),(R u43 Z500 43)⟩,Z1103,Z1839,Z2685⟩,⟨⟨Z681,Z3951,Z681,Z681⟩,Z1222,(R u57 (R u43 Z2067 43) 57),Z2810⟩⟩,⟨⟨⟨Z157,Z3318,Z157,Z157⟩,(R u1 Z817 1),Z1502,Z2351⟩,⟨⟨(R u1 Z392 1),Z3531,(R u1 Z392 1),(R u1 Z392 1)⟩,Z996,Z1628,(R u57 Z2506 57)⟩,⟨⟨Z570,Z3776,Z570,Z570⟩,Z1127,(R Z1869 u99 99),Z2722⟩,⟨⟨Z704,Z3983,Z704,Z704⟩,Z1291,Z2161,Z2897⟩⟩,⟨⟨⟨Z187,Z3353,Z187,Z187⟩,Z876,Z1519,Z2374⟩,⟨⟨Z452,Z3604,Z452,Z452⟩,Z1020,Z1654,(R (R Z2588 u113 113) u122 122)⟩,⟨⟨Z593,Z3825,Z593,Z593⟩,(R u71 Z1169 71),(R u37 Z1911 37),Z2768⟩,⟨⟨(R u71 Z745 71),Z4022,(R u71 Z745 71),(R u71 Z745 71)⟩,(R u123 (R u91 Z1385 91) 123),(R u43 Z2228 43),(R (R (R u57 Z2929 57) u58 58) u59 59)⟩⟩,⟨⟨⟨Z293,Z3413,Z293,Z293⟩,Z899,Z1539,Z2437⟩,⟨⟨Z477,Z3653,Z477,Z477⟩,(R Z1070 u69 69),Z1749,(R u51 Z2651 51)⟩,⟨⟨Z637,Z3864,Z637,Z637⟩,Z1196,Z2023,Z2791⟩,⟨⟨Z773,Z4108,Z773,Z773⟩,(R u91 Z1422 91),Z2260,(R Z3179 u58 58)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p1798905 ok1798905)
