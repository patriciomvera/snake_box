import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1
import Mathlib
namespace Q7.Orbit003356
def adjacent (p x : Nat) : Bool := [1,2,4,8,16,32].contains (p ^^^ x)

def odd6 (x : Nat) : Bool :=
  ((List.range 6).countP x.testBit % 2 == 1)


-- Only the disjoint successive pairs of the projected walk are needed.
def paired : List Nat → Prop
  | [] => True
  | [_] => False
  | x :: y :: xs => adjacent x y = true ∧ paired xs


set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
private theorem flip (x y : Nat) (hx : x < 64) (a : adjacent x y) :
    odd6 x != odd6 y := by
  have all : ∀ i : Fin 64, [1,2,4,8,16,32].all
      (fun k => odd6 i.val != odd6 (i.val ^^^ k)) = true := by decide
  have t := List.all_eq_true.mp (all ⟨x,hx⟩) (x ^^^ y) (List.contains_iff_mem.mp a)
  simp only [← Nat.xor_assoc, Nat.xor_self, Nat.zero_xor] at t
  exact t

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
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

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
-- true indexes odd holes (the two even ports).
def fstPort (b : Bool) : Nat := if b then 0 else 28
def sndPort (b : Bool) : Nat := if b then 48 else 44
def common (b : Bool) : List Nat := if b then [16,32] else [12,60]
def exclL (b : Bool) : List Nat := if b then [1,2,4,8] else [20,24,29,30]
def exclR (b : Bool) : List Nat := if b then [49,50,52,56] else [36,40,45,46]
def region (b : Bool) := common b ++ exclL b ++ exclR b
def columns (b : Bool) := (List.range 64).filter (fun x => odd6 x == b)
def outside (b : Bool) := (columns b).filter (fun x => !(region b).contains x)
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

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem missing_append (w a b : List Nat) :
    missing w (a++b) = missing w a + missing w b := by simp [missing,List.filter_append]

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem demand (w ns : List Nat) (x : Nat) (nsOk : ns.Nodup ∧ ns.length = 6 ∧ ∀ y ∈ ns, adjacent x y)
    (degree : w.countP (adjacent x) ≤ 2) : 4 ≤ missing w ns := by
  have part := partition ns w (adjacent x)
  have all (l : List Nat) (h : ∀ y ∈ l, adjacent x y) : l.countP (adjacent x) = l.length := by
    induction l with
    | nil => rfl
    | cons y ys ih =>
      simp [h y (by simp),ih (fun z hz => h z (by simp [hz]))]
  have sub := subsetCount ns w (adjacent x) nsOk.1
  rw [all ns nsOk.2.2,all _ (fun y hy => nsOk.2.2 y (List.mem_filter.mp hy).1),
    all _ (fun y hy => nsOk.2.2 y (List.mem_filter.mp hy).1)] at part
  rw [all _ (fun y hy => nsOk.2.2 y (List.mem_filter.mp hy).1)] at sub
  unfold missing; omega

structure PoolCut (w : List Nat) (b : Bool) : Prop where
  eight : missing w (columns b) = 8
  left : 4 - missing w (common b) ≤ missing w (exclL b)
  right : 4 - missing w (common b) ≤ missing w (exclR b)
  outer : missing w (outside b) ≤ missing w (common b)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem geometry (w : List Nat) (bounds : ∀ x ∈ w, x < 64) (nd : w.Nodup)
    (size : w.length = 48) (pairs : paired w)
    (degree : ∀ p ∈ [0,28,44,48], w.countP (adjacent p) ≤ 2) (b : Bool) : PoolCut w b := by
  have eight := balanceBoth w bounds nd size pairs b
  have dl := demand w (common b ++ exclL b) (fstPort b) (by cases b <;> decide)
    (degree _ (by cases b <;> decide))
  have dr := demand w (common b ++ exclR b) (sndPort b) (by cases b <;> decide)
    (degree _ (by cases b <;> decide))
  have sub : region b ++ outside b ⊆ columns b := by cases b <;> decide
  have nod : (region b ++ outside b).Nodup := by cases b <;> decide
  have bound : missing w (region b ++ outside b) ≤ missing w (columns b) := by
    apply List.Nodup.length_le_of_subset (nod.sublist List.filter_sublist)
    intro x hx
    obtain ⟨m,u⟩ := List.mem_filter.mp hx
    exact List.mem_filter.mpr ⟨sub m,u⟩
  simp only [region,missing_append] at dl dr bound
  exact ⟨eight,by omega,by omega,by omega⟩
end Q7.Orbit003356
namespace Q7.Orbit003356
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

end Q7.Orbit003356
namespace Cert003356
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
end Cert003356
namespace Cert003356
open Q7.Orbit003356
abbrev Assignment := Nat → Bool
def slot (x s : Nat) := 1+x+64*s
def endpoint (x : Nat) := 129+x
def digit (x i : Nat) := 193+12*(odd6 x).toNat + 2*i + (x.testBit i).toNat
def ports : List Nat := [0,28,44,48]
def pin (x : Nat) := ports.contains x
def goodNs (x : Nat) (ns : List Nat) : Prop :=
  ns.Nodup ∧ ∀ y ∈ ns, adjacent x y = true
instance (x ns) : Decidable (goodNs x ns) := by unfold goodNs; infer_instance

def present (f : Assignment) (x : Nat) := f (slot x 0) = true ∨ f (slot x 1) = true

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
  limit : ∀ b xs cs, xs.Nodup → cs.Nodup → xs ⊆ outside b → cs ⊆ common b →
    xs.length + cs.length = 3 → (∀ y ∈ cs, present f y) → ∃ x ∈ xs, present f x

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
def regionList (b : Bool) : List Nat :=
  if b then [7,11,13,14,19,21,22,25,26,31,35,37,38,41,42,47,55,59,61,62]
  else [3,5,6,9,10,15,17,18,23,27,33,34,39,43,51,53,54,57,58,63]
def which (s t x : Nat) := if x < 32 then s else t
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem poolC (b : Bool) (xs cs : List Nat) (s t : Nat)
    (h : xs.Nodup ∧ cs.Nodup ∧ xs ⊆ regionList b ∧ cs ⊆ common b ∧
      xs.length + cs.length = 3 ∧ s<2 ∧ t<2) :
    Valid f (lits both xs ||| lits (fun y => neg (slot y (which s t y))) cs) := by
  obtain ⟨nx,nc,xo,cc,len,hs,ht⟩ := h
  have sub : regionList b ⊆ outside b := by cases b <;> decide
  by_cases a : ∀ y ∈ cs, f (slot y (which s t y)) = true
  · have pc : ∀ y ∈ cs, present f y := by
      intro y hy
      have e := a y hy
      have dy : which s t y < 2 := by unfold which; split <;> assumption
      rcases (show which s t y = 0 ∨ which s t y = 1 by omega) with g|g
      · rw [g] at e; exact Or.inl e
      · rw [g] at e; exact Or.inr e
    obtain ⟨x,hx,p⟩ := m.limit b xs cs nx nc (fun _ h => sub (xo h)) cc len pc
    apply left
    apply anyOk hx
    exact p.elim (fun u => left (posOk u)) (fun u => right (posOk u))
  · apply right
    apply Classical.byContradiction
    intro no
    apply a
    intro y hy
    exact Classical.byContradiction (fun ne =>
      no (anyOk (g:=fun z => neg (slot z (which s t z))) hy (negOk ne)))
end Model
end Cert003356
namespace Q7.Orbit003356
open Cert003356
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
end Q7.Orbit003356
namespace Q7.Orbit003356
open Cert003356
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
end Q7.Orbit003356
namespace Q7.Orbit003356
open Cert003356
variable {p : Path} {t : Cuts}

-- Three nonzero words supply bits 1, 2 and 4 of each column mask.
def encode (v x y : Nat) : List Nat :=
  (List.range 6).map fun i => (v.testBit i).toNat + 2*(x.testBit i).toNat + 4*(y.testBit i).toNat

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem tuple_digits : encode 28 44 48 = [0,0,3,3,5,6] := by decide

-- A pair of ports has a two-column intersection. If k of these are occupied,
-- at most 2-k columns can be missing outside the two neighborhoods.
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Physical.limit (h : Physical t p) (cut : ∀ b, PoolCut (walk t p) b)
    (b : Bool) (xs cs : List Nat) (nx : xs.Nodup) (nc : cs.Nodup)
    (xo : xs ⊆ outside b) (cc : cs ⊆ common b)
    (len : xs.length + cs.length = 3) (pc : ∀ y ∈ cs, present (assign p) y) :
    ∃ x ∈ xs, present (assign p) x := by
  apply Classical.byContradiction
  intro no
  let w := walk t p
  have xm : xs.length ≤ missing w (outside b) := by
    apply nx.length_le_of_subset
    intro x hx
    have o := xo hx
    have bx := List.mem_range.mp (List.mem_filter.mp (List.mem_filter.mp o).1).1
    have nw : x ∉ w := fun yes => no ⟨x,hx,(h.present_iff bx).mpr yes⟩
    exact List.mem_filter.mpr ⟨o,by simp [nw]⟩
  let vacant := (common b).filter (fun x => !w.contains x)
  have nd : (common b).Nodup := by cases b <;> decide
  have both : (cs ++ vacant).Nodup := by
    refine List.nodup_append.mpr ⟨nc,nd.sublist List.filter_sublist,?_⟩
    intro x hx y hy e
    subst y
    have bx : x<64 := List.mem_range.mp ((show common b ⊆ List.range 64 by cases b <;> decide) (cc hx))
    have mem : x ∈ w := (h.present_iff bx).mp (pc x hx)
    have miss := (List.mem_filter.mp hy).2
    simp [mem] at miss
  have sub : cs ++ vacant ⊆ common b := by
    intro x hx
    exact (List.mem_append.mp hx).elim (fun u => cc u) (fun u => (List.mem_filter.mp u).1)
  have sum := both.length_le_of_subset sub
  rw [List.length_append,show (common b).length = 2 by cases b <;> decide] at sum
  change cs.length + missing w (common b) ≤ 2 at sum
  have bound : missing w (outside b) ≤ missing w (common b) := (cut b).outer
  omega

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Physical.model (h : Physical t p) (cut : ∀ b, PoolCut (walk t p) b) :
    Model (assign p) := by
  refine ⟨?_,?_,h.upper,h.lower,fun _ _ => bits,h.conflict,h.limit cut⟩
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
end Q7.Orbit003356
namespace Q7.Orbit003356
open Cert003356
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
    (ports : ∀ x, x ∈ Ports p a b c d e len ↔ x ∈ [0,28,44,48]) :
    let w := walk (cutsOf a b c d e len hb hc hd) p
    (∀ x, x ∈ w ↔ ∃ i, col p i = x) ∧ ∀ color : Bool, PoolCut w color := by
  have h : Trace (cutsOf a b c d e len hb hc hd) p := ⟨ord,sides p a b c d e len sh⟩
  refine ⟨h.mem,geometry _ ?_ h.nd List.length_ofFn h.pairs ?_⟩
  · intro x hx
    obtain ⟨i,rfl⟩ := (h.mem x).mp hx
    exact pack_lt (p i).2
  · intro x hx
    exact h.degree x (port_double h x ((ports x).mpr hx))
end Q7.Orbit003356
open Q7.Orbit003356 Cert003356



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
private def s39209 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3506497) (lf 936856483759947784) (lf 57349)) (node (lf 127555161366664) (lf 15033720928) (lf 114362363592772) (lf 127555161366664)) (node (lf 110514274869385) (lf 9371954888128416448552) (lf 110514274869385) (lf 110514274869385)) (node (lf 136904835915977) (lf 9372062998708729348180) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 40134926016521) (lf 3342711) (lf 882783596853903374) (lf 40134926016521)) (node (lf 106114751783081) (lf 1135006070465789968) (lf 106114751783081) (lf 106114751783081)) (node (lf 5839167571) (lf 9372062976718496792620) (lf 5839167571) (lf 5839167571)) (node (lf 68727329415221) (lf 140747891376140) (lf 68727329415221) (lf 68727329415221))) (node (node (lf 10109185075051545919507) (lf 1134993975838007326) (lf 1153011674626949142) (lf 10109185075051545919507)) (node (lf 1405158271735988264) (lf 9297933719155262193694) (lf 1405158271735988264) (lf 1405158271735988264)) (node (lf 680011) (lf 112162266251316) (lf 680011) (lf 680011)) (node (lf 2089211) (lf 1071946881670430756) (lf 2089211) (lf 2089211))) (node (node (lf 1288081174635470870) (lf 1116991674574110772) (lf 1062939679932645412) (lf 1288081174635470870)) (node (lf 17114325167) (lf 6715389554328785485864) (lf 17114325167) (lf 17114325167)) (node (lf 843843) (lf 7896161332227578953792) (lf 843843) (lf 843843)) (node (lf 3293449) (lf 140750777180230) (lf 3293449) (lf 3293449)))) (node (node (node (lf 1335435) (lf 3539277) (lf 1153049057083326472) (lf 1335435)) (node (lf 11068532865973856059428) (lf 1144050657881211000) (lf 1153049061244076102) (lf 11068532865973856059428)) (node (lf 876619) (lf 7896017206044386557996) (lf 876619) (lf 876619)) (node (lf 16040960235) (lf 139654620758136) (lf 16040960235) (lf 16040960235))) (node (node (lf 9597722763) (lf 89620801110032) (lf 1153029266276384782) (lf 9597722763)) (node (lf 1482805) (lf 918844280247222288) (lf 1482805) (lf 1482805)) (node (lf 102762974726246480931749908) (lf 7527136368864564609070) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 134706483601589) (lf 140747891392526) (lf 134706483601589) (lf 134706483601589))) (node (node (lf 117110136283283) (lf 11275624488) (lf 140749300744214) (lf 117110136283283)) (node (lf 1564851) (lf 7822230222052832739358) (lf 1564851) (lf 1564851)) (node (lf 9224371956932425629850) (lf 7379562420672666271798) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 9445872513899808129212) (lf 129752774836262) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 417827) (lf 1135007172595253302) (lf 107760058925094) (lf 417827)) (node (lf 1630403) (lf 6715425583125804515368) (lf 1630403) (lf 1630403)) (node (lf 1990819) (lf 139650862661696) (lf 1990819) (lf 1990819)) (node (lf 3375389) (lf 1130534364192292972) (lf 3375389) (lf 3375389)))) (node (node (node (lf 9463472261) (lf 3318163) (lf 936838891842076684) (lf 9463472261)) (node (lf 103915460010125) (lf 810740295393411088) (lf 17181573238) (lf 103915460010125)) (node (lf 121510062301381) (lf 7822284272944942678060) (lf 121510062301381) (lf 121510062301381)) (node (lf 130307497500845) (lf 891797947497889800) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 112711552835717) (lf 286736) (lf 792716007721582612) (lf 112711552835717)) (node (lf 134702322458773) (lf 15033171984) (lf 134702322458773) (lf 134702322458773)) (node (lf 7986667543) (lf 9150548926545760272430) (lf 7986667543) (lf 7986667543)) (node (lf 9298276040562678857908) (lf 1130533258775068692) (lf 9298276040562678857908) (lf 9298276040562678857908))) (node (node (lf 14429642899) (lf 1008900885470511148) (lf 96768029409316) (lf 14429642899)) (node (lf 4094074925) (lf 105563719991326) (lf 4094074925) (lf 4094074925)) (node (lf 16980353237) (lf 112162400469046) (lf 16980353237) (lf 16980353237)) (node (lf 141304359002305) (lf 129754184507500) (lf 141304359002305) (lf 141304359002305))) (node (node (lf 125906229502117) (lf 1144019869408149568) (lf 140753058463782) (lf 125906229502117)) (node (lf 117111747289221) (lf 7379562412976084877352) (lf 117111747289221) (lf 117111747289221)) (node (lf 15638241477) (lf 9298276015816687157320) (lf 15638241477) (lf 15638241477)) (node (lf 3326245) (lf 1152999579059339272) (lf 3326245) (lf 3326245)))) (node (node (node (lf 1543626759) (lf 3342697) (lf 140751448145932) (lf 1543626759)) (node (lf 11142328850567594852366) (lf 11543085072) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 5033746447) (lf 8265096202707324796972) (lf 5033746447) (lf 5033746447)) (node (lf 140203773452463) (lf 666609718919331852) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 96217938911371) (lf 900809546275553310) (lf 936856484565254164) (lf 96217938911371)) (node (lf 104465887019158) (lf 8264898036627138740254) (lf 104465887019158) (lf 104465887019158)) (node (lf 8120967255) (lf 100067638165556) (lf 8120967255) (lf 8120967255)) (node (lf 8121147497) (lf 1130537656955863062) (lf 8121147497) (lf 8121147497))) (node (node (lf 1237129) (lf 13087653934) (lf 936856485638996004) (lf 1237129)) (node (lf 4362592287) (lf 9371900839435329765406) (lf 4362592287) (lf 4362592287)) (node (lf 15101321375) (lf 139650191573046) (lf 15101321375) (lf 15101321375)) (node (lf 3195139) (lf 1062957274601717828) (lf 3195139) (lf 3195139))) (node (node (lf 57727112241189) (lf 963886881576763476) (lf 17181573296) (lf 57727112241189)) (node (lf 1035937878814244998) (lf 9150503887250951602216) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 7986798663) (lf 139651667968076) (lf 7986798663) (lf 7986798663)) (node (lf 3522863) (lf 1153011673687425032) (lf 3522863) (lf 3522863))))) (node (node (node (node (lf 548871) (lf 3195205) (lf 1153029265873731592) (lf 548871)) (node (lf 90068884478223274941366282) (lf 1135030264486920288) (lf 1153049061109858372) (lf 90068884478223274941366282)) (node (lf 128107132035269) (lf 9372062974519473537064) (lf 128107132035269) (lf 128107132035269)) (node (lf 136904835899561) (lf 9371954913417183887446) (lf 136904835899561) (lf 136904835899561))) (node (node (lf 9740205152082650513412) (lf 3375485) (lf 1062927584633077774) (lf 9740205152082650513412)) (node (lf 105564995961000) (lf 954863182198259728) (lf 105564995961000) (lf 105564995961000)) (node (lf 16309215443) (lf 7896017207143898185774) (lf 16309215443) (lf 16309215443)) (node (lf 66528305913909) (lf 85221680922638) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 12013723795) (lf 1144021518340046878) (lf 114359275929622) (lf 12013723795)) (node (lf 516157) (lf 7084333437505344225310) (lf 516157) (lf 516157)) (node (lf 1810635) (lf 9150539922645040398388) (lf 1810635) (lf 1810635)) (node (lf 14020088513050675347548) (lf 140748495478820) (lf 14020088513050675347548) (lf 14020088513050675347548))) (node (node (lf 12819095695) (lf 900819991971561526) (lf 13960085542) (lf 12819095695)) (node (lf 175926223028284) (lf 7895981175048344272936) (lf 175926223028284) (lf 175926223028284)) (node (lf 1925349) (lf 9298113881832055013440) (lf 1925349) (lf 1925349)) (node (lf 3375377) (lf 129756331991148) (lf 3375377) (lf 3375377)))) (node (node (node (lf 7158066364012550996100) (lf 3539285) (lf 1153052355618258952) (lf 7158066364012550996100)) (node (lf 97318390292645) (lf 774706000279355408) (lf 1153055658313941062) (lf 97318390292645)) (node (lf 1053954476615417994) (lf 7084369473998944649260) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 16040943787) (lf 1130481580922486792) (lf 16040943787) (lf 16040943787))) (node (node (lf 13624270987) (lf 98966985670672) (lf 1044949472289554446) (lf 13624270987)) (node (lf 64324987412517) (lf 1117002666804314128) (lf 64324987412517) (lf 64324987412517)) (node (lf 121510330671253) (lf 9150449847353957941294) (lf 121510330671253) (lf 121510330671253)) (node (lf 136905641205973) (lf 738675560972320788) (lf 136905641205973) (lf 136905641205973))) (node (node (lf 117110136283269) (lf 1144006675268616232) (lf 1153029266813255702) (lf 117110136283269)) (node (lf 1466539) (lf 9371756724247253647390) (lf 1466539) (lf 1466539)) (node (lf 8389402717) (lf 8265006136212335362102) (lf 8389402717) (lf 8389402717)) (node (lf 14093884496544902398014) (lf 138005084799014) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 1351717) (lf 900825489529700416) (lf 1062958370958917670) (lf 1351717)) (node (lf 46734412161093) (lf 7896017203845363302440) (lf 46734412161093) (lf 46734412161093)) (node (lf 7315726437) (lf 7822338331533634011208) (lf 7315726437) (lf 7315726437)) (node (lf 3490077) (lf 129750627434604) (lf 3490077) (lf 3490077)))) (node (node (node (lf 10000375941) (lf 3490145) (lf 114358604840972) (lf 10000375941)) (node (lf 8707709976289488486564) (lf 918826688060915728) (lf 1153055660595642472) (lf 8707709976289488486564)) (node (lf 121510062301325) (lf 9150449846254446313516) (lf 121510062301325) (lf 121510062301325)) (node (lf 1067481769849749676) (lf 1044920334828765192) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 112161729912970) (lf 136350381572112) (lf 792723704303091732) (lf 112161729912970)) (node (lf 1098977826827436180) (lf 17046683664) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 118211661586583) (lf 9298167915131978907694) (lf 118211661586583) (lf 118211661586583)) (node (lf 66528440148023) (lf 140754333892628) (lf 66528440148023) (lf 66528440148023))) (node (node (lf 12282159239) (lf 1135001675037114412) (lf 1044925280483065892) (lf 12282159239)) (node (lf 8389107757) (lf 7896107270340352737310) (lf 8389107757) (lf 8389107757)) (node (lf 6510338135) (lf 116560447045686) (lf 6510338135) (lf 6510338135)) (node (lf 141304224751841) (lf 134152231018612) (lf 141304224751841) (lf 141304224751841))) (node (node (lf 8412490009117514285188) (lf 1144024269602144328) (lf 891820490170613828) (lf 8412490009117514285188)) (node (lf 8412634141899923931268) (lf 105564391079976) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 15906676901) (lf 116561923440716) (lf 15906676901) (lf 15906676901)) (node (lf 3309863) (lf 7231799291609604079624) (lf 3309863) (lf 3309863)))) (node (node (node (lf 4765048839) (lf 3260781) (lf 666610812726706190) (lf 4765048839)) (node (lf 131404458762415) (lf 864786790262095888) (lf 131404458762415) (lf 131404458762415)) (node (lf 1504253957554880526) (lf 9371900847131911159852) (lf 1504253957554880526) (lf 1504253957554880526)) (node (lf 139654017663150) (lf 137998104838156) (lf 139654017663150) (lf 139654017663150))) (node (node (lf 95667109314694) (lf 954870333990141982) (lf 1098992668220751892) (lf 95667109314694)) (node (lf 12752183446) (lf 9371702681051725103134) (lf 12752183446) (lf 12752183446)) (node (lf 8120868937) (lf 7379562419573154644020) (lf 8120868937) (lf 8120868937)) (node (lf 991349) (lf 140754333909014) (lf 991349) (lf 991349))) (node (node (lf 1269907) (lf 1144009973803499566) (lf 936857585150640164) (lf 1269907)) (node (lf 8523341879) (lf 9298122870339612098590) (lf 8523341879) (lf 8523341879)) (node (lf 1843297) (lf 7822320312737077985344) (lf 1843297) (lf 1843297)) (node (lf 3293443) (lf 138001863589956) (lf 3293443) (lf 3293443))) (node (node (lf 2751766537) (lf 1117009268907638868) (lf 140753327489132) (lf 2751766537)) (node (lf 4899528773) (lf 8265096200508301541416) (lf 4899528773) (lf 4899528773)) (node (lf 15638257863) (lf 8265105231896812109908) (lf 15638257863) (lf 15638257863)) (node (lf 3277113) (lf 114358336405512) (lf 3277113) (lf 3277113))))) (node (node (node (node (lf 1204357) (lf 3162439) (lf 1044949471886901256) (lf 1204357)) (node (lf 11745452171) (lf 16912769148) (lf 1153052359644790852) (lf 11745452171)) (node (lf 1044949476249747652) (lf 7895990184446622285868) (lf 1044949476249747652) (lf 1044949476249747652)) (node (lf 1117020816129425576) (lf 9372062999808240975958) (lf 1117020816129425576) (lf 1117020816129425576))) (node (node (lf 13490004103) (lf 3506557) (lf 882802293517877262) (lf 13490004103)) (node (lf 3691405331) (lf 1135007169977434128) (lf 3691405331) (lf 3691405331)) (node (lf 1744981) (lf 7822239238048180518958) (lf 1744981) (lf 1744981)) (node (lf 112434676557187077582258228) (lf 882790748645785614) (lf 112434676557187077582258228) (lf 112434676557187077582258228))) (node (node (lf 1220629) (lf 810740302842593320) (lf 1098960780235423766) (lf 1220629)) (node (lf 1007679) (lf 7895990176750040891422) (lf 1007679) (lf 1007679)) (node (lf 1827019) (lf 123157382692916) (lf 1827019) (lf 1827019)) (node (lf 114852565098911132447113276) (lf 107762541953062) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 1581215) (lf 963870386754863158) (lf 11812126758) (lf 1581215)) (node (lf 17248559293) (lf 9297933724652820332584) (lf 17248559293) (lf 17248559293)) (node (lf 1925351) (lf 9150548936441364922432) (lf 1925351) (lf 1925351)) (node (lf 3424531) (lf 16846028918) (lf 3424531) (lf 3424531)))) (node (node (node (lf 2483101701) (lf 3277145) (lf 936826797213990924) (lf 2483101701)) (node (lf 130303739125925) (lf 864777994168942608) (lf 1099005866386817128) (lf 130303739125925)) (node (lf 59928551661581) (lf 7896026213243641315372) (lf 59928551661581) (lf 59928551661581)) (node (lf 68726792233005) (lf 738675560167014408) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 1140957195) (lf 109962102112272) (lf 114358739714062) (lf 1140957195)) (node (lf 7852171285) (lf 1117004865827602448) (lf 7852171285) (lf 7852171285)) (node (lf 1098999269653364884) (lf 8265060175009817395246) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 139104664461493) (lf 96767426330644) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 30238650327047) (lf 864785697394393132) (lf 114359276584982) (lf 30238650327047)) (node (lf 2056363) (lf 8264961087021922041886) (lf 2056363) (lf 2056363)) (node (lf 761941) (lf 9371810780636921724982) (lf 761941) (lf 761941)) (node (lf 141304358887615) (lf 107763951951940) (lf 141304358887615) (lf 141304358887615))) (node (node (lf 88255274414891845003001860) (lf 1008911880586788928) (lf 127557308317734) (lf 88255274414891845003001860)) (node (lf 97926681115941660810297348) (lf 7084369471799921393704) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 7852630117) (lf 9150539933640156676168) (lf 7852630117) (lf 7852630117)) (node (lf 3473695) (lf 138004682162286) (lf 3473695) (lf 3473695)))) (node (node (node (lf 13221666949) (lf 3195235) (lf 1044931879969292300) (lf 13221666949)) (node (lf 8707709976289488437388) (lf 11274616848) (lf 140753327013996) (lf 8707709976289488437388)) (node (lf 130306960629901) (lf 9298059827641410191404) (lf 130306960629901) (lf 130306960629901)) (node (lf 1957999) (lf 1130534357481406472) (lf 1957999) (lf 1957999))) (node (node (lf 17043571204107) (lf 139648916504592) (lf 882786895388786708) (lf 17043571204107)) (node (lf 3691405351) (lf 6346436652957855711262) (lf 3691405351) (lf 3691405351)) (node (lf 122060220809366) (lf 139649654702126) (lf 122060220809366) (lf 122060220809366)) (node (lf 69826975031351) (lf 137998775926806) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 118208171532435) (lf 864786796906020910) (lf 140748494520356) (lf 118208171532435)) (node (lf 16980123837) (lf 8265060166213724373022) (lf 16980123837) (lf 16980123837)) (node (lf 778327) (lf 117659958689846) (lf 778327) (lf 778327)) (node (lf 1157564759124410592) (lf 17181311131) (lf 1157564759124410592) (lf 1157564759124410592))) (node (node (lf 88858040197222780681601030) (lf 1008918477656555596) (lf 1044943977013116998) (lf 88858040197222780681601030)) (node (lf 5839069255) (lf 7896107275837910876200) (lf 5839069255) (lf 5839069255)) (node (lf 1892455) (lf 117661435084876) (lf 1892455) (lf 1892455)) (node (lf 3375405) (lf 1153003977105915912) (lf 3375405) (lf 3375405)))) (node (node (node (lf 10134610055) (lf 3482023) (lf 7305586271203111387150) (lf 10134610055)) (node (lf 855780697969082510) (lf 1116988373152940048) (lf 855780697969082510) (lf 855780697969082510)) (node (lf 123709085556937) (lf 9371909854331165917228) (lf 123709085556937) (lf 123709085556937)) (node (lf 16443662547) (lf 1130512367516958732) (lf 16443662547) (lf 16443662547))) (node (node (lf 9346855575561) (lf 1008895937332641822) (lf 1062930883839623188) (lf 9346855575561)) (node (lf 8120623157) (lf 7084324430306089467934) (lf 8120623157) (lf 8120623157)) (node (lf 1549304248285167688) (lf 9150449850652492824628) (lf 1549304248285167688) (lf 1549304248285167688)) (node (lf 140754200461544) (lf 138000521789476) (lf 140754200461544) (lf 140754200461544))) (node (node (lf 156134677839884) (lf 900818892459933748) (lf 1044949473765949476) (lf 156134677839884)) (node (lf 12953575607) (lf 9298167906335885885470) (lf 12953575607) (lf 12953575607)) (node (lf 17248821471) (lf 9150485886046581620800) (lf 17248821471) (lf 17248821471)) (node (lf 3416479) (lf 138002669551686) (lf 3416479) (lf 3416479))) (node (node (lf 97318121808009) (lf 14362001443) (lf 17181311094) (lf 97318121808009)) (node (lf 4899528713) (lf 9371900844932887904296) (lf 4899528713) (lf 4899528713)) (node (lf 66527500738633) (lf 9371909876321398472788) (lf 66527500738633) (lf 66527500738633)) (node (lf 3440955) (lf 140746615472136) (lf 3440955) (lf 3440955))))) (node (node (node (node (lf 1204359) (lf 3342663) (lf 114358337060872) (lf 1204359)) (node (lf 24741897609229) (lf 17046683715) (lf 1098992671576195142) (lf 24741897609229)) (node (lf 1044949476249747592) (lf 9297942734051098345516) (lf 1044949476249747592) (lf 1044949476249747592)) (node (lf 1117020815994978472) (lf 9298276029010826690656) (lf 1117020815994978472) (lf 1117020815994978472))) (node (node (lf 13490266249) (lf 3408255) (lf 96766553669646) (lf 13490266249)) (node (lf 12282388627) (lf 12885426192) (lf 12282388627) (lf 12282388627)) (node (lf 7852433477) (lf 9150404811357684154414) (lf 7852433477) (lf 7852433477)) (node (lf 136905641320661) (lf 1130531059349127182) (lf 136905641320661) (lf 136905641320661))) (node (node (lf 5704687637) (lf 918826693899681832) (lf 891809493309505558) (lf 5704687637)) (node (lf 1548467) (lf 9297942726354516951070) (lf 1548467) (lf 1548467)) (node (lf 2056403) (lf 138550545711156) (lf 2056403) (lf 2056403)) (node (lf 141304224653501) (lf 13959913510) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 15033958558) (lf 1008913531129298998) (lf 1044942872669356070) (lf 15033958558)) (node (lf 581699) (lf 95668786282536) (lf 581699) (lf 581699)) (node (lf 1990891) (lf 9298167925027583557696) (lf 1990891) (lf 1990891)) (node (lf 3211543) (lf 1130537662458789992) (lf 3211543) (lf 3211543)))) (node (node (node (lf 4630618117) (lf 3391835) (lf 8559955859918876213260) (lf 4630618117)) (node (lf 130304007577765) (lf 10603446288) (lf 129756331688044) (lf 130304007577765)) (node (lf 130306155323595) (lf 9297978762848117375020) (lf 130306155323595) (lf 130306155323595)) (node (lf 139104127639725) (lf 96767426232328) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 42334217707533) (lf 116559171977232) (lf 1062927585304739854) (lf 42334217707533)) (node (lf 134702322573477) (lf 1135023662652096528) (lf 134702322573477) (lf 134702322573477)) (node (lf 1761367) (lf 9150539919346505515054) (lf 1761367) (lf 1761367)) (node (lf 9298276040563618513076) (lf 1130512368053829652) (lf 9298276040563618513076) (lf 9298276040563618513076))) (node (node (lf 10256777044238822162438) (lf 918841537910636588) (lf 1153049058022850582) (lf 10256777044238822162438)) (node (lf 4362575925) (lf 9371765731446508404766) (lf 4362575925) (lf 4362575925)) (node (lf 15101305045) (lf 9150485880549023481910) (lf 15101305045) (lf 15101305045)) (node (lf 9445881521099197104318) (lf 13960085659) (lf 9445881521099197104318) (lf 9445881521099197104318))) (node (node (lf 125905692598437) (lf 12885450816) (lf 13959610406) (lf 125905692598437)) (node (lf 112713432342661) (lf 100066832859176) (lf 112713432342661) (lf 112713432342661)) (node (lf 7852564517) (lf 9298122893429356281928) (lf 7852564517) (lf 7852564517)) (node (lf 3195173) (lf 792710509358055432) (lf 3195173) (lf 3195173)))) (node (node (node (lf 1006706695) (lf 3178857) (lf 936856484028383244) (lf 1006706695)) (node (lf 34637770711055) (lf 864785690750451728) (lf 34637770711055) (lf 34637770711055)) (node (lf 8707854109071898132620) (lf 8265060173910305767468) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 69826438291503) (lf 140747891343368) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 3154255887) (lf 783715955963707422) (lf 891809493175287828) (lf 3154255887)) (node (lf 7986405399) (lf 7379454321087469649950) (lf 7986405399) (lf 7986405399)) (node (lf 6510272597) (lf 7527091336166825705524) (lf 6510272597) (lf 6510272597)) (node (lf 66528440393833) (lf 1130512368188047382) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 118209782145159) (lf 963865983540641827) (lf 1044931881579905060) (lf 118209782145159)) (node (lf 1135012671898681516) (lf 7896161313535881281566) (lf 1135012671898681516) (lf 1135012671898681516)) (node (lf 778271) (lf 9298167919530025418806) (lf 778271) (lf 778271)) (node (lf 1157564758855778496) (lf 114362363895876) (lf 1157564758855778496) (lf 1157564758855778496))) (node (node (lf 88859811120685952352403462) (lf 1135019267223158860) (lf 129756332163180) (lf 88859811120685952352403462)) (node (lf 127007083520135) (lf 9371846801737359360040) (lf 127007083520135) (lf 127007083520135)) (node (lf 7047274535) (lf 9298167931624653324364) (lf 7047274535) (lf 7047274535)) (node (lf 3359023) (lf 936838891573641224) (lf 3359023) (lf 3359023)))) (node (node (node (lf 1122313) (lf 3162487) (lf 7231862345302922264590) (lf 1122313)) (node (lf 1071961176731410574) (lf 900818886352863248) (lf 1071961176731410574) (lf 1071961176731410574)) (node (lf 15034097868) (lf 9371954890327439704108) (lf 15034097868) (lf 15034097868)) (node (lf 2007157) (lf 1062934733606715404) (lf 2007157) (lf 2007157))) (node (node (lf 149534722342920) (lf 1116982328389730334) (lf 7305649325995941199894) (lf 149534722342920)) (node (lf 4362510377) (lf 7895981169550786134046) (lf 4362510377) (lf 4362510377)) (node (lf 761931) (lf 9150485879449511854132) (lf 761931) (lf 761931)) (node (lf 140754200461544) (lf 1130512369127571492) (lf 140754200461544) (lf 140754200461544))) (node (node (lf 1279072875734794252) (lf 963877534721294388) (lf 114360216109092) (lf 1279072875734794252)) (node (lf 12819292335) (lf 139648580960286) (lf 12819292335) (lf 12819292335)) (node (lf 1153045214564942032) (lf 8265060184905422045248) (lf 1153045214564942032) (lf 1153045214564942032)) (node (lf 3383707) (lf 1130533262130511942) (lf 3383707) (lf 3383707))) (node (node (lf 96768365985928) (lf 1117010368419266646) (lf 1044949475913433156) (lf 96768365985928)) (node (lf 57729259970569) (lf 9298122875837170237480) (lf 57729259970569) (lf 57729259970569)) (node (lf 13282128667113555558440) (lf 136353669906516) (lf 13282128667113555558440) (lf 13282128667113555558440)) (node (lf 3350935) (lf 1044931879700856840) (lf 3350935) (lf 3350935)))))) (node (node (node (node (node (lf 155653) (lf 3522881) (lf 8560172030501967134728) (lf 155653)) (node (lf 1044931881915941000) (lf 15033172035) (lf 140751448604740) (lf 1044931881915941000)) (node (lf 128107132035271) (lf 136350717116456) (lf 128107132035271) (lf 128107132035271)) (node (lf 136904835915945) (lf 9372081013107238862932) (lf 136904835915945) (lf 136904835915945))) (node (node (lf 9740061023700435124228) (lf 3449251) (lf 891790796242862094) (lf 9740061023700435124228)) (node (lf 106114751766697) (lf 1144013269854748688) (lf 106114751766697) (lf 106114751766697)) (node (lf 14430150867) (lf 9372080991117006307372) (lf 14430150867) (lf 14430150867)) (node (lf 68727597867093) (lf 140754333827084) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 10134659219) (lf 1135014319085289502) (lf 96767089885206) (lf 10134659219)) (node (lf 1405189058061565992) (lf 9371720695450234617886) (lf 1405189058061565992) (lf 1405189058061565992)) (node (lf 12765696389844770111562) (lf 9150503893848021368884) (lf 12765696389844770111562) (lf 12765696389844770111562)) (node (lf 2056435) (lf 1130534359360454692) (lf 2056435) (lf 2056435))) (node (node (lf 1288081174635470862) (lf 1135006073083625524) (lf 140748495175716) (lf 1288081174635470862)) (node (lf 17114325151) (lf 7084324435803647606824) (lf 17114325151) (lf 17114325151)) (node (lf 843811) (lf 8265096213702441074752) (lf 843811) (lf 843811)) (node (lf 3326217) (lf 140754334302278) (lf 3326217) (lf 3326217)))) (node (node (node (lf 1597579) (lf 3359055) (lf 9003074032256896827400) (lf 1597579)) (node (lf 11068532857727317475340) (lf 1144052854756982908) (lf 1062958371630317638) (lf 11068532857727317475340)) (node (lf 15772262603) (lf 98967589650476) (lf 15772262603) (lf 15772262603)) (node (lf 15906726091) (lf 139654889193596) (lf 15906726091) (lf 15906726091))) (node (node (lf 11476770955) (lf 107213658325008) (lf 936857583674245134) (lf 11476770955)) (node (lf 3557187621) (lf 954873077803057168) (lf 3557187621) (lf 3557187621)) (node (lf 134704470319301) (lf 7822284274044454305838) (lf 134704470319301) (lf 134704470319301)) (node (lf 139104933028069) (lf 140754333843470) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 12147925125) (lf 11274838056) (lf 8560172038198548529174) (lf 12147925125)) (node (lf 1564843) (lf 7896017198347805163550) (lf 1564843) (lf 1564843)) (node (lf 1810525) (lf 7527136373262611120182) (lf 1810525) (lf 1810525)) (node (lf 9335178535360133824700) (lf 138004547862566) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 1351843) (lf 1135014320695902262) (lf 140750642249766) (lf 1351843)) (node (lf 1663171) (lf 7084360464600666636328) (lf 1663171) (lf 1663171)) (node (lf 1597603) (lf 9298276011418640646208) (lf 1597603) (lf 1597603)) (node (lf 3391773) (lf 1099008061853302892) (lf 3391773) (lf 3391773)))) (node (node (node (lf 10000343173) (lf 3375457) (lf 9002749775282748817420) (lf 10000343173)) (node (lf 130304812884133) (lf 819747494782369808) (lf 9003074085033454960744) (lf 130304812884133)) (node (lf 130306155323589) (lf 7896071249239915102252) (lf 130306155323589) (lf 130306155323589)) (node (lf 139104127393965) (lf 1130512367248523272) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 94567463469188) (lf 1335312) (lf 7231799298206673846292) (lf 94567463469188)) (node (lf 846776247694688404) (lf 1117015860944044048) (lf 846776247694688404) (lf 846776247694688404)) (node (lf 65426781003799) (lf 9371909855430677545006) (lf 65426781003799) (lf 65426781003799)) (node (lf 69827109511283) (lf 1130534358286712852) (lf 69827109511283) (lf 69827109511283))) (node (node (lf 10671546503) (lf 11544059948) (lf 882795691481808932) (lf 10671546503)) (node (lf 499765) (lf 9150449838557864919070) (lf 499765) (lf 499765)) (node (lf 16980353229) (lf 9150503894947532996662) (lf 16980353229) (lf 16980353229)) (node (lf 141304358969569) (lf 138004548419692) (lf 141304358969569) (lf 141304358969569))) (node (node (lf 125906229436549) (lf 963880284506996808) (lf 129750291808294) (lf 125906229436549)) (node (lf 125908377182341) (lf 7527136365566029725736) (lf 125908377182341) (lf 125908377182341)) (node (lf 15638241445) (lf 9372062992111659581512) (lf 15638241445) (lf 15638241445)) (node (lf 3162407) (lf 8707529810309797806088) (lf 3162407) (lf 3162407)))) (node (node (node (lf 2617368583) (lf 3178861) (lf 1153049057351761932) (lf 2617368583)) (node (lf 11142328850567594819598) (lf 1116987273641295888) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 7449698319) (lf 116559775957036) (lf 7449698319) (lf 7449698319)) (node (lf 139654017663206) (lf 1130484879725854732) (lf 139654017663206) (lf 139654017663206))) (node (node (lf 96217938911367) (lf 918841536971112478) (lf 8560172037099036901396) (lf 96217938911367)) (node (lf 12752183474) (lf 92369580261406) (lf 12752183474) (lf 12752183474)) (node (lf 8120885321) (lf 9150404814656219037748) (lf 8120885321) (lf 8120885321)) (node (lf 991351) (lf 85222218448918) (lf 991351) (lf 991351))) (node (node (lf 1220745) (lf 1116988373152940067) (lf 8707745998485074772004) (lf 1220745)) (node (lf 8523358271) (lf 8265105202209998159902) (lf 8523358271) (lf 8523358271)) (node (lf 17114587351) (lf 9298276005921082507318) (lf 17114587351) (lf 17114587351)) (node (lf 3219847) (lf 1130533261996294212) (lf 3219847) (lf 3219847))) (node (node (lf 2751782921) (lf 1008922875703066708) (lf 127555160948840) (lf 2751782921)) (node (lf 8486466154191170060422) (lf 9298077839840896450600) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 7986798631) (lf 9298276018015710412876) (lf 7986798631) (lf 7986798631)) (node (lf 3424565) (lf 96766150361096) (lf 3424565) (lf 3424565))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3260741) (lf 936857583271591944) (lf 77978150488493595035746308)) (node (lf 11745468587) (lf 1144037461594194016) (lf 9003074065242245660740) (lf 11745468587)) (node (lf 114912455598217) (lf 9372080988917983051816) (lf 114912455598217) (lf 114912455598217)) (node (lf 128108474212521) (lf 136353804124246) (lf 128108474212521) (lf 128108474212521))) (node (node (lf 9740205152083120300038) (lf 3391869) (lf 1071934784022036494) (lf 9740205152083120300038)) (node (lf 105564995944616) (lf 963870381587218448) (lf 105564995944616) (lf 105564995944616)) (node (lf 14430134419) (lf 8264952088618760306734) (lf 14430134419) (lf 14430134419)) (node (lf 68727329300565) (lf 137998239055886) (lf 68727329300565) (lf 68727329300565))) (node (node (lf 14161207443) (lf 774711505823563816) (lf 1044917583901671446) (lf 14161207443)) (node (lf 499755) (lf 7379481342685233922078) (lf 499755) (lf 499755)) (node (lf 2056413) (lf 8265105214304626065460) (lf 2056413) (lf 2056413)) (node (lf 14020088513050675347516) (lf 140754334023716) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 14966579343) (lf 900827140072210486) (lf 127555160834086) (lf 14966579343)) (node (lf 12953575601) (lf 8264916056523206393896) (lf 12953575601) (lf 12953575601)) (node (lf 1990885) (lf 9371900858127027437632) (lf 1990885) (lf 1990885)) (node (lf 3408145) (lf 138004548681836) (lf 3408145) (lf 3408145)))) (node (node (node (lf 1089541) (lf 3359063) (lf 1153055654153191432) (lf 1089541)) (node (lf 97318390292621) (lf 783713199668314128) (lf 140750776877126) (lf 97318390292621)) (node (lf 1679437) (lf 7379517379178834346028) (lf 1679437) (lf 1679437)) (node (lf 15772246187) (lf 698139315229851656) (lf 15772246187) (lf 15772246187))) (node (node (lf 13624500363) (lf 100066497314832) (lf 1062963870799069198) (lf 13624500363)) (node (lf 64324987412501) (lf 1135017065582231568) (lf 64324987412501) (lf 64324987412501)) (node (lf 134704470204565) (lf 9371810776238875213870) (lf 134704470204565) (lf 134704470204565)) (node (lf 136905641205941) (lf 1130493676355878932) (lf 136905641205941) (lf 136905641205941))) (node (node (lf 954862087049461892) (lf 783720904101576748) (lf 936857584211116054) (lf 954862087049461892)) (node (lf 1466523) (lf 7084369466302363254814) (lf 1466523) (lf 1466523)) (node (lf 794717) (lf 105565330604086) (lf 794717) (lf 794717)) (node (lf 14093884496544365527102) (lf 16845291558) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 29140078370853) (lf 918839888039215168) (lf 1071965570347876390) (lf 29140078370853)) (node (lf 97926681115943860034904130) (lf 8264952085320225423400) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 7852597349) (lf 112163608428616) (lf 7852597349) (lf 7852597349)) (node (lf 3522845) (lf 138004547944556) (lf 3522845) (lf 3522845)))) (node (node (node (lf 11074117765) (lf 3514795) (lf 140746883907596) (lf 11074117765)) (node (lf 8707655931444491223180) (lf 954855485616750608) (lf 140753058578536) (lf 8707655931444491223180)) (node (lf 130306155323533) (lf 9371810775139363586092) (lf 130306155323533) (lf 130306155323533)) (node (lf 1135037413930401964) (lf 1130531058946473992) (lf 1135037413930401964) (lf 1135037413930401964))) (node (node (lf 918828891447050372) (lf 136347495456784) (lf 7231862348601457147924) (lf 918828891447050372)) (node (lf 9002857884217955877012) (lf 1135043453861691408) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 122609976533143) (lf 9371954891426951331886) (lf 122609976533143) (lf 122609976533143)) (node (lf 69826975260759) (lf 738675561106538518) (lf 69826975260759) (lf 69826975260759))) (node (node (lf 14429642887) (lf 1144008874291871788) (lf 1062939679260983332) (lf 14429642887)) (node (lf 1024061) (lf 109961766567966) (lf 1024061) (lf 1024061)) (node (lf 794719) (lf 9150539923744552026166) (lf 794719) (lf 794719)) (node (lf 141304224751809) (lf 138005085290612) (lf 141304224751809) (lf 141304224751809))) (node (node (lf 8412526037914533249156) (lf 954875282128011340) (lf 114362364067908) (lf 8412526037914533249156)) (node (lf 8412670170696942895236) (lf 9150449844055423057960) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 16443547845) (lf 9150539935839179931724) (lf 16443547845) (lf 16443547845)) (node (lf 3326247) (lf 7305586267904576503816) (lf 3326247) (lf 3326247)))) (node (node (node (lf 9597689991) (lf 3342701) (lf 792714907807285262) (lf 9597689991)) (node (lf 131403519221903) (lf 900815587817930768) (lf 131403519221903) (lf 131403519221903)) (node (lf 1504262753647902734) (lf 8265105209906579554348) (lf 1504262753647902734) (lf 1504262753647902734)) (node (lf 139654017630382) (lf 96767426265100) (lf 139654017630382) (lf 139654017630382))) (node (node (lf 95668115988618) (lf 963859941058854942) (lf 140751448211476) (lf 95668115988618)) (node (lf 104465887019158) (lf 6420241643651337650206) (lf 104465887019158) (lf 104465887019158)) (node (lf 8120967241) (lf 7822284277342989189172) (lf 8120967241) (lf 8120967241)) (node (lf 991337) (lf 90170355662884) (lf 991337) (lf 991337))) (node (node (lf 1269899) (lf 819754099167117364) (lf 8560181053094384680996) (lf 1269899)) (node (lf 4228243487) (lf 9371909846634584522782) (lf 4228243487) (lf 4228243487)) (node (lf 193520556818524) (lf 7896107289032050409536) (lf 193520556818524) (lf 193520556818524)) (node (lf 3318163) (lf 140750642962500) (lf 3318163) (lf 3318163))) (node (node (lf 7046766629) (lf 1135023665269669972) (lf 140753461706862) (lf 7046766629)) (node (lf 57729259987013) (lf 116559507521576) (lf 57729259987013) (lf 57729259987013)) (node (lf 16040911047) (lf 117661971955796) (lf 16040911047) (lf 16040911047)) (node (lf 3309881) (lf 1044909887320277000) (lf 3309881) (lf 3309881))))) (node (node (node (node (lf 1335429) (lf 3211591) (lf 1062963870396416008) (lf 1335429)) (node (lf 15772016811) (lf 16912449603) (lf 1153055658179723332) (lf 15772016811)) (node (lf 936859236700815496) (lf 8264925065921484406828) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 1049465172316979368) (lf 136354475212896) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 11342520453) (lf 3539325) (lf 891809492772634638) (lf 11342520453)) (node (lf 12282405043) (lf 900825483422728208) (lf 12282405043) (lf 12282405043)) (node (lf 5704933397) (lf 7896026214343152943150) (lf 5704933397) (lf 5704933397)) (node (lf 112434528969722038816768052) (lf 1130512367651176462) (lf 112434528969722038816768052) (lf 112434528969722038816768052))) (node (node (lf 3556941843) (lf 819747502097350696) (lf 82471291240470) (lf 3556941843)) (node (lf 417835) (lf 8264925058224903012382) (lf 417835) (lf 417835)) (node (lf 2056415) (lf 9298167918430513791028) (lf 2056415) (lf 2056415)) (node (lf 141304224719085) (lf 138001863180326) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 1843359) (lf 963870381587324982) (lf 17181311014) (lf 1843359)) (node (lf 17248559281) (lf 9371720700947792756776) (lf 17248559281) (lf 17248559281)) (node (lf 1990887) (lf 9371909865326282195008) (lf 1990887) (lf 1990887)) (node (lf 3195157) (lf 17181925584) (lf 3195157) (lf 3195157)))) (node (node (node (lf 4630585349) (lf 3293529) (lf 6051198665889813790732) (lf 4630585349)) (node (lf 130303739125901) (lf 900806791724777488) (lf 127557308432488) (lf 130303739125901)) (node (lf 12249052438445024641036) (lf 8264961094718503436332) (lf 12249052438445024641036) (lf 12249052438445024641036)) (node (lf 13429720636300764741676) (lf 1130493675550572552) (lf 13429720636300764741676) (lf 13429720636300764741676))) (node (node (lf 1140957189) (lf 109955995164688) (lf 140751448162318) (lf 1140957189)) (node (lf 64324987297813) (lf 1135019264605519888) (lf 64324987297813) (lf 64324987297813)) (node (lf 1098995421161226388) (lf 112161863598126) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 139104664330421) (lf 96766956363796) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 47832447049751) (lf 900814494413422636) (lf 140751448227862) (lf 47832447049751)) (node (lf 2056347) (lf 100066161770526) (lf 2056347) (lf 2056347)) (node (lf 8389369933) (lf 7822320307239519846454) (lf 8389369933) (lf 8389369933)) (node (lf 1153061709118554334) (lf 138001864065092) (lf 1153061709118554334) (lf 1153061709118554334))) (node (node (lf 88255274414894044026257412) (lf 1008913531800387648) (lf 129756331606054) (lf 88255274414894044026257412)) (node (lf 97926681115943859833552900) (lf 7379517376979811090472) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 7315693637) (lf 9298113886230101524552) (lf 7315693637) (lf 7315693637)) (node (lf 3490079) (lf 138005084815476) (lf 3490079) (lf 3490079)))) (node (node (node (lf 13221798021) (lf 3228003) (lf 1062946278478807052) (lf 13221798021)) (node (lf 1433647) (lf 1116985074618007568) (lf 140753461231726) (lf 1433647)) (node (lf 8707854109071898132676) (lf 9371846803936382615596) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 8523735147) (lf 1130537656016338952) (lf 8523735147) (lf 8523735147))) (node (node (lf 17043571204103) (lf 756694358199435294) (lf 114359141711892) (lf 17043571204103)) (node (lf 7986470967) (lf 6420223629252828135454) (lf 7986470967) (lf 7986470967)) (node (lf 118211594469526) (lf 9372080992216517935150) (lf 118211594469526) (lf 118211594469526)) (node (lf 113039213253971786519593014) (lf 96767426347030) (lf 113039213253971786519593014) (lf 113039213253971786519593014))) (node (node (lf 118209782145171) (lf 878307492130979886) (lf 882802294994272292) (lf 118209782145171)) (node (lf 12685058221) (lf 112160789856286) (lf 12685058221) (lf 12685058221)) (node (lf 8523604055) (lf 9150548930943806783542) (lf 8523604055) (lf 8523604055)) (node (lf 1157564759124410560) (lf 17181925552) (lf 1157564759124410560) (lf 1157564759124410560))) (node (node (lf 88859811120685952419553314) (lf 13690830883) (lf 108863463276614) (lf 88859811120685952419553314)) (node (lf 98531217821732469624815622) (lf 109962437656616) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 7449944167) (lf 9371909871923351961676) (lf 7449944167) (lf 7449944167)) (node (lf 3391789) (lf 738665108229881864) (lf 3391789) (lf 3391789)))) (node (node (node (lf 13355835527) (lf 3195253) (lf 936831195394785294) (lf 13355835527)) (node (lf 1071961176731410602) (lf 1144009971319816208) (lf 1071961176731410602) (lf 1071961176731410602)) (node (lf 123159329734856) (lf 123156845821996) (lf 123159329734856) (lf 123159329734856)) (node (lf 16443662515) (lf 114359612309516) (lf 16443662515) (lf 16443662515))) (node (node (lf 1224988445433233416) (lf 10940039198) (lf 738672804811276310) (lf 1224988445433233416)) (node (lf 4362526761) (lf 7379472335485979164702) (lf 4362526761) (lf 4362526761)) (node (lf 1549304248956272712) (lf 9298023803242437673012) (lf 1549304248956272712) (lf 1549304248956272712)) (node (lf 17181909236) (lf 882795697320525860) (lf 17181909236) (lf 17181909236))) (node (node (lf 156136825323532) (lf 918833290969448500) (lf 1062963872275464228) (lf 156136825323532)) (node (lf 12953575599) (lf 9371954882630858309662) (lf 12953575599) (lf 12953575599)) (node (lf 15101305041) (lf 9298059838636526469184) (lf 15101305041) (lf 15101305041)) (node (lf 3482023) (lf 1044943975603830854) (lf 3482023) (lf 3482023))) (node (node (lf 128104984289445) (lf 14362001475) (lf 936857587298123844) (lf 128104984289445)) (node (lf 57729259986953) (lf 8265105207707556298792) (lf 57729259986953) (lf 57729259986953)) (node (lf 57731139051561) (lf 123159530176596) (lf 57731139051561) (lf 57731139051561)) (node (lf 3473723) (lf 882802293115224072) (lf 3473723) (lf 3473723))))) (node (node (node (node (lf 1335431) (lf 3375437) (lf 140751448113160) (lf 1335431)) (node (lf 59926403964941) (lf 1135043456478969976) (lf 114362497810502) (lf 59926403964941)) (node (lf 1044949476249731208) (lf 7084360466799689891884) (lf 1044949476249731208) (lf 1044949476249731208)) (node (lf 1925227) (lf 9372063005305799114848) (lf 1925227) (lf 1925227))) (node (node (lf 900812293645844612) (lf 3473791) (lf 140749300678670) (lf 900812293645844612)) (node (lf 16308953267) (lf 1116998268757737488) (lf 16308953267) (lf 16308953267)) (node (lf 5704818709) (lf 9297978763947629002798) (lf 5704818709) (lf 5704818709)) (node (lf 136905641320629) (lf 1062934733740933134) (lf 136905641320629) (lf 136905641320629))) (node (node (lf 10182981059645083369476) (lf 918841537642201128) (lf 114361021677590) (lf 10182981059645083369476)) (node (lf 1548459) (lf 9371729702649489375262) (lf 1548459) (lf 1548459)) (node (lf 1728667) (lf 139650057355316) (lf 1728667) (lf 1728667)) (node (lf 9445872513900345131228) (lf 16846028838) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 303139) (lf 12215148598) (lf 1062957271447273510) (lf 303139)) (node (lf 614467) (lf 9150368779262130241576) (lf 614467) (lf 614467)) (node (lf 1925315) (lf 9371954901322555981888) (lf 1925315) (lf 1925315)) (node (lf 3277079) (lf 138004279509096) (lf 3277079) (lf 3277079)))) (node (node (node (lf 2483200005) (lf 3473755) (lf 936831195260567564) (lf 2483200005)) (node (lf 103915728511117) (lf 1116979577059786768) (lf 140753461969006) (lf 103915728511117)) (node (lf 114912724082829) (lf 9371765739143089799212) (lf 114912724082829) (lf 114912724082829)) (node (lf 130307900154029) (lf 138000521560072) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 5167751181) (lf 116553870237712) (lf 1098956382323769358) (lf 5167751181)) (node (lf 134702322573461) (lf 1144030862041055248) (lf 134702322573461) (lf 134702322573461)) (node (lf 5839151175) (lf 9371900848231422787630) (lf 5839151175) (lf 5839151175)) (node (lf 9298276040563618382004) (lf 138002669142036) (lf 9298276040563618382004) (lf 9298276040563618382004))) (node (node (lf 10256777044239291965446) (lf 954857689941966892) (lf 1062931983351250966) (lf 10256777044239291965446)) (node (lf 4362575917) (lf 7379562407478526738462) (lf 4362575917) (lf 4362575917)) (node (lf 15101305037) (lf 9371846809433940754486) (lf 15101305037) (lf 15101305037)) (node (lf 1148555359906676926) (lf 16846028976) (lf 1148555359906676926) (lf 1148555359906676926))) (node (node (lf 99517145063557) (lf 13087801408) (lf 17181573158) (lf 99517145063557)) (node (lf 125908377215173) (lf 9150404808059149271080) (lf 125908377215173) (lf 125908377215173)) (node (lf 6778560549) (lf 136352864600136) (lf 6778560549) (lf 6778560549)) (node (lf 3227941) (lf 936825697433911304) (lf 3227941) (lf 3227941)))) (node (node (node (lf 1543577607) (lf 3211625) (lf 1044949472155336716) (lf 1543577607)) (node (lf 61026049777679) (lf 900814488306286608) (lf 61026049777679) (lf 61026049777679)) (node (lf 8707854107422429315212) (lf 112161729380396) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 8523735087) (lf 140754333794312) (lf 8523735087) (lf 8523735087))) (node (node (lf 2080497675) (lf 810737553727979550) (lf 114361021661204) (lf 2080497675)) (node (lf 30239992635415) (lf 7527028273677414498334) (lf 30239992635415) (lf 30239992635415)) (node (lf 5839167561) (lf 7822239241346715402292) (lf 5839167561) (lf 5839167561)) (node (lf 8121147509) (lf 138002669158422) (lf 8121147509) (lf 8121147509))) (node (node (lf 7896026205551422750854) (lf 1008901984982138926) (lf 1062946280089419812) (lf 7896026205551422750854)) (node (lf 1564735) (lf 8265096195010743402526) (lf 1564735) (lf 1564735)) (node (lf 8523603999) (lf 9371954895824997842998) (lf 8523603999) (lf 8523603999)) (node (lf 1157563659344150720) (lf 138002669535300) (lf 1157563659344150720) (lf 1157563659344150720))) (node (node (lf 1384489) (lf 1135019269370642508) (lf 130855843790958) (lf 1384489)) (node (lf 127008023044231) (lf 7822338313941447966760) (lf 127008023044231) (lf 127008023044231)) (node (lf 7986864231) (lf 9371954907919625748556) (lf 7986864231) (lf 7986864231)) (node (lf 3408175) (lf 8560027915313891016712) (lf 3408175) (lf 3408175)))) (node (node (node (lf 22541129293831) (lf 3252619) (lf 936838891976294414) (lf 22541129293831)) (node (lf 1071961176664260750) (lf 954862082686615568) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 15034097864) (lf 136350985551916) (lf 15034097864) (lf 15034097864)) (node (lf 68727597867123) (lf 1130533258238197772) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 149534722326536) (lf 1116979577060089886) (lf 936838892513165334) (lf 149534722326536)) (node (lf 8120705077) (lf 8264916051025648255006) (lf 8120705077) (lf 8120705077)) (node (lf 1007709) (lf 9371846808334429126708) (lf 1007709) (lf 1007709)) (node (lf 1024123) (lf 1044925283906158628) (lf 1024123) (lf 1024123))) (node (node (lf 1302559) (lf 1008905283517022260) (lf 8707908128071660404772) (lf 1302559)) (node (lf 12819292319) (lf 9372062969021915398174) (lf 12819292319) (lf 12819292319)) (node (lf 843877) (lf 112163071557696) (lf 843877) (lf 843877)) (node (lf 3178761) (lf 1130534361642156102) (lf 3178761) (lf 3178761))) (node (node (lf 127555161366692) (lf 1135024764781297750) (lf 1062963874422947908) (lf 127555161366692)) (node (lf 7047028745) (lf 9371909852132142661672) (lf 7047028745) (lf 7047028745)) (node (lf 108807751456828358694338600) (lf 138552693194836) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (node (lf 3375425) (lf 96766151016456) (lf 3375425) (lf 3375425)))))) (node (node (node (node (node (lf 155655) (lf 3547567) (lf 8707745983091911983112) (lf 155655)) (node (lf 1400875) (lf 15033983072) (lf 8707908145663846449220) (lf 1400875)) (node (lf 114912455614601) (lf 138549740404776) (lf 114912455614601) (lf 114912455614601)) (node (lf 128108608430249) (lf 123159664394326) (lf 128108608430249) (lf 128108608430249))) (node (node (lf 9740205138888510980100) (lf 3187075) (lf 114358739058702) (lf 9740205138888510980100)) (node (lf 97318457409704) (lf 864791188308672528) (lf 97318457409704) (lf 97318457409704)) (node (lf 16309199059) (lf 6715425586424339398702) (lf 16309199059) (lf 16309199059)) (node (lf 68727597867061) (lf 738675560569667598) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 12013707411) (lf 1144003926154002462) (lf 882787994900414486) (lf 12013707411)) (node (lf 1405189058732671016) (lf 6641611579735509680158) (lf 1405189058732671016) (lf 1405189058732671016)) (node (lf 1827037) (lf 8265096207105371308084) (lf 1827037) (lf 1827037)) (node (lf 2056427) (lf 1130537657895387172) (lf 2056427) (lf 2056427))) (node (node (lf 10671546511) (lf 1144013272338382900) (lf 107763951239206) (lf 10671546511)) (node (lf 9371810785588483047582) (lf 7527046293573482151976) (lf 9371810785588483047582) (lf 9371810785588483047582)) (node (lf 106994141370981130044981282) (lf 116561118134336) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3195149) (lf 127557308735592) (lf 3195149) (lf 3195149)))) (node (node (node (lf 1335443) (lf 3457359) (lf 1062924286769856520) (lf 1335443)) (node (lf 11068532865973856059404) (lf 1144052856904466556) (lf 1153051260267364422) (lf 11068532865973856059404)) (node (lf 13758980235) (lf 9297969755648862617644) (lf 13758980235) (lf 13758980235)) (node (lf 15906726059) (lf 129752774959212) (lf 15906726059) (lf 15906726059))) (node (node (lf 13624254603) (lf 94568939094032) (lf 891790799464349710) (lf 13624254603)) (node (lf 3557187605) (lf 963880277192015888) (lf 3557187605) (lf 3557187605)) (node (lf 117112149942421) (lf 8265006131814288850990) (lf 117112149942421) (lf 117112149942421)) (node (lf 139104933028053) (lf 698140415546802196) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 14295408773) (lf 13087604776) (lf 8707745990788493377558) (lf 14295408773)) (node (lf 1564827) (lf 8264952079822667284510) (lf 1564827) (lf 1564827)) (node (lf 6510321749) (lf 7822284278442500816950) (lf 6510321749) (lf 6510321749)) (node (lf 2089087) (lf 130852286480422) (lf 2089087) (lf 2089087))) (node (node (lf 1400995) (lf 1144014371850010678) (lf 114362497417254) (lf 1400995)) (node (lf 1728707) (lf 7379508369780556333096) (lf 1728707) (lf 1728707)) (node (lf 8929278100447367282850) (lf 9372062987713613070400) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3440925) (lf 1130537662727225452) (lf 3440925) (lf 3440925)))) (node (node (node (lf 11074084997) (lf 3408225) (lf 96766418796556) (lf 11074084997)) (node (lf 130303739076749) (lf 864783491727163408) (lf 1062977063327989864) (lf 130303739076749)) (node (lf 114912724033677) (lf 8265006130714777223212) (lf 114912724033677) (lf 114912724033677)) (node (lf 1135037413930598604) (lf 114359612276744) (lf 1135037413930598604) (lf 1135037413930598604))) (node (node (lf 112159649513604) (lf 548880) (lf 1153003977911222292) (lf 112159649513604)) (node (lf 1098981675319574692) (lf 16643981328) (lf 1098981675319574692) (lf 1098981675319574692)) (node (lf 65426780905495) (lf 123156980039726) (lf 65426780905495) (lf 65426780905495)) (node (lf 69827109511255) (lf 1130537656821645332) (lf 69827109511255) (lf 69827109511255))) (node (node (lf 12282224791) (lf 13087637548) (lf 891802890870767652) (lf 12282224791)) (node (lf 8389107765) (lf 9298023791147809767454) (lf 8389107765) (lf 8389107765)) (node (lf 1135030266232471756) (lf 9298077847537477845046) (lf 1135030266232471756) (lf 1135030266232471756)) (node (lf 141304358969537) (lf 130853696135278) (lf 141304358969537) (lf 141304358969537))) (node (node (lf 6641602578041397330052) (lf 13423370312) (lf 140753863868454) (lf 6641602578041397330052)) (node (lf 8412670172896167502018) (lf 7822284270745919422504) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 16443613413) (lf 9372081006510169096264) (lf 16443613413) (lf 16443613413)) (node (lf 3211559) (lf 1153002877594271752) (lf 3211559) (lf 3211559)))) (node (node (node (lf 2617434119) (lf 3195245) (lf 1062926485793112076) (lf 2617434119)) (node (lf 97318524510351) (lf 1135001672419213328) (lf 97318524510351) (lf 97318524510351)) (node (lf 7449862215) (lf 9150539918246993887276) (lf 7449862215) (lf 7449862215)) (node (lf 1144045712696983726) (lf 738675560435449868) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 783713206178758790) (lf 954852741804097566) (lf 8707745989688981749780) (lf 783713206178758790)) (node (lf 104465887019158) (lf 9150341752166807830558) (lf 104465887019158) (lf 104465887019158)) (node (lf 6510256201) (lf 9297978767246163886132) (lf 6510256201) (lf 6510256201)) (node (lf 8121131113) (lf 137998776582166) (lf 8121131113) (lf 8121131113))) (node (node (lf 10067542152) (lf 1116988376039227438) (lf 8781532974780047196196) (lf 10067542152)) (node (lf 4228309039) (lf 117658348077086) (lf 4228309039) (lf 4228309039)) (node (lf 14967038111) (lf 9372080996614564446262) (lf 14967038111) (lf 14967038111)) (node (lf 3260675) (lf 1130534361507938372) (lf 3260675) (lf 3260675))) (node (node (lf 7046766631) (lf 14228676692) (lf 140753059053672) (lf 7046766631)) (node (lf 1035945575395639430) (lf 9371864816135868874792) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 6912794663) (lf 9372062994310682837068) (lf 6912794663) (lf 6912794663)) (node (lf 3178809) (lf 882780298319020040) (lf 3178809) (lf 3178809))))) (node (node (node (node (lf 1106053) (lf 3293509) (lf 8560181037701221892104) (lf 1106053)) (node (lf 11611234443) (lf 16644333688) (lf 1062957272118689860) (lf 11611234443)) (node (lf 128106595131529) (lf 7084333445201925619756) (lf 128106595131529) (lf 128106595131529)) (node (lf 136904835670185) (lf 138552827412566) (lf 136904835670185) (lf 136904835670185))) (node (node (lf 9740205152083120300036) (lf 3416479) (lf 78073244729358) (lf 9740205152083120300036)) (node (lf 1466419) (lf 12214255632) (lf 1466419) (lf 1466419)) (node (lf 16309182611) (lf 98967723868206) (lf 16309182611) (lf 16309182611)) (node (lf 68727329300533) (lf 96767426281486) (lf 68727329300533) (lf 68727329300533))) (node (node (lf 14161436819) (lf 783718705078321192) (lf 1062931982679588886) (lf 14161436819)) (node (lf 1007677) (lf 7527055295275178770462) (lf 1007677) (lf 1007677)) (node (lf 1810587) (lf 117659824472116) (lf 1810587) (lf 1810587)) (node (lf 14020088513050675216444) (lf 11812429862) (lf 14020088513050675216444) (lf 14020088513050675216444))) (node (node (lf 105014031999119) (lf 918834390481076278) (lf 130853695766566) (lf 105014031999119)) (node (lf 17248559295) (lf 94569274638376) (lf 17248559295) (lf 17248559295)) (node (lf 1876163) (lf 8265105220901695832128) (lf 1876163) (lf 1876163)) (node (lf 3457297) (lf 138004682899566) (lf 3457297) (lf 3457297)))) (node (node (node (lf 872488965) (lf 3178841) (lf 140746616127496) (lf 872488965)) (node (lf 130304007577771) (lf 810734797835190288) (lf 1062977069367787624) (lf 130304007577771)) (node (lf 42336231399437) (lf 7527091331768779194412) (lf 42336231399437) (lf 42336231399437)) (node (lf 9224444023324234301610) (lf 1130484879457419272) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 7453250302387237781643) (lf 105564055535632) (lf 1071971070053826574) (lf 7453250302387237781643)) (node (lf 3557072917) (lf 954875276826345488) (lf 3557072917) (lf 3557072917)) (node (lf 1098999269653364932) (lf 109962840309806) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 136905641074869) (lf 85222083575828) (lf 136905641074869) (lf 136905641074869))) (node (node (lf 1237015) (lf 810742501865848876) (lf 8560181045397803286550) (lf 1237015)) (node (lf 2056371) (lf 7379517371482252951582) (lf 2056371) (lf 2056371)) (node (lf 6241820749) (lf 9150449851752004452406) (lf 6241820749) (lf 6241820749)) (node (lf 115457101795695841518534718) (lf 17181138982) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 88253503491431971867082756) (lf 954868685058244672) (lf 108859570569254) (lf 88253503491431971867082756)) (node (lf 97926090784102505085681668) (lf 9150395800859894513704) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 7047258181) (lf 9371864833728054919240) (lf 7047258181) (lf 7047258181)) (node (lf 3359007) (lf 140754334613612) (lf 3359007) (lf 3359007)))) (node (node (node (lf 13221601413) (lf 3539297) (lf 882802293383659532) (lf 13221601413)) (node (lf 8707709976289488486540) (lf 963862685005709328) (lf 1071986461606002796) (lf 8707709976289488486540)) (node (lf 130306960629957) (lf 7822320301741961707564) (lf 130306960629957) (lf 130306960629957)) (node (lf 9298226494919463764140) (lf 1062934733338279944) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 112161729912964) (lf 138549404860432) (lf 936838892378947604) (lf 112161729912964)) (node (lf 1098981675319459988) (lf 1144050653250650128) (lf 1098981675319459988) (lf 1098981675319459988)) (node (lf 122060220809414) (lf 136351119769646) (lf 122060220809414) (lf 122060220809414)) (node (lf 69826975260727) (lf 1130493676490096662) (lf 69826975260727) (lf 69826975260727))) (node (node (lf 14429905047) (lf 810743601377476654) (lf 1071946878649942052) (lf 14429905047)) (node (lf 12953559221) (lf 9150485867354883948574) (lf 12953559221) (lf 12953559221)) (node (lf 8523620447) (lf 9298113876334496874550) (lf 8523620447) (lf 8523620447)) (node (lf 141304224555201) (lf 11812429942) (lf 141304224555201) (lf 141304224555201))) (node (node (lf 8412526040113556504708) (lf 954875284275494988) (lf 140750643134532) (lf 8412526040113556504708)) (node (lf 8412670172895966150788) (lf 9298023796645367906344) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 16443547813) (lf 9371900864724097204300) (lf 16443547813) (lf 16443547813)) (node (lf 3309867) (lf 8559964864919107715080) (lf 3309867) (lf 3309867)))) (node (node (node (lf 10134560903) (lf 3162479) (lf 675618011981463566) (lf 10134560903)) (node (lf 131403384971407) (lf 954858784151683088) (lf 131403384971407) (lf 131403384971407)) (node (lf 1504262754990112782) (lf 117659287601196) (lf 1504262754990112782) (lf 1504262754990112782)) (node (lf 1990771) (lf 96766419492876) (lf 1990771) (lf 1990771))) (node (node (lf 95668115988614) (lf 963857187447791646) (lf 8707908119275567382548) (lf 95668115988614)) (node (lf 4362526773) (lf 6641602572536254922782) (lf 4362526773) (lf 4362526773)) (node (lf 1549291054145634376) (lf 8265006135112823734324) (lf 1549291054145634376) (lf 1549291054145634376)) (node (lf 141303956283625) (lf 137999715450916) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 4093812749) (lf 819754092724666420) (lf 891802894092255268) (lf 4093812749)) (node (lf 8523341871) (lf 123155906297886) (lf 8523341871) (lf 8523341871)) (node (lf 141302345490641) (lf 8265042170506912530496) (lf 141302345490641) (lf 141302345490641)) (node (lf 3326211) (lf 140754334285892) (lf 3326211) (lf 3326211))) (node (node (lf 57727112224777) (lf 1135023667417153620) (lf 134152230715508) (lf 57727112224777)) (node (lf 40136939708425) (lf 9150539916047970631720) (lf 40136939708425) (lf 40136939708425)) (node (lf 130857454854342) (lf 9150548947436481200212) (lf 130857454854342) (lf 130857454854342)) (node (lf 3359035) (lf 1062924286098194440) (lf 3359035) (lf 3359035))))) (node (node (node (node (lf 1597573) (lf 3260743) (lf 1071971069651173384) (lf 1597573)) (node (lf 8633859947400709554314) (lf 16913031292) (lf 140750642659396) (lf 8633859947400709554314)) (node (lf 8560226109437932765320) (lf 95669054717996) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 9150634525732254580904) (lf 138553498501216) (lf 9150634525732254580904) (lf 9150634525732254580904))) (node (node (lf 13490004101) (lf 3359103) (lf 114361021612046) (lf 13490004101)) (node (lf 12148170899) (lf 918839882200645648) (lf 12148170899) (lf 12148170899)) (node (lf 46734814781461) (lf 8264961095818015064110) (lf 46734814781461) (lf 46734814781461)) (node (lf 112434676557187076642734132) (lf 114359612325902) (lf 112434676557187076642734132) (lf 112434676557187076642734132))) (node (node (lf 5704425491) (lf 864783498371137576) (lf 140747554996246) (lf 5704425491)) (node (lf 11585104751533025017898) (lf 95668115193886) (lf 11585104751533025017898) (lf 11585104751533025017898)) (node (lf 1826971) (lf 9371954894725486215220) (lf 1826971) (lf 1826971)) (node (lf 141304224719037) (lf 108862053597222) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 15101075615) (lf 963877534855512118) (lf 891820483057057830) (lf 15101075615)) (node (lf 1153027620231151792) (lf 7527055300772736909352) (lf 1153027620231151792) (lf 1153027620231151792)) (node (lf 1892547) (lf 123158187999296) (lf 1892547) (lf 1892547)) (node (lf 3277077) (lf 1062977065811017832) (lf 3277077) (lf 3277077)))) (node (node (node (lf 1409392645) (lf 3342681) (lf 792714907673067532) (lf 1409392645)) (node (lf 103915728511141) (lf 918821190502694928) (lf 140753059315816) (lf 103915728511141)) (node (lf 12249124504285601153036) (lf 100067101294636) (lf 12249124504285601153036) (lf 12249124504285601153036)) (node (lf 110016824868412175078228012) (lf 85221278269448) (lf 110016824868412175078228012) (lf 110016824868412175078228012))) (node (node (lf 3020038157) (lf 109964249595920) (lf 1044913186795225102) (lf 3020038157)) (node (lf 93091568025196665124454420) (lf 14227767312) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 9003002017000365523092) (lf 9150503890549486485550) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 134705544077493) (lf 138000521658388) (lf 134705544077493) (lf 134705544077493))) (node (node (lf 10256777031044682629126) (lf 900827139401121836) (lf 8707908120375079010326) (lf 10256777031044682629126)) (node (lf 9224227824150015983770) (lf 9150404802561591132190) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 761933) (lf 7896107283534492270646) (lf 761933) (lf 761933)) (node (lf 1153061709118554302) (lf 108863463579718) (lf 1153061709118554302) (lf 1153061709118554302))) (node (node (lf 99517413531813) (lf 12885426211) (lf 130855843250214) (lf 99517413531813)) (node (lf 117111747322053) (lf 7822239234749645635624) (lf 117111747322053) (lf 117111747322053)) (node (lf 7315693605) (lf 9371900862525073948744) (lf 7315693605) (lf 7315693605)) (node (lf 3522847) (lf 140754334679156) (lf 3522847) (lf 3522847)))) (node (node (node (lf 7231862348606289805445) (lf 3309923) (lf 1098975075497836556) (lf 7231862348606289805445)) (node (lf 25841409253391) (lf 1134999473395925008) (lf 140753863884916) (lf 25841409253391)) (node (lf 8117504253868195217548) (lf 7822338316140471222316) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 69826438324271) (lf 85221278924808) (lf 69826438324271) (lf 69826438324271))) (node (node (lf 25840603766799) (lf 878294296917508126) (lf 1044916484390043668) (lf 25840603766799)) (node (lf 3691307031) (lf 6715371534432717832222) (lf 3691307031) (lf 3691307031)) (node (lf 122060220711062) (lf 7084369478396991160372) (lf 122060220711062) (lf 122060220711062)) (node (lf 113038991888536552793096246) (lf 138000521674774) (lf 113038991888536552793096246) (lf 113038991888536552793096246))) (node (node (lf 100615985488007) (lf 918829992434565166) (lf 891809494249029668) (lf 100615985488007)) (node (lf 16980091061) (lf 9150503881753393463326) (lf 16980091061) (lf 16980091061)) (node (lf 6376054815) (lf 123157516910646) (lf 6376054815) (lf 6376054815)) (node (lf 9482770506747171569856) (lf 891820488761327684) (lf 9482770506747171569856) (lf 9482770506747171569856))) (node (node (lf 88859811084653856798556166) (lf 13691543628) (lf 140750777352262) (lf 88859811084653856798556166)) (node (lf 127008023060679) (lf 9150485872852442087464) (lf 127008023060679) (lf 127008023060679)) (node (lf 7986815079) (lf 123158993305676) (lf 7986815079) (lf 7986815079)) (node (lf 3457325) (lf 792723703497785352) (lf 3457325) (lf 3457325)))) (node (node (node (lf 13355901063) (lf 3277173) (lf 675618017350172686) (lf 13355901063)) (node (lf 1071953480082866318) (lf 819754091852234768) (lf 1071953480082866318) (lf 1071953480082866318)) (node (lf 123159329734856) (lf 9150593961442522431532) (lf 123159329734856) (lf 123159329734856)) (node (lf 16309182643) (lf 138002669076492) (lf 16309182643) (lf 16309182643))) (node (node (lf 1224988445433233416) (lf 10603749406) (lf 792723704437309462) (lf 1224988445433233416)) (node (lf 8120705079) (lf 7527046288075924013086) (lf 8120705079) (lf 8120705079)) (node (lf 1549304248956256328) (lf 9371810779537410097204) (lf 1549304248956256328) (lf 1549304248956256328)) (node (lf 16712106216) (lf 1130511269615927332) (lf 16712106216) (lf 16712106216))) (node (node (lf 156136825651220) (lf 954862087988478004) (lf 1071971071530221604) (lf 156136825651220)) (node (lf 12953575583) (lf 136350046027806) (lf 12953575583) (lf 12953575583)) (node (lf 17248821469) (lf 9371846814931498893376) (lf 17248821469) (lf 17248821469)) (node (lf 3514795) (lf 1130531063107223622) (lf 3514795) (lf 3514795))) (node (node (lf 128104447385737) (lf 14362894422) (lf 8560181070686570725444) (lf 128104447385737)) (node (lf 7047028805) (lf 117659019165736) (lf 7047028805) (lf 7047028805)) (node (lf 13282196222757368004680) (lf 9298167936022699835476) (lf 13282196222757368004680) (lf 13282196222757368004680)) (node (lf 3506491) (lf 891809492369981448) (lf 3506491) (lf 3506491))))) (node (node (node (node (lf 1597575) (lf 3391821) (lf 8707908112678497615880) (lf 1597575)) (node (lf 59926403915789) (lf 1135043458626453624) (lf 140751448621126) (lf 59926403915789)) (node (lf 1663051) (lf 7379508371979579588652) (lf 1663051) (lf 1663051)) (node (lf 7449976939) (lf 9372081019704308629600) (lf 7449976939) (lf 7449976939))) (node (node (lf 1006739467) (lf 3506559) (lf 936856484162600974) (lf 1006739467)) (node (lf 16308920467) (lf 1135012667535654928) (lf 16308920467) (lf 16308920467)) (node (lf 7852433429) (lf 9371765740242601426990) (lf 7852433429) (lf 7852433429)) (node (lf 139104664576213) (lf 1130537656418992142) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 12147925139) (lf 963877533915988008) (lf 1044931880640380950) (lf 12147925139)) (node (lf 1548443) (lf 7084360459103108497438) (lf 1548443) (lf 1548443)) (node (lf 2056395) (lf 9298276004821570879540) (lf 2056395) (lf 2056395)) (node (lf 9445872513900345131196) (lf 127553751547942) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 319523) (lf 1116992774085738550) (lf 1071964470836232230) (lf 319523)) (node (lf 680003) (lf 9297942731852075089960) (lf 680003) (lf 680003)) (node (lf 1925283) (lf 136352327729216) (lf 1925283) (lf 1925283)) (node (lf 3293463) (lf 140754334580840) (lf 3293463) (lf 3293463)))) (node (node (node (lf 4630683653) (lf 3490139) (lf 792723703766220812) (lf 4630683653)) (node (lf 130304812916909) (lf 1134993975837704208) (lf 134154378199156) (lf 130304812916909)) (node (lf 130305886871749) (lf 7379562415175108132908) (lf 130305886871749) (lf 130305886871749)) (node (lf 139104127590605) (lf 882790748243132424) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 81000834017446539126980612) (lf 117653516083216) (lf 1153055654555844622) (lf 81000834017446539126980612)) (node (lf 103915996881045) (lf 14362001424) (lf 103915996881045) (lf 103915996881045)) (node (lf 7986667591) (lf 8265105211006091182126) (lf 7986667591) (lf 7986667591)) (node (lf 9150688575524852891828) (lf 1130531059751780372) (lf 9150688575524852891828) (lf 9150688575524852891828))) (node (node (lf 10671546515) (lf 963864884028997667) (lf 1153055655092715542) (lf 10671546515)) (node (lf 532541) (lf 7527136360068471586846) (lf 532541) (lf 532541)) (node (lf 16980386013) (lf 7822338321638029361206) (lf 16980386013) (lf 16980386013)) (node (lf 141304359002361) (lf 127555161251944) (lf 141304359002361) (lf 141304359002361))) (node (node (lf 125906229469349) (lf 1135012670153392192) (lf 1062977062656868390) (lf 125906229469349)) (node (lf 117111478853765) (lf 9297978760649094119464) (lf 117111478853765) (lf 117111478853765)) (node (lf 15906709733) (lf 138551887888456) (lf 15906709733) (lf 15906709733)) (node (lf 3260709) (lf 1152998479547695112) (lf 3260709) (lf 3260709)))) (node (node (node (lf 2617319431) (lf 3260777) (lf 1098992667683880972) (lf 2617319431)) (node (lf 11142112669538808283150) (lf 918828887084204048) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 8707854109071898083468) (lf 9150503889449974857772) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 13503584176538450182190) (lf 698136016963354636) (lf 13503584176538450182190) (lf 13503584176538450182190))) (node (node (lf 3154370575) (lf 819744752982736926) (lf 1098975076034707476) (lf 3154370575)) (node (lf 65424633258007) (lf 7822176178857304195102) (lf 65424633258007) (lf 65424633258007)) (node (lf 8120885333) (lf 7896026217641687826484) (lf 8120885333) (lf 8120885333)) (node (lf 8121147509) (lf 1130531059885998102) (lf 8121147509) (lf 8121147509))) (node (node (lf 1237141) (lf 11677319203) (lf 96768030064676) (lf 1237141)) (node (lf 4362592311) (lf 116558836432926) (lf 4362592311) (lf 4362592311)) (node (lf 15101321431) (lf 136351656640566) (lf 15101321431) (lf 15101321431)) (node (lf 3162371) (lf 1044942876092203076) (lf 3162371) (lf 3162371))) (node (node (lf 2751782949) (lf 1144026466477916236) (lf 134154378674292) (lf 2751782949)) (node (lf 1035945575462789314) (lf 8265060171711282511912) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 7449927751) (lf 136353133035596) (lf 7449927751) (lf 7449927751)) (node (lf 3457327) (lf 8707601867903835865096) (lf 3457327) (lf 3457327)))) (node (node (node (lf 40133315338247) (lf 3277175) (lf 738668412133474318) (lf 40133315338247)) (node (lf 97318524526761) (lf 12080021520) (lf 97318524526761) (lf 97318524526761)) (node (lf 123159329734856) (lf 138550008840236) (lf 123159329734856) (lf 123159329734856)) (node (lf 66528306159669) (lf 1130537656284774412) (lf 66528306159669) (lf 66528306159669))) (node (node (lf 1204243) (lf 1116999920575774750) (lf 8560027923010472411158) (lf 1204243)) (node (lf 8120606761) (lf 94568603549726) (lf 8120606761) (lf 8120606761)) (node (lf 778315) (lf 7822338320538517733428) (lf 778315) (lf 778315)) (node (lf 1040507) (lf 1130531060825522212) (lf 1040507) (lf 1040507))) (node (node (lf 1288063580368977934) (lf 1008913530995081268) (lf 1044925281423130660) (lf 1288063580368977934)) (node (lf 17114325175) (lf 9372080983420424912926) (lf 17114325175) (lf 17114325175)) (node (lf 942181) (lf 9150503900445091135552) (lf 942181) (lf 942181)) (node (lf 3211529) (lf 1130537660177088582) (lf 3211529) (lf 3211529))) (node (node (lf 1044931881915941000) (lf 1135024766928781398) (lf 1071971073677705284) (lf 1044931881915941000)) (node (lf 114912455614661) (lf 123156577386536) (lf 114912455614661) (lf 114912455614661)) (node (lf 13282196222757367775272) (lf 139652204838996) (lf 13282196222757367775272) (lf 13282196222757367775272)) (node (lf 3408193) (lf 140749300629512) (lf 3408193) (lf 3408193)))))) (node (node (node (node (node (lf 286727) (lf 3178821) (lf 882780301674709000) (lf 286727)) (node (lf 3154485291) (lf 1135030262339436640) (lf 1044942873609175108) (lf 3154485291)) (node (lf 128106595147913) (lf 9298275998224501112872) (lf 128106595147913) (lf 128106595147913)) (node (lf 136904835899593) (lf 9150593984532266614870) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 79791760605864921497911300) (lf 3219847) (lf 1044913185855160334) (lf 79791760605864921497911300)) (node (lf 105564995961004) (lf 918834384642424848) (lf 105564995961004) (lf 105564995961004)) (node (lf 14295916691) (lf 7822230230848925761582) (lf 14295916691) (lf 14295916691)) (node (lf 66528306044981) (lf 1130493675953225742) (lf 66528306044981) (lf 66528306044981))) (node (node (lf 14161191059) (lf 1144001175226966046) (lf 891795194289373206) (lf 14161191059)) (node (lf 1405189058732654632) (lf 6715398556030482104350) (lf 1405189058732654632) (lf 1405189058732654632)) (node (lf 1810643) (lf 116560312827956) (lf 1810643) (lf 1810643)) (node (lf 2072701) (lf 137999716106276) (lf 2072701) (lf 2072701))) (node (node (lf 14966579351) (lf 864791194952532022) (lf 108863462883366) (lf 14966579351)) (node (lf 1581121) (lf 7822194198753371848744) (lf 1581121) (lf 1581121)) (node (lf 1892581) (lf 9150539929242110165056) (lf 1892581) (lf 1892581)) (node (lf 3162383) (lf 138004280246376) (lf 3162383) (lf 3162383)))) (node (node (node (lf 1597587) (lf 3539279) (lf 1153051256106614792) (lf 1597587)) (node (lf 11068532865973856010252) (lf 756691601501437968) (lf 1153052359779008582) (lf 11068532865973856010252)) (node (lf 15772246155) (lf 9371756731943835041836) (lf 15772246155) (lf 15772246155)) (node (lf 16040943819) (lf 1130480481410842632) (lf 16040943819) (lf 16040943819))) (node (node (lf 11476787339) (lf 95668450738192) (lf 1153030365788028942) (lf 11476787339)) (node (lf 29140480991253) (lf 13422362640) (lf 29140480991253) (lf 29140480991253)) (node (lf 134705007206597) (lf 105564793733166) (lf 134705007206597) (lf 134705007206597)) (node (lf 139104933028021) (lf 1130485979774369812) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 14295670933) (lf 1135014319756378152) (lf 882787998256103446) (lf 14295670933)) (node (lf 2056383) (lf 98966650126366) (lf 2056383) (lf 2056383)) (node (lf 6510321741) (lf 7896071254737473241142) (lf 6510321741) (lf 6510321741)) (node (lf 14093884496544902529086) (lf 138004682096678) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 1466531) (lf 1144021519950659638) (lf 1044943972181000230) (lf 1466531)) (node (lf 1613893) (lf 7822230227550390878248) (lf 1613893) (lf 1613893)) (node (lf 1876069) (lf 9372081002112122585152) (lf 1876069) (lf 1876069)) (node (lf 3473693) (lf 129752774918252) (lf 3473693) (lf 3473693)))) (node (node (node (lf 13221568645) (lf 3473761) (lf 882782497342275596) (lf 13221568645)) (node (lf 6936768500368374268044) (lf 900812289282998288) (lf 1099005860347019368) (lf 6936768500368374268044)) (node (lf 130306960662733) (lf 105564659515436) (lf 130306960662733) (lf 130306960662733)) (node (lf 1135037413930598572) (lf 138002669043720) (lf 1135037413930598572) (lf 1135037413930598572))) (node (node (lf 918828891447050372) (lf 1597456) (lf 738671705299648532) (lf 918828891447050372)) (node (lf 1098981675319574676) (lf 16912449552) (lf 1098981675319574676) (lf 1098981675319574676)) (node (lf 103367511432038389123694614) (lf 9150593962542034059310) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 69827109511223) (lf 137998642364436) (lf 69827109511223) (lf 69827109511223))) (node (node (lf 14429708439) (lf 1116987276527599660) (lf 114360215453732) (lf 14429708439)) (node (lf 499757) (lf 9371810767442782191646) (lf 499757) (lf 499757)) (node (lf 1826911) (lf 8265096208204882935862) (lf 1826911) (lf 1826911)) (node (lf 141304358772929) (lf 138004682637422) (lf 141304358772929) (lf 141304358772929))) (node (node (lf 8412526040113757855906) (lf 1135017070347386952) (lf 17180835878) (lf 8412526040113757855906)) (node (lf 7822338331541218279556) (lf 8265006128515753967656) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 15906676933) (lf 8265096220299510841420) (lf 15906676933) (lf 15906676933)) (node (lf 3260711) (lf 675614713446580232) (lf 3260711) (lf 3260711)))) (node (node (node (lf 4764917767) (lf 3244397) (lf 140746884562956) (lf 4764917767)) (node (lf 105015240155279) (lf 1144008871808172048) (lf 105015240155279) (lf 105015240155279)) (node (lf 7449665551) (lf 9298113870836938735660) (lf 7449665551) (lf 7449665551)) (node (lf 131407344877742) (lf 85221546704908) (lf 131407344877742) (lf 131407344877742))) (node (node (lf 86871016292486) (lf 954849988058832926) (lf 1044949472692207636) (lf 86871016292486)) (node (lf 12282380438) (lf 9297915704756752678942) (lf 12282380438) (lf 12282380438)) (node (lf 8120967253) (lf 9371765743541136310324) (lf 8120967253) (lf 8120967253)) (node (lf 8121131113) (lf 140747891458070) (lf 8121131113) (lf 8121131113))) (node (node (lf 1302683) (lf 1135002774548742190) (lf 1153029267752779812) (lf 1302683)) (node (lf 4228309023) (lf 9150548917749667250206) (lf 4228309023) (lf 4228309023)) (node (lf 17114587295) (lf 7527172407557188288576) (lf 17114587295) (lf 17114587295)) (node (lf 3285391) (lf 1130537660042870852) (lf 3285391) (lf 3285391))) (node (node (lf 57727112241161) (lf 1117009266760155220) (lf 129754184204396) (lf 57727112241161)) (node (lf 1646665) (lf 7896161319033439420456) (lf 1646665) (lf 1646665)) (node (lf 16040927463) (lf 9372081008709192351820) (lf 16040927463) (lf 16040927463)) (node (lf 3211577) (lf 891787497707978760) (lf 3211577) (lf 3211577))))) (node (node (node (node (lf 1138821) (lf 3342661) (lf 1153030365385375752) (lf 1138821)) (node (lf 15772000427) (lf 16643981379) (lf 1153051260133146692) (lf 15772000427)) (node (lf 128107132035209) (lf 7822203208151649861676) (lf 128107132035209) (lf 128107132035209)) (node (lf 1117020816129425608) (lf 139652339056726) (lf 1117020816129425608) (lf 1117020816129425608))) (node (node (lf 11342520455) (lf 3473789) (lf 140747018125326) (lf 11342520455)) (node (lf 3691421747) (lf 1116992771199516688) (lf 3691421747) (lf 3691421747)) (node (lf 8929188018558074372242) (lf 9297969756748374245422) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 68727329169461) (lf 138000521609230) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 7748434236364146507923) (lf 878297596123529256) (lf 1071939182068547606) (lf 7748434236364146507923)) (node (lf 516139) (lf 7822203200455068467230) (lf 516139) (lf 516139)) (node (lf 1827027) (lf 9371909858729212428340) (lf 1827027) (lf 1827027)) (node (lf 14020088513050138345532) (lf 16845766694) (lf 14020088513050138345532) (lf 14020088513050138345532))) (node (node (lf 8191210140077751713934) (lf 954863187500105782) (lf 134152230699046) (lf 8191210140077751713934)) (node (lf 12953559217) (lf 9150359772062875484200) (lf 12953559217) (lf 12953559217)) (node (lf 1876131) (lf 117660629778496) (lf 1876131) (lf 1876131)) (node (lf 3522833) (lf 138005085552756) (lf 3522833) (lf 3522833)))) (node (node (node (lf 1409359877) (lf 3211609) (lf 792711609138135052) (lf 1409359877)) (node (lf 95119232770189) (lf 819741997224149008) (lf 1071984268622545000) (lf 95119232770189)) (node (lf 59928551710733) (lf 7822239236948668891180) (lf 59928551710733) (lf 59928551710733)) (node (lf 1941613) (lf 1130485978969063432) (lf 1941613) (lf 1941613))) (node (node (lf 1155085) (lf 109955994902544) (lf 1098992667818098702) (lf 1155085)) (node (lf 7852171301) (lf 13690830864) (lf 7852171301) (lf 7852171301)) (node (lf 990909030104334484) (lf 9371846805035894243374) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 139104664461525) (lf 137998641709076) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 30238650327059) (lf 819749701120606252) (lf 1153030366324899862) (lf 30238650327059)) (node (lf 1400987) (lf 7896026205547059920926) (lf 1400987) (lf 1400987)) (node (lf 8389369941) (lf 9298023804341949300790) (lf 8389369941) (lf 8389369941)) (node (lf 141304358887647) (lf 17181925414) (lf 141304358887647) (lf 141304358887647))) (node (node (lf 88255274378863047984037892) (lf 963875879145463872) (lf 140750776483878) (lf 88255274378863047984037892)) (node (lf 97926681079912863791333380) (lf 9297969753449839362088) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 7047258149) (lf 7896161336625625464904) (lf 7047258149) (lf 7047258149)) (node (lf 3408159) (lf 1130537662861443182) (lf 3408159) (lf 3408159)))) (node (node (node (lf 11074183301) (lf 3162467) (lf 114361021595660) (lf 11074183301)) (node (lf 8707709974640019669132) (lf 1008898681950502928) (lf 1099008059370274924) (lf 8707709974640019669132)) (node (lf 130305886822541) (lf 109962706092076) (lf 130305886822541) (lf 130305886822541)) (node (lf 1135037413527748780) (lf 1130533257969762312) (lf 1135037413527748780) (lf 1135037413527748780))) (node (node (lf 1171471) (lf 138551552344080) (lf 96766955667476) (lf 1171471)) (node (lf 1499191) (lf 1144052852273938448) (lf 1499191) (lf 1499191)) (node (lf 999917328870719638) (lf 138550143057966) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 69826975162455) (lf 85222217793558) (lf 69826975162455) (lf 69826975162455))) (node (node (lf 100615985488019) (lf 819750800632234030) (lf 1098968476816818212) (lf 100615985488019)) (node (lf 12953559213) (lf 7896125284738862252062) (lf 12953559213) (lf 12953559213)) (node (lf 6510338079) (lf 8265105215404137693238) (lf 6510338079) (lf 6510338079)) (node (lf 141303956119745) (lf 16845766774) (lf 141303956119745) (lf 141303956119745))) (node (node (lf 30239724216359) (lf 963882483530252364) (lf 114362498285638) (lf 30239724216359)) (node (lf 1630279) (lf 7822320299542938452008) (lf 1630279) (lf 1630279)) (node (lf 15369543845) (lf 8265105227498765598796) (lf 15369543845) (lf 15369543845)) (node (lf 3326251) (lf 8707538817509052563464) (lf 3326251) (lf 3326251)))) (node (node (node (lf 13355786375) (lf 3285391) (lf 792716007318929422) (lf 13355786375)) (node (lf 131404458745999) (lf 11677319184) (lf 131404458745999) (lf 131404458745999)) (node (lf 1504262754990080014) (lf 9150548925446248644652) (lf 1504262754990080014) (lf 1504262754990080014)) (node (lf 7986913395) (lf 138000521592844) (lf 7986913395) (lf 7986913395))) (node (node (lf 783713206178758790) (lf 963877533244899358) (lf 1153049057888632852) (lf 783713206178758790)) (node (lf 3691421737) (lf 6715389548831227346974) (lf 3691421737) (lf 3691421737)) (node (lf 1549304248956272724) (lf 105565196386356) (lf 1549304248956272724) (lf 1549304248956272724)) (node (lf 140754200461544) (lf 96768030367780) (lf 140754200461544) (lf 140754200461544))) (node (node (lf 6241296397) (lf 864790095440904244) (lf 1153030367264423972) (lf 6241296397)) (node (lf 8523341855) (lf 9150593953745941037086) (lf 8523341855) (lf 8523341855)) (node (lf 15101321425) (lf 109964048269376) (lf 15101321425) (lf 15101321425)) (node (lf 3350935) (lf 114362498113606) (lf 3350935) (lf 3350935))) (node (node (lf 7046766601) (lf 1144030864524427348) (lf 140753864360052) (lf 7046766601)) (node (lf 7047028807) (lf 9298113868637915480104) (lf 7047028807) (lf 7047028807)) (node (lf 1908841) (lf 9298122900026426048596) (lf 1908841) (lf 1908841)) (node (lf 3391803) (lf 1098953083654029320) (lf 3391803) (lf 3391803))))) (node (node (node (node (lf 1138823) (lf 3293511) (lf 1098992667415445512) (lf 1138823)) (node (lf 1417261) (lf 17046986878) (lf 1044949476047650886) (lf 1417261)) (node (lf 1044945627757707400) (lf 9150368781461153497132) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 1117020816129196200) (lf 139653010145376) (lf 1117020816129196200) (lf 1117020816129196200))) (node (node (lf 110512261111941) (lf 3383707) (lf 1098975075632054286) (lf 110512261111941)) (node (lf 16308936883) (lf 954868679756480528) (lf 16308936883) (lf 16308936883)) (node (lf 6241820693) (lf 100067235512366) (lf 6241820693) (lf 6241820693)) (node (lf 139104933028083) (lf 1044920335231418382) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 3556941829) (lf 900812295390167080) (lf 882802294054748182) (lf 3556941829)) (node (lf 1564861) (lf 9150368773764572102686) (lf 1564861) (lf 1564861)) (node (lf 1728715) (lf 136351522422836) (lf 1728715) (lf 1728715)) (node (lf 141304224653533) (lf 138001997414438) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 1843393) (lf 1008906383028650038) (lf 114362363183142) (lf 1843393)) (node (lf 565315) (lf 8264925063722461151272) (lf 565315) (lf 565315)) (node (lf 1892515) (lf 9150593972437638709312) (lf 1892515) (lf 1892515)) (node (lf 3162391) (lf 1130533264412213352) (lf 3162391) (lf 3162391)))) (node (node (node (lf 2483134469) (lf 3359067) (lf 936830095748923404) (lf 2483134469)) (node (lf 97318390243469) (lf 954849988058529808) (lf 1099008065410072684) (lf 97318390243469)) (node (lf 114912724082885) (lf 9150404810258172526636) (lf 114912724082885) (lf 114912724082885)) (node (lf 139104127639757) (lf 137997836402696) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 5167521805) (lf 112163272884240) (lf 1153049057485979662) (lf 5167521805)) (node (lf 99517816152213) (lf 1117009263874179088) (lf 99517816152213) (lf 99517816152213)) (node (lf 1098999269653250196) (lf 116559910174766) (lf 1098999269653250196) (lf 1098999269653250196)) (node (lf 9298276040563618513108) (lf 1130511268542185492) (lf 9298276040563618513108) (lf 9298276040563618513108))) (node (node (lf 10256777044239291965458) (lf 918828892922937388) (lf 1044917584841736214) (lf 10256777044239291965458)) (node (lf 1548349) (lf 9297978755151535980574) (lf 1548349) (lf 1548349)) (node (lf 1024093) (lf 109963377180726) (lf 1024093) (lf 1024093)) (node (lf 1153061709118423230) (lf 138001998282822) (lf 1153061709118423230) (lf 1153061709118423230))) (node (node (lf 95119098552453) (lf 12886237248) (lf 134154378182694) (lf 95119098552453)) (node (lf 125907840344261) (lf 8264961092519480180776) (lf 125907840344261) (lf 125907840344261)) (node (lf 7852564549) (lf 9150548940839411433544) (lf 7852564549) (lf 7852564549)) (node (lf 3178789) (lf 17181925494) (lf 3178789) (lf 3178789)))) (node (node (node (lf 1105927) (lf 3342691) (lf 140749300662284) (lf 1105927)) (node (lf 61026049810447) (lf 1144006672784883728) (lf 61026049810447) (lf 61026049810447)) (node (lf 8707800064226900869260) (lf 7896125292435443646508) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 8523735143) (lf 137997837058056) (lf 8523735143) (lf 8523735143))) (node (node (lf 2080514063) (lf 774708756708950046) (lf 1071938082556919828) (lf 2080514063)) (node (lf 7986405415) (lf 7084306415907579953182) (lf 7986405415) (lf 7986405415)) (node (lf 999917328870719638) (lf 7379517383576880857140) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 2039929) (lf 1130511268676403222) (lf 2039929) (lf 2039929))) (node (node (lf 118209782210711) (lf 954858789453594670) (lf 114361021792292) (lf 118209782210711)) (node (lf 16980091053) (lf 9371864810638310735902) (lf 16980091053) (lf 16980091053)) (node (lf 1040479) (lf 9150593966940080570422) (lf 1040479) (lf 1040479)) (node (lf 1157564759124213952) (lf 1130512371275055172) (lf 1157564759124213952) (lf 1157564759124213952))) (node (node (lf 88859811120682653817520134) (lf 13691805772) (lf 127557308907624) (lf 88859811120682653817520134)) (node (lf 118210990497927) (lf 9298059825442386935848) (lf 118210990497927) (lf 118210990497927)) (node (lf 7047274567) (lf 9150593979034708475980) (lf 7047274567) (lf 7047274567)) (node (lf 3506477) (lf 7231862342004387381256) (lf 3506477) (lf 3506477)))) (node (node (node (lf 891795199122014343) (lf 3309941) (lf 792723703900438542) (lf 891795199122014343)) (node (lf 8781505959783715651726) (lf 864790088797028368) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 14027423944) (lf 9298167914032467279916) (lf 14027423944) (lf 14027423944)) (node (lf 1126034063570387122) (lf 1130531059214909452) (lf 1126034063570387122) (lf 1126034063570387122))) (node (node (lf 149534722342924) (lf 13087522846) (lf 7231862349700968775702) (lf 149534722342924)) (node (lf 8120623145) (lf 7822194193255813709854) (lf 8120623145) (lf 8120623145)) (node (lf 778333) (lf 7822320306140008218676) (lf 778333) (lf 778333)) (node (lf 17181909224) (lf 891802896575283236) (lf 17181909224) (lf 17181909224))) (node (node (lf 156136825651212) (lf 963869287243235380) (lf 1098992669294493732) (lf 156136825651212)) (node (lf 17114341567) (lf 138549069316126) (lf 17114341567) (lf 17114341567)) (node (lf 17248821457) (lf 7822338327135587500096) (lf 17248821457) (lf 17248821457)) (node (lf 3547567) (lf 1062958374113345606) (lf 3547567) (lf 3547567))) (node (node (lf 128104984289417) (lf 1117010366271782998) (lf 1153030369411907652) (lf 128104984289417)) (node (lf 4899512329) (lf 9150548923247225389096) (lf 4899512329) (lf 4899512329)) (node (lf 13282196222757368004648) (lf 9371954912317672259668) (lf 13282196222757368004648) (lf 13282196222757368004648)) (node (lf 3522875) (lf 114361021562888) (lf 3522875) (lf 3522875))))) (node (node (node (node (lf 1204363) (lf 3457357) (lf 1044909888260341768) (lf 1204363)) (node (lf 11068316684945203691532) (lf 1144050655733727352) (lf 1044943973120802886) (lf 11068316684945203691532)) (node (lf 630859) (lf 7527082324569524437036) (lf 630859) (lf 630859)) (node (lf 7315742763) (lf 138555109113976) (lf 7315742763) (lf 7315742763))) (node (node (lf 2885787659) (lf 3539327) (lf 882783600209592334) (lf 2885787659)) (node (lf 8929043885775664726162) (lf 1144019866924613648) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 64327135043605) (lf 7379562416274619760686) (lf 64327135043605) (lf 64327135043605)) (node (lf 139104664576181) (lf 137998239711246) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 14295408787) (lf 11274616867) (lf 96767090540566) (lf 14295408787)) (node (lf 2056381) (lf 7527082316872943042590) (lf 2056381) (lf 2056381)) (node (lf 1663131) (lf 9372080995515052818484) (lf 1663131) (lf 1663131)) (node (lf 9445872513900345000124) (lf 138004279394342) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 352291) (lf 1116999922186387510) (lf 1098986069003108390) (lf 352291)) (node (lf 1614019) (lf 9371729708147047514152) (lf 1614019) (lf 1614019)) (node (lf 1990851) (lf 138551351017536) (lf 1990851) (lf 1990851)) (node (lf 3326231) (lf 1071986464089030764) (lf 3326231) (lf 3326231)))) (node (node (node (lf 4630814725) (lf 3539291) (lf 7231862344203410636812) (lf 4630814725)) (node (lf 130304007577741) (lf 1144001175226662928) (lf 140753864622196) (lf 130304007577741)) (node (lf 130305886871693) (lf 7527136367765052981292) (lf 130305886871693) (lf 130305886871693)) (node (lf 139104127590573) (lf 1130511267736879112) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 112711552835723) (lf 123156241842192) (lf 140747018780686) (lf 112711552835723)) (node (lf 134702859460773) (lf 1117010363385823248) (lf 134702859460773) (lf 134702859460773)) (node (lf 5839052823) (lf 117659421818926) (lf 5839052823) (lf 5839052823)) (node (lf 9298262528114529304756) (lf 1062934734143586324) (lf 9298262528114529304756) (lf 9298262528114529304756))) (node (node (lf 12282159251) (lf 963864889196724268) (lf 140747555651606) (lf 12282159251)) (node (lf 8389140541) (lf 7822284265248361283614) (lf 8389140541) (lf 8389140541)) (node (lf 14832804045) (lf 8265060179407863906358) (lf 14832804045) (lf 14832804045)) (node (lf 141304359002337) (lf 138004279984232) (lf 141304359002337) (lf 141304359002337))) (node (node (lf 99517413499013) (lf 1135014321366990912) (lf 127551268519974) (lf 99517413499013)) (node (lf 125908377247941) (lf 9371765736944066543656) (lf 125908377247941) (lf 125908377247941)) (node (lf 16443580645) (lf 139651399532616) (lf 16443580645) (lf 16443580645)) (node (lf 3309861) (lf 792711608869699592) (lf 3309861) (lf 3309861)))) (node (node (node (lf 4764803079) (lf 3309929) (lf 114358605496332) (lf 4764803079)) (node (lf 11142328842320922066958) (lf 954857684640038928) (lf 11142328842320922066958) (lf 11142328842320922066958)) (node (lf 7449698375) (lf 9371864818334892130348) (lf 7449698375) (lf 7449698375)) (node (lf 140203773485231) (lf 698139315498287116) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 81604190059559036492267526) (lf 864780749256523806) (lf 140749300727828) (lf 81604190059559036492267526)) (node (lf 65424633159703) (lf 7895963155152276619294) (lf 65424633159703) (lf 65424633159703)) (node (lf 6510272585) (lf 8264961099116549947444) (lf 6510272585) (lf 6510272585)) (node (lf 8121147497) (lf 1062934734277804054) (lf 8121147497) (lf 8121147497))) (node (node (lf 10134659209) (lf 11678277678) (lf 140749300858916) (lf 10134659209)) (node (lf 4362592303) (lf 9150539910550412492830) (lf 4362592303) (lf 4362592303)) (node (lf 17114603743) (lf 138550679928886) (lf 17114603743) (lf 17114603743)) (node (lf 3187075) (lf 1130531062973005892) (lf 3187075) (lf 3187075))) (node (node (lf 22542605918217) (lf 963886879429279828) (lf 13960085622) (lf 22542605918217)) (node (lf 963880284776317062) (lf 112161460944936) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 7449927719) (lf 138552156323916) (lf 7449927719) (lf 7449927719)) (node (lf 3506479) (lf 9002749773083725561864) (lf 3506479) (lf 3506479)))) (node (node (node (lf 40133315338245) (lf 3309943) (lf 96766553014286) (lf 40133315338245)) (node (lf 106114751783085) (lf 1116991671687872528) (lf 106114751783085) (lf 106114751783085)) (node (lf 1728595) (lf 139649520484396) (lf 1728595) (lf 1728595)) (node (lf 68727329415253) (lf 137998105493516) (lf 68727329415253) (lf 68727329415253))) (node (node (lf 1543675923) (lf 1134996726899245086) (lf 738672810179985430) (lf 1543675923)) (node (lf 8120705065) (lf 9150359766565317345310) (lf 8120705065) (lf 8120705065)) (node (lf 1007711) (lf 8265060178308352278580) (lf 1007711) (lf 1007711)) (node (lf 2072827) (lf 1062939682415673380) (lf 2072827) (lf 2072827))) (node (node (lf 1288081172555022350) (lf 12080930868) (lf 1153049058962374692) (lf 1288081172555022350)) (node (lf 12819226783) (lf 6641602578033813061672) (lf 12819226783) (lf 12819226783)) (node (lf 827459) (lf 9371864829330008408128) (lf 827459) (lf 827459)) (node (lf 3260681) (lf 138001997807686) (lf 3260681) (lf 3260681))) (node (node (lf 127554691563656) (lf 15033172003) (lf 1098992671441977412) (lf 127554691563656)) (node (lf 128106595147973) (lf 9150593959243499175976) (lf 128106595147973) (lf 128106595147973)) (node (lf 13282196222757233557544) (lf 9298276022413756923988) (lf 13282196222757233557544) (lf 13282196222757233557544)) (node (lf 3473729) (lf 7305793433487435923464) (lf 3473729) (lf 3473729)))))))
set_option maxRecDepth 524288 in
private def p39209 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1cbc2d2829725c91dde02c805b032e21ec02e9189032e016402d887b08f61ddc5c64ad1a6061eb23bbc05d00be01e43bb49538ca209da43dc27f10f60a045c5817d0a56153c412489b88d2222e3b987b0904b4bcc3d647098df61c223d1c50108e24c123bcc89b10491dde1008403230d1dc636f85d525990b4e03d807d00b6017402f805900f2015c169877106ce0d941ae80af0eee2cec56b8b09016a2bc4105827d254a46149848b1d02ba066405b8b3d08e20ed486d8119167d1dde05780b50f46327c4a88953181a02dc650877707721de40b38185027a00a410693008f47222c98387a3073e440c0c2814707be424a445c0af016e064c3bb839f02ce222c105827d17822f1c48a8bc307721de497e8185027a1074056802891170e7c0b38c3d1262311461f83b90ef24bf40c2813d083a00a410880ac8eef1ddc8824779a2120ff48834777830a42023b8c0b506ce0d941b4835b03221dc458d8aeb16162b4c1a78197050602dc5899185072a2c343a283b5162e139c5874771816a064405780b706ce21ec1ae836906b646143bb8771069e082c959877915b64a941ca8b1f0e8a0bc45aa4779888646223b8c19706ce21ec1ad830915ea2bec5798ad1076e0ed41dc930915ee05743bc834d072a152c3b8477991ae2bb40e681190406102486d47718a561d043a2856b16022bfc42286830ee2222c9474777832e21ec18883090eee2c0c5ab8779069e4acc31792ef259d1e8e9839309030a1e8a984d11b07fa4462983d091030a445a3d1d09507fa424a169c36706ca0d7403d807d00b2015c1d387a305a602d405780b703262cec56b8b0915e22cf4238827d0a024c1684a842501cd0b4e3d182d306ba017c02c92fd1b294c0e44b8842a6031094056482b823e049401447a3832e016402f807b05a602d41b38365015e02dc0c887a325fa2c4a3d1c36706ca0d741b4835b06220c2443d877925fa2b8457d87a30e8a20aa411c53f095d1de643d877716062d5c2a5852b069e11a495988230c5e4b3c3bc88890e1d4bf62a5852b08d24bcc41152fb87420f92977c4fd09f20c4418492eea5f34bb42b552e584164acc19a84470a4219d4086829e90f709fc1408ad090570d9c1b28b1316de082c17892a516491e8e3d1834f072a09fc1418b968f47064457d47759012221c3f345018a7611c422a44c7869e0e52216c5d325990b4e03e87a305a610b428084fd09f20c44184805b00be001400086e30dd20bc4386888911221de43ba882b0f52131a3bbcb730322366a216c7a3085a10741d3835d06d20c2403e80af00be016443d92e50eee4be46ea873f1bbd4be697c92ff25c23852974c89710454b9697d92e490f701f421687a3083a0e9c1ae8369015e4ba497e479590de1e52433c87b10cd4bfe70a864318e54bf697d8ddb032e35fa97dce170a7611542388dbea5f315dc96bc53b08a9131e26392d702e94b966ed8de70e9a35fa96bc49b023613b4210d2d70f250b4e03e842d0f464b9424d830909f20da41b284fd0a02108416992f90ef21e840ba52f980b6017c02c80090002208c415846f098e13cc416882f0ebe1d8c43688090cba15ec1d752e986ce4ba42af856716d94bde37f8720a5cb002400084f525b20eb2405c88710111e8e21684fd09f20c2403e8009000a00043d184e7075a202c3b3879525ed1e8e216850109fa13e4184807d00b6017c169856b108621143bc877110561e8c97252f785e2046c96a52f5a54e21123b9c77310491f4e44687d2a5e71de4978c8430ad54bbe2b5870f25db4a0442252eb912e2222974c70106b61cda973c28107294b9626392dd093605d2971c80d10821efa970c54308b54b7e1a792b2a5bb002400083ad25b713c496cc80925af221c41752d58ad62114969c7710f4605d2968c60d0ded1cd63808734a59f2df43218b02a59b002400085ad075e17ec965c809110e216a964c16702d6039a3bbc0b524c203dc27b84f90f1e1ddc23452c78d0a0d1438652c58c42191a961c20b04e5186610586410372092230bc6170b0e1862960c5930b32198a95fc5870b12198a95ed26311214aee057862f25654ae644a8888a5570d0c95552b7865209ea95ac1a5034e0cd23bbc777104d4ace105824ca563109429052af8dfe0d5c3218722a51f1bec94752ad80e2039a955c6fb0a6e1a1438652a98ffa4a9e44687a2a54b06d41a98246916b0e8c1d28520916322d44588028a54703040df824ea53f296c579929f25314a86088867909614a7e06b8af2a53b0a4c94b529b81ae4a662ac927ca52f082c1a98334a52b14dc0ba529381ba28ca948c24d036a0a22947c5370e194a362e583caa5171edc335c8850f8519a633485910cd503ae075801701d9200e3bb88028fc31ddc3f052898ebe213c2c25287a50e1caa44dc87111354a1e44d87dd90e21f72942c38106e61d4a3ecc8970fb14a0e24184b0a5032234445527f80d6039a93ec36124f70e240c192798ff649de44b87aca4eb060c939c89d0f67212c3d94895912e2252938c31905c549be1a98248a4db2164442884ea4d70e24934c895112e1fea933c35f24cb0cf41c480b5100205dc931c7750f51498605a817724bf03dc62ec7a3111a1e2a558cab118ba02dc5314ab1816a02ec558525d8a9615aa92dc52b067a05d292cc54f06c2060292bc42308a5) (ReplayFast.packedGroup 6 0x6140738021003e003c43b911104d6099c966815d07420b4c03d807d00ba46545ab83e507be056c2c383fd05c60a4c0e58bc10f82466486a877522912f068ce90d70eea45323e0cbc121a21f048634bc1909e30348a14b5780ae4b340c2814d17761bdc1c98bc116ad465602b818501ce008400788772222099c96683a105a601f402e807903fe0a0413e8bc116ae05341f28587039a463614982e296af015c0c280e7003e4b2496687ad02ba056c25c84cb099214845ab819907fa15dc37b8d38978315cc0cc4b579e262e34757487782ba0e8403d807d00ba016402b9189219e21dc24d92cd23161bac5ab8b8d231a12e45e050b5867e0e22418c6eb0dc648ca004d2e50fcd001e2e98009000e18742d4858524da17f23b3c767106213c2793c217050d1dd62dd80090002126c15683b10eea0c0a3f4c6e30dd642d239dc7010e75111e1c38198888321bc3f442d380b6017402f82d30882441c02d805d22120e8402d805d00b2015c8828ecf20da3b441fe83df25e61ddc2c385eb221e444c793910d088e03b4074818b001e02a4986444780ba016c02b92cd221601ec03e825325b9110602e805f088e4694223805d00be0164841911100ba017c223918705a611048ca465d873e068c02980288883017402f8059210609ac8d5825300f601f4220856f235a1b8c98391a90cba469c204847a88830b3c02b805d00be0164841818501ce007c0ad800f0f5a09ac8d58253073e3c5c78a807b00fa4c3c8d386eb0882120c8d6865d260a46a2987c39f08121704979930d87964c2e2418520a6130ae415f8334909f0ab400380010ba61bac2d7884ea60f110c23c444188821482982c5c708860f32220c573088211e2223c2d300ba016402b8447260a44448425305a22242047458e8926070ff4980c3a10eee0f7c2c38591099613249798521086e10a400783c8a5e715cc2208474888f094c169807b00fa017402c815d088e465c8c4908521a6061413591b51e363c641d082cf00ae039c3d6800f003e056c25c84cb099246e429086e32112422c8d9865d25df46c41ff929ea117171c22683cca11312442538421056246da223c25300f601f402e805900ae21dc223908107fa01ec03e805d00b2015c9668777210e17ac375908b211a19748448f27888611da223c25307420b3c02b818504d6039c3d692cd2592003c00f815b0996132422383fd0eee161c1e48443088214847938f1f1e563c8c96ec6eb0cb9111e8ce8f132332468429086eb0cba15cc223919a90ef0e848c28f0d20fe3c3c1fe818501ce1eb43bb83df001e161c26584c907920f2c29f85208843001400084208f27221c3c9486d869a06623b5c76b10ed213e2fd81b10ebf4b9442d46cd8b9e014c1e44447888e11e232ec5db0012001c2d4861d0bf621643af884f10da1614366865ca59f21044064bc18bd60f92169c2d3059e016c02e92cf2212057403e805d00b2015c84290d3030a039400f815b09722f02967c2d300b6017402f92cf220e0b4c967805b00ba016402b906d01d202a400f800f01d6064c0c892cd2216440c1d380af00f24b74216910f0bd6199c144828708f218840ff845b036a14fc09552dd80f20592967c15d259e444496e4b8d89362e32210c11b084213c2975c82f25cb221c3dc52dd80ba017c02c9082a59f0e8403d807d00ba016402b800900024b348889069210e126c2d686eb16ae0ec484588090bd61d8c1f2882f097213c2888c18501d510b603d807d00b601743758b57085a1f0424c843121e6444488681a3009e172411c82c103994b36201929f8bd21dda94cc10506691f062e985ad000e000421685fb017221840d7876f8ede1f02056c16b015930fe8458c0d89362d5e00480010b5a174c3758c3e85a70b4c6068b57032611e2606c07b00fa016c02e805f2212057460691a500ae002400087770ba217a486991b92362126c36f85ad187f17ec96583b0981b0e9c03e805d00f2015c20d84130bd20e841f284b921a62f068dc849b0dc62e3605b92dc96af0b4c5ab84790aee016c02e911496af0b4c23c85770ae615bc23b8b5700ba017c8d74b578806015c02e82cf16ae01ec03e8059210e423405b877096af4b2407387ad003e056c2648f2f0a412c3643788308f5b02a407347a3a5d61eb2169c05b00ba016416987a3161a442258fc3a107bd2c360c290848f47064c23d842b00f601f402d805d00be016400480010f462c34836910704d6100c887910b0b5a174c1d788090ec62c3e42d85f8961b01ec03e805d00be016402b8185028e420c1d0840307ca421c2e886eb25991e8e02d805d00b2440c0c2907e85a702d4169477787420f82169c2d3015e1ddc29d83a700f601f402e805900ae1e8c5868455084a039c8424b0d88e22c3c13e8bc115b20cf494c47a380ba462402b805d00b601641d387a322062c3429d85770ade2c3c5ab820b08722c7c9594b5780ba017c02b91d507420f7c2648f0f0a412c7e02f8057062e0c7c45a91d507c217ac1394b0f987a0cf494f477783320b4e0c880af00f60b4c05a8776961b4b247464adb8572173433986be90f706dc014477780b2016c0cb887b00ba1ddc23c91888eef016402d819710f60dcc167805d0eee0d3c1ca918900ba017c95984390c761904105824703463c34787918704e60cd41d085eb0cc6)) (q (ReplayFast.packedGroup 6 0x178c0ce9330a76717a41d093b2a7c716542cb8028a73b017c8bc914727ca43ec9ce805f27c602229f2c39905be4e1c9d693a3a746205a9f1d1790f061fe440c93d4a7c3061499a53df9012221c3be8088a7bb0e842de804d07fe4f6e22783c8a78b17049e253b380664eca9ecc04901894f5e0c580e6a7ab017c9d553d385420e1c18053bda7964ef29e8c3ff0c254f3e3fc888090a3221c4288584901b210443f476b8ed6203243cc88510f14f362f483ff0b8218529e5c1e3228d4f2605080e8a78f067402e85e32661023631086488117022c000808ca78b0ffc30753c3872e00cc1d853c18c42199a9dfc5e70ccd4ef69de9146a7774efc9dd53bd80ba022c3c088410f924ef49dfc2d722f14ef602e93bb833a075c9dcc5e322f14ede95387aea76b084c19a53b3a2c20ffc1f05323a64620229d8c03327314ebe0ce85e305be075a9d6c19d0bca075a9d5c3990bc212f41e953a980a20592430c8610f954dfe16a86e705624b849bf53a78bb20b54375937f26424e7a9d2c77b011108ae11d822b06694e8e42087c8a7431444229539f8b5217ea8bac46722e94e76017815d21994e6e32385990d6d4e661cb85b709320ec298bc3a108024c5a26ac2a10d79134e269850f09a94e5e24184d0a72b058c866539389360ec2946c39f25194e4602d8139000602229c7c04926794e3616f937e90c31fe443085f6a71700c40169040a7130e641e9813526da20529c3c5e1098a0f4a9c2d35b00be217c04482e990821e02173c2e706420ba29c1c041018d4bce0cd92f2a7031adc14b864ea6ff06749bb537d833a0b5c0f281d7264217f29bdc19d03c607549bcd32901114dde2ec806503ad4dd61d083dca6e7067407f82d503ae4dc609c936f8f8e4db6437879a859b01cc1f042c9859a0c64164536b8dfa15341b7872926d349cc0c05367828e15942685365881217043075363a6c633cc1a48c1aa6c70cfc19c833b18491b06285850506fa1cda0e2c1a30096071235dc0d701b22b4a327c6c10b161aea325c64f0b12192a9b0c4710a7611729afc6fb0a6602e48a68631044a223e44787d590e21f529aec6850d1236229adc5d70bf54d662e781cca6af129429053558142030a9a9c37905c14d462d08028a69f1bac3749230a50f098437e9286a69b1fe443041af833600dc10e81aea697028407240c78142031a9a4c7010dfe1d529a3c5130669435e1b990d6a68b03a410680a1049d4d0e1cf85390a760f329a0c89f0fef0c5440287f6a67f0924128820d01894cf605080c4a67705ac0625339890a19da99bc81310e7221c43953358142039a606c6eb18194cce0d2820d00514cc616b81d6a65f006c2d2532d84d21cc433248758f7a21bc43a532b85260cd2994c66b0ef54c9e03592dc95034c9c540868314f54c9e342868915714c960d185a48f731ee4991c8870ef94c863358858a63f021c408c811110a1dea98ec01904c94c6e1058270a6330ab47625317808e0f2a98ac5e70c214c4e0cd92e303650ebe1cb83aea6232214408530f8a1a147c22a530d85ae2eca983c19b035d1c2e37d870aa60b179c30746718e0619c2981c22d066919c63388520a5e70ab42d7803b03614bbe2d683f50bf54b8618187c3110a1f9296ec20b014e0392936c6b30e3d48ce20f85270865478e0a38565031d03362b383830e710326064800f019946b629f83b508a946ae38085630e6d46a61b580dd030542d61af90b4a32b1abc34e85a4a29b0d24318870ea2270cfc2948549221f15ac1c4884910962002886c70106ee157c3a38736a18f157c86350d7841609fc13b50d58dfe15043528722a18f1c043a3908b86ee1ce2844c49d02e91c862a18720a10f01441e347638efa1d8600587630ec1420e3138428a0d31c0439b850f0ced3c662b5872b187f22544214c0d8dc6478a5c6c3810e751dc62e083c480fb16bc0d7400780b6017402f800700fa441a169c37d0e6903b61c9828880fb001c02d805d2212001c03d807d00b6017402c8057220641b4966910b01da443c2f5826b0eee199c1fe8621220a44342188771222503b6076800705a510b638992e085a7017402d8057259a1bac88540ed80ba001c02d805700b241b421680ed03120b4a216c05d000e016c02c906d2206099c169c2e900ae001c02d805d259a0b4c03e842d220a0ff469c847b0aee1bda216c05b00ba442c8818079085a05925abc4030c2d21de160812a800f017402f8007234a001c02e805f00b2420c8c38185235e0e4c2bb8198909f128c25385208f8315a40cc4775870e0a1a132c01f01cd001e03d807d00ba016443b8775210a001c37191b8800f0574869800704c919b614d833487cb14fc22c4265830a0e8402b911107ca039c133826b0b0e165c2f4800f003e46d48d8815b109e0b8c8a38293039609f40e6400782ba434c25c8b8d232e132426584b9030a3c6c78c83a100ae444407387ad04ca09ac00780210a4246d4844908b236618b497783a1109e001c8a3866d0b9e16941ea83ca8eeb017402c87750f821b8c84647c180b201743ba815d20d21f045ab4bc18d5a1bd25abc05900ba3a2474583a100f601f402b92cd26060f9484390810bd630fa3e0c05900ba1dd40ae90691d123a2c03e805709722e3498190808eeb017402b92cd0eea1bac37191be82ff20940bf477580ae) (q (ReplayFast.packedGroup 6 0x2a1f1c5e907c5422629590888f8722d43e1526d80ce4e22930c5d926f945e602e937aa2eb0fcc9c2514d868e4982820c5d92715225e02e93f4911b01a49b8488780d24fc2442c1e5274d220e1a4935e90fb0e7c8bc487187de4dca437c5e72815215e16b917490ab0174a03485380d24f92425c399270d2126034904080fb066c03e48418df6453241fc6ff24d91c4637d87108367066c0d941ad833606b20d8c19b03610eae1cb83aa875b0e5c1d643b3872e0eca0ecc19d03b107460ce81d087a70e641e941d5833a07520e9c19d03a51c9e37e87268e5b1bf439647298dfa1ca230cc27d0c3120ee37d92c68e1b1bec386470f8df61c3a395c6fd0e5520161fa94208f6b20143da47ab900a1eaa3c7c8050f1d1fe642588488ecb1fe43b2476d8ff21db23c1c7f90f051da642087689067210441948179082205a3cec8410f39207e438881e8f1b21c43c64101910604023f1c8830fc51fbe44687ee8f2322343c8481d911a20723f8c8970fe120e6437887c8f0b221c3c2475d910a1d722c2c8570b0920de42a85848feb214c2c24503907e140a3f9c83b0a051fc641b85028fdf20e428143158fea0c523e7c7f106291f363f983148f231fbc18a42098f9a08223b2c7cf041104063c8810080171d94005475d8eba002a3b4c76900151db63b6800aa7371c4c2e2939aa75b17ac9ba539380d24eb29bbc3f127a90b361d082cca6b3068c9ac53398e064ce20d7c5b5035d478e0b391e2a1070e8c84147218dfe1c828d4c55923514bce0f592f2a10f0e7c843508b8e02422a3b8c39f0ee1043e0b4810e8cef1c0c33b4215834a0852399c7010e651cde38087368e731c0439c4429874610a20e6c1a30399072e0d181ca838f068c0e341c9834607221e3c39f078d0f361cf83cc8c5b1c14316471f8dfe1c7a38ec6ff0e391c6e37f871a87c70e841f1429f834e0a7a247c3a5091d063e0b3818e8e471bfc391528f86964a3a1e4c39f07910f161cf83c4a6df0df48d540cd8e020332366c39f0d994abe2a192aea2f311141e4517386520c8c17143cb89061332182c30502c20f2a8abc13d0051451e1fa939284a31d64352875683af17640ce917303ad092e125831b04a120f62818315283220f287dc065033a4de49b793768fdb0fd48ab43df874212e41ef43cb860a43ec8a38065079617640f287ed098245e2a11c06f0eed508601e9156a83f01bca0ec5eb0eed506e3108644a7b7171c9ed529d86f24a723d4c7a9062a506642587f4a82f061407247cb8ff21f2a9f0c1e527c150562128458a8274c842fc54118ac62e329dec387060d4e4e01e92ef2596455a9bfc1e526fd4e2e0f286e1266245ce99085fa9fb31d84409430587963f640f783048f3f1e7c09c43059fb20f2c1fd8304a2af0e5c2d69392a19b00cc04447e582f606623c0c39927790c16182815d1fb2451c02e90cd0f024d323e1c6710a42042c24743059fb20f2c37591570bde43ec02d914703fe0b549f093a70f8645cc442877b0fca0224182938b070e08fc145540f820e14829abc4a926ad50360ce825b03a9502624f83b1872e0ec2a02c19d03ad4f860ce85d927c14f3e0788086a6e716ac372935aa69b00bc0445177814a14828b8c6230a4145a69a68782a2c34ca4041507b87424f3a1f0c06526e50f7629f84b0879741ec8b885e907ba0f9c1d083cb00de0f821e5d14720f60e841ee83e722e23f6402e81e322d2003403a90fb05aa45e42f184c107ee45d49b9916122ee43342e084ab07954f3e1f383e0a2eb078c02e85e30dba4f3a8b4d07b07ba0f9c94f91709e33153478c507ba2d25014a048fd900d641ec8b8940d0bce45d2a06d4091fb245a41ee83e722e20fa48b091570b82502e0fb8612a81345a41f883dca80f0ac436e93f490cb221c4325405a2d20f741f3917107e20fa47ec9161008e455c0fb809aa80716dc24f8692a7eb078c970c2d725c24cc23c3c8850f0d4ee602f80ff26e14e5600f80eea6e30b7c262937127591fb69b993948f37225c3f68314896f1e6c437877e87bb45c425b93f5228e01bc7ec807521f6015c00e93b907b9500630485a487bb0b540f1819d0bd2075c3e187c7110a21bc3bd879b01124e4401984b922c20ffc1ee53c58bd24f129fad3f5096d4ffe07f849b007a046a9fad16927fe451c2f2806d21f60b541cc805727e94fc625f93f0811b16f404653ff9fb245a48a381e3279645e29fec5990ccd4fc61cc93f0a7f70d5416153f183c617949f8904185aa4eb2404c397101112de8208fd922e212dc9fbc3a10bd2101c1f053cfa66219bc43fc6d5279e1f2a25bd0411fb205849fb44b38966141c25b4809893600f4278882f1066221c420880910fe0ec42be86d4a79701a49e553f9869e091a3cfc79f0ff220d29fbd0fb22d2451c16a85e500ce0e649fac4bf07a62054437879b027203fc9ca53f3873e0f2a9f8d3a307a54fbe2c48666a7db145c28884cca7d70ca413846158b7e18529f4c31b04e14ef625f83d28f2f22143cb5041a2e241049de53e7809204aa9ddc4c10da91e063c088410f924eea9f0c2d503ad4f6e1cf804d27b5203640b880d0da94f2e9d593a326614ece404849b110e20bc27a539d8c3a18ca820d3cb20814de607f8138a0834de402d8059000e43ec83d93e120814de68a3939d22d245e49d993792663) (ReplayFast.packedGroup 6 0x14b42408435298f207c3f954c58b825282a5ec77b0105528e15794bca79316fc376860ea2c31e540419024a223527c9268795204a52d49e49065005a470c2ef9111294642e4078825b22c20752a61c075253d528ea519223297e48e2888d24d2386177c3ca90252792419401694b5293e52b485c9111274953062dd83aea22319ac0ea9499222152fe2f494a6a95b177c01680f1295952f62dc81b0a9771e0c04454b98cd64c440ea87812223094c888913aa96f102430954b1824e0b1aa4ec4230c59521e14982e4a7931e5481293c9290e00ac018949d2301521e91c93c9296a527c9268795204a470c2ef94b70ef602241f39487244617a416686132172170c12d918129620752a5bd24d0bbe4f24a5a949f0cd652640ea913b04a6096c14290b9046e08ec03893448013002418154b58f2a4094a59c05d23854f2692691c30bbe1e54812805d03e6460491c949f29620754a4c825304b644ec85c8071279152c63ca902500621f24174808907ce52161fb920d009a5212a43c795204a521c1f6804d24193c9e79381aca95f170490654ad84b6021ca55d32903a952a6906879507ee4092a53c40305995026a04924ea94b17a430954a38f2a0fc481254a187fe0f22a4fc795204a078c8e154878f2a40941f383ed290d527611b948ca93700f415681b0a933019416a9404a6b717340e5475f807e0fac0d8875f26b5525e28284d0a92b161c3bb549386a64acaa48c1272505523e0a0810ea91b170c0e4548b807e16eca4482ad101e1dbc0d8548989360ec23cac79523cd521e91c920d290b170443e54838b9e072aa3ac32304991c9e9a087268f2b1e548e15473808e102c04d53f78b9e07229d3c0ff274e04e2587c23703911e560b08b0f248a44ec3ca9223102b01bc9fb479582c643c4a3a87952172018c2f28781097e20549b682d526f12c3e0f28b0e9fb31e0425f87678ece20525a6c0ff013a00d41cc8fd90f012c3e2ec947328ea1e5485c806302c643c45879181008a1bac8a3920d0b9e072411b9065013a00d40b0913b01fe2d32587c5af25e617649728b0ea8fb1bac2fd5473a8ea058c87881db03ee07c492291810bb24bcc3af9472a8eb0f9c3ca90b900c6058c8789475248a0fbc2ec83f52446483403780470136076c0f8918125e61edc33581d504b65074926547587ce1e5485c8063033a058c87881f728ea48341f4922300de17a404d8613008a01042df918120ca493c159809d28fa51fe01e839701fe4b1c9ff547583ee0f9c3ca90b90b825204437806f249a119c911542d80de4a7a9c1c39324a14c0697281b08f2b1e54980924503ca470a980d301081e48e2980c79503b601ac04d8045230207748e147958f2a07dc9229301241a0fd4980920d0f2a07c48c081f7248a51d4021947ea6031e5404c80470f2a07c48c081f7248a4e0c83280370b5e470c98090f1165a057c927913b055e01940d8928b27c14c063ca81f7248a01ac8e186eb03e24604a3d8fab1f4e0ab497987bd25ca110442d830328e60b541f7913b24724c04911479580d6058c878942d248a5204906803d290601148c085bb055a06c43de879527fe51f2a41c06b01360f9ca3a5481808e103404d542da8f6058c87886eb228e4834035804701361004911942d238551d60359475248a07dc8e1809b080e488ca16c5e502c2058c89d942d21e151ee2ec91c2a8eb48e4a3d922300d61014a3a809aa8f7175ca3d547583e246048e1947528ff43c497987bf259e2012a3ac15f2276019416a943ca70748e4050806b2706076c0f59181046e039c0c8828aa70702840359475249a174c020947f013607c48c09383241a111499e538387ea00fc2d785f910b6202c97283af260e10ac10b9382a8ff02840359475249a174c1f384050816488c906947ba8f64c443c0947d82c244eaa3dc5ad10b251e6375935aa8ef15dc23d547584d603a2a39c1f123021bac2d785faa8e309ac9e454518bb2079c0ea445d80ba079c9a6445788ae142422e4ac3807a514255fcabf1586136455b50ff897e43fa3c0c0670f0151be34b85a490131b8c404546d8faa1f32a35c16121e951a614982c2a8cf0a6c99c546584261692a31d2cb0bfd518625583cca8bf1644322516d8c52028c10a50f9a2da43e2a2ed2cb0be9516e35684aca8b34afc98a54578bce51562de8610a1e712fc87954538bca0e64031819d01fe00f43b080d124d9514624d83aca89f12fc9bc544d961a2052a23d3ab097a511aa25c53d0e3551262d485f4a88f205458684f2a88b17ac97d544380ca4f829d9d3b31009510629c84aea87f14ec229543d8b5a1bac0eb543b8242043aa1cc5ab0dce17eaa1bc5b7076150d6260915ca867011ca18c5c1079150be37585fea1ff12f487f542d897e0f82a15c49b270d50a629f9427895e145c22a516d897e13048b6542587920f1c2e584b08bff17fc2bd85fc969b067416a93e103ca075c3e2857f0ec12cb6255928c95b32b6459682f7169950860378b1ea4c31b84930541980de0f8aa03c5e70c254fd60b184b0a7e3159c0c753e5884a02b29eacef71df214829d3d36d00154e2e2de8612a7131d744035387a70e16b401e885b10160ec29c3c5ad0bf14e169388394a6fb171c1e4537b8bce185c3098743257d4dce95f9304a6e31f2c0ea535fa2b207948a052c78f2a)))) (q (q (ReplayFast.packedGroup 6 0x7fc076c45f017a03b413591e681db117c05e810300e617ac97d80eb0cd215941c1873701da479a254c7db04c1040e91184a90f2a409408191810062470c02e949f274a02f48e185e509521e54812805d293e52e2888c5e721731bb43084b2d8abe1cda254c0bd08be1e5481283e709e2488c1f984a9248913c6039941c8953117c2f3924c8207117c3ca90250952040c1f3941d24460fcc92285e70b86184a081c4f121e253749278795204a117c8e1805d0206488c254941d165a49142d585d9293e1b942fd885b10164ec49068fa987fa48e2596d49f0f2a40941ff920d0aff00cc9ef939889e312a4081922308be17ac97d84b90f2a40948e1805d293e00bc2bf920d165a4914044849b0efe2c3427886d70b861842596c795204a470c02e949f0f9f00bc9a693230fd915fe25481032446117ca0e8795204a470c02e949f07fe49149a682e910be50ba081c795204a040c878802f017a470c2f284a90afe45e412987cf003e505a3e7c0bd238617943ca902500ba040c878802f293e02243bd931107a612e43359393059e15fc254818502b5063624f943682072cb492285c308be179c2548795204a02f48e1805d293e013c0e5857f056e0af4081818d0ef61f3c044418d8206117c05e91c30bca1e54812805d293e3eac7d3866b26224e4c0ea83d3059e094c25c815b031a0cd43148666965b02f48e185e509521e54812805d293e3eac7d3857f165a43c4017808922f21df43bd82e904a6202c335931110be50249c983d3059e12e4a1c924f2172007c7d4818d02b542e6a0b80bc9f53003c053930903952cb6254949f017a1e5481294dd0206493c37385ab22ea1f3e019802d241a4194050865c895302f48e18073244617943ca902500ba527c038913b095249141f987850f92075412980eb02f61f3c00184bf24d91f3e3ca902507e6179402e949f29b202223c2c8170f0115fe8e1913b0f2a221c81244a988be02f48e18073244601c489d800d293e170c0e582a110920b543e3844106061b5c98a40bda93e02f2080c5d90dd64bba05ed239017a15dc92840bd8f2a409485c92390afe040405e920d0066470c02c80890ef619ac0ae913b110e4f849119245080611ea080d4a9017b527c05e9065020212a49224101820202f48328795204a42e402c83fb23ce48e422280c9046e4442080c785020249123c2c0bd20ca12a6a67923882031dec33591c30f2a409485c80590bb2040205ec57f00a2470c85c8795204a02f492281e70bb212a4596924f0b560fec37285fd22d217ea254d1c30f2a409405e92450bb242e40f383e70bfa1dec335805902030404a0244a58b264ff2080d1c30afe0b540ae913a817b02f42049238817b15fc3ca9025094a488c1f891c30bca0e642e0845f0bce42e4078809d005a0144088819d00b23ea41e4842b0c26076c2fe877d0ef61e143b0866b262202f40ea93930f020f4c1a3825504b20a4425d81010f9d12962e0857f08be179c02883ff27e612942548511253e4dd403a84d0895315fc2e0805107fe4fcc25494a108be179c0578fab1f4e11649ab93750aba11ea9c1c02f07ee5222793c04b039115fe2bf938323cd15fe91c947d0afe15ec8788795204a470c0f1802f033a42e402c8fa923ce3c9c04491790efa1dec129825504b24b943358289050e501410b82d1035a460411b81b520ca0274078876102da044c3cd8a7722c31fec1c441ad855a06b2793d1e721e251f42d38795204a470c0f1802f2172117c1f394d3248a179c8b086130efa1dec0f992e50cd64604a7282ad04a63c9aa3ed0f10f2a40948e181e3005e42e402c9485248a51f41fd8088a8fb470ca4292450bb21e5481281e3217201643bd82e90cd6217c9f0913b28fa488c1f985f8a8fb117c2f5807520f651f2a42d23923ce43c43ca90252386078c01790b922c21df43bd92e50cd6538c12994e4a2c31e54812805922c2022407883e7290a4192a72d1c30f2a40940f190b900b207540e885e505aa488c89d84032985538e144828703e6085c9839180a9b7173ca6d54e18ce60a7aa04c5a70b9e1734a04920ca9bb013c2e682c10395535602683c6a95f173c02983cca107029484153cf8c520852926c795204a0f9c1f694af0c2544468c08031011117f60168059279d117e22f82e910be53549269111248a174ca4f86eb0bf9117ea6a845f20ca527c3ca902529ba537e003808aa9bb53543ca902508be4194016949f0111536e02993f2a9b31deca6bd3110f015356888924529a71e541fd902488bf44449228795204a0feca69949f0f2a409422f90b900b2022422f94d52171117ea69845f24464444922949f0f2a409405094b501121dec33580730f2a40940748253299153563ca902500b24444922924d0ef619ac8e1825b28a1534e22f92230f2a4094019920d006246042e7923929a30ff4a65445f88be01340258049241a4604878949f0f2a409402f94d105d24d32a68d111248a16b4a4f87bf29355326a2891c288bf493422f8467217111962558871249d117e3ca902508be00c48c09355046e479a22fc0a108be483491c84450189117e3ca902500be527c9ef9111248a16b43ca902500be02bc92685d3293e3ea4044877b26220f4c22f84652991444688891e6a99f170420494caa99b014459654cb809a21f2a64c3b1075e) (q (ReplayFast.packedGroup 6 0x14c02382471dde38e40f48770983f0b5c5d04771808e38e40158c1f0ee217a47868f351e9a315625e8810983f102479c477180a2143428d8f3908864d943b8864b0d4a12c245bc8b71e8239ac60f8f31008e38e491c83e707e20fec62a5239808e38e40298eef005607a491c81ae983f39ac7a088b7005616cc60f821d1dde01140278e391d620fdc9c1880f0f0602d4042805d1e193156a9c8f3c983f143428f83a708b639ac7a08431116e0c74197824d183e013c75883a70a1a146c62a4c1f8a1a147c1d3845b1cd63d0421888b700560c74197824d183e38e477784310b6607a40d78b850f7e080c96783af07ce0fb4a9cd29f1e69307e77780431d620ab418e832b0586307a62ac4af09363152a9ac43107f20eba779cef300a6011c7184ef39c7a0114779493980b64de2077c16b02ce03ba49bc0ef1d1922de18e832f049a147c0b4850d02d6059c7a08e6b116e3bbc10e893708b2116c1cf80290b2e235c786893903b654d40d78f350f6e1794034866b03aa094c07780dd1d1924e678685970b1e242c0f094b71e7924de777821d02d205ac49b84311e723cc41cf80290b1e3c341e4840b081238e40fe81df121522de7358f41063a0cbc126851f02d214340b581a30cba00a422d8f31086224e405a88b6926f05a40b58937127200a2739ce7308623d62a9bc6ed0e6d54d63bb840107fe07f241fc54106aa20fa3b3c4bd0ece4eaaa99c0bb02ed54c60938164955313942738aa8aa5f2ad42738ac4aa5b0e941d084ceaa57171c2e284acaa5315940ab84d0aa4f1c143138520aa4b04a435684b2aa47153437e852b0fdd54861608cf8aa3f0e7c1d18452aa3b1a7c35885a4a50f081c06c9286aa37164c2c386bcaa33106c20985e925f54a1e1b6865b250d545e295950ea48b0da492255158a96544e295950f2a234bd42b5478f8f1e2132113c5170a221342111c2270616088aa87c347016a05daa86c37507061d62a85c47b08ad452e7ee917b03ce452a67cc5cd039909e61c091aa84eb09e4191827499af542c67c82f519ad542e17d82ed1a7154268b98272aa0f0e0439c5505a4d21ca2a7bc53d29ed540e294883a9107081c44155018916043aa7fc35125ed53f60a682e4a9f70dbc2ad872aa9f317240e453df82224f7aa7bc74d25ed4d0637e86c7051e4d043944953819e254a3efc2610f661f7aa7ac1cf04b949162a69244908314cc4204435883e10d2a79c52f0e1953c63a494ef8d4e1c7aa76c55f0e7553ae3178722a9d30d8ca28c55328a1539e33c928ea9cb0d8c39454e3868a1a3c38654df8abe1cfca69c37d0e6d532614982c6a9731a94a4f54b58a221162a59c5c727e552a609682e6a49b156c92654a18a2e1162a4fc3570e9214f438f5485824e12c2a3ec5cb0791425e0759096a8f7121c08754518d8a1ca2a1bc247283317240e554178a6e18bc38754098e2609229fec1b505894f8624184cea7bf19e4163423384660cd414f858b21e1222e445846c911f223c11053d186de49d439453a58c5e09329cac65b0e551de6395877908d94df61948248a647120c25653098646092296dc52f0d061c3295cc683251d49b695c870ca49f1b44394524d86d24916363872885530aa43cd5223868214b405d8179823205e2906d2bf280d479e40f87a6a38717340e351818852148289dc247041e1912888c4ad00a24df2878c5990c8941ee09682e4a0cb02ec57e50258ee611a27f3c075163d02e605c80d51f97060c07bc0f71f8f1e343d84fab9f563f2c03480671f8d3f2e7d58fe700ca3f2a7d5c05b00ba017c883481180ba0fc42f2808910220f4a7d4c49b007a4b6c1d847958b86135602281c888cb101ca0c445f8b824f42004d4a3055e0022120c5bf2221040e2df85c1241503b601f94a325c64e6205ec45f017a040c27892230f2a40941f88795204a117c05e810309e2488c8e185e501da52d4a4f924d22f21dec129866b26220902083c1070051040e1f394b5293e1e548128465011203b608180ed0f2a4094018918103e6479a232c10308ca0ffc911877b0cd61354a5a949f04a6470c3c2c5e503a9135608184650ef64c4433583ff24460f9ca5a949f017a470c2f2824190924e4c1e982412275119608180ed0c1a182c1f3845f0bce527c05e8795204a483401991e704d607cc8c085bb0cce1664232877d10164b941d894a30362124426a924e88cb52d49264241859e12e492841038f2a4094a5992450206488c22f85eb017a01cc83d949f0f2a4094120920d006616b404482e910be1bac922845f0bd602f4039907b293e51ec2fd424188be02f47d484f08207040c8c092450f2a40941e7926d005600cc017802d241a43c483285cf048211949f994af088a1062120d2450bae1e5481283f324da00b4832824104a602f4050885f01d201c43c2913a88cb527c23242418f2a409492283f30bae09041e988190f965322120c795204a49b40169065005e43c4019920d0056040c8c080bd08be3eac7d3824100e212fc89d42418142173c1cf81a30052041408e81cd048208bc19a826f01d149b63ca9025248a0fcc926877b2622175c3c092450bae1e5481283f3249a1dec98883d3097219aca4f80bd2276470c9c99451059e094c928c18500e24e540ad524da93e1e540449024a4731efc17487dba9be0222081c7950352) (ReplayFast.packedGroup 6 0xdc01492c90fda50747bb83ef116202d449947ed9d363c8419783251f3e09ec12d88a7016a24aa01bc76f1cf205ac0b4865d1dfe52dc7ca804700a2393475f81ed0fda0f049648e9b07f60164078809d006e066c2fe88b315461df408a87608fdb011c726832f0ede0c740b581690cba093c73c94b71f2a4b2474d80f107f62a823b7d4b71f2a3e24ab18f610ede00ac020804b0092393477f8ebf03da1fb47c495632aba3d823b7d4b71f2a3e243b78f77283a3e7c2e983a12ac63d842d6816902d61dc40618029059a085c79081a31d363bfc031825b007e0784a904f41a5164c1a3b7d4b71f2a3e24ab18f610b5a05ac7a095652ace10aca5d80c3042e08dc77f803f2982203c3b7930703b607b4aad8e4ca97755947c495631ec216b4015804100960ebc7268eff101e017c0f694baaacf55947c495631ec205ac0628041009601247268eff1d7e017c0f687ceaac70134ab155659f120fcc1f58e4d1ec20104ab1c4452675557e197831d02d60314064804b049155669648e9aa96f3e24966955f1eee3934a5b9559299e3d841f6803308ee10ac7a08f89299e3d840ed81f31dfe5304aaed2e32ac55566a5b81db1f12557c72692cd1eee017c0b38e791e4217949648e9b2ab21e1e07892930f0d52de7c492cd1eee05ac0b395652aba3d842e094b70bce3e7c23380e71d3555767c4851f0a1a0e9caae55659f12557c72692cd1eee143428d94cf1ec20fb49648e9b08ce3e7c2f386130b7e170c7d18eff095a12640f48bceaac716ec0b593072936085c75f8049018555661f88e4d2ab252041f48f60aac309ec142555f8a3e1434aac955b2902557622d8476aab7010404d5559865e0c740b581f503ee03bc12480410185555e3bd866b26623e9aa90d521260d555613580eaaaa707cc7a0553782d6059c93f54ab82d205aca9b4787a95617f22c0c1e31e41037e0ce87870cd607540e880df0b0204bc3ae55518ab6060aaa7cf2103ce3e52aa6c5a903ce17e2aa5c53706961c3a771c1330da23b8aaa4c5370e1d551e3ea87feaa8b059c0cc52c7a58e046a408c4bf10213dce077832f0a2a0c9428d8e6b1ee63a340788e3900da01bc76982711e6a133c25f9540aa87036458855419e1a3b4c192832b02ce0b8416a953f965e03546494f7380d601cc0388e391e6a3c34769888787e2221a7aec4d128413d567aa83f51ee53d567aa83ef1eb93dce1f48f72926b171c023840b126954f625f89e0aa77035c72e53bf8c424efaa9cc73d0e3d2a8655080bb14b554de0d180450051548694581d4a94f0fc41fb8f54a7c700c40168e64a63f1cf43314f51809e5482561c05f263e4dda48bc5e70cc51f6e01687da9217017c1e940ef9cd603bc79e890b1c7200b40f783fb0fb60ba442f86eb122e3cc40808f0c922f05a40b5865d1dde16bc2fd85d91e19242e0778f3d0dd639ac45b832f063a3d449f181a3048e3bbc78681fb006e16bc0f585d9122e17ec485885b10b202ec4058ac3075e3cd42008f30a7c703bc79e88b71ea24f8c375816902d600a41cf83a11e623cd42d6816302c23ac476984bf1f514f8e023804500863cc47778eb103d6522a7a8c3f51ea20f9c1fa93839e623ce49a8c5c712693d460238f3094db05a40b5859f26a124d622183c881df3ce4735816b02d203bc7a88029073e3cc401c83a11e6a166c3b888b70b7a0cbc18e83e914da091c77786490b7610ac1d7880f0f0624d491c8e38926b05a40b5840f126a02d4458523980be07a40444a6d87423cd41cf8f31007248e41d08f35081e38e402f839f1e620fa401c816b02ce29b404280f101ce3a329b2c1e3011148e61f4861303b607d47868e3900d229b40444f519cd6068c7778037063a0cbc123859d01de1dc445b85bd1ea219242158f3907ce068c777840908063cc479a85bb1586201c1d74f519e1a068c777831d065e091c2ce85bd02d20c94286832b1ea21924323860f088648e438f86a50d4e0b8c7a6812b05ae3ac4156896aa4733cc40d18eef063a1434195851b27923d2425682c509320abc4ba4f519e1a068c777831d065e091c2ce85bd064a0cac32486470c1e4c3c9f986a51e920b8c1628f4d055e0b5c4b54ac39e1a01a42f281a31dde05a40b3866b26221e041e98ed30972056c16781dd27251dc60b4816b27c503be45b801500261dc40ed80ef1e7129b63bd931126ee3d32077c5bd0a2a0c94195851b01de184c30884031e6a4b2453686210cc61694a9b867694db3a342338f4481df0cbc19285e70bd23d141398f3501de303a49bc5910c991dc63b88f31005622dc2de832f063a24dc3108a6d1c72011402182471dde3ac432485bb093610ac1d9880f0ede526a536c7711e6200ac73583f71e724b3479a87db00be0fdc3bd931127563d3249bcf390ee23cc45368e3907ee00ac45b8e6b065e0c7449b804f048e3bbc2dd87db0efa202c9d883af1e9210ac32587131ea124de45b87711e6229b471c83f71e8a00ac2de8e6b065e0c94286851b1d620154257849b0fb61df44059383158615ec2159239036e3c34139864922f224dc2c8825b1e6a529c7465239816e292a607c4671d1929b63b88f311cd60cbc18e850d0a36011402182471d6212bc24d8f45065e0c94786827301de3a3412d8c0f016a29b249bc06902d6059c1f694ad126d1dc645b832f063a))) (q (ReplayFast.packedGroup 6 0x143428d8f3504b24f523c3c16902d626444ca80288ebf146c28684af02d205ac7568f150ebe3c423b7c1db0bfa16f404d806b00de1dbc7448f151e1a21bc2338f248edf1d9c28a851b099e0cac19282e103b60cbc16a81dd0ede09c479a8e8d097e5504545476f8b7a09644378ef71d0a119c780476783b63b3c0ee8ed304b23b2a3afc49b097e27844ef8091005117f628d850d008e12bc020831d06560114161807903b6147c28a832505c217f47658ea91dd63bcc24d82d5012a037c69983e927a917f628d850d095e059c0cd81dd1d9e3ab47888e67055a126c66d8a7b164204c4058947e8b0301849bc446183b6118479e825909773bec0ee8f1c88c311840f28f0c88c3076c12c845d83d60794775429188964cea12cc04500f9037e2de94a480fb08e4a7c40379f1200dc12c8eff00fa39342078f9503d600dc7c4807d1c9a10147bb840f1f2a037c7b082591dfe16ec1f382911016216ca3c4291806e3e2403e8e4d080a3ddc2078f9501be3d8412c8eff0b7600fc1f38169076252242488ebf008604ac15086eb0ebd01f603e8f7701be3d8412c8eff007e00dc1f3923900fa0a447bb407d81be3d8412c8eff007e00dc1f38f8908063e540f6845d0112118475f82591dfe3e2401b84031f2a07b406f8f610b7600fc1f381690efa202c97283b1075e06c403e849105424f9c05d8e7888c3096477f8f89006e100c7ca81ed01be3d841f387cf08bb015c02c955884b3037c7b0803707ce3e2412c8045009e393475f84611eee100c7ca8805101e1e0c22e8f2088c309640228e4d00be00340258e79005600dc1f38461010a03c4aac446184b2011472682918ef64c449bb8fa684b309647ca829108c2554ca6e4461806e0f9c12c8f951f12100c7bb840f1c9a017c75f80df1ec2126c7d383978dc61d9a148c2591f2a00dc7c484031eee103c72683e701be3d847d193b1101e1e0c02f803326ca3c8212cc1a301be3d8401b8f8902d21454286851b02d6096472684051eee0a447d184ad09320e5c048815f00523b7ca96953c872f3e2401b82591c9a0a447d186e501be3d842028f770bae16b40d183e702d20c74195816b1d7e00f4a449147100e076c98887811dbe01b4014858d058e072a148c0371f12096472684051eee175c06f8f610dd60a4475f914703ca3c82148c09929b9096606f8f610b5a17bc0d1803707ce05a40b5803304b23ddc1d080292a9e015c3e78ebf01121df440583b12762124443b8fa284b3037c03c85ef006e05b61e7841681bf3e243b78f89006e102c72684091f2a07bc7c48037081639341cb8ebf01be3bfc0b581690cba00b41fe8f7700be0e642048f950bae0f9c71280890efa1dec335931112161e042a884bb1dbe01c474d8f21013a11840ce939303aa1d84148825904aa05bc0b6883c872f037c77f80531f1200dc2058e4d005a0ff47bb805f08123e541f38169072e0224174885f10e23e8c2558876872f3e2401b840b1c9a1024aa740df9f1200dc2058e4d005a3e2401b840b1c9a10247ca81ed0b5e0ff47bb86eb22e900de01b858101be3a6c039806b072d037e2c0803701be3b7c0368075072f39341f88f7681bf0e5c7b08037001a3e2406f85fd1c9a00c40168eff1cf2173c43e45fd81be1e1c2c083971ec23e2403f95631c9a39e401a87ec81bf16041cb8f61006e3e242fe80df2ac639e47b980f11c9a01bc0fb8f7707de3e5206fc5fd006e023c7c483971ec2558c73c809d0bfa076c09680cf1e4200dc02b85150a36393403b88190ef6037c12d8f9f0bd613449ba4819806e015c0414787806e01bc7bb812d1e421454192832b0a36133c17084bf05aa2a2a2fec0370bfa39340378f7707323c840ce83971ec2015c7c495631cf202740b18ebf097e0b549d345fd872e3d847c485fd01e21dbeab18e788bfb04b401b80cf00f201dc1cb8f610bfa553c22fc5e908bd17f601b8f21072e3d8402b8f892ac639e404e85fd01be52f22fec16701ba289a2c0c76f1c9a16041cb8f61006e3e2479085fd1d3601cc03895631eee3b7c73c802d102117f6790876f1c9a16040b383971ec200dc02b8f890bfa3b7c03a8f770bca558c3c38e788bfb3c843b78e4d0b020e5c7b0803700ae3e240b395631cf200b407885fd013a1dec94980de8edf16040b3803700ae145428d806b00de01b474d8f211eee3b7c26785e5097e1e045a48aa5103203549b84581872e3d8401b80571f121604726806b00de01b474d8f211eee3b7cab18163033a179473c8b4d1d7d0e5e1cb80370a2a146c3b78e4d00d601bc0368e9b1e423ddc76f84cf0bca12fc3c08aa51026514c3f6c1631d7d1dbe7908033072e00dc02b81e32aae4d921cbc39707ee39321cbc03700de0fa47bb4037a96e3e5401b8f6107ea1dbc73c94b71f2a00dc7b087ed25923a6c04e85ad00720e5c286851f08b60cbc18e88b11c9a03c455088af049e013c0df8ebf14f2046408983b100b24e22458c7ed006e3d84286851f0ede116c73c832f063a146c0218045095e3afc127849b1b5202ec62647eda59200dc7b0876f1cf252dc7ca832f02d20c740b58e9b11620fac1fc8f771c9a0e84a0e80292956093c3f648b1806e3d843b788b71cf205a40b588b101e2393404d81db03e2058c77f948b1d7d00de3b78e79296e3e541978169063a05ac1cf865d049e) (q (ReplayFast.packedGroup 6 0x548623c91e0a9f301ac73354f7839e464aa71c41b082201bc97d54c1a7be31caa5ec0d70ab2060aa5dc20f0ccd52de2b383830e7552b65c694ab8cc21692a3cc55528f1526e04c8200a917083ca4e5489a51e044433c84b2a90b02bc744547f8aaa060aa3cc0d724f9518632f949ca8a7151ca24c0d7030550f64018388a867083c3164b0f80962c3aa09c0d904c1500e09993fd8aaa06029fbc51708a54fc61da93e7824e12ca9f1c35d07121ff495393df8a6e543a9eec293028a0b929e8c3b509654ece194824ea7630adc12748518cfe21429d3c11125294e8e125824f04160a229c9c1a904454e2614682c6a70706d410140b986d602e29bcc05301853c6637e8f1892170fac4854e3187f638c2699c5e51a654dc62ec954ca6cb01749b2523987e248e29acc3f5276536a61fa8da8a6a3174ca24532f86fa53f2971c08f03f14a1e2ab9286a58f156c9e8410183ca0402949c35327f906b601d81aca49f00f4a444209833e08223b2c19f0ec93d5613e8f549f8f0d1c7a24f3d8ab63cf2790c3691e413aa61aa8ea89d130d2c744478580d21e12081c5bd02053e9e29794e29f470fdc9d8418d807a0632425c067109539362e48e4c9c6b0aec71a4e2b8b9638aa7cfc05327ed3e561a894f68f2b07d43ca4f89881a50ca7bbc05326b13dbe1bb87369ec30dbc93b855b030204b42684f55870219849614f458a6a54ca79ec36f0e513cc61a58537254e4a040ba93df251d3c961aa81270d660b1a790c553249d3c762af94d29e2b14c4a874f118ab649dc44a818105b21ca2735c5351cd53c3635684b09e030a4c7584eff828a0b9a77dc1831f8e03e277bc09d006a4b1a779cc3f0e513b7e1bc82708a5b159c1c187368a07107c29685029d9f14142878ebf8d5a5212758c14506f60b82754c6a70e393a6e1948319036a0922746c33f25b53a2629b81769cf3190c3904e6b816e05da733c38327e1395602281f100f9393602582450399113621e844d0a41242e01985ad0bae02248ba877d0ef6202c98883b109ba242a0c4c189070203aa724c0310b5e45d271ac10529c138c62d693b10dca5172715c05128c1389616a907e9b530794a1e4d338f024e8ca4c4c0fa0ee41fc0ef8fbe94f705a40b58a7a96931884590c5eb0cc51fb601b80870472172418e832b0fda0b1c0e34aa58ad21d5a499d41303a9075e16a81d6921f1a9438f429180e2056a043c087052238e2458cf6f07d23d62148cb49006e0a441f3890f01de4cec590844f1161243e0488291806e145428d829101de3dcc037806d099e243c79a8ed3126612fc55249339eaa24d479c490f852203bc01b893300de243a457c5bb115d0a4601b8b4905223ce25a6c16109a12d26006804101dd2c860b58245018522be01f88ae91633bbc798803f11612b0e01f85bb260d243e79a8f4500d6303a486c16902d624344878028954300749974933803600742de86210bce16943318515064a0cac28d8737279219da043c0871e7122c63b5803702d60314061842b042e091477785bb115f0ebc9719306810f00dc55088b11e6a24cc043876b144e3cc414880331e6a3dcc4574a2788124d42499c3e707da4e0a458caa1006e22c41fb8f39116e3cc2458ca2700e63a34192832f04e23c3402e80870bd21dac01b88b11cd652b456148b1944e0c94197807304e23c3402e80870bd200dc3b5893301121dec33588b115874f047a24a2787422a84786805d010e1dac01b816902d603bc014893327ba068c7988eef0b760fdc044877d10164b94a6093070856289a550c00d01de013479883f7001a03bc0248eb100963bbc0268f310ed6522a459c6450182191a3e7c5bb2935021e01b80870f9e0f9c9ed88b28f9f1f3c79e4a7b8346012c01447cf810e29ec006804d00921dac7988eb115423a3402c87ce9543059c99a4a7b810e2a8453d803695434cec0434a7b88963ce2499c16b1265289e10b80ca926700ac01980311e623bbc22782450195021e04389331e69277e28a83250656146c33b87130e6d24ce79e8933005a39aa499c3f31ee61dac457cac31e9921f62d683ae810f3ce407788af064a01cc1978271001a1dac01b887d116e021c78648b787fa4d42043cf4527c603bc02b8f7311621f24174808711673cf41fc8f309163177c0ea825b1d1922be19280ef00e60cbc13880570ed600dc79c887d10123d147988f0d1d1a3cf473583f9295920261fe880890fb188443bc5eb0ccd20f697c870e9013110c366476b806e1dac404481983de3cf2404c2590edf38e40f18f0c88c3012c230476b806e1dac3b782590ebd1dbe3b7865103b608e403e800d065e0c9496495608edf09640ed876f0ebe179c31085bd063a0cac0d1807d0472013c00a81c70c8e5474163476f8ede078c792476f84b21dbc0b2825903b620223b7c25903b61dbc404c75f0fdb013c03e476f84b2076c3b7875f0f0f014c03e476f84b238ac0ed8e3d0ede1d7c03e800d1c6a05a4192832b02ce0b8c72a815b05ae178c25c88088edf09640ed83e707d2037c720476b806e09642fec5fd1c92079471a475f8ebe38c40ee8e348ecf1daca01475f83d2078c77545fd83de078c78e44618b9209140e4425982c2058c23085fd0ede103420385150a36133c0ed832506560b843b3875f05aa077412c84bf01221e1a12cc51f0a2a) (ReplayFast.packedGroup 6 0x581c6ed5613ac2257b439e9578ac23027c70a560f81aa426ab06d27701aa0b6c27f8182ac17567c78a55edab0657b2b04c33d06be581eacf8e6aac0b33147028b6d1baa56acb01d3b71cd558062aa927cabff4edca5e55fdab1e55d2afdc1bb059157e61c0866104e53186088812718c157de1c08567116a1694ac7866104f531860ba81710a6202d463055f58fa64a9c1aa8c732be202d4af186b3024e4e4aaf9cc331e2a351aaf8cc731e2a37caaf1c5430a82578a9c9c723059218bc9c955ef85ea567c69f55ed9aaa0bd470955eb8906549aaf4c323049d504ea0987faabcf1c0437f8e1cabcb3ac40cc55e3867a371c7358f1518b1578619e8e6aa72b155c9ca4dd79cd6375aab8c3612979027e04f957127c70cfc94d409f813e0cfc63993e31aa9577e0a583d709a557763fd95dba4ee52f2aecd07b0301575e283851708b557561bf91e2aba7049c14a95beaba3087cae7c1a9059157361ae959eab97058473353a782c2399c0cc4c13834e55f204fd3a7013e304aae4cbb71e222b8204fc36304a6027aa0bc363282d254ea7d89532aa14e9e9d38e16ab8f02bcae0c70f257a3a229d3d3a72b060d746aa5573a5024a9c29b8e890e1e02bc3179492a74f0cfc1c487fd274e0662a5ac50529694e9e953833f274e1c1c60983810e02059cadd95c3296e198432f9572ab771d6c29654f3aa8a4a72609ccc5216a1ff49538c132981521694092a706a614dc79892951d124a3c3878329022202bc33c94849827304c1b1833f07121ff4a79833f06c60e243fe928129ce4a9c1a983290a6e4a5474495c70e1d304e6098e16aad31c14107833485b749dc3ec82db0f3555662ad9558a82f3c444445157867e458230fc14322ad027e19f83890a6e0d4c10b87fd2b764a9c9408e891cd64a3c387809f0b62187a635c06b0135304ea0b95c105264cbc19f8f012ad20e243fe92a718d6304aae0d561067e0e243fe92a72982505ea0b8f01052655a41a9833f2b820e22ae3c111015e52163179290a82f06642b38383290a033c0c7815d2ac20d4c19f83890ffa4a9c94094e7282e0ca41635485a90a3312ad1d59f25295216a4290b502220cfcad187fca90b52dc85a86512ac21fec3fe87d9254e4a041308205282f0d4c19f94e7059206d41449417290957163fe8388ab87070435582c898d71fec3fe9277254e31aaae0cf310ff931aeae095ab27be31aaae0d3df15f5304e9ef8c12ab7f04f4a3d55bd825a4e5a435d27903011d960da81fa8c3f187c3b2886b0c6556ee3fe87fb0df63cc4adcc28d0f351f7e3ef8d94ab6f0dac0c155b582d20a5494b55b38a6e0d2cad48174ab1f038cac755b1837e048c16455afa3760b54899556d81ae1564ab655ad81b214dc8a655ab81aa0daca3f55a9a57a4a3aad3c7d50f4d34fe7358d3eab4b39ac65855a3a54e4a52ad0c6b7058d567e9548388a4f7035c2ac927aa2c349dc8b0559d85924c967cf84b29d1b1ed424085028fbf344499287df1d19566e0968164aad30d7c1b08b129d1b55a4746559986a60ca415b82469d1b0cfcab083890ffa4a049538e131d1a37cc7358127251e375433c93d0aad30a4c66290b50ffa4a9ca6094f386a63cc23efce170fbe55a2a09d27723514fbe2c393ee8fbf385c68893250fbe1cc432894f3231a0cfcab083890ff61f646398cc5040e504aa42d485049953ce1a9833f198a42d43fe9281297653cc37a860d2b3153ce33c86ad0e1a14bc6f954bb85263cc23efd4bb0a5a19446398b6d198a035410387dea9771bdc300860d05120cfcaa291f1297655841c491930de61ff416b86790d5a4a04a798d46ab3335541798bfca9770d4c380829306fa52ec19a5291a5220b22acbc66b03a54c9699295691c2d5656194831b065e5192ac9c0e704f55646194831b0589563e0708028ab1b110c20b558b84e60ca418d9586ab13183437c53259c2e4c943ad9578aaf70a5c33b53259a224c943b3c6072af506363b3818ca64b385c9928d10ab0f0b14163804f039156161ae8388ab073c040cc53258cbe1984500869b264a31cc37a860d17fa560c1798d54ab070cfc9ef92a70ffa0e241b095719e022db2500ca012ae1560614b869b20d15126a248b6caaff1c3ca1ed43d112555a6a5b8198a8a70e0439a5325a64a514c28a8b8ca8a71c0419f929d296e55a41c487fb24ee2db4a298b8caafb0a540145325a64a082c1a983812afa16342c7864103820924127826b018202fc0cc8567031e455c2b38143031d55f632f866107021c04aa29573940a55da992c65f0cc20e0438095790eb64c9432285c50b7a1bd2992c3532ae6281413e957d0482181cabb851b065619dc99282c4aafb5514abb957b8d561bd2abac5672ae955e62968198aaef0d4c94b92b5052e1692abac15d031d55ce105835329260924aaf81a303824a5c14b9571940a1692ab7c53f076a4fdc25647dfa3520dac3ef42db84ba0b6c0be556da7be0d9c3d0956ba4ee060a299c3490a6618c4387889124c63d1210ac423084a0852a32d2b528ca0cd2ab4c36106ba2cc2ab3c04b291955861af9560aacb035c84a556186ba3252aaec2970669556606a8182aaaf04cc0be4dc79cd6371aaa9ccc701aa2dbaaa7cb9723522b82aa6c335256a083c2d2554181b2035c589553d998e46a45b755339cd62f72a96c04d0799))))) (q (q (q (ReplayFast.packedGroup 6 0x1ee9b4807b064244841a981b52aa7578c0fc55078dda1d42890c07b06e22ff46aa9369071a464c0f182d51ffa058489054f982c2134a9b4c38b00f538e61b7855b0d774da4a7d418dab4a365203dd5a51b2a01ec13f8353072a1aec1a9807b04fe0e540c88e15031a01ec961820b04e238e470a87510e02197c330820b04e201c4a43806b003a4b0ca7c9507262a17f4abb5507801a005c1a981c10492091c32080c4a9f32b845db8367069652f4ab987ae9c731d4410583530e02039c96493350046091c0e095809c4b0dbcac2418d86a609fc1ca918d0e8a38945b98d5b06ce576c0c64e25a58619440c6889529f62db26b6c06d29f12c4e05796108fbf0d2c29b95c0852355847fe4081912a3c8203dd5a500f60204ac18d2881030a4404081b503f206d470a835302c62c4c161408180f60664ad2807b194a0a4470a95a5178e073c150818d112a38940b081471fc636340408f210fbe35b240cc8191c71433e71d81ef1e7d2e5e35b82c480f70d4c148839500f61aee0da81f90d7607ea589c53706960ca474d92a50c5e571a35dd507036a0d4c047809902c60b0c16481a706520a5474d86ed0b7e4a9430785950b22573203dd18d00f50b4678781e31c7501ee1488e152aa6064403d8c9516262e5c1a9839505a20bdc66342d186ce1d146658f11031b14dc1a583530f42222494a8e8929ce1c3c08880af058e18bc194824c80f706441a9839505a201ec5db8b3101aa03ac96e407b854201ec35d818d039e41fc0388e25a2060b648c842d183220d4c1688bb71662035471290cf25bb41fc0f18fbea19f4b749a5824c9c4b14dc1a5836b01aa18bc3878889112249dc931817d252a04b4b0a42d183220d4c1ca82a100f61aec16881cf01d641fa168c6bb031b2ffc29b834b15c20d940758e2502fa1ebc94086e90e1901ee36b8bfd2c423f8c03d808103de462c3769191231e0b64a23866f2206461c0ae845f219e06348c2425585a20952aa9c16105220644aa98c9501d65504712906eaaa70a440c896252c4d1aee35d80d52aa60bdc598562797fa5884aa0907eac4b06440755507836a0d4c02180412a0d39667508e5901e23a02afec1ef1cb50a468c695fd052258646aa5623a62a1cd2b0cc2f71c25585e035809b001e0392af3c48f0a410a46b0c96171c2a0e4cafe9625198a46ac38096210522588c59880d52bcd0a46796835302c23fc4148961298bb3a2462e80f2ac4b589cb128c9519962c4cb1182d50ab60dbc0c082d70f66227479e5627825a0584b13962119962c4c1b7855b03021ebc94094e70de5589e7f89613046e412c07895e6ac4b3554b109623a22a0b648e34291846e08a4825833501e20a54148908eabfb57f45fe5621839e3552b0fc55506de3c840999368ac3b396c0f18f2eac370db4a2856198322585a393c2b7066909561b282d704aa1c9ab0bd5fd051158560888164ac273fc40f49150ac23498c74455fdab4a0a0c6ca55f58ca21ce2af7c60d03fd52161a59484abdb01041235585841609c496180cf0ca25614aa855e781d6423aaf1c1630585573601480bf0c8957169538172ab4b0e1c04f5585a4e653eaac0c3812c2554ce1bf929685cb055c1725507a54a0ca416154f387121feca56c89527294a4e06c80f890eb21d43494b5b8ffa42d23f6c33f0e19027e3f6833d013e0d8cb0883892bea1ff25a8cafb1e2a2d6a3f6d4ad2c221a9cad892af06aa2d4410587ed036a4a4c13e8321048e53ae99e82708fdb2d44b0894ad0d4e4abc1aa86ff013e53cc149929d058a1434a7587ec96a35844a5686a7255e027c5a881b52b020b225a8d611295a1a9c957809f29e60cf4353835505260b1495786ff06c60e243fd87fd24ee4a9cad295592a0e18bc11887ed066a0dec5a855078d4e0d5414982c70222541aa79c33d06c60e243fe92a729e60bcca995581824e044419e8363071256043fe92a70a62371aac0c3632c29558682b80f121352d467358b50aa0f0d54391852302e952b6ac194aca9e70cf469f54adac22027c392875906c60d5473c94ad1aae0cf4af754ad86c60bd419e83892552375a9d9c29306f20b8a9c9c6ad1beb049c1644ddb8f423c526ecc35327660b0a63cc7fb112a155c394409fabda55846ec809f1bea31e419d83550d4e02d46ed87fd2726356c14982c7058a31840d487a70faa087c1878388a7271a9c6fa8c791bb61ff419d95849bb702d419d8355254e1f4caf18c612725027eaf695611bb237d404f95e71bb653cc6ad4ddb8d4e4abc6ed833d2b9a39aa6fac3550d4e1cf4754871f0a0a150ca838df5011b023437c4df58d4e0d5439e871f0a0a541c1c0865f0cc25604754863f14013766ab0809f1c3a0e046ec829305ca05140cc4dd9813e35641ae95611c3a57b419e95fd2b8a31dc05a8a09140e4a9c3e98c611cd63c54a878dd91bea148c3568ecf096612c416485cf090a06a4111821f0c5e0814a3094acabfb027cab08e1d1412281caf695e703320e04ada96170d56570cad895fcac2f0e040b394b72c27198432f9576aac357b404f95610526584c35383551e4a0b1c08886c1199637dc19e835f0a625856acf81748d831cf4360871eac2738741be82e2aac35584af696110d4e0d54b098ccb2c2a31e410380b5067a0e2493387fd0a461f4c391862f0449585619e86a7255e) (q (ReplayFast.packedGroup 6 0x1ecab5835505b60ca404f95390c5e41545c58347044a03cc09393f10592185c0d490510446355437387d12b062dba079c07b171603cc6198ae0844b01ec04f956b06aa0b6c194862f044a049c16485c90c921884ac5422580f62e2c11280f28f872d441c9944900f61f0c5f4c0b518e51f0eab58355176e01ec0c8809f06e62e2c57087c317d230ce0f1904497d301ec0c8809f06e655ac1aa8fb901e60ca4aa847c3a79e003409187c306524cd41384bb786aa1acc2a0872281e701ec04f80f3019e09c25a8ce172ad60d5461987210e0e4bfc05a956b0e0e06441aa8b5118661c8497f883f18b22b840f1904a95c32edc5708be906d23c446ed4c59aad60d545a88c330e4201e42308bfd03c6584a112c3472c721e843d387d5044a088c18781e92b9130ce03d8c59019211e48304b519c2e55ac1aa870718661c8497f80b500f655ac0c8883f01f61e243c592a716a257ccb1bc36f1e2155460b1964e81e703cc3c4878b24ee4a9c5a88c7586de5542619c07b289231645c5956b107e58e43d3878d01f52e2e6198b8b05ee31d2a24c1912ad61d2c70b807b2ad60d54353871f0a863164754862f107e58dc1a396390f421e9c93b87d5044a0c3c5b6855b289104a61e081291045594629f845b0a2e12d2b27d60d008a0b0ab26c5930c21592e0f28ff0ac930f5420c5623ac46591e2e185bf059155b65b6956d1aa9591632880cf04e9590e2419641876a208ab1fc5c50c8d58f60d28272ac5f158c39d5275a9f60dbc2ad9274ac1b0b0c1b281c8ac1701ac99a55d18b92191aab5d56b03194ed638293b4aad73854ae882932c6e027c1a6956b058e05749a955d183225742afdc4830a7e0ed425655d1aba23852aecc5910c8d57466aa96372ada2db2ac1c8952b061bf41b39277112a554416e80cf0f36081413b5539aa724f3a0aac155029e00a2ad3c36729790b761b4855b1e7a0b740c0555d8e065572a9cc04900960b229e7d35501860844138530b86aa1a9ca9c52678a7e4c2a62cc0b5016e3162053c0a7279d41ee7fb909501e2413a33dc67b25113c9e245852098c30cec1c44c45a4ee41ec0be42e586f60b923ebd2691e411f0e1b28f270585148e2ad836f24ee57621b2c2c30b9a0b1a0c3c1870f850b6e16285c92b0d085610a833484c301e407c409f85b60d54130807b2b4e027c14395d1068e02d41038c4518c20a3429187230c5e08943eb87d524c6543c27d836506be1f32291c207016a0d1c291854324ce03247368364aba3569cb05409f813e569e16d835504c23314ad387412c6e0d1c05a8207188a318414682930fb21e6c37e8e16ab4f01ec66282db06aa098441f871d0e3e18bc2a18c73068e02d410396392b4e0892ad2c1232bf50b6ead282daab9f0d8c1c44c45868e1e843e88171188a087a630c347058a0b1c0d4811118c14e561b69394ab5b02d4103821e98c358bc0b84c458222573a16dc07b05b6366465295ad18890d9614682930f360d9469442db998a0d34130819116da0dacb1b8347040e58f463082932c1a356416d8b6c98c302d41a3807b0f421f4463095d0ac7b02d41a3807b058a0b1c0d4962f18c10986130818c813f027c652560b80f6027c62255f5867a0d8cb054afb8aca055c0c74261832209823ecc36506da356a130cafb2c6e3314b1e8b6d0e820ddc10386b3069a035413087d10f420d1c05a9639044a18bc390426186d649dc3ec818304c2151cafa563d998a1acc03d8b7316da385caac963b8f5e4a9caf85639868e3c546e3563780f631ca57dc191198a2becab58e14ac6b4f7c3d092772b563812ab5c6792b510b6e1a486fb06d6035410393df0f420b6c6aa4afb80f631dc03d8afb06d6035433c956a8ec71d8c044563398e62dcc5b693df2c631e8493b95591c2d55ae947956b111156a6ad493deac5f569c10f562d82ba0b0a7f5c1eb2315317605a8c5c96e70dac1b68b729fa73f4c0f58feaac570d9caff56298a0a12bab13c5190a1612baab5c5592ad558863d0836d24ee5562b0cc0b5205d58462b388b4ac0b179c39d55e3841609f412455cd8cd217b23bcc5570ef1571e0358270aaa705249a9538f86520ae41244e9baab21ecc44e939480f701ec0c6425da71e09c203dc07b04ba0d4c14195cd072a06d474d87132b8e0b2274dc1b506a63a6caa955cd836a0a0c1a983212aa5571e0b181f8a6134c241ca554f879a52bc0268246996316542cd866284bb01ec12e827f06a60dcc1ca81910e8232c2a7ad2c71d1b1b1c6aa4cb196da389470b47dd86a606fcaf6425d832209745fe430ba4ee553a12ecb6d04ba01ec3a083531cf20c2c662883f1aaa4dbc6f98dd52c0a381418695ab0aaa3a32185c07b04ba1d04b0c92dd00f50976658839317fa2db46628e1701aa0dacaac87af0f624a9c3c687dd00f60d4c73c8dd5016e39ac079830b03c6097296ec6a70de532c65b68cb106a64b741c6918d1aa94b761ca83711aa932c65fe8cb125ba384c3639541258d4b7617b8e1a996301ec1a986a70e964abc38f83950a460c84163811102c64b740678e1706ce55443d787b1254e1f740ba95c1061653d465855c1816e05ca96ed54125b956161a58e6aab071944a7d55618586539eab087ab1126539aab9c6c5258d5586088936986964a5203dd5a500f63652836c2d920d94486244869b2af5) (ReplayFast.packedGroup 6 0x385c6ca83472b9e1fec3fe8895254e543c27b8e8d29c93ee615293850a5a385c1a38d952b9e1ff49538dd72be11cee2a1873a9e8b245c3964e1b9b360bec70d4dd78d4a1bca69fc2a517173bfc0cc49178ca209ea216c1451ccd08161b4855b258e4d04067820504e10a965fe9385054a55d421680c903220a0405a83470e961d041b9807b1f72245c5928cff1a2a337c5708f44922f02d41a38b8b122e375c1788d3e9f730a043a5874106e63ee459295091a293ee682282cf04a6596c08c82b1055a415481e87131eee33e4829904d012616cc7dc805d03a21f1440593c307ce11f4827442d80f610b46884b8b9ab60bc470d49178f42225493b86fd122e0bc4598836f12a60814b2e491796de560c6ab442d832201ec05a842d0e961d045c5442d85021d2c3a0837328da596c15682b1085a40f482a8425084633e4006809301ce080448b8274acb70d1c0b8965b0f422dbc3e88e1a885b0ab4158903d20aa3ddc216565b868e05c481a87a70f4a058c3ea87e303f2596c37481a9056951b6a36966d1dbd51b6194821126a6030c0b0946caaeb0a949c2835117fa4b9e1b992e6a8df14d421a42a78c5e53fa152cc73054a0a9c0cc473b8c7a1a8c38d468786fa1cea33ec5430e421c7c31b863d28dd0a9e03d8d11054e33122c2c67d0d0e1612254c5e90b490a9e15293852aea1d04153836b16d90a9eaa08207054e12a43d7865116da422c2a38182aaeb385c10382a516e60a9c3d7955916d90a961528c72a8db012c0fc4eb38d4a1be2736c6a50e3512a610382a709510a9603d8d11054a331227dc73d0a590a9e05a92a7054e13eca8742a5a8da0644143966905492f1e00680e8854b081c05a834707060a943d392a70faa1ff410f8389055a2f1c7598e6d2ae90a9605a83472a1e05c427d82a49cdb081cb2e8e6d2cdb4d54025966b808207e2b34c35f1b2951b603d8d11032251b257dc37b15f551b666280b50682081cb3096692a1e13ec153946cacd35984953946d8ffa0e246ca42a5855a0a94a36821e9d673accb2ec3412cb959861af836d1b3558d614787a91e891f662a086bc8fa71f6464a836919950a9e1a392a70fa61e440b882a7043d4e169c28e14aa130de414096350f662274a7d86512a1158d6140836f0ab631d40c080cf2b5b04b4ad68edeac671d1439b556d8cf24a0a9c2cc732cc2111cb30956d2cc22ff49c29632ab5b0ca49a953859b2a4f7c3d588932b5a0df43a291ab2c6a33141409384ac6b58d45b6563397fa59849ef87a12c662db46628d9505020de43e88e16accf0bec1768d56a8930d2ca24566585324d4ab30c19120a23bfcb305663890e121414f56619b2a597e1768d54814f09b4053565d8f421e9c3cd87d52cb556b6ad69050acb70c4c151821eac6307cc37c476d8226045c3b6470b8fee224c38555ada556384aa60c17d17f952ae1b794bc82fb06440be8e14a7e3012c9d2c5c303952dc614d8699267105f65b8839302fa4fc41b893a516da4144a5596311c2d52ae3e887a129814e965b8965d02fa2dc41c9839127e20dc463b4df782c6106a63bcb6d09fe385a5b8cb711c29311682b81c522bd2dc60be8c4504fe31cc82881ab27be1e9c3ea87a124ee02d41a58b70988b4fc41b8839506320b8c9f84b71843e0c3ca5e8b6c8fa349dc44a85230652254a27fc20b257622643d7895284c70dbcaff417d832238549f884ff20a205f466283930fa1097e131830f04bd1f469b7834516da52ac702417da0a233145b9834516da4e9494a95c9056205f43d1928e8f9b053417344ff83224fc41b8807b1bee596c6898cc918ee2dc41a195ad040e03541b587d10faa311493b828d030613fc3e6565b998a58ccb2d965d8e8a384c17e9050acb70dc49c24df79c2a4fc41b8834f072a41446628df72c631d1418ac2fd1c250aae1a585370df61ebc3d992810e1e4a3c31782ab049a081418a53a596e61e843d5927711263e9c5b6817d81aa05f26fbcb7316da58c4057834b01aa4e9494a95c905624a3c444927702fb56acaac81831bee05f29d2c0d50f421eac9d29277112656ac0c1817d1f4e37de7048547025a4e5c6fb5631ac623a229d2c34b0a6e1e843d5852311260ca49d2870eacb3170c12556578cf21bcaad6c1ab2b59595635486990319594e0228164ac7716fc35f563985664a3aaf9d2bb0f5e569aae4c3430a6204640ba52bb869614dc95392812575254e1b78952a8070d9ca01558b869614dc3d0888925773a2495d870eaad73d843d053f1a7e22ff2a9cc13d053d53d6084829ea907014ca4153f1a7e23552a55d5ab0f5e51269539281252a0ac494753f180f60bbc68853cf8b7e1ae297fc37304fe0e52828c07b1a21412e35485a49bb70934124804b26b531660108013018930ce288845497d30e941cf84ac81e71a9c2a180f28d2b012c02482c28d231a542be869084430cec110418d8cbe52aa03dc07b0319105605a905685b74cd4039806b082903ce1aa82db0e45027e163804f058901ee04f8373231a03cc0c88b6d2ad61d046aa807b2ad620fcb1d95a681e7027c1b9918d013e55ac1aa80f306e6064414083950e962e2e70b8b6d16a3384c06b94f495c3560c3d047c39e221e82112c55b06de0602079c0f3013e0a4c1b982e281e7385c5a88393289201ec0c8809f06e655ac3e1871317d2))) (q (ReplayFast.packedGroup 6 0x9e0138e168e2f19d4245829e89ff0d5c3218ddb255d12366ed871c887f09fc1b9834f09fd009e5fe8b51004e066209dc27d06f23892084c27d06f24b0a082c48d0ced009e03d813b004e041418c83eb021235521f5c37f05c5053e04c860e821334441788e12820b04ec1528b51004e0d5c18c8105036e053c084807b1a220bb46ca414f84fa0fac1bf820b1dbe4d4c9618cb1029e563a082c2a502762d4401383570eae041415243eb86fe165c2ce86632c79042603d8cdf1a5255d46ac410584fa041430680fc820b080c04c80fd88f64782013c2a5027609f408492b3004e2d443ac80fd0c8609f4a9040fd854a04ec105827d06fe09c403d82a5027609f45a880270eb2082c0848247036e068c1f5897d03720dfc0b3958f01fa31dc35c810506fe09f4105888d258504260b3813b06fe0a9410581090dfe0cd495a802716a209f403d87591cf21f6431c8e4d087e09c40b3837f0dfe0cd499e847916e60134024830521d6480c38f923f093e1504504443f86fe09f41f592c30082198c119c5e703f904265a880270eaa04ec1bf8167054a09f41058d15087e042413895e300f609f44be816706fe1d5468a820b04661864060863b2b1e31dc2d292c30bce07ea084c2a5027609f41bf820b04e20a940db81b900f604ec13e8b51004e1d540b3837f1a2a10fc4be820b2b1e4b0c07e8c77111a1ae4082c109020a04ec152827d16a21d5438b81f502c91c5e100809908f646ec8999235247e4dfc875443f86fe09f496192bf07d606dc060941b2bc50fae1bf827d258632c41058edf01c603844cc802901fa2232013c13b06fe059c5a882a504fa082c21f86ff066a4ad44d992b3048e06dc4cc827100f6059c1bf820b0dfe0cd4013863f0c72190c95a827d01c2563c214847918ee043408485a50c064b0c5a48717121e49048dd9133246a4874aa7885307d6480a4ccc37f04fa082c76f829913324b0a4d9c37f041609f413889b302ce0dfc10586ff066a09f403d80cf25864b0414f8011267a39e432192af21aa1bb41008d1100f202bc07a878b254e57246c182ed1a8d1c5e38b8d9694130acc68249b382ce0dfc37f92b504160cd413e8edf05324b0c6bc89999962563a21fc2a502762d4403d8a0912fa10fc152813b041609f41bf82710eae0a9409d820b04fa091c95995210416059c1bf81a3036e563c63b8757037218ec67f85a4887f0a9409d8b51141204ec1bf8167054a09f403d87571a2a10fc4bec97d13660bb44cc4d159ea64ad221fc75702760a9413e843f2a4108ce1bf8167267a11e400881b71f2608ccaf1443f82760dfc152827d041610fc1384451821204140b2443f82760a94105827d01821d5c1bf81672b1e03f4961888d065a042408681051a2a10fc2288d978316148268ac13b06fe0a9413e92c301c61d5caf18cff0eae345497d86f70c1a07d423d901b21d646ec920921d277244ca68ac56502ca133c04c84f099ff180c37b488d86fe059c9da83350cc63cbc2f581851f6e3e0c4468ee898ef1c0c14e833494130dfc13e820b00f63b7c96180e10ca2282467f8247034606dc63b4a0992fa26cc504855706c6596c3954cff84fa082c76f80e301c20dfc9618d791962345467f4d79836e59aa68ac5970b3a198a67fc02919db0a6417140278b3e009c14f4ca5803e00440624c7782aa0b9a5a8c13b054a064463b807b194a2d446884953a4ee22544a94b5196a22cc41788b6e98ef09f41b9834f268231dc70a4ca5aa122db25b9d4e104e2004499e47d9abc61c7497b81b90ce61f6209dce17198a04ec5b98e9b02762db2645c33d07110ad638e867905691f4e1b795db11111c4631786790e2104ee3e981910eb2322a09bc13b000a04da645c7d3032201ec64587d3032201ec68a8191054a3294b3083571cf201ec6bc8ced19fe363619e96069af359841a194f3068659841ab8e791af132963e9819100f63634645cc8b198e0bec6524d8d80f6363468ace1b1a2936366c696611c39363603d8ced1b2e36649558ccb1112360c44a961b1b1a2d6e24193668fa7064403d8b5b0fa6322c64a82ed1949366e35292ae9ab74a5494781112ad91f4e5ad819100f61f4c6ad8d1505da366a3e9cb5b0fa6371c70ec33d29e5371e0c88d949af335e46e38e6a9997572495e8fa696b733145ad8191054a332c6ca807b1a22598419c83890ffa4a9c73595c91be609449578dd49b8f52b43d04ccb854a0644b308b5b06ae01ec73c890f1b2a344419c83890ffa4a9cae48dc696b706445ad8e1d1996366c1a58145216a1ff43ff92a70f1a4a54088816500f24a4ab2ec1b70126080ab2dd4491131560e1a183889993068c0fd4b5b832201ec664819100f62d6c6884cc99992322c652957586860d8c9c2c38928921ff25adce151b2a51245ad490f8a82243a236c41f08d934fe69f8e16a6831d2c1ca4fb9836e03041254d3f8cb6331227bc04101890a961528c72840b1b1c10242a5854a066469f84f7270a01ec7dc93410e7a599c688546d8aca4e5a9a0cd3f1f7202d41a3934107121ff4953817102221ffc3c687fb112a3554aba8165028e51b2abac07901f551b670b8f211c094d061ae83631ab5245e93b889518ea53ec0678916a0a702640b2504d812605927dcc2a51b293a361f885e522f113de15281991a7e3ee429682a51c26) (q (ReplayFast.packedGroup 6 0x14a441e41078d5a2fa4a92945b020e12ca64ec36306be0d7464e569986921c32b4bc34702ed5a560a684d2a64b049c3569325272537be2a6854f15d136e65958f21168d36ce6f78db909b236ca6f7c4df09ca37baa47c11d291d5a4e7fb81df23115a467f981e323092dae2a6854f0a922daaadbc0d52b6d5a3e422856aad1b005c00680c28d772d646f8854f06de1aea8a4d1490ad54a562279294ad1707b40ef91b0ad130cf488756878a2e14242585685868e05d2b41c3550e453bce779856aad031534a72567f86420c5c162567d8a9a0d8c887566f834659bab3dc3631e312f8e294852717c559e6b0f8aceacef0ca4139412180220a54090960ca6fb03140df937d0d2950ee243943aaceb121c0ad55a1852e56828a6c52b229959cea6d823708ad59c619e8176acdf0694124566d867e573ab35c5c90c9959a6a6d8456accf18bc043548f8916523a25bc4b7026959960a69486acc30fdc076565f9fee078c8c4563d8b7e170c16256398b824fca6c8c6c70da236429c7cd7f016e2a7a976c36327712d7e976870c96b32d7c27084e716b12d7e5af84d916cd38461a9938e9be3384427084e71be1384670884d91c0158ae1aa951d0e45586e2a18452abcf0a5419682972bcd581e0d181feac07068c0fc417f8a9e05fa02ac1bb00a935ae6b584eb1b2157ce149837d05c150ee14a943a89ab172426a548f852a523a49bc587126d57c61b08388abb71ad41624a69994239ac53455a18d424ce2ac5cf9f095e0b04256557d85920b1c1a981c8aa9b0d4caa6557989121342ab6d2a702ed54b62e383c4a52b171ca964b4396864a5457282f515a955660918054aa9f01bc022809aa2932b440c04fdb808a31aa7e9cfdb03de07947e94fdb9fb607740f48fd29fb745240f18fdaa31706140b24ff99ff2462c0f78fe29ff3078c0f28ff8a2e745cc6c884e71b01552614a811d021d55060a384ceaa7b01c4a4354f3a56a55f419a4aa995522adc2758aa2a983164c2c386b6972f068c0d38b96a95b01c40358164a87b19e49dcc33f287a1fb29bfc1b503f12e5e2d0858f172d4af62b58ad1030549f693e8d8709ca35c294ac2ff05e62cd25a1cad716860bdc59552938bbe0f8293ec4eb09ce35a28b9c4e109b2361a86ec3652b4142f63018200a12f4edca01401980320034095504b8d32412a736cfc7255231823b5c5411cd90a9e28682a70ed541462a091950e3d28261a592a725023a24aa480af14113a6e1478d129cf305241734e1d867e49f270dc5cd0d71365e37490bc9b072c946cb85a4978f17240e644c7a1620b5c8424027804e360c0cc426580e209940ad42b580824cf20bec00f178d009e013817d056a0ddc2634e19801e00340734d29803e0064072402782fa0ad469482392af2009c0ed8377298253fc6e3c5050e6d34a66c18d29033136660ee83049b2f2a8401180e49b0714b415a4d79853e0cd2694c17d004e076ca60819104fe337c075954108f234a4182471d8c7e1a8c38e4d2983ba4212622c41708f5053e0fd814f03f11f8e15782ad21b905e61a1853102f11f562a084ac8fa3171435f47a5827e5992385c6ad29610ad670b807b056a344218ac3631b190ad601382b505f23652189c34304090ad60be831519be37541a18e6b0f4249dc189820b06e609fc4a982b4862733141b68312862b34a4a604313aab20ad60c88b6c85470784808422386da55620bec07b02fa344210fc3790fa105f60be8d29070e0a2c03d802718e606ac05a8c4482fb41440be8315004d08661a08219055e0a8c385417d9a52009c6ca8c73035605f463980b500f634441a18351121e37ccaf881190f4e1e943ea87e30446087c3178313056935661a883712681355e1a8890e9a8f096c8c94d2983b6009a68ac33f0e1d344e10383410f2134163d78791051a0b8a67fc33d2535337e1ab8e78911b06dc4464cc7ac0652f264ac3570d2e1c7a63bc35706692f761ee8bab8a2e0a6a5b9d4490f5d2dbeb1c9294853714fc22d829b08b12d461238621061717243224027804e0c2c0cc4b31817e093a592c02100360392185c07b1a220c2c77f965e8da702a4214448d803e0064074430b804e3652155c8390da50a960f986f485370ed423d4027804e0a9403d834f0556082c13f829b0e8239e41858bab17ba0d0c29a80b71cd61e9c40f84350c5e1232185c37713310a6e1528027055606445fe829b069e09fc03d830b1a262c94af98cde86170a6c1a7827f10a60c2a4bed62b1cd50c2e4be958b24ee0c2c1788d5486172dbcad38d5685370ddc13f820b069e3b7c08482e705c605240b081a70536039c99a820100464acc2de818c8557009c1bb82a5069e01ec15587411cf206444cc8bab17ba0d0c29a80b702ee0c2c3d04999869e0a0c1ca42ab97fa009c1528999069e0a0c429807b0556344c4bece1905e23562155c07b1a2206441a7828310a60aac66382f119290aae1a5834f12fa3a2494a80af05564aac444927705e22cc41b594bc85572dbc155953c92fb1e843d5927712f92826317824a936719cc35c499980f6344401382a5032238541a1834f0506214ca2487af13323a2494a82b122e60d3c1bb8701050602bc7b9885300f6091c19a81b905361ae4aa0909693331eac4bec893255654f2155c36b05552236060824690a70ddc3ecc7450729) (ReplayFast.packedGroup 6 0x45d2424ce2f09562122045cd530bde080404596f30dfe16a42d58e7d1f4a08dc22789368117076c6a985ef040215f44088e2f12660fcc02f83cf2de6174409b90412dc6216442f866b05d2075404580d90bda39fc74f807128e124ce499802d1cd208dc7a88f2910e2216498893771e5524ce4999175047216ac7a88f289c5f076c7178eaf0dd600bc4cf89329c5f1bac1f9805f03b638bc1f9802f27963b1a717c08905d2217c2ff484987e6017c1e796f30ba2173c02985ef1aa6076c38186ff079a536c35b86bf08321b5c15081b5058211142218849126602248bc877f04a611049de828692673c8c2d49174909300b40178e62902315f46a98e371aa6076c1f793cb1cad15f6b7985d11aa617bc10081db064e1c04196857d1c6e390c2f582e31cae394437082d7133e3584727888710b219ac32d81d28afb15f46a985ef0402267c79180bd00ba0fec930457d83b6354c2f7820110925bcc2f585cf0b52174440886e10afa17dc42f83fb05d21f6c73494d11e3520462d496f30ba23cac7d8805d07f61bac9cf893310be096c1748e9f0fb6204473f48498b52076cb7985d11e2e15f47bf4811846e02849bc457d8dc221849e343df87f64d92180c02d0b5254d20e6c431075d04de40881f31aa6076c3828703034621242be8e2f1e3e3b7402e82d70bc64f1c3e387c926da0ba49c68f5f006602241f396ef07420c0415083df039a06e409b85a4839b33e40e68f990b0e215c25c937487bf00340278ebd07be0f82180d3c70f8e110416b86ff0e02225c18086d7070e1d4c7ce538d83b607cc78f93c70f920ba43e3936d05ae5bcc09b8f77219b0a8473dc6e3112d04de0f98f1f00ba076c380823704fa39dc01687db01060f9c0788e992b9a03ac039817b163e12e409b4e2f902221242be81db133e39ec79185a907f638ba73dc99f0dc217542be81db00ba4f1c3e4866b05d221644438897054239ec7d58f629cf7267c0ed8f77046e39ec1fd87da9c5f175437085f71c5e01748204e2f90be0ba442c87971da20b642609390933f1c1437f899e934f1c143808b208afb07cc6a98e4b1c6e38bc0ed938d0cd621643e3883905ae1b842ec85f70afa4eea4cfc2392ba1212640881f31aa6076c4248e571e5601744d385d11f363b94a2187c90cd60ba442c83fb133d3eae1fc90cc934f01741d087050e06068cb7985a50b4e17344d38fab1dca3ecc37381d69f57269c7af857f1f31269e1fd83f71ebd212640881f31aa6076c4d396f31eba3eac72b8ee51e56536442494431ee953663e482e9011200cc7b449a79aa63eac40881f303b617444d38f1f1c6e3b4478b83f329b20fcc3ed80891cd200bc11b8eaf1ea23ca4a1c94d7a9ae21624d3c5d11aa63eac40881f303b63e6c72b8ee51efe0fcca2187c90cd60ba442c899f8fb60224a1c8e7f005e3ecc11b8f511d8d221e2d485f69023354c2898519040220442f484d7133e395c7958ee5110e3dfa4cfc327065a0b8479b89a71da20b644cf49a79daa0b5c4cfc4c51aa120460d18d530402170c38287032de620442d24995934e2654362899e90230e84196832705c2076c7ae96fb0c1a144c28c83a109ae20447688f171e5612f416c899490230e847ae85130a32135c4088ee527963b62408c3a10e020b544d38995133e1b1472b8f7f1ed200cc40856fb8a2614641d084d7065a0c9c17087011316270c4e4942f8da23cac16a8ee49ebb3d7471f83f11ead3d761f483f71c85354e0b096fb285e07d40ed8f5d0a26146426b96f1065a0c9c17083e72dfa0fbca6d8f171db23dfc37582d509820f846a98eb909561bd27aec161285e0f9c28985191eb95c061fa8f5aadff1b847db56fd87de0fd47ab56fb83e207d479f542f83ea07c4a178f3eadeb058476e542fa85e07c4b7a56f982be3ae2b7bcf1b00d23dc2b7acf0f0cd6510c0b08ed4a85f07c40fa81db10b250bc79f56f38e0a1c0c0d1839f0b9e1692b78c5d70bb23c5ab77cf751ebe0fb472556ed8b5a16ac7b356eba9b611c4a5756e9a5162b0ab73c5cb2d495b965638631155d5b8e2ec85fa9267176449956e186c2153c88755818e025602b6fc54f0a524af2b6ec34f257553c61aa853d29e15b6e3fe9089a54e4a04844928eac670ddcb1953138b764c4a0d9c03b0b7206cab6cc353252e55a433356d7a0360fc490e5613ac26078c0ee8fe0adab108c22c4915922624541768910ada707748c956d1a166119c91d56cf832603aab66c1f32d915b2e11b8f9ead9308dcab356c78ad211e2b62c40f28155b0e90183e9243917762ee9288ad8304441b1833f2b455afeacf925aaa0b0d8c2a995052cd95af689482d523455aee9539368ad7313946c256b78a7212b2b5ac1dd1fd15ace7f983e91fe95ac628b850909595abe2ae93e0ad5b143c2bc56abad1a556a779c54d1de55aa629f84aca6274c4c1d95309869e4c22b53d5c510894e8629d93a10af15a9629c9282a2e354ac322870522e14ede9b493b703015a8e14994b0ad431a9cb414d578e96355ab4fc5e926e95a763008410a93b18dca4e569b8c7a1abc39155c186de5142445c0dd111556fe1a18174aaaf14d4ae0490b80be242a724c1ed1c9148e601892388e3b0d5c38e552586ce555aa30c11f2b7d516e1099460820b0a74082432f865e021c317831d04992fa60188304907b)))) (q (q (ReplayFast.packedGroup 6 0x21445f54ba597ae2f3c3478ba495170b8c0f1930c93e33c4c4ebc0692081265678f8327065a0b8c0f182d71771205e66b8e4e902707bc72746c39f2e267c79f467b87261d5a083ccf90b8619ec36181071a42146428584ad0a260f3c2668f3315163d2a083c513079e146426685c301161c14381850b034618042d28aa1004600549d281071e6612f44f0849b09323ad4a6e8f4a8d873d3c33dc9950b860e64045850b0dfe14644cf89d7262a18442e888131a4212b46a9861d102e1b0c7b48fb31e5612647d1819d1bf237ec33d8806902f16cc2d88f668d87187428983cf0a3213342e88701073212f49bb8e0b1c1e27c440b86c3106d354e28c850b095a144c1e784cd1f4a3d8c54580bc9a77078c9e34d2181161c0c37f94dd2c4e1ada409c2eb01163d947d08fb1006616cc9bb881310164e649278faf29ba3b0a4ebc5f1133e33e42e1808b0e0a1c0c0d186010b4a00540e48237079e144c28c89d7099a27d425e8f69017a10c473f4cf9932a33e42f8847699f3022c03c82eb05a22f4a4e4c65b1b7d265604589c9132a335e4cf8e3a932b335c4ca8e4e99af022c4e4c045081e026c02b808b05d6185c36b847708f617c42b494471e9d26561e785130a16146471f85b3132a394c4e484ad099a395c545c4990db612f46f649c99cae394c71f85c3079e0bac38287030a26142c28c81a3095a133424c84bd1b5e27844e1c6010b49265671f85c305d6022c38186ff29ba38b4b1386b70dae395c25e8fa890931c1437f86448be3022c28e850b133e5b2422d42eb85d617c41f3884929b63d7249bc08b0a3a142c22a846108a5212649b88490116013c09393a49317262c7b8493790920f9c04589370c2d262e1f88e46926f0bac2f8808b10d2520c7ae48698a161464786484990920bac2f88e4b07e23dd2424c2eb0be20fec1f78e4285d717c41f382eb1092193440886cc90933cec175c5f105d621247ba89371e6d2126424806d0be23b6478b806b1d26022c2898327065a063c0f282d505c2179652180d715a90bae1f7884900d601b402b85f110d224dc78f8edd05d6094c2f282d503b21f1c9b68163289e3af2175cedd1e3e3a641938513031e0cb428c82eb1f36135c26282d72a7e2a2a49bc84900d60f9c0458331064e170c437827b08f624ce0cb828890d3212403588691e7e179c7a384671d1d21a6424801d0e0a1c0c0d196f30b4a170c1f48f5e9093022c02283e7013519367ad83e91ee117c61f3808b0c9a553c2f848118116147428587872d961162326c3fb0afa19347af8f9b1e3e022c866948290133e2c3c38f3a8be70b5c5dd45f18c9a15f41f3808b1c9638fca4194db101217cc2d585f11ca61ab460148098c9a38fc71b8e570116520c15083e70afa392c723880910d2110437081e505ae0c0a404d6f30bd63944366842b01163e7c10b8809273a393a326c3f5011615f41fb8e4b07ce553a2bec1a30b8604da254c6e525dd0ebe3728f6686031eac0b941d3a5965b8a045cd530116074c18082011e3e0ebc36b8f9b0c9a014c408857d09523af2408c1db1f364f1c3e482e90a3a142c11c8283046e39dc016881129b61b3422c87010dea1bdc2bb825090230f9c9b2464d9ebe00cc0ed8f9b278e1f24174805d07ee02222becf510de912a642a88971f320a8467c43af81160c0478f81d303b60c9c19682e31f360b5c9e387c70882076c38186ff0e02357436e8f9d1f321d4c9e98e1a8603074c2898327065a14640d181f30b8604dc18086030c0a0b8c1d784cd063e0c9c38084a9072a15f43268d3b1a6a1b147db464d8e020bd46ba8d911f6d15f63808d391b8636dc3688fb689531bfc1f9c7010ea2065c3a943df99ae348467482f11ae10ebe0d185c3026e0fc479b43018346170c09b81f303a6354c38287032de616941808f5700663d740ed8f171efe4f1c3e482e926c90c0628983270e020cb428c830107da0b8c7a783af0c1a27244c586d1099a270a1d7c701075e0f7c3718a2087bf144c28c86d10d8e13344fc43af865a0c9c17185130e021464266899486033da478981db278e1f2440b937683a7022c6a98e4b03e638ea09bc7050e060e84254408b826e354c0ed8327065a022c1808e371c7e17642d683af0002018c71482e31cae1b8416b85f71aa6395c2d685d903b61c0c37f885b10b2202c335887903a6094c92884b90daa19bc1fa91471ca60ec471685cd1091031e0258237018d0ebe6a981db0202216433593311cad0c060458d530bde08040ed86eb06020ebc01985ad22e90ebe1f98f131ed24f1c99083ae86031bac0458d530bde08040ed83011e263da49e3866b10b20fec1d7c5d9273e267c7b143018dd6076c2d683f906020f7c1d7880b10b65b8c79543af83b61bac18083f90b5a15f4174885f2dc60eba2bec1db0dd60c042be83ae87bf0fe42d685d50bf6216c42c880b0cd64f1c1d7cfa31e510c061fc85ad0066076c38287030dfe17341ef85d50bf6216c42c885f101619ac17493c3075e4f1c248842b0d7e06ec0da864d1e460c040448e6900b2031c74543df8b9a0fe42d687050e06068c1ef83a10b4a17442fd885f05d22042424c49105821afa1efc3f90b5a00cc78b96e310be0ba41ef48119e5615f602e8faa81171bac6a985ef040215f4408884903b6022c49985a90b56267c7d24933805a) (q (ReplayFast.packedGroup 6 0x1c0460186f90eae0e1c18387eb08820ba442e87db28724e7c3c048078dea13345f68bf709b22ffa370c08b0072520c18f832d29611b0e2898519099a38dc72b8e4305ae12f469a4691a95e204479d45f983ca3c3a2f9c401284117c67bd84bd1f6115ee79b84bd1e9d12a633793ab266e1a4a1d7c6e308410eae434861683a7022c01c84012a9d0716b7f8f9c820f26547cd40c782c2043a01cc10703a6031c01c81c51eea0ebc72541c58116170c2be8e43081e501c2548f7a8073031c0e98107038a3dd4083808b064e0cb41d580390c023dfc78b82e30dc6078c2f94039820e170c01c87050e06068c2d2857b1e6e170c0838f57011617c4587891b086239c22bdc10703c63c5a1d5c2eb01160736193832d1efe2a2c78b41c5818e15f469081c5018e15f47af81d3007200cc2d9857d05d6022c78f805d26ca15fc3be8f9910161734a6e81cd249e2c3c81c41c58afa3cfc063c107018e07147ab89a71ec9071606381d3038a0eac01c810705d6390c78b96f10af61bac44291472df23b622bdc1e51e2d0eae3828701075e2c8472841c583a6071401c85a9020e0bac78b805d20823dfa0e2c0c7134e07bc1d082eb01161c1438181a3038a1734a6e85a51d861744a1541c59f5e3e8c3759462818f074c01c85a90bde0bac2e9857b018e3ccc71d90cf00660eac2fc880b10be0ba4718880526ca1b0c7a540c783a615ec2e98039038a0eac4058691007216a417581ef0bf2216442f866b05d2031c7b48d3b1e25031e2d482eb039a0bac019887d085607bc40293651f5601643618e7d018e3a72361c08b29ba3aba348c1d30072174c2bd81c50756187404585a90dfe07bc60286790a32142c256892310a10eae2e985a905d6216c0f785f8838b00e42d482eb038a216c37585f4838b38fc01c85a905d6022c2858519101621cc0e68e27046e2c3c0e285cd0542394c37584990d2212b41d5457b807216a408382eb0116142c28c83af1eae3cdc375935110b6202c43981cd100a39c475c823729ba0714ac58f7d0542126434883ab875618c463144a9808a1944175808b0662144c1938c6b01363c5c749827b00da096c535818f01ae2c2a1d7c08b061500e608380391ef2267c79b40398afa1b0c38287011642022c01c899f1ec63e842e9830b1c9e00cc1d78f6305d6022c2548fa529ba33e476086d7228d12a69cc92cb09510ebe4cf808b0616204a01cc03901163c3c0f3881706171014aa740399e6600e42d682eb1e8e174c2fd86df1e9d00e6175808b10b6202c7a184611cde00e443e842b0af5074e49b830b020e3dc42be8f870dc23e3c37283af1eb616b417588491e7608dc73a8f1b03a60732370c1071ee215f47c383a11eb6022c382870303461734a6e85a51d7617447c88f1b03ca1b848a343af9eb6041c7b8857d1f0e16b449b82eb01160c7c19688071cea24747c581cd1016216c1d78f8f29ba470cb278f1b26e2391a1d7c67910920eba48ec7050dfe59aa403c93701910ebe7c78f5b0a161bfc28c84ad09322f6c5c3863117dd041e08388071f0e0ebc424c1e51e35201e08389370b86212448e8107079e0bac0458f8b1f225bdc4038e752ace08dc79d48078b66073440393112755249638285e70e02198a48ec1071eb50ebe08383af1eb5242e49289c318050ebe48585c3075e044408382eb01162474b1387030dfe1adc35f86d705423e4424d8420923b04442858519096a3e3c24f8bea92170ebc08382eb121617347c385d71f1e127c9c3490b820e3e1c485810705d6022c4eb8b0f1239275e0838f3a923b16cc2eb85f910b6202c0e68e749217041c49b830b8e0a1bfc1858f8a8b6f0e4c3a943af8116142c28c83af29ba12b42db478181163e942308e7c8b6f0ebc083808b29ba3e3c24c8bea839b00e40e6457b8e0a1bfc18543af820e0f3c175808b063e1bfc19681a32c4e0ebc2e685c306ca3b142088ba4875f0f3c38287030a2614642668ec7097a1b8c48e8bd117ee5a742d2410785d6022c2db857b0bae041ca6e8cf90dae0ebc2d691471d8e275c75743af8b6e0bac1d78ed71a663c4a1d7c1070116537417585b71d6e058471f805f269a1dec9888be6820f15ec2eb85b7020e0f3c17596ed12160ebc7b385fb10b24c443c08ed7179e127475b815f1c7e2f9e9bb8f68979f3d9c28c850b095a0bac045831f065a2f3c20b815f19ae3ada485c57b0b6e242c2eb82eb17ce126424d8e531d8a1bac0af92ef29ae3b825f3c5190a1612b42db808b17d515ee2db8107079e0bac04585130a1614647af857b095a3e6424c8bcf082e354c0af84cf1dba12fc5f34d539f320c7c1968ebd19af0b1c1588ba68af7041c7af85b7079e0bac04594dd19f2589c75e849b179e15ec20b45b7820e16dc66b8e4b1a43078c78f4cf98b9a348266bc5b717af07bc48fc1e51c6d16de08382eb011616dc2e694dd1a4215ec5eb891f03ca3aba5ebc08b05d6041c2db94dd0b9a34842bd81e51e25247e04582eb020e16dca6e85cd1a4215ec2eb86d70b5a5174402457b8dae3d7c75e849b02c23b7425f8fd90af63ea2210c4bd08420e5a2dbc10705d6247c7af8f992dea1ba42db84bf1f52058c75e491f923e079479449f183ca3b4248fd6ed05d6247c24c89f11ed1247e0838513079e146426686e50a1612b437a8ded03ca12f47954851923e) (ReplayFast.packedGroup 6 0x104c0fb8575003a005499d80ee88cf11cc4e283a1073e104c2338163123d119e2b982590a7a166c2c688af0c920d5c38f801507420e7c20985950132184436b94f126b60c142d182590ae614f42bc88b1114616542cd8663119e07748da84672109168e2d1859b0b1a167c48548cf8b2a163430886d70b46166c2cf88cf03ba242a467c3a1235d22be1d0839f082615cc29e8579116215a4239858d0b3e3e5497b871b06ae0d5404c828b0d7a1b5c8f89193213647540319446914714f42af873f0af1204613f92de8ae7127c50a4259873e0e8448e84110ae615dc20b847108e6166c2c6801d004613dc46786ff106a059c18e953701de4bdc3248e5504b2085c04c88a311aa54ec0b3839f016e204474888af1d09233e1cf83a1123a10442388417004613dc24f89db119e02dc2bb8e811d0620d248ec4731389238e35f86f8902723dc06a89609023035c471457d8aba133a251c373263511ce2be84a3123a0e7c1f384731246472a2bec3e70b2a16341d083e907ea128c40888128947128c2be49238b2a1634a05491f873e0e94a20491d87420e7c8f983ef23f1246e2ae85789163007401193d6910b177ca4c42ab85561f1a43ec3f107f60fdc8fa48738ac61482437c3e907de400a434c6a50fa9214601f93128fab0e7c1d287d48f03158c3c0447387ce11cc23d839f07423d74239885107d20fc471e883490cb0fd4806485188e60e7c1d08f5d10a2390441a485188e60e7c1d08f5d294e20d61d183a5106921262a783672291193629d951e8947128c1d0839f0c9a2124458857707d23e02326c4a307420e7c326857707d23e0a424c3a107460e7c1d285752d8620d62b9856f0a41205e94594a2902311cc1d0839f23e60fd490b81f7239d11ce23983a1073e2042409c613242d2046800880987d2402a239c3f708e51c261a7828310a517460cf81a10f2115f61f3847a892b12543f8449f8ba2129c4f2857d093e1c223c0c3a1074a133224fc53724ba20243c085d1073e21149539281093e4da4744928f2a96044405786790c5e59444f248098ba21e0c42292a725023a24218954a8f0714dc92e47818a6e1e042b585470f051e062e8839f108a127c3c0478387420e942b58549099a273a2e8c4a30a6e0e7c3c185d1108a497438447838f0627923edc3a1073e183404c84168f0714dc3c1854b0ad62114953928126d21274947478389461c223c0c5d11399128e3c085770ae6128a3c0c39f24063d6c7ac85748eff026430847098b3616542c6859f140115d62b8857511691b864fa869389b22792348c9e109c227a22e8d2a7250252249b445ab8aca550224fd2a725024da424f928e8afb0e7c1d285390afa539c257457d873e0e94b5b456d8c5e12a605787de894f126424d95b289470e7c7b58f6d0ade22d2239c3a1073e0fc48f94421881e185a13bc6210c4a09da041c0f101050eae241962927c10e5e35996a285d709fcb6e41d3895e51f425841c583d6475a08dc40d0b8221ba045c55f08f500e622185c5078a129c251871322e215b423940058072071400284910d2100160e282eb000a3e1c2be808a800b071401c96f305d600147c685eb01173dc4b7b83971f2100160e28f3b038a022c1d594dd1d76074c01c948305423e7c10b82eb2d961e1c73a8f8b006a16a49a8885b10be21943c982e9273a046c05b800501fe021476d81611c8d0eae0e281d300725bcc045948305420bac7c785ab07563e342109351101110860e280390116520c15081d31f1e16ac42d88730d2619bc7c843ab8bd63dc4b7b84a91f21074e0e286e31f21071604580392906173c38186ff0dc253743bf81d30dae1adc21086e707560712210c0390812074c36b877f0dce07120e9c0390f020ff43c0842103a61dfc045803929061b8433c96f30ba20bac28986ff0e0214643c184cd17ae0a845f587db10222fcc5fc852b0e11204626c880780f6293a3edcbfb09b23002384c54d0ad64bb4422830725021104384885d273d1e0e18f86ff0e020cb435683b517ae2ffc6048c0717c615342b58f3110891e0621081d30efe1b84045803929060baca6d86ad17aa1b9cafe442183a6022c01c948300a60bac28983270a160cb428c840b1fb6553c04d94db1d7e01b45ea93e105c227c40c78db71a7204cc56c41d38efe022c01c948300a60bac289850b0a32108420581d30136536c75f806d27c21b9c6db8f83097e3ba2210c08b0072520c15082eb08421e0c2be87808f07390c7ba840903991086045803929060a8421094db08121e0678f8e4b112e3e6a210c08b0072520c37094dd05420bac24886ad0f02102475e84211f351e063bf808b05d62f54373961c8eff022c01c94830dc2537417596eb0d5a1dfc366840b08120ff43c084910ad20a843c187db1c5a390c2108e568fb707bc60147839d7a392c01784f5106a1e0c9b28f1e8f03022c175803929061b84a6e96eb0d5a1dfc36684090aee07123bfc4710aee0eac0e28dba8dcf1bfc38087508dc300e4b7985d10116520c1508f9f05d60cc418f86e129b652bc2058409088a110c12686e71f32392c73b86e9005a3c7c0f1936522f21dfc1298441277a0a22373c08b00721b84a6d83fd0812102cb758781123e394c37385130a32201a3c0c2eb00725bcc37096eb29b6102404581ef0dd61744a4182a10dfe))) (q (ReplayFast.packedGroup 6 0x65c3a84903800a0c7c19682c50dda07e430b48e98a32144c26888e891fb001477882af1e9523be0838043000a1c0c18f86ff065a05840b182c311de22d447bc6ed279d23be28c851309a20014196831f058623a6193832d05c23b547a782d90982337245ac005116a3c141588eaa916b0abc98c48af8b7a191a43dc0051de239bc10e8f4290b7371467d8ccb1b69215616c8f2a9027180ca00416f800a3c1c1568ec6820f3cfc002816f1c9607fc083416f800a3bf4021831f065a0e4c0b1816105863af401d82ad102639dc0b78edd000a3bf419386ff0e020cb41708f1f03ba0b546738ce519aa0d8c9dc86e90011204e0028efd055a3b7419386ff0e020cb405782e11e3e0b546738ce519aa3a24954966c8cf715dc33d47cf80be0fc4a2346f1912a4e52370c3fb1c8d1a4e285851928491a460028331063e091c9ed877e8bf732fc32d8e0e8bcb272465644a78e02196c5ec4043894e3edc2f286f11f3a001478580431cb607a479781ff1a761b843e283f925ca3db497994cd1d9117962538f9d0bca010c72d83fb1b75129e2f280051e16010c72d8fb7094e3ed415788971e5d129e7db80431cb6001478581e9006216fc25381371f06315479744a79f6e010c72d84a70bca00147858f2f05ae225c4c482ad07ee3b24a668f6c8bcb1b8c7db44a7864e0cb417140439ea600147858f930bf61a4c797804303ee3e742ec86eb07ea3db449a8fad10aa221a021cf2f0d26144c193832d008601ac0368ea31dd20b840c782d50bc9010e3498f93000a3c2c18f86ff065a556c04d8e8328e600ac0218f6d1d920b0c2dd87cf055a1efc5d78a41016e4b3c25383b28bf7001478586911e5e17ec7ce81f7102517ee0028f0b0b5e176437585fb10ab216c42c92e50cd64bcca218ec902be3ba2409cfb70dc30c9c19682e326191a4e0028f0b0d23077479745abab3e05da2d1d0b524f2088a2b9c015049a0924050887a893f00541bc820b05264a74ada816b065e1a54014953d04e10e961bb962e87430ca418d82c2873f005453d80ee804740dc7dd905d20be21548244015802a28142d586930ae60e841d2802311fa138427388ef11d2158c26788af02ba168a011c015140a16ac34986e10d22153c4dd852b093e008c088951124b5008e00a8a050b561a4c409839f0b46008a370c015140a153c2d589bb07420e942b184cf025a496493b88430dc215aa434d39524e646a22d5c015140a14ac2d546e1802a14ac50245ab802a28144dd8573134615ac421927711ee26ec00a8a050b5615cc4d1856b10862254b4092770dc221a492c84c10dc627e2434c6e10b5615cc47e86c511dd1b8637087fb13762b642d546e1802a28144dd849f074216ac44a968124ee21a492c812d09a61b8426089fc90d321a42b989bb002a281493b88f690d300545028573093e240c370c8690dc11f5623187f08b5726ec2b9890906c2005450289a3170d15ce4e78b0b02ce26ec24f8a150ae616ac37f85410faa22d4359856505f625e22b9c49f0ae616ae2d589fc942b127c2708a150ae726ec58585690ae6127c5108363067a168c512c1112d7d2886512886914412e1e4dd8b21867a14ac8874b0b832628142d586e095b30d8c6454a8b8526148a41ac75919bd15ce50288130ae6033441a86930a821d6a535c55f0e6523de1d084d3025a496447b49bb902626ea4b0c37d0e71231e1b89486902706442b988c7143a25840cb8a0511ee204c295854f06d6060c93b884314d5267e1bb899e94d7065c50288f70a9e15aa527d09b1a8e47aa50ec37304fe4b0a4fac54d0ad5192629496988b3f0e4c101458da6be07747f5439f8b1a167c1cf86488d231a4427384d913f1231e0cb8a050322231a4f8c52b0ad527b64a992f093d30ddc39a49e5816e413a4f0d6d124391de61b6865b01b21de24edc0051dea1264782477f86621dfa4ebd6930609273e00a8a04939b0d8c3958945a4d259b2463c8c711ee25144e3c0d72299270e3a08cde937f55b4422477f800a09222cdc111015e05ca2cac35529dd15ce2cd85950cc615cc4df877f002a270a4e2d5111f8d270e0cc84790a8620d24dfc49f142a005450289bf19621d0466f89452a2a231a4dfc01508f21dfa4d1c54d0a9e242248ec00506620c7c13f82488eff00545028cb10d261dfc48e499f86a21d041ca477f87420e7c3bf499584fe128a3bfc77f0825204e40988c68eff16542c683a1073e1dfc208493786c2322a3c0c52b126d1a4e3c0849f13ea28544348692926f0cf4b70492786ba444a491c81f108d247e1af8388906b059c41a490b870646aa46ac0d92299233e3d792a72a2d22c606c846c915f127c48148358e0258422d5c3a1074a16aa326c2930c991f6e1a694c88c9b1a9c1aa82c68c9312cc35c85a3873e0e942a084ae8aeb0dc41704473836a0b22233c46d25d21e821d5c0d506d63bea1d1c37d2319008e4df802313da139c50e84d913fa0e84b4a89a308e6271c3ed82f3124d008e1cf8023143a096635693e680470e841cf84e113fa049c1d5814d05ea268a00ec1f503950056463802304b224742078573004624742388577003a00541d192c91cb10e8e37f8834802b1bfc00a933b1069008e1d185730a7a0e7c23384550046005432686430185119e2ca85730dfe09642c683a1073e119c3a4860f0c22) (q (ReplayFast.packedGroup 6 0x189c3d78d41254e14ec390817702ea15e435f80af022211c41218dd888d3430425f90d884270d8419e926a82db084ca4e40f5883e1e3440f877301ea10cc2348079074e05b245bd4ab15a249720a8c48b02a2134245acc351666035405a80f72351225e2a795b691170cfcabf48798c5e2eda42bd2a72502356a415c1112d7520361da8d368cc714f42ae85790ed61a94b52932327c2014445b45ada54e4a049b492a10e19142644591a88487536c22d40318062077c02e8f41280908c6118824306690c76a51866f0f6e21e436a422d85b20b548c8422ba23e0b5c881411b845a046c2f381f70042068c0d380130b1e1674b6285090b5a2494331880d0456572c1c7828b06ae23cc461855908ae035c18e89d91c3a26aa18ed0ab213a10c4818422b863a08ac061480d834a069c01083350a1a147c01b845309ee39cc4ea4665804e22fa116c11b0bce07dc2de96c5045a20aa284c26905120ddc332422d83ee179c3109457263e179c31086630bce16f4b6286210c8a046c457823f261e08f4116932d03ee515c40687010e8a1cbc19a92b505120c0c135829d0cea215c28480ad1095215e3808521084a212e04a8091005120ae31085e70cc64efc1c0892528ae16f4425882b10aa1a5c39b818d0a2a4ad242acdc70e3d212e3228647047e1cdc2828c32905708f41a8828a8b5b07dc035826b277e0a14144834f2689079e2d6805d03ce3eac8b496e290270b247cf96508e3b0d5c64a871d25ee18e4181480d8bce4e2a3dcc073163d1df631085eb0605020e338884f0d7d016602c802d01051b8619f95f08d874da477b8e888d270cb437f831f000a0b0c35f46918aba0f2a33ec84b098a203200ac0152a9919ee00a962a8c3f005460945f9802a53ca2f8c01520a1177600a904a82ab00540aa45b7802a187a2d7c0150cf9063600a818c8b4b0054b2a457f802a563a2bdc0152b01142e00a9576894f0054a324441802a56521f9c01514f50f8e00a882a86670054a8e4327802a4cca185c01523290c0e00a85a48053005401441d7873217720e6c7770b2210a20b7c5630e65041e0f8830a803b011400e40ed80924d5202fc047078d010e14087568073017c2f78043000a0cc4199831f065a041c07681ff02de1b840e683fb1c66394c1fa8e3f0b96533401c94cb058638b47278e27049e0ab410e8b7e839b0014196831f0cf20b142f781ff07f60f8c719416f80be17bc00280ed03fe2f4c083c00503d6079477640ed80be03b40838327065a058417080050bde07ec2fc85ef000a0c7c19686eb02de0b1437a88fd175905be28c851309a2011c34880050e0a0c7c37f832d299a58fc161869302de21ec2228f3a82df1c045c08b9317122dfc368816e820f017c0768161000a17bc0fd85f9020e0fd479941078e022f64193832d05c22ecc289851909a250bc5e840ed80be010c0768161020e07ac0e68ed10dd6075c0b18eae83af4bcc15687bd0882215418141cd820e07ac0e681d702c63a9a0ebc6eb25e60ab43de844106060b5c77241cd8dd616bc289851900ca510c0eb87c507de4b9497984d1039a5334a108eb8839b1bfc380867b2e01041e0028eed020e058476641078bb2079400282d500ca36a477a94cd1d560f842608f0681db017c2f780430dfe1c041c986f50ea5017e021810707e6017c0fb86170dda03b40b188b481db041c1f9804300be07dc30b86ed0a16146407685c1008e4fd49f940ed865a041c02183f300be07dc30b86ed000a0c7c162850b0a3212b4683832d064e0b8c002831f058a276c07684991e5207347d940ed865a0c9c1718f13039a3da202fc1070086001418f832d00be38cc07686170dda0b1472983e3855e395c0028e33064e0cb471b82e3039b077460f40ed800a1c0c18f83270dfe0cb40768e5311ee4f2416185e9299a0b8c7ae86c281db38dc0028e330e0a1c0c18f8327065a19e437482af058a395c00a82d705c625ac4098ce280bf041c1f98043039a076c002805f07c6129c0768f0487c700147768331064e0cb41fb83f1060a3bd477c94bf134e170409b8e8704f63c0c1718f0704b60b5c4a740ed800a3bb402e851d0a26142c28c857f1dea170407693d527963c1a076c0051dda0c9c196813705c63c1c16b898880bf041c1f98043039a076c01883e3094e16dc02f857b1e55017e018805f0b6e0014196831f058a1b8c07682af112d16de7948fb326ca4ca469d40ed9e520abc07689711e26170409b405f8062017c7be8f170af7528c3dc936480bf00c402f92390efa1dec972931129464eac7d944a7820e0fcc02186ff0e021bb42db43e387e6010c37f8701094e041c1f980430dfe1c042db85e92792073438287030a26142c28c8609026e2a8400983e3097213442bd93f302ba12c22bdc3f71ece3da442b8f12839b001437f8701039a19ec18241cd806215ec2e0845f280e17c40f481cc8be31bfc38084a78cf6262a0e6c32d064e0b8c28c8513099a1c045ec81cd17a22ecc36885f11e56129c746457b83d2185c37686ff0e0219ec7c796611eb50fce08388ef0dfe1c0c021890311ee142c28c83f30af617042568f4b11fa38ec799849907ee33da2bdc7030e0a25e42bd85970c2515ee381870512f21bfc48188f70a26146409b84cd11fa15ec1688ba892f30054b01881287e71bfc1f980429213) (ReplayFast.packedGroup 6 0xe4437f85a111ee23f44bf497981de0c7c0d381a312f2268c1ca86ed0589268e077831f0dfe262e0d381a313130b0c0938b96930f069c0d19561058925e6077839187223324490439183463cfc77881e11e1d03be0d281a707220d4407743919286261c1c889791312415c0d1821d22bd262600980210185261e0d281a701df03bc19a497592ea286c4c1868913d525d64c389750d0626024c3c6850d1e279a4bcc087256a16742c78647072247a2077c0130036008406180ee92a306940d3834f2cde599c19a48eb8c860d5cb3748e186ea0d4495a4733879212ba33ec59d0b2e1cdc33e87328487065c470824311d626f4466819311fe0d84aee958291d723840c988f3136e0d841a2938491cb0d741af894e91c3090c4548983032e064c4b793e311b515d60d3857491bf1d0c485480786c20d8c482477f8c1a1bd233ec3810ccd198e23885788af7004c01080c319be3162121c1930485098e87f90f8848715ec3a481a30486098c18b890f11ca065c46f82ed05f2237446987cd11d6136c47080992bdd098e0cb88df05da21ec46e42438af6098c3a48f1d032e090a131c1970cc615ec3a486ff002600940d18021100e098ca4f8cdf06ae1a9406292b5025626dc17683610efe143405b81a7131a2774170812d0449143672f82ad1cc9098e4038197034a21ec484855b06de098c4988987068602d428687a124ee22541128c7504460b640678f4512a1098e484833905da24bc05a82630a1b004c33e817102221432484c9c105da2692459c2ef05f2261a43dc1a705c5206608c9034900f065c00981a7115a234417683610ab622ac170812d02ba0604286877e8cc715ec3a48317121e0d6c0cb8807115a57fc33148078af60ce43a48317121e0d6c3bf959f0cfa3c741bc95c913de22e411189568eff1ebc93b92a70ff6560c331467d8cc60bb4ae4898e8cc757244d6424384860bb44db457b8e92198c4ba8197032625bc46d88a906c257fc4548f152bc215ea331c7490026069c487850d062e0cdc1ab8111125a064c0ae88db1152198c17080b512ee25ac84b81708bc31a94941457b925a337c4b9450d8e9214f43b586a509661be42588a272d59142e2b193968957068c25582ad1d960b5477544ab9d5a0b54752449f91b603544a643f38eb24bda15bc09304bb06dc0fc42418d665242076d6e514c1008e011832f01da0dcc105834d065609cc1ca825d058e0b0c0da824107e6571c28681a3093e3d3440c8365065a0adc3a38745031a201c3508bf517721b2426c8bec856f0cac0b3834d056e2ba45df8bfb28061b243d78c091e621d2c605432d8a2a146c26642b78a2a146c0b382b715aa1b442668ade856f194428a851b1c7253ec096889d09ae1ecc15b8ee32956290a15bd4ab1499008e076837304164a5c94e8023015e0adc196926f1c22070413986510af612ac95781910a56142c2a68f190ad60c244df450b8a564974422850b05d63592285c843108a49dc1758b7d2b4e2b3a255c20b00460dcc196926f009653aa196c373069a0e5412e8023041603b41388a1d0142091416485c50e26082c31088b3295a17e215bc19700f62b02011c0ed04160d34a498247056e008a15dc6430ea10ade2e48373143a18842f3850a80470dcc0769297069a082c12382b90dea082c95280ed253a008c5468a5105ee2b12011c373041609c4067802300f2065c03d854b01f21e3442389f0804703b41b9834d256a082c12381bf2b6a09c42bf92970572524c2e4955d072a28743be857b056e0cb420c949306e60d347fc820b048e06fc2e492a504ba0f242558a4715c6389401180b717c90ade2bb84792b1a11ea12ec20b01da0d341b9825d2b320cbc19a425d81da0dcc105834d04e6097493781c1036a0adc160833507e6143415d940707ce4c5436b815d1e6a3d347a48ed30bc219bc16c867c85770dcc105825d24de0d3407682b7066a0fcc28695c7072a0aec2bb95631889143603982708577082c12e926f069a0dcc07682b7066a0fcc28682bb0a3e114cae381c10092106409393f285770dcc105825d24de0d3407682b7066a05ac9be425d86e6082c15d864104b912ae43e8809094721bc7ff42bb86e603b43178087252e0aec105834d009209cc1ca86210a1615ec2f384a3267a0cb632186f5121103b61b9834d072a0cb437f870306621c140028039058a0b0c076877f048e171425586b7252a1bb4322844b1bed12ae1a6832d000a0b0c1b9833101da0b143bf85c5022219e41ca80390e0a1c0c37f87010d5a12ac1398751032a15dc43d95b311fe3894511487b86061df42f3841081db065c1a6832d000a0b0c198837310f603b4138487b865a0d3400282c50cf20b0c38286ff0e020dcc1ca95072c7e21ec4bc800503f525e608886ff12f2058c8674979ab662e424b8c017001a0312492c2590d9a4e4a481c29326a523be37d852f0fdd22d61b091612b6d119e2338e6a848734ac1218d510e86157c599855506c22a34a5e87af0f6222d495387731a92578429c8d410af211c469b80d707a211bc3288732916b090c6a88a8d0e86157c3d792a72bc2350429d857908e2136c69b42438abe58cc3a1852d23560e041ad8325062e05bc54686f30dee179c33382430a7257aa121cd490a62179c2df8d2b16660cf464b93bf0cce46a466388b50b32)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x251e46d83930cc902e62a780b8927f0d0c73548b3916625bc179896a9277068c81e81dd208924ae0d381a327f524460d395e491b7065c46d89b691ff23fc4ce82ed130123de1b1835f12d1236e0c988f7067a0e243fd927711b524161b08d8c848753c412148e1834a068c1a882470175236ea5e88f2900f059c37f88e081ef225c06a80f68cfb0d3c1c9838b1e5e3cb495a4415adb60e221bac1a71d610d0633c8340804b19f4012882b082a286c46d8374882b19f44158025034e064c4828375100e4cbc20a490585f6260a47fc2fb05ea25aa1bac5370b1e168435c833d07124ee43fe8975254e0dd246bc1a30f8520ae012867d13160c5cb328193082a068c50887c38a6e0cf41c4882b277119f60c9802504861f340d19393082a19f43e1835311ad19f63a1867c91af235c4f58949119a14c4932467d8aba19f23e1c415067a069c0d182c3130e044451188ff13d6268429887c302e9235e0d1872d142d0b863a191aa804b009450888d705c123e619e916091b70d840c988f891af283417a82ff05f6241446b821712420e1c2cb858f03460a1c0a748d7920a236c495893f125a24bc1af90b52be6064c3fd812d11ae49dc9fe48db867a25344bb88a90326127cb0088da920b241449d8947122225361a98986928f165c2c781a304fa053a49dc93f125a24bcaf98f01025a235c1b08555122721ac49b49058a6e25fc4cd88c31e02499447bc36111e522e6a5b826b1ccd009617087430abe28440c98243004a006ca69815b082a0cf445c81650222568a45cc5370346058ca1e82c8905719e43fe882b05910b8650b88b905c2090c0d1872d8e5a19e4b6082c891bb1ff4b36472d8a6e4bb2170c1a304864e4c19e81a713f6288c4f5855306c614c4240819311fe237447b872d062e0d4c1708949025a06043d792a72a1e2332396c3630dfa090c19e81a703460b0c08881750f4249dc44a87f10306118c39648f7944627ecb0f89a091bb154c0d381a30da2268417382e3025a0c5c0c082c30f5e232608892d29173232445c836311ba27dc2a98a1b034e0b9c171812d062e0dec4c588f913022dcc0c048dd91720d8c0d382fb05ce0b8c096831706f6262c46d897728a249cc11248b9943e069c0d182fb05c622e44c248c99192237450d89f7133a23c6368950491bb0bd44d089910d8a5412464c9a505ea287a324d277112a192245cc3171311206675888aa8fef14a43f6422d82ce08b2324cc752c8a53ea20ac36106ba23721bad36906830444b5242a984b64622116c70107064ad2115c8010ff24972077c7fb18c1032eb01816105ce08ac4cd40bb819602ec0778317034e068cb16822b845a08aa065c0bb01de0dc418b81a70346032c48982c302c6580a065c317034e068c06582c50b1a1bb4147c1a32da6457a065c0cb06e226740d181ab8dc64572065c371133a07743719190817703bc1b8899b01961c1c05d80ef06e60d6c0d5895f0486250c4bf828f068a1bec2ce85970b1e168410387f71126192450041ab8b1e168435c91ed05ae463a065c0ef06ea032c1b988d911ae236c103834106e223741ad828f06ee241437e88a1032e23c43d49516819703bc1b9837106ee0dd400d81a30042032c4c2894b134a25a40d589292c06039446880d520ee41fc16a906f055a057c83541ab8346073c0d59140819703bc1b9801b00420dd4072837106b60aa4065838d032e206420a88b904460bc446448b9851e1bf43d787b31a2622744a3924512811056b0788aa81970aa40778373003600841ba80e506e2004c0618819019624bc20a88aa9033004c01080c3125a22a420ac0d52c31032e37e80ef06b60a3c06587af044623344528d5712f222e2065c0ef06e20d6c0658d131aae24ea154c0ef06e6008400980251256259c4a688a70552355c4ab812b018602d440c42a986e20dcc4a782f112c9032e4d089491d36260a05dc0ef06e60dc41bb837506b602ec06589491446260c47f89a112ce081c37e8341051e1e443d782231199032e06580ef06e60dc41bb835b0df623dc1548985129626944b48345040e0a3c3c887af112e2342154c2a901de0dcc009802112aa24ac45380c30829255647b82a901de0dcc1ba895529f62c943288a4e92ab23dc44e87b3044622a444e87b304461bec0778371115622743d98223113203bc1ad828f1a26229247bc0cb0df603bc1b9837106ee0dd41ad88d711b6241446e88d90a9a0a3c32d872b1a262262154c38d01dd032e05d88f7048603bc1b9837106ee0d6c4a08a0b132e256c4bd8a07040e0a3c1a286fd0f361e849ef88be817723dc121867901de0dcc1b8837706b60c5c3a58d570e3e150c05d89411416265c4ad897b13c6274437e828f040e0d043d49222817719e447b874b0026008407783170e3e150c06580251aae04ac1b9837106ee0dd41ad893b055226144d2896913ba27bc1a0828f040e488c05d81190f4239843cd42a9804a004c095854d0552236c4a68973017222a2154c3410dfa0aa44ab898f1396081cb1a42a986821bf40d18955129e26341039223017604643d082a9206525564bc8955023202ec81a4979851e0d0437e82070f361e84ae4493b81de0dcc1bb8375129624b446b892b127657243d092770446229247bc0ef141a0dc44cd82f112fd0e46096857481df25e4077831f072a) (q (ReplayFast.packedGroup 6 0xcce43a81b08027004c425431d80261df2185c0130e390c0e0098572826f004c09b42d1802619ea162c0130be10a9e00985dc82ab004c0aa428f802616da116c0130b5d0636009818c83db004c2d241a7802615fa0d2c01312a1068e00983e28197004c19940bb80260c2a014c01306050096009802880431b7418e401b80ca4eba009c013004a0c5c05d838708b9004e0d182a7004a02ec1c380cb0036004c0d3802106a620ac061893b033202d475882f3125d068e05d8387034e069446681a31056235c0cc835d1031068e05d81a30195069601280bb01960d540d140258176032c0d28025054e068e17c88a8804b0a3c05d81a3004a0e1c3ab822d0331068e0d1801b019616342cb81db0b1e18420d2c01b0196068c2c6828f03b6165c2c781a721720b1205dc01b0026008405d81a5115a07b41a780af018a59bc475862f0fbe23320d2c28f0176006c06581a30b1a076c2cb858f034e06941a786110dda0b141c6857b05a223f40b088e8834b02ec15389bd129a0a9c05d849f0036068c0d284bb04920c5c22ec45d019512ee2b689bc893f006c06581a3034a07b4123831706a6117643d88b28177032c00d8013004202ec49880c3115a02d449d428f8196006c147438f897a47521bac3392cf9032e00d80cb124107b600d81a503464fe405d41e1a29607848de81df203907860f681e11fd90b8e1aa86bc8487504c85a402584860092115c1dd238108661a488410c62223a08dcfbd043a409a00dc01b1332284200dc11b0456006c1718219034a230c4db8a1711e60e2c13f89170f42250a08dc2e3032226da00dc2e3003608b41c789b680370b8c10c801b0346008446189b711e60e4c1c7828111b6248428a80e70ebe117484580d702363a5a171c22b070e15a44cc81a7034606641718eb106ea08b41ac87c306ba266a1bac1a306ea25fc3e1872d12ad0dd61c3957512110b8e1158569070e066410c827d06ea253448a422b8b3a165c2c785a1140208ac1c984ba845719944cc849e84331dd41c98219032e199210cc2190eea0a0c11582e30cfa20044b48929039e2692400c99b05ae0b549b5819111e51dd64cc822b09761d5c33289b7142223dc378c33f071220043fc87828977266401289b684572664115849f804a065c4db422b8b3a165c2c785a1140212ec116833705c6127c29588e50455127e24f89b68977066424fc21903460e4c1c5838f0506236c28a873912421d7c22e811b09750b8e24f82e31221127e1c5887a85c726640d38025136e0e2c171439186be096e295822b84560e2212ad0b50de21fea10cc9990b3a165c2c785a10eea360c143839307160e3c403849f119a229445088a70df60d241b5821911b64ad44688f2f04aa096c45583911c71086637d88a50026068c0108f0901863a044c382191151127e3ba85a10b1e16742cb8d83050e0e4c1c5838f093e201e7508ea325691dd63ba828702ce004c010839307160e3c0ca92b5018622fc4a080b51d051dd63ba89a70322201a4d3c1911159268e93b855b134352a40c0499da4da57024ccc2a71185265e1bf88d8932306e4af1498f9cd6379a4c6c5430e45262e0df861e931303fc030875c930b0a64a80498380d607dca404981a906115a0e2c1c5060925ee2b1873d07021cda4bbc56312ed1a4e381869284630014118497982ce54ca437c3f110dd20261fb8808922b22cc48a4977829a4e5a443c5d3110d246e29c891a8bc315042f041518aca05424bac34f25fd25ce1b8918c92df14e4991439786aa0e5a210c1f7084125ae2a1969a83670acc0d9433186460cc24b3c7431e3900762e1801c92cb18eca45495f880a507a4adc0051de125460b395f68433087410c425584b609524a7c34316dd252e19595e6928f0c84b3b4441847259ca198c331088124ae2b1891986ee1d0439b490d8e7a243a47fc3770e8a46aa470c73f1659236e0d281a70e020ddc19a48d98dfe31da469c381066915ee4a880ba89570cf4b3e449f81b2035c46c42a791b61bfc009801b093e0d5c25592b502ce55144a88393128e0a0c13f8cdf054e243448c88d30aeb02dc07b44ab89560e2c1c6857b11c112ae1ad849f06ae06940d184ab049e190c4db8d8d13a9143619e96be8957253c1bf857506b60dec47f849f06ae236c057892b18b2150c32188eb0a1a4354144960700f2026407d878d0ffe322c255492b91b61d642bd48ff91b6265c03d897b05da26c22bac49f06ae1bfc2ba837713861d044cc92b518b20a9c74080b7123115d624f8357045a253a24fc0130042030c24f450d8e421c8c3768758893f15d446d8665093e54542868575067a14acb3e852d1295127e24f892a8aeb127c495849f0a1a236caa286ff12b64ad41aa85750e7a069c75888fe8aeb14341ba857506c6255e1ae89a49287545c4a14575893e15d44ab495b92ae127c286835b070615d24abc8db0b2e16842c7859d1401255614d81112d0d24b61b18b209257236c49545758aea15345908806925726c4403d515126115d6a8a894a8a1b127c4a744ab935a13944d4449f8dfe0d44470838b07264ad4153849f0502248224fc80711c20e2c1c986ff06a24ad44a3895502c6058449585750a1a255c255892d093e45324abc0b5125d143659281a31cba143424f4955900e2c9472c494f91b606624a4c84724b9) (ReplayFast.packedGroup 6 0x324a4cdce0516d614ac5b2856b1ba2210c4229277112a4a9c44b893f1982330c64492451516324a4ccc3a128120b224c9cb67165e0bc45914929957a24a407590b2928310e423c48f9912e31d466148f781ae3f2a466cabd1b1e23345b2836111f223da46bc357121d23360c988cc88cf036423348cd9c0a235c6c7852b067a233246bcabd11ae363c4cc8993128126663c08b649327082c4aa83570a560e0437f8abd02ce13ec19a925d108a4a9caf08dd10c864abc339852b041659c492d80af02224acc127827d0b9a0ae4a4186bd1326542a46bcd8f067a14ac46b4993abae59023b1c0070ec5262619d929a930f0634a29400ba6da002a247c3630a564992085c10b091d25fe31f8639005125b66c98d911a4d097e0e7825e92d30d0c0bb49578a4e15aa4aac5fb1c19254695386f1908a49722fdc5fb032e1bc24a6c9712669250e31795d6927b4b046bc48fb878212ca378c5fb157a064c6c7833f16ca0d8447d45fb8de20e1c2fd46f1957a17ec378893d27c62d8a49ec6f10bf624f41ae8eff1a9d24f655e853700f6342c19f83892772222c6658d8d12791bc637881989283545463646f19b1e1bc41ae8eff1aa124f66e787fd0cf237a431792a71d124da4057895490771fd49ce45fb8bf6363c702894112862af40c8883b0a9e2d9241dc52916ca15ac422834b1c16544c95392810e1a139c41d893d26d219e461081110fb630c41b38849025e04c436196de92870d3c13f88ada57622b24a0ce05157a25040c88942906f1da441b49438a522d942a7856b01ae210c0bf951524ee04b4ad382e7186125064ba81910e8a2d9421f8e0e920f241c2b5493ba4ba2b44ad342098ed20822498c18d296d248e48385728f47225c93b88430f0517ee6c781910bf62af4491807b197a342c5b18e0725561e8c8d44923957a14a465f882516c917ee0c889231c1e2d941b78e050a5217ec78c492fa906116a491cabd0e8a009c491870901d624a45fa90b308f62456847891503c6103c7e0492981ae550a491cb650a9e32fc63688cf2b6d24860f7964a922b423c0f290b692230514af94909ac425612483c845254e5612412c54f104a225a480c4712add23f62978d1491d323a457c466d8e0619b247dc3890ff649dc47bd4bd16c923d631987f590ce1fd2479c353252123b640c93f286230c444c446c386221b0a3b1c3110ec5161618885848edb0c443b6400b8622002a3aec3110eb91fd618887f4906f0c4441b48eb86224a223b4c3110ed11d86188876091d352ac63848e78ab2035c23348e58a7611c436048dba4be3a2246bccbf11a3152c2bd48cdacfa383a45dd449108922b64228782914f0dbc37e8223040e341240cc011091d094666f8251255d1fde32d967a8f870d2cb3e46e18ffa1b823bec8890bbb1ba43fb42dd86de1bf493b889505ba1e6a1cec27f00450e6e18b852287331ebc112812d118d0c461cc839b0f861774270839d135e1df41888e67028a0bd44c9439b8efa20641884399819e1f0c1cc839b25f9177650785dd0ef920661c187c307320e6c8f180cf25f917762ee8a1309f60c4618888f4873b1774188819112020e743e188a711fe355c40c48a78bba0c440c88901073a1f0c47d84e1125623b22eec6fb0f8614ac2a585dc873b0c441ce88a6862322b437d8311142522b63e1852b0a9e17762ee968e862322b418884830a8222ec3be856311a254ac466871f0d3a05bc18e84cc91a3150497b88cd862e46aa45dc39d143222ec4568311119a0bec17a89770a8209044b648cd8e7a283a45dc8ad0efa24ac4dc477d873a28623bac5cb07890c46456817b0eea06643be88ff062222ea456c7c3119a0c4445648cd91a2233450748d182f6355c3ba8198919b27cc27087c286231f0c2958310873b1f0c295839d07361534a91968e91970d34b5148bb8f8622ec27388ca918b1ab43ed48c3891255ea45fc63f0e45142e0a3850a917b268c3fd4877a35605bc1c088769167248c91948ad917a136445d481991da136447347c38eea280a38ec38323c50c461ce839907361f0c06b855906221c723bac8190ee922ae16f90fa9153108c01448a78322241a1a0d281254e4da41a0928e9033064c47a8819118922963288a6a914315749cb488f834600941e084ae90f71acc9574875809a4a32425c4c11e7921063a48cde907b4dd458f8587001a0f22415c3c912dd20661b087c2900f0f1c1e2800d29291f0e06b87c290030f14a9685cb0e351fce19288e08fbf055ca3642e585260b922d7c293265d12a61da85af0cf255bcb58862f095246b23e1c3990736156444d81828efb2864462855b06de0e641cd80d7113652f23bcd4c70865198e29d86628eeb065c4dc472d830649dc3fd89368e3b40943f946c18abe1d0c2bc467d86aa1a9c360467b81b2035c58a403185be00c20c7c1a7031d199681081e3238113e62c784f90ef118c62b985f1a5ea24fa2eec39b073a1fba2dbc34b107916be29f95b3251e04444488b13284d16ae31b80288b4b077499845a184fa3b7a2cec0d71589165e221952c861f15ac2a6854f16f6139c5b0421b861e086c2d5458f86da15fe32d8f188af70d7c88745738a4e27d22b6cffd03c6464a25dd4830d5a536a027c04f2749127e105827a88bb0c8495b43338e8629aa159c2b306650f8e33786db2775))) (q (ReplayFast.packedGroup 6 0x444b218b3d116e569c6bf89771a4520d608896428fcb2d6c2f0c95902ae17842a5852b24ba210c422927725d24a9cae489f31216035cad38d8b02fe34942b1812d0fc917864ac81570ad215942a585e10a564974421884525d24a9c94095c9141a361c95581471b1220d438e80cf0fca0bc469245e182ae25642a585690a560d0c92e8843108a4ba495392812b7e57245068177022202bc4a785e11b12272c386495982ae33ba24ac52b0a9639ac05b841f2aae0c3424a923282af15a40ab81988fbf0634a0841578a5649744ac8845254e5784500801924b60444b21815705da1f7c17d8d4282af159468182f519b2055c9cb4a018a56497442292a72bc225642b48a012b92280c502883505f6372a502c2fb254e5724a248dfe940714ac92e82ed108a4a9cae4814710864ba42a585650e3a033c3f282fb1a9528064ac8d1709ce341a3f2c7e50d0d25662b48959033127f6afd94e72c8525664ac80190a5628045ad854b24ba210c42292e9254e27f4af0967124b657241768d3d015e04442f04a018a56497442292a72bc2496c17681111402120cb21952928923512500c52b24ba2114953928110864ba42a58569129e0dd40a889cb0fd927f61bd8afb02ae54a426980cf044e270424483cf07aa53f4351846f12fe00a419486510c5925662b481990a56497442292a72bc259c492d80af0222256468085e1828e178432185430d464d9c2698165262e575a4acc52b24ba210c97485650a96051c4a793970a56497442292a7109a200c19e89592cfa05424acd66d1a35253e38e80cf028e52dc3f2c4d30ca20f3c23740198ad2006429587e514ee152c2b5884514224a9cae48a972b7e0444940834312b22a744a7870d10ae19e429f84b308ea1b3418247e58ad21f9400c89fd140228cc2758a3a940300644fe8565028e4e5c55449fd803214ac53e8a0112b2152c2b58845254e572417689fc940314ac2b4854b0ad621140cc82ed254e57244fe84832a52512454849fd8f9a2a224fbcb2909f22c124facb7b09f22c5a4f9cb3f2b922c724acc4830a820d5c35285e121aa4abc88840198ad200640cc490b916e2cfa42dc0c1134916de26884cd029650720a8cd1f2b92380a00cc14728da006493e85690032054450a875926ce0d5c28384890e3e256497b44ab8b86183a0a8c5690a5605444fb852b0956216a0a8c75b121500665ad856908f600642db88e3028e281c0a896b913ea13e464f45b78a56280c50a89fd0a9a15ac42284e5254e4a045028d89140218bc2db49978416265a00cc01911c615a423d814702a227cc503d2af0c86150c113961b08b20304946415182ce082c1bf91e311b2284c3e682cd0b26054414f49f38a5627cc50348e38e7a242a00cc14709a615a450a8757028e238c00c806f02c9238e3bb929f0b26161c47149f389ca282c1ba89f2942b1c74a5b84f1142706142694a11953613ac5494a0f80964cf2506c93f2b7e04646bb4a0b99fa58246434a07895627d24dfca81137d28166bb89231b1128066758d891d12253c5004a039ad233a46658d7293fb362c4fe8cf494030c14057966893fb332c6d349bf937e2ada4fdc14102960b3c1938b3093f329f455a8ccb158d27de93e84eb09ca34241ba8e00917f05a479346a386ae1a8c45f49f59aea32bcb048dac93e737346c59609197527be1ab86010dda25fc39149a5934a02fc012457b867215ea469c7010416234a4f5c54f257903c682f901901e242c24f3c4d313c752dc2788e6693bb0a74a8049db8cf64252369c6270da527664ec8cf11b461a3c6c349d9a6ba33cc3418cea8fef1fdc53749d5951e139c54449d186c63c4442149cf951229d497c8fa6939719e44e4c7570de5270e56684e7157527062839496937f2b2c3478a7e937b18b401449bb946e139c51d49b986524ec24dbc6410c7600a24d2c9a5004924be294852515712486a0c892e8ccb248433249b18d4e4aba4d7ccb709ce33322f2c6690bca48ea393c0050e4d26b630086070051063e1bf818e8f1f1e3c07d49aba03642cc07890609353549c4b249a7877e5aa24d2c32727c9268e27892c293371594070899b034d19de24486769337122c8c0499384fa06d497148b391662d52167c14b059d256631f86bc92530a6446c48b39166497247cc3212a010c4e241853f1d7d0b3e0a08024822f15a4005895519be233408b827f2a4108161a18cc6822f008c2b4800b12aa337c23c892880470644466400b92aa23343a68e05001625544668abd0e961d0401183710a560e4c0c88c6d1c1e2d941a3950f0f42087c4538cbe8047008c1b9852b072606446368e0f1aa22d941a38ae12a1d008e2958c6d2a1e1e844d1819116c9002e4aa88cd0e961d043a68abd071a0e4c005820b0046064408b8d0b16c63824703834312a608143d08d4f127e04ec27f8dce822f008c105874b0e820d4408b82cf0c8613fc76f87a51cf20c0a167c52b16d615ac4218845254e0b3c10f8b230c622d3a167cdd3127e343a08bcb651c1e343470583131aa1002e466838d12aa1d2c3a0874d157a06447028b6b133614ac4c98b65059e15ac2958843108a49dc95388f9112e034c06889591986322411295bf01fe04e408b800a932738145b5899313464bc24cdc99b0c8638145db8e0b09ce37aa4d1d277112a225c6608cc3248a) (q (ReplayFast.packedGroup 6 0x543c7c72b01d51cceaa58b768e57064400c41b98b1e1caa00ac9a30096006447f89e70cd21ccc00a89650322024404a89a50916523c0a081b90dda04144d641b9924601e42c6852b13b6101426785050a22151c490856b015e1e3a00ac73313ce268c02580190e9623fc2b481910372005444cc40729f1005623c80950b1a3ce41c68161002a1044a4194af1d9e4f8200ac00507aa1bd49ad85cd22420ae400a4733803223fc33489e71346012c39989650322248c7fc86ed135a577c082852b134a030483d87dd8806134c096867b02fe09861308b148e67006447f89e70ad214ac23c907b015e06444eb87dd0e662c54088959b1131275e2a6854f16f1268e025801905062526306949a838b161ca2f404b8f9a012a035c51b0a31012e00c806b038a0d3c13f8373129223fc025827f143a48347fc404b803200e403581c5069e09fc1b98995019e06441ce820b0e9623fc2958def0ad6211498e89a300960cd4a70829f0dea162c2c98612809705ac28d85151ee6133c295812d059e05fc0258a0915cd252610595c701360114af641c5803258940e24809a1121eba322d4a509a518860f48304838b15a423d801911fe1d2c035819113ce18840e28923101241ec4eb80c1017e4fc42e182cf291e184c26983db1349071600c88ff0e9601ac0c889e70c4219140b08923038a553c26949238a562b8c4128b988c8b41ec7fc80af018202fc6f7852b059e585439946218c4206e43ee864510130584a1684d28c8b275c83d86cd12e25a4494f8809195918860dc8ff9038a0114aa7809b0296134a0dcc52b15c620945ce8b9f12462e52035c03900320a0c0358373132a06e431080c1017e0b3c4d184d28c430d3c0c8837304160a0c7b98335263a0e7447f87cd04ef0a7c9608a1c83730a0c3a581b9056e4cf20dcc20b05060d3c40889cb0c8a188450e40e586e6082c1a78811139609dc322406b80320a0c01c834f0372114c03581911a524c9c072934b254a091c0b581f50f9a1bd4a70838d0669114e00c8191050615a423d89da83730064b1281b900320a0c2b489ef0dda18243018949015e030405f82cf02ca2704113847b02220b3c22993970a8e27ce2958733ad4e15aa229d3f308a626dc890810502551aa60b4929883730064141874b069e06e430486a903ea1ccc15a913b04951cce0dc86a90c0600642b4847d0a560a0c47f8191011e1ddc3ee84d3162a04b444c46a98032064407586a88d7f06d4ac892a48d5315a400c847d050641ec4b881b90d524a7c26946a980320a0c0c8852b11fe04b43ee8899162906e600c82832cba27bc0dc816302c2120c37a89c10d521cca0dcc01905061d9400c89ef05060584047874b0d7e06e40fd46bf8dea134c35f85930eed27be141820093cf0e4c00c49cb849a172412349c38ce258ea4a4c47b20f51c5e33689b68a33146438b83349133035c0bf47dd84c2035484a426189f22de2042c3fb07ea400200cc56903322d6c042801902f736742738d848033021454c817b003215a42958199129209822c7c34b113112de06e89ea82f715a400c84b702f61f740cc44b7810a12dc54c41c18d4e16540e085070a0a133437783d507b64a7a25bc085096e163c6d0499b8aca051c0c749498f1a252244cd0891131163e295854d0ad6210c42292a7103a163c6518495194109062a0824092b30ee4aac48f381ae036458447f786a64a8a0acc50727ed054e0ac815313490b960939642838325fc75440858ad206640e0837f0032082c1a98147291e15940c781bf010a0304aa2955d049e26dc321895905ca0dfc8f1820b00320d4c0a3948f0aca063c0df824704d600342b494b709a61d5c1ea929f0dee2aa20e0c2e5010a12dc2b489590332051c00c948f06a615a49b384d309121f74334896515520f54aef89b7005207041db934510b6575a3eed3670912051c26989b10eae1bcc37b86ab0bd200a43348964896f15a400c817b91e60662042c5690332051c2b29397010903a619e8a24810b03a42b484790fba15a40cc8019028e523c2b2818f024600ac0bd82e509721fdc8759133155203fc1f380952036016c25b80848fef00642b48199028e523c2b2818f02461d6450a87e5812a05923eec0e90ad20b9429580190fba1f944cd87f71385266e2b48199028e00642d795af13a91f960cc954526921d6c3ac950d0e3a051c1a994b71382134caef85eb27825b643f296828fbb03a41728aa881d315a400c80e90332051ca4785650972266c105837f031e478c23c81bf024656c4182918b0d4e1f743ab826b226643ac91d91bb03ba4a4a4cdc569003203a4172852b0fee2b22074d1210332551438088e30e3a1514a5b80e9031a197c4cd81232b85269e35a89a69373120c2668075272d25665ad819885cb15a41728198929f0d8c1ae8b3885cb14ac92e88470f1a0b94130801885cb14ac92e884d10060cf400c82e512b214ac92e884325d2152c4a74959993a0e22485c5e909a523ce38e80e982fa1234a5b83830e02059c1a9814713ce134caef85eb01d20c9cb6c93c1014226e447987e585724d12130c37f291e051c8f181a7019e048c13081648d0727bc37a45e18a860b420abc6832771006600c8a990032055c17687cd1519055e53e80198032055c4ac85e10fca14ac92e8843108a49dc953893f2b7e) (ReplayFast.packedGroup 6 0x6d40a895df0345114e00c8283003e114a0a8c52b02a1114e2b480fc8813006400f819101d628021cfc0d901ae2c5a1c6c43110a1034e122861081a3034c068876884bb02b44c5824e8097082c14f84d10a360cd200fc019003e28742b48019002a007c0258995073a064413f820b069e09743a882bb255e13fc40882490b9a223405780bf059e4b0499a86bd00e6120c26794ad0a8e04444f9425d803e00640258995073a06441b9820b069e158c70c825d134602fc16784d10a360b9c28c425d8032007c025899503224c743a08563019e09fc105834f0c32063424484d102960c0c317812d0a5649740bf884525021cca025c7cd009503162b184d68097006400f825d018a09fc025839d03220dcc10580150ad21d4446c931d04ed097600f89950031031600c801f04fe012c1ce819104160d3c3a088d3018a01344a6931d1396083e878829e818b00643a0852b003e09fc025834f11a6158c1ce820b06e614640c880150ad2435c0728479210602bc1938545272e05040ae94e1096608cc1d3934f2aca22ca026c27f04160d3c34c404b810e3dcc024c62f2abd007e02680c5003e005400c856900920644075839308f2012c202816302c2024404a89a50916523c267820f0ac613fc3a8404b88f20644075838d07260d3c02587511ff2150c32184030812577c9f684d308b6050442d404b8ac61c0423c8ff90806581430886410b8609740258449018222fc4d289fb00ed0c9e3808872809711e44a0843b0495012600c9625003e00640c8852b018a013400a856908f2012c2b18049080a05840488095099e122c4d240498a560124b21811f024a05743b289a48093064402484e717d501363c7804c84bb16f4b2c424587aa134a117c2370c41083e194810f064d08062b1868682ef106420985c12629054e244844c818b0064b12859f0099012e025882515c5013600c819113ce276a025cb9f116e2b4a024cb9b104a2b9200fc0192c4a007c04c8452803f006414180150ad2007c0a9804b003e006400a856909060e34141834f009241ec7b9847b2bf60ed4b208e352ad2013405d83d50c0a105a026d07b0ea2158c10084030999012614180c1017e0b3c0b281a300ee0f5c501401f8096006400a8569003e0e34141804d12ee1d4423c8541050625dc1a7907b029a012499d86690eca059408f80c5064e0294336817707aa18142f641778a8225fc391862d017501360a68a0309a50126241804d009212ba00fc04b003200542b4817704ba0e34141834f08f241ec99d822f0dfe1d042a08669041e4f640fc801f041a06d4122833529c21c8a107c541090612c42578713073e106430280bb041e4fb4316439fa78a0802117c7510e02158c10081f90c1606d4117833513664e5c119c48302ba12cc9e284cc82ef006414180150ad211f40bb907a82a708cc3a886431f72054a119c5630d0e08cc0a9c15305cd08ce0db8fb904664f02025c04b01321aa20a8c30f108a4a9c744896902a213e4647404b873e012c00c82830d522264269840304010976141825c91330a0c0a5814103f206dc4d246a98096167e2b4847a873f5b1c025432d836a26620bbc039071a0a0c2558593140605dc2f3832d074a0adc0fc937f0ea2031411788d9003e0a7a0bbc38d05060d3cb2e859f27064cec062822f003e35e2025c019071a0a0c1a7839f00961aa40bb476587ae01da354c099017e030416781652bbe03044d281f9000a08bc3544177873e0064141809920f5012e1cf8099073e0064141856920f602bc3b281910a564974421884524ee4a9c0bb817306120d0c0888165025a132426581f926fe0adc002804b0e8227dc2a781808ecb104c20c804d0c160f321cfc019050600541cf889902c2134c141856900de1ddca0e929f0b26161c1d287650d7a4abc3a84899a0f602bc06080bf0a560b3c92e8165108a0444ae2439f873e275ca7c439f93ae0064141801520f625c41cf8899048a07e21cfc039071a0a0c1a784ab0b2607e40da839f045e134ca7a833493af00641418015140601bc3bb941d253e161c1d281fb10620f140da951b032214ac4fa89d7104a32e2501c4ab0bd20802255c201095607e244cc283069e05340b2804927b24cfc00f81b502551f76193830280971514062933b22ed005600c834f002a4bfc02546999022283c12445e581ae036458d404b8032012c00a834f032203ac47f8669072a0c8c19085e525a2248c34c89650dee26b489086771132376cb2f844b05211a662b484792cbe1bdc20389e08bcb15a423d804b002a4782025c7dd003223fc33480150ad2280c37b804b08f618042f2404b8032005447f86691406259437b87dd0de61a6415389ad0bd253e40254981860a07a4b5a47dd8a56006447f872b050600542b4892314061bdc4c087dd08f5260600c801511fe19a44b286f7050628144d691211132584c11c8237130128162208d992375280e39580eb002a28062b4847913df19ec85949d793ae126424d816321d1275e8ff8163093a43824a4c94913ae07747f284991fdd275e7ef84991fad25260f481e3229e12648a1422b845607940f591508bcb57ec4b282a6845708ac8bf4071a9861332025d6d70bc9005600c804b002a0e743958995129238644d1933500e601c426949a384fe082c1a794371021252613f8948802b)))) (q (q (ReplayFast.packedGroup 6 0x2236744954b015e250a439cd6b09c2137c6b8485b8a3225b242bc19102aa368427c8a988a3b0614a1d42158a3a0852409d281254e0d2c74493690e1e02bc088862f102521462d888f48a1b199c2f584cc87e7150c32183f2872302b4147420d841a4f920aac155072229ba0aac39102aa143408b87d789c233323cdd5112bc11436a8a8c14891f318c2478dfc88cf138408b415590a214342338a7d0d4e055408b8a8d09b22ad4179812708e62942233c50d022e21442338c8d02aa08bc2958c9d192e216c6684467822e1e6c2a4833d09f2346c39e80cd19be19442338d008f37045c4d88155045e1e6cb048de08f370cf4b04891f0fae3502286c85714de215c4288a7d0d4e0d541af8a61040e13ec19e8ac918c2143437e87fb02224e243cd485b8da23bca42bc85107223054295926506c613ec6684855aa2a3062428c391191a21447808117199e249c64b485194de333c60a852924ca0d8c1ae8cd11222325a423c4d9156920c635686f290532aec7908a8887230cf41c847df8a564972117c383045d1ea630e883a8a4756e4291476b866209ca39dc53f111d1cbe9e0858725890f9622b83e5077e22a2377c011001a056a35fc6bf03ca07bc7f646bfa37a078c80e4085810a1afa34bd01107de402a2f0c05107910a6614c811f28f50fce1aa96a107e512d639e873b121a1a943b58319062e41a431b80290e6a179c377432b865618f43ef869f11850caea2d85e1058b1984a08422d92d6150c37f865f0cc2063416280bb090a4ce4397898d096a0cac226416d87021cf439d87a9045a0c6434b818d02da00a234bc73d0d2e41a23d4c66128a5088631e85e0809b081c02695470441034e06986168e4f1c9c3d7478f89a6270418e92f6823b047409180248ed307b437941c18e7a4b720d0d1210381067e0cf81a10f351d96342834513391cae0df80248e4f12044774509a18e107c2ac85088d8714e425845ad869616b2284c6510a1118fe1ab863f0b7e1c8a35fd1f907ee404235ec20b06f224a2251c87d09451aa620d85e908250b2e2e182ca8d3303fc36142798e8609e22dcc12d11410ace2dc82b28d0f2a1c05a8c2c8c57084401246218cf629ba30ccfc718790c0618088288bcb0c2473545cda80630a22d0cfc714bd112611483a0845f0d4c353822e86f70844224415585260dec0b388d9041a0d4c0aa431b86520c6c163459f9f8e29622cdcd071aae345a040c081108516560da86bf0b360b220aac6a7013e0554a4345199b221b1469644b79e422cd210dc36301de0cfca0b82dd0436552a23ec74b0b29114e557950f18b511261bc932a8877149c9784409877612ca1fcc7a92a1d0aa68ed82a921290f76214862b06690c9e2a58956857b179421d42bb857a1c9a148c12511f509de1b0894e822f005408b4247841616820d2c7010349020e2e5808284670d2c42b422f8e7a21520f3c34b2db505fe1aa80cb0e3d03967e38c4a818b0dac25b404d86be3182025c8d51891012629487c2803f0d0c9b1401987f2079a00ac019069e08bc13f8373072a1f341178015003215a4024801f018a0e740c8837304fe082c1a787510576265437f84ff263a0c0c139804d02964b0428a804a818b0e740c8874b132a38644fc8483018a05ac28a92c900e70b3c03984ce818b06444ca931d073a0dcc13f820b069e013413992c116920a7c9a384cc809b0dcc13f820b069e247449e8272803f012400c822f073a06441b9827f041615a400f8751132a4c744a6832f04ee236200fc39d03220dcc13f820b069e1d2c4ca804d263a253419789cb003e091a024c0190e8208bc0c88049132a3864072816b0a364b2416780730189039600c8191263a00542b1822f073a0dcc105834f0a32234c26894e102ba0f744fc4049803208bc13f834f009211244694049803208bc1ce8741002a06442a588ff0a5615ac4229281081201242b180e5019e56f40bf40e5803208bc1ce87410ad200540c8854b11fe14ac2b588452502102402484790ac609fc0728ca5272e53840968233109220c45474049802a14ac00c822f06e609fc105834f0ad21514148836713d6033c86b80e521060c9c0248086864f14641934449810e0124197443b94e6037451f4409947628b4a818a3c871717a42664291925e273c548428381ba29c2118d1a914e108be00a80190322083e2a5852b0ad6210c93b820e8457011c1e6420f94de46a451c415182ba134a018c5e30061007e1078230802b006400f897500320644075840908a6006400f822b002a0d3c04a809102c2058c4d288f90729005639580eb0e5608ac00f840919be00542b4829123c202bc06080bf08761124167847b0eca26940b4848b291e0c9c0a8811f2c8508ae22980190506007c2048cdf002a08bc39580eb012a02444d2948f028211f40b1848b00f2590c4c2852b24ba193c423878d01f602bc1c584050842133c11585050a2224821c5d0eb2b5e48fc158849d19b508be22980190506007c00a819101d608bc23e838b069e1994b098b57000a08e411482370b86396430883350b2609140a6814b02824fb412e829e845f11f44d5822f203511f60c8892288a700642b4847b003e064407589ee8507007c20480150032114c0c880eb069e0a0c1ca8323111a0ddc04c819119be0a448f080af017e112c167930902ca) (q (ReplayFast.packedGroup 6 0x243446685490ad6210c44a84d9105116860c286a701e656941aa898d0b42113eae98ecf04b214740c7844f0a1a0a3a2d0c191121a233426c848f891e3612079c18503221a9c48680f312964c9429588cd0a9215ac42292a709b21684556494b81e6061499281910d4e243446684d90a9214ac2b58843108a2254953878f1e422fc417980e481e706440c286a706fe03cc145829527d6038407181a7023a0b24022918a921b15940a3948f031e048cb2982c88ff30dfc2b2814723c6523c0c781230126462a072c0e51afd1e3e69e95e11a491c8642292a71086225448695170e411d6646685691be245cc27084d906c614ac55f926518c9167e2cf8a948e432e0c5c082f5171d10e662084e7189106160c885690eb21e3c466818508721c7e2b484790ff110e61aa85430e3e1c8441f856908721fe240cc33504220a3c0b247f9a48246ec16b896c88731a7c31b85430dfe11ec21c80991252061c0ff82c102c9062e89984c1248106160c8828b0ad21d64a9081910ad21d641aa85430e3e1a7c390878f119a20fc0b387f901c2038c0c58185023a206421c913324820b644b6481986aa1bfc4a58521103258323fcc1910ad21d64145878f119a0dfc3fc838e8f1f15940a3948f031e048c8268191051615a43ac952105161594a478147031e048c2b4875906aa150c110871f0d3e25d41bf81470f1e09ca4bac3292c9e0592343c0b70d0d25b6270892f986e545454748ef947e543c581487d869a23ba437c111125d2196ad08864874b19841d242218b0e16241104865831a0e92251c4a310fa21bc432451d8a3a069a4b5c6470535258e39e8ea892bb1d14441494fa26612fc90e44a78d360afc25349438a0e52824a0c6ab0d3624c2447c1bd0319027e138862b0652027a253cadb094d18ae315827086630ca44478330927b1994a469612925f0d1c2958174871f0e3c8f849298c0a182c01447f98ff209d20c3c167030d248e42292a710862254295950f1d1230e47908c8292430ca414b8919831a09ca486ca431e42295a47cc37f02ce4ed406582c691ab3a24b4b8a64918f516413a4883869a4b9a3fcc27125824afc2f583308bf701d442b450d84224f92094c483025106e6564951518fd03763a0883e8173045c20a815501ba2d940dc8c6d01722af20dcc155082a22a406e8b651ba2255444c8abd0016143441f8dea81bb105406e8527018a06e2118c42b01da4a9c9408fc72a9629920dcc8a901ba10540aa8015046206e451c8afd11062dda118ca3915fa1fe4a8941b9802a1d0421580c90ad211e4832906081bb06e420a80dd0a5600541188aae89f31a640c042318a9e56dc3d792a708a503760aa8415115206e42b4823109f217ec18982e50ea203ac23d80dd216517ee00a88c706d6153c06e81830f5e2024953890d2a2e31f227cc8a90372105411880151132090427c450d8a9e56dc3d784e7254e545c63d44f989f2139c46344f9958a38849438c7a846310540aa8563123223fc38080150ad203ac11884830a7e049c17284b1134e13e4411847b0b22108c427860f1d2a3e1406a86eb050508c62868231156a545463142319012139c44b82308a1b387c2738dfa89f3120c2b1850d074906e6454841502aa17ec00a88d50626226400a88ff16ee24842a588f909f2545451f836d0371248632d8b788bf717ec3928015124117ee00a85fb11ab28d446a8af48bf72de42b18919124614ac2a5867d0ad6211424185fa9247005451e95151601248627c891daa2a28e227cca2909f22c0a488c527018920261a58808921b21a456748fb95fe139c57b48f9946e13e45b048c790d237f23fcc54d16f1186630c8d668cfb2dd42738b5c8bf714fc2d64415991a068620a8155115217ec3fc8cd1034219f41a68117118e23bea5d8398918f587c64b48b385261c2a3fcccd1034219f42a68529069a045c2b58843108a225479094bb160d068633e852b03422c5408b877d0a9a587c2b5884324ee089409688c71936355c64841a18cfa334c3a58d57034232ec26c8cc28cfb2c5460a89c714dd17ee0aa85fb0cfa2c541d181171166325a33ec4150382333a2fdc8a9082a055447f867d0bf615243fc88b30746325a459c52911e91fe65759513145519f647f87f90a9e23bc45988f9199e355c33e8c9091f314ac47ac133109123be3fc854f11fe1364459cabd2a2630423fcc8ff15d62c4451585492a251b86091816483cf079c630459593a215aa233c4d9196d105620a859502aa119c58b834d0ff2305c08b854f0a521b842b547f9938e29c23bec4d9022d1b86421884524ee3cc4a0182931931119e23385950dc23054383853309d61df427089548efb32cc1728cac8dc3139c65b45dd8ff20c9a20ac5950a52055458a854f0bba258c6548361067e455c92c8183082a1a6495386e0882b0cfc20a45dd82aa165458a854f0a5225746538361067e1df4273927724b2060c34c87ab1126177234cc0610d3205d22cac595199a138465f48a982aa1f022cacccf048226ba117c6790b29055611781550322329a44cc54308f908be1178155032233ba33ac675053d215ea2294b6845f064444c815510ae22a446684e1116608bc6ce48b3915223342a4852b0ad62114a428d9e913306440aa8898915300540c8889995322354623404b80962a6a447c1bd2bb5) (ReplayFast.packedGroup 6 0x139c55a409faa2a0614079809f025214ac09e893b187104f6065925d06ce04f442241c38a5624ec61b40f3830a010c2958b0101e61bc20c2c185013e04a4a8a852b030f24ec0c3418b89b213846324187985e139c61b4129869a04a402a4185808619f209ed281254e3a24947813d0d0d056e0218afc81e74a9c9408e89251e03cc09ec679102504a6149955082430e1c04f40f3816e02d457a40e5927630a2065c0d713d5015602a80e5024624f42b4804301ca0664065815d00aa0e4c0798ff90c2e091430886b10b7a2704b4140f38ad2010c07280cb0dfe21b408e8127024208ac00540e582ca04b402a80cb0ad2010c0cc897301ca20fc49e96130cca070c7cf86170c221aa43328617030e2454079852b1092035c4ea40f38a9623eca8989ba81cb15a40218199008615a44368055072604847fc83932c8e231c98a820280ab032c37f8569008621b409080f3024e047409e852b061e210c4229277112a4a9c0728f3d00aa1b1c2738bb481e7032c0908165008603cc0948241025a04f4295830f1092210c5df9277044904f656e84e715c904a60968569008621b40c586ef05160e4cb068373107e0a540ad86510d7503ce2b489730331032e2b481210ea2032c0798123127903ce065856902421d4409e804302ca04a407984832b3a1ad4b0986652b16184428285e9079504a6377893c81e715a402180cb013e0dcc0908751030e584c33285c328b21844079827a8197032c0938128819704840218def0195056e377815b2c1a0ca40c240cb8a5604a4065959d069615ac33c8b5e845737c45ac84e12c3e24ba101ce19128e58320c5c6ef2c1a0c8414a8202830f386449e413d92e6027a08ec2932aa603f408e4121824215a4021813c824304840918127013e04a40c383931279061e09081270252048c0c38ff90c2e52342018980830f0484093815d09a625540bfc4d909c237e2094cbeb09ce061a090c165013e4ecc2b4804310da0e040c5817f0252048410188652c8e3fe2101c6ef02b65834a5693ea82ff0e041c9817e8253027c0c58569008621b41c081291ff1062e2b4818709ce2fac27089550906219435a9647134e11e49a741878a96294ca898b8e830b52b413d413d827a06620bfd6230cc9015602a8b8e827b1d041b989e90e6e198432f850502fd04a6b2386110b26248486e40fd82d60dea079d4c1063503965748bbf2b4e295a04fc5690332010e0c88043013e250407980e101c6047416480e50f2a1bd2072c09f0086064407280f392820dfc733815d05920c6c22a82a504e1027e021809f1ada06442b493a701c203cc08e813d0132024c094844f119a138426f80fc827b0d540708d6d06fe593c145861f1242011435882c881972e44a8a8a54813f010c0c880f306aa0394733813d0286057404f94b70cc2197c06588f905920a5c447409f86aa0dfc145809f0d621a7c0c6827481fb13646d840f38ad20644add804281cb0384071811d23150156a8b8a52808703cc26b80e500aa06442b4804302c202640b180930252061407e819101ca0154021816109ae02640498129030a023c58f88cd0ad211d433c86ab0d5a08ac55296c309b20faa0c2c8cd0ad211d43aa818a8087010c0c381850de5061e0c884d72b4a04a4466805501ca15a43aa871e8087135c02a80e5032215a428e87f90d561a6c35688cd0a8a010c15f81ff0c1a180c014818708ea05740c541878ad2462c0b28693030e530c23c862713c1010e35686ab06fe059c02186ed217a080c00284a68a3b039402a81910ad21d5428e81470dc204a226bc19100aa061426b451d8e3e233226bc56908f20a2c8f040fd85921e543ab86f880ab039402a819101fa15a44e44455851609c207ec05501ca064433c86ad01fa1fe446684df09b20fac04c860d03fe0afe0dd837f02ce001415f8adb0582206207ec0e500aa1ab42958679032215a407e88cd09b249744218845112a4a049478d4d1e42380a1f5cdb3154656a462641858ad20644072875681fb051c09481230fca05949b396ab008e141c28b807788f6115202ac0fd01ca06442b480552b4a04a4466854b0eb2574c09393d11bea14740de852b030a0a3c0618025031e023c03b851126ea16444b54129a91e266a02ac0fd01ca064409488cd0a960fac29580550a3a113c0c2c1850ad5113eae9828f004a023ca9841858a1a02bc0c2405581ca14ac093854b0322233404983c100aa02bc2b581858a5606121f5c0e501fa04a40c88758872306ec4ac4185908a4a9c49188d482530dfc2b2814723c6523c5ad899b2982048c04981bb0fca0b3426b84890d6e591c0ff40fd8322039407e8129024e574c466854b072215a43aa828b09c2137c0c2852b10e637043e18dc2830b0dfcb20850f030a063c0d381430c550e4629587210ad504a6ae98129133503f60c880fd0eb1061604a856c81fb064407285690eaa0dfc0a391e3291e0384071899b023a0a2c2b487e501f9039607280f385260faa072c1850d4e03ccad28355089e03241c8818501e603943538191121a23343bf84df09b22a8a072c44f0192061435380f32b4a064448688cd06aa13640728391aba63b3c093870b0a3a063cb438329072103962a4852b0ad6210c4228895254e1e3c79080e52bc23732227c5a10a56061435380f32b4a0d544c6844f0322))) (q (ReplayFast.packedGroup 6 0x5540d0830f27262edc0d4862f009a2d0204fc34d00aa0204150808d008602e40aa809f0e8a0ddc3ec84d901ba545451b409f869a0a8402181a100aa081c040808d02aa027c079870b16ee0a3437d834916f20db41fc8a3881e70a8402180b909b202040aa8b5c80ab020402a40e99b4e587c69740818a560a8402188a9024203a4150808d008602e41a6874506ee0e5426f84d90101037635693932c624c92040c0dd0542010c0d0836b011a02e42a48081068e0614079928f0cf21be455a939303e64c920c2cab915561ab4ac4932482430a8402188a901d20374150808d008602e40d0812109b20d34149870b01022ae443e8aba82430a8402180b909b20d3407480dd011a0684090870b051a081c1b581850df60d243c887af280656ac5464185810259e46af412181022ad2074c0e9074603a406e82a10086023405c812109be13642b4875718c61ab49929589189d05ee1cd94ba82430a4c06e82a1011a010c05c84b9069a1c2c26c822b10fa319a074c0e90542010c0aa856903320a84046804301720d343a28377072a0a1426c8c630d5a58c49c940e98542010c05c8c7f2c3e30d206ec2a1008622a404fc2a5011b0a840218155011a027c05c408d8a560a8402180b909c2068406e82a1008602e4270808d034103760408ac4811b209453140878a9215aa040c8cf2b550156150804302aa2bf2021c0430ad2111c021808d00aa1ab409380e901021f6c5a04081810215a4021808d00aa0614992829712aa152429580e9168225744f88843108a225495381bd1e4223ba040c5690086023402a8185264a0a5c4aa854901d2049c57888c512ba27c4577808116f10156090805501d2010c0438955013f13845ba40878a560154074808d008620fc1cb800b0a92021c4f88843108a544c44a92a7147628bc518924501ba23ba043c4e115fd0156046824100aa03a402185691682027c043875081e72224448927724c6060493b86fb0306067c34c40e98a9e27c40218569088e4ecc0bd808d01e64c9414b8955108649dca018845037a03a44ae82810c9230ea14bc313124a18345e041c38386298a0ddc4e118f503ce02a817b011a049c2b481bb052e1b9c3a8875b069a021c4aa82bf28d203f414987a52aa603ca15fc4e11aba500c3d792a72a2e2b1214bc043052d06ee02a817b011a010c2b48c7b09c225540cc82bf010f06ec043864a857f05ec02185690ea20a5e04f87c0837b4a9ca8b8a8c810f0a0438081270906158c0dd88230c5e021c22641bb824e0d341d281bb057e37d41639687037a0a5c0c689bc857f0a041c086b50d4224620ddc3310d420c6a0bdc08d008615a40bd81859aae06620bdc54f008615a44f8844702f60234359812706363c941908241107e002c1cb884324ee500c48b8d6101ba5454542417b80aa0234120883f0016153c0bd884313e105ee0468f2506421acc093831b04820e5c93b80e9280603741408953187504f659b8b7d1e422da2072c4d91b150236021813d15fa03940dd808d01ca06ec0c2813d02f608ac63684d92c3e30ba115cc6909b231c20bdc52b01ca06ec0c2813d0456311c63f817b186908ae2a7856b08fa141428388431ec231fa0ddc13d18f6139c631413d808604f4072822b011a061415f82e503760c3e5ae84d916c906ee13b81bb1cda2d4a0ddc1bb16950b962728b5c857f04f40218b4101ca08ac152c74b25b908ae021813d0cf9079eb0f8d24830b0d5437f811d0c9904f63c0813c82f714ac2a78594827b153c09e9513156904f609e80e502f613644e38184837744843538355131a18dc0c5c9ad0de906165648a99030a2af423e8fc70a0e1414ab5418595322264557417b868e14ac09e84e702f638841b98055158a4ecc140950f15c2357209ec0e5011a04f40c28df909c237ac2d7818785ea35220c2c52b01ca02342a784e709b2382c19589c51bb904f6072808d030e061409e408d87021cf4353930b02da258c282808d0e7104f654b813d00a9061e2a79513030d06160c2813d02f5061e072852b0a9e54447e381870e7a4c2c0b685051ede2a520c3c055027a167c54d832b09ba2af209ec741110503a62e68c4281cb03a40728a6081d3010c07280e9147103ce0dd802481d30394295952f01d22b1c55a86fb0b1e20242a78ac929f631d4231856b108621143f892a709265a12074c0e91bf613642728dbd01e63832074c13d030e0d84077927724b204b4af980e903ce37aca018d4881d3504407984d30cc2508c0748164830f361426c84e51ade03cc6c7413d91fe04a64238abc813f220c04f40e5827a14ac0729515031604a44aa83732cca061a072c13d0a5654542a78781040603944aa84d91882319c1a6856b019621141b394bb185d039647f85af01c9080e45b8c7e82b709dc1c440f3a24203cca08413daa2a056a079c7670319015602a809f01e6049c5db86b309aa0b22079c185158a061407941298f0210e204fc09f008614ac09e8127040604a44aa822b0a9e0a9456584eb1556590c4e28ab2854b04f4093809f02522554ace86790086080c115854f0a564be4b4c422b947a28ec29984eb146a0b945194129813e14ac090804309c228ec54d812911ea2a3a101c13d024e027c2958a6514c60d2c27084eb2b3a255452d867905ca1c3452e85dd112104f604f952e81e7) (q (ReplayFast.packedGroup 6 0x24ec615422b83da14ac0dc853f037a010c14283b50fbe21149539281051a08641158c2484330ed4adf8969022202bc10c93d10b8a0852146c1bd037207b41398281050a1f7c1da8207023e1d142a7852b0a7e210c4229277254e4a04a0195b70456215461c876905a50a160f682030a5606f40218c1d18a222ec92e428184e6153c0f682030a5606e429f81bd14ca296c119c3b50ad6211495392810455081e13981ed040614ac0dc81bd050208cc1da852b24ba14fc421884524ee4a9c940822b040d0a060de8a6084e7008c0de8afc83db047c10181b9004606f402181bb184607b44958c6c83db07b42a7852b14c208cc2b58843108a49dc95388e9106a56fa119c8b718a507b6295804315da2be4579834324ba07b4b2141bb837a06e408f8d570375080e0dc8023037a08cc139820312aa0a04142897709d6070a142c52b09d6298c45b8c80850313ac57f42038a56008c0de828115fa080c530428184e608cc08f81bd125613ac6374273846606f40dd42338372047c6ab852b0a7e008c0de84df12aa23fc2a5856b1086211493b8233040e2c02120c0af0c5e2eaa103ca652956320a0dec207037a14ac2a7856b108a4a9c7e3845284334f44b2084850d71081e0de82070372086412084e12a2a14ac2a78abd2a2221bcb214241aa2a2b12116c4e11579081e0de852b037208642a782070a66544c2b58845155e4a9c940853f076a08ae44685ac843354545538219037a06e42a785330e0e544c557822b09be2552115c53f0a5608ccb474219840e06f4275854f2a262b12103c1bd0a9e544c0dc811f1aae2b1a0f6c8c9108906f6011891c837306e4631808d811a06e42738c7a811b06e408f808d11fe1364636408d8372023453081a918fd02360dc802300862bb4292808c8373545455a95150a4a008c0218a390a9e29f4a8895c88353149445b41a396f612dc5b3419f90b2221a0ccc4d91b0905f626c8b5c82870dbc1b58caa824b48b48fc843120b5048609f8298823f008c3e040ed82d6067a070c2f91809037693b889510960892053c12b02d2503a025ce7906f233b4012402383220484025850b0046038405380c901ba04842b484790c960a1c8ec904f01da047c06780b7229a316a08fd3a720f5038606e80a7024203242b4847909f60a1c82784e11561037602581210a16029c2b48479024a038c02580e10346037409083830046215c08f8143012a0264009828f0516518414e894f06521d6c139817d081206320a1c0e30285047e2a480a70a5615ac4228eff09be047a0bec1ed296d050e07081a32315049609085690e3a008c2a48e6702ba051405380dd0a56010c1ac80c907061c04025816708f215ac42284df023e050c1de83bb051e52dc108818d015a0cd43399686823f4a9c021811f0c320bb40de8c2a81bb029c0648121009615a42a08479024a05f41de81990ace03741c1871d274e399c2fd828f08320844b0280ad2d0e109c05d417d8242012c0538541024a13ec0be8199a96e159c38081670da614842438485034e0f0c0c6417d8242010c38e8e670046051426f83de82871c740a18e66824b012c090817d01c2038c0d1812482fb012c0908e6702ba049625986af0d3a24c208fca792a2e3072053c19100962d6c08f80a70242012c0218569040d047e0538121009615a429f8567296e56ec0f6829101ba12cc25883bf090a063206ec11f02ba063a02ac4e100a9029e2b4804300960484a5b852d00460e0c3808167024a0a1c25280dd1cce06a4246817d014e0ed49aa819905ce0a7a0ccc199066a5aa438c95d681bb15a401194b7094a14b41c187010922059c2fd815d037206649e884b308f63ddc06e830483331c543898198824b012c0928120842b575c4114207a96e0d641c1870102ce1cbc25281990372399c2468eff053d06e60a2953883330cd410a916d0535050e0a181612a310496a5b856703320574092811f031d06a64f1847b013d067e29f8521084a1cea0ccc6610cbe08b405d831909664ce41df818c82430644025812116b623320c2c52b0086299c62f8c27028f17c42b541218a92064409081b9125a545462341218a9206442958ac915320d8cb4440778a7e003c006812507821cec0b285170082025403b40f3acc638d441140dda39e477c86d84df055a0eba04fd11b097e473a040d131097e486a02ac4df1b7501366af8d571a55012e025804d00aa0644620405580960134a8a8080809b012c77f8ab518c614ac932835d1a91012e026804300aa064438e809f09ce0374090804b195103760c8871d008603cc54d95151891027e292809f011a055204fc055009a1c74292804301e6027c04680cf229a037204fc147013e0bb417d82e7151d027e021809e81e706444bd835901e504860c8838311c652dc1ac9367014e3bfc03540f387063bfca0880a700d64d9a06ec0431845027e2738a7e809b0644026848f009a2ad2040c191152d0136292804d010202364a895c88103010c0c88a772a2a306a02ac19109b22332026c04d06c615342929688809b149402189512b922a0c78a8c26808714ac04082a1008602e40aa84d916ba0a8402180b909be013404f81a100aa081c040808d0a92055409386ad272606a406e835f0676443a06ecb45167608649e88b3c809b0a8402180b9013e0154040808d0972) (ReplayFast.packedGroup 6 0x45c2a4857b010d02e60c8804c810f008c08b8549009a05540c88055800e4e3c295951112d10136003804d04c2083a026c04d00860d4c0d080b906d6021c44b85750f5e1ecc9539281113a136426f80552c3e5144089811d10f604a4385825905262032094c7a31c3d04762ba88970f66227426c87af254e4a0426f80552c3e0daca28811300860d4c6a48df9136252ec6fd411380860d4c6a08dc91166377202ac043000e37846fe8dbf024e21ec1da9641111a388a026c055010e013408980b3035232dc08e8ccf0a5222da08ec4e1199a366c011411381ee01360268086811b001c6fe877d0119021e537886901c5015602a808701ee32cc318841481ef001c668408781ee001c44b857501aa1ebc3d99281113a021c383852912aa378468089d3258e53ec1a281bb0d961b3c32a870d0e1e1a3441d408781aa15d404392c71bbe374436886c509b2137c0118d411bba37246d58357121e1a942a094670d05021e2ba80071bc101565378aaf01ee2af402a836b010e153c071961f0df629f4546834506e20a1421d40e3800e2b22043c52915320cfcb70405580aa2b1c56280871532355c07b8128810f2abc2938a7d06725b8202ac0f70459001e00387010ad2038c1c08055008656d41a9820b02261c04071805500860e04ada80fd000e045c1058353038205b40b3817f2aba021c08e8843108a4a9c40e818f034a0bcc17a8c02834b2a646bd852b016e125421a88791b09063e5468d2b2bc235020b6c05500861c0407183812b6a03f4003811702da06940c78086834b2ccc3c08d2a831f210c93b940316820bcc57141138226059c2b3955d2b762504ad881a7031e0574ae1818d04f505fe10583530702059caae87012b6a150c321822128b61fdc0d2416d84160d4c1c081b5023a578c4ef955c823f09f408f411d86a606d47aa897f2bc5021e295808681fb0d4c07e811d052651a4aa9872a80ab008c02a811702da34640bf8241124e3382120c05502fe1e0477f8b2682db008c12080e302da015408b84e11a2d09060bf8055000e03dc46685491a0229f4293879a82ff01540038cee81c701540aa811280ab044c02a80e309f63bfc07982ed1abd03ce01180f3022d038e003811302fe0d0c2958023022e15242b4819901c614fc3c18845254e4a042d6896904821c3a0ccc0230332045a0bfc00700aa13ec6cf417d947a036458c40e38a522a644838d7a80ab008c0bf833902260154071817d06ae190c295925d108a2134953880312d20bb448f80af1aba33349598145117105fe0be80071b39038e0bf81130046001c0be8147067203dc466852b00aa15040438845109a4a9c40182ed051e247c15082f92bc2350c65a80e317c10a3e0be8ac4828f03dc46685490a562a6c0a38d7c82ff008c0bf811681c709f4071428d9b0e09763be80228433578465940e3841657e41ab838302ce10b40e1866d01c625fc39183031bb507b61a18a6882fb13840594113800e1f0207bc0150045015602a80070046005446680f38a9214a4062c8bb0ad501560118007002a23341508055159614ac92e8845254e572449f8dff1bc6086426f8dc080ab001c00a84e11199013e1bb80f30cc22872003c023000e09fc1ce899f0046001c13f834f10a6001c011801512aa1524295856b108a0bac011801512aa013c2708d1c809f001c2b480550e82013c23c802304fe478202ac055000e008c1a7827f10a614ac08b8087108a031495392bb127e377a02ac00700460d3c13f885300a903ce105827f069e2044197871680ab008c08b82a100aa05fc2958951043103162708ac4800f064400340b3822e008a003c0b3000e1d042b480eb08f242cc33d8621155e244451c40b3800e013e3a08cdf03d9001e0c8802301660314537834f01e6214c07987090e8a068420a834f06ee0e1c380825d162a001c33d804e81e700543eb8954818b008c059801512aa152429480c5120e0d2c3d18b530ad6211495392811d1205d4399928f015e044431786790ad22f740be40c58a52031451c40b3999e2ddc563804d8a562092016d5a72ae234c2003c11701d619ec26c80071a920bbc5f5400781ee001c5cc82ef192d001e05880b7016602bc24883430a56152415083ab112e0dac00387af09be4a9cadf81110226013437d85d10eda00b440782ef075a350469b83b527a203cc10a8e912605013602682ef1809013ea6982d30dee1bcc9df85e7054e18a4027824f015e03da027c5050a1e520c02784ae81ef03dc46d8cce8407080c6d286c91a610a1693b88950a46060c12b94fa8503361426c8d8e84e7587c691425d882a332c65b42318cb6329a115c36706c234b2106c54d0a5627b20b7c5b702dd03b6076873a812f025c1c842078e4a216a101c4b90a31050e1b08142838705a435e41bd82ce265a0ddc217037902e615080b8821b043433a41b9817e08320d0c2a10341061613e931a82af0ca412e402d805a1d8a08fc3530659032e2978156807700ec1594023804606f4065804315fa153c0c28957108a4a9c1189585023d06160de81b918b5047e49f8c24819706e408f81bd0086032c49581bb18ae308455e85f1064d032e13981bd0372153c0c2836f0a56032c53041b983da08ac4aa828104e6080c295811f037206f4021820711fe25dc0e1828513fa30941788c38850b))))) (q (q (q (ReplayFast.packedGroup 6 0xd840ca896718fe094463e94f10e92051412d87af254e0976ae48dd718c5096e2aa947f0446060406795ad18290946623824f86c222f4b36424184824ecc61a4241832a53c463e940324ee1fecb3680ef18fd08ce0cb8194845b1b8c925420d841a06ea110c5872bb1068e37581a2843346bc88a84c5238d083e93a819880e705a428a851b02d601cc012420d8726009a0fec04b037507b693b89a0839f103402393f283831bac0e041b3843a0e32010c49d03664bac0d3400185ae19bc01086d5000222043e585a4838f0fd440292d9035105160e38145164d071e0468cef06c20cf493d8a7c811b065c0464007800e34fa0e1c0070f9d009e00380268383001c9ac41bd800e27fa0ddc007158106de0038e148353001c27641a7800e13ba0d2c00709e5068e00384f48343001c7024199800e2db20cac00718e5063e0038cc48317001c6ea417f800e37ca0b6c0071aa9059e0038e1282ab001c70b414786de156c1a087af0b7206020a2c00703263442094c1270d6612c2090c3790252042413e9271024104a60948319048e3ac44a6412984fa0424123820b014225c4652933d09ee0c0c0db941b0b7a07f2090c20b16a24aca08ec5e52979044e29e87490af103ce381870500510336066860d01de03cc52889670e862a340e781970512464a079c0ef14dd0336300860d0c0e03bc3a188e501e60334a78804d221a228c14580c9038e103c29688f301d640bc6078112819b03cc30680ef0e86239408e812111be03344aa8651032a0a24653812929ee2f0a094c0d90aa222c441387e104be2f22090c12101e603bc0cb8ca682430474079860d01de239409080d501d604a45ef8509179104a60e7893320fd0486077874315c6073c075867b211d047647280f312ce34ac6af8d41218e0d2c328819511ce2cca089c0b5016e2e12079c0ef2d9e03bc306838705121d0c84d81930cf503be3a180e4809b14f402640e587022cb2071c31728e903160038bfc8173170c0fa86128167001c6ca40ad8aa60d8c37e853701de49dc44a822518ea3cf4a7d84c30fa902360038d1081131b8c8f6407b8dd21bac371924680ef1114a6a405586f24facaa9404d8e920c2a025c00700f5010e1f3808880470ce400ac5551169001e02a811d0046010c00a80b3009a0e74003856900961c1c3ab84e1050220c46ce404b8046010c026839d1b3e14ac02a802300860134025837f27ba02cc2a4839d000e15a41f9856b1086211444a92a71e42063a02ac05500ee0d7419e825a80ef008c026804b06fe4f740038d6080ab008c021804d073a001c6d0404b8046010c026839d0f81012637f81c301f9008e0248077009601340118055032210fc593404980ee012c02a804919dd01de0258d1900ee02340598491009613842cd408d809602b468c80b30a9214ac03b856b011a2112056c04b14f902369538023009602e467795e11a0101de025825d1a0d015602580071a35012e02a804d00460234025827f069e06444568b77009a09fc1b98e248097015405680f301661364011804d0ad2367c176878116ee37ec6af8121028a01dc0d381b9009502b602a808d01e62b1c3188dde811b02cc26f8007015a03140468dbf0a7e14ac05985490465031602a80071c4502b61a1852b0166152402a8007015a038c4838de0815b001c5679511131d015602a8351009a0dcc011827f2682039405984e100aa01340118015000e031429580ad0c8620440c880af12d21e8444a80dd034502b602a80b309c2008c026827f018a082c1b981910159039605984e100aa0134011827f04160d441b981c31ab2064406280ad0c8613fc15b8edf1cf21f72056c20d147618c45aa40558252015405680230166138426c82ed01ca35246cd810d0c623502086c2ed151903961768d5c815b02b402a8129068614ac2a6804d004602cc00a82810a821a946cd80e5037a043408940e5828e18c413980e4828f2a14b0f8a308253015409481470a560dd20a3c0230166137c1ab819921aa1a9431c9467031635ba094c055015a04761b1852b0a9a5a22056c0b309c2008c14680b9028d015605980ad09c2136402a84d909c2152405683430a56013401180c502ce06f4086811d0a821a94089c4b102224b52062c0071c4101562a48129004603146cd878100a9031600380c51b1502b605981550a92136426f81130a560134003802306ae082c0b381450ad6211495389692b7e02bc0888165015a150c05c86430d4636d412780950132072a056c1450a5656fc088816512d202bc02680230386082c1a1800701c639ac6e68dad0d4a02540099687034e02b20b3c00716f1044e27084b9000e37c45668023022602e405b8de482ab153c01180b309b21e0400380550172362a094c0070f02369208ec0071bf9045e06b8a8881ef0f6c26940e5800e2cf46dc8c3f0ae5031600382ed1ac1021eb0f8a84809b02cc0268191009a03dc07281170a92021c0aa8023017214ac0628cce81cb021c0728a6e81ef021c07b40e58a56039208bc08708cd03962a68087009a05542b58845254e08640f64087810e0db4295857e8173001c2b48250810f01340aa80f3010e02e402681550a560ce446840b9809a02e40c880e4822714ac4a8896881cb008c003856904a2369a05cc0b90046045c00380e4810f01340aa852b0046) (q (ReplayFast.packedGroup 6 0x6de1e8818e830310640c0818e8343128c0c741998752063e0c8818f1add065605b946e8323065c003418f82fe2d2c0c1ccff011905fe0c9800682db05b492486df24a905b637286db2495059e37989c30ded05561bc80392b6a03f206cc5072d5903561e496e7078d03161c094ec8167510c0f288608157035c046404f828a08c470f868f1bf1012e0558334800f001c0bf4027870206343b54007811a001c027816d004e1d140b3804b05e20512003c08d01aa055400381a10322013c0b6961f0331001e003818f009e05b40aa8369011a009c06c81b70332156c06280b303064b1c3d786c7254e094421f93df0329031602780c502d906de027816d032202cc062c04b018903660468007031e033c06b95d50331001e00380d90119001e0aa800702fe0644107417f811a035602580b3009e05b4062c2ed0289001e1298006809f2e2c0468eff0332013c062886902a90316046804f01aa059c0138eff033207f40a28741036e4aac665888902fe49dc4bb95ab0341013e06a8167004e07f40a2818f018a05543a081b725561a1444895a924c6065449f8e89002a02bc02740c5831e03540b38eff033207f40a2950905fa031206ac02706e20e1c77f819903fa05140de86d70e8a09440aa853701aa063c106821f087e1e84a87819481ab0d0c11180d5114e24243d792752502195432c954b251e16c49ce86810fe908c634286891bf50146028882a845f177ca06405192de0144b5242258d2a06fc6ec40018bc600020e3c49b038d086e31e85aa8413011c9d441bb8c221aa430b41b5980e2b945e582431735062e182968b05463fa20c0c69707f60fc490b417baa4e21da0b8c2311b41051e25e84bf226d04ce18b95e8824314f431f410da79a01d4a8c40498ab2244a011d4b3078e4a344c64015830202340c58023028a35ec0a38dd1002a01246a0819302f62d4a024c18b011a051c6e880151af604340c58023028a0bcc5ef835d29e2377c29b833d2806155409987af276e4a9c94081112a1e3a2462d80af036a11cc3888dd8802b35ec6ee80491bc2062c19e82f505fe35045ef819306fa2d4c47083611bbe14dc932801518b6048465940498046051419e836328a2227c40182f505fe318448f8d4117be316c65980490241051e046818b1af6051c6ee81711bc204340118145067a0bd42ad8d41116a05341499353196505c66ee8023028a35ec2d782f51a81051e0c5855d011a051c6f087430dee033423b816f82de141c36041478316008c0a287cd1a820bcc5ef835d29e2377c29b833d24ca316c0c98b530b4658dca0b8cb30f421c3413e822e80470a84011824f0315008e0a2818b011a05c46e8820903262d4c1b082fb1bba0be45ef80231b9257243d092772b5651fc65980cf0376091c0a340238436008c659421b831606ec3a488d7028d08261768d4082e30bb43e68d40828f316c19e818b016a03240c982f916a62f7c0c5874912ce37840a387af254e57240b88dc905620ab475986a520aa07cc82141bb8316259c6f083631bbe14dc9328c5b05f204845ef417b867a062c4b38de106de53c46ef817b071106060cb818a821b064c5a940cb86462cb2056d3750bd60cca046c08d1472064c0dd408d8376065c0468a99019606ec0c08ac70e922a64046810d03022b1c0568dd7156902b60568ac9011a57243d09277028f52a411240ad9532023405680cb85f62b12056c1bb011a259c086408d8196023456480ad158a0bd454681452766051a046c1bb032e2a6404681bb032e2a640568ac529be0bd4546408d811a2b1a056c145037653c456380ad0303023454c414790d229ba097c6ad2d49032e54c80ad832e06ea046c537069623041b083892772222c3fd87fd0b6249dc44a92a71d124da401a808d1592156c39494fb044a31d42ed866f0c3a018407f809d106d02361b0834b015a0e243fe92a70ff649dc0468537037623040978abd0aaa500cb008181151a1a644b380cb158904be1a583890ffa14dc9dc867903760d0455a80cb0de62b12056c387011a06ec6658ab5015a2b242af94d3021902360dd808d15921d0c56285370e8e2a6417d8361069623040658389156a1fec3fe834124ee4a9c55e947f0aaa13e2046c53706961c1c0dd88c106de02343a78a99015a2ad466581450712222c3fd87fd02f649dc44a92a7151a089463a94fb1d124da4097813105ba086c04e861d006a095c10440ad95320dbc2ad81bb118214e40a38abd04b60514b2d872929f61b2c05682172cb61ca42ed853706961bec976838911161a343fe861d11d64a9c2d688631d1211fc319842f0fdd02b60568a6084b706ec54c8147157a587c546817b2cd902363928ac70a6e0d2c0dd8753158a096c55a8147157a26743b2961f0cf202344658a8c84b70d2c66592db028a2224940889507324934546425184a202cc0db874b02cd09461288d9d0e92367a128c74f0e9a387a127c1971af50906a5f8e6700ea5074a5b4207ad660fdc1f891c88407081c1018d92846711c4089417b85261fec0bd87fc83db06540f6819315f907b61198c4706c231b42aa819514c2096c61a896704a231fc1438241049e051463e825d03da1e8212ec1950e92097212dc33d0aaa0654a0187af0f624a9c3b98e6b18b6587c63f874311ca313c1e880d7114a11ba128ca61188e) (ReplayFast.packedGroup 6 0x65e02e819d04c2489c8b785df0c3a528c3db87bf0cd623ac96781d503270ecc33f825c80671824305808b26e617040ed803303263f040c790a08327170c2e085bf032601fc03385c30b82063c8b39211005e528a0c9d029205640247f0822f007e205a033c18f242500ce9b985bd0b7e170c2e085a70842019c13a909b23d247348f78a4f23d600fc0198ccc8117022c0c9860b08f6065c2de85bf2896170430481f92d3e530c120936f08f625bc10882d504d6365c141811716b909ae59a8d6327c634b2108d129031e3f420fcc60b01161704087c2d304f2063c8fb408b8326182c23d8197011616fc23b85c30b8218242c38421284607e408793ef0a5a258439c839f11e659fc17d82f5149e3212087c5c10c1210842de838105c609c41948211011e024c0b1816101860094aeb810e83f3424412f90928327182c23d808b0b7a11dc29d85c30b82062439c93ef04d609b40fc95c703260cbe99a87ad08b50cb630594768563178c158432b8656400413c91f28657063c12f900a864f465c13091a485c70b8c4c840e594d603949f740018dba000217ec5e126ae161c17e80170eed0c8e042845725ae188c457431b86c20cf41854319a1fa3f340ef910a8627486480b826123fd0c3e813922504c2483a185c86b02b5012e025852086070c145f4803f20010bf62c483bf08510be6901818f20350bae86f91cd0382479215bc1810aee0adc13c82ea85df4a3caa593df10a10bae807824324410b9613c825f1fe50b8e18b93e88103020426084bd22550b8617084c1097a41c2170d0a5097e41d216eccdf00290b4e804825f201d0b46810828520110b1e56b8bcd17622f0c1a5897c858342a413990a2856f4084139900e851f1b8c37490ba83574164142905a82bf5a94b3a86c28257480490d82612031016e15d812a80873fdc13c91ce8067066c2ef822f0c3a1f143e58585260100be945822e800706ac01790f500060b548a0400382be3f54147915903de090c01790f500b6000c021877b0cd6510c8a0400382be3f541479159048600bc87a805b000600cc8a982b3097e45541fe830485671e7c0d2428f82be3f5401790f522ba50d414781a5105a19ac69d9140851f057c7ea915d038645540c7915303f2117a017c15f1faa0acc0af8fd5051e454c0c7802f22b2100c182428f805e45640af8fd5051e057c7ea802f22b20ffc159c2b322a90a3e13c94c322a900be0af8fd503de0adc42f802f051d0ade0af8fd5051a090a017c15f1faa00bc15b428f85d245040af8fd504860174021415f860a019e160840f080a102c8ac915522a6070486482c70582103c8ac86eb0816454c20291550bae0704864815f21ea0694033828e858f12fc0af90f485830b0423d830485830b048aa827322b2097c8a98f89039e14fc1828437126a256c77782cb058e0502165c55d24cd0b1ea1a946a857f011c15f42c1a8460c142f4915922ba450414281610dbe454c87a893522b616a405942bf8792161ca1142b782ba4322147d44d051d0ace8ae86e303850ac600d82df10fd0a9e7cf943f08c24b5a152d3430d810a8e2e0930482d305ac0b48012853f011c06a429da432097c8ff41d38a72074a14dc35304990a66915825f24290a5e8e2913d05be4952149c3e70be906a61f381a8834b0f9c0d2429187ce0ec2147c3e707a50a361f385fe831f0fdc0c7428587ea063a03fc07f031d0a0e274818e8503138c0c7427f89b6063a13cc3f1031d09ce1f7818e84c30fb40c7425f87d2063a121c3fb031d00b6a55802c828f051c12140b38bb202ca112c353044900060ee800084bb196c711425b81ae0a0a056c12f0159068e1fd81a282531504094422f80c608ba120c4030481083610682d0839f17040e741fd841a5a0a0bed4f103f905ee29b85ac82af0c640ab4167919a355c4aa412f800e0b84192831704f20ccc3a1812f0ac605ec0be825b0bce4efc33392f70c4e059a12dc0070e861bda0bec00706661d0c2b185071382133403a941d019a1bda0bdc00705c20c9419987430ac614e4348848302f505be23784fd08d501c69cb848300e104be00385630e861bdc066816f0e8604bc37b80cd0666179c1708317064258f4309835b11be09e44b394f108ee14ec9f7842b0222448415086d703b61bdc30186f3277e00a433c82c1299a186c313845b015e0574269929f00ae5a3410b825b2b6605f2103c25d05ae0b5483a417d81d62cdc0be820704bb41b4846425b811a19ec2ac8fca840f096c10392e120f9081e56182070f6e41d4335933084b74b8484f42078b762b0c3db87bb0cd6219c00d8635017904be1708325062e0c8413c83330e8644842b188ff04b604bc29d88e50af24fbc0c7825d0dee180c161802903ea06f4a9382070992059212ec74305c20c8418b83330dee03342f386130d560b2a097c8ff0e8609e41708321062e04bc12dc2890dee07cc161412f85c20c5c19082c3025e0b8418b832106661d0ca5783650dee03342f3861303ea063c10394c302c9095e97b82e30e35050600588cd29fe2552076c48313724e5c0a080ec849f12fc25e911e848f446426091d2848744b4260921e84630f7429042238992132c226421f8a72001a107c39f050628ea08ccbc502322e8a0ddc1bb010b021420d818e841b14f40fe41bd800a1b34a6d843724cd))) (q (ReplayFast.packedGroup 6 0xe8c1948701009603dc18e8489020a062207bc3a306520aac380817f27da133426988bf09120b1416740018746064419482ab05a60e643a9806b0e02012c0bf80c52c5e03ac19081b90cee26dc09188bf0002269416780f682470e8c1948517087a4fb45a685e90109000603583a30182064419482ab05a60e643a9804b02fe0314075839d09720dc402980010dc61ba491e400184b60004182406b8246191c962806b07460ca415582d3036a06441cc875302fe0314143812a836b01147268f77064504ae110812b28aa30342c681b480d7064419483a305560b4c1cc87530e02108c45f82010c4a0d6402580a7037e2f1c0358381050e000c110812b28aa30342c687e31759048e0c8832907460aac16983990ea6012c0bf948f1186048c1538017058a08849628395074a2e3407543a58c8e1894962819106520e8c15582d307321d4c150804b02fe0e94143962f06420c5cac3809907523efc83f8e7b21310ea610786e323bd0e9619483a305560b4c1cc928504f50e561cc80330eee53e40c042c5802e26dc16289a4854f0e8c02581231186523c1678025054e03dc4db42a78746012c091948f004a064419482ab05a60e643a98701037e145c06183712bbe52ca0dfc3a3065206260c481be8247048cad295b10592191c21182a6837f0e6419482cf004a133c1eb839f071652cc0424189855605ac958404b86520e8c15582d3073206442e287130ea61c041d2939b0c9e4e0435b948f06a612241ca815d02960b0c0df89a5004a29b40c4804a874b064419483a305560b4c1cc87130ea61c0407643a3802a02341ce862f023b065440d882124ee1eac08e439f86522d321bac37502c206021c5c329071600ca162c2c501d50e760c8817f16820e640bf8b7505ea0e6e3e68b32873305fc194811307322ddc1cc808d0652044c0c88cff1b3d0e66046862f07360e643e9954a87330e6c09781910c5e36841b08398873704bc0bf8b79032205fc5a0862f06c60e6629b888a85e30bc46b182fb1a5d0bc617882ed1b450e5e241837282a7060404286ff065209141dc83d7043629b40a94395865255e21c8c90b00650e3606480a324dd0e0e194884e86ff530403d40a99b0e2f146c082f70f9a3492003c0a9000d0df6480800680af015c00341218242001a01fc03f000d0c8e191800686f7512c003429f853e001a1bbd6af000d0a9e1538006854b0a9400343758afa001a0e9c1d3000d0dcea20800685970b2c003415f82be001a1b8d2d7000d0db6a1f800686d7198c00340d981b2001a06ac0d5000d01460288006815b02b40034369a972001a1b3c841000d08ce11980068197032c00340cd819a001a089c113000d03be0778006809b0134003436591ca001a1afc7f3000d0d56535800686830d0400343518d82001a1a7c8a1000d0d3659680068693246c003434792ce001a1a2c691000d0d0e451800686775a940034339a742001a19ad6eb000d0cce9a1800686634d84003432d8a02001a194c55d000d0c9e2af800686271cfc003430f8ac2001a181c471000d0b963a4800685c71d0c00342d38af2001a168c577000d0b362b88006856f15bc00342af8a7a001a155c53b000d09c6003857703a10316062800681171b140454071800e1574038426d8b0e4fca0f3c1e71b15021e0438a9e84c301bca2241a1882e068212ec1eb03ba442a127c2b7000d00ce30b80330c1d091e2df86f28483090417291c883d307a4001424185ca063c7fa41e983ba07a47f14231a45609e481640a98152028428042118cf602320fccd8d0029013e327804f03f107ee918828523fd07e6914827324910756104963883a30b44121818f241106c683d808c832f3e141218e448047011c0114193a25e1304915414f94920664525412b829e00cc0fd40e585120172045c55306c649aca72407f8c2e00cc9824069809608c202ec24f048d015e29d9414807f179c309920d26f60392019c5c300660c142e085bd0b7e182c2c381db00ae47ec91b91b3007e528c3db866b00ba508c8098d3b01790176019819280af00cc2e185c10b7e182c0d892bf27de1c9412980570116065c0ed805d03ee01fc09587b705ae178cacb405da39e477c03486dd00b9065e8ee81f70625015e0d893ef04a6170c01983050b8216fc30586090b0e169c0ed94230eee530c18184ab00ae09f40ea81d10f8a4b940cb41d5a36e44248dc86dd05b200220e8c1d103aa178c16a9130800342148578001216106c62e18033060a17042df860b0b0e169c0ed819328460b343bb94c3060606c40eb821103f242b444290728423063c7f441f9845e063c80a41d7a32e47f4117909c83631f149729307042e065e0d881af055e5a3482e41938b82182c0c981f70655064e8e5825f239d022e8c4832703ee3fa203fc3050606528c189403380660232033c067205500ce2e0860b00660cb403f8ff1031e468a03fc60b065a00cc2e085872846468c12f91ae80bb4cc416b85e30cde0aaa019c60b08f615dc2c3860b00660b34304808b26e611ec2de85bf2896067423b842b0b8617042d381db00ba01fc0cb830f205240247f0900f0c3a00fca5187b70f7e19ac0eb92cf03261e120cbc42123aa097c8e6407fa3de07dc815405d80f201fc187805d24260984914405d80ba169c0cb916729461edc33593312429) (q (ReplayFast.packedGroup 6 0x31740d6407380c20b94b5e406184ee01849dc8c0a80c34bb4573855b00c20b5416c91a080c30cf457382770615002636b82ad176a2e845d88009177e125c0be92ed177900b686190cb21a2077416a8bb115aa290c5da833d0a620a0c0ba8bbb0f4204bc93b802c807b53e4037801f006a026c020954f02c2058c1428061007a0b44877803529f2058c0b0801f2a9e1f34037809b0082018401e82d1072e064425c849b0dee01ae054806b05fe0bcc6a5406b976a0bd45f6403d850a1f341cb800108ae0c1401e90e680c32054a7c403d89360ab401e9049036646ca01ec1dd029e2f6c5da80b705aa40ea01ad4f9080a000404a840702c2058c0bf84b9007a01ac01a912301fe466416a806505661b8c903403589721bac0d2882d0cd600d48929443233500d62d484b90dd6069441792e525e620cc42f882d0f2e1014146829303ca160c2e99143220a46748c280ff2aaa4204030813501b60c4401a9047046e01ca035d0e32186439437585a90166434201ed4f9080a000404a840702c6007c0b084b9007a01ac37581a51066217c08090d280e7030c06480a506d901ae0b184b902c2007c2038095080a0004873803d8936071c01e81a9105e202c3c982910b4e16ec2d9913522f64ffc15081ca80d301a405d91f880bf01ac12f82852441005e00780170135007e0b084d3011e024c04c80d901a6028c012805f05a2058c1cb82ab0f9a05840bf819100f2257c40a8777073e1bdc1aa85930b0e007c12b8cdf0896033c0398088819f023417582870a1a033c07c87890f1649dc953802d16ba3c5457f40f3816a311a00fc7770b22161c40a801f0c8e2694075827d05d5007e40a86f70eee53041bf895f06aa0aac03c832f2bae2694057801f020e0baa00fc2c9003e03cc0ad87ff0f1a03ec04640f393b20a5c69640d982c2134c04c808f012605843bb834f04d9034e000805f02b20e7a051c48b073d0226375920880e70a14116406ba3ee09cc904405f80be026423b405f811a058c04c809301aa0e5c00a80990856017c0ed800100d607dc0fa830523960664039821704962b0c27b80a3071a1ef41248b0d06ae12e40d386d70dc61ba4327923c80e710ac03581f701922792035c099011e01ac215805f00e650740344073813210ac02f806b011e47e412f941d242d01ae04c842b00be000403582b5016e06aa035c0990856017c0ed806b060a022403940bb84be485a044c42b050a049491791b12152032411782172dd101ce8fe91fb23f2075c900866b0dbe067a035c0990856017c0f88275055232dc0cc91ca80d309cc14291f2809717a4019402382a2591c011817f02a21f34a47800300020ca426984cd27da04b40b0814b01b212240258069089203643a981fd0e2a146c0358385051219a407588d92866055c4948875065501ae224827d0c2e05dc0dd806b0642099c1618225134a52ba035c1fd11b209ec15c93351bb101a63a981fd0e2a0a1c14581f307420b0c190808d00d21944035807316822dd403dc2f5166501ce71c89891b4101ae57e8e3918fd01a6316827b12523864b1c832a8097134c0b082a11fee462473d91de804f3fd48c38e7b23a5008e0bf8151291e000c00083290686134c26681610296122435b82c9004e185ca6d8022804f0d0c19484cd09121adc20994af0cba250c99a80bf2d9a3e7c302802700961ba4044404b841e424c84c81c31f7d008e0f98240802314c418084a080070ca4001801109060dcc01183bd009653141a2404b8676120c1b985cb00460dd41ea80f307ae10041de801102fe0ca41a7814d059e05ac42784270f5a029405d80290d4219cc04683490906087c194907b00964a14034833706b208d40ff8fd31686051416395f105e20d043fe404b8096083c263826a809719ec3f4402389060dcc19d8011065200e41c5829f03a60dd40cb800f001a0734427401186520044b21803901d90046194800382ba4e5a000c32907320e8c0258001090657ecb54833b00720e2c2268163032d0006046801100060e8c000863d0c6e0ca41cc802301a655e44944023873a156406b801100060e8c000834300960e640bf8191025a05840a5814d00460a3c18d8d9c804718f431b86430dfe0aac19487ad1c3201cc290848912520a2c0e481e906362f22008c00307460004321834300960e741cc817f03221f341c894c3025a0584008808d01ae0a3c1958e1929650046046822b0ab20c6c47b80b51891000e19483a305560b4c00087190c86012c1ce839902fe000c008802303f601ac1ba85170dd20dc4b469335158a035c160406b8006012c19483a305560b4c00087190022008c0b087cd073a0e640bf806f2846048c03d8371266a35742ce82068023000c00086ff0746060404281972966088c104400380021bfc1d180032c920604042815304360f5c1dc8a6d0445000e1d180010dfe0ca40b18161012a091410d848913ba0622000c01103220e8c0008641009617242de85c7010a058c16481610b0e508c829828b00061f8c0a2401183220e8c0008641009617242de85c7010a058c164801f07320e74208829d13b24a6c4df40018746064419482ab05a60e643a9806b00021cc407b80c100224fb4269837102c20ee41518180802305fc70c83a3001a0044007863b073217ac3bb866700260ee40c281ba81ef) (ReplayFast.packedGroup 6 0x3612063c289070200da037c02d017e030404380090606076c068806f004a06440b1801f02fe098416d858d006e08fc1908159018d034601680d1001100b60ed802d010e00241ff8fd281a70aac01489b72da9021e0ed800901a6021a067c2ab019d034e18182ab0bd20ffc2e18029019f108c92b846106e1021e004830303b6021c0378401008a007c97d8587039200ec06940878322001400483030556076c04283b5076e0ee4a418f9f0bfa3fe4587807d06a608a44a19415296a11644d4841d005217ac1ea83d9119a19742fc861f06b60a244bc929d018a099caa4812d019e08cc06f80db010e28c206fc0f101b6037c2aa80e927fa1c9c0f340df96561b445a340db867a0e243fd87fd24ee22549fe8f310279033e7fc81db05120314466808d00e32d0c9fe92770ff603c449b8202807708e411b8330806700a44b281c88013076c004954f0075002606c80090066007c01dc0d9001200ea019d4211fce06444668071019e13041428243200d002606c969f0bd200240158032801303640ed80df001103660ed845f03b6036c07685eb01b203dc07c81db01f700b40c540f98b9e536c58783e481ef4eb419481db005a03dc2fe81bc81db03dc076843701b6076c00283350b9e014ca4181c912ca00a407c8329059626e43b840f983221ee40ed8289006e117419282b703b610dc9ab884f2af903b606d81db055603b407b85cf00a6520c0e494db161e21ec4a194b505a60e4c75f8289018a1d4a07bc1db005a3f4a076c1db005a1e1c7e940db83b600b47fc40d98b8e0c7206ac4130655034618180848133130404c409f82c2058c06d80d5013e03442028191003e233423480d90382474425f911c813f036c0c8840b0802058400f809f1199036e06a8191003e233406d942101da474425f8161223903b600f942104e60b448ea40db8322007c466816123be130488d40d5832203540b084b908ca017206cd1c9097e445a06ac01f1199034e042816301a3472c8eb81c121b5033e18c84c1203e46fc0ef917c81930cf449b95cf16f101fe03f83548187162cb2640bd865203b205dc2d103a202d6b4f810e8057007c05a81db04e21bb401594c3021d02d616886f280130db419c80092d3e530c113409d855e0c4c04e92f6816711341e640b1867a51e2038c07104860c62032c065030102a60c88002814b0d2c06b852f0df60dbca559275198e1ebc32b8653254e4a042e8870d0cfe0bba051c0a305fe0bcc54740a395360bdc542409d862e0d32035c19100d602060b0801f0102233204ac5d50bee4c8400d40719f920a147e6403b84e2021201bc28b093e0a22007c00f006e0b4401d4051a95a057a01dc279244900de1689026801f003c01b818f202500de168800f031e409a007c00f007602740388051012a1afc8de82ab245a10dc05e80371fce05042609134806f178c01b84b906521484264913505be006c3e3936d107224e41f190ed299a490a04ac051001e00ec04e80372d3e4a7ca61800d2c72089c1654051807648142f494c3224a5a7c25c8071233600cc36b80bd00a2184c0ed82b10cde482c376920e80a3170c08191630cde077c158400f8076027401b800f08ee47ea007c83d0652025406a800f001a1ddc0e68587078a213c028409d9f2e3d8c2e0813680e300ec802901d0b825a7c94f800d00e24fca01dc0370bde090c8028e4f202600ec81194cd1f86028c1558437017a3fb404e84b9065206f429081e1099222ac7e740a38b961dd41e4800f001a20f40e68382807702f48098e4f0bde00dc337803b055610dc7f6809d09720ca40de852103c2132404c8fce813b05047f384c11f9d00ee3728e4f0bde00dc3668fdd100e12440f0803b1f8620f4194809481331b64047409585fa421a049d01b04f24872047c66f056102262ac81b711365492039c2af25ed01ae00f9420802f005c0bf927e80170174466400986560024195800b00cb058404040638c2e0d9c145404780da1bbc04d402f80ca00bc0ed8063008e0b44a67861702fe0644144828b00d620c41b4948300e6110c0e2407385160a2410585e7026609ec4c1902c80d7082ca6785e70b2e58e4a6d800f001a04ccac9406580ca011a017c047005e01961688298805f011c168804708ee011ca678443017a01942f391c724a608c48338983035e00bc85f40658462460c21081cf10620072031c04704f20b44915406183222332023d21b04f2097c80c920103ee073ca408617068a059c03680808083262463d403d80c64b8201acf9f295e02fc02b401f82c2007c00484d3005b011c0378401013500ae30b82470c89002601e94f900de007c01a809b008200ac3e6954f02c60e5c0b0817f032212e40168009228643dc81f819d00ca03fc16a81390f321e743b087c9013a41e4b0b84f104a645942ef81d8801306440bf816302c2007c1cb80350f9a53e4aa7806f0136010401e802d005612e40048b4300d60a0c24e806114a62eec08a807305aa0b5c8934073833644148238131016202d43ae87b7035901860f581dd2332467c2f4861480130e5caa7802d025e00240f581dd102a4662004c2ad00de026c015954f001201cc5d38bc5059205f433c8bef0a6e0182039c06f013600ac00486d7055a066c03c849d092e01cc522811915ae0c1c0be81150fce1fac5e692e501a2)))) (q (q (ReplayFast.packedGroup 6 0x341e7810f001612fc030837703a9003600684d30322064c466400d802200349664011802e00440c780b5065212e408794bf1f82012c2f48039001600642df8613272e089c4e081db1fe240b436b803d0bc60a841f080a71f8900660c780b50652043c025957909721b5c00580670932069c416866b08ee000c7f8801b2059005eb1c85c1066650c4221801706ee064c0a04017a86258e421b94cf007252fcb4f82cb1cb20232008c477021e012c36b94bf2142002c8048f6b00720aacb4f91a309720ca411395790a424854001847f00360b7c15887c70f9219bc9b68b0d05d216040d380590021002e7748ee72266002c18180192272005c89792cd102a5a7c0068fd10652089c933818f2c7244a200bc3cf002d0066899800b06060a141398243225244bc7e8801f0be5002e01190c500163f4400c91392266007420581c12251008e00581631fa1002e03c8165003244e48998079001644bc0d08e2b227a1b940118e492201008e00c9139226601e400581a11c5644f4897802303de21c2011c019227244cc03c800b03420cd4248885d161a068a00ec01922720a141398243225244bc15f8fd0803344cc23b91330806005e0c8912f227e134c25e88cc80274a7cb4f800d069258e2005d1151fa2090c7e883fd22521bac00c40098dfe165c400837b086e19c42e58521109e23b2003c00703b6000c0618fd2800f000c2c581db03760ee42cc85931f3e520c004828900fa2c3c114820d296a001c942836a8013000c0ed80c31ff1001e2c582ab00762c3c3c382352906116428f955c800b0d2c6cf40038012076c0098003060605fc002841101aa033c2e18795135a001c011803b262a09d2002c0030606004c00481db0b9e014ca418f9f002e06e400580d3003a060404881690c3e076c7cf94830046001494b809f04d217b2011c19103b60a2404f401d8026076c7cf801700a6009c0c880130b9e076c7cf8003002e002c18180d30bce103400e803703610076004819100060c0c155817f0026173c002805303b63e7c1da80170016034ca418601004600ac466840d06b60e1400e8787296a0b4c94292af29ba05940968071014500ae46685e703b60c9cb0280c7064a038c02e810b0165009e173813f02922692005c1db00060c0c00480130b9e2c3c0c8809f1f3e005c0dc94830542014c00582cf119a009c25e91de803b004c0ed94831f3e005c0dc82a100a6000c18181910012103400582cf04ea23340bb86d7004e00b40e181e32321002e269800a802f000c1da801303b63e7ca4180530b9e0c0c0bf819100124c74075820b002e060400e803501ce4ab401596cd005e09bc0198245001500be0b2876f00b500ae10582ab08b20a6c28f8267057652b200ec003060605fc075801303b63e7c00b8009030206443c389b70002190c2f38601119a4b0c942838e802f0aac001830302fe004c0ed80912c161eb422c8787013d000e00980050012076c0018fdb002e520c7cf817f263a03ac07e824f29b6520c0bf81271fb6185c25d805102c9005e02780d48007004c00481db002e000c06a8069005600fc30b8795003a09d412c84408007005c00981910012076c2e780532906536c7cf887b005e010c15286170006093c4668161008a063407240458322076c063809e8087076ca418f9f06a6536c0c887530e1601ac1908181007e00dc021402fa9b6076ca4182ab03220b4c1a48ecf119a185c0324017802600240ed80170b9e014ca4194db1f3e1114221835305a200bc02280331062185c2f6404582fe06440ed803f0cd2093c0aa801f008e233410c81e5028d00be0c880cb049a261c1444017802600240ed802b002e0114017804f85a2043a017c17f0322007c0b18047119a09d41688e55051608dc10a805f017200bc170827f097a13045ae811705ae441a022c00903b600fc168805e802f002401580130322076c00b803f034201140b1809b00aa01b448182d105164d6c66f86f90966013a015c19103b60a2404f8240802f0de401b8274802700ac009809e800f001c93f40138056004c004806303b60c0c00b81db060600fc0c88289003e23340bf803706f2011c13182d103ba0862031c191010100b67fa84bd1ff500ae4c08013032200240168063119a076c181802b0c2d018e0098303001200b425c80ba805b076c18181910b82184c01684d3119a098c0f4802f098212f40ee9106805b0c0c0ed8443086e111430b819105561d7c0f4806305160b4415b815d27461bcc6ec831f0105004e0c880090026007c466802d02c207ac0f290f3228900b60c88013003e23340b0802d04ba077425f91a6805b45ac25f90fc8053064406b8b4080270604181824e80130024181808703b600a401680fb03b60024014802d010e0c0c19683310a22109403785eb010a0dac2c68393051202fc0b180c50c8608f4a1487530dea1f441618295002501be004802903b600b4181806e817f0e4c145406f810a007ca71402d8bd20ffc1968331084626b4a2a4029805a021c014819103b60a2c2c6402d832200a404381db051620540f44029810e002418182ab005a01bc2f489b724ae26b4014830306720db440a80bf018203441eb802501b60e4c0f440db8242147c0ed875303d208ec144845111a503462df837d060620540ed810d032225241738df9030e) (q (ReplayFast.packedGroup 5 0x4ecc59989451e4223341cc9121291e009c00a87f70006008c4c98ae28043004c19e802a802706446ce8013011a005429a80b7168200a40108da106de331c102800502fa0512010c08d083e15640978347119a34aca9280890f62033407a4013811a2d046ce802900423684171812f068e0d9446680131a55008604689b5168252ac93a92c70f5e194c32b92a7250200846cf817d06ce006c0a280f302f23612017c6010ded009608e808c8013005c097835f02260b9415784b50466002c012800902c2043a009c1b700250086046928f0cde0082016c361297a49dc3fd80c88057023494d8b74804f0c54046400f801e00960058075283a0d52007c00f049d008e01289a50142015a005c01706d6002a010d58505dd007618184a880370b946eb4019843e12b200bc19100360cf400c801706522334187832716ea022c5bc401b861e005c5a04019811a005c19488cd061e0c9c5bc8b4100322ddc00d88f11665006e187801716820c9c5bc836300322ddc29b926515fa095458a85150a261414287929d028a332c5ae817b11b90066187801705ca05f40a280192b92375c5ae4019802e0c3c5a08327254e007200bc019064e005c0a18329119a0c3c108947f24ee1fec93a80c902e1006600b8019061e0c9c0a18547057a1cb200cc3271b41005e1948327002e233404680b11b41005e0468329119a0dbc18785050a1e005c01494bd2ae61ebc6ce80191b0a05ec1288dd71b3d006619488cd061e00a4ab98d9d014a00646cf401780360b3400b401d8ffa032200dc01b06522334b0f836f01ae52f44c4957324ee1fecb3685050a1e387c6af8c7d1bf63afc09d80e10289006e19488cd2c3e0dbc37e85470902035ca5e898924ea4b1c3d787b50cae1b2c9538503003a357cae4801a803b4a0419f852f11fa1fb42e8868b0f51006e9d98144802f0ca446680170036084ca74401b8652233400c890505ba010200cc17d028a572406e87a0802f0ca4466850f067a005c0a2812902fa022c6fc401786de0bec0fc832919be01044c481ec8027500c3d8877302de19441aa401180060052007c2d102c2002a003c303000d0036599834716f1001619e800480170034005801f00c2508425f8192801b003404982f9002648d4121901a801b00340e8800b00321304030832909a613449cb8489066a165c03b800f00221dd406c801720423fc42d486df0129005e121917f20c647042da821d0061004600c84c103a205b40088016803340b4121924a802f005c121902b1fc23f1408d8020802f49248bf906321de08740104011a10e036400882432382023c9244011a04240ac04c8ff0801b) (ReplayFast.packedGroup 4 0x47c6d0817124e9001601c802b066e01cc002403986b60dbc39a8da0806f000c05580172ae636841898d9f003a13746c2402d80060644016803585020182016c039005a11dc01a80bd1b0900d61418002805b008400180a905063612009c0ab0ab200b42368309104e1ed400940318152008636b800382fe000a00cc01123ce00c2007c53500161bec01087a10f4e1eac3f8881f112611fc219928f074e19e400c400985a20c0c155800900fe003a019c7010dfe1d4a00bc01706d500c60ca808c805f0814046402d91ce0232015ccc7011900a6a55808c804f57840464021ab0a023200dd5570119004ea5e808c802339ac046400daa1e0232005c0b70119002600b82d28007004c010808d0306002c0fc808d0006060c57e800b18c21ff495393df00122dda005c36306ba0032004c08d0006060c57e800900362de4afa8b5c80070234001836103f2000c00882d1001604b41b080488023004404682ab06a200b2008c08d06c207e2001c38700062de409788cd068e0b8c008800b06ca099405681b7214e03bc1084011811a0d1c599835d03f1000e00b800300222ddc0898367009a00bc23b40118a6e595c9764003811a155c1b182d105ca2ddc12a8b15139a1944001814519962d741768b3302122dc46c6801115c5000e1058b77070e))) (q (ReplayFast.packedGroup 3 0x1b141cd88cc801700040c88b41001600045bc8c790191002e1b1800116f1001e0108191000600045bc8b4101520d0c5ae8b7705ea332c59985af028900160018005006200d2002c003000205fc1418b5c8003060c0c88001002a0094009862f0ca20014012862f083e15640038d85001e367c5db8313028a36841b7802e800f002c29a841f0ab200a4008801b061a126c2498778800300840168191002e0c0c01b803300c202f400f80011b0a001c298802917920034ae4802b188e0514057948f012e577c011402980061e843d59277112600a495c8da10626367a015c0ab001a3a244b48173188e367c0a281110686) (q (ReplayFast.packedGroup 2 0x64317809c800700040018005000e00245ae92b91122498c0064009832200040018007000a002c00488cd12ee01ea004c015083e1544007400780022dda002c19100060004005800506060d0c392800716ee233400e84dd16b90016010800b00120012006c0270029002e0008b7900060644000800b0d8e) (ReplayFast.packedGroup 0 0x2fe06440008b410016000c002833d002a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok39209 : (runProg 6 (evenMask 217) (s39209,get4 s39209 0) p39209).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.H1 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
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
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z535 := (m.lowC 10 0 [11, 8, 14, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z537 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z997 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z998 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1004 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1009 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1171 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1266 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1332 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1367 := (m.upC 26 0 [27, 30, 58] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1415 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1422 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1428 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1434 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1438 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1439 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1472 := (m.upC 28 0 [29, 60] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
  have Z1476 := (m.upC 28 0 [30, 60] (by decide))
  have Z1477 := (m.upC 28 0 [24, 20] (by decide))
  have Z1483 := (m.lowC 28 0 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [29, 30] (by decide))
  have Z1485 := (m.upC 28 1 [29, 24] (by decide))
  have Z1486 := (m.upC 28 1 [29, 20] (by decide))
  have Z1487 := (m.upC 28 1 [29, 12] (by decide))
  have Z1488 := (m.upC 28 1 [29, 60] (by decide))
  have Z1489 := (m.upC 28 1 [30, 24] (by decide))
  have Z1490 := (m.upC 28 1 [30, 20] (by decide))
  have Z1491 := (m.upC 28 1 [30, 12] (by decide))
  have Z1492 := (m.upC 28 1 [30, 60] (by decide))
  have Z1493 := (m.upC 28 1 [24, 20] (by decide))
  have Z1494 := (m.upC 28 1 [24, 12] (by decide))
  have Z1495 := (m.upC 28 1 [24, 60] (by decide))
  have Z1496 := (m.upC 28 1 [20, 12] (by decide))
  have Z1497 := (m.upC 28 1 [20, 60] (by decide))
  have Z1498 := (m.upC 28 1 [12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [29, 30, 24, 20, 12, 60] (by decide))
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
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1567 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1994 := (m.upC 38 0 [34, 46, 54] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2000 := (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2304 := (m.upC 44 0 [46, 60] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [45, 46] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2316 := (m.upC 44 1 [45, 60] (by decide))
  have Z2317 := (m.upC 44 1 [45, 12] (by decide))
  have Z2318 := (m.upC 44 1 [46, 40] (by decide))
  have Z2319 := (m.upC 44 1 [46, 36] (by decide))
  have Z2320 := (m.upC 44 1 [46, 60] (by decide))
  have Z2321 := (m.upC 44 1 [46, 12] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2323 := (m.upC 44 1 [40, 60] (by decide))
  have Z2324 := (m.upC 44 1 [40, 12] (by decide))
  have Z2325 := (m.upC 44 1 [36, 60] (by decide))
  have Z2326 := (m.upC 44 1 [36, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2397 := (m.upC 46 0 [44, 38, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
  have Z2498 := (m.upC 48 0 [50, 16] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2509 := (m.upC 48 1 [49, 32] (by decide))
  have Z2510 := (m.upC 48 1 [49, 16] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2513 := (m.upC 48 1 [50, 32] (by decide))
  have Z2514 := (m.upC 48 1 [50, 16] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [52, 32] (by decide))
  have Z2517 := (m.upC 48 1 [52, 16] (by decide))
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
  have Z2519 := (m.upC 48 1 [56, 16] (by decide))
  have Z2520 := (m.upC 48 1 [32, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
  have Z2523 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2524 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2527 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2529 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2530 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2531 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2532 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2549 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2550 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2551 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2552 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2553 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2554 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2555 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2556 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2557 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2558 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2575 := (m.sepC 50 (by decide))
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2577 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2586 := (m.upC 50 0 [48, 54, 58] (by decide))
  have Z2587 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2589 := (m.upC 50 0 [48, 58, 34] (by decide))
  have Z2590 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2591 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2642 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2644 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2961 := (m.upC 57 0 [59, 49, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2963 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2969 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3055 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3060 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3062 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3068 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3405 := (m.bitC 8 2 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4009 := (m.poolC true [7, 35] [16] 0 0 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4011 := (m.poolC true [7, 35] [32] 0 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4023 := (m.poolC true [7, 41] [32] 0 0 (by decide))
  have Z4027 := (m.poolC true [7, 42] [32] 0 0 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4033 := (m.poolC true [7, 55] [16] 0 0 (by decide))
  have Z4034 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4035 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4039 := (m.poolC true [7, 59] [32] 0 0 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4214 := (m.poolC true [14, 35] [16] 1 0 (by decide))
  have Z4220 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4226 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4228 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4230 := (m.poolC true [14, 42] [16] 1 0 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4232 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4239 := (m.poolC true [14, 55] [32] 0 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [14, 59] [16] 1 0 (by decide))
  have Z4243 := (m.poolC true [14, 59] [32] 0 0 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4274 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4278 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4280 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4297 := (m.poolC true [19, 55] [16] 0 0 (by decide))
  have Z4298 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4299 := (m.poolC true [19, 55] [32] 0 0 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4330 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4342 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4345 := (m.poolC true [21, 42] [16] 0 0 (by decide))
  have Z4346 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4394 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4397 := (m.poolC true [22, 42] [16] 0 0 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4405 := (m.poolC true [22, 55] [16] 0 0 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4409 := (m.poolC true [22, 59] [16] 0 0 (by decide))
  have Z4410 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4423 := (m.poolC true [25, 26] [32] 0 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4430 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4434 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4446 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4448 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4474 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4478 := (m.poolC true [26, 37] [16] 1 0 (by decide))
  have Z4486 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4490 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4491 := (m.poolC true [26, 42] [32] 0 0 (by decide))
  have Z4492 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4502 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4504 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4537 := (m.poolC true [31, 55] [16] 0 0 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4539 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4540 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4594 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4602 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4605 := (m.poolC true [37, 55] [16] 0 0 (by decide))
  have Z4606 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4614 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4618 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4650 := (m.poolC true [41, 42] [16] 1 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4654 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4660 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4662 := (m.poolC true [41, 59] [16] 1 0 (by decide))
  have Z4664 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4668 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4670 := (m.poolC true [41, 62] [16] 1 0 (by decide))
  have Z4677 := (m.poolC true [42, 55] [16] 0 0 (by decide))
  have Z4679 := (m.poolC true [42, 55] [32] 0 0 (by decide))
  have Z4680 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4682 := (m.poolC true [42, 59] [16] 1 0 (by decide))
  have Z4684 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4686 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4688 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4693 := (m.poolC true [47, 55] [16] 0 0 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4695 := (m.poolC true [47, 55] [32] 0 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4710 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4711 := (m.poolC true [55, 59] [32] 0 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4715 := (m.poolC true [55, 61] [32] 0 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [32] 0 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [16] 1 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5935 := (m.poolC false [53] [12, 60] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 23] [12] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [12] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [12] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 39] [12] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 53] [12] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 58] [12] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 63] [12] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6035 := (m.poolC false [5, 9] [60] 0 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6055 := (m.poolC false [5, 23] [60] 0 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 58] [60] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 63] [12] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6116 := (m.poolC false [6, 17] [60] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 23] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6160 := (m.poolC false [6, 57] [60] 0 1 (by decide))
  have Z6164 := (m.poolC false [6, 58] [60] 0 1 (by decide))
  have Z6166 := (m.poolC false [6, 63] [12] 1 0 (by decide))
  have Z6168 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 10] [12] 1 0 (by decide))
  have Z6172 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6180 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6187 := (m.poolC false [9, 23] [60] 0 0 (by decide))
  have Z6188 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6204 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [9, 53] [12] 1 0 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6220 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6240 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6248 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6274 := (m.poolC false [10, 53] [12] 1 0 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6286 := (m.poolC false [10, 58] [12] 1 0 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6290 := (m.poolC false [10, 63] [12] 1 0 (by decide))
  have Z6292 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6388 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 58] [60] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 63] [12] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 39] [12] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 53] [12] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 63] [12] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 33] [12] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 34] [12] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 39] [12] 1 0 (by decide))
  have Z6464 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6470 := (m.poolC false [23, 51] [12] 1 0 (by decide))
  have Z6472 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6474 := (m.poolC false [23, 53] [12] 1 0 (by decide))
  have Z6476 := (m.poolC false [23, 53] [60] 0 1 (by decide))
  have Z6478 := (m.poolC false [23, 54] [12] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6482 := (m.poolC false [23, 57] [12] 1 0 (by decide))
  have Z6484 := (m.poolC false [23, 57] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 58] [12] 1 0 (by decide))
  have Z6488 := (m.poolC false [23, 58] [60] 0 1 (by decide))
  have Z6490 := (m.poolC false [23, 63] [12] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 53] [12] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 63] [12] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 39] [12] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 53] [12] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 63] [12] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [39, 53] [12] 1 0 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [53, 54] [12] 1 0 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6678 := (m.poolC false [53, 57] [12] 1 0 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [53, 58] [12] 1 0 (by decide))
  have Z6683 := (m.poolC false [53, 58] [60] 0 0 (by decide))
  have Z6684 := (m.poolC false [53, 58] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [53, 63] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 63] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 58] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 58] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 63] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 39, 58] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 58, 63] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [6, 9, 18] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 18, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [6, 18, 53] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 18, 54] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 18, 58] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 57] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 58] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 58] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 39, 57] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 39, 58] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 51, 58] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 57, 58] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 57, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 58, 63] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 18, 54] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 63] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [10, 18, 53] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [10, 18, 57] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [10, 18, 58] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 23, 58] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [10, 33, 53] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [10, 33, 58] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 39, 58] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [10, 51, 53] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [10, 51, 58] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [10, 57, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [10, 58, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 58] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 58] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 58, 63] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 58] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 33, 54] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 33, 58] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 34, 58] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 39, 58] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 51, 58] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 58, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 58] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 58] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 51, 58] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 53, 58] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 57, 58] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 58, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 58] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 58, 63] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 54, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 51, 58] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [39, 57, 58] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 58, 63] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [51, 57, 58] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [51, 58, 63] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [53, 58, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [54, 58, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [57, 58, 63] [] 0 0 (by decide))
  intro h14 h24 h28 h39 h40 h44 h56 h64 h72 h76 h80 h83 h92 h103 h108 h120 h123
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u39 := posOk (f:=f) (i:=39) ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mpr h39)
  have u40 := negOk (f:=f) (i:=40) (fun eq => h40 ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u83 := negOk (f:=f) (i:=83) (fun eq => h83 ((cell (p:=z) (x:=18) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u78 := (R u14 Z671 14)
  have u16 := (R u80 Z777 80)
  have u29 := Z1466
  have u93 := Z1467
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u13 := (R u45 (R u29 (R u14 Z628 14) 29) 45)
  have good : Claims4 f s39209 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3618,(R Z6840 u40 40),(R u1 Z3 1)⟩,⟨(R (R Z1040 u83 83) u92 92),(R (R Z4694 u56 56) u120 120),(R (R Z7746 u40 40) u123 123),(R (R Z1040 u83 83) u92 92)⟩,⟨Z1848,Z5411,Z1848,Z1848⟩,⟨Z2662,Z5851,Z2662,Z2662⟩⟩,⟨⟨Z160,Z3857,(R Z7097 u83 83),Z160⟩,⟨Z1232,(R Z4836 u72 72),Z1232,Z1232⟩,⟨(R u45 Z2084 45),Z5507,(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨Z2953,(R Z6098 u64 64),Z2953,Z2953⟩⟩,⟨⟨(R Z429 u13 13),Z4247,(R Z7319 u64 64),(R Z429 u13 13)⟩,⟨(R u28 (R Z1434 u12 12) 28),Z5220,(R u28 (R Z1434 u12 12) 28),(R u28 (R Z1434 u12 12) 28)⟩,⟨(R u45 Z2306 45),(R (R Z5621 u56 56) u120 120),(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨(R u109 (R u93 Z3147 93) 109),Z6386,(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩,⟨⟨(R (R Z747 u13 13) u16 16),Z4458,(R Z7559 u123 123),(R (R Z747 u13 13) u16 16)⟩,⟨(R u93 Z1594 93),Z5315,(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u49 Z2497 49),Z5732,(R u49 Z2497 49),(R u49 Z2497 49)⟩,⟨Z3357,(R Z6598 u64 64),Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3679,(R Z6873 u64 64),(R u65 Z29 65)⟩,⟨(R Z1117 u24 24),Z4728,(R Z7786 u64 64),(R Z1117 u24 24)⟩,⟨(R u45 (R u39 Z1885 39) 45),Z5437,(R u45 (R u39 Z1885 39) 45),(R u45 (R u39 Z1885 39) 45)⟩,⟨(R u113 Z2708 113),(R (R Z5870 u56 56) u120 120),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R u65 Z221 65),(R Z3982 u72 72),(R Z7136 u64 64),(R u65 Z221 65)⟩,⟨Z1307,(R Z4859 u72 72),Z1307,Z1307⟩,⟨Z2161,Z5533,Z2161,Z2161⟩,⟨Z2982,(R Z6166 u64 64),Z2982,Z2982⟩⟩,⟨⟨Z495,(R (R Z4298 u56 56) u120 120),(R (R Z7342 u24 24) u64 64),Z495⟩,⟨(R u93 Z1489 93),Z5240,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u109 Z2328 109),Z5653,(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z3208,(R Z6430 u83 83),Z3208,Z3208⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z4506,(R (R Z7595 u83 83) u123 123),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5340,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2519 113),(R (R Z5749 u56 56) u120 120),(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3451,Z6676,Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3756,(R Z6951 u40 40),(R u65 Z62 65)⟩,⟨Z1138,(R Z4786 u72 72),(R (R (R Z7817 u40 40) u64 64) u123 123),Z1138⟩,⟨Z1961,Z5457,Z1961,Z1961⟩,⟨Z2779,Z5994,Z2779,Z2779⟩⟩,⟨⟨Z292,(R (R (R Z4033 u56 56) u72 72) u120 120),(R Z7176 u24 24),Z292⟩,⟨Z1353,(R (R (R Z4894 u56 56) u72 72) u120 120),Z1353,Z1353⟩,⟨(R u44 Z2199 44),Z5574,(R u44 Z2199 44),(R u44 Z2199 44)⟩,⟨Z2998,Z6216,Z2998,Z2998⟩⟩,⟨⟨(R u76 Z542 76),Z4350,(R (R Z7489 u24 24) u83 83),(R u76 Z542 76)⟩,⟨(R u29 Z1505 29),(R (R Z5264 u56 56) u120 120),(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u109 Z2361 109),(R (R Z5676 u56 56) u120 120),(R u109 Z2361 109),(R u109 Z2361 109)⟩,⟨Z3294,(R Z6474 u24 24),Z3294,Z3294⟩⟩,⟨⟨Z927,Z4550,(R (R Z7622 u64 64) u83 83),Z927⟩,⟨Z1756,Z5363,Z1756,Z1756⟩,⟨(R u113 Z2551 113),Z5786,(R u113 Z2551 113),(R u113 Z2551 113)⟩,⟨Z3496,(R Z6747 u64 64),Z3496,Z3496⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3800,(R (R Z7015 u40 40) u64 64),(R u1 Z99 1)⟩,⟨(R Z1172 u24 24),(R (R (R Z4809 u56 56) u72 72) u120 120),(R Z1172 u24 24),(R Z1172 u24 24)⟩,⟨(R u39 Z1990 39),Z5489,(R u39 Z1990 39),(R u39 Z1990 39)⟩,⟨Z2831,Z6035,Z2831,Z2831⟩⟩,⟨⟨Z340,Z4214,(R Z7249 u40 40),Z340⟩,⟨(R (R Z1407 u83 83) u92 92),Z5203,(R (R Z1407 u83 83) u92 92),(R (R Z1407 u83 83) u92 92)⟩,⟨(R u44 Z2248 44),(R (R Z5594 u56 56) u120 120),(R u44 Z2248 44),(R u44 Z2248 44)⟩,⟨(R u28 Z3061 28),Z6284,(R u28 Z3061 28),(R u28 Z3061 28)⟩⟩,⟨⟨(R u80 (R u76 Z596 76) 80),(R (R Z4408 u56 56) u120 120),(R Z7523 u40 40),(R u80 (R u76 Z596 76) 80)⟩,⟨(R u29 Z1556 29),Z5297,(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u109 Z2412 109),(R (R Z5704 u56 56) u120 120),(R u109 Z2412 109),(R u109 Z2412 109)⟩,⟨Z3319,Z6550,Z3319,Z3319⟩⟩,⟨⟨Z993,Z4652,(R (R (R Z7666 u24 24) u40 40) u64 64),Z993⟩,⟨(R Z1814 u103 103),Z5387,(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨(R u49 Z2589 49),(R (R Z5813 u56 56) u120 120),(R u49 Z2589 49),(R u49 Z2589 49)⟩,⟨Z3543,(R Z6805 u64 64),Z3543,Z3543⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3633,(R Z6847 u64 64),(R u1 Z11 1)⟩,⟨Z1065,Z4704,(R Z7758 u64 64),Z1065⟩,⟨Z1856,Z5416,Z1856,Z1856⟩,⟨Z2669,Z5856,Z2669,Z2669⟩⟩,⟨⟨(R Z165 u12 12),Z3873,(R Z7102 u83 83),(R Z165 u12 12)⟩,⟨(R (R Z1252 u72 72) u120 120),(R Z4842 u72 72),(R (R Z1252 u72 72) u120 120),(R (R Z1252 u72 72) u120 120)⟩,⟨(R u109 Z2121 109),Z5515,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨Z2962,(R Z6118 u83 83),Z2962,Z2962⟩⟩,⟨⟨(R u65 Z446 65),Z4252,(R (R Z7324 u40 40) u83 83),(R u65 Z446 65)⟩,⟨(R u29 Z1468 29),Z5224,(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u109 Z2315 109),Z5635,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨(R Z3179 u64 64),(R Z6398 u64 64),(R Z3179 u64 64),(R Z3179 u64 64)⟩⟩,⟨⟨(R u80 Z758 80),Z4474,(R (R (R Z7570 u24 24) u40 40) u83 83),(R u80 Z758 80)⟩,⟨(R (R (R Z1630 u16 16) u24 24) u64 64),Z5321,(R (R (R Z1630 u16 16) u24 24) u64 64),(R (R (R Z1630 u16 16) u24 24) u64 64)⟩,⟨(R u113 Z2507 113),Z5736,(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3392,(R Z6610 u40 40),Z3392,Z3392⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3715,(R Z6880 u64 64),(R u65 Z34 65)⟩,⟨Z1122,(R Z4769 u72 72),(R Z7795 u64 64),Z1122⟩,⟨(R Z1920 u103 103),Z5443,(R Z1920 u103 103),(R Z1920 u103 103)⟩,⟨(R u113 Z2720 113),Z5960,(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨(R u65 Z233 65),(R Z3998 u72 72),(R Z7146 u40 40),(R u65 Z233 65)⟩,⟨Z1316,(R Z4865 u72 72),Z1316,Z1316⟩,⟨Z2180,Z5539,Z2180,Z2180⟩,⟨Z2986,Z6178,Z2986,Z2986⟩⟩,⟨⟨Z505,Z4310,(R Z7361 u64 64),Z505⟩,⟨(R u93 Z1493 93),Z5246,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u45 Z2332 45),Z5658,(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨(R Z3234 u64 64),(R Z6440 u83 83),(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨Z883,Z4514,(R Z7600 u83 83),Z883⟩,⟨Z1723,Z5346,Z1723,Z1723⟩,⟨(R u49 Z2523 49),Z5754,(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨Z3456,(R Z6683 u123 123),Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3762,(R (R Z6963 u40 40) u83 83),(R u65 Z66 65)⟩,⟨Z1143,(R Z4790 u72 72),(R Z7841 u64 64),Z1143⟩,⟨Z1965,Z5461,Z1965,Z1965⟩,⟨(R Z2783 u120 120),Z6006,(R Z2783 u120 120),(R Z2783 u120 120)⟩⟩,⟨⟨(R (R Z297 u72 72) u78 78),(R Z4038 u72 72),(R Z7203 u24 24),(R (R Z297 u72 72) u78 78)⟩,⟨(R Z1357 u92 92),(R (R (R Z4900 u56 56) u72 72) u120 120),(R Z1357 u92 92),(R Z1357 u92 92)⟩,⟨Z2230,Z5579,Z2230,Z2230⟩,⟨Z3009,(R Z6232 u64 64),Z3009,Z3009⟩⟩,⟨⟨(R u76 Z546 76),Z4362,(R Z7495 u83 83),(R u76 Z546 76)⟩,⟨(R u29 Z1509 29),Z5271,(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u45 Z2383 45),(R (R Z5689 u56 56) u120 120),(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨Z3302,(R Z6482 u24 24),Z3302,Z3302⟩⟩,⟨⟨Z932,Z4588,(R Z7643 u24 24),Z932⟩,⟨Z1761,(R (R Z5369 u56 56) u120 120),Z1761,Z1761⟩,⟨(R u113 Z2555 113),(R (R Z5798 u56 56) u120 120),(R u113 Z2555 113),(R u113 Z2555 113)⟩,⟨Z3505,Z6769,Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3814,(R Z7040 u83 83),(R u1 Z104 1)⟩,⟨Z1183,(R Z4815 u72 72),Z1183,Z1183⟩,⟨(R (R u39 Z1999 39) u40 40),Z5493,(R (R u39 Z1999 39) u40 40),(R (R u39 Z1999 39) u40 40)⟩,⟨(R (R Z2837 u103 103) u120 120),(R Z6052 u83 83),(R (R Z2837 u103 103) u120 120),(R (R Z2837 u103 103) u120 120)⟩⟩,⟨⟨(R (R Z349 u72 72) u103 103),Z4228,(R Z7269 u40 40),(R (R Z349 u72 72) u103 103)⟩,⟨(R (R (R Z1411 u83 83) u92 92) u123 123),Z5207,(R (R (R Z1411 u83 83) u92 92) u123 123),(R (R (R Z1411 u83 83) u92 92) u123 123)⟩,⟨(R u44 Z2256 44),Z5598,(R u44 Z2256 44),(R u44 Z2256 44)⟩,⟨(R u44 (R u28 Z3068 28) 44),(R Z6292 u64 64),(R u44 (R u28 Z3068 28) 44),(R u44 (R u28 Z3068 28) 44)⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z4418,(R Z7531 u40 40),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u29 Z1566 29),Z5301,(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨Z2435,Z5710,Z2435,Z2435⟩,⟨Z3325,(R Z6564 u123 123),Z3325,Z3325⟩⟩,⟨⟨(R u28 Z1003 28),Z4664,(R (R Z7681 u24 24) u64 64),(R u28 Z1003 28)⟩,⟨(R u44 Z1820 44),Z5398,(R u44 Z1820 44),(R u44 Z1820 44)⟩,⟨(R u113 Z2604 113),Z5838,(R u113 Z2604 113),(R u113 Z2604 113)⟩,⟨Z3585,(R (R Z6810 u40 40) u83 83),Z3585,Z3585⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3642,(R Z6857 u40 40),(R u65 Z21 65)⟩,⟨(R u93 Z1082 93),(R (R Z4714 u56 56) u120 120),(R Z7765 u64 64),(R u93 Z1082 93)⟩,⟨(R Z1865 u108 108),Z5425,(R Z1865 u108 108),(R Z1865 u108 108)⟩,⟨(R Z2676 u120 120),Z5861,(R Z2676 u120 120),(R Z2676 u120 120)⟩⟩,⟨⟨(R u76 Z176 76),Z3878,(R Z7108 u24 24),(R u76 Z176 76)⟩,⟨(R u29 Z1266 29),(R Z4847 u72 72),(R u29 Z1266 29),(R u29 Z1266 29)⟩,⟨Z2136,Z5525,Z2136,Z2136⟩,⟨Z2969,Z6130,Z2969,Z2969⟩⟩,⟨⟨Z459,Z4262,(R Z7329 u83 83),Z459⟩,⟨(R u29 Z1476 29),Z5229,(R u29 Z1476 29),(R u29 Z1476 29)⟩,⟨(R u109 Z2319 109),(R (R Z5643 u56 56) u120 120),(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3183,(R Z6410 u83 83),Z3183,Z3183⟩⟩,⟨⟨(R u80 (R u76 Z809 76) 80),Z4490,(R (R (R Z7576 u24 24) u83 83) u123 123),(R u80 (R u76 Z809 76) 80)⟩,⟨(R u80 Z1648 80),Z5325,(R u80 Z1648 80),(R u80 Z1648 80)⟩,⟨(R u113 Z2511 113),Z5740,(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3405,(R (R Z6624 u40 40) u123 123),Z3405,Z3405⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3729,(R Z6893 u40 40),(R u1 Z38 1)⟩,⟨Z1128,(R Z4773 u72 72),(R Z7805 u40 40),Z1128⟩,⟨Z1943,Z5448,Z1943,Z1943⟩,⟨Z2754,Z5974,Z2754,Z2754⟩⟩,⟨⟨(R u14 Z249 14),(R Z4010 u72 72),(R (R Z7150 u40 40) u123 123),(R u14 Z249 14)⟩,⟨(R u28 Z1323 28),(R Z4873 u72 72),(R u28 Z1323 28),(R u28 Z1323 28)⟩,⟨(R Z2185 u108 108),Z5554,(R Z2185 u108 108),(R Z2185 u108 108)⟩,⟨Z2990,(R Z6186 u24 24),Z2990,Z2990⟩⟩,⟨⟨Z529,Z4326,(R (R Z7375 u40 40) u123 123),Z529⟩,⟨(R u93 Z1497 93),Z5253,(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u45 (R u14 Z2336 14) 45),Z5662,(R u45 (R u14 Z2336 14) 45),(R u45 (R u14 Z2336 14) 45)⟩,⟨Z3246,(R Z6454 u24 24),Z3246,Z3246⟩⟩,⟨⟨Z907,Z4534,(R (R Z7606 u40 40) u83 83),Z907⟩,⟨Z1736,Z5352,Z1736,Z1736⟩,⟨(R u49 Z2527 49),Z5771,(R u49 Z2527 49),(R u49 Z2527 49)⟩,⟨Z3464,(R Z6696 u123 123),Z3464,Z3464⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3767,(R Z6976 u24 24),(R u65 Z70 65)⟩,⟨Z1147,(R (R (R Z4795 u56 56) u72 72) u120 120),(R (R Z7848 u64 64) u123 123),Z1147⟩,⟨Z1970,Z5471,Z1970,Z1970⟩,⟨Z2787,Z6016,Z2787,Z2787⟩⟩,⟨⟨Z302,(R Z4046 u72 72),(R Z7217 u83 83),Z302⟩,⟨(R u28 Z1362 28),Z5193,(R u28 Z1362 28),(R u28 Z1362 28)⟩,⟨(R (R Z2238 u108 108) u123 123),(R (R Z5583 u56 56) u120 120),(R (R Z2238 u108 108) u123 123),(R (R Z2238 u108 108) u123 123)⟩,⟨Z3018,(R Z6244 u83 83),Z3018,Z3018⟩⟩,⟨⟨Z551,Z4378,(R (R Z7500 u64 64) u83 83),Z551⟩,⟨(R u93 Z1530 93),Z5280,(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R u45 (R u39 Z2393 39) 45),(R (R Z5694 u56 56) u120 120),(R u45 (R u39 Z2393 39) 45),(R u45 (R u39 Z2393 39) 45)⟩,⟨(R Z3311 u120 120),(R (R Z6490 u24 24) u64 64),(R Z3311 u120 120),(R Z3311 u120 120)⟩⟩,⟨⟨Z957,Z4602,(R Z7654 u24 24),Z957⟩,⟨(R u39 Z1770 39),Z5376,(R u39 Z1770 39),(R u39 Z1770 39)⟩,⟨Z2575,(R (R Z5803 u56 56) u120 120),Z2575,Z2575⟩,⟨Z3527,(R Z6778 u64 64),Z3527,Z3527⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3830,Z7059,(R u65 Z125 65)⟩,⟨(R Z1195 u83 83),(R Z4823 u72 72),(R Z1195 u83 83),(R Z1195 u83 83)⟩,⟨Z2067,Z5498,Z2067,Z2067⟩,⟨(R u113 Z2927 113),Z6068,(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨Z354,Z4234,(R Z7285 u123 123),Z354⟩,⟨(R u28 Z1417 28),Z5211,(R u28 Z1417 28),(R u28 Z1417 28)⟩,⟨(R u44 (R Z2266 u12 12) 44),Z5605,(R u44 (R Z2266 u12 12) 44),(R u44 (R Z2266 u12 12) 44)⟩,⟨(R (R Z3100 u92 92) u123 123),(R Z6356 u24 24),(R (R Z3100 u92 92) u123 123),(R (R Z3100 u92 92) u123 123)⟩⟩,⟨⟨(R (R u14 (R Z692 u13 13) 14) u16 16),Z4430,(R Z7540 u40 40),(R (R u14 (R Z692 u13 13) 14) u16 16)⟩,⟨(R u93 Z1580 93),Z5305,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u80 Z2471 80),Z5714,(R u80 Z2471 80),(R u80 Z2471 80)⟩,⟨Z3331,(R Z6572 u40 40),Z3331,Z3331⟩⟩,⟨⟨Z1027,(R (R Z4677 u56 56) u120 120),(R (R (R Z7687 u24 24) u64 64) u123 123),Z1027⟩,⟨(R u44 Z1827 44),Z5402,(R u44 Z1827 44),(R u44 Z1827 44)⟩,⟨Z2642,Z5842,Z2642,Z2642⟩,⟨Z3593,(R (R Z6817 u64 64) u83 83),Z3593,Z3593⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3651,(R (R Z6861 u40 40) u123 123),(R u65 Z25 65)⟩,⟨Z1101,(R (R Z4719 u56 56) u120 120),(R Z7773 u40 40),Z1101⟩,⟨(R Z1869 u108 108),Z5429,(R Z1869 u108 108),(R Z1869 u108 108)⟩,⟨(R Z2680 u120 120),Z5866,(R Z2680 u120 120),(R Z2680 u120 120)⟩⟩,⟨⟨(R u76 Z187 76),Z3882,(R (R Z7116 u24 24) u123 123),(R u76 Z187 76)⟩,⟨(R u93 Z1292 93),(R (R (R Z4855 u56 56) u72 72) u120 120),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R u44 Z2150 44),Z5529,(R u44 Z2150 44),(R u44 Z2150 44)⟩,⟨Z2975,Z6148,Z2975,Z2975⟩⟩,⟨⟨(R u14 Z478 14),Z4278,(R Z7334 u24 24),(R u14 Z478 14)⟩,⟨(R u93 Z1485 93),Z5233,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u109 Z2323 109),(R (R Z5648 u56 56) u120 120),(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3199,(R (R Z6418 u40 40) u83 83),Z3199,Z3199⟩⟩,⟨⟨(R u80 (R (R Z827 u72 72) u78 78) 80),Z4496,(R Z7591 u83 83),(R u80 (R (R Z827 u72 72) u78 78) 80)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R Z5336 u56 56) u120 120),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2515 113),Z5745,(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3424,Z6664,Z3424,Z3424⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3735,Z6911,(R u1 Z42 1)⟩,⟨Z1134,(R (R (R Z4780 u56 56) u72 72) u120 120),(R (R Z7810 u40 40) u123 123),Z1134⟩,⟨Z1953,Z5452,Z1953,Z1953⟩,⟨Z2769,(R Z5982 u24 24),Z2769,Z2769⟩⟩,⟨⟨Z263,(R Z4022 u72 72),(R Z7165 u123 123),Z263⟩,⟨Z1342,(R Z4887 u72 72),Z1342,Z1342⟩,⟨Z2189,Z5569,Z2189,Z2189⟩,⟨Z2994,Z6200,Z2994,Z2994⟩⟩,⟨⟨(R Z536 u12 12),Z4336,(R Z7387 u64 64),(R Z536 u12 12)⟩,⟨(R u29 Z1501 29),Z5257,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u109 Z2356 109),Z5669,(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨Z3261,(R (R Z6462 u24 24) u40 40),Z3261,Z3261⟩⟩,⟨⟨Z922,(R (R Z4539 u56 56) u120 120),(R (R (R Z7610 u40 40) u83 83) u123 123),Z922⟩,⟨Z1751,(R (R Z5359 u56 56) u120 120),Z1751,Z1751⟩,⟨(R u49 Z2531 49),Z5777,(R u49 Z2531 49),(R u49 Z2531 49)⟩,⟨Z3489,(R Z6719 u24 24),Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3793,(R Z6993 u40 40),(R u1 Z89 1)⟩,⟨Z1165,(R Z4802 u72 72),Z1165,Z1165⟩,⟨Z1974,Z5476,Z1974,Z1974⟩,⟨Z2805,(R Z6026 u64 64),Z2805,Z2805⟩⟩,⟨⟨(R u39 Z310 39),Z4198,(R Z7229 u24 24),(R u39 Z310 39)⟩,⟨(R u28 Z1370 28),Z5198,(R u28 Z1370 28),(R u28 Z1370 28)⟩,⟨(R u44 Z2243 44),Z5589,(R u44 Z2243 44),(R u44 Z2243 44)⟩,⟨Z3054,Z6260,Z3054,Z3054⟩⟩,⟨⟨Z558,Z4397,(R Z7506 u24 24),Z558⟩,⟨(R Z1552 u78 78),Z5292,(R Z1552 u78 78),(R Z1552 u78 78)⟩,⟨(R u45 (R u39 Z2397 39) 45),Z5700,(R u45 (R u39 Z2397 39) 45),(R u45 (R u39 Z2397 39) 45)⟩,⟨(R Z3315 u120 120),(R Z6538 u40 40),(R Z3315 u120 120),(R Z3315 u120 120)⟩⟩,⟨⟨Z962,Z4614,(R (R Z7662 u24 24) u40 40),Z962⟩,⟨Z1801,Z5381,Z1801,Z1801⟩,⟨(R u49 Z2579 49),Z5809,(R u49 Z2579 49),(R u49 Z2579 49)⟩,⟨Z3536,(R Z6798 u40 40),Z3536,Z3536⟩⟩⟩,⟨⟨⟨Z141,Z3850,Z7085,Z141⟩,⟨(R Z1199 u83 83),(R Z4828 u72 72),(R Z1199 u83 83),(R Z1199 u83 83)⟩,⟨(R (R (R Z2080 u72 72) u103 103) u120 120),Z5502,(R (R (R Z2080 u72 72) u103 103) u120 120),(R (R (R Z2080 u72 72) u103 103) u120 120)⟩,⟨Z2946,Z6082,Z2946,Z2946⟩⟩,⟨⟨(R (R (R Z378 u16 16) u24 24) u40 40),Z4242,Z7311,(R (R (R Z378 u16 16) u24 24) u40 40)⟩,⟨(R u28 Z1424 28),Z5216,(R u28 Z1424 28),(R u28 Z1424 28)⟩,⟨(R u45 Z2299 45),Z5614,(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨(R (R Z3104 u92 92) u108 108),Z6368,(R (R Z3104 u92 92) u108 108),(R (R Z3104 u92 92) u108 108)⟩⟩,⟨⟨(R u14 (R Z696 u13 13) 14),Z4448,(R (R Z7544 u40 40) u123 123),(R u14 (R Z696 u13 13) 14)⟩,⟨(R u93 Z1590 93),(R (R Z5309 u56 56) u120 120),(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R Z2482 u108 108),Z5720,(R Z2482 u108 108),(R Z2482 u108 108)⟩,⟨Z3341,Z6584,Z3341,Z3341⟩⟩,⟨⟨(R (R Z1036 u83 83) u92 92),Z4684,(R Z7742 u40 40),(R (R Z1036 u83 83) u92 92)⟩,⟨Z1834,Z5406,Z1834,Z1834⟩,⟨(R Z2651 u56 56),(R (R Z5847 u56 56) u120 120),(R Z2651 u56 56),(R Z2651 u56 56)⟩,⟨Z3613,(R Z6823 u24 24),Z3613,Z3613⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3619,Z6842,(R u1 Z5 1)⟩,⟨(R Z1041 u92 92),(R (R Z4695 u56 56) u120 120),(R (R Z7747 u40 40) u64 64),(R Z1041 u92 92)⟩,⟨Z1850,(R (R Z5412 u56 56) u120 120),Z1850,Z1850⟩,⟨Z2663,Z5852,Z2663,Z2663⟩⟩,⟨⟨(R Z162 u12 12),Z3861,(R Z7098 u83 83),(R Z162 u12 12)⟩,⟨Z1238,(R Z4837 u72 72),Z1238,Z1238⟩,⟨(R u109 Z2110 109),Z5508,(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨Z2958,(R Z6100 u64 64),Z2958,Z2958⟩⟩,⟨⟨(R u65 Z434 65),Z4248,(R (R Z7320 u24 24) u83 83),(R u65 Z434 65)⟩,⟨(R u28 (R Z1437 u12 12) 28),Z5221,(R u28 (R Z1437 u12 12) 28),(R u28 (R Z1437 u12 12) 28)⟩,⟨(R u45 (R Z2312 u13 13) 45),Z5622,(R u45 (R Z2312 u13 13) 45),(R u45 (R Z2312 u13 13) 45)⟩,⟨(R u109 (R u93 Z3150 93) 109),Z6388,(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨(R (R Z748 u13 13) u16 16),Z4462,(R (R Z7566 u64 64) u123 123),(R (R Z748 u13 13) u16 16)⟩,⟨(R u93 Z1595 93),Z5316,(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨(R u49 Z2498 49),Z5733,(R u49 Z2498 49),(R u49 Z2498 49)⟩,⟨Z3359,(R Z6600 u64 64),Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3680,Z6875,(R u65 Z30 65)⟩,⟨(R Z1118 u24 24),Z4730,(R Z7789 u123 123),(R Z1118 u24 24)⟩,⟨(R u109 Z1905 109),(R (R Z5439 u56 56) u120 120),(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨(R u113 Z2713 113),(R (R Z5871 u56 56) u120 120),(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨(R u65 Z226 65),(R Z3988 u72 72),(R Z7137 u40 40),(R u65 Z226 65)⟩,⟨(R u28 Z1309 28),(R Z4861 u72 72),(R u28 Z1309 28),(R u28 Z1309 28)⟩,⟨Z2170,Z5535,Z2170,Z2170⟩,⟨Z2983,(R Z6168 u64 64),Z2983,Z2983⟩⟩,⟨⟨(R u76 Z499 76),(R (R Z4299 u56 56) u120 120),Z7356,(R u76 Z499 76)⟩,⟨(R u93 Z1490 93),Z5241,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨Z2329,Z5654,Z2329,Z2329⟩,⟨Z3209,(R Z6432 u83 83),Z3209,Z3209⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z4508,(R (R Z7596 u64 64) u83 83),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5341,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2520 113),Z5750,(R u113 Z2520 113),(R u113 Z2520 113)⟩,⟨Z3452,Z6678,Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3758,Z6956,(R u65 Z63 65)⟩,⟨Z1139,(R Z4787 u72 72),Z7834,Z1139⟩,⟨Z1962,Z5458,Z1962,Z1962⟩,⟨Z2780,Z5996,Z2780,Z2780⟩⟩,⟨⟨(R (R Z294 u72 72) u78 78),(R (R (R Z4034 u56 56) u72 72) u120 120),Z7178,(R (R Z294 u72 72) u78 78)⟩,⟨(R Z1354 u92 92),(R Z4895 u72 72),(R Z1354 u92 92),(R Z1354 u92 92)⟩,⟨Z2205,Z5576,Z2205,Z2205⟩,⟨Z3000,Z6220,Z3000,Z3000⟩⟩,⟨⟨(R u76 Z543 76),(R (R Z4354 u56 56) u120 120),(R Z7491 u83 83),(R u76 Z543 76)⟩,⟨(R u29 (R u14 Z1506 14) 29),Z5265,(R u29 (R u14 Z1506 14) 29),(R u29 (R u14 Z1506 14) 29)⟩,⟨(R u109 Z2363 109),Z5677,(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨Z3296,(R Z6476 u24 24),Z3296,Z3296⟩⟩,⟨⟨Z929,Z4568,(R (R Z7625 u83 83) u123 123),Z929⟩,⟨Z1758,Z5364,Z1758,Z1758⟩,⟨(R u113 Z2552 113),Z5787,(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨Z3498,Z6759,Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3810,(R Z7026 u64 64),(R u1 Z100 1)⟩,⟨(R Z1173 u24 24),(R Z4810 u72 72),(R Z1173 u24 24),(R Z1173 u24 24)⟩,⟨(R u39 Z1993 39),(R (R Z5490 u56 56) u120 120),(R u39 Z1993 39),(R u39 Z1993 39)⟩,⟨(R (R Z2834 u103 103) u120 120),Z6036,(R (R Z2834 u103 103) u120 120),(R (R Z2834 u103 103) u120 120)⟩⟩,⟨⟨Z343,Z4220,Z7251,Z343⟩,⟨(R (R (R Z1408 u83 83) u92 92) u123 123),(R (R Z5204 u56 56) u120 120),(R (R (R Z1408 u83 83) u92 92) u123 123),(R (R (R Z1408 u83 83) u92 92) u123 123)⟩,⟨(R u44 Z2250 44),Z5595,(R u44 Z2250 44),(R u44 Z2250 44)⟩,⟨(R u44 (R u28 Z3062 28) 44),(R Z6286 u123 123),(R u44 (R u28 Z3062 28) 44),(R u44 (R u28 Z3062 28) 44)⟩⟩,⟨⟨(R u80 (R u76 Z602 76) 80),Z4409,Z7526,(R u80 (R u76 Z602 76) 80)⟩,⟨(R u29 Z1557 29),Z5298,(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u109 Z2420 109),Z5705,(R u109 Z2420 109),(R u109 Z2420 109)⟩,⟨Z3320,Z6552,Z3320,Z3320⟩⟩,⟨⟨(R u28 Z997 28),Z4654,(R (R Z7676 u24 24) u123 123),(R u28 Z997 28)⟩,⟨Z1815,Z5388,Z1815,Z1815⟩,⟨(R u49 Z2590 49),Z5814,(R u49 Z2590 49),(R u49 Z2590 49)⟩,⟨Z3566,(R (R Z6806 u24 24) u83 83),Z3566,Z3566⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3637,(R Z6848 u40 40),(R u1 Z18 1)⟩,⟨(R u93 Z1070 93),Z4706,Z7760,(R u93 Z1070 93)⟩,⟨Z1857,Z5417,Z1857,Z1857⟩,⟨Z2670,(R (R Z5857 u56 56) u120 120),Z2670,Z2670⟩⟩,⟨⟨(R Z166 u12 12),Z3874,(R Z7103 u83 83),(R Z166 u12 12)⟩,⟨(R (R Z1253 u72 72) u120 120),(R Z4843 u72 72),(R (R Z1253 u72 72) u120 120),(R (R Z1253 u72 72) u120 120)⟩,⟨(R u109 Z2122 109),Z5516,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨Z2963,(R Z6120 u83 83),Z2963,Z2963⟩⟩,⟨⟨(R u65 Z447 65),Z4254,(R Z7326 u83 83),(R u65 Z447 65)⟩,⟨(R u29 Z1470 29),Z5225,(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u109 Z2316 109),Z5638,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨(R Z3180 u64 64),(R Z6400 u64 64),(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩,⟨⟨(R u80 Z759 80),Z4476,(R (R Z7572 u24 24) u83 83),(R u80 Z759 80)⟩,⟨(R u80 Z1640 80),Z5322,(R u80 Z1640 80),(R u80 Z1640 80)⟩,⟨(R u113 Z2508 113),Z5737,(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3393,(R Z6612 u40 40),Z3393,Z3393⟩⟩⟩,⟨⟨⟨Z35,Z3716,(R Z6882 u64 64),Z35⟩,⟨Z1124,(R Z4770 u72 72),(R (R Z7796 u64 64) u123 123),Z1124⟩,⟨Z1924,Z5444,Z1924,Z1924⟩,⟨(R u113 Z2726 113),Z5962,(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨(R u65 Z239 65),(R Z4002 u72 72),(R Z7147 u40 40),(R u65 Z239 65)⟩,⟨Z1317,(R Z4866 u72 72),Z1317,Z1317⟩,⟨Z2182,Z5541,Z2182,Z2182⟩,⟨Z2987,Z6180,Z2987,Z2987⟩⟩,⟨⟨(R Z510 u78 78),Z4314,(R Z7362 u40 40),(R Z510 u78 78)⟩,⟨(R u93 Z1494 93),Z5247,(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u45 (R u14 Z2333 14) 45),(R (R Z5659 u56 56) u120 120),(R u45 (R u14 Z2333 14) 45),(R u45 (R u14 Z2333 14) 45)⟩,⟨(R Z3235 u64 64),(R (R Z6444 u83 83) u123 123),(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨Z894,Z4518,(R Z7601 u83 83),Z894⟩,⟨Z1733,Z5347,Z1733,Z1733⟩,⟨(R u49 Z2524 49),(R (R Z5757 u56 56) u120 120),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3458,(R Z6684 u123 123),Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3763,(R (R Z6970 u64 64) u83 83),(R u65 Z67 65)⟩,⟨Z1144,(R Z4792 u72 72),(R (R Z7842 u64 64) u123 123),Z1144⟩,⟨Z1966,Z5463,Z1966,Z1966⟩,⟨(R Z2784 u120 120),Z6008,(R Z2784 u120 120),(R Z2784 u120 120)⟩⟩,⟨⟨(R Z298 u78 78),(R Z4039 u72 72),Z7205,(R Z298 u78 78)⟩,⟨Z1358,(R Z4901 u72 72),Z1358,Z1358⟩,⟨Z2233,Z5580,Z2233,Z2233⟩,⟨Z3011,Z6238,Z3011,Z3011⟩⟩,⟨⟨(R u76 Z547 76),Z4366,(R Z7496 u83 83),(R u76 Z547 76)⟩,⟨(R u29 (R u14 Z1510 14) 29),(R (R Z5273 u56 56) u120 120),(R u29 (R u14 Z1510 14) 29),(R u29 (R u14 Z1510 14) 29)⟩,⟨(R u45 (R u39 Z2384 39) 45),Z5690,(R u45 (R u39 Z2384 39) 45),(R u45 (R u39 Z2384 39) 45)⟩,⟨Z3303,(R Z6484 u24 24),Z3303,Z3303⟩⟩,⟨⟨Z933,Z4594,(R (R Z7644 u24 24) u40 40),Z933⟩,⟨Z1762,Z5370,Z1762,Z1762⟩,⟨(R u113 Z2556 113),Z5799,(R u113 Z2556 113),(R u113 Z2556 113)⟩,⟨Z3506,Z6770,Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3817,(R Z7041 u24 24),(R u65 Z115 65)⟩,⟨Z1184,(R Z4816 u72 72),Z1184,Z1184⟩,⟨(R (R u39 Z2000 39) u40 40),Z5494,(R (R u39 Z2000 39) u40 40),(R (R u39 Z2000 39) u40 40)⟩,⟨(R (R Z2838 u103 103) u120 120),(R Z6054 u24 24),(R (R Z2838 u103 103) u120 120),(R (R Z2838 u103 103) u120 120)⟩⟩,⟨⟨(R (R Z350 u72 72) u103 103),Z4230,(R (R Z7271 u40 40) u64 64),(R (R Z350 u72 72) u103 103)⟩,⟨(R (R Z1412 u83 83) u123 123),Z5208,(R (R Z1412 u83 83) u123 123),(R (R Z1412 u83 83) u123 123)⟩,⟨(R u44 Z2259 44),Z5601,(R u44 Z2259 44),(R u44 Z2259 44)⟩,⟨(R u44 (R u28 Z3072 28) 44),(R Z6350 u83 83),(R u44 (R u28 Z3072 28) 44),(R u44 (R u28 Z3072 28) 44)⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z4422,Z7533,(R u109 (R u93 Z664 93) 109)⟩,⟨(R u29 Z1567 29),Z5302,(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R (R (R Z2459 u16 16) u40 40) u64 64),Z5711,(R (R (R Z2459 u16 16) u40 40) u64 64),(R (R (R Z2459 u16 16) u40 40) u64 64)⟩,⟨Z3326,(R Z6566 u64 64),Z3326,Z3326⟩⟩,⟨⟨(R u28 Z1004 28),Z4666,(R (R Z7684 u24 24) u64 64),(R u28 Z1004 28)⟩,⟨Z1821,(R (R Z5399 u56 56) u120 120),Z1821,Z1821⟩,⟨(R u113 Z2613 113),(R (R Z5839 u56 56) u120 120),(R u113 Z2613 113),(R u113 Z2613 113)⟩,⟨Z3586,(R Z6812 u83 83),Z3586,Z3586⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3644,(R Z6858 u40 40),(R u65 Z22 65)⟩,⟨(R u93 Z1083 93),(R (R Z4715 u56 56) u120 120),(R Z7767 u64 64),(R u93 Z1083 93)⟩,⟨(R Z1866 u108 108),Z5426,(R Z1866 u108 108),(R Z1866 u108 108)⟩,⟨(R Z2677 u120 120),(R (R Z5863 u56 56) u120 120),(R Z2677 u120 120),(R Z2677 u120 120)⟩⟩,⟨⟨(R u76 Z181 76),Z3879,(R Z7109 u24 24),(R u76 Z181 76)⟩,⟨(R u93 Z1281 93),(R Z4849 u72 72),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R u44 Z2140 44),Z5526,(R u44 Z2140 44),(R u44 Z2140 44)⟩,⟨Z2970,Z6136,Z2970,Z2970⟩⟩,⟨⟨(R u14 Z465 14),Z4266,(R (R Z7330 u83 83) u123 123),(R u14 Z465 14)⟩,⟨(R u29 Z1477 29),Z5230,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u109 Z2320 109),Z5645,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3195,(R Z6412 u83 83),Z3195,Z3195⟩⟩,⟨⟨(R u80 (R u76 Z810 76) 80),Z4491,(R (R (R Z7577 u24 24) u64 64) u83 83),(R u80 (R u76 Z810 76) 80)⟩,⟨(R u80 Z1652 80),Z5326,(R u80 Z1652 80),(R u80 Z1652 80)⟩,⟨(R u113 Z2512 113),Z5742,(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3413,(R (R Z6628 u40 40) u64 64),Z3413,Z3413⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3730,Z6903,(R u1 Z39 1)⟩,⟨Z1131,(R Z4774 u72 72),(R (R Z7806 u40 40) u123 123),Z1131⟩,⟨(R Z1946 u40 40),Z5449,(R Z1946 u40 40),(R Z1946 u40 40)⟩,⟨(R Z2757 u56 56),Z5976,(R Z2757 u56 56),(R Z2757 u56 56)⟩⟩,⟨⟨(R u14 Z258 14),(R Z4011 u72 72),(R (R Z7151 u40 40) u64 64),(R u14 Z258 14)⟩,⟨Z1327,(R Z4874 u72 72),Z1327,Z1327⟩,⟨(R Z2186 u108 108),(R (R Z5555 u56 56) u120 120),(R Z2186 u108 108),(R Z2186 u108 108)⟩,⟨Z2991,(R Z6187 u24 24),Z2991,Z2991⟩⟩,⟨⟨Z531,Z4330,(R (R Z7376 u40 40) u64 64),Z531⟩,⟨(R u93 Z1498 93),(R (R Z5254 u56 56) u120 120),(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u45 Z2337 45),Z5665,(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨(R Z3258 u123 123),(R Z6456 u24 24),(R Z3258 u123 123),(R Z3258 u123 123)⟩⟩,⟨⟨Z908,Z4536,(R (R Z7607 u40 40) u83 83),Z908⟩,⟨Z1737,Z5353,Z1737,Z1737⟩,⟨(R u49 Z2528 49),Z5772,(R u49 Z2528 49),(R u49 Z2528 49)⟩,⟨Z3465,(R Z6704 u123 123),Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3769,(R Z6977 u24 24),(R u65 Z71 65)⟩,⟨Z1148,(R Z4796 u72 72),(R (R Z7851 u64 64) u123 123),Z1148⟩,⟨Z1971,Z5472,Z1971,Z1971⟩,⟨(R u39 Z2801 39),Z6020,(R u39 Z2801 39),(R u39 Z2801 39)⟩⟩,⟨⟨Z305,Z4190,(R (R Z7219 u40 40) u83 83),Z305⟩,⟨(R u28 Z1367 28),Z5194,(R u28 Z1367 28),(R u28 Z1367 28)⟩,⟨(R (R Z2239 u108 108) u123 123),Z5586,(R (R Z2239 u108 108) u123 123),(R (R Z2239 u108 108) u123 123)⟩,⟨Z3021,(R Z6246 u24 24),Z3021,Z3021⟩⟩,⟨⟨Z554,Z4380,(R Z7502 u24 24),Z554⟩,⟨(R u93 Z1531 93),(R (R Z5281 u56 56) u120 120),(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u45 Z2394 45),Z5695,(R u45 Z2394 45),(R u45 Z2394 45)⟩,⟨(R Z3312 u120 120),(R (R Z6492 u24 24) u64 64),(R Z3312 u120 120),(R Z3312 u120 120)⟩⟩,⟨⟨Z958,(R (R Z4605 u56 56) u120 120),(R (R Z7658 u24 24) u123 123),Z958⟩,⟨Z1789,(R (R Z5378 u56 56) u120 120),Z1789,Z1789⟩,⟨(R u49 Z2576 49),Z5806,(R u49 Z2576 49),(R u49 Z2576 49)⟩,⟨Z3528,(R Z6793 u83 83),Z3528,Z3528⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3843,(R Z7060 u40 40),(R u65 Z127 65)⟩,⟨(R Z1196 u83 83),(R Z4825 u72 72),(R Z1196 u83 83),(R Z1196 u83 83)⟩,⟨(R (R Z2077 u103 103) u120 120),(R (R Z5499 u56 56) u120 120),(R (R Z2077 u103 103) u120 120),(R (R Z2077 u103 103) u120 120)⟩,⟨(R u113 Z2928 113),(R Z6070 u40 40),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R (R Z374 u16 16) u24 24),(R (R Z4238 u56 56) u120 120),(R Z7307 u83 83),(R (R Z374 u16 16) u24 24)⟩,⟨(R u28 Z1418 28),Z5212,(R u28 Z1418 28),(R u28 Z1418 28)⟩,⟨(R u44 (R Z2267 u12 12) 44),Z5606,(R u44 (R Z2267 u12 12) 44),(R u44 (R Z2267 u12 12) 44)⟩,⟨(R (R (R Z3101 u92 92) u108 108) u123 123),Z6362,(R (R (R Z3101 u92 92) u108 108) u123 123),(R (R (R Z3101 u92 92) u108 108) u123 123)⟩⟩,⟨⟨(R (R u14 (R Z693 u13 13) 14) u16 16),Z4434,(R Z7541 u40 40),(R (R u14 (R Z693 u13 13) 14) u16 16)⟩,⟨(R u93 Z1581 93),Z5306,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u80 Z2476 80),Z5715,(R u80 Z2476 80),(R u80 Z2476 80)⟩,⟨Z3335,Z6578,Z3335,Z3335⟩⟩,⟨⟨Z1028,(R (R Z4679 u56 56) u120 120),(R Z7733 u40 40),Z1028⟩,⟨Z1828,Z5403,Z1828,Z1828⟩,⟨Z2644,(R (R Z5843 u56 56) u120 120),Z2644,Z2644⟩,⟨Z3594,(R Z6819 u24 24),Z3594,Z3594⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3671,(R (R Z6862 u40 40) u64 64),(R u65 Z26 65)⟩,⟨Z1105,Z4722,(R (R Z7774 u40 40) u123 123),Z1105⟩,⟨(R Z1870 u108 108),Z5432,(R Z1870 u108 108),(R Z1870 u108 108)⟩,⟨Z2681,Z5867,Z2681,Z2681⟩⟩,⟨⟨(R Z190 u72 72),Z3884,(R (R Z7117 u24 24) u64 64),(R Z190 u72 72)⟩,⟨(R u93 Z1293 93),(R Z4856 u72 72),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R u44 Z2151 44),Z5530,(R u44 Z2151 44),(R u44 Z2151 44)⟩,⟨Z2976,Z6150,Z2976,Z2976⟩⟩,⟨⟨(R Z483 u12 12),Z4280,(R (R Z7335 u24 24) u40 40),(R Z483 u12 12)⟩,⟨(R u93 Z1486 93),Z5234,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u109 Z2324 109),(R (R Z5649 u56 56) u120 120),(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3205,(R (R Z6420 u40 40) u83 83),Z3205,Z3205⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R (R Z4498 u56 56) u120 120),(R Z7592 u83 83),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5337,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2516 113),Z5746,(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3427,(R Z6668 u123 123),Z3427,Z3427⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3738,(R Z6924 u40 40),(R u1 Z43 1)⟩,⟨Z1135,(R Z4781 u72 72),(R (R Z7814 u40 40) u64 64),Z1135⟩,⟨Z1954,Z5453,Z1954,Z1954⟩,⟨Z2770,(R Z5984 u24 24),Z2770,Z2770⟩⟩,⟨⟨(R u14 Z267 14),(R Z4023 u72 72),(R Z7170 u123 123),(R u14 Z267 14)⟩,⟨Z1343,(R Z4888 u72 72),Z1343,Z1343⟩,⟨(R u44 Z2191 44),Z5571,(R u44 Z2191 44),(R u44 Z2191 44)⟩,⟨Z2995,(R Z6204 u40 40),Z2995,Z2995⟩⟩,⟨⟨(R Z537 u12 12),Z4342,(R Z7390 u123 123),(R Z537 u12 12)⟩,⟨(R u29 Z1502 29),Z5258,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u109 Z2357 109),Z5671,(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨(R Z3263 u123 123),(R (R Z6464 u24 24) u40 40),(R Z3263 u123 123),(R Z3263 u123 123)⟩⟩,⟨⟨Z923,(R (R Z4540 u56 56) u120 120),(R (R (R Z7611 u40 40) u64 64) u83 83),Z923⟩,⟨Z1752,Z5360,Z1752,Z1752⟩,⟨(R u49 Z2532 49),(R (R Z5783 u56 56) u120 120),(R u49 Z2532 49),(R u49 Z2532 49)⟩,⟨Z3491,(R Z6723 u40 40),Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3794,(R Z7010 u40 40),(R u1 Z90 1)⟩,⟨Z1167,(R Z4803 u72 72),Z1167,Z1167⟩,⟨Z1975,(R (R Z5477 u56 56) u120 120),Z1975,Z1975⟩,⟨(R u39 Z2807 39),(R Z6028 u64 64),(R u39 Z2807 39),(R u39 Z2807 39)⟩⟩,⟨⟨(R u39 Z315 39),Z4202,(R (R Z7230 u24 24) u40 40),(R u39 Z315 39)⟩,⟨Z1374,Z5199,Z1374,Z1374⟩,⟨(R u44 Z2244 44),Z5591,(R u44 Z2244 44),(R u44 Z2244 44)⟩,⟨(R u44 Z3055 44),(R Z6264 u40 40),(R u44 Z3055 44),(R u44 Z3055 44)⟩⟩,⟨⟨Z564,Z4402,(R Z7507 u24 24),Z564⟩,⟨Z1553,Z5293,Z1553,Z1553⟩,⟨(R u45 Z2398 45),Z5701,(R u45 Z2398 45),(R u45 Z2398 45)⟩,⟨(R Z3316 u120 120),(R Z6540 u40 40),(R Z3316 u120 120),(R Z3316 u120 120)⟩⟩,⟨⟨Z989,Z4616,(R (R Z7663 u24 24) u40 40),Z989⟩,⟨Z1811,Z5383,Z1811,Z1811⟩,⟨(R u49 Z2586 49),Z5810,(R u49 Z2586 49),(R u49 Z2586 49)⟩,⟨Z3538,Z6800,Z3538,Z3538⟩⟩⟩,⟨⟨⟨Z147,Z3854,(R Z7087 u40 40),Z147⟩,⟨(R Z1200 u83 83),(R Z4831 u72 72),(R Z1200 u83 83),(R Z1200 u83 83)⟩,⟨(R (R (R Z2081 u72 72) u103 103) u120 120),(R (R Z5503 u56 56) u120 120),(R (R (R Z2081 u72 72) u103 103) u120 120),(R (R (R Z2081 u72 72) u103 103) u120 120)⟩,⟨Z2947,Z6084,Z2947,Z2947⟩⟩,⟨⟨(R (R (R Z379 u16 16) u24 24) u40 40),Z4243,(R Z7312 u40 40),(R (R (R Z379 u16 16) u24 24) u40 40)⟩,⟨(R u28 Z1426 28),Z5217,(R u28 Z1426 28),(R u28 Z1426 28)⟩,⟨(R u45 Z2300 45),Z5616,(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨(R u45 (R u29 Z3115 29) 45),Z6378,(R u45 (R u29 Z3115 29) 45),(R u45 (R u29 Z3115 29) 45)⟩⟩,⟨⟨Z724,Z4450,Z7552,Z724⟩,⟨(R u93 Z1591 93),Z5311,(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u49 Z2490 49),(R (R Z5721 u56 56) u120 120),(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3351,Z6588,Z3351,Z3351⟩⟩,⟨⟨(R (R Z1037 u83 83) u92 92),Z4686,(R Z7743 u40 40),(R (R Z1037 u83 83) u92 92)⟩,⟨(R u44 Z1838 44),Z5407,(R u44 Z1838 44),(R u44 Z1838 44)⟩,⟨Z2652,(R (R Z5848 u56 56) u120 120),Z2652,Z2652⟩,⟨Z3614,(R (R Z6827 u24 24) u123 123),Z3614,Z3614⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3620,Z6843,(R u1 Z9 1)⟩,⟨Z1042,(R (R Z4696 u56 56) u120 120),Z7754,Z1042⟩,⟨Z1851,(R (R Z5413 u56 56) u120 120),Z1851,Z1851⟩,⟨Z2664,(R (R Z5853 u56 56) u120 120),Z2664,Z2664⟩⟩,⟨⟨(R Z163 u12 12),Z3866,(R (R Z7099 u40 40) u83 83),(R Z163 u12 12)⟩,⟨(R (R Z1250 u72 72) u120 120),(R Z4838 u72 72),(R (R Z1250 u72 72) u120 120),(R (R Z1250 u72 72) u120 120)⟩,⟨(R u109 Z2115 109),Z5509,(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨Z2959,Z6114,Z2959,Z2959⟩⟩,⟨⟨(R u65 Z440 65),Z4250,(R Z7322 u83 83),(R u65 Z440 65)⟩,⟨(R u28 (R Z1438 u12 12) 28),Z5222,(R u28 (R Z1438 u12 12) 28),(R u28 (R Z1438 u12 12) 28)⟩,⟨(R u109 Z2313 109),Z5633,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨(R u109 (R u93 Z3151 93) 109),Z6392,(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨(R u80 Z755 80),Z4466,(R (R Z7568 u24 24) u83 83),(R u80 Z755 80)⟩,⟨Z1604,Z5318,Z1604,Z1604⟩,⟨(R u49 Z2505 49),(R (R Z5734 u56 56) u120 120),(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3373,(R Z6606 u40 40),Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3684,(R Z6876 u123 123),(R u65 Z31 65)⟩,⟨(R Z1119 u24 24),Z4732,(R Z7790 u64 64),(R Z1119 u24 24)⟩,⟨(R u109 Z1906 109),Z5441,(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨(R u113 Z2714 113),Z5935,(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨(R u65 Z227 65),(R Z3990 u72 72),(R Z7143 u123 123),(R u65 Z227 65)⟩,⟨(R u28 Z1310 28),(R Z4862 u72 72),(R u28 Z1310 28),(R u28 Z1310 28)⟩,⟨Z2171,Z5537,Z2171,Z2171⟩,⟨Z2984,Z6170,Z2984,Z2984⟩⟩,⟨⟨(R u76 Z500 76),(R (R Z4300 u56 56) u120 120),Z7357,(R u76 Z500 76)⟩,⟨(R u93 Z1491 93),Z5242,(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u45 Z2330 45),Z5656,(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨Z3211,(R Z6434 u83 83),Z3211,Z3211⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z4510,(R (R Z7597 u40 40) u83 83),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5342,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2521 113),Z5751,(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨Z3454,Z6680,Z3454,Z3454⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3759,(R (R Z6959 u24 24) u83 83),(R u65 Z64 65)⟩,⟨Z1140,(R Z4788 u72 72),(R Z7835 u123 123),Z1140⟩,⟨Z1963,Z5459,Z1963,Z1963⟩,⟨(R Z2781 u120 120),(R Z5998 u40 40),(R Z2781 u120 120),(R Z2781 u120 120)⟩⟩,⟨⟨(R (R Z295 u72 72) u78 78),(R (R (R Z4035 u56 56) u72 72) u120 120),(R Z7187 u64 64),(R (R Z295 u72 72) u78 78)⟩,⟨(R Z1355 u92 92),(R (R (R Z4898 u56 56) u72 72) u120 120),(R Z1355 u92 92),(R Z1355 u92 92)⟩,⟨Z2209,(R (R Z5577 u56 56) u120 120),Z2209,Z2209⟩,⟨Z3005,Z6224,Z3005,Z3005⟩⟩,⟨⟨(R u76 Z544 76),(R (R Z4356 u56 56) u120 120),(R Z7492 u83 83),(R u76 Z544 76)⟩,⟨(R u29 Z1507 29),Z5266,(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R Z2381 u78 78),Z5678,(R Z2381 u78 78),(R Z2381 u78 78)⟩,⟨Z3297,(R Z6478 u24 24),Z3297,Z3297⟩⟩,⟨⟨Z930,(R (R Z4576 u56 56) u120 120),(R (R Z7631 u64 64) u83 83),Z930⟩,⟨Z1759,Z5366,Z1759,Z1759⟩,⟨(R u113 Z2553 113),Z5788,(R u113 Z2553 113),(R u113 Z2553 113)⟩,⟨Z3500,(R Z6763 u64 64),Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3811,(R Z7029 u123 123),(R u1 Z102 1)⟩,⟨Z1177,(R Z4811 u72 72),Z1177,Z1177⟩,⟨(R u39 Z1994 39),Z5491,(R u39 Z1994 39),(R u39 Z1994 39)⟩,⟨(R Z2835 u120 120),Z6046,(R Z2835 u120 120),(R Z2835 u120 120)⟩⟩,⟨⟨(R Z347 u72 72),Z4226,Z7252,(R Z347 u72 72)⟩,⟨(R (R Z1409 u92 92) u123 123),Z5205,(R (R Z1409 u92 92) u123 123),(R (R Z1409 u92 92) u123 123)⟩,⟨(R u44 Z2253 44),Z5596,(R u44 Z2253 44),(R u44 Z2253 44)⟩,⟨(R u44 Z3066 44),(R Z6288 u123 123),(R u44 Z3066 44),(R u44 Z3066 44)⟩⟩,⟨⟨(R (R (R u76 Z615 76) u92 92) u108 108),Z4410,Z7527,(R (R (R u76 Z615 76) u92 92) u108 108)⟩,⟨(R u29 Z1564 29),(R (R Z5299 u56 56) u120 120),(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u109 Z2421 109),Z5707,(R u109 Z2421 109),(R u109 Z2421 109)⟩,⟨Z3323,Z6556,Z3323,Z3323⟩⟩,⟨⟨(R u28 Z998 28),(R (R Z4660 u56 56) u120 120),(R (R Z7677 u24 24) u64 64),(R u28 Z998 28)⟩,⟨(R Z1817 u103 103),Z5389,(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u49 Z2591 49),Z5815,(R u49 Z2591 49),(R u49 Z2591 49)⟩,⟨Z3581,(R Z6808 u83 83),Z3581,Z3581⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3639,Z6850,(R u65 Z19 65)⟩,⟨(R u93 Z1076 93),(R (R Z4710 u56 56) u120 120),(R Z7761 u123 123),(R u93 Z1076 93)⟩,⟨Z1860,Z5420,Z1860,Z1860⟩,⟨Z2674,(R (R Z5858 u56 56) u120 120),Z2674,Z2674⟩⟩,⟨⟨(R Z167 u12 12),Z3875,(R (R Z7105 u83 83) u123 123),(R Z167 u12 12)⟩,⟨Z1254,(R (R (R Z4845 u56 56) u72 72) u120 120),Z1254,Z1254⟩,⟨(R u109 Z2128 109),(R (R Z5517 u56 56) u120 120),(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨Z2964,(R Z6122 u24 24),Z2964,Z2964⟩⟩,⟨⟨(R u65 Z452 65),Z4258,(R Z7327 u83 83),(R u65 Z452 65)⟩,⟨(R u29 Z1472 29),Z5226,(R u29 Z1472 29),(R u29 Z1472 29)⟩,⟨(R u109 Z2317 109),(R (R Z5639 u56 56) u120 120),(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨(R Z3181 u64 64),(R (R Z6402 u24 24) u83 83),(R Z3181 u64 64),(R Z3181 u64 64)⟩⟩,⟨⟨Z767,Z4478,(R (R Z7574 u24 24) u83 83),Z767⟩,⟨(R u80 Z1642 80),(R (R Z5323 u56 56) u120 120),(R u80 Z1642 80),(R u80 Z1642 80)⟩,⟨(R u113 Z2509 113),Z5738,(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3395,(R Z6616 u40 40),Z3395,Z3395⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3725,(R (R Z6883 u64 64) u123 123),(R u1 Z36 1)⟩,⟨Z1125,(R Z4771 u72 72),(R Z7803 u40 40),Z1125⟩,⟨Z1931,Z5445,Z1931,Z1931⟩,⟨Z2731,Z5964,Z2731,Z2731⟩⟩,⟨⟨Z244,(R Z4006 u72 72),(R Z7148 u40 40),Z244⟩,⟨(R u28 Z1321 28),(R Z4869 u72 72),(R u28 Z1321 28),(R u28 Z1321 28)⟩,⟨(R Z2183 u108 108),(R (R Z5547 u56 56) u120 120),(R Z2183 u108 108),(R Z2183 u108 108)⟩,⟨Z2988,(R Z6182 u83 83),Z2988,Z2988⟩⟩,⟨⟨Z512,Z4318,Z7364,Z512⟩,⟨(R u93 Z1495 93),Z5248,(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u45 Z2334 45),Z5660,(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨Z3237,(R (R Z6446 u64 64) u83 83),Z3237,Z3237⟩⟩,⟨⟨Z904,Z4526,(R (R Z7603 u83 83) u123 123),Z904⟩,⟨Z1734,Z5349,Z1734,Z1734⟩,⟨(R u49 Z2525 49),Z5760,(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨Z3460,(R Z6688 u64 64),Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3764,(R Z6972 u24 24),(R u65 Z68 65)⟩,⟨Z1145,(R Z4793 u72 72),(R Z7844 u123 123),Z1145⟩,⟨Z1967,Z5466,Z1967,Z1967⟩,⟨Z2785,Z6010,Z2785,Z2785⟩⟩,⟨⟨(R (R Z299 u72 72) u78 78),(R Z4042 u72 72),(R Z7207 u40 40),(R (R Z299 u72 72) u78 78)⟩,⟨(R Z1359 u92 92),(R Z4902 u72 72),(R Z1359 u92 92),(R Z1359 u92 92)⟩,⟨(R (R Z2236 u108 108) u123 123),(R (R Z5581 u56 56) u120 120),(R (R Z2236 u108 108) u123 123),(R (R Z2236 u108 108) u123 123)⟩,⟨Z3012,Z6240,Z3012,Z3012⟩⟩,⟨⟨(R u76 Z548 76),Z4370,(R Z7497 u83 83),(R u76 Z548 76)⟩,⟨(R u93 Z1527 93),Z5274,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u45 Z2385 45),Z5691,(R u45 Z2385 45),(R u45 Z2385 45)⟩,⟨Z3306,(R (R Z6486 u24 24) u123 123),Z3306,Z3306⟩⟩,⟨⟨Z934,Z4596,(R (R Z7651 u24 24) u64 64),Z934⟩,⟨Z1763,Z5371,Z1763,Z1763⟩,⟨(R u113 Z2557 113),Z5801,(R u113 Z2557 113),(R u113 Z2557 113)⟩,⟨Z3524,Z6773,Z3524,Z3524⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3818,(R Z7055 u83 83),(R u65 Z116 65)⟩,⟨Z1190,(R Z4819 u72 72),Z1190,Z1190⟩,⟨(R (R u39 Z2001 39) u40 40),(R (R Z5495 u56 56) u120 120),(R (R u39 Z2001 39) u40 40),(R (R u39 Z2001 39) u40 40)⟩,⟨Z2893,(R Z6055 u24 24),Z2893,Z2893⟩⟩,⟨⟨(R (R Z351 u72 72) u103 103),Z4231,Z7278,(R (R Z351 u72 72) u103 103)⟩,⟨(R u28 Z1414 28),Z5209,(R u28 Z1414 28),(R u28 Z1414 28)⟩,⟨(R u44 (R Z2264 u12 12) 44),Z5603,(R u44 (R Z2264 u12 12) 44),(R u44 (R Z2264 u12 12) 44)⟩,⟨Z3089,(R Z6352 u83 83),Z3089,Z3089⟩⟩,⟨⟨(R u14 Z688 14),Z4423,(R Z7537 u123 123),(R u14 Z688 14)⟩,⟨(R u29 Z1568 29),(R (R Z5303 u56 56) u120 120),(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨Z2469,Z5712,Z2469,Z2469⟩,⟨Z3327,(R Z6568 u64 64),Z3327,Z3327⟩⟩,⟨⟨Z1005,Z4668,(R (R Z7685 u24 24) u123 123),Z1005⟩,⟨Z1822,Z5400,Z1822,Z1822⟩,⟨(R (R Z2626 u83 83) u123 123),Z5840,(R (R Z2626 u83 83) u123 123),(R (R Z2626 u83 83) u123 123)⟩,⟨Z3589,(R Z6813 u83 83),Z3589,Z3589⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3647,(R Z6859 u40 40),(R u65 Z23 65)⟩,⟨Z1091,(R (R Z4716 u56 56) u120 120),(R (R Z7768 u64 64) u123 123),Z1091⟩,⟨Z1867,(R (R Z5427 u56 56) u120 120),Z1867,Z1867⟩,⟨Z2678,(R (R Z5864 u56 56) u120 120),Z2678,Z2678⟩⟩,⟨⟨(R u76 Z182 76),Z3880,(R (R Z7110 u24 24) u40 40),(R u76 Z182 76)⟩,⟨(R u93 Z1286 93),(R Z4850 u72 72),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z2145,Z5527,Z2145,Z2145⟩,⟨Z2972,(R Z6138 u40 40),Z2972,Z2972⟩⟩,⟨⟨(R u14 Z466 14),Z4270,(R (R Z7331 u64 64) u83 83),(R u14 Z466 14)⟩,⟨(R u29 (R Z1483 u13 13) 29),(R (R Z5231 u56 56) u120 120),(R u29 (R Z1483 u13 13) 29),(R u29 (R Z1483 u13 13) 29)⟩,⟨(R u109 Z2321 109),Z5646,(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3197,(R Z6414 u83 83),Z3197,Z3197⟩⟩,⟨⟨(R u80 Z813 80),Z4492,(R Z7588 u83 83),(R u80 Z813 80)⟩,⟨(R Z1654 u92 92),Z5331,(R Z1654 u92 92),(R Z1654 u92 92)⟩,⟨(R u113 Z2513 113),(R (R Z5743 u56 56) u120 120),(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3417,Z6654,Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3732,(R Z6905 u24 24),(R u1 Z40 1)⟩,⟨Z1132,(R Z4775 u72 72),(R (R Z7807 u40 40) u64 64),Z1132⟩,⟨(R Z1948 u40 40),(R (R Z5450 u56 56) u120 120),(R Z1948 u40 40),(R Z1948 u40 40)⟩,⟨Z2759,(R Z5978 u83 83),Z2759,Z2759⟩⟩,⟨⟨(R u14 Z261 14),(R Z4012 u72 72),(R Z7161 u123 123),(R u14 Z261 14)⟩,⟨Z1332,(R (R (R Z4885 u56 56) u72 72) u120 120),Z1332,Z1332⟩,⟨Z2187,Z5556,Z2187,Z2187⟩,⟨Z2992,(R Z6188 u24 24),Z2992,Z2992⟩⟩,⟨⟨(R Z534 u12 12),Z4332,Z7383,(R Z534 u12 12)⟩,⟨(R u93 Z1499 93),Z5255,(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u45 (R u14 Z2338 14) 45),Z5666,(R u45 (R u14 Z2338 14) 45),(R u45 (R u14 Z2338 14) 45)⟩,⟨(R Z3259 u123 123),(R Z6458 u24 24),(R Z3259 u123 123),(R Z3259 u123 123)⟩⟩,⟨⟨Z920,(R (R Z4537 u56 56) u120 120),(R (R Z7608 u40 40) u83 83),Z920⟩,⟨Z1749,Z5356,Z1749,Z1749⟩,⟨(R u49 Z2529 49),Z5773,(R u49 Z2529 49),(R u49 Z2529 49)⟩,⟨Z3467,(R Z6708 u64 64),Z3467,Z3467⟩⟩⟩,⟨⟨⟨Z87,Z3773,(R Z6979 u24 24),Z87⟩,⟨Z1160,(R Z4797 u72 72),(R (R Z7852 u64 64) u123 123),Z1160⟩,⟨Z1972,Z5474,Z1972,Z1972⟩,⟨Z2802,(R Z6022 u123 123),Z2802,Z2802⟩⟩,⟨⟨Z308,Z4192,(R Z7221 u83 83),Z308⟩,⟨(R u28 Z1368 28),Z5196,(R u28 Z1368 28),(R u28 Z1368 28)⟩,⟨(R (R Z2240 u108 108) u123 123),Z5587,(R (R Z2240 u108 108) u123 123),(R (R Z2240 u108 108) u123 123)⟩,⟨Z3023,(R Z6248 u24 24),Z3023,Z3023⟩⟩,⟨⟨Z555,Z4386,(R Z7503 u24 24),Z555⟩,⟨(R u93 Z1533 93),Z5282,(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u45 Z2395 45),(R (R Z5698 u56 56) u120 120),(R u45 Z2395 45),(R u45 Z2395 45)⟩,⟨Z3313,Z6534,Z3313,Z3313⟩⟩,⟨⟨Z959,(R (R Z4606 u56 56) u120 120),(R (R Z7659 u24 24) u64 64),Z959⟩,⟨Z1799,Z5379,Z1799,Z1799⟩,⟨(R u49 Z2577 49),(R (R Z5807 u56 56) u120 120),(R u49 Z2577 49),(R u49 Z2577 49)⟩,⟨Z3531,(R Z6794 u24 24),Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3847,(R Z7066 u123 123),(R u65 Z129 65)⟩,⟨(R Z1197 u83 83),(R Z4826 u72 72),(R Z1197 u83 83),(R Z1197 u83 83)⟩,⟨(R (R Z2078 u72 72) u103 103),Z5500,(R (R Z2078 u72 72) u103 103),(R (R Z2078 u72 72) u103 103)⟩,⟨(R u113 Z2939 113),(R Z6072 u40 40),(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨(R (R Z375 u16 16) u40 40),(R (R Z4239 u56 56) u120 120),(R Z7308 u24 24),(R (R Z375 u16 16) u40 40)⟩,⟨(R u28 Z1420 28),Z5213,(R u28 Z1420 28),(R u28 Z1420 28)⟩,⟨(R u44 (R Z2268 u12 12) 44),Z5607,(R u44 (R Z2268 u12 12) 44),(R u44 (R Z2268 u12 12) 44)⟩,⟨(R (R (R Z3102 u92 92) u108 108) u123 123),Z6364,(R (R (R Z3102 u92 92) u108 108) u123 123),(R (R (R Z3102 u92 92) u108 108) u123 123)⟩⟩,⟨⟨(R (R u14 (R Z694 u13 13) 14) u16 16),Z4442,(R Z7542 u40 40),(R (R u14 (R Z694 u13 13) 14) u16 16)⟩,⟨(R u93 Z1582 93),(R (R Z5307 u56 56) u120 120),(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u80 Z2477 80),Z5716,(R u80 Z2477 80),(R u80 Z2477 80)⟩,⟨Z3337,Z6580,Z3337,Z3337⟩⟩,⟨⟨Z1031,(R (R Z4680 u56 56) u120 120),Z7735,Z1031⟩,⟨(R u44 Z1832 44),(R (R Z5404 u56 56) u120 120),(R u44 Z1832 44),(R u44 Z1832 44)⟩,⟨(R Z2649 u56 56),Z5845,(R Z2649 u56 56),(R Z2649 u56 56)⟩,⟨Z3595,(R Z6820 u24 24),Z3595,Z3595⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3672,Z6869,(R u65 Z27 65)⟩,⟨Z1114,Z4724,(R (R Z7775 u40 40) u64 64),Z1114⟩,⟨Z1871,Z5433,Z1871,Z1871⟩,⟨(R u49 Z2682 49),Z5868,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨(R u1 Z195 1),Z3885,(R Z7129 u40 40),(R u1 Z195 1)⟩,⟨(R u93 Z1299 93),(R Z4857 u72 72),(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨(R u44 Z2152 44),Z5531,(R u44 Z2152 44),(R u44 Z2152 44)⟩,⟨Z2978,Z6160,Z2978,Z2978⟩⟩,⟨⟨(R u76 Z488 76),Z4292,(R Z7337 u24 24),(R u76 Z488 76)⟩,⟨(R u93 Z1487 93),Z5236,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u109 Z2325 109),Z5650,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3206,(R Z6426 u83 83),Z3206,Z3206⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z4502,(R Z7593 u83 83),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5338,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2517 113),(R (R Z5747 u56 56) u120 120),(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3428,(R Z6672 u64 64),Z3428,Z3428⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3739,(R Z6947 u24 24),(R u1 Z44 1)⟩,⟨Z1136,(R Z4782 u72 72),(R (R Z7815 u40 40) u123 123),Z1136⟩,⟨Z1956,Z5454,Z1956,Z1956⟩,⟨Z2777,Z5990,Z2777,Z2777⟩⟩,⟨⟨Z270,(R Z4027 u72 72),(R Z7171 u64 64),Z270⟩,⟨Z1350,(R (R (R Z4890 u56 56) u72 72) u120 120),Z1350,Z1350⟩,⟨(R u44 Z2197 44),Z5572,(R u44 Z2197 44),(R u44 Z2197 44)⟩,⟨Z2996,Z6212,Z2996,Z2996⟩⟩,⟨⟨(R u76 Z539 76),Z4345,(R Z7396 u64 64),(R u76 Z539 76)⟩,⟨(R u29 (R u14 Z1503 14) 29),Z5259,(R u29 (R u14 Z1503 14) 29),(R u29 (R u14 Z1503 14) 29)⟩,⟨(R u109 Z2358 109),Z5673,(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨Z3291,(R Z6470 u24 24),Z3291,Z3291⟩⟩,⟨⟨Z924,Z4546,(R Z7618 u83 83),Z924⟩,⟨Z1753,Z5361,Z1753,Z1753⟩,⟨(R u113 Z2549 113),(R (R Z5784 u56 56) u120 120),(R u113 Z2549 113),(R u113 Z2549 113)⟩,⟨Z3493,(R Z6730 u64 64),Z3493,Z3493⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3797,(R Z7013 u40 40),(R u1 Z91 1)⟩,⟨(R Z1169 u24 24),(R Z4804 u72 72),(R Z1169 u24 24),(R Z1169 u24 24)⟩,⟨Z1976,Z5478,Z1976,Z1976⟩,⟨(R Z2809 u56 56),Z6030,(R Z2809 u56 56),(R Z2809 u56 56)⟩⟩,⟨⟨(R u39 Z320 39),Z4206,(R Z7235 u24 24),(R u39 Z320 39)⟩,⟨Z1376,Z5201,Z1376,Z1376⟩,⟨(R u44 Z2245 44),Z5592,(R u44 Z2245 44),(R u44 Z2245 44)⟩,⟨(R u28 Z3056 28),Z6272,(R u28 Z3056 28),(R u28 Z3056 28)⟩⟩,⟨⟨(R u80 (R u76 Z592 76) 80),(R (R Z4405 u56 56) u120 120),(R (R Z7510 u24 24) u123 123),(R u80 (R u76 Z592 76) 80)⟩,⟨(R u29 Z1554 29),(R (R Z5294 u56 56) u120 120),(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u109 Z2409 109),(R (R Z5702 u56 56) u120 120),(R u109 Z2409 109),(R u109 Z2409 109)⟩,⟨Z3317,Z6546,Z3317,Z3317⟩⟩,⟨⟨(R u28 Z991 28),Z4618,(R (R Z7664 u24 24) u40 40),(R u28 Z991 28)⟩,⟨(R Z1812 u103 103),Z5385,(R Z1812 u103 103),(R Z1812 u103 103)⟩,⟨(R u49 Z2587 49),(R (R Z5811 u56 56) u120 120),(R u49 Z2587 49),(R u49 Z2587 49)⟩,⟨Z3540,Z6801,Z3540,Z3540⟩⟩⟩,⟨⟨⟨Z148,Z3855,(R Z7093 u123 123),Z148⟩,⟨Z1228,(R (R (R Z4834 u56 56) u72 72) u120 120),Z1228,Z1228⟩,⟨(R (R Z2082 u72 72) u120 120),(R (R Z5504 u56 56) u120 120),(R (R Z2082 u72 72) u120 120),(R (R Z2082 u72 72) u120 120)⟩,⟨Z2950,Z6092,Z2950,Z2950⟩⟩,⟨⟨Z406,Z4244,Z7314,Z406⟩,⟨(R u28 Z1428 28),(R (R Z5218 u56 56) u120 120),(R u28 Z1428 28),(R u28 Z1428 28)⟩,⟨(R u45 Z2303 45),Z5618,(R u45 Z2303 45),(R u45 Z2303 45)⟩,⟨(R u45 (R u29 Z3121 29) 45),Z6380,(R u45 (R u29 Z3121 29) 45),(R u45 (R u29 Z3121 29) 45)⟩⟩,⟨⟨(R (R Z745 u13 13) u16 16),Z4452,(R Z7555 u123 123),(R (R Z745 u13 13) u16 16)⟩,⟨(R u93 Z1592 93),Z5312,(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u49 Z2492 49),Z5722,(R u49 Z2492 49),(R u49 Z2492 49)⟩,⟨Z3352,Z6592,Z3352,Z3352⟩⟩,⟨⟨(R Z1038 u83 83),Z4688,(R Z7744 u40 40),(R Z1038 u83 83)⟩,⟨Z1845,(R (R Z5408 u56 56) u120 120),Z1845,Z1845⟩,⟨(R Z2653 u56 56),(R (R Z5849 u56 56) u120 120),(R Z2653 u56 56),(R Z2653 u56 56)⟩,⟨Z3615,(R (R Z6828 u24 24) u64 64),Z3615,Z3615⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z3632,(R Z6846 u123 123),(R u1 Z10 1)⟩,⟨(R u29 Z1044 29),Z4702,(R Z7757 u123 123),(R u29 Z1044 29)⟩,⟨Z1854,Z5415,Z1854,Z1854⟩,⟨Z2668,Z5854,Z2668,Z2668⟩⟩,⟨⟨Z164,Z3868,(R Z7101 u83 83),Z164⟩,⟨(R (R Z1251 u72 72) u120 120),(R Z4840 u72 72),(R (R Z1251 u72 72) u120 120),(R (R Z1251 u72 72) u120 120)⟩,⟨(R u109 Z2116 109),Z5514,(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨Z2961,Z6116,Z2961,Z2961⟩⟩,⟨⟨(R u65 Z441 65),Z4251,(R Z7323 u83 83),(R u65 Z441 65)⟩,⟨(R u28 (R Z1439 u12 12) 28),Z5223,(R u28 (R Z1439 u12 12) 28),(R u28 (R Z1439 u12 12) 28)⟩,⟨(R u109 Z2314 109),(R (R Z5634 u56 56) u120 120),(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3158,(R Z6396 u123 123),Z3158,Z3158⟩⟩,⟨⟨(R u80 Z757 80),Z4470,(R (R Z7569 u24 24) u83 83),(R u80 Z757 80)⟩,⟨Z1606,Z5320,Z1606,Z1606⟩,⟨(R u113 Z2506 113),Z5735,(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3382,(R Z6608 u40 40),Z3382,Z3382⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3688,(R Z6877 u64 64),(R u65 Z32 65)⟩,⟨(R Z1121 u24 24),(R Z4768 u72 72),(R Z7793 u64 64),(R Z1121 u24 24)⟩,⟨(R u109 Z1917 109),Z5442,(R u109 Z1917 109),(R u109 Z1917 109)⟩,⟨(R u113 Z2719 113),Z5956,(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨(R u65 Z232 65),(R Z3994 u72 72),(R Z7144 u64 64),(R u65 Z232 65)⟩,⟨Z1315,(R (R (R Z4864 u56 56) u72 72) u120 120),Z1315,Z1315⟩,⟨Z2179,(R (R Z5538 u56 56) u120 120),Z2179,Z2179⟩,⟨Z2985,Z6172,Z2985,Z2985⟩⟩,⟨⟨(R u76 Z501 76),Z4308,(R Z7360 u123 123),(R u76 Z501 76)⟩,⟨(R u93 Z1492 93),(R (R Z5243 u56 56) u120 120),(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u45 Z2331 45),Z5657,(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨(R Z3233 u64 64),(R Z6436 u83 83),(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z4512,(R Z7599 u83 83),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1712,Z5345,Z1712,Z1712⟩,⟨Z2522,Z5752,Z2522,Z2522⟩,⟨Z3455,(R Z6682 u123 123),Z3455,Z3455⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3761,(R Z6961 u83 83),(R u65 Z65 65)⟩,⟨Z1142,(R Z4789 u72 72),(R Z7840 u123 123),Z1142⟩,⟨Z1964,(R (R Z5460 u56 56) u120 120),Z1964,Z1964⟩,⟨(R Z2782 u120 120),(R Z6000 u40 40),(R Z2782 u120 120),(R Z2782 u120 120)⟩⟩,⟨⟨(R Z296 u72 72),(R (R (R Z4036 u56 56) u72 72) u120 120),(R Z7202 u83 83),(R Z296 u72 72)⟩,⟨(R Z1356 u92 92),(R (R (R Z4899 u56 56) u72 72) u120 120),(R Z1356 u92 92),(R Z1356 u92 92)⟩,⟨Z2215,Z5578,Z2215,Z2215⟩,⟨Z3006,(R Z6228 u123 123),Z3006,Z3006⟩⟩,⟨⟨(R u76 Z545 76),Z4358,(R (R Z7493 u40 40) u83 83),(R u76 Z545 76)⟩,⟨(R u29 (R u14 Z1508 14) 29),Z5267,(R u29 (R u14 Z1508 14) 29),(R u29 (R u14 Z1508 14) 29)⟩,⟨Z2382,Z5688,Z2382,Z2382⟩,⟨Z3300,(R Z6480 u24 24),Z3300,Z3300⟩⟩,⟨⟨Z931,Z4584,(R (R (R Z7632 u64 64) u83 83) u123 123),Z931⟩,⟨Z1760,Z5368,Z1760,Z1760⟩,⟨(R u113 Z2554 113),Z5797,(R u113 Z2554 113),(R u113 Z2554 113)⟩,⟨Z3503,(R Z6766 u83 83),Z3503,Z3503⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3813,(R (R Z7036 u64 64) u123 123),(R u1 Z103 1)⟩,⟨Z1182,(R Z4812 u72 72),Z1182,Z1182⟩,⟨(R u39 Z1996 39),Z5492,(R u39 Z1996 39),(R u39 Z1996 39)⟩,⟨(R (R Z2836 u103 103) u120 120),(R Z6050 u83 83),(R (R Z2836 u103 103) u120 120),(R (R Z2836 u103 103) u120 120)⟩⟩,⟨⟨(R (R Z348 u72 72) u103 103),Z4227,(R Z7266 u40 40),(R (R Z348 u72 72) u103 103)⟩,⟨(R (R (R Z1410 u83 83) u92 92) u123 123),Z5206,(R (R (R Z1410 u83 83) u92 92) u123 123),(R (R (R Z1410 u83 83) u92 92) u123 123)⟩,⟨(R u44 Z2254 44),Z5597,(R u44 Z2254 44),(R u44 Z2254 44)⟩,⟨(R u28 Z3067 28),(R Z6290 u64 64),(R u28 Z3067 28),(R u28 Z3067 28)⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),Z4414,(R Z7530 u64 64),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u29 Z1565 29),Z5300,(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u109 Z2424 109),Z5708,(R u109 Z2424 109),(R u109 Z2424 109)⟩,⟨Z3324,Z6560,Z3324,Z3324⟩⟩,⟨⟨Z999,Z4662,(R (R Z7680 u24 24) u123 123),Z999⟩,⟨Z1818,Z5397,Z1818,Z1818⟩,⟨(R u113 Z2602 113),Z5816,(R u113 Z2602 113),(R u113 Z2602 113)⟩,⟨Z3582,(R Z6809 u83 83),Z3582,Z3582⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3641,(R Z6855 u64 64),(R u65 Z20 65)⟩,⟨(R u93 Z1077 93),(R (R Z4711 u56 56) u120 120),(R Z7762 u64 64),(R u93 Z1077 93)⟩,⟨Z1863,Z5424,Z1863,Z1863⟩,⟨(R Z2675 u120 120),(R (R Z5859 u56 56) u120 120),(R Z2675 u120 120),(R Z2675 u120 120)⟩⟩,⟨⟨(R u76 Z175 76),Z3877,(R (R Z7106 u64 64) u83 83),(R u76 Z175 76)⟩,⟨(R u29 Z1255 29),(R Z4846 u72 72),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z2133,Z5519,Z2133,Z2133⟩,⟨Z2965,(R Z6124 u24 24),Z2965,Z2965⟩⟩,⟨⟨Z455,Z4260,(R Z7328 u83 83),Z455⟩,⟨(R u29 Z1474 29),Z5228,(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u109 Z2318 109),Z5642,(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨(R Z3182 u64 64),(R (R Z6404 u24 24) u83 83),(R Z3182 u64 64),(R Z3182 u64 64)⟩⟩,⟨⟨Z776,Z4486,(R (R Z7575 u24 24) u83 83),Z776⟩,⟨(R u80 Z1646 80),Z5324,(R u80 Z1646 80),(R u80 Z1646 80)⟩,⟨(R u113 Z2510 113),(R (R Z5739 u56 56) u120 120),(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3399,(R Z6620 u40 40),Z3399,Z3399⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3726,(R Z6889 u24 24),(R u1 Z37 1)⟩,⟨Z1127,(R Z4772 u72 72),(R Z7804 u40 40),Z1127⟩,⟨Z1934,Z5447,Z1934,Z1934⟩,⟨Z2734,Z5968,Z2734,Z2734⟩⟩,⟨⟨Z247,(R Z4009 u72 72),(R Z7149 u40 40),Z247⟩,⟨(R u28 Z1322 28),(R (R (R Z4872 u56 56) u72 72) u120 120),(R u28 Z1322 28),(R u28 Z1322 28)⟩,⟨(R Z2184 u108 108),Z5550,(R Z2184 u108 108),(R Z2184 u108 108)⟩,⟨Z2989,(R Z6184 u83 83),Z2989,Z2989⟩⟩,⟨⟨Z524,Z4322,(R Z7369 u64 64),Z524⟩,⟨(R u93 Z1496 93),Z5252,(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u45 Z2335 45),Z5661,(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨Z3245,(R (R Z6448 u64 64) u83 83),Z3245,Z3245⟩⟩,⟨⟨Z906,Z4531,(R (R Z7604 u64 64) u83 83),Z906⟩,⟨Z1735,Z5350,Z1735,Z1735⟩,⟨(R u49 Z2526 49),Z5768,(R u49 Z2526 49),(R u49 Z2526 49)⟩,⟨Z3462,Z6692,Z3462,Z3462⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3765,(R (R Z6974 u24 24) u40 40),(R u65 Z69 65)⟩,⟨Z1146,(R Z4794 u72 72),(R Z7846 u123 123),Z1146⟩,⟨Z1969,(R (R Z5469 u56 56) u120 120),Z1969,Z1969⟩,⟨(R Z2786 u120 120),Z6012,(R Z2786 u120 120),(R Z2786 u120 120)⟩⟩,⟨⟨Z300,(R Z4044 u72 72),(R (R Z7215 u24 24) u83 83),Z300⟩,⟨Z1360,(R Z4903 u72 72),Z1360,Z1360⟩,⟨(R Z2237 u108 108),(R (R Z5582 u56 56) u120 120),(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨Z3016,(R Z6242 u83 83),Z3016,Z3016⟩⟩,⟨⟨Z550,Z4374,(R Z7498 u83 83),Z550⟩,⟨(R u93 Z1528 93),Z5279,(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u45 Z2386 45),Z5693,(R u45 Z2386 45),(R u45 Z2386 45)⟩,⟨Z3309,(R (R Z6488 u24 24) u123 123),Z3309,Z3309⟩⟩,⟨⟨Z941,Z4600,(R (R Z7652 u24 24) u40 40),Z941⟩,⟨Z1765,Z5375,Z1765,Z1765⟩,⟨(R u113 Z2558 113),Z5802,(R u113 Z2558 113),(R u113 Z2558 113)⟩,⟨Z3525,Z6774,Z3525,Z3525⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3823,(R Z7056 u24 24),(R u65 Z118 65)⟩,⟨Z1194,(R (R (R Z4822 u56 56) u72 72) u120 120),Z1194,Z1194⟩,⟨(R (R u39 Z2002 39) u40 40),Z5496,(R (R u39 Z2002 39) u40 40),(R (R u39 Z2002 39) u40 40)⟩,⟨(R u49 Z2895 49),(R Z6056 u24 24),(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨(R Z352 u103 103),Z4232,(R Z7282 u64 64),(R Z352 u103 103)⟩,⟨(R u28 Z1415 28),Z5210,(R u28 Z1415 28),(R u28 Z1415 28)⟩,⟨(R u44 (R Z2265 u12 12) 44),(R (R Z5604 u56 56) u120 120),(R u44 (R Z2265 u12 12) 44),(R u44 (R Z2265 u12 12) 44)⟩,⟨(R (R Z3099 u108 108) u123 123),(R Z6354 u24 24),(R (R Z3099 u108 108) u123 123),(R (R Z3099 u108 108) u123 123)⟩⟩,⟨⟨(R u14 Z689 14),Z4426,(R Z7538 u64 64),(R u14 Z689 14)⟩,⟨(R u29 Z1569 29),Z5304,(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨(R u80 Z2470 80),(R (R Z5713 u56 56) u120 120),(R u80 Z2470 80),(R u80 Z2470 80)⟩,⟨Z3328,(R Z6570 u40 40),Z3328,Z3328⟩⟩,⟨⟨(R u28 Z1009 28),Z4670,(R (R Z7686 u24 24) u64 64),(R u28 Z1009 28)⟩,⟨(R u44 Z1826 44),Z5401,(R u44 Z1826 44),(R u44 Z1826 44)⟩,⟨Z2628,Z5841,Z2628,Z2628⟩,⟨Z3591,(R Z6815 u83 83),Z3591,Z3591⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3649,(R Z6860 u40 40),(R u65 Z24 65)⟩,⟨Z1095,(R (R Z4718 u56 56) u120 120),(R Z7770 u40 40),Z1095⟩,⟨(R Z1868 u108 108),Z5428,(R Z1868 u108 108),(R Z1868 u108 108)⟩,⟨(R Z2679 u120 120),(R (R Z5865 u56 56) u120 120),(R Z2679 u120 120),(R Z2679 u120 120)⟩⟩,⟨⟨Z183,Z3881,(R Z7115 u24 24),Z183⟩,⟨(R u93 Z1287 93),(R Z4852 u72 72),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R u44 Z2149 44),(R (R Z5528 u56 56) u120 120),(R u44 Z2149 44),(R u44 Z2149 44)⟩,⟨Z2973,Z6146,Z2973,Z2973⟩⟩,⟨⟨(R u14 Z476 14),Z4274,(R Z7333 u24 24),(R u14 Z476 14)⟩,⟨(R u93 Z1484 93),Z5232,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u109 Z2322 109),(R (R Z5647 u56 56) u120 120),(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3198,(R Z6416 u83 83),Z3198,Z3198⟩⟩,⟨⟨(R u80 (R u76 Z822 76) 80),Z4494,(R (R Z7589 u40 40) u83 83),(R u80 (R u76 Z822 76) 80)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5335,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2514 113),Z5744,(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨Z3422,Z6656,Z3422,Z3422⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3733,(R Z6909 u40 40),(R u1 Z41 1)⟩,⟨Z1133,(R Z4777 u72 72),(R Z7809 u40 40),Z1133⟩,⟨Z1951,Z5451,Z1951,Z1951⟩,⟨Z2768,(R Z5980 u83 83),Z2768,Z2768⟩⟩,⟨⟨(R u14 Z262 14),(R Z4016 u72 72),(R Z7162 u64 64),(R u14 Z262 14)⟩,⟨Z1341,(R Z4886 u72 72),Z1341,Z1341⟩,⟨(R Z2188 u108 108),(R (R Z5568 u56 56) u120 120),(R Z2188 u108 108),(R Z2188 u108 108)⟩,⟨Z2993,Z6196,Z2993,Z2993⟩⟩,⟨⟨(R Z535 u12 12),Z4334,(R Z7386 u123 123),(R Z535 u12 12)⟩,⟨Z1500,Z5256,Z1500,Z1500⟩,⟨(R u45 (R u14 Z2339 14) 45),(R (R Z5668 u56 56) u120 120),(R u45 (R u14 Z2339 14) 45),(R u45 (R u14 Z2339 14) 45)⟩,⟨(R Z3260 u123 123),(R Z6460 u24 24),(R Z3260 u123 123),(R Z3260 u123 123)⟩⟩,⟨⟨Z921,(R (R Z4538 u56 56) u120 120),(R (R Z7609 u40 40) u83 83),Z921⟩,⟨Z1750,Z5358,Z1750,Z1750⟩,⟨(R u49 Z2530 49),Z5776,(R u49 Z2530 49),(R u49 Z2530 49)⟩,⟨Z3488,(R (R Z6712 u64 64) u123 123),Z3488,Z3488⟩⟩⟩,⟨⟨⟨Z88,Z3774,(R (R Z6981 u24 24) u64 64),Z88⟩,⟨Z1164,(R Z4798 u72 72),Z1164,Z1164⟩,⟨Z1973,Z5475,Z1973,Z1973⟩,⟨(R u39 Z2804 39),(R Z6024 u123 123),(R u39 Z2804 39),(R u39 Z2804 39)⟩⟩,⟨⟨(R u39 Z309 39),Z4194,(R Z7223 u83 83),(R u39 Z309 39)⟩,⟨(R u28 Z1369 28),Z5197,(R u28 Z1369 28),(R u28 Z1369 28)⟩,⟨(R Z2241 u123 123),Z5588,(R Z2241 u123 123),(R Z2241 u123 123)⟩,⟨Z3052,Z6256,Z3052,Z3052⟩⟩,⟨⟨Z557,Z4394,(R (R Z7504 u24 24) u40 40),Z557⟩,⟨(R u93 Z1535 93),Z5284,(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u45 (R u39 Z2396 39) 45),Z5699,(R u45 (R u39 Z2396 39) 45),(R u45 (R u39 Z2396 39) 45)⟩,⟨(R Z3314 u120 120),Z6536,(R Z3314 u120 120),(R Z3314 u120 120)⟩⟩,⟨⟨Z960,(R (R Z4608 u56 56) u120 120),(R (R Z7661 u24 24) u40 40),Z960⟩,⟨Z1800,Z5380,Z1800,Z1800⟩,⟨(R u49 Z2578 49),Z5808,(R u49 Z2578 49),(R u49 Z2578 49)⟩,⟨Z3533,Z6796,Z3533,Z3533⟩⟩⟩,⟨⟨⟨(R Z139 u83 83),Z3848,(R Z7083 u24 24),(R Z139 u83 83)⟩,⟨Z1198,(R Z4827 u72 72),Z1198,Z1198⟩,⟨(R (R (R Z2079 u72 72) u103 103) u120 120),Z5501,(R (R (R Z2079 u72 72) u103 103) u120 120),(R (R (R Z2079 u72 72) u103 103) u120 120)⟩,⟨(R Z2942 u123 123),Z6080,(R Z2942 u123 123),(R Z2942 u123 123)⟩⟩,⟨⟨(R (R (R Z377 u16 16) u24 24) u40 40),(R (R Z4240 u56 56) u120 120),Z7310,(R (R (R Z377 u16 16) u24 24) u40 40)⟩,⟨(R u28 Z1422 28),Z5215,(R u28 Z1422 28),(R u28 Z1422 28)⟩,⟨(R u45 Z2297 45),Z5610,(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨(R (R (R Z3103 u92 92) u108 108) u123 123),Z6366,(R (R (R Z3103 u92 92) u108 108) u123 123),(R (R (R Z3103 u92 92) u108 108) u123 123)⟩⟩,⟨⟨(R (R u14 (R Z695 u13 13) 14) u16 16),Z4446,(R Z7543 u40 40),(R (R u14 (R Z695 u13 13) 14) u16 16)⟩,⟨(R u93 Z1583 93),(R (R Z5308 u56 56) u120 120),(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨(R u80 Z2481 80),Z5718,(R u80 Z2481 80),(R u80 Z2481 80)⟩,⟨Z3339,Z6582,Z3339,Z3339⟩⟩,⟨⟨Z1034,Z4682,(R Z7740 u64 64),Z1034⟩,⟨(R u44 Z1833 44),Z5405,(R u44 Z1833 44),(R u44 Z1833 44)⟩,⟨(R Z2650 u56 56),Z5846,(R Z2650 u56 56),(R Z2650 u56 56)⟩,⟨Z3596,(R (R Z6821 u24 24) u40 40),Z3596,Z3596⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3675,(R Z6872 u123 123),(R u65 Z28 65)⟩,⟨(R Z1116 u24 24),Z4726,(R Z7785 u123 123),(R Z1116 u24 24)⟩,⟨(R u45 (R u39 Z1873 39) 45),Z5434,(R u45 (R u39 Z1873 39) 45),(R u45 (R u39 Z1873 39) 45)⟩,⟨(R u49 Z2688 49),(R (R Z5869 u56 56) u120 120),(R u49 Z2688 49),(R u49 Z2688 49)⟩⟩,⟨⟨(R u1 Z200 1),Z3886,(R Z7135 u123 123),(R u1 Z200 1)⟩,⟨Z1304,(R Z4858 u72 72),Z1304,Z1304⟩,⟨Z2156,Z5532,Z2156,Z2156⟩,⟨Z2979,(R Z6164 u123 123),Z2979,Z2979⟩⟩,⟨⟨(R u76 Z489 76),(R (R Z4297 u56 56) u120 120),(R (R Z7341 u24 24) u123 123),(R u76 Z489 76)⟩,⟨(R u93 Z1488 93),Z5238,(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u109 Z2326 109),Z5652,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3207,(R Z6428 u83 83),Z3207,Z3207⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z4504,(R Z7594 u83 83),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5339,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2518 113),(R (R Z5748 u56 56) u120 120),(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3430,Z6674,Z3430,Z3430⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3741,Z6949,(R u1 Z45 1)⟩,⟨Z1137,(R Z4783 u72 72),(R (R Z7816 u40 40) u64 64),Z1137⟩,⟨Z1960,Z5455,Z1960,Z1960⟩,⟨Z2778,Z5992,Z2778,Z2778⟩⟩,⟨⟨Z283,(R Z4030 u72 72),(R (R Z7172 u64 64) u123 123),Z283⟩,⟨Z1351,(R Z4891 u72 72),Z1351,Z1351⟩,⟨(R u44 Z2198 44),(R (R Z5573 u56 56) u120 120),(R u44 Z2198 44),(R u44 Z2198 44)⟩,⟨Z2997,Z6214,Z2997,Z2997⟩⟩,⟨⟨(R u76 Z541 76),Z4346,(R (R Z7397 u64 64) u123 123),(R u76 Z541 76)⟩,⟨(R u29 Z1504 29),Z5261,(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u109 Z2360 109),Z5675,(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨Z3293,(R Z6472 u24 24),Z3293,Z3293⟩⟩,⟨⟨Z926,Z4548,(R (R Z7621 u83 83) u123 123),Z926⟩,⟨Z1755,Z5362,Z1755,Z1755⟩,⟨(R u113 Z2550 113),(R (R Z5785 u56 56) u120 120),(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨Z3495,(R Z6736 u24 24),Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3799,(R (R Z7014 u40 40) u123 123),(R u1 Z92 1)⟩,⟨(R Z1171 u24 24),(R Z4806 u72 72),(R Z1171 u24 24),(R Z1171 u24 24)⟩,⟨(R u39 Z1989 39),Z5480,(R u39 Z1989 39),(R u39 Z1989 39)⟩,⟨Z2828,Z6034,Z2828,Z2828⟩⟩,⟨⟨Z321,Z4210,(R (R Z7237 u24 24) u64 64),Z321⟩,⟨Z1380,Z5202,Z1380,Z1380⟩,⟨(R u44 Z2247 44),Z5593,(R u44 Z2247 44),(R u44 Z2247 44)⟩,⟨(R u44 Z3060 44),Z6274,(R u44 Z3060 44),(R u44 Z3060 44)⟩⟩,⟨⟨(R u76 Z593 76),(R (R Z4406 u56 56) u120 120),(R (R Z7511 u24 24) u64 64),(R u76 Z593 76)⟩,⟨(R u29 Z1555 29),Z5295,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u109 Z2411 109),(R (R Z5703 u56 56) u120 120),(R u109 Z2411 109),(R u109 Z2411 109)⟩,⟨Z3318,Z6548,Z3318,Z3318⟩⟩,⟨⟨Z992,Z4650,(R (R (R Z7665 u24 24) u40 40) u123 123),Z992⟩,⟨(R Z1813 u103 103),(R (R Z5386 u56 56) u120 120),(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨(R u49 Z2588 49),(R (R Z5812 u56 56) u120 120),(R u49 Z2588 49),(R u49 Z2588 49)⟩,⟨Z3542,Z6803,Z3542,Z3542⟩⟩⟩,⟨⟨⟨Z154,Z3856,(R (R Z7095 u24 24) u83 83),Z154⟩,⟨Z1229,(R Z4835 u72 72),Z1229,Z1229⟩,⟨Z2083,(R (R Z5505 u56 56) u120 120),Z2083,Z2083⟩,⟨Z2952,(R Z6096 u123 123),Z2952,Z2952⟩⟩,⟨⟨(R u1 Z408 1),Z4246,(R Z7318 u123 123),(R u1 Z408 1)⟩,⟨(R u28 Z1431 28),Z5219,(R u28 Z1431 28),(R u28 Z1431 28)⟩,⟨(R u45 Z2304 45),Z5620,(R u45 Z2304 45),(R u45 Z2304 45)⟩,⟨(R u109 (R u93 Z3141 93) 109),Z6382,(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩,⟨⟨(R (R Z746 u13 13) u16 16),(R (R Z4454 u56 56) u120 120),(R Z7556 u64 64),(R (R Z746 u13 13) u16 16)⟩,⟨(R u93 Z1593 93),Z5314,(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u49 Z2493 49),Z5724,(R u49 Z2493 49),(R u49 Z2493 49)⟩,⟨Z3355,(R Z6596 u123 123),Z3355,Z3355⟩⟩,⟨⟨(R (R Z1039 u83 83) u92 92),(R (R Z4693 u56 56) u120 120),(R Z7745 u40 40),(R (R Z1039 u83 83) u92 92)⟩,⟨Z1847,Z5409,Z1847,Z1847⟩,⟨(R Z2654 u56 56),Z5850,(R Z2654 u56 56),(R Z2654 u56 56)⟩,⟨Z3617,Z6839,Z3617,Z3617⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p39209 ok39209)
