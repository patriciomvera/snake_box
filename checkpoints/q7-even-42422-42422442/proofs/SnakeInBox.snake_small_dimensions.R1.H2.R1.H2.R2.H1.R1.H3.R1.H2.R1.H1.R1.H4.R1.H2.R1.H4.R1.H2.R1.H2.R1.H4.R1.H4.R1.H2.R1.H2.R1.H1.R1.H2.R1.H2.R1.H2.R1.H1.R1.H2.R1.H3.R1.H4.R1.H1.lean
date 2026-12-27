import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H3_R1_H4_R1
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
private def s33983 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3457321) (lf 57349) (lf 57349)) (node (lf 10551816850382935736334) (lf 7084369458605781860368) (lf 10551816850382935736334) (lf 10551816850382935736334)) (node (lf 12953575583) (lf 828752501791981604) (lf 12953575583) (lf 12953575583)) (node (lf 15101272217) (lf 17181884534) (lf 15101272217) (lf 15101272217))) (node (node (lf 22541129293831) (lf 3539297) (lf 22541129293831) (lf 22541129293831)) (node (lf 15771984011) (lf 8265060162915189489688) (lf 15771984011) (lf 15771984011)) (node (lf 1646665) (lf 828759097586679816) (lf 1646665) (lf 1646665)) (node (lf 1925315) (lf 8560172056890246201400) (lf 1925315) (lf 1925315))) (node (node (lf 96217938911371) (lf 89620802142238) (lf 96217938911371) (lf 96217938911371)) (node (lf 31339638464533) (lf 7527082316872943042590) (lf 31339638464533) (lf 31339638464533)) (node (lf 114912724082885) (lf 8560117990604973473806) (lf 114912724082885) (lf 114912724082885)) (lf 7315742797)) (node (node (lf 84023517438318590189256710) (lf 1008906378532118582) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 4362543159) (lf 8265105211006091182126) (lf 4362543159) (lf 4362543159)) (node (lf 14564352149) (lf 135251071254566) (lf 14564352149) (lf 14564352149)) (lf 1693418338057388088))) (node (node (node (lf 1597587) (lf 3408193) (lf 1597587) (lf 1597587)) (node (lf 1400995) (lf 783712107270357016) (lf 1400995) (lf 1400995)) (node (lf 141300197744825) (lf 972891879123910736) (lf 141300197744825) (lf 141300197744825)) (node (lf 1728667) (lf 9076843009546522525732) (lf 1728667) (lf 1728667))) (node (node (lf 110511187370117) (lf 3408249) (lf 110511187370117) (lf 110511187370117)) (node (lf 15906349197) (lf 112160655638568) (lf 15906349197) (lf 15906349197)) (node (lf 57729259970569) (lf 7305793433487435923464) (lf 57729259970569) (lf 57729259970569)) (node (lf 15638241445) (lf 8707755023276515573828) (lf 15638241445) (lf 15638241445))) (node (node (lf 1225023080250834952) (lf 105563585798208) (lf 1225023080250834952) (lf 1225023080250834952)) (node (lf 134702591025317) (lf 8265060166213724373022) (lf 134702591025317) (lf 134702591025317)) (node (lf 8707800064226900869260) (lf 17181081620) (lf 8707800064226900869260) (lf 8707800064226900869260)) (lf 7315726417)) (node (node (lf 118209782210711) (lf 1008918479804039244) (lf 118209782210711) (lf 118209782210711)) (node (lf 106115288719513) (lf 8265006136212335362102) (lf 106115288719513) (lf 106115288719513)) (node (lf 1098999269854691476) (lf 118759604551736) (lf 1098999269854691476) (lf 1098999269854691476)) (lf 17248821441))) (node (node (node (lf 13221568645) (lf 3342663) (lf 13221568645) (lf 13221568645)) (node (lf 88859811084653856798556166) (lf 8264852997332330070040) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 680003) (lf 7969669054559328321544) (lf 680003) (lf 680003)) (node (lf 778327) (lf 9076770953051996094502) (lf 778327) (lf 778327))) (node (node (lf 1155085) (lf 13087506467) (lf 1155085) (lf 1155085)) (node (lf 97318524510351) (lf 864791194482769974) (lf 97318524510351) (lf 97318524510351)) (node (lf 119311039013061) (lf 8781695088973470040072) (lf 119311039013061) (lf 119311039013061)) (node (lf 16040927463) (lf 8707908146763358076998) (lf 16040927463) (lf 16040927463))) (node (node (lf 1543675923) (lf 123158389817440) (lf 1543675923) (lf 1543675923)) (node (lf 93696104730989123407855654) (lf 963870381587218472) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 663629) (lf 8560036930209727168534) (lf 663629) (lf 663629)) (lf 2007157)) (node (node (lf 48929945329673) (lf 819740903752515600) (lf 48929945329673) (lf 48929945329673)) (node (lf 417819) (lf 738675560167014408) (lf 417819) (lf 417819)) (node (lf 135804250415315) (lf 118760544075846) (lf 135804250415315) (lf 135804250415315)) (lf 3178765))) (node (node (node (lf 2617434119) (lf 3490135) (lf 2617434119) (lf 2617434119)) (node (lf 57727112241161) (lf 6715425574329711493144) (lf 57727112241161) (lf 57727112241161)) (node (lf 15369609413) (lf 17180983304) (lf 15369609413) (lf 15369609413)) (node (lf 123709823844560) (lf 1062963873080770640) (lf 123709823844560) (lf 123709823844560))) (node (node (lf 112710479093893) (lf 918813493921603600) (lf 112710479093893) (lf 112710479093893)) (node (lf 8781505959783715618958) (lf 810734797835272222) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 1663051) (lf 90169483231246) (lf 1663051) (lf 1663051)) (lf 128108541542600)) (node (node (lf 99516339658901) (lf 109962102112296) (lf 99516339658901) (lf 99516339658901)) (node (lf 105015642742935) (lf 7896017207143898185774) (lf 105015642742935) (lf 105015642742935)) (node (lf 123709085556881) (lf 114360215797796) (lf 123709085556881) (lf 123709085556881)) (lf 16577650871)) (node (node (lf 972861642219094152) (lf 864770297587630096) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 499765) (lf 1441947) (lf 499765) (lf 499765)) (node (lf 53332287348761) (lf 130856380121176) (lf 53332287348761) (lf 53332287348761)) (lf 3408159)))) (node (node (node (node (lf 1138821) (lf 3506479) (lf 1138821) (lf 1138821)) (node (lf 86441664369572064459407374) (lf 7379562399781945344016) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 1564855) (lf 1044926383417786406) (lf 1564855) (lf 1564855)) (node (lf 778333) (lf 7969741127546529169444) (lf 778333) (lf 778333))) (node (node (lf 40133852274697) (lf 3342691) (lf 40133852274697) (lf 40133852274697)) (node (lf 11476967565) (lf 810734804814692382) (lf 11476967565) (lf 11476967565)) (node (lf 40136939708425) (lf 972874285662797832) (lf 40136939708425) (lf 40136939708425)) (node (lf 8929278100447367282850) (lf 9076689898154307928120) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 783705509597364358) (lf 10469531688) (lf 783705509597364358) (lf 783705509597364358)) (node (lf 93091568025198314593337380) (lf 7379517371482252951582) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 112713566560397) (lf 1153040261392826382) (lf 112713566560397) (lf 112713566560397)) (lf 15906726093)) (node (node (lf 118207768879251) (lf 918839888039215168) (lf 118207768879251) (lf 118207768879251)) (node (lf 35737953542185) (lf 8264961099116549947444) (lf 35737953542185) (lf 35737953542185)) (node (lf 14832836805) (lf 13288996934) (lf 14832836805) (lf 14832836805)) (lf 208914994790460))) (node (node (node (lf 1409359877) (lf 3522881) (lf 1409359877) (lf 1409359877)) (node (lf 10773348921001831055364) (lf 900805697582202904) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 141300197728433) (lf 140753058881640) (lf 141300197728433) (lf 141300197728433)) (node (lf 6510321741) (lf 972874287676063782) (lf 6510321741) (lf 6510321741))) (node (node (lf 900799099506311300) (lf 3506553) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 1062952877965000844) (lf 819750800162471982) (lf 1062952877965000844) (lf 1062952877965000844)) (node (lf 57730333745161) (lf 9076680864566774104072) (lf 57730333745161) (lf 57730333745161)) (node (lf 16443547845) (lf 9002947964452679057476) (lf 16443547845) (lf 16443547845))) (node (node (lf 97316511015049) (lf 109961632350275) (lf 97316511015049) (lf 97316511015049)) (node (lf 6936804533563976614036) (lf 864786790262095912) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 7449747527) (lf 11812388886) (lf 7449747527) (lf 7449747527)) (lf 202317522337872)) (node (node (lf 7896026205551489900690) (lf 6420151563962208682000) (lf 7896026205551489900690) (lf 7896026205551489900690)) (node (lf 864792845495992472) (lf 7896125297933001785398) (lf 864792845495992472) (lf 864792845495992472)) (node (lf 1761367) (lf 134152767569976) (lf 1761367) (lf 1761367)) (lf 3293443))) (node (node (node (lf 11074183301) (lf 3391821) (lf 11074183301) (lf 11074183301)) (node (lf 127005875364007) (lf 864774695634141208) (lf 127005875364007) (lf 127005875364007)) (node (lf 1728707) (lf 91268592222216) (lf 1728707) (lf 1728707)) (node (lf 53332555800657) (lf 972878686393663544) (lf 53332555800657) (lf 53332555800657))) (node (node (lf 9731940491) (lf 734173610343907344) (lf 9731940491) (lf 9731940491)) (node (lf 131403519221927) (lf 1008906382558887990) (lf 131403519221927) (lf 131403519221927)) (node (lf 119310502109321) (lf 11812306956) (lf 119310502109321) (lf 119310502109321)) (node (lf 16577847527) (lf 1153051260938453072) (lf 16577847527) (lf 16577847527))) (node (node (lf 12013723795) (lf 878297595452440606) (lf 12013723795) (lf 12013723795)) (node (lf 101717107957927) (lf 963875879145439272) (lf 101717107957927) (lf 101717107957927)) (node (lf 794705) (lf 7674674279463350894614) (lf 794705) (lf 794705)) (lf 16443662517)) (node (node (lf 10330573028832560988168) (lf 963856091828633616) (lf 10330573028832560988168) (lf 10330573028832560988168)) (node (lf 1548459) (lf 891797947497889800) (lf 1548459) (lf 1548459)) (node (lf 135804250415255) (lf 134153707094086) (lf 135804250415255) (lf 135804250415255)) (lf 3375377))) (node (node (node (lf 10134560903) (lf 3359067) (lf 10134560903) (lf 10134560903)) (node (lf 57728185999369) (lf 8264952076524132401176) (lf 57728185999369) (lf 57728185999369)) (node (lf 1630279) (lf 7305649318299359805448) (lf 1630279) (lf 1630279)) (node (lf 843843) (lf 1044953872617767000) (lf 843843) (lf 843843))) (node (node (lf 1171471) (lf 85772108062744) (lf 1171471) (lf 1171471)) (node (lf 106114751783057) (lf 918821190502776862) (lf 106114751783057) (lf 106114751783057)) (node (lf 15772262603) (lf 107761669537806) (lf 15772262603) (lf 15772262603)) (lf 15638249672)) (node (node (lf 12147957909) (lf 864786796906020910) (lf 12147957909) (lf 12147957909)) (node (lf 9076653869361651925158) (lf 7527091332868290822190) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 123159329734800) (lf 130852890460196) (lf 123159329734800) (lf 123159329734800)) (lf 7986913369)) (node (node (lf 972878684850651272) (lf 1008885487810969616) (lf 972878684850651272) (lf 972878684850651272)) (node (lf 1548469) (lf 13288824902) (lf 1548469) (lf 1548469)) (node (lf 6510288969) (lf 129757942218856) (lf 6510288969) (lf 6510288969)) (lf 3522847)))) (node (node (node (node (lf 1138823) (lf 3424565) (lf 1138823) (lf 1138823)) (node (lf 104464276209814) (lf 7527172381168909221904) (lf 104464276209814) (lf 104464276209814)) (node (lf 1581121) (lf 1044936279022436408) (lf 1581121) (lf 1581121)) (node (lf 778323) (lf 972874287541846052) (lf 778323) (lf 778323))) (node (node (lf 79791760533807327459983364) (lf 3441009) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 11879620749) (lf 918821195871780894) (lf 11879620749) (lf 11879620749)) (node (lf 57730333745223) (lf 140749300629512) (lf 57730333745223) (lf 57730333745223)) (node (lf 7315693637) (lf 8560262128882793775160) (lf 7315693637) (lf 7315693637))) (node (node (lf 1187857) (lf 107214061928494) (lf 1187857) (lf 1187857)) (node (lf 101716973740181) (lf 7379562407478526738462) (lf 101716973740181) (lf 101716973740181)) (node (lf 114912724033677) (lf 1153003977911222292) (lf 114912724033677) (lf 114912724033677)) (lf 909419)) (node (node (lf 100615582834823) (lf 1008911880586788928) (lf 100615582834823) (lf 100615582834823)) (node (lf 3825639465) (lf 7896107282434980642868) (lf 3825639465) (lf 3825639465)) (node (lf 14564237461) (lf 15839133804) (lf 14564237461) (lf 14564237461)) (lf 17249001711))) (node (node (node (lf 2483134469) (lf 3227973) (lf 2483134469) (lf 2483134469)) (node (lf 15369412773) (lf 711652306692849688) (lf 15369412773) (lf 15369412773)) (node (lf 1153027620231151800) (lf 81372987424776) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 15101305037) (lf 140749300875302) (lf 15101305037) (lf 15101305037))) (node (node (lf 1138699) (lf 3375485) (lf 1138699) (lf 1138699)) (node (lf 25841409253391) (lf 963865988238589998) (lf 25841409253391) (lf 25841409253391)) (node (lf 128106595147973) (lf 8560181037701221892104) (lf 128106595147973) (lf 128106595147973)) (node (lf 7449944167) (lf 7969930297422576746566) (lf 7449944167) (lf 7449944167))) (node (node (lf 114908697043081) (lf 112163273539660) (lf 114908697043081) (lf 114908697043081)) (node (lf 9002857884217955877012) (lf 819754091852234792) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 12322920488879407054918) (lf 118757322850326) (lf 12322920488879407054918) (lf 12322920488879407054918)) (lf 7852679251)) (node (node (lf 1253401) (lf 7379382255796850196496) (lf 1253401) (lf 1253401)) (node (lf 516157) (lf 7896125303430559924288) (lf 516157) (lf 516157)) (node (lf 47834326425623) (lf 114362363281476) (lf 47834326425623) (lf 47834326425623)) (lf 3482023))) (node (node (node (lf 1105927) (lf 3408207) (lf 1105927) (lf 1105927)) (node (lf 1035923583015338118) (lf 1008889885857480728) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 11953940559313576148996) (lf 108860778528776) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 1585320401457348688) (lf 972885283463430212) (lf 1585320401457348688) (lf 1585320401457348688))) (node (node (lf 13758472331) (lf 783715955024183312) (lf 13758472331) (lf 13758472331)) (node (lf 96218744414351) (lf 1008911880117026880) (lf 96218744414351) (lf 96218744414351)) (node (lf 128107132035209) (lf 127552744914956) (lf 128107132035209) (lf 128107132035209)) (node (lf 16577781927) (lf 1153052362060709992) (lf 16577781927) (lf 16577781927))) (node (node (lf 10182836929063844724740) (lf 864777994370547742) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 105015777091735) (lf 1008916274136809512) (lf 105015777091735) (lf 105015777091735)) (node (lf 6510223437) (lf 8560181045397803286550) (lf 6510223437) (lf 6510223437)) (lf 7986896983)) (node (node (lf 101715094462601) (lf 6715326490739862650896) (lf 101715094462601) (lf 101715094462601)) (node (lf 1564827) (lf 10403020812) (lf 1564827) (lf 1564827)) (node (lf 135804116066455) (lf 127557308317776) (lf 135804116066455) (lf 135804116066455)) (lf 3195157))) (node (node (node (lf 11208351879) (lf 3539291) (lf 11208351879) (lf 11208351879)) (node (lf 3154468875) (lf 8264961083723387158552) (lf 3154468875) (lf 3154468875)) (node (lf 118210990497927) (lf 1153011673687425032) (lf 118210990497927) (lf 118210990497927)) (node (lf 1990885) (lf 1071984266475061352) (lf 1990885) (lf 1990885))) (node (node (lf 3154255887) (lf 810731500307120152) (lf 3154255887) (lf 3154255887)) (node (lf 3691421747) (lf 6715398556030482104350) (lf 3691421747) (lf 3691421747)) (node (lf 1679437) (lf 127552879132686) (lf 1679437) (lf 1679437)) (lf 15906726091)) (node (node (lf 12147925125) (lf 1008913530592428078) (lf 12147925125) (lf 12147925125)) (node (lf 9076653868811560468630) (lf 7527136368864564609070) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 5839151123) (lf 101166210285606) (lf 5839151123) (lf 5839151123)) (lf 7986683961)) (node (node (lf 1269907) (lf 7895990169053459496976) (lf 1269907) (lf 1269907)) (node (lf 4362592311) (lf 15570526312) (lf 4362592311) (lf 4362592311)) (node (lf 12691792317210438467608) (lf 17181769832) (lf 12691792317210438467608) (lf 12691792317210438467608)) (lf 3260709)))) (node (node (node (node (lf 1204363) (lf 3522871) (lf 1204363) (lf 1204363)) (node (lf 303139) (lf 8265060158517142978576) (lf 303139) (lf 303139)) (node (lf 175926223028284) (lf 1044942876092203076) (lf 175926223028284) (lf 175926223028284)) (node (lf 1810643) (lf 7969822192339821985828) (lf 1810643) (lf 1810643))) (node (node (lf 79791760605869320014209028) (lf 3539313) (lf 79791760605869320014209028) (lf 79791760605869320014209028)) (node (lf 15906250893) (lf 98966515908648) (lf 15906250893) (lf 15906250893)) (node (lf 57729796874309) (lf 7969822176946659196936) (lf 57729796874309) (lf 57729796874309)) (node (lf 6778560549) (lf 9076897063737167347768) (lf 6778560549) (lf 6778560549))) (node (node (lf 44531361882121) (lf 100066027659318) (lf 44531361882121) (lf 44531361882121)) (node (lf 134702322573461) (lf 7527172388865490616350) (lf 134702322573461) (lf 134702322573461)) (node (lf 130305886822541) (lf 118757188632596) (lf 130305886822541) (lf 130305886822541)) (lf 131407344877742)) (node (node (lf 118208171532435) (lf 918844288233209928) (lf 118208171532435) (lf 118208171532435)) (node (lf 4362543129) (lf 8265105214304626065460) (lf 4362543129) (lf 4362543129)) (node (lf 16443482261) (lf 2097328) (lf 16443482261) (lf 16443482261)) (lf 140753999085758))) (node (node (node (lf 4630814725) (lf 3162439) (lf 4630814725) (lf 4630814725)) (node (lf 30239724216359) (lf 7084261376612771282968) (lf 30239724216359) (lf 30239724216359)) (node (lf 1597507) (lf 6051207670890045292552) (lf 1597507) (lf 1597507)) (node (lf 14832738461) (lf 1153022670817132582) (lf 14832738461) (lf 14832738461))) (node (node (lf 11476787339) (lf 3473789) (lf 11476787339) (lf 11476787339)) (node (lf 11142328842320922066958) (lf 900818891990171700) (lf 11142328842320922066958) (lf 11142328842320922066958)) (node (lf 114912455614601) (lf 8560226073697495678984) (lf 114912455614601) (lf 114912455614601)) (node (lf 7449927719) (lf 9076734941847163109446) (lf 7449927719) (lf 7449927719))) (node (node (lf 936828446616682632) (lf 117660831678550) (lf 936828446616682632) (lf 936828446616682632)) (node (lf 65424767508519) (lf 1008905279020367912) (lf 65424767508519) (lf 65424767508519)) (node (lf 12322920488879407022094) (lf 135249997512726) (lf 12322920488879407022094) (lf 12322920488879407022094)) (lf 16577880275)) (node (node (lf 31337759301641) (lf 711654512695427088) (lf 31337759301641) (lf 31337759301641)) (node (lf 516147) (lf 8265060189303468556360) (lf 516147) (lf 516147)) (node (lf 103367511432038939215151126) (lf 130855037943876) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 3211529))) (node (node (node (lf 4764803079) (lf 3359063) (lf 4764803079) (lf 4764803079)) (node (lf 22542605918217) (lf 7379481339386699038744) (lf 22542605918217) (lf 22542605918217)) (node (lf 112713432342661) (lf 129751499767816) (lf 112713432342661) (lf 112713432342661)) (node (lf 141302345474265) (lf 1044943977013116998) (lf 141302345474265) (lf 141302345474265))) (node (node (lf 10537279629) (lf 864780748316999696) (lf 10537279629) (lf 10537279629)) (node (lf 7010555477762724118670) (lf 963882480913006668) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 8560226109437932765320) (lf 17181016076) (lf 8560226109437932765320) (lf 8560226109437932765320)) (lf 860233)) (node (node (lf 99516339626131) (lf 963877533244899358) (lf 99516339626131) (lf 99516339626131)) (node (lf 135802102669463) (lf 6715425586424339398702) (lf 135802102669463) (lf 135802102669463)) (node (lf 5436416017) (lf 11812503588) (lf 5436416017) (lf 5436416017)) (lf 16577880279)) (node (node (lf 119307280490633) (lf 7895918111459421437968) (lf 119307280490633) (lf 119307280490633)) (node (lf 855787295240175770) (lf 10403086356) (lf 855787295240175770) (lf 855787295240175770)) (node (lf 1108004270018969750) (lf 135253889826896) (lf 1108004270018969750) (lf 1108004270018969750)) (lf 3277079))) (node (node (node (lf 13356032135) (lf 3440993) (lf 13356032135) (lf 13356032135)) (node (lf 1400971) (lf 8265006119719660945432) (lf 1400971) (lf 1400971)) (node (lf 963880284776317062) (lf 7969741112153366380552) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 1990887) (lf 1108016362028974190) (lf 1990887) (lf 1990887))) (node (node (lf 96216999387275) (lf 918817891968114712) (lf 96216999387275) (lf 96216999387275)) (node (lf 12282388627) (lf 7895990176750040891422) (lf 12282388627) (lf 12282388627)) (node (lf 59928551661581) (lf 17181032462) (lf 59928551661581) (lf 59928551661581)) (lf 15772246187)) (node (node (lf 47830836387863) (lf 963869282075697204) (lf 47830836387863) (lf 47830836387863)) (node (lf 31339772813337) (lf 7896107279136445759534) (lf 31339772813337) (lf 31339772813337)) (node (lf 16309215443) (lf 118758396592166) (lf 16309215443) (lf 16309215443)) (lf 7047159865)) (node (node (lf 990895282651873428) (lf 7379508356586416799760) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 4228309023) (lf 16375832692) (lf 4228309023) (lf 4228309023)) (node (lf 123709622509769) (lf 135255903092846) (lf 123709622509769) (lf 123709622509769)) (lf 3211559))))) (node (node (node (node (node (lf 90119) (lf 3162411) (lf 90119) (lf 90119)) (node (lf 10551960965571011592206) (lf 7379517363785671557136) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 1581247) (lf 1044925283906158628) (lf 1581247) (lf 1581247)) (node (lf 14564270233) (lf 792724804888477732) (lf 14564270233) (lf 14564270233))) (node (node (lf 40133315338247) (lf 3162467) (lf 40133315338247) (lf 40133315338247)) (node (lf 11879669925) (lf 8265105198911463276568) (lf 11879669925) (lf 11879669925)) (node (lf 44535120453701) (lf 882802293115224072) (lf 44535120453701) (lf 44535120453701)) (node (lf 1925283) (lf 1153029269094957112) (lf 1925283) (lf 1925283))) (node (node (lf 96217938911367) (lf 86871888125982) (lf 96217938911367) (lf 96217938911367)) (node (lf 64325255864357) (lf 7896017198347805163550) (lf 64325255864357) (lf 64325255864357)) (node (lf 130306155323595) (lf 7674737325460087685134) (lf 130306155323595) (lf 130306155323595)) (lf 893029)) (node (node (lf 84023517546404981246148614) (lf 1008913531129298998) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 31339772715033) (lf 7084369478396991160372) (lf 31339772715033) (lf 31339772715033)) (node (lf 16443400389) (lf 17181229094) (lf 16443400389) (lf 16443400389)) (lf 1693417238545760312))) (node (node (node (lf 7158066364012550996100) (lf 3440961) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 1466531) (lf 810733705034629144) (lf 1466531) (lf 1466531)) (node (lf 141300197744817) (lf 1044949473161969744) (lf 141300197744817) (lf 141300197744817)) (node (lf 1663131) (lf 1153049058962374692) (lf 1663131) (lf 1663131))) (node (node (lf 110511187435657) (lf 3424633) (lf 110511187435657) (lf 110511187435657)) (node (lf 846773498378748044) (lf 117658213859368) (lf 846773498378748044) (lf 846773498378748044)) (node (lf 57730333810761) (lf 7674728314962298044424) (lf 57730333810761) (lf 57730333810761)) (node (lf 16443613413) (lf 1153030369411907652) (lf 16443613413) (lf 16443613413))) (node (node (lf 79724190736521) (lf 107215269888064) (lf 79724190736521) (lf 79724190736521)) (node (lf 134702591025301) (lf 8265105202209998159902) (lf 134702591025301) (lf 134702591025301)) (node (lf 8707854109071898132620) (lf 7674674278363839266836) (lf 8707854109071898132620) (lf 8707854109071898132620)) (lf 1657385143260479568)) (node (node (lf 118209782145159) (lf 1008923970718318659) (lf 118209782145159) (lf 118209782145159)) (node (lf 106115288703129) (lf 7527172402059630149686) (lf 106115288703129) (lf 106115288703129)) (node (lf 1098997070428668052) (lf 127555697705016) (lf 1098997070428668052) (lf 1098997070428668052)) (lf 17248813248))) (node (node (node (lf 10000375941) (lf 3424585) (lf 10000375941) (lf 10000375941)) (node (lf 88859811120682653817520134) (lf 783709901133512728) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 1614019) (lf 8559964864919107715080) (lf 1614019) (lf 1614019)) (node (lf 6376054815) (lf 9076843010646034153510) (lf 6376054815) (lf 6376054815))) (node (node (lf 9887797105876965343236) (lf 10940022851) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 131403519221931) (lf 900819991501799478) (lf 131403519221931) (lf 131403519221931)) (node (lf 128107132035269) (lf 9076842994153359736840) (lf 128107132035269) (lf 128107132035269)) (node (lf 16577798375) (lf 8781695123058330501190) (lf 16577798375) (lf 16577798375))) (node (node (lf 5570224147) (lf 89620801191966) (lf 5570224147) (lf 5570224147)) (node (lf 93696104730989123407855638) (lf 1008906378532012072) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 5436448785) (lf 140749300744214) (lf 5436448785) (lf 5436448785)) (lf 958579)) (node (node (lf 48932092846101) (lf 864776900026302480) (lf 48932092846101) (lf 48932092846101)) (node (lf 11584834534455200006170) (lf 747682759421771784) (lf 11584834534455200006170) (lf 11584834534455200006170)) (node (lf 119311441748119) (lf 127556637229126) (lf 119311441748119) (lf 119311441748119)) (lf 3195149))) (node (node (node (lf 4764917767) (lf 3539287) (lf 4764917767) (lf 4764917767)) (node (lf 31338833158153) (lf 7084360455804573614104) (lf 31338833158153) (lf 31338833158153)) (node (lf 13758931077) (lf 6125057697579801018376) (lf 13758931077) (lf 13758931077)) (node (lf 140752589652184) (lf 1071971072335528016) (lf 140752589652184) (lf 140752589652184))) (node (node (lf 13758472325) (lf 963849490866397200) (lf 13758472325) (lf 13758472325)) (node (lf 8781505959233624260750) (lf 819741997224230942) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 630859) (lf 91268994875406) (lf 630859) (lf 630859)) (lf 15638249700)) (node (node (lf 10537345173) (lf 109955995164712) (lf 10537345173) (lf 10537345173)) (node (lf 135802505322663) (lf 8264952088618760306734) (lf 135802505322663) (lf 135802505322663)) (node (lf 123709085524113) (lf 118758262374436) (lf 123709085524113) (lf 123709085524113)) (lf 135805189939383)) (node (node (lf 972878684850667668) (lf 900799095143464976) (lf 972878684850667668) (lf 972878684850667668)) (node (lf 12953559221) (lf 12349300792) (lf 12953559221) (lf 12953559221)) (node (lf 5973401673) (lf 134154915053656) (lf 5973401673) (lf 5973401673)) (lf 3440927)))) (node (node (node (node (lf 1204357) (lf 3522863) (lf 1204357) (lf 1204357)) (node (lf 105014031999119) (lf 7527136352371890192400) (lf 105014031999119) (lf 105014031999119)) (node (lf 12819226783) (lf 118759068229720) (lf 12819226783) (lf 12819226783)) (node (lf 761939) (lf 8560036937906308562980) (lf 761939) (lf 761939))) (node (node (lf 40134926016521) (lf 3285391) (lf 40134926016521) (lf 40134926016521)) (node (lf 15906201765) (lf 819742004069449758) (lf 15906201765) (lf 15906201765)) (node (lf 48933703852103) (lf 1044931879700856840) (lf 48933703852103) (lf 48933703852103)) (node (lf 1876069) (lf 1153030368606601272) (lf 1876069) (lf 1876069))) (node (node (lf 783713206245908618) (lf 13087506472) (lf 783713206245908618) (lf 783713206245908618)) (node (lf 93091568025198314593337364) (lf 7527091324072197799966) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 130305886871693) (lf 8781695092272004923406) (lf 130305886871693) (lf 130305886871693)) (lf 15906676941)) (node (node (lf 87421443301511) (lf 918839882200670272) (lf 87421443301511) (lf 87421443301511)) (node (lf 35737953542169) (lf 7527136372163099492404) (lf 35737953542169) (lf 35737953542169)) (node (lf 16443482329) (lf 13960085584) (lf 16443482329) (lf 16443482329)) (lf 208914994659388))) (node (node (node (lf 2483101701) (lf 3547567) (lf 2483101701) (lf 2483101701)) (node (lf 88255274414891845003001860) (lf 918820096091717656) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 141300197695665) (lf 76974940848136) (lf 141300197695665) (lf 141300197695665)) (node (lf 794717) (lf 1044931881714122790) (lf 794717) (lf 794717))) (node (node (lf 900803497552822404) (lf 3539321) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 1062952877562298508) (lf 864786796436258862) (lf 1062952877562298508) (lf 1062952877562298508)) (node (lf 99135754527527676485877828) (lf 1153029265873731592) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 16443547813) (lf 8560262135479863541828) (lf 16443547813) (lf 16443547813))) (node (node (lf 114908697059465) (lf 109964250284104) (lf 114908697059465) (lf 114908697059465)) (node (lf 9002857885867424759972) (lf 900815587817930792) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 5436399631) (lf 101165136543766) (lf 5436399631) (lf 5436399631)) (lf 202317388120144)) (node (node (lf 7896026202252887867526) (lf 6641512492847125954576) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 101717040857240) (lf 8265105215404137693238) (lf 101717040857240) (lf 101717040857240)) (node (lf 65426915254343) (lf 135252279214136) (lf 65426915254343) (lf 65426915254343)) (lf 3350935))) (node (node (node (lf 13221666949) (lf 3457357) (lf 13221666949) (lf 13221666949)) (node (lf 127005338427527) (lf 900803493189976088) (lf 127005338427527) (lf 127005338427527)) (node (lf 1613893) (lf 11812274184) (lf 1613893) (lf 1613893)) (node (lf 12986944728738600517712) (lf 1044936280431722552) (lf 12986944728738600517712) (lf 12986944728738600517712))) (node (node (lf 112709673787531) (lf 711647910458277904) (lf 112709673787531) (lf 112709673787531)) (node (lf 105015240155279) (lf 900825489059938368) (lf 105015240155279) (lf 105015240155279)) (node (lf 128106595131529) (lf 107761535320076) (lf 128106595131529) (lf 128106595131529)) (node (lf 16040911047) (lf 8707908156658962727000) (lf 16040911047) (lf 16040911047))) (node (node (lf 14161207443) (lf 810737553727979550) (lf 14161207443) (lf 14161207443)) (node (lf 101717107957911) (lf 1008911876090232872) (lf 101717107957911) (lf 101717107957911)) (node (lf 6510223377) (lf 7969822184643240591382) (lf 6510223377) (lf 6510223377)) (lf 16443547829)) (node (node (lf 10330573028832560971784) (lf 1008892088102420496) (lf 10330573028832560971784) (lf 10330573028832560971784)) (node (lf 1548443) (lf 936833943771676680) (lf 1548443) (lf 1548443)) (node (lf 135804116164807) (lf 135253218738246) (lf 135804116164807) (lf 135804116164807)) (lf 3408145))) (node (node (node (lf 11208302727) (lf 3391835) (lf 11208302727) (lf 11208302727)) (node (lf 10920940896786378440712) (lf 7084369463003828371480) (lf 10920940896786378440712) (lf 10920940896786378440712)) (node (lf 5839069255) (lf 7969732104954111623176) (lf 5839069255) (lf 5839069255)) (node (lf 106994141370981130044981282) (lf 1062968271127281752) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 1140973579) (lf 107212853936152) (lf 1140973579) (lf 1140973579)) (node (lf 12953460881) (lf 963857187447570462) (lf 12953460881) (lf 12953460881)) (node (lf 13758980235) (lf 108861181181966) (lf 13758980235) (lf 13758980235)) (lf 15638233288)) (node (node (lf 99516339626117) (lf 864786790463569966) (lf 99516339626117) (lf 99516339626117)) (node (lf 9076653869361651925142) (lf 7896026214343152943150) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 123159329702032) (lf 135250937036836) (lf 123159329702032) (lf 123159329702032)) (lf 7986913337)) (node (node (lf 253979) (lf 6641611572038928285712) (lf 253979) (lf 253979)) (node (lf 12685058205) (lf 13959913552) (lf 12685058205) (lf 12685058205)) (node (lf 53332287234073) (lf 130857453863016) (lf 53332287234073) (lf 53332287234073)) (lf 3178789)))) (node (node (node (node (lf 1204359) (lf 3359031) (lf 1204359) (lf 1204359)) (node (lf 104464276209806) (lf 7896107262643771342864) (lf 104464276209806) (lf 104464276209806)) (node (lf 1441187619047702584) (lf 1098979474550980664) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 778315) (lf 1044931881579905060) (lf 778315) (lf 778315))) (node (node (lf 79791760605864921497911300) (lf 3457393) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 15906250917) (lf 963857192145567774) (lf 15906250917) (lf 15906250917)) (node (lf 48933166964745) (lf 7231952413996934955016) (lf 48933166964745) (lf 48933166964745)) (node (lf 7315693605) (lf 9076770962947600744504) (lf 7315693605) (lf 7315693605))) (node (node (lf 9346855575561) (lf 98966986522676) (lf 9346855575561) (lf 9346855575561)) (node (lf 134702591025331) (lf 7527136360068471586846) (lf 134702591025331) (lf 134702591025331)) (node (lf 130306960662733) (lf 101165002326036) (lf 130306960662733) (lf 130306960662733)) (lf 909359)) (node (node (lf 118207768879239) (lf 1008911876090257472) (lf 118207768879239) (lf 118207768879239)) (node (lf 3825639449) (lf 8265042163909842763828) (lf 3825639449) (lf 3825639449)) (node (lf 16443449493) (lf 15973351534) (lf 16443449493) (lf 16443449493)) (lf 17249001663))) (node (node (node (lf 4630618117) (lf 3260741) (lf 4630618117) (lf 4630618117)) (node (lf 125906229436549) (lf 6420178589958019465240) (lf 125906229436549) (lf 125906229436549)) (node (lf 1153027620231151792) (lf 7674512142180183867400) (lf 1153027620231151792) (lf 1153027620231151792)) (node (lf 15101304989) (lf 7969822193439333613606) (lf 15101304989) (lf 15101304989))) (node (node (lf 1006739467) (lf 3391869) (lf 1006739467) (lf 1006739467)) (node (lf 61026049777679) (lf 1008901984512376878) (lf 61026049777679) (lf 61026049777679)) (node (lf 110514274869385) (lf 8707754990291166740488) (lf 110514274869385) (lf 110514274869385)) (node (lf 7047274567) (lf 8560226107782356140102) (lf 7047274567) (lf 7047274567))) (node (node (lf 114910844559501) (lf 117658213859363) (lf 114910844559501) (lf 114910844559501)) (node (lf 9002857885867424645268) (lf 864790088797028392) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 12322848423588385046542) (lf 127553416003606) (lf 12322848423588385046542) (lf 12322848423588385046542)) (lf 16577896691)) (node (node (lf 13745439023113) (lf 7526956208386795044880) (lf 13745439023113) (lf 13745439023113)) (node (lf 499763) (lf 8265060184905422045248) (lf 499763) (lf 499763)) (node (lf 65426780905495) (lf 118760409858116) (lf 65426780905495) (lf 65426780905495)) (lf 3547567))) (node (node (node (lf 1006706695) (lf 3440975) (lf 1006706695) (lf 1006706695)) (node (lf 1035927981061849222) (lf 6641611576436974796824) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 11953940561512599404548) (lf 114358336749576) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 1585320401457315920) (lf 1044942877501489220) (lf 1585320401457315920) (lf 1585320401457315920))) (node (node (lf 86321394720901) (lf 878297594512916496) (lf 86321394720901) (lf 86321394720901)) (node (lf 131403384971431) (lf 918844285615964232) (lf 131403384971431) (lf 131403384971431)) (node (lf 128107668906121) (lf 129751768203276) (lf 128107668906121) (lf 128107668906121)) (lf 15503777959)) (node (node (lf 86321931657363) (lf 918823944785068062) (lf 86321931657363) (lf 86321931657363)) (node (lf 135802505339063) (lf 963882476215304232) (lf 135802505339063) (lf 135802505339063)) (node (lf 53331750395921) (lf 7969930271034297679894) (lf 53331750395921) (lf 53331750395921)) (lf 7986798679)) (node (node (lf 119307280507017) (lf 7084261372214724771856) (lf 119307280507017) (lf 119307280507017)) (node (lf 1466539) (lf 10403037198) (lf 1466539) (lf 1466539)) (node (lf 1108004270019068102) (lf 129756331606096) (lf 1108004270019068102) (lf 1108004270019068102)) (lf 3277077))) (node (node (node (lf 13355835527) (lf 3318163) (lf 13355835527) (lf 13355835527)) (node (lf 7181033515) (lf 7379562404179991855128) (lf 7181033515) (lf 7181033515)) (node (lf 127007083520135) (lf 792724803009429512) (lf 127007083520135) (lf 127007083520135)) (node (lf 1876163) (lf 140753059053672) (lf 1876163) (lf 1876163))) (node (node (lf 3154370575) (lf 819738699561877528) (lf 3154370575) (lf 3154370575)) (node (lf 12282405043) (lf 7084333437505344225310) (lf 12282405043) (lf 12282405043)) (node (lf 59928820162629) (lf 129751902421006) (lf 59928820162629) (lf 59928820162629)) (lf 15906726059)) (node (node (lf 6641530511650192507012) (lf 819754092724666420) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 1515577) (lf 7896071250339426730030) (lf 1515577) (lf 1515577)) (node (lf 1761491) (lf 107763280150566) (lf 1761491) (lf 1761491)) (lf 7852597337)) (node (node (lf 1269899) (lf 8264925050528321617936) (lf 1269899) (lf 1269899)) (node (lf 4362592303) (lf 15838576667) (lf 4362592303) (lf 4362592303)) (node (lf 15101272279) (lf 130857722298476) (lf 15101272279) (lf 15101272279)) (lf 3309861)))) (node (node (node (node (lf 1335435) (lf 3359035) (lf 1335435) (lf 1335435)) (node (lf 319523) (lf 8265105194513416765456) (lf 319523) (lf 319523)) (node (lf 175926223028280) (lf 936857584546742342) (lf 175926223028280) (lf 175926223028280)) (node (lf 1810635) (lf 8560118002699601379364) (lf 1810635) (lf 1810635))) (node (node (lf 84122371432583) (lf 3252619) (lf 84122371432583) (lf 84122371432583)) (node (lf 12684927117) (lf 100066027552808) (lf 12684927117) (lf 12684927117)) (node (lf 44535120437257) (lf 8560117987306438590472) (lf 44535120437257) (lf 44535120437257)) (node (lf 15906709733) (lf 7674737355146901635140) (lf 15906709733) (lf 15906709733))) (node (node (lf 1224988445433233416) (lf 107214598799414) (lf 1224988445433233416) (lf 1224988445433233416)) (node (lf 103916265447589) (lf 7896107270340352737310) (lf 103916265447589) (lf 103916265447589)) (node (lf 130306960629901) (lf 127553281785876) (lf 130306960629901) (lf 130306960629901)) (lf 7449976937)) (node (node (lf 118209782145171) (lf 1008916274136809539) (lf 118209782145171) (lf 118209782145171)) (node (lf 3825541145) (lf 7379562420672666271798) (lf 3825541145) (lf 3825541145)) (node (lf 16443285653) (lf 107764488110136) (lf 16443285653) (lf 16443285653)) (lf 17181884606))) (node (node (node (lf 9463472261) (lf 3211591) (lf 9463472261) (lf 9463472261)) (node (lf 25841275035655) (lf 7379409281792660979736) (lf 25841275035655) (lf 25841275035655)) (node (lf 565315) (lf 6124994647185017716744) (lf 565315) (lf 565315)) (node (lf 6510338135) (lf 8560181054193896308774) (lf 6510338135) (lf 6510338135))) (node (node (lf 13624270987) (lf 3506557) (lf 13624270987) (lf 13624270987)) (node (lf 11142328850567594852366) (lf 918833290499686452) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 128107668906183) (lf 8560262102494514708488) (lf 128107668906183) (lf 128107668906183)) (node (lf 7986798663) (lf 8560262136579375169606) (lf 7986798663) (lf 7986798663))) (node (node (lf 936845489248256140) (lf 123155772080163) (lf 936845489248256140) (lf 936845489248256140)) (node (lf 65424767508503) (lf 864791188308672552) (lf 65424767508503) (lf 65424767508503)) (node (lf 12322920488879004368910) (lf 17181098006) (lf 12322920488879004368910) (lf 12322920488879004368910)) (lf 16577880243)) (node (node (lf 48929945346057) (lf 85771570970640) (lf 48929945346057) (lf 48929945346057)) (node (lf 516139) (lf 8265105225299742343240) (lf 516139) (lf 516139)) (node (lf 103367511405016791359471638) (lf 135253084520516) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (lf 3260681))) (node (node (node (lf 1543626759) (lf 3408215) (lf 1543626759) (lf 1543626759)) (node (lf 57727112241189) (lf 7527055291976643887128) (lf 57727112241189) (lf 57727112241189)) (node (lf 15369576645) (lf 130851011411976) (lf 15369576645) (lf 15369576645)) (node (lf 141302345474257) (lf 140750777352262) (lf 141302345474257) (lf 141302345474257))) (node (node (lf 112710479126669) (lf 864770297789153296) (lf 112710479126669) (lf 112710479126669)) (node (lf 8781505959783715651750) (lf 1008918477186793548) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 8560262138234951729288) (lf 8560226075896518934540) (lf 8560262138234951729288) (lf 8560262138234951729288)) (lf 860201)) (node (node (lf 10537312403) (lf 1008893184392585246) (lf 10537312403) (lf 10537312403)) (node (lf 100617327796375) (lf 7084360467899201519662) (lf 100617327796375) (lf 100617327796375)) (node (lf 6510223377) (lf 101166076067876) (lf 6510223377) (lf 6510223377)) (lf 16577880247)) (node (node (lf 119309428007061) (lf 8264852992934283558928) (lf 119309428007061) (lf 119309428007061)) (node (lf 1548349) (lf 10403102742) (lf 1548349) (lf 1548349)) (node (lf 1108003719927611542) (lf 17181573200) (lf 1108003719927611542) (lf 1108003719927611542)) (lf 3293463))) (node (node (node (lf 7305658333200028598407) (lf 3473761) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 1925291) (lf 7896107267041817853976) (lf 1925291) (lf 1925291)) (node (lf 1035937878814244998) (lf 8560036922513145774088) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 1892547) (lf 140753461706862) (lf 1892547) (lf 1892547))) (node (node (lf 87420906365063) (lf 963853888912908312) (lf 87420906365063) (lf 87420906365063)) (node (lf 16308953267) (lf 8264925058224903012382) (lf 16308953267) (lf 16308953267)) (node (lf 100344827939109294114947140) (lf 792724803412082702) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (lf 1071986469458493610)) (node (node (lf 47832447000599) (lf 1008905279020490804) (lf 47832447000599) (lf 47832447000599)) (node (lf 3825655861) (lf 8265042160611307880494) (lf 3825655861) (lf 3825655861)) (node (lf 14430134419) (lf 127554489745446) (lf 14430134419) (lf 14430134419)) (lf 1693418338862825560)) (node (node (lf 990895282651873420) (lf 7527082309176361648144) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 4228243487) (lf 16510050422) (lf 4228243487) (lf 4228243487)) (node (lf 123709622509721) (lf 17181818990) (lf 123709622509721) (lf 123709622509721)) (lf 3309863))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 3359023) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 10551960982613777399830) (lf 7527091316375616405520) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 12819292335) (lf 96768164585510) (lf 12819292335) (lf 12819292335)) (node (lf 123709622395033) (lf 6789149506826970382372) (lf 123709622395033) (lf 123709622395033))) (node (node (lf 13745036271621) (lf 3260771) (lf 13745036271621) (lf 13745036271621)) (node (lf 11879669901) (lf 86871887904798) (lf 11879669901) (lf 11879669901)) (node (lf 48933166964805) (lf 891809492369981448) (lf 48933166964805) (lf 48933166964805)) (node (lf 1990851) (lf 7674737348549831868472) (lf 1990851) (lf 1990851))) (node (node (lf 6420178585566483398790) (lf 107212988186654) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 64324987297813) (lf 8264952079822667284510) (lf 64324987297813) (lf 64324987297813)) (node (lf 114912724082829) (lf 7969885230639977381902) (lf 114912724082829) (lf 114912724082829)) (lf 7315693645)) (node (node (lf 87421443301523) (lf 900825483422728227) (lf 87421443301523) (lf 87421443301523)) (node (lf 3825655849) (lf 7379517383576880857140) (lf 3825655849) (lf 3825655849)) (node (lf 14161584277) (lf 12349472824) (lf 14161584277) (lf 14161584277)) (lf 7852630109))) (node (node (node (lf 1089541) (lf 3473729) (lf 1089541) (lf 1089541)) (node (lf 1351717) (lf 819740904289386520) (lf 1351717) (lf 1351717)) (node (lf 106115557171377) (lf 1044953871208480856) (lf 106115557171377) (lf 106115557171377)) (node (lf 120960373571738) (lf 828759099599945766) (lf 120960373571738) (lf 120960373571738))) (node (node (lf 684626317392527492) (lf 3449251) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 1062952877965000868) (lf 123155772080168) (lf 1062952877965000868) (lf 1062952877965000868)) (node (lf 48933703852041) (lf 7969876220142187741192) (lf 48933703852041) (lf 48933703852041)) (node (lf 15906676933) (lf 7969930296323065118788) (lf 15906676933) (lf 15906676933))) (node (node (lf 97316511015053) (lf 109961632350243) (lf 97316511015053) (lf 97316511015053)) (node (lf 134702859460757) (lf 810743593928343592) (lf 134702859460757) (lf 134702859460757)) (node (lf 8707854107422429315212) (lf 1153022669609173012) (lf 8707854107422429315212) (lf 8707854107422429315212)) (lf 202317522370664)) (node (node (lf 6715326495144419672198) (lf 5829855753602429288464) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 864792845495992472) (lf 7896107283534492270646) (lf 864792845495992472) (lf 864792845495992472)) (node (lf 1098999269451923604) (lf 129754720993336) (lf 1098999269451923604) (lf 1098999269451923604)) (lf 3162371))) (node (node (node (lf 11074117765) (lf 3539273) (lf 11074117765) (lf 11074117765)) (node (lf 88859811120685952352403462) (lf 810731499300388888) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 1630403) (lf 1153003977105915912) (lf 1630403) (lf 1630403)) (node (lf 778271) (lf 1153049059096592422) (lf 778271) (lf 778271))) (node (node (lf 1207006482449645572) (lf 85771571191824) (lf 1207006482449645572) (lf 1207006482449645572)) (node (lf 105015240155303) (lf 918834390011314230) (lf 105015240155303) (lf 105015240155303)) (node (lf 114912455598217) (lf 1153049057083326472) (lf 114912455598217) (lf 114912455598217)) (node (lf 15638257863) (lf 1153049061244076102) (lf 15638257863) (lf 15638257863))) (node (node (lf 10134659219) (lf 86865915215902) (lf 10134659219) (lf 10134659219)) (node (lf 93696104703966975552176150) (lf 900825483422728232) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 6510223433) (lf 7231952421693516349462) (lf 6510223433) (lf 6510223433)) (lf 958565)) (node (node (lf 48932092846089) (lf 900805697045331984) (lf 48932092846089) (lf 48932092846089)) (node (lf 1564861) (lf 96767426232328) (lf 1564861) (lf 1564861)) (node (lf 135804250415303) (lf 129755660517446) (lf 135804250415303) (lf 135804250415303)) (lf 3244301))) (node (node (node (lf 4765048839) (lf 3211609) (lf 4765048839) (lf 4765048839)) (node (lf 57728185999397) (lf 7527082313574408159256) (lf 57728185999397) (lf 57728185999397)) (node (lf 15369543813) (lf 792723703497785352) (lf 15369543813) (lf 15369543813)) (node (lf 140752589652176) (lf 1098992670099800144) (lf 140752589652176) (lf 140752589652176))) (node (node (lf 13758603405) (lf 1008885487811190800) (lf 13758603405) (lf 13758603405)) (node (lf 12953460911) (lf 864777994169024542) (lf 12953460911) (lf 12953460911)) (node (lf 876619) (lf 11812323342) (lf 876619) (lf 876619)) (lf 128108541542600)) (node (node (lf 99516071190661) (lf 123158389325864) (lf 99516071190661) (lf 99516071190661)) (node (lf 135801968320663) (lf 7084369475098456277038) (lf 135801968320663) (lf 135801968320663)) (node (lf 123159329734856) (lf 127554355527716) (lf 123159329734856) (lf 123159329734856)) (lf 1112522164304265398)) (node (node (lf 7969822186296669536392) (lf 918813493921382416) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 1581245) (lf 13153894427) (lf 1581245) (lf 1581245)) (node (lf 48934106505241) (lf 135254426697816) (lf 48934106505241) (lf 48934106505241)) (lf 3473695)))) (node (node (node (node (lf 1335429) (lf 3375413) (lf 1335429) (lf 1335429)) (node (lf 855771350710796430) (lf 7896071233846752313360) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 1564847) (lf 127555161251944) (lf 1564847) (lf 1564847)) (node (lf 761931) (lf 1153012775078117412) (lf 761931) (lf 761931))) (node (node (lf 40134926082057) (lf 3375473) (lf 40134926082057) (lf 40134926082057)) (node (lf 15906201741) (lf 864778000343236638) (lf 15906201741) (lf 15906201741)) (node (lf 57729796874311) (lf 1071953477465128968) (lf 57729796874311) (lf 57729796874311)) (node (lf 7047258181) (lf 8560226100085774745656) (lf 7047258181) (lf 7047258181))) (node (node (lf 783713206245908614) (lf 95668451639342) (lf 783713206245908614) (lf 783713206245908614)) (node (lf 93091568025198314593222676) (lf 7896026205547059920926) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 121510062301381) (lf 82473304375316) (lf 121510062301381) (lf 121510062301381)) (lf 130307833233612)) (node (node (lf 100615985504407) (lf 963875879145463872) (lf 100615985504407) (lf 100615985504407)) (node (lf 4362543157) (lf 7896071253637961613364) (lf 4362543157) (lf 4362543157)) (node (lf 14832836757) (lf 14496956504) (lf 14832836757) (lf 14832836757)) (lf 208914457788476))) (node (node (node (lf 4630585349) (lf 3178821) (lf 4630585349) (lf 4630585349)) (node (lf 10773348927598900822020) (lf 963856092365504536) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 869299194305118384) (lf 78074452492296) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 761933) (lf 1062946280223637542) (lf 761933) (lf 761933))) (node (node (lf 900803498022609030) (lf 3187075) (lf 900803498022609030) (lf 900803498022609030)) (node (lf 1062952877964951692) (lf 900815593455288366) (lf 1062952877964951692) (lf 1062952877964951692)) (node (lf 114912455614661) (lf 7674737322161552801800) (lf 114912455614661) (lf 114912455614661)) (node (lf 15369543845) (lf 1153040265016705092) (lf 15369543845) (lf 15369543845))) (node (node (lf 114910844559503) (lf 112161126056012) (lf 114910844559503) (lf 114910844559503)) (node (lf 9002857885867424759956) (lf 918829986595848232) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 7449747471) (lf 108861718052886) (lf 7449747471) (lf 7449747471)) (lf 1990771)) (node (node (lf 7896026205551489900678) (lf 6715299469142098378768) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 105565532897432) (lf 7527172407557188288576) (lf 105565532897432) (lf 105565532897432)) (node (lf 48934106488855) (lf 17181376568) (lf 48934106488855) (lf 48934106488855)) (lf 3416479))) (node (node (node (lf 13221798021) (lf 3490125) (lf 13221798021) (lf 13221798021)) (node (lf 819750800901554310) (lf 918817891967893528) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 11953940561512800755778) (lf 101164197019656) (lf 11953940561512800755778) (lf 11953940561512800755778)) (node (lf 12986944728738600517712) (lf 1098979475960266808) (lf 12986944728738600517712) (lf 12986944728738600517712))) (node (node (lf 10537246859) (lf 878288798419763216) (lf 10537246859) (lf 10537246859)) (node (lf 131404458762415) (lf 918839887569453120) (lf 131404458762415) (lf 131404458762415)) (node (lf 128107668971721) (lf 108861046964236) (lf 128107668971721) (lf 128107668971721)) (node (lf 16040911015) (lf 8781695132953935151192) (lf 16040911015) (lf 16040911015))) (node (node (lf 7748434236364146507923) (lf 810734798842003486) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 135802102669491) (lf 918844280247222312) (lf 135802102669491) (lf 135802102669491)) (node (lf 663569) (lf 9076626829067826954262) (lf 663569) (lf 663569)) (lf 134706416615604)) (node (node (lf 84122774184073) (lf 711647908646338576) (lf 84122774184073) (lf 84122774184073)) (node (lf 1564851) (lf 972862740790706184) (lf 1564851) (lf 1564851)) (node (lf 118211661586583) (lf 17181491270) (lf 118211661586583) (lf 118211661586583)) (lf 3457297))) (node (node (node (lf 13355786375) (lf 3473755) (lf 13355786375) (lf 13355786375)) (node (lf 10920940896786378424328) (lf 7379517368183718068248) (lf 10920940896786378424328) (lf 10920940896786378424328)) (node (lf 98531217821732469624815622) (lf 8560027915313891016712) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 1892581) (lf 1071975470382039128) (lf 1892581) (lf 1892581))) (node (node (lf 25840603766799) (lf 711652308504789016) (lf 25840603766799) (lf 25840603766799)) (node (lf 105564995960976) (lf 1008893184392364062) (lf 105564995960976) (lf 105564995960976)) (node (lf 15772246155) (lf 114358739402766) (lf 15772246155) (lf 15772246155)) (lf 7449976939)) (node (node (lf 10537312389) (lf 918829992434565166) (lf 10537312389) (lf 10537312389)) (node (lf 9076626847213796245654) (lf 8264961095818015064110) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 1008921229187940496) (lf 17181212708) (lf 1008921229187940496) (lf 1008921229187940496)) (lf 7986815065)) (node (node (lf 1286299) (lf 7084333429808762830864) (lf 1286299) (lf 1286299)) (node (lf 1548445) (lf 14496235547) (lf 1548445) (lf 1548445)) (node (lf 6510288921) (lf 134155988795496) (lf 6510288921) (lf 6510288921)) (lf 3195173)))) (node (node (node (node (lf 1335431) (lf 3424567) (lf 1335431) (lf 1335431)) (node (lf 855771350710796430) (lf 8265042144118633463824) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 1441187619047702584) (lf 891820488761327684) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 680011) (lf 1071953479344177188) (lf 680011) (lf 680011))) (node (node (lf 79791760605869319544422404) (lf 3482023) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 12685025421) (lf 1008893188419354654) (lf 12685025421) (lf 12685025421)) (node (lf 57729259986953) (lf 7305739390291907379208) (lf 57729259986953) (lf 57729259986953)) (node (lf 7852564549) (lf 8781695115361749106744) (lf 7852564549) (lf 7852564549))) (node (node (lf 44531361898509) (lf 98966516031540) (lf 44531361898509) (lf 44531361898509)) (node (lf 99517816152213) (lf 7896071241543333707806) (lf 99517816152213) (lf 99517816152213)) (node (lf 130306960629957) (lf 108861583835156) (lf 130306960629957) (lf 130306960629957)) (lf 16040943791)) (node (node (lf 118209782161559) (lf 1008913531800387648) (lf 118209782161559) (lf 118209782161559)) (node (lf 35737953443865) (lf 7896125296833490157620) (lf 35737953443865) (lf 35737953443865)) (node (lf 16443482309) (lf 16376004724) (lf 16443482309) (lf 16443482309)) (lf 17248936127))) (node (node (node (lf 2483200005) (lf 3293509) (lf 2483200005) (lf 2483200005)) (node (lf 1026919682161262724) (lf 6641539518842936737816) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 1153027620231119024) (lf 1153002877594271752) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 1810637) (lf 8560118003799113007142) (lf 1810637) (lf 1810637))) (node (node (lf 9597722763) (lf 3416479) (lf 9597722763) (lf 9597722763)) (node (lf 11142112669538808283150) (lf 819754098697355316) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 119311039013063) (lf 8781541966586139164680) (lf 119311039013063) (lf 119311039013063)) (node (lf 7047274535) (lf 8707800060372300988486) (lf 7047274535) (lf 7047274535))) (node (node (lf 114910844559497) (lf 117658684194902) (lf 114910844559497) (lf 114910844559497)) (node (lf 1499191) (lf 900818886352863272) (lf 1499191) (lf 1499191)) (node (lf 12322920481182422974478) (lf 129752439291926) (lf 12322920481182422974478) (lf 12322920481182422974478)) (lf 16443662547)) (node (node (lf 31337759301653) (lf 7895891089861657165840) (lf 31337759301653) (lf 31337759301653)) (node (lf 499755) (lf 8265105220901695832128) (lf 499755) (lf 499755)) (node (lf 103367511432038939215151174) (lf 127556503011396) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (lf 3383707))) (node (node (node (lf 1543577607) (lf 3457359) (lf 1543577607) (lf 1543577607)) (node (lf 8486322024707295297670) (lf 6715398552731947221016) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 13758963909) (lf 118756383326216) (lf 13758963909) (lf 13758963909)) (node (lf 1585320401323098192) (lf 140750643134532) (lf 1585320401323098192) (lf 1585320401323098192))) (node (node (lf 9731940485) (lf 810737552788455440) (lf 9731940485) (lf 9731940485)) (node (lf 131404458746023) (lf 963880281889751112) (lf 131404458746023) (lf 131404458746023)) (node (lf 8560262142083443769540) (lf 130851279847436) (lf 8560262142083443769540) (lf 8560262142083443769540)) (lf 1908841)) (node (node (lf 99516071190675) (lf 918821190502998046) (lf 99516071190675) (lf 99516071190675)) (node (lf 101717107859607) (lf 1008918473160097832) (lf 101717107859607) (lf 101717107859607)) (node (lf 5436448785) (lf 1153035863883120662) (lf 5436448785) (lf 5436448785)) (lf 7986667575)) (node (node (lf 119309428007063) (lf 7379409277394614468624) (lf 119309428007063) (lf 119309428007063)) (node (lf 1466523) (lf 140747891392526) (lf 1466523) (lf 1466523)) (node (lf 972895731106496662) (lf 130855843250256) (lf 972895731106496662) (lf 972895731106496662)) (lf 3162391))) (node (node (node (lf 11208417415) (lf 3375457) (lf 11208417415) (lf 11208417415)) (node (lf 10994736874783047434250) (lf 7527136356769936703512) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 127008023044231) (lf 6789149491433807593480) (lf 127008023044231) (lf 127008023044231)) (node (lf 1876131) (lf 1071986465498316908) (lf 1876131) (lf 1876131))) (node (node (lf 81604190059559036492267526) (lf 864774695835664408) (lf 81604190059559036492267526) (lf 81604190059559036492267526)) (node (lf 12148170899) (lf 7379481342685233922078) (lf 12148170899) (lf 12148170899)) (node (lf 44535388872717) (lf 130851414065166) (lf 44535388872717) (lf 44535388872717)) (lf 16040943819)) (node (node (lf 1237015) (lf 864790088998453300) (lf 1237015) (lf 1237015)) (node (lf 35737953558581) (lf 8265006131814288850990) (lf 35737953558581) (lf 35737953558581)) (node (lf 1990867) (lf 108862791794726) (lf 1990867) (lf 1990867)) (lf 7852597305)) (node (node (lf 846763051944411276) (lf 6715425569931664982032) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 4362592287) (lf 15838961772) (lf 4362592287) (lf 4362592287)) (node (lf 14564384969) (lf 135255768875116) (lf 14564384969) (lf 14564384969)) (lf 3326245)))) (node (node (node (node (lf 1597579) (lf 3350935) (lf 1597579) (lf 1597579)) (node (lf 1351843) (lf 711654513232298008) (lf 1351843) (lf 1351843)) (node (lf 175926223011896) (lf 972886381565771846) (lf 175926223011896) (lf 175926223011896)) (node (lf 1810587) (lf 8560181053094384680996) (lf 1810587) (lf 1810587))) (node (node (lf 110511187370119) (lf 3277175) (lf 110511187370119) (lf 110511187370119)) (node (lf 15906349221) (lf 105563585773608) (lf 15906349221) (lf 15906349221)) (node (lf 57730333745221) (lf 9076626821371245559816) (lf 57730333745221) (lf 57730333745221)) (node (lf 16443580645) (lf 7969885260326791331908) (lf 16443580645) (lf 16443580645))) (node (node (lf 1225023080250851340) (lf 105563585773603) (lf 1225023080250851340) (lf 1225023080250851340)) (node (lf 103916265447573) (lf 8265042151815214858270) (lf 103916265447573) (lf 103916265447573)) (node (lf 8707854109071898132676) (lf 129752305074196) (lf 8707854109071898132676) (lf 8707854109071898132676)) (lf 7449976913)) (node (node (lf 100615985488007) (lf 963882476215304259) (lf 100615985488007) (lf 100615985488007)) (node (lf 106115288719541) (lf 7527136373262611120182) (lf 106115288719541) (lf 106115288719541)) (node (lf 1098999269854691524) (lf 108863999754296) (lf 1098999269854691524) (lf 1098999269854691524)) (lf 17181819070))) (node (node (node (lf 10000343173) (lf 3260743) (lf 10000343173) (lf 10000343173)) (node (lf 56628003282983) (lf 7526983234382605828120) (lf 56628003282983) (lf 56628003282983)) (node (lf 581699) (lf 7231799291609604079624) (lf 581699) (lf 581699)) (node (lf 794719) (lf 1153035864956862502) (lf 794719) (lf 794719))) (node (node (lf 13624500363) (lf 3539325) (lf 13624500363) (lf 13624500363)) (node (lf 11142328850567594819598) (lf 963869286773473332) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 119310502125705) (lf 1153040260990173192) (lf 119310502125705) (lf 119310502125705)) (node (lf 7986798631) (lf 8707836089169320017990) (lf 7986798631) (lf 7986798631))) (node (node (lf 936845489248256136) (lf 123156242333792) (lf 936845489248256136) (lf 936845489248256136)) (node (lf 65424633159703) (lf 900819985864507432) (lf 65424633159703) (lf 65424633159703)) (node (lf 1712209) (lf 6125057705276382412822) (lf 1712209) (lf 1712209)) (lf 16309182643)) (node (node (lf 48932092846103) (lf 783712106733486096) (lf 48932092846103) (lf 48932092846103)) (node (lf 516123) (lf 8265105227498765598796) (lf 516123) (lf 516123)) (node (lf 103367511432038939215052822) (lf 17181474884) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (lf 3293449))) (node (node (node (lf 2617368583) (lf 3424599) (lf 2617368583) (lf 2617368583)) (node (lf 31338833174537) (lf 7895990173451506008088) (lf 31338833174537) (lf 31338833174537)) (node (lf 13490495621) (lf 134149546344456) (lf 13490495621) (lf 13490495621)) (node (lf 141302345441489) (lf 972891880533196880) (lf 141302345441489) (lf 141302345441489))) (node (node (lf 13758505101) (lf 878307490117713936) (lf 13758505101) (lf 13758505101)) (node (lf 8781442908838841073806) (lf 1008923974744932438) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 8560262142083443769480) (lf 81373390077966) (lf 8560262142083443769480) (lf 8560262142083443769480)) (lf 7047028777)) (node (node (lf 12147925139) (lf 95668450738216) (lf 12147925139) (lf 12147925139)) (node (lf 135801968418983) (lf 7379508373079091216430) (lf 135801968418983) (lf 135801968418983)) (node (lf 123709085556937) (lf 107763145932836) (lf 123709085556937) (lf 123709085556937)) (lf 16577781975)) (node (node (lf 119309428007049) (lf 783705503087001616) (lf 119309428007049) (lf 119309428007049)) (node (lf 4362575925) (lf 11007123492) (lf 4362575925) (lf 4362575925)) (node (lf 1777753) (lf 127557845188696) (lf 1777753) (lf 1777753)) (lf 3424537))) (node (node (node (lf 1122313) (lf 3490145) (lf 1122313) (lf 1122313)) (node (lf 11745452171) (lf 8265042148516679974936) (lf 11745452171) (lf 11745452171)) (node (lf 8486466154191170060422) (lf 9076545756577952743432) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 1892515) (lf 7305793459875714990136) (lf 1892515) (lf 1892515))) (node (node (lf 96216999387271) (lf 963877532842246168) (lf 96216999387271) (lf 96216999387271)) (node (lf 8929043885775664726162) (lf 7084360459103108497438) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 100344237589254090412032012) (lf 1044931880103510030) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (lf 1941613)) (node (node (lf 30238650327059) (lf 864791194952532022) (lf 30238650327059) (lf 30238650327059)) (node (lf 35737953558569) (lf 7896125293534955274286) (lf 35737953558569) (lf 35737953558569)) (node (lf 14564352197) (lf 129753513033766) (lf 14564352197) (lf 14564352197)) (lf 1693418338862825528)) (node (node (lf 8117414155484147122316) (lf 7896017190651223769104) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 12953575607) (lf 2097307) (lf 12953575607) (lf 12953575607)) (node (lf 119311441666201) (lf 135256305746036) (lf 119311441666201) (lf 119311441666201)) (lf 3326247))))) (node (node (node (node (node (lf 1106053) (lf 3457327) (lf 1106053) (lf 1106053)) (node (lf 10551960982613777399822) (lf 7896026197850478526480) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 12819292319) (lf 828753601303609382) (lf 12819292319) (lf 12819292319)) (node (lf 1008925627905540248) (lf 7305658340891777351716) (lf 1008925627905540248) (lf 1008925627905540248))) (node (node (lf 22541666230281) (lf 3309923) (lf 22541666230281) (lf 22541666230281)) (node (lf 15906250923) (lf 783713207050420254) (lf 15906250923) (lf 15906250923)) (node (lf 57729259987013) (lf 936845488643768328) (lf 57729259987013) (lf 57729259987013)) (node (lf 1990819) (lf 7969885253729721565240) (lf 1990819) (lf 1990819))) (node (node (lf 711647915559436422) (lf 10940022824) (lf 711647915559436422) (lf 711647915559436422)) (node (lf 93089501971846011145191444) (lf 7084369466302363254814) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 130305886871749) (lf 1153035863346249742) (lf 130305886871749) (lf 130305886871749)) (lf 893005)) (node (node (lf 100615582834835) (lf 900825483422752832) (lf 100615582834835) (lf 100615582834835)) (node (lf 3825655833) (lf 7527091336166825705524) (lf 3825655833) (lf 3825655833)) (node (lf 16443400341) (lf 13154779204) (lf 16443400341) (lf 16443400341)) (lf 208914994790492))) (node (node (node (lf 872488965) (lf 3506497) (lf 872488965) (lf 872488965)) (node (lf 10773132748219717271556) (lf 864776900563173400) (lf 10773132748219717271556) (lf 10773132748219717271556)) (node (lf 141300197728441) (lf 1099005862830047336) (lf 141300197728441) (lf 141300197728441)) (node (lf 1810525) (lf 936845490657034278) (lf 1810525) (lf 1810525))) (node (node (lf 7379382255801213173892) (lf 3473785) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 1062946280492531852) (lf 810743600907714606) (lf 1062946280492531852) (lf 1062946280492531852)) (node (lf 57729796874249) (lf 8560172030501967134728) (lf 57729796874249) (lf 57729796874249)) (node (lf 15906676901) (lf 8560226106682844512324) (lf 15906676901) (lf 15906676901))) (node (node (lf 114908697059469) (lf 109962102800456) (lf 114908697059469) (lf 114908697059469)) (node (lf 134702322458773) (lf 819750793317302312) (lf 134702322458773) (lf 134702322458773)) (node (lf 8707854109071898083468) (lf 91269531746326) (lf 8707854109071898083468) (lf 8707854109071898083468)) (lf 202317522370640)) (node (node (lf 7895918115861830975622) (lf 684626310882066448) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 105565532897460) (lf 8265042165009354391606) (lf 105565532897460) (lf 105565532897460)) (node (lf 1098999269854576788) (lf 130854232637496) (lf 1098999269854576788) (lf 1098999269854576788)) (lf 3187075))) (node (node (node (lf 13221601413) (lf 3375437) (lf 13221601413) (lf 13221601413)) (node (lf 100617059360903) (lf 819738698689347608) (lf 100617059360903) (lf 100617059360903)) (node (lf 1663171) (lf 90169080578056) (lf 1663171) (lf 1663171)) (node (lf 1843297) (lf 936849889374634040) (lf 1843297) (lf 1843297))) (node (node (lf 86321394720907) (lf 107212853870608) (lf 86321394720907) (lf 86321394720907)) (node (lf 97318524477583) (lf 963870386285101110) (lf 97318524477583) (lf 97318524477583)) (node (lf 128107668906181) (lf 78074720927756) (lf 128107668906181) (lf 128107668906181)) (node (lf 15638257831) (lf 8560262142076933308496) (lf 15638257831) (lf 15638257831))) (node (node (lf 12013707411) (lf 783715955963707422) (lf 12013707411) (lf 12013707411)) (node (lf 93696104730989123407757334) (lf 918839882200645672) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 663625) (lf 7305739397988488773654) (lf 663625) (lf 663625)) (lf 958517)) (node (node (lf 10330573028832560988180) (lf 918820095554846736) (lf 10330573028832560988180) (lf 10330573028832560988180)) (node (lf 1548467) (lf 828747552714588168) (lf 1548467) (lf 1548467)) (node (lf 119311441649815) (lf 130855172161606) (lf 119311441649815) (lf 119311441649815)) (lf 3162383))) (node (node (node (lf 9597689991) (lf 3277145) (lf 9597689991) (lf 9597689991)) (node (lf 57727112224777) (lf 7896017195049270280216) (lf 57727112224777) (lf 57727112224777)) (node (lf 8412634141899923931268) (lf 6789140484234552836104) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 140752589619408) (lf 1107999869354557520) (lf 140752589619408) (lf 140752589619408))) (node (node (lf 7526974222789667537028) (lf 89620667891736) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 11879702673) (lf 900806791724859422) (lf 11879702673) (lf 11879702673)) (node (lf 614411) (lf 101164599672846) (lf 614411) (lf 614411)) (lf 128108541542600)) (node (node (lf 10268876933) (lf 864786790262095907) (lf 10268876933) (lf 10268876933)) (node (lf 7010591510958326464662) (lf 7379517380278345973806) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 114912656949392) (lf 129753378816036) (lf 114912656949392) (lf 114912656949392)) (lf 7986913385)) (node (node (lf 972878684850667656) (lf 963849490866176016) (lf 972878684850667656) (lf 972878684850667656)) (node (lf 12953559197) (lf 13154607172) (lf 12953559197) (lf 12953559197)) (node (lf 5973401625) (lf 17181638744) (lf 5973401625) (lf 5973401625)) (lf 3490079)))) (node (node (node (node (lf 1597573) (lf 3391797) (lf 1597573) (lf 1597573)) (node (lf 87421510402190) (lf 8265006115321614434320) (lf 87421510402190) (lf 87421510402190)) (node (lf 1564831) (lf 17181311131) (lf 1564831) (lf 1564831)) (node (lf 761883) (lf 828759099465728036) (lf 761883) (lf 761883))) (node (node (lf 79790579942186610048679940) (lf 3408241) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 12685025445) (lf 900806797362266142) (lf 12685025445) (lf 12685025445)) (node (lf 44535120453641) (lf 1098975075229401096) (lf 44535120453641) (lf 44535120453641)) (node (lf 7047258149) (lf 1153035866164822072) (lf 7047258149) (lf 7047258149))) (node (node (lf 783713206178758790) (lf 95667981148206) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 101716973740197) (lf 8264961087021922041886) (lf 101716973740197) (lf 101716973740197)) (node (lf 130306155323589) (lf 7674521155976508391444) (lf 130306155323589) (lf 130306155323589)) (lf 1957999)) (node (node (lf 118208171548823) (lf 1008911876090232867) (lf 118208171548823) (lf 118208171548823)) (node (lf 31339638497305) (lf 8265006135112823734324) (lf 31339638497305) (lf 31339638497305)) (node (lf 16443449541) (lf 15570698344) (lf 16443449541) (lf 16443449541)) (lf 1711431637323710524))) (node (node (node (lf 1409392645) (lf 3195205) (lf 1409392645) (lf 1409392645)) (node (lf 12148056197) (lf 1008892088639291416) (lf 12148056197) (lf 12148056197)) (node (lf 9445602264933595545776) (lf 792711608869699592) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 1843421) (lf 1098975077242667046) (lf 1843421) (lf 1843421))) (node (node (lf 900803498022609028) (lf 3219847) (lf 900803498022609028) (lf 900803498022609028)) (node (lf 1433647) (lf 918829991964803118) (lf 1433647) (lf 1433647)) (node (lf 119310502125765) (lf 7969885227341442498568) (lf 119310502125765) (lf 119310502125765)) (node (lf 9003074085041038983332) (lf 1153049061109858372) (lf 9003074085041038983332) (lf 9003074085041038983332))) (node (node (lf 97316510998665) (lf 112160655638595) (lf 97316510998665) (lf 97316510998665)) (node (lf 9002839869819446395028) (lf 1008901980485435432) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 7449665551) (lf 114359276273686) (lf 7449665551) (lf 7449665551)) (lf 7986913395)) (node (node (lf 7896026205551422750854) (lf 7084234350616960499728) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 105565532881048) (lf 8265042170506912530496) (lf 105565532881048) (lf 105565532881048)) (node (lf 65426915254295) (lf 108864805060676) (lf 65426915254295) (lf 65426915254295)) (lf 3449251))) (node (node (node (lf 7231862348606289805445) (lf 3359055) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 1035927981531652258) (lf 963853888912687128) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 97926681079912863791333380) (lf 107761266884616) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1585320401457348696) (lf 140749837828152) (lf 1585320401457348696) (lf 1585320401457348696))) (node (node (lf 112710479093899) (lf 89619861667856) (lf 112710479093899) (lf 112710479093899)) (node (lf 131403519221903) (lf 963875883843240000) (lf 131403519221903) (lf 131403519221903)) (node (lf 119311039013001) (lf 114358605185036) (lf 119311039013001) (lf 119311039013001)) (node (lf 16577781959) (lf 1153049062452035672) (lf 16577781959) (lf 16577781959))) (node (node (lf 1220629) (lf 864780749256523806) (lf 1220629) (lf 1220629)) (node (lf 105015777091751) (lf 963880277192015912) (lf 105015777091751) (lf 105015777091751)) (node (lf 5436448841) (lf 1153022669743390742) (lf 5436448841) (lf 5436448841)) (lf 2023543)) (node (node (lf 101715094462613) (lf 6641539514444890226704) (lf 101715094462613) (lf 101715094462613)) (node (lf 1564843) (lf 1044920334828765192) (lf 1564843) (lf 1564843)) (node (lf 135804116164759) (lf 118761215164496) (lf 135804116164759) (lf 135804116164759)) (lf 3522833))) (node (node (node (lf 10134610055) (lf 3490139) (lf 10134610055) (lf 10134610055)) (node (lf 1400875) (lf 7527091320773662916632) (lf 1400875) (lf 1400875)) (node (lf 127008023060679) (lf 9076536749378697986056) (lf 127008023060679) (lf 127008023060679)) (node (lf 1925349) (lf 1062977067220303976) (lf 1925349) (lf 1925349))) (node (node (lf 2080514063) (lf 878288798956634136) (lf 2080514063) (lf 2080514063)) (node (lf 1466419) (lf 6641611579735509680158) (lf 1466419) (lf 1466419)) (node (lf 1053954476615417994) (lf 118756785979406) (lf 1053954476615417994) (lf 1053954476615417994)) (lf 16040960235)) (node (node (lf 12147990677) (lf 1008901984982138926) (lf 12147990677) (lf 12147990677)) (node (lf 9076653869361651826838) (lf 7379562416274619760686) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1728595) (lf 11812519974) (lf 1728595) (lf 1728595)) (lf 7986815033)) (node (node (lf 1302683) (lf 7379481334988652527632) (lf 1302683) (lf 1302683)) (node (lf 1564735) (lf 14496784472) (lf 1564735) (lf 1564735)) (node (lf 5973286937) (lf 135255500439656) (lf 5973286937) (lf 5973286937)) (lf 3227941)))) (node (node (node (node (lf 1597575) (lf 3473719) (lf 1597575) (lf 1597575)) (node (lf 1335331) (lf 7896125277042280857616) (lf 1335331) (lf 1335331)) (node (lf 1441187619047702584) (lf 936856485035114564) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 12765570287955020955674) (lf 1098975077108449316) (lf 12765570287955020955674) (lf 12765570287955020955674))) (node (node (lf 79791760605869320014209030) (lf 3506545) (lf 79791760605869320014209030) (lf 79791760605869320014209030)) (node (lf 15906349233) (lf 95667980976168) (lf 15906349233) (lf 15906349233)) (node (lf 48933703852101) (lf 7674674271766769500168) (lf 48933703852101) (lf 48933703852101)) (node (lf 7852564517) (lf 1153049060304551992) (lf 7852564517) (lf 7852564517))) (node (node (lf 44531361898505) (lf 100066498150454) (lf 44531361898505) (lf 44531361898505)) (node (lf 134702322573477) (lf 8265006123018195828766) (lf 134702322573477) (lf 134702322573477)) (node (lf 121509793800333) (lf 114359142055956) (lf 121509793800333) (lf 121509793800333)) (lf 16040911023)) (node (node (lf 100615985488019) (lf 918844280247222339) (lf 100615985488019) (lf 100615985488019)) (node (lf 4362543145) (lf 8265060178308352278580) (lf 4362543145) (lf 4362543145)) (node (lf 14832672917) (lf 16510222454) (lf 14832672917) (lf 14832672917)) (lf 17181884654))) (node (node (node (lf 4630683653) (lf 3342661) (lf 4630683653) (lf 4630683653)) (node (lf 1368103) (lf 6715326495137909162008) (lf 1368103) (lf 1368103)) (node (lf 1153027620096901296) (lf 82472499068936) (lf 1153027620096901296) (lf 1153027620096901296)) (node (lf 1810589) (lf 9076626837863919976486) (lf 1810589) (lf 1810589))) (node (node (lf 13624254603) (lf 3441021) (lf 13624254603) (lf 13624254603)) (node (lf 11142328850567594852390) (lf 864790094971142196) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 128107132035271) (lf 7969930263337716285448) (lf 128107132035271) (lf 128107132035271)) (node (lf 7449927751) (lf 8781587036667273412678) (lf 7449927751) (lf 7449927751))) (node (node (lf 792713258540826760) (lf 117658213859395) (lf 792713258540826760) (lf 792713258540826760)) (node (lf 31339772698647) (lf 963869282075574312) (lf 31339772698647) (lf 31339772698647)) (node (lf 12322920488879407054862) (lf 130851950936086) (lf 12322920488879407054862) (lf 12322920488879407054862)) (lf 16443662515)) (node (node (lf 48929945346069) (lf 8264825971336519286800) (lf 48929945346069) (lf 48929945346069)) (node (lf 499739) (lf 7896125307828606435400) (lf 499739) (lf 499739)) (node (lf 103366625961301253300994070) (lf 129755526299716) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (lf 3178761))) (node (node (node (lf 2617319431) (lf 3539279) (lf 2617319431) (lf 2617319431)) (node (lf 31338833174565) (lf 7084333434206809341976) (lf 31338833174565) (lf 31338833174565)) (node (lf 125907840344261) (lf 127552476479496) (lf 125907840344261) (lf 125907840344261)) (node (lf 123709890961617) (lf 972886382975057990) (lf 123709890961617) (lf 123709890961617))) (node (node (lf 112709673787525) (lf 819744752043212816) (lf 112709673787525) (lf 112709673787525)) (node (lf 131403384938639) (lf 1008916278163537992) (lf 131403384938639) (lf 131403384938639)) (node (lf 7969930299079227113608) (lf 135249326424076) (lf 7969930299079227113608) (lf 7969930299079227113608)) (lf 860263)) (node (node (lf 10268876947) (lf 963857187447791646) (lf 10268876947) (lf 10268876947)) (node (lf 135802102669479) (lf 1008923970718318632) (lf 135802102669479) (lf 135802102669479)) (node (lf 6510223433) (lf 91270471270436) (lf 6510223433) (lf 6510223433)) (lf 13798700558169410289718)) (node (node (lf 101715094446217) (lf 7526983229984559317008) (lf 101715094446217) (lf 101715094446217)) (node (lf 1400987) (lf 9932333076) (lf 1400987) (lf 1400987)) (node (lf 1108004270019068054) (lf 134154378182736) (lf 1108004270019068054) (lf 1108004270019068054)) (lf 3211543))) (node (node (node (lf 13355901063) (lf 3408225) (lf 13355901063) (lf 13355901063)) (node (lf 1433771) (lf 7896071238244798824472) (lf 1433771) (lf 1433771)) (node (lf 1035945575462789314) (lf 7305658325498614562824) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 1925351) (lf 140753327489132) (lf 1925351) (lf 1925351))) (node (node (lf 87420906365067) (lf 900803493190197272) (lf 87420906365067) (lf 87420906365067)) (node (lf 16308936883) (lf 7527055295275178770462) (lf 16308936883) (lf 16308936883)) (node (lf 59928820162573) (lf 135249460641806) (lf 59928820162573) (lf 59928820162573)) (lf 16040943787)) (node (node (lf 30238650343447) (lf 918833285130903604) (lf 30238650343447) (lf 30238650343447)) (node (lf 31339772813353) (lf 7527172397661583638574) (lf 31339772813353) (lf 31339772813353)) (node (lf 1728659) (lf 114360350015526) (lf 1728659) (lf 1728659)) (lf 7852466233)) (node (node (lf 990878240020267148) (lf 7084360451406527102992) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 4228309039) (lf 15973179502) (lf 4228309039) (lf 4228309039)) (node (lf 14564384921) (lf 17181802604) (lf 14564384921) (lf 14564384921)) (lf 3162407)))) (node (node (node (node (lf 1335443) (lf 3375425) (lf 1335443) (lf 1335443)) (node (lf 1368227) (lf 85772107841560) (lf 1368227) (lf 1368227)) (node (lf 106115691389105) (lf 1044943975603830854) (lf 106115691389105) (lf 106115691389105)) (node (lf 1728715) (lf 8560262117887677497380) (lf 1728715) (lf 1728715))) (node (node (lf 84122371432581) (lf 3375481) (lf 84122371432581) (lf 84122371432581)) (node (lf 15906152589) (lf 109961632350248) (lf 15906152589) (lf 15906152589)) (node (lf 48933166948361) (lf 1153022668803866632) (lf 48933166948361) (lf 48933166948361)) (node (lf 15638241477) (lf 8560181070686570725444) (lf 15638241477) (lf 15638241477))) (node (node (lf 1225023080250851336) (lf 105564056289344) (lf 1225023080250851336) (lf 1225023080250851336)) (node (lf 101716973625493) (lf 7896125284738862252062) (lf 101716973625493) (lf 101716973625493)) (node (lf 8117504253868195217548) (lf 135249863294996) (lf 8117504253868195217548) (lf 8117504253868195217548)) (lf 7449944145)) (node (node (lf 118208171532423) (lf 1008918473160097859) (lf 118208171532423) (lf 118208171532423)) (node (lf 101717107974297) (lf 7896071254737473241142) (lf 101717107974297) (lf 101717107974297)) (node (lf 990910679371776148) (lf 114361557975096) (lf 990910679371776148) (lf 990910679371776148)) (lf 16510730430))) (node (node (node (lf 11074084997) (lf 3293511) (lf 11074084997) (lf 11074084997)) (node (lf 88858040197222780681601030) (lf 7895918115857467949080) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 614467) (lf 7674521149379438624776) (lf 614467) (lf 614467)) (node (lf 6510338079) (lf 8560262118987189125158) (lf 6510338079) (lf 6510338079))) (node (node (lf 7453250302387237781643) (lf 3383707) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 97318524510375) (lf 1008905283047260212) (lf 97318524510375) (lf 97318524510375)) (node (lf 128106595147913) (lf 8707908112678497615880) (lf 128106595147913) (lf 128106595147913)) (node (lf 6912794663) (lf 9076770970644182138950) (lf 6912794663) (lf 6912794663))) (node (node (lf 936845489248239752) (lf 123155772080195) (lf 936845489248239752) (lf 936845489248239752)) (node (lf 93694038668630720082395158) (lf 918834384642424872) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 6510223437) (lf 8560027923010472411158) (lf 6510223437) (lf 6510223437)) (lf 1108019665060905138)) (node (node (lf 31337759285257) (lf 810733704497758224) (lf 31337759285257) (lf 31337759285257)) (node (lf 417835) (lf 10402988040) (lf 417835) (lf 417835)) (node (lf 119311441748167) (lf 114362497499206) (lf 119311441748167) (lf 119311441748167)) (lf 3326217))) (node (node (node (lf 4764852231) (lf 3473751) (lf 4764852231) (lf 4764852231)) (node (lf 57728185999399) (lf 8264925054926368129048) (lf 57728185999399) (lf 57728185999399)) (node (lf 125907571875973) (lf 135249057988616) (lf 125907571875973) (lf 125907571875973)) (node (lf 1153045214430691536) (lf 1044949474571255888) (lf 1153045214430691536) (lf 1153045214430691536))) (node (node (lf 10537246853) (lf 918823943845543952) (lf 10537246853) (lf 10537246853)) (node (lf 8781505959783715651726) (lf 783713199668396062) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 8560262142083443753096) (lf 82472901722126) (lf 8560262142083443753096) (lf 8560262142083443753096)) (lf 7047028777)) (node (node (lf 86321931657349) (lf 105564055535656) (lf 86321931657349) (lf 86321931657349)) (node (lf 135801968418967) (lf 7527082325669036064814) (lf 135801968418967) (lf 135801968418967)) (node (lf 114912724066449) (lf 108862657576996) (lf 114912724066449) (lf 114912724066449)) (lf 16577781943)) (node (node (lf 828746454143238280) (lf 819734300642836496) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 532541) (lf 11141341222) (lf 532541) (lf 532541)) (node (lf 6510288983) (lf 129756868477016) (lf 6510288983) (lf 6510288983)) (lf 3359007))) (node (node (node (lf 13745036271623) (lf 3514795) (lf 13745036271623) (lf 13745036271623)) (node (lf 15772016811) (lf 7896125281440327368728) (lf 15772016811) (lf 15772016811)) (node (lf 1035945575395639430) (lf 1153012773199069192) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 1990891) (lf 7674728341350577111096) (lf 1990891) (lf 1990891))) (node (node (lf 96217938927759) (lf 1008889885857701912) (lf 96217938927759) (lf 96217938927759)) (node (lf 1482805) (lf 7379508364282998194206) (lf 1482805) (lf 1482805)) (node (lf 100344827939109294114947084) (lf 140749300678670) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (lf 893035)) (node (node (lf 47832447049751) (lf 918834390481076278) (lf 47832447049751) (lf 47832447049751)) (node (lf 35737953558553) (lf 8265060175009817395246) (lf 35737953558553) (lf 35737953558553)) (node (lf 16443449555) (lf 130853024677926) (lf 16443449555) (lf 16443449555)) (lf 1693418338862694456)) (node (node (lf 1302559) (lf 8264952072126085890064) (lf 1302559) (lf 1302559)) (node (lf 12953575599) (lf 747687708499165220) (lf 12953575599) (lf 12953575599)) (node (lf 15101272265) (lf 17181868148) (lf 15101272265) (lf 15101272265)) (lf 3424553))))))
set_option maxRecDepth 524288 in
private def p33983 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x3efc6e1821f1f6a09546ce83650ede372a040c68f045101fe088805500ae014c028807f17b6337c6938d29058e04347b88407042101fe08c805700a6014403f8d8b19da35dc16386d31f7e3dc47da8dd106ca367c3b78dd880ff020403f80830222015c02980511f5611e43698f971f6a35e47e38fbf1f8a33c26bcc6d31f6a3e5c1638d791f8b33bc3bc8ce69f6b087c7e24f97888a3e5a7d5c4451ade1b4c7d54d79843e1b4c1638cf1096e35e47da4fc79ee21b4c222810d034211fa7e2c35504a535e66bc82529f8710243cc4fc1896e1ba22cac5830b2a18927dfc21f0d8e09427dec0b905a204127ddc69d0dc53ee617d83d89f6f18d42914fb5888a12dc362847c9c6f38cc3b68e369c831de43b78e409f670bcc1b44fb18032069a7d7c145035535e60ca8a4a88f3014423c8faf1af111e622284789f5f01447cd8d7b088a3ec423f86cf1f5d3ec60288f9b1af617447d7c76d1b013eb62568f909f573e6c7c8847f1b1e12d42e88d8d0eda365a7d4c443043a01340114fa78a1e15a27d2c5730c493e8e2588f989f43143c2b347d1915e1f427cfc6ad009a119a41ac87310693e7645787ec88f3171c25a84789f3712dc7ccc6c51f213e5e2e384b508f91fd60a383d88f571eac3fa40bf83e602fa15fc2c5057e0f62433c88b10cd3e5605d81069f27111423c4f91888a11ea7c4c6d305b53dfe2228f888f671fa432887b311011f7e7bf87de9f1f14cc7c6c7b10fc93e2e12a86cd0da21e7a7c4c6d308f53e1e36882529f0b05240d24f83828a069276fc6331dbd3e061f681f8909f213c7bfc8bf10e93df60b6815b00453dee0ab8167004507e631b81f89ef318d42cf4f77888a11fa7bacf670ca13dce22286d308fd3d960f68f649ee3087c36982549edf0f9c219489b8c62157428f47c591361f127b1c1ed1ec53db645f884e8fa7222c3e94f6b8c62147a7b4c8af105d2166369825290ab22fc42c47b18f6221527b3ceef10ed218643f886090bb1ebc42e4f658c723d8e1f381fa9ec320d443987f29ebf0f9477e4865905e22bc4324ee18c723b82771c66b1dc620b27aec1ef03e6041a7adc74707c21e2a7acc811114a22da7abc27705b53d5636186e09ea71a743a686790dc11bae37587730eea3682375cda30eee3772374c6e90cda1baa7a8cda91bc61de46f64f4f810e312a7a6c17108c6169a449c7b111253d2e1f2842c9e930e8c7734f4787a60b8a792c22104460f6277ec27705512bd6275862484273bf42b0855d0cba18c429e87a104262bd2787c6db0e5124963b487671bb9203e12d8d6a9007019c0548009020d1ed603781068f4f0fc4795460f8f621f3408e42759e361052109cf0f1e4a14f47708ac307be27141098a2907020fc420a88250f62224c41187af11462494157853d04ee09d455c83e9153e1b6c3958f470dfa1d040b485a10b4e188428884611e4e0aac375830f1b4509d61c083f1082a20943d8889310461ebc45188210f5a22cc407881f0f6a213c40d874705e23c843c5830b06121a4c37f86090c1a183c01a83c31e8e1b6c38d82290a6e1fac07587a7100609d27a3c77d0e523ce63a7870f0f3d084e5618381138a0fc420a88250f621f3479c81ef042603a408f8087153d3d1608182129e87052c1084f41916a203a79bc44708921892799c30f1e4d3c967878f251e823cdc1c683df1e523ccc4fc4ef19de21caa7a0c1ed07be3ce279fc16f08393cf620b8f3b9e361e3279cc9c51e622a3a79bcee107be3ca44e2841b10421eb44598f330e8e1e2c3048a8f1e6b03bc7764f3395fe3cc607786451dd93cbe1fa8f2d8e8e3cae20b8f1b0f153c967708f131e4a28a2794c2f31e4f09dc1f483d89e4b07bc10881a107323c942f38ad49e4b07bc10982111b1a36841678f2386b21e7a790c38d0e8e3c7e20a8f1d8f123c6e77788209e330fac0b0841c9e2f03cc4ea4f1587e60fc45b34f11847235ba784c2f106853c160b481e895eb3c14784870f0e261e7c5b7874f07be2bd40f78211042605d40378109017602e431285cf16f23c445b383f10702106440f87b510260d0c17782f107b22d741f58aac9e2307bc10883591e2629641cc85e71b412bd67808af49e133c247884f1383de06341084f119dc22ab2784cf0905da364a784cf050f223c24787cee115953c3634e86e09e130fcc7848f0b87be1062784c0f1104a1ec43e68893023a3b5439380c10dfa3c243b6876717de378c677810b042201bc08480bb0c4a160c2924f0985da365a783c7eb0fef22b43fb4f059dc2271277ec5610aba3bf4207840d0f2a275408589ef01e63c0a77ecefd081e10343ca810b1e022bd40788f038e2633d2780c0ef0c8a3bfe1ef8eec9dfb1e84207840d0f2a2c445b780ef0e2633d4085c10b00220432414c7b31051202e3d9880a91071e9c441866a900f22544034efb85762234402c8bf10093be60a280229def07bc1094ef58ae61682779c7270f1a3bc64478eef916a22ca776c1eb07ea10641038eeb903e3ba645f87de8fcf21fc3f34ee787c610b2772c3e905493b8e45688829dc307b40728edf87da07ea76ec5491db718f432841f983da058c0fc4ed98cfe19dc0f78211031e06343b2441d83da07e220dc41d0762106a76bc1eb0c7e0fd41024ed58e261ca232ac4e90a39194e32a86090ca53b4e1bf83f10835) (ReplayFast.packedGroup 6 0x1ba2853c0b5024a0422852c6710dc540a634d86e28133086c02b86bd2051025e20683d88003025c0008098a1470d5c12950a1887600b4228509f8dde1c627d7c1cf1f5d427636186e29ccb1a6c84b482f9cca20ba84dc02d2105426634e90978d8e1b8a84ac21b0d7e090a849c6c71f69424610f8252a11f103c3cd508d887a1aec2d5846ca11707740564295852a0a141ec50899ed220ea843c7650d923f22842c8730ff5170e2e18624a10710ec34a84509eff01e47bf50818bee41fe2b985d6a0fb1ccc3548688a0f702543dec8730f79074e0e9907980d202aa1b7c6cf00da11f21b6c36d079a0dba7f3c2191fcd41de2018f48a0eb171c23e50738016001c0d25071800e069a23bc44508ed1f6644587d8866701cc23d432f86660f1c197485980f22162837c18f0bad41b60b186370b4117162e28476a0d7157482c50698986419e34f86e0a0cb10243cd41ad835a344c0e08da0835b06fc0e28d18835306b400981a8a0c70e2482e5061a0c2418c6b282631b45418e13382691ab5418662b8c4d04ca311a82fc3f50c7e3f4282ec39b072e298a0dec1bd1a3236840da8d30837b417468981bd1a1941760e181b71a55416e0a28172a0b318bc2ff8660a0af198c2678664a0ab15743188526a0a7161431250518e661d32827c7330d521d32826c62f0cc1412e1a99049869a0f6212ac40708160952823c40506cd41160a281a6a087212445a88508453086401882289cc702d40824e619cc2398c38d8e5e9e8707bc7a18624a083056c81b503f8da2095281ec7a10ccd3f361ff8fcca077042413c80b5055540e61f2840308653b263838ec8902b229440a50378c6e107281ac2a5055a09e407341fb83da07ea819c0b501cd40c62ba873ea05f02d408347ad8f5a397a816c31102e540ae1108279004540a619c8242a04f0ffc2165025802a1a22811c43d00ca11b2810c2f307b1407e19883aea03b087c3668688a02f1fdc3db4fe98d9a01ac1284eb980ce3f923f6c0930fda399645787b898bb15f43124839907222b43db48b38026006408348a384ee0b62448cc5d0ece317a3d6ce650ece399a39cc6890e72189228dc6470f450a86351870d05421e447f4851b0daa163c7f5451b8d460c5c5f84437898e1b8218bc6c10dc50a86351870d1dc21d0437e870f05421e443ca851b1fee0c5c14b82871e4a0f6439b874d0b16164c18982f31e6e1a2438b86c10d963ae43d084370902180c2fa85dd203a407c36d87ad0e4e1ebe2a48aa48f5b177444788910f5a1ebc45988a320420e1c3bf900b202d40868058a50a03f1c9444887af11461e0c3bd8387070a1d54527501d95361b6c80e8724886f10dc80e87250db61b6459e501d911e1eb4459900b159110de21b838520131b6c6d14437886e17dc54f8aa3154a1b642ab900588d63aca21bc5dd153e2a9421b862b0db20e1c8024eb98f4617fc75c8dc31ba236d46d184832036402275cc7a30bfe17cc2ee86d920123ae480dc38707322e6a809c0050fd622b43d250098f4617fc2f9860114da404c53d8755070236aa18bc6a30e1a146c7fb82a11dc21d0437e870f062e0f241e9827705161c6433c874d0b264024194501984323d84116501796862d443aa85f516ad40562ff87a2a0271e8c2ff8a72a02322cc3d688770c9d403e1f98416a013403c804500d916e1dfc78fc7af11453ae675c900d07be3c5478f500d8db2403275ccacf15962b0423585470eaa3ae2807c3730bba1b6c806c78311461ebc4488724a01718ac3c35009a01222843d688b30f0e1e2431583df154a1e8454e500986e617743bf87830db22a7c2ff85f50f462a8c1ce90078eaa2a6a802c7831142400e3d688b30f0d113e21d844ea00322b441c4fff9ab2363c12d8d6e9fef1874311851e862f146c3ca879105420c5c7fb4ffd8006030a7fdc21904510c5e351829d07b21cdc18b874c9fef0a8c1f483e50f4618042ff8f531fed3fe603480a69fef0ebc6c28d970ede363a7fac9a70732278228dc2a10d461c3414c850b0a362f842bfc57f0c493fce1f087889fdf1b0437042a18d461c343c887950542187431186610a3e1e8c14c8ff31fde1d327f9c3cb085a188430e83230b3d3fbe33c86e31fd72fec5f7876d17e10a863ca86a30e1a3fac14c850b0a360a3415086610c4a0f643d18735085a0c4c3a64feb8f2a1a8c3868feb0cf21cdc31a8fee9fe310ec3468499089d3fbe3ca86610f460f947f6c71904ee0f627f5c6a30e9a18d41f486610a3e1e8c30f859f06460c64216828707b13fa628385150b0618927f3c3010d1e00d41154fe584ee02e40824fe3881e084210ac18f04293f86207879c9e27101c7894fd19fa2193a7efc63508aa147a7eec7610f353f6e0f583f902ee08127ecc1eb07f603cc1034fd787e63c2a7eac3df0c5618ec7e9c6511fa310647e7c87d10fe209a108c1ef04213f3613b82e505bd3f2e31687071de53f263d08fc788061e727e2c64303d605e41018fab8b723e5e42e87e29af3087401f86ab064208d221bca1f086b0fb40fa40af886e0f1421a40ad815e001c0564d278dea13ba23cc07708f11f761728f4a88ff22943ee4479888a1744367847e821b10343cf40838d421b9203fc05500ae0164029805100fe33ac6968d891aea0b1c10f8fbf1b86020c3688dcb0ede36741aa824c8107)) (q (ReplayFast.packedGroup 6 0x107c17651a5800a1f0406151a3807e02a2180c037060208aa8d0c061066e090a8cfc65d0ad546763558234a3370fa477e519981ba14828cbc189029946560c3902aa32701a40e880aaa32300fc0359186a31f00e434c90f70602463641b87ab0455462e03480a4a3131a647fd8f6121ed461e36386a1230b424412882d50469460e3568234a3030f3c154517f80821314054517d80d20744052517b808202a28bcc06d097e02a28bbc06d219145d627885668fe31f4c3f851738082132c05451718c7210728b7c5110ad945b61678108a2d70b3c8535169807243da8b3c6b504c209028b2c7b91f3a3fea293c05704c243c2290c5210c36149a8a3c7f7210a425400c9146a10b1afc03287f7210a0902156c145055a411271bc2d71c6d16062c68580a0a7018c8295163874210b28b0c3fd085d457e32787a510ed4576179832884ff09fc344515b8cee1c32816c4010865358e360909e9abf1a6c18b4ce199c23584295902d1ac612fc6af4d639ac614ac6b04ff189e63fc26b1d02d1ac612f46af4d639ac635846b2876d1ad635b43c8871f1ad1456620483d8a2af0b541d65155869606aa8a9c3230b3945463658f76a29f18bc2cf514d8bda177c4da514b881e3bda8a4c6310a39451e19a81aaa28b05740a64f8b80663e2a8a1d143163605dc5d2514382f605e4584514182f611b289fc3c506e144f6020913b8d3e119a89cc2f3065544de03580aaa26b0f9c20e513388020832898c2f5029944be03580a89e8b0be40a64e0f9e8a383a844d08908d944b631a912b8b3e44a630f851ea24f01ac720502d99c244948168d60a24b01b47c948b580da22d2891c54513d1448627580bea2331ea43fd510f89ea113a884c81f082d433605b85091a4d42fe365847ca0fb20fc84a50638d361b82816c52b1abd3e2e27a8ff09ea31a942334f4d818e008a7a2ce1304be380a720c2c91c6f1b3412848bf8da611f245ac6c508f922be0db90be85431bbc15048ad9c8238da452c21f1f151bae3758f50913b110c88c489580ce443a445c44320f9222603290cc910f1044831487f828e40b2040c219010121f631a8f4c840307ac100420783d6081a116c2190459089e10c822684570864115444d88761132229c43b08a508260f58208840b07ac102420383d6080a122c21b048908fe10d823e88db10f4236424184360902439c40b1e8920ae24e9108903320ac40c47e990561fa23e7c82b0f9d21ae43f886a909b21fc43e481d90fe21323dfc81d0f7d1ea643987a88fb721cc3ed484b912a212a400c89510011f3644a87cc908722944214811914a20423ffc8a50ffd1e9645a87a4909322d44244869917e21a2409c8bf10252216445889c8f8722bc3e14005915a0012335c8890cd521c6443866a90df2214335461790e2185a436c86d0c2d21a6434861690d721bc30b47a590d6185a002c7a500091ea63d48004886b07b421a511f8d9611da88ec6330cc1446e2f9904ca12b019484a436f888a0dba199c4450665095610f825484531a4c114421583de0852693c4471a4d3f663228fd89fcf09947f347dd87fe1f727dac0751f693ef60388fbc9dbf07b476f414d83e20532128c21f04a1093e10f824e89df111c27741f583da07d20fbc1ed03ed07f60f681fc846b087411a424d843e093223ec44508f90bf611182fc841f07bc107420d83de0832233c44308cd3e1e03a8f86a1c31b3c870509380ea424a85bc071216d3f762048fdc9ee301e47b84f9f88863e7a88cc51108cd445e011867b04a144562b985d2a227061401142ad81ee008a153c2a707920ab2888c4b31f21443e09480a4a21b01b47bb4451893a1142885c1292115442601b8450a20f01b47f4c6cb1f21146635285189e533c9c17642d5880a3ca2129c06b043e3fa436682d305aa094a882c06b21451ff640e87fca20713ac291425384a644061a483d8a1ff010426481d2a1fb029487dc00902113e1e10f83651f0d43e610f83570da2093a877c21f04a609441a482bea147087c85145c58d9e1712228c43b0d1a1142829c43d21dd3dce03c8f728b2f165c82950f788761142121c21b048543d61aa83aca1e7044c049503f80ea087c1b2903e90b3087c42c50f18052070404a50ef8b5a11b242cc35510b143b605b8624a1d701cc7bb50a38da2428a874c6f10c49439e377870ca1cb20bc04a4183828206dc0c150d983ae436283ac07720e916062c08624a1c71b1437050e1888a01dc2e8847ca1bf18d42d050dd8d8a11ee222806d08f51f1e45687c6a17b075485e50db8032043a0ecc1d921b300f405550d789021b8240dc4810dd10f0e45f881b078510de34f8436a1ab0a5409c50d388560bb2852c6c32149434626986e8a19f19fc38c50cd866e4252865c1d9007a029a864c4450d8a12fc23d50c7843e21622d3c1cd0155168e2d186190b4d431637190c38cde1c62852d0a50ec943063618fbaa0cf132c83350bf806e05042288183105a1f5645687d48a33110c0238518a17b17241ac81a8863b0c7418883d886a70d341a98294a17705040c150758d8a111425d9074a17315dc31250b7858e3efa85ac67b0cfa008a859c34b07b142161578108907f421441f45198a32119a858c5170a121892857c5cb0c4942b62e481aaa157073c1d5436386ba0d8c1ec50a98d8a12c483344c7898e) (q (ReplayFast.packedGroup 6 0x43da3f8c697060a1fc2783cf071ff51fb634c80390fda3fea3e3c2cf021519a612c809282fb01d41aa824c81eb086c3e387f7048208fc07a866902fa00129a8c007021d4d3e038810ea69b3f649a5ceeb082d4d265f4852917ed46a603c91a8980b30141308c0ca68f1b2c84f5345837616b482253438ce619d401153298d4a01042629328a68313443744c15891a126460a533f8d8e418a99ec1f103e6110c02080229833120c60c533b8d861e7a99ccf0704814cde00786889f130f5c1e881f303de043c7c48332a66b016423653338dde4072998c443088a136a8a9c59f03e207b430e862122a605ca997c6a526514cb611782a2a6571a9426093298a1e119a993c25d038a025285ac1f103e642d2335c7ab0cd54c7698e8228a64b12d47f4532380aa06cc0475321808200f42cf531f8c3a18842cf531d8fe61ef400052ef8c7e4bba85dc5a9066a01540d990baa22f087c88b531b87ea105a98cc17904054616369807923094c5e35286a30b394c5640a8822a6271bd431253118442087c16c530f8c6e02ec312530d8332067c011530b8ae6176a984c5730bea167a983c62909fd4c160438120a607101c0d08210a603137c26b86c51eed4bfe203818d04194bf63d8885ea5f7063c10852f9880e067410652f781de152c10392f58fbe194a979c7cf11014bc630f85d6a5df081c976c7df0c9d4b8e2fb92e2a5d73a9c65c84891d654ba6241849b19290b8637884ee85bb0b841e782dca5cf058c21a52c987d64b22972c2130acd4a5694a878ca59f1d8496752e382c6167a970c19303cd4b7e206879c9e3318cc78c52dd81b607da96dc5fb0cc14b6620187a125a54b5e368824ea5ab18ac7ad52898c660f9c20e84030f424a2421852d387c60e8c21852d180e20932967c19506d54b3645c86db2597224c39552c982c207d290bc3fb0e26191427180f3242d4b1e15d92130a6d4b16316878ca587091c1d552c18e7647ba95fc70f1f914af63d08664a57703cc94347e78fce0aea404c07504991f9e3f388089eb33d6418452198c5e486295cc3e7206d4ade178837b06114ad61f38430a5671d1c7f952b181b63d9227fc4e309fd2bfe57f87470615411e1239046a55f1c1c3c64e958db63a528b1c3fd22c53a5619a8239070a38d49408e94a55b213445452ab83c600ec954c06901514a9e1f680d903ea054c0af92090c36026c011902b24d204a405f52a58ac24a8e3188660a53b035494e52a184ee0b9c20682dea53f0e2420a529d8192008a94dc2f306594a663d88536a52f22c47748208a52b21ac45d52938f1a483c27d529189c613ea947c6db0f014a3638384faa51705d40f0528983b6198a930c3e124c14a1e1fc864302fe1d541048343250b20543f152838d52119a940c6cd049d49fe319841ca4fb150476a526b87da49aa93dc74724f318b43c552778ac2198293ac577029949ce12c8e2aa4e3091c07e82d8a4df20a4455526d9dde1e2a935c633241149a606c81f505520a8c0af9262a4cf19140798208a4cb0a8c931c6a7046949861858811116e1e2a92fc6db0e5549767788786a4b70584196525991261ca2912c3e505ca489292bc5730ba949562fd8662a4a7138c29b525182d20cb2927c6db0ef949360388022a4971c1c3c351fd87b20bf433891fca493159c33352478aaa3f2a922c3e52455490e033810ea483042c67f523f91762134325523d9f1a14da90ec40b243948ee2ef8652a4731b3c23b523787ca0bac9155217a42e14da91aceef1eb548ce83981d2a4630cc4917c3d3054948b61e782a4a457100c3d08432a453184c27f50cfa10e1b248675227880610c2912c3ff08653afe2f18ebea44711ac2de52218c6644d290fc17b0685487607f8ef6a43718043178662a43317cc33152179f1a082290ac6c7049d484e4058856a4231b3c23d520f903a22ea906c8b71e3e1e0a905c4ef0c49482606c81faa40f1a94902c2a3240709ec386520180963d428ffc6a30e9a47f633f870c9dcf0ff41ce8ee6a3f71ec429951f98c663d8a8fbc63303f547d603b8f92a3e71f343f2504580ae124c35f8095107211b24d4c1cd208926964d480f3134922d625f88b49df301bc77c51f18d7e09028f7c14705f9436e03790db035d01fe01587b91f3a0202000c09500fe00028f6c0731fd147ae3608082a1cb00b40e290e52105114601490f1105e114271bc0711c6d47a633c90ce8a2f011c28b8466a3cf00a424f90f6a2df13048b751c38092470a8f2c69922d1478e0038234a3c31cdc17e51df8d420c5a8c2c6ad009a46128eec25105aa42428edc85b0b69476605b8d26a3af00b404a50f3804e014c87951d580920c9c8ce51d3864208d28e8c5bf0c49473e28086248fe31fc411551cd858e429a3ddc7d30f75472e256889ca3931a7c261889ca38f01348c3489d808e22728e2c4ff109621b28d5c69f2355470e35091bf863e08d2181c303237d470634c844ea35f1b148d751b38d72009c08991b2a37f1a5c115510f8d32443a8dec6a10dc546ee27486faa3730bcc1b547f18fe205428dbc6b9048146d61b68337167946ce1598093202e09028d8c4cd0dd146be25b8332a35b1b1425d86e6a1df04b408442bf851e43bc3368235061e0a0c15f83d9069e09328d5c4b108cd46a63698250a34f0a0c1ec42cb851e0a0c18783d90596) (ReplayFast.packedGroup 6 0x4eb29f8c2db27d20b7a13fcf2504fe0f629f7c2ef07a60d0411b82e2a7db03bc58753eb87ea0fc458753e980e242429f3cce516962dd45d092d11e214f9608c8cc8a7c7007408453e187b20c3c15153df85ee0f62357c74b0d5d4f76338866d0ec94e169c28330a7b7042c9eb8cf8a7b30f64792827b0d114ee61f493b8a7af03c40778afaa7ab4d2c7ed53d184f2469e1088ef700de0422764c3e9061e469a718c01903550c461888ec90f464f449de870b16ea2d2c17686db1ce6357c371909d0d8e3f0c718823917414f4e9ac908ea7a32ff44c88995081a3c9c17b93bd0e121c2c344871725bd4f3e2b48ddaa75f019c1074ec986221e8c9cd840d0a9a3b249d78ad09d933b245d953cd9896303c6b7510d89be443426a4c0f80d60932188cc0f0f461bf41ef8373083620844128eef11261e243c687410c5a2ff437e939b081a0b5479383ad06224efc5aa854d24bd3cce13b83e917c23ccc1514c0f8f46303a9e5c4550a394f260778645040d303e607939aa78f423c9ac8fe0a78b36f460d8d6ca78717d492b53c1845e0a9a607cbfd22ae103413b8c0f277a2ff4794831306224efe22a86030b454ef62b493bb8a9a376a607c3e9181e4ee615293b7861e0f629dac40f0f3d4ece0b781fca7631c5c34453af84ee0fa40f680e51e4e4e9618782aa972f2e5c37e8b8f27564e929d6c75b0d114dd631b9374972f1e8c2a693a3172d4eae1cb8b38972f2e5c764c5691d914ea62a184fea74f03c467251bb84f646ea9d2cb8f07be1e8c20d8821104a3bbc449878d0c121534393870f1fc23cd458253a39dc22afa9d0c7410b454e7e3218206a73b0fb407282a8a7370bb46cc5399905210629cbc40707b14e5613d86fa9e7f0fac79f539382fe4e4632182049de31c1c2aa8ef125894e3e30f851ca71b0fa40b780e503f94b1638392c4a71703040fd538988ae1aba9c3c39508354e161e982aaa6ab0c541555327854e0aac13b82eca63b0bbc19652a7a6e24a9a1a3c487068d0c1601a8304907f1afc41f4f89a6aa3e22987c1ed261d4bde31e92f6a367015c993403180624c72228c49d08a1305602e91b28d2f10049b2422b8d2e08aa1eacc1507a94b3e20492cea5c715cc97153078a7e4c1a98cc64326314c8e0149322a4b70fac92d4001804e0002293c4a90a4d45b6096916ca21f00c48875189807246228aac14922a9473603891cca70704b43e351c1807247028f8c06523e14e0624f909a935301a44d4520987da482279fc6371e7d171622285c4a6ff100477b4f2187be3c82439c1ef10e50c661f381f8828f0c640a3513d899644f245fc079117d4df620092faa6f718a49bcc5510ca14dde7cf851905454dd620e81fb016a3df29b9c16d03f94dc606c92c8a6df036c973536d8f463f829b5c39908353eae7d58204a6d30fac0fc53678c8605e4102536585d610ca9b1c18d080e0d9a926c2db05be02d4926522f87d248bc19553618aaa04729a9c63903f5145628385150c490d1e016868d068e42269a98094868f1acc016868d0bce422487b4345868e0ee41a251e18c8a3e3c101425584aa0842182c30502a1051e0a391e0a2cf015c8b350dd9ed2479267ec4cb21b933ee0348145039a06aa41fd053107e4682617cc2f19fa098467d534983e207cc9a4535580e64d529afcbd102262f4a115c30504554636037810e9ec32f9c5f7848517d1306e34c8f60982f1a6401c918c982b305460d8487182d3c5e78b89ee9ec300e47b0518da1060c148c6535b80721a647fd507b8d8e41ea997c0731eb9409600b90249ec3113c7b08ffaa1af130c997507b8d36435a180c301037e41ec3f943018d320c029a4c21d008a008a9a1c68d089d4c7e256932ea2a73dd43c64c018d961c625e3cbc717c12ffe03b85d2978f454c5fa46e580e21b925e1cc01179e2f0c12f8bc697832ffc5e08bc304ae2f1a8a9c02507a20a4c60490e38d36357c851d09d0f3d300e60190a3179d30663b08370981330245df4c118d9a0b2484f4c0797c609a45f84c01983230425ffcc0104c609745ff4c01980e09646004c0997ba099c5f84c03a1c6302412c8c02a1c709841338bfe982330441308c06a1472f0c12d8bc0983309a412e8c0887ab0f5461146e583e607bc16381048c3b073405240258dca00947328bde804b00945f182570c392fe65fc826504be2ffa5fccc0104b6301a372c02517c62fc4132861da6b62f72012c02503ba187437290a31cca3faa372c61d004a1b9437480a1216a40a230ec025013a01ac30e86e597c24d741498bdc8c3b1a6c6af8f5507a21e7a1eacc19183d00968a98025008200fc01d803d17c20f5433786770e122f445ee8be70d3218745f584f517f208b43f9883523823e2c24086e517e12fe65ec82ff060a47fc5fc461d826a1874056501f8d36438a1ead15307aa02b4003803d00824c7c25e84cf17d23d745f5852b17a51876267931e87ab454c01d8be10082188c30e813505d6147c8a9803d007e0f2c1ea870d0d46407a8a9d35b17c2454c05290b526860b9c37190b504a24d7a9a1c1f103e64d0a8a9d15300d64d6c9af8d5f17d601b49a4535f97ba4d765ef825b17e14d6e1498be0a6b31b2438c535789961ba28a9d153026a2f828a9d3290c3a188405684cf22a543c641790f0a6ab04b47ae51d38d56474a9a9c7b91ed2)))) (q (q (ReplayFast.packedGroup 6 0xa549d94bab97024d845d5811129162db45878a7101da021c1cd8ce7189a526603394a70149522e0888385291635c411c8a5f010e05dc6268d2b00d23e149cd4baba6c22e04a51949902ea1b6c5878b6d01da04440b481df295201f45d594a5273d52a60f194a90bfa1ba467854a983c6077c2fe80670152529e0048104a9332c3c5b680ed022252645878b6d07f603b410094a504ba3482a52c7e50f9a500aa51c3851a41522e7368afaa6c32e041f4811128c62d0c576936114a205dc1c38d2b19ce01bc7c2948aa6c32e045768b4328c62cbc9b0817502fe2d5c0b485f703c54d861fb82010fca1f345528ee125922d540609360a31741cc8c5549fa93e098c12e8d56a93f312412b8c46a6c74d8c12f825d18ad4d8e6bd826918912e06a4d811103de2e04179836726c606849cd949d87d20bcc889836908621d7c3c88f2507b20a0c14383290656164ca4e8fbb20c15276528896516ae4eb42f3869d1bbf377c6f0871b1bb92e06a4d8111293a527c5c0946115912e069be8e6d17020e1436d87551b5642946d154a18eea1ca2a4fd49d02225184552549d8222527c52f8b2f16da021c1c1949d1899527ea4f94a11cda29c4043839b189939b611c8e6ca9433cfc552503ba13e40eaa4fc111293b527403480a50012469aa4ec20d21fb019c87e549b82220bb2a4cc10b19c54e6e1f4806927360292a4bc2651aad4e6e117939aa92b0fa4117816b06511b963728bd2a87f50fc5d0549380d206aa3e7c11f0e521f3c44c5491978608c4371548f97c20b52a46c0751c81512e1f483d928960594815548b97c6339c1ec806f1fc948be118922ea9130b7c16c86cd290f01ac8484e6d870a35c2735ce6d1cd21c6c735421588220852a38c40d28e152161f4917101ca0c7c151548388163c9a9d9c63727653dc696b8f71049a01d42ec4c7198e2096c662548182ee34a215ac2b5077e0cfa9cdc03d065108569cd9441042951f63d18d98842b08541d6939b28820854a3e547f810e3132a3ed41f0f4636b2a3dc3d306614e6e3d18111273551e61ef878aa8ef1d843cf53db82224f6aa3ac6230df551ce38b810ca8e31c5c38a93f48c1f1534307546f8aaa2ef2307d3c901de183aa36c849275151ae38e811ca8d31b643c154678c863bb2a05c2f3031a4d8c1b586d128155196206871705b650ce36893b4a7db1b6c6c753eb881e229299cc0ed1dd938f61e782aa9a430444a1949838e1e1d3c9da4215822238f417f89830f4636641f482ed04ee0abc1b9841b103e204c7748bfd0dd20e7c0b4840d07b23b24177831305ee08549f593ed1a4237c46b68dff0ece00d43478341068608b435a825b00c24ce2a31cb2f01da2bb2a30c40f2861517e033806f03c151760ea8210a8b70fd49e454598832515e40f8ee9279151560c984710bb1514e4128412a8a3186430f8524a89f0e5c20d543984464ef2439c40b2592033406f88732886008aa0ec54d1b15496e9b682cf1ded38f671e94410f46496a10ac40d0f464b7c8478717059e08543b2511384f60f620c5c18b22254fce03380a8a4b750746d64e3d8222513ca1c93d7022250e417992cf28260fa41ef8419103e20847748eef27e6058492d8e3d28594fce9f98ab2a89f04443d182ed283a393aa26c40f01d23bdaa25c3e907b20ca4117902aa8730fa417994388c1f183c3f25449830a49d29f9ca95273e2b72954c1e92552078a836c5f70ae641b271ec6270c1218b40fe820701ca2c825cbc98327e638f45cb544787f6081aa13ceef0f1938f6a138e3ca8830b543d18bfca84f509c5684e3d9c7a2c5c5d083f9288251163878b4b0c8a03bc2a682070fca224c7875441a7f25102a21c1f105ea3c9aa20cba11c7a2c5c5ba943f81da0fe43898fd90fca201c15e8239169538f6789854d1c7a4db474a8717132226540f7840f1e4e0bdc38a868904620fa43c88d5584ee2e843b28215031e0b5c1678d55054a1c2c2b453ff82064ffaa1ec22f02ca0cba71ece3d1d2b1e8c8474e3d96ea1c4c9b693590d9219bc5d08b7516961b8c74a4d559c7a355419b8e8ea8770e1c673539f81da0fec9cf540ba6c60634a058250a87310240f79363031a0f64107827900e20422a1bcce725a235c2a1ac2391ae150ce08593d719cd50c6a1492c8a85f0a0c195542d8e821e2aa15c455261150a677b80b5234d509e1f4840905e607b40b083d906520a240fa542580ea0942a11c3e927a34f441ec542182b205ac01153ed961e191458793ed040d507e1cc838114e150761cb838116854f2e31a93caa8373bac20c541987ea0e649a59366a82f3bac1035415872e0e64528498393065032a09c3f307ea2beaa08d30d0421503e37782a4a81b1e8c9cd540b80e2083a452c8a500e23bdaa04c66d2185501e0bd81c6a80b0f6413d8718a807153408f540187a60f2419553ff8202008a7a1c2111e8606aa4c1cb9727e6260a9fec2f70e7d4fee44988249307260c9fcc7a325bd4fde3168adaa77b0bd401149838f46260a92cc0ef15d9306e92c882493074ef413b83e913061c2c11882a50592115c27884811b5a360c6b68dbd04ae306a4c1c7150e2e10345fe82d527ea260c9fb8964a77b1e8c9de53f786fa36b29fac3e91e4e3c9417b8688a7e70c445cb538f8c6a11549c7859c8fcf3f641fd87e6a77f05a49df53ad8ebe) (ReplayFast.packedGroup 6 0xfc420954a78d421a7419754a5829e07f28f9d1f30401528e33f86770ec952762fa8573293711547bc5491903222aa119c233065d522e3688764a9031e44a4054858442087c16d548185a60da2a31c5730bea18d422a859ca89706740cb8022a88b50f4a20c07505b150fe1fc93c8a87b0b7c16c86cd212150de08c8dda989318d47d24c4798ae312412d8c46a83f103ca14541d800e0422a0ad39b014d487e3aa921ea80715ec31247e38fc611fc0e349a183da3cdc31c89a0a7f3101c1b4539785e64e5a9f3c06f03494f363208f6d10aa14dc30a85b8a75f3c6c20c538d89e6470299dc6350a3949ce1cd81c8a4b7068410647e78e261f9a823c2f3259d31ee1328e2a98c731d4631826518f53f969b18c4d1ae209846d14fab8d824cea731c0f10239384e3218faa9c07398c0039032932326447099273191526464c8826104ce380a7aed41f06762d2a799c25b1ae13ae6033806b05b13a3e2b48d8a9aab06448234c65a82a2d2c1cd8a7894e30fa41878fe49323319412d8c72914b1004218433b870a0e6c538431181da092e11c8385286d0856125840d042a092c2018b75081e2c5c204943e8497229419d948f0496085419d8311114a3d7458b8ba107f251144c84b6d9dc22b424c8c33b04964fe2188c2150496265419d8277022235544528f5705b21c3c0748991162e0c445b69441175e15ac5d085590c8a0fe49e487e50f6214dc2718bb3290a3ae45f5947093230cec13b88a505b23d5c6aa8215049626444ca83e9022207bc081854d28ca0c44a38944327723e445d7856b04621a6c35293ff054600ec97586dd16952296125833b042a0bfc5a58f33162e2294a208ba107f23a3c9e44f338496496c19d4d5584960cec10a8d5528822e826aac24b042a355458b8b4b05fe0fe47994e8f8fca1f345cb4d55a71a0cec0f793af05aa0cec0f7821504962d2c4ca83e905fe04445d0908f0e2e51c44528671046215346aa83850db6327c7478e9709a202b29d7cfe1271b092c3d14f33a7921f943e688a5172f03bca0148a58222022c0438baf172e29e2125c8a5067609dc172824b290a259608885692839092e9c688a512ca0cec1728111275e1b341258fcd205e3cca9d7c33b05ca0444452839d12ca09dc84893f1002e3ae45f09470a71b0cec4b282e51eb947767da93e904193d760f7827728ca0b548ee93e900ea083a7a7c48719592596452839d0746259419d82e5067609dc16c8f5707d2044438a871716da005c0378f4f1eba08c47ff902905493d765f093f49e9f04445768b4314a22a940bb8ee10a9a15a46974eb9800e00441f48231054a0a8c38580e696db09dc1f481071eba40bc00e82a3046251c24b2c8a5067609dc17282d90202040c0f783e928ca510c7938f2527720c3c8148fff12ca2a949eb8022914b1f7419d459985e60d9a19dc215067616645b688a5271a3ae2452c23707460e74607824d25a201d4452949b279a3394a3180ed010e290275ccb7516962c5c07683e902224f9c5f08ce505e60e7c1ec8a791d723d3a5b6c33b16da36629cdc069275d2db65b687a29fcb0a2c1ec4b6d8b320cec9c68fe5073a0e8c9cd8b6d287a019c672946301da3c44587539b80d201bca454fe587d20e741d1811129224e6ca2582a3054e3f94a4e8b6d96da297ca408afaa93b4eec6728d5f1ffe518aa25c1111cc64d84a25949b965e2db452f8afb010e05dc61b539b87460e74a488111045e02949cd943da87a29445a1948115d952460889073034a029400c810529174e6ca25d43d28c63392a1ecf111e9e29c2a11c21100de3bda9ebc3e902d6037c0fa53c3814a4d8401e81f4a77735bc67282b31b254e6e5978f4f14bd4e36088938d03de508a9c6c33b0b320fa41e9830f05460444a145361807602928cad3c30ec9428e03481a49f7b0c5c8514d2184720e147124cdf87a60a8a2ccc215067616641f4842d16ea26540888b4b1b0a2f8466f82f307b234841b586d104a201c497c8ce501da2c5a690cd8519be0bcc03a82510d8e363c13282691ab2312c11791952735337e11b824f279a1b1c1348d8e8b330fa4216859916e931c601d80a68b330fa4216899502222d2c7888d8517c235bc5d0825d05e60d9c62580692736061ca25433b86761664a4d90f9073a10ac9408798980f31c463f45998b320cec08882ed08562ff42158d831d922eae6b6825b04b237c463086e909a24eea372c6372719166619d821507d204445a5842b17fa3b249ed83659dee423c1b2806f04210d967f086c920750ceea4d859906761b94179821f07d210c41b2836b0da21e44128801700d62eac195909920c12eae17983e904620a0c14993ad28ea0f621b2c07506ca39043cf4b81980e2efa4b8c6d100e20942372c2f3022225c4a3183e90dca0f641438fbd19e61c1c5aa8ee1154925c61088ef706ca38dc9da433b8b3208dc96b92d1049a01d44b8833b049e1b1c6078d2127ae30b41348cf08677518c5a1943719be0cec67b4971914a1666a4d83e902222e045d5936108620bcc1b383690f221d7ca458191030e16644b7897128961b6c0f98bf100461b8c34e943ca9170bcc1b487610ebe0d9c9cd949d29222f022ccc2f306ce0fa40c881872916512c1ec8f37050650042cc8328a91707cc5ef8bf7020a0acc5e9536197560bcc1f48aa503da)) (q (ReplayFast.packedGroup 6 0x15fe2c5857ea1c34ed420790e104214f661f493d8a76f3ac47638495196d4d96204879ea4630fa491852eda6ca0e5c1c08ae286d310243ad83689eeb05940274c2d8c7e3dd2615cc2d1856333c0898c529857045408b8c2aa2b301b48d14cc78fbe0812616cced198e04646164e3f99ca52ec6c54e358c7e4bb41024e1b87ea505a705c31b276d3816179915898db291c1c08a4898c731b47058e0504b6099c6314e0b98da09a412f8c629c0b319c1308e0498db31b4705825704c6318a705ce3504b2326a636ce1b1c1609746364e1f9c3e38fc12d826718f138fe63582611c11387e70f8cbb04b238faa3dc5ed0bd2292a9f2cddd1b9e1c7c6f043c987a60f241984c819b164f946254c7399023894715826918e53206a3d8c8b04be3202a3dc26104ba392a81ac6a10d3a40d415382a5008651eaa33cf9f0642168a9decf25277a0f62a1acf1b0835507631f8868a75f0f7c9d79478a6a7036c9a953db8c7e0fd49c6c6510fbe081a9b2cae5070a2c1a9b1c39506fe277a99bc84d0ca549662f68780a0930e044d64fc38c7616d2718c3871401341e0088e30983718dc9044b8f88060f949b246f7a9563d6a1abc2a90092498a1a6c2150dee0d3420693da869b412492c834d298a50d21a6c357069a1f1a4b2c5691c8d1f1e7708964869b412492c8b8f06ae07b41f6904902220bb413b83d90dee36b41a687c71dc23f0c2a685690e1e341ca7b86db1836106a5c7c391072e2e3a92cd0490dee2d2c5768b3907ba0fd492c8b4306ea53e420952599fba4962971c191048e0db2727c3971c9d49665a58aed16ae2ce492c83dd28cd491e1ec834905b141261ab83e7080610cc17292468f8f1f1c16090491f85491e37b93daa1574b041ec506782c607f2816c7170ec940968b390170a4d1aae355874c9ebb18dc9714301805a0c026ffc63703f52656a8890250d11229603781a6820b04149f346f786ae423c7f0840f0e1e1b24452902d229608444ca8dff1e264bec0c287650e761bdc1f59481074e393a6ffc357114a40b42078211211e3d7463283591c9d1bde0f68f2507b21bdc6ff4f5d914a0d5c8168f5d1c9e3cfc1d4503b8c6e167a452c111114a4cda6ffd5271343037c0af81f4932b2684923899499930d7ca9248a5a11e3f84364840f06ae07b408883e7114a452ca1194f319923b2481d4cc9a11e0f9c452840f04220d640f69525052a42ac0fa435786ae36625d5ccc91896044c67247998012507239bc1d104211c960048007020d0d96a61949286bb00fc052435782220d941ae8aa505da53cc10a83a7066a103413b82af06e62ff41ab87991c021c3c38b82c9059e1c546c18cf90d7a53dc02e824508361fe44128f6911261c946b6828f05220f6466c8737022a37fc3b387288e4b096412d8c611be21ca439290670ab24e346de435786ae0d346c183d9051e2eaa1b2c36505060b941f2952d26c6100c10a8bfd07b21cec17e800b046a19bca97d3590f3954b61b2828306ba0b941f2840317fa0f641a69363a11e4f6a082c0190026041239ccf370e710d961b282e527b5430e36090c286cb0b941f2840302220d921aecaa52a5a0a3c141922702220bb4206821517fa0f646d694c50f361d7c1ae93631b0600fc12f82350d4237c2a96caa5022254a41768dad1ada098c132825718c237c46c186e91cca0b242688df71bf61c746ed552b84ae3582812d025003a041299bd4f305d91cde10e873723a61aac99b552987ca489aa93d3ff26b154960a495238e760bf2942c3f9250907de31c815f03ed45c61f69170a9db05dca7655218dd237c2a1ac3a71b594dce31b83ed01be4dca1bbc3772869547e1ee830a83ef03840fb524787be491aa8ec3df0f1919ae3358ffaaa3732246458491190940b61f3902ca62b133c865478f87c21e3a1a0c2f107e252a498a8340aa3313a49ac551785461bbc353870caa2b36446c9871b1b1d544e06882aaaa23006c00a8104aa1f0064009810886f30de41a1550d8cde1d32a85c6350c4a14242d254078bce501aa84c7612101541e39e857b05f95206a839481171d541e1c6837b17410da617d8368aa0b12e4053550387c24b12a80c03b01cd53fe17c836aa9fb53cc6cc5119887a4462a7dc71b0ef953e640f943f9dd250faa7bc0ef162d53d60779318a9e73f84a78c2cf229551de2049476a9df1c4c29b548187022e2292dc40724b5509e1e99480a233019488c91f09ddb3f5c77688210c12509aa76c3f929d7204c774833f040208dc07482d8a9d30e3420b54e78aee15d417e54e59fc2423c76c9358a9c71a9c15e54e186b60b62a6fc2771dfa0a9402283bb8d4208d215ec03f04690ae615e83bb0571537634e86e30cf21d32a6dc6a1054d5366a4d861f1fbd535e37e925ea9ab00f40b9539387f24e4aa69c66d0e99534696b92810f3d533e0c282fca99b01348c1528582fe190c1a192850409532e34e874ca993019c08454c784de0f0aa62d4c517120e245d054c586ee0df45c7442f87fe0b9421754c38016004c05254c185520a94022919ca97f12e42ea4f339e66368aa5ec44908861672a5dc117189552e635284daa7631c549d854b785be0b6c038902ea96b118c0b88f78a9670d649da54b18c6a149430f85a4a6c7527c8de9362a95f03bc10154ad8cf21b8a63fc25f18fd52ae30585b8a953) (q (ReplayFast.packedGroup 6 0x57262048211211e0d6405755c7873a10c2ae2c7df2a7d570e20183d891fb17b42ef88fcab831d1c6ca4941ab7e250227fc54109fd56fe0f686371e6d56f606d93b2ab7715a46eb55b988221e8aadbd26f0f0556d633986850e9940ee2218449207545861ce9160ab671c649da50ad8042005c1ac90acab6319ec342876525f7103c97d52dd8c724b72ad7c48918ad4a16178837b0eaa4a12ad6c67b0ce6564e22284432b25091635e8244ab57103c8d34f2b87be3caaac9c6e309b5552e475893902f22412a4fcc6104b2360a28ed49f2a95111e22384430a3a0a6428f5331820e3f326f3c1ed1bcd3d7e1728f5ea1071e843315019ab0e34c27b0c70d054d3b8e1d1902691470ffc45146e78dce3d842488ee3088656ac6da4f619dc611142218dae9dc71b9c242849d088a56ac6e14e9f8c66198a74ec123054d1b9e2228dc1090219ec33986e7088637742438db29b6f3a7424984a9093e3a7a5f9c4850922329a460c03920311c4624e8cb08df736cc6e0848918a91ade31f83f90df510e631b8627090219643408673088a10e4221894111821524acc8f6126621b545fa855f0e1a24c438384e30c7a3b746db8dc517e6316443a887710f600b44348eef11261e1c391869521061cc435b87111dc53d865fa86810ce6157c09a870d12621c1c6c84bf58cb218d42b44bd188163bda32cc6810ce62fd432c86310c661c3449887070a82374a32cc65917a23cda5facbf50cb22f446f3892a97eb19645e8855d17ea379c4984bf58cb22f442ae86810ce61c343838bf49bcf18cc79b4bf5ab5a37da5e8c6810ce6003c221801d03da2f9c49590590ac6157407389310e1a2f4427c8bf48cb3111422195930cb23d845f484832b2919666f38447089256b4ad786590c4956be22295ab2b0156b622384492b47196c3124de7ab2611146e695ad090a56546f35593ab2611142218dbd1b5e2f9c24595a31b6556b622284431b7a120c6e655ab890219ec33986e09e9f12847a755a9871a4c6aaabc3fb2aad5656aca8beb2b46376aad3c7131e1d569645d884d1db5564ead295930886196c5f38f36ab4b110c6d855a38cb23cdaad0c3e30865567e31e864eab33110c2229598ab3b13dc6db559b888a14f4221959989aa19ec33986e2ab2f14fc4cc55958cba2ff432b8f36ab27110c6de55918c3e4cea880c34f2201563e37786f305bd563603590d8aadb014c08b84a70125405e02a9016a2831fdc80091410485405e01581b904c6025204cc02904ba026480b956cab170f9c9ba55898d464142ab2c6912ac95606ac08ddd1b9e12346e05587ab0e34b42d78dcaab0f16b42d58d38ab0b167c94185a0a027050480955839b1a363c3bc8d84ab0356046e884911b7d5606251848b1b8555fe72f82651c8d55f636d86d916a155ee1098662aaf3037409d557789664492abad1bf21bd1876034861caae70abc8b35571897204d48ac556d80b255b2ab2c0332ac933ee19a85a919f555be02c80292adb06fc04a51bf809246faab5c1350159026612e8098a233086c88c556980aa06e48eb4ff1805a3fc2850c68d09424282539d01b14da0e04539507da0fa408aab3c0270232024aab2c4f9089d475e25091d6aac7171c8fa51a380d6468aab0c65723a1557e3548ef4aabb15443839152aab70f9c0fa51298c6a44a42d24d57988e099c1308d56a9c30f4ca705559876a0aeaaabc55b01da554aaaac3f50c7e3f4aaa9c63f0c564e32aa8c3812951553e2008210a1ef00b434890f6a0331a6480c483f84ae20faa02c3e91e4e50122d3c069007a169a7fecffd011d553603380a68cd300ac33450238d7e408aaa5cd5b1ae20964626554987ce37faaa3c61f0c361672aa2c6350b39406680c8452aa87155c2ad8a10aa83037417582a6aa7f17b43295411880250429d2c17707f238d277ac62f0be63bd298bc3e907a64e92874d31721d21c32a9ec6db070a1e0a928c2f3073e4942a9dd00d28f154e6205914b042206149ff5537912621ea454c4171f9e194a430c861115154d63748dd0a9d34c0c4e0548587ba53a2a24c63b0bbe193a3f3c0f30fcd511e0388fbea3c7093c126866d23c50d1e02c83469f1347b47c453f782ae5122926c62b27ed08ae01a822a8d2f0f9434b5165806a459203fc26100fd451e037914681eb5214926405b80b603d294ac3df252949a61f69268855b01bc15648af887622ba8a9c62b22a548be34e922e88fb171c23e4ca5994a126465d4f75845e3dd28cbc155232d4d9e1fa93668e7f0bdc3a4873e998f03b4a23447d80ee11f237dccc70ca10a0614086faa9573a7465294ab1975519ea3385a4aa67187c30d85a0aa63194ca96cfcf0835549e27c8ccea9770874a5d55258c061372813c3e3204d544605c83d8a9f30f4c17993f0a7670fac9d951458aee4512a7bcc4b1b1e09846b74f3385ee3cca752c4a11d494e5e0f79396a9e7071452554c5a842107274ece9d1d56122475d54bb84420a92a55c487195d3a7624a84a11d39465e2bd9196a92717a449554818bd22ab2714c69d0d420caa708ce111c520964644503f87d650e4196832b043a5082368c3df26350956368903f04a9519e7cf832ea82f18fc3d9820281af035c011536588120d9a8a2c2f52289465e17a9196a1f343e49b283aca0630c7ca334f338e9240c22c5cf331ab5) (ReplayFast.packedGroup 6 0x163c7cf84e909d6140428385090c46187ca66804d0d5a08743748f170b8a4614ab193fd228a1a247d486cb00e6338c4488c5699c7338c1308deb1bd21c746e84ce39afe35dc2968ce29e2f36fc6668c511b8609a408c8261094e36246ce8d75057e3b240388075058a083c67581391e2d417e11b8f9f09d6140430f804d299a1ab483890ad20be42a4628825d1b3a470c8e990dea15b0874856806d00ce36fc6e18ceb1fde14b46e350ad801e02ac0119145232e47d43748dc2a0e3003c11b84eb0c3e087436a825f20be40ec0558023228a465c0e891f51b39417e7f291d32ae940ee0368d9d1ec335e4aba48ad915a3e7c27585070a12533487f8591228a3ea4028806d00ce3d8480ecdbf1b861c846e24f61843613c421e86db1a6633c468d8dd119a2050401780b3022a4692456cf9f09d6141ca6688ad21fe45147d4806b1aee35f43908d7a915b3e7c27494cd0d5a22b42cd91bf0dd522b6007821d21be35e43a48689203a1b244568d7a9e9b04ac9f94f3780da444276dc049230d3b5e87891e696672ccc6288485189d2cce24f84931b5d291609d80a6933300ac02a809492b322c47f94949a42217524a0c06b03b124e6887882f2acd19a602b86689257096c0158080924704bc845491b8da611f2488c54b1db5242e1c595e0920b15cc2f9859c91fb156c7e948ef88061e7a32cc04d2336460a06bc00f0196035a224c00f01a63d32222cd2b189a06cc6894443888629241c68a4488870e4c1cc8b328873003c353933286d3002c8384017801e0da49d8400f8872003cadf8904801f005c785800e802f19644a08017104e21342a48652802f19644a080170872110c22285df12b23d7448244458bba005c222844902c640ea224c6591282177c49c44458cb2250431f85dd001e111422485d502ea3b5c774887511de23f4acc853d0c56194247ec65929262502477c6591282573431586512b362662475c5b31b8123761ee929e887356b400b401d81fe4bfa007d5bf001d005e00b8438801f003c4914017802e00742f688ea803b005c2ee892b002e1774ada816f2075005e007801d002e23742ad864712461e8ca938dda91a70e64466c55b2a610076323801d0a92194c440882926d6577c47748c7873254b4a9f46858ab6194a340c27705ce0b7a33dc3dd0716105a339c3df20bd10e632c894086031c6c8a9401d8872007200bc659002d041e1318300804310243ce4017802e10e42228dfb1b9a14a46ed852f19f204b46cc401d9fc2005e3d1800f802e003c00e4017a5de18ac4a0400f8806005c17586810cf619cc00780211e921b8c11a8fff121603649588f60803b4bbc4a0801d020e18fc3428904820f0074342810712091a1660d8016820f23f497789410ca221d47748403003a10e447585ed274a1a1407481070f3e1d8448d468588723f34aed4107aa96505a00ec401002e0bac1f2842d25de250421c921d276a56b410890ad020e005c340867325621c3400e41078872244447587130bda378200ec401002e0bac1f2842d0ce60364aad91bf054d005e00e8f37002d00763428ee1118d005e34292ef128210e400b801d119a15240838fcd11a625241fd95528d0b1a149988ee11e6f0f943408673002e00748a581090e1a0b9479b87dca6631a1421c801d002e041c97789410a921114770856919da37542978dbe8d0b1a148a584390d0a07bc9da9331002e4f8a998c3e5087219ec00b82772bd60d8c84846858872005c00e933125de1a144a0891111d624142f683fb25ed445e1fe949e9e070e747d946858d0a008621c867b00420ffc17282771bce4fc2010c021002e003c00e91168d0b56b421c95eb122210e4af586810cf619cc3428995129210e478155eb87fe0b947ab55e99b0237e41598cf6abcf036415155e582ee1adaad8c8bb109a54faa4fc39d23713896603825904ce3912707d49f1ad931ee7078e2504ae31eaad6c4392b624ed291fcf5b0bbe48faacbc52b19e956562f6864eab270f9c8b148fd91fa4bbe21c8fc89aa3310c2478d50a2c33b843864949a2c2234c0778948a2c303cc07888cc9c4b389412d8e4a9e6f10040f78673001e09dc15293b90469094e1f282529bcf0e843ee49998a7e15144cc4cd381d24bba498c3e322c1111e27a84f319a510e622389410a9210e2223c4390a7a379c22385411261111e318844717c23cda785c3f51e1510e6adf8438aa4f3b842b454bd8f46376a21cc439297a10e42ee870f0c5618f4325887b11263c3c48554bdab2a2502451cdb12a4e374a129c8a304a61f727f5c3b125892fd617288a2925718dca5e46e787ce10b221cc6e708722fd4ae6892a97eb56b421c959309a23fac2af8bf51e6d3fae5fe87911fd5564eaf3865911fb15244a044398cb2250437384392b36565a21cd5e711fa2fbc32c856508723cda47ec6590cf6579c2b286732b2619642b48941088a008400b84492bca04ac47e914b0ba617543b081a4abcf19ec3398dcf2b321b846e88ddb0eda1e446ec55e58ad2028c2b255e387be4b12af0d3671dd64c6aaefc62b2bbb0f7caaa55db9fb22442aa1c5512a85576624a8ca29fab0fc47ea4d0381de340aaebd3cd10ea192aaeac84b10f5574e427864a9f9f3f3c20b55b19e2656c2ae8c64b246b48d443b55cf84b23582ae6c1ed0c723cdaae5c6350b49))))) (q (q (q (ReplayFast.packedGroup 6 0x304c49e862f1dea1674312814f24c218b449685010cc13a6648083290bee35242cc8917043a05a419787411f5a24f42b9838107e20f7c33e80152b321824316934b125a05d492743298b32245c1c08d490cfa1a1c3b289350eaa3a6410e822302d20fa41944e998cea1a1c3a689130e8e3a626a4c599122e0f7c33e86750d0e352449a87650eaa554440f8ee927262404a3d83e90e9a244c3a38dfc9a93166448b838107e20f7c6a48175031e2404acd86092695566e1ef8599122e0fc41c08d4902ea063c480958b127a073caccc3df2aa2208477a8eef2859562e31f934a9a9316646a4893d2b16244caa592fb1201562e48b8fad0e8205a42fb867d24ae168c79b81e09f5b0f7ca7988bd105255426a4c67d0cea005434385fb1a9218b47d6892d0e9a05a42b9924fa4ae526c7c84d498b32245c1c083f11a924ef43a08f2a9a93166420883a68b3319d43438d49126a0654927890107ea16643a68913071a1d1caa5893d1e563eb62fd862724ae24147d692da8b33087c111821d073e16641e2957582d20ca2aa5c62b1e5f0f7c1c68f2ea49f352498189349a93352478989009a9335241cf89130e8e241c1b9864307ea0f7c10f822326964c6c0ba882308123c7c1b8874f249d54ee31594f32a733d9ca244d498c860f7c6a4817507ea4d2c1cb8906aa6318fc7ed54f38c5651e2a62c5e70eaa1dfaa3dc1ef28f53066203821f0446068460c54bb8be6197aa4fc63f0bda524e315864ea4df1dfc937841aa8f7103c79254718e9e1df2a29c41724de1e02a25c63f198d50e62be90b092971d1c4a54e2f8ac6416270bc4c5099e168a647ce171c5e096464754218cfa19d410f821d0dc63ffa9fcc74711a92cce10f8015003e088c0d393f903551bee59986fa9aaf4b144a94c479aae311c6bd82591ac9505e34186751dc20fb438694ba9f5b19f400a8fac9e373c6c33d51c583d619148e254118aba197a8e2c4e32389251e07880ef128d4ffe3159448a6cb044c6304e1b9c36106a6a4c21f04464d92691d5cf1aed0de617883789a1f1d743cb42df880a09dc16f81ed07da0f6417c82fb0872033406f8022987f15049294c33986630fc6a481bf1a1d30ce9ff8c330372348a9ffc1b50366325a448c2df11220b629fec0e728794fd62a49152a7cb431caf552f3823e4bcc32853e3842a28529eccbe107b132865f98ca081cf004400380e69e1305fc1bd875507f23c229a5d34b04094ef60b48ef49d7f11ac75f53b19b5636843b68da2a75b11ac29c537582f2178471a5349881603fc1065333828a1072775ceeb1fb14cc62f0864e863b0c741d5532381ee003a986c3e70c6647dc953841ca5ff3bdca1189a6a5df1d743ac8150a54f553c8b4937e9e770f7c79d8418887309dc21c529f84ee1a04173843985b23bf421c82a2a53b1e84201879a8fc71f8c10251a587320f7caf0519b9dd23f628c3c747071a54ea783c02b04b2015c7838242853b0a2c14e83d8a307028404e8022a2d302d4021800ea2473bdc1e281fa933306cc4cc482f8d3226644179168a22301cc7c950f18dde1b2c0a841179bb233dc08b8c5ea15b554c1d89152a0e318c42b08664a0bf1b341649101049d40fe7028764a0771bc405b84ee9df3140c312400f801e3be2815c00f2b15407600795389f53003ca084f7d801e53127bdc00f207d3c5e00793d89b93003ca1c4d75801e4ef2696c00f28413456007944a8317003c0c54ceb801e4ec2671c00f27fd3336007947093d3003c9fa427f801e09fa439c00f10e5279e00793ac934f003c9ba40f5801e03d2456c00f2691224600793328fcf003c98647bb801e3dea344c00f1ef917ae007929c8a0f003c95342ad801e0ab2158c00f2055054600786888047003c011408f80aa06e4047407f9f2219dc277405b80fe19a2017c3f3100e514a002cf9f09d6140428484f1299a17ac2c8889102a243fc8a28fa900a201ac03680671aea36fc6668d151a5a083c675821b005e0504059811501861f0402d800505621f9c4a241518bd622447cf85010a0e1ba40a8901d001e163c7cf84e909d61404284861f299a1ab410e85c52ac64ff48a286891f5211d4039820f027230ac4d389e3139a279c0bc8d2f186e129c69941518bd61ba42c781512ac607546e18dc90eea36720a8d4cd0bd6163c1f492510bee18040d888910b223e7c27585010a120bfc8a28fa902a201cc10781391856278c4e689e713be448c0bf8d2e82a336fc6668c511a2a34b40138119028205443dd93228bd7187c7cf94cd115a17ac78281690642437a2f5c6ad0bd642a46e088ad18a227a47cf8509199a14046df8119094a292c4d8905f027e04e485b8d7493d307040e28d15237e36722f5c8ad1f3e13ac28085090c460134a6686ad19c646fc0b4815d1f5217ac6e08c512b023c5ca798d9c8bd73e7c280904d0a12188c8c280731fca04e461589a713c627a42f591231b9d338e00788ad1f3e140482684e90a12188c30f804d299a1ab410e90df06421d24782868919c646143658fe527ca51ec5a885ef14a1338e62895811e2e06b452548ad801e3e7c275861f299a0134356821d0dd2338c0558023228a465c0e891f5115a3672671d03b00da22b66e087791b8522467cf84eb0a02141c30f94cd112243fc8a28fa900da36fc6e2871d1b8e1ba44564891801e) (ReplayFast.packedGroup 6 0x33f46e5869f0996145a002c0b1000a142667b869f0a12130c7f790a9107337e42978dca8a1333dc6ec852b0a1100160588cf7000a34e403b8dcb0f6f046434f84c30a2f3fbc27bc52f1bf1001668f8de5038202c403e817503c201f46f280051ad60b2c6c0807b04b21b142588a4b20d212946ec42cb99ee1b1c03c90690453372c08cc52b1bb10016003807d1bca33dc1488cd70226001403d85d92b0e1b1c4da906902710016148829308d21b1425891ab20d200147db40b19a3e02c4003806f00ce01cc0388d3918be372c6c081b30052145c6b58d970776131c6f2926f09260b2c41c9022816302c42638de481632fec1148d6b1f46372c8e38d81009a347c9ab8c5f005207042498d9705260a441dd8df519ae0a3c14182cb0f721edc3e190012046561c4b08dd9023214a427b8df901860b3c058810f041635d24b0c4c30dd10b2e02b8bfb236602446d58111059508a668f82291b021fbe85b8d96844f089c3f787f30f8a1ef47fe42298452372c25891ed235e37e46ec871d203e37d2114cd9722e6317c12c80350d3e2fec02d8dd9025a47242618cd712c242142498de51f4237d411487eb0fee47c415781090012493a7d0c4c3025a3e82842c25900ae025401887b71bea421400490d692c307043f8d1b11bc9016e6cb917318be096402d848f02220494334852919ae1ee46fc8f9d059e358c1148df48a2f365c8b98c5f04b200ac03780731a72372c9a28de50b22163c68f8dfd036605043f845099f46372a02dc05b1bde14242588dcb00b637bc34f8529062e37e2284c05b1bde365c8b98c5f04b245ec34f8bfb13c6258408c8cd7008e02d428b84670046142485c51ad8b1e347c1158dfca2f71a7c24784a51b9646b46f2517380ce04a48b9405b9b2e016c66b82990e4237d202dd17b18be129c08c805aa2f7365c03381290e3e37e4167917b099237946cb87791b56434c70055098b1e1dd46fe54f99bb2398c6fc54e1a152372aa5dc5910839520e3f9883523c933ee35f806521ba1fe441d824319f6408aa29d0dd0ff1509e38d8df4a8371de46f254078ef21dcc6d58dfd1af24fbe8c48d6aa6471de46d553119272041c66b929fa2d2347a937c06f00e6561a30bc62d09c6185a934c0b70a0a349a806c62b0e8e40347ad524f88ce1436286850118b942260169088a1cb127c87252478016001c0d5522f8cba133430343dba43a1014173931104ee0b6412382df248e2a1420282e7262209dc16c8247237648bc5f083d907b60b7ca478a990e8e0e34aa5931b10422a9477792c50f122a8437e8561054e53342905247880a0b9c988827705b2091c8dd8be107b20f9416f8a9ca45f1014173931104ee0b6412391bb0bd607c41ec83e507b6035406480dd05be523c9178a851a2a083a917ca9d15422a6496288bd105256a290fd57f1ac146ee20283c705f20bec2f5929e904f209c4268edca3370f7ca0d434187ba0d028b0c409284d40ee9b8926892170f744854fcf83de520a229c03708a52fce2498bf29f5b09a4ab44f4f89323d3a7c4c3cd29c13df60ca95089e8718bca5d461d807a187278dc5f3222910be1f2842e9e070ff478149058c5e24124a0c4d312813aa60398f888a17142c81d4e998e1246ea731c4b9220d37eea118f429a9310149234375879a4fba1a0c375068131de1f58f7c98330f34a7c4c13870e487a4bfc387280d25f634d922e92bf4bbc3cd495382c645c249ec7a31fb924d61089323229524b62bb859e924f0fcc304860d0a6e4b1c42b83b52731245e7e7864e9227466c43a49018442088cae148e787da579a46fc22117fa088c1ec83e71219230e3158edc859b05fc69d401f859a37ec166801f0846364a00fc2cd043e35fc1e28015003e103c20487931bf2230c46f8339067a369c69b81a5039e107431987a291bf0fbc4be83df0832208477792c51dc225fa461c2cd0812103410f8d7f003625a44be823912bd0b363ca8d990d0619f41668718901f158c30286608ea72ff479247519dc2237a349c80f1b010ace5ef8bd305662fda335c54b1cc50ee622a910c865331dc12d8cb0864b07440ee85d686131a0c33a916084270e8c109421792da254c07688de8427088c10e95748037084c49a82171832245c1f8947b03de24f419488e707320f7c341867d002a006c2f9862f0ae618942778309124e3e442f786d90ba61d3ca294309801a007c22a949b2a8e0c940b94217842624d449e832911ce0e641ef89010be615cc322931b103e3ba41fa934b1fb605d448b87610bad084e19488e707be084ca0c89008427103c0f7867d0cea1a1c1118f17061224f419488e70cea1a1c3a689130e8e3c6c47383df258a1e2438186ff125a179c1cc88c3042e105c93788230e9e1d443a98f1f211e220c3c1882d0db21c842268927042611547544309881e07bc19488e70bce0e641ef88c3042e0ee420d882110463d047778f1f1826244c3a3830924de547c3c48783006a1a4c3a887530dfe1b6c3354c138cfa19d434382231e2d24f619488e7073224f43158c13126a54b4a244c13865224f4473839907be087c1118c13122e3064204876112020dc41fa81752b15304e19488e7127a17b43158ed3104e2134acf459987d20aaa194c32925f60ca42b985f71a92166448b83810cea1a1c4808e990e9a244c3a382f12a96)) (q (ReplayFast.packedGroup 6 0xdc5fd91911ad6014466b87ef19ee02cc9a08dd909ea04546cb91271bf2030c3e288310e3a443c83d8df480a300146dd8bfb232235ac34c806b1f7e1b1ca438405066a00c468f803b00a242dc71b82d1024603d48bc912f014a372c24084d3030e379469c806300b5014667b806b00a243246e5405bab0e22ba028cd970a5e449c6fc40318d8e087c02885a90062317c4a0806b290e00f445a8de51f7e1014ac381cd0c3a26a41568ef6806300c46ec80051b762fec03e802d0936086469c805500b635ac8e18edb23aa36ac0388dfd0372045c34a80910f723da418ac44f09e613d46fa829f19ad016e10c8d390062376403e86c717f60c546d58d97216e016c127834f0692380486a90d2862b00146dd849b0372098c417421980a216a4363807504323ddc6e5421997f601d476d8d6b212636ac3639425062a00146dd80311bb2126c016807d043e01649888117012602c686e87b88063014436380051b760dac62f8031099a12dc6f28dcb2b0e016484994251b560c548728fbb1bf900c63f8836b18be00146dd80510b5222fc6e584890d8e418c6fa821f17f6561c8498075284a36ac76d80b1062a07146b58cf7006208621b5c0510b52250426888b51bca169cac3405180a204641b58c5f09a256321b5c0051b76424c69c82411066219c8d88de5093e06ec2f886471b2e380421587a2848300146dd91b1213237949c08dfc8233376408c94472352090208ccdd91b2e016e1648df90e3a016a028c0510dd102c61b580b080a3014462f8dab17f6120408c8dcb097601e48d48de51db60c546b587ef000a36ec34c8c5f038a33dc02990888233014462f8dab0d8e11a427b94471f7e50941278cf71a724be40dc8119099a079c2ec8a5d01e628fa27bc7ef06d633da18acbfb04c635ac6cb804907760b1418a8f2686d714bc6fc82c91b2d014610f806b007a3efc02885a7028a187426884bf004603e46ec8241a03e372a028c06b1f7e1b1ca43840506d6014426884bf1bb2372c29587ef19ed016e7328df480a300f410f806b0d8e521c17c80231f7e44bc07c91ba800b01446f7800518be365c8b98516800b00140288def0b22016c6b591c31bca36ac2cd87771bf9016e0288def29c201446f7805b04b2090202dc0511bde016c120cd810fde1edc67b405b800a09045fd805b1bb20b2e280859680b700ac00280511bde164402d8de4848300ac00280511bde16446f2869f009646ac2338dcb098637641208d8104b2016e9a28d390a5633dc037805a848301446f78d97216e0b2c2844219a2d2335a028c0050b3637f402881838ee63792028c591000900d635691be8053558c69c4005805200d46d580052a1237ba01acd97000a37bc01a86b30d62372a01acd9717f6060c6c080351ad601341479185057e372c038828319ee417c27b40358052060c6c08d9700a2317c0028def043239046fc803509821f6201acd9703063604014805118be08647208df9000a37bc133803519ae1464a134219800a37bc1338d1f005201e403a8dcb1a7212544cc87b91f3a1e52028c0410992077489b4035806a01446fe40359b2e060c6c08029000a37bc68f822b0fd61f5401a8527090212546e58859218e22fc85d8d38806b347c11587f30f7a08640c18d811b2e00d462f89990002380469c81b1085643d20c1c21b030635ac0028def04b6090401a8c5f005214b466b868f00ae00146f7825b1a3e00a411587f30f7a19a4ab381111bb213048cf8e008a5b086c0c18d6b000a37bc12d8241006a317c0148d971a3e01446fe822b0fe61ef433481111c020a646fa87211bb219748b740518b1e00a201acd1f006a00a46cb80410992163c88581dd21fe02ac49189631bfa33dc69c805119ae08ac05990128483060c6b580291b2e00146f782410a4f317c0208526848312040028def04b608dc0148d9700ae12542538dcb1bb214b40048007264a1ff43f587f704820abc87795e88ffb46b4014479584561a3e2c78dfc8a5b4c7c6fa80051bde096c68f803500522fec04087eb0fee0904157852d0e3637e2296c6cb0e3219bc927452789020774055956b00da37642468dca8307365c02686ad17f608d476482931bea00140c18dee845b1c846ec41839c021c6c3ca8df8805300146f78de50a5a36ac11680051bde37940c18c5f1a3e1a3c13380291b0245942934029800a37bc0c18c5f04ce365c0148dcb0a5a36ac68f8de5038212a442c807903c239045258df9095a1f6638f8dd88d631ad43588d811bf201e4720452d800a506c6f740299bca00146f79323000a37bc68f8de50306317c014822d9ad601348e98960805301640e084a900521a3c13391650129060e6f28d97000a37bc68f8cfd1ad61a3c7fe852d1b961de46d58e0121ae10ac41d883d10823e743ec87fd030634e40e890f5075a360419a825b2129060e01a80630b5a060c19a83a705fe08b286bc0051bde1acc0208d9720a634e48c9917d098a04a4842cdd9203f14ac67b4fa39efe3602296cd97008212cc7d18dd900da02a479b81290d9633dc2968df89ffb01046cb80051bde120424884a31b9637647d1c06d026a02a267ec00519fa37ba7d0c1090416544267ecde5264635e44b0c7731bf920e61508e0081633dfc6e540059b2e131c0588cf70d3e001462f8cfd09963fbc41c451799ee) (q (ReplayFast.packedGroup 6 0x428202dc0311bde00146dd82931ad6099c9ad4051806e317c0188def17f61fe46cb805104d209841338dab1b0235ac7bf8dcb010237e402d8083a5020a3c141910081032fec297852919ee3764163812d00e243ec15f40519b2e1fe43dc803718be00146dd80311bde1a340288de5068e1dcc3bc8dcb1bfa36ac70086b1085601748eb8ed7036206ec68f8d39064621641d48d81066a090a02ec05700aa360442c8d3880a31ee40028dbb006e317c0168e0100a206c404a805700aa01646c08d391236372a02dc0311bde0abc16491671b0101463dc80051b7600dc62f802d006237bc36b805d1b96016c6fc871f1bb2197430385c71a720154028809280b700146dd803718be00b40188def23da33dc029956d0126016c6ec405d90761ee40028dbb006e317c0168059266a024c2d4854d0c0e19746ec40379b2e00c46f780371b02449c02e8de50ef236ac3cf810d069e303a02ec0371b0202046b5806b03b2347c02e808f1b55017602e80831b9502068d180311bde449c09a87d91bf101767d18037806237bc01b8d6b007e017412f8dab1af237f40408dcb00da02ac0ee8182810300146dd80371ad600c46f7805d1b2e0a4c6fa808119ae55944169001007e097c6d591931a721ad48298de50107422c88581352109020601b8d6b006237bc02e825f1b5635e46fe8d971246060a02ec0371ad60b4401b8d6b007e00c46f780051b761c846cb8dd92ae204d47a68dcb13c633dc02e8f692aca0a4466b405d8ff203c48f84037806237bc01b8dcb00ba37d4390871b29f101760188def04b6365c01b8dcb00da020c37e805d1bca1de46d58e0108562d1420d83df1e3901760188def04b6365c01b8dcb00da02040418dfd0ff208dc0ec8d1f011e36ac0ee910b2ad633dc02e88390229023e0188def000a36eca418fe6810700146dd80311bde1dcc60b8de503b2347a040c00521ba36ea01cd0dd107500de6cb80051b7600e40188def04b600dc6ec81350122020201bcd97006237bc12d854d13c604a480f4031806e317c6cb808f1a3e00f401881d7112a33dc04190d92ad601b411440839b2e00dc62f808f1a3e00f401881d7112a33dc26884bf045100c60478d1f010635ac40d803718be00c46c080051b7636ac12b81071bca02c425f8dcb107e33ec69c40b1810635ac0188d811b56095c0478d1f103600dc62f85a70161041e0418d6b006236046d58257006e317c0478d1f007a206c26981d3016346d469c408f806236040418d6b103600146dd808f1b56095c8c7408f806236040418d6b1b2e206c01b8c5f000a36ec0478de523ca20b480086e909a212fc6ec8dcb0a56408c67b85a92b0e14a4033812903a237e48be94c306ca069c167800906a2469a047c03721a2317a041c03718be020c9a08dd8810746f43608df9006e317c8bb85291b9500de0028dbb006e127c24d80831bc900de0188d81000a36ec04780b1006e347c08391df1ad5041e02b869904b23b5a01bc0371b5600c46c091c31ad6096400291891b7502c60028dbb0062360401b8dab0162470c6b58259231102c601b8dab1bf202c46fa86ed000a36ec34880311b021ae40478057043610ec68f8ed723ce09644168d6b11061cb40838dfd0642532a083c08f000a17749d040b18062360408382590161041e08380b1816235aa083c0311b0237e404780371b56015c0028dbb005a1a646cb8ed71a3e08fc6ec829919ae305467b91af025a372c9a28d39039e3fec3f59001020d08fe0188d8100ae00146dd8d971272086614c8cd6811f37946cb80371b561ba4700842b2029020e8d88dd8806f00c46c08057000a36ec016825d010600dc3fc87fb1ed21ef48d980951bca06fc1204083811e35ac0028dbb090212246e586c5010500de0188d8104ba015c0028dbb005a00dc416883720021efc8d98095012637940d881b90222086469c90751b96041e81185a9228d00de0478d6b000a36ec01680371b96041c69c80771f36376411f869105a302c46fa423f800a0c546dd4107811e35ac0188d8104ba015c0028dbb066e468411f86b9055e37e46b18df52aca335c1488d96806f00c46c0825d000a36ec016810710821efc8d980371bca090668f8593213637f210cc08f1ad600c46c0825d00ae01f408b8115099a47aa08cc06f1f420412083c0311b02097484a833523e20abc4448d39204616a40838df51ac657a49da90da820f001487b8dba81630a4c6cb408f800a36ec04780b1020d04566c08df92bd246da083c0311b02015c0028dbb011e041c68f825d06e600b403e91b3202e02540498de51a7206c408890751b9604546ec811726222ccc86e85a91076408a08ac0051b76133404883030227164c6fe40918fe620d48ba91c0811f00c46c0825d000a36ec01684810912127c24d8dcb1bca376436290751a723c346fe83030fe61ef4700808f00b71974028c1110ad500de244956e806300146dd80311a3e014462f80371ad6365c85b8cf700a6016c6d5881b020d016e08c80371ad6016c0288c5f0062347c8498241213234e44198dfd02821f4c18240379b2e00dc0288c5f216e0a4467b811319ad00de08c805b00a2317c0028dbb0062347c01b8d97216e33dc02980910f723da412040919036024202dc05118be00c468f81bf036636ac8498d3880a300146dd80311a3e) (ReplayFast.packedGroup 6 0x7ac220843d087e1a243d2885b0b6a1d3c0f5843f088221ac45d87a510421a441ef83f528f21dac20b4691a53a1a3e7c089208d13189c2ff843b087a19846e084ad1b651a0e2ff86830c5a23e4343c55d20991a0e0f58643088210f421f87a510d6216c45d85b50e9e4a7447a83df258a41ac47c467d888210f40bc85b68ceb021c1c781ca8cd30f8c810461d8bfe198a2f5c6cf1e6d17361448e0a84bb3a5c662825d1c89169e44384428a5f10fc22087a48a5b0e041c3837b14c502566cd8da3090e3672048c3df0f4d01960488094807301942428039211914a612182108a4f16bc2d58d468a2f4f8c5c945138a26326412c8e188a27095c12e8c6a8a1338241318e328a0f008c0b980cd1bfd13de1f681fa89a709dc1714451879a3d1a227cd471a9a16ac6a5444983aa0d641d5442582464d8201bc6a30de2045a006c00d006d0dae006895e86c3003449a435b801a45a21a7c00d23050d1e00690f0866f00349774323801a4a9a16fc00d05bd0c8600692fe862b00349864309801a112206bc00d01ad005e0068016801f00340074303801a40aa168c00d20390b1e0068fa8857f003463b42ad801a1ce213fc00d1a59090e0068d14831700340c54241801a33aa11fc00d19c508b60068872845300344f34223801a269a110c00d2679087e00687e6843b00343dd4219801a1a2210bc00d0bd5084e006850683a700341564151801a222a08bc00d02a1008e011800d822e0034a1041838c5617a431e85452ba104862af813e822f0034a0b8906803704a48a5400d801a0bac00d41159dd63f5a02cc5490e2603cc49393da8037003402c801a82271524aef40598612016204ac44719950166110821d01b2016200dc01b123d024645184472b39023e6f8825b1b0502067128c071c1a0984711405b8c56244200fc0ef1dfd00561f48e04801b0054006891f0036005600680150d0619f433a868703da0fb4770870d003e26243838f2528f610344a7899512d203b4679401f8cea1a0c770870d00b603041f681ed002a02041ef947b1e4a0fbc00f84191042209477787cd258a355c4b6821728d63bb2040c3ed03da0242006c3e512021a1c33a868305ca19f40f7899501020054006842b128e2f52006c1ef128619f433a821f0d0e08745fc800d0dc6252c3a68dec81030b94201801501021a1c33a868303fe19f44ca80ed17a62402040c6830cea087c110821d11be10ac040896f0c56156c31f865110f61f344ae851d00fa048406082ab0e1a3b8448640818f42237a00ac0150102236420f842508561d4a040c01501020fc41f983f511ae2344464914b1fc60b3c1ac810c8103006c79f80810c5a1d4200ac8cf002a236404783ed0035023e00a82ed011e024633e86750d0e088c206827e811f087c10e8bdd17be095c5f140158cfa19d410f8687043a023c2148015119e2404371874d27f22fe461340158852233c006c21f001a005410e8901042602945e0408f811e0f8c913408f919e235433e86750dc61b6c1c88e96810323549fc805d871a3caa02dc221043a01661f682aa80af18ac79d40558ae617cc2eb405199f24d9466c40498092168a01bc7bb1f0500c694092d70f2d00b62fc8660805308bc6e4400586c20d6c1ec4001800a36ec0188def0002120424384990942372c6ec8c5f0052365c7bf95710d2500a60188def000a36ec00084a118be12646ec84871b9600a46b595711b2d00a60168dab000212040028dbb006237bc24c8dd9090e372c02884a118be01b424e8de51b2e3dfc09a8d812196347c7f387eb0fee4684014402d806237bc0028dbb0002128462f84991bb212746f2848103ba55ac6cb4001800a36ec0188def0122317c6cb80011bb200b43dc8f691fe23e2c10c8df4805b00c40028091006e000426f84d91bb236ec62f802d011e37bcab68cf700e6016402b8d810da6015202cc031006e0014048800109b2137c62f80591b5636ec6f78fad1a72171c016808f1bb255b467b80952ace06c40df8cd716664a7a02cc09118be00c401b8005000213646cb805d1bb237bc38f87211bf237d402c87b91f3a016a02cc031006e0014048800109b237646cb8dbb18be00b404780932ace045c66b807322d500066cb80051b76024462f802d011e2fec0008dcb00b2045404a8093036204447008113010236aa089c09118be00046e5808f000a04540188def006e136cab787750226347a040c42b075e455c17640019b2e00c46f786b1000a36ec0488c5f006237bc00080810ff1000601b84b51bca00c46f7808f0122317c3b98dfd1b2e060c67b812d00e604540e98cd7000206c40e281bb038236ac69c8d1f00ba0c8c42c8d8122ce090c157833502123ebc00485cd261e416a0e9cd970122317c0188def239a429cab98d80822b00146dd809118be00c408a8dee830700dc25a8de5006237bc0028dbb0122317c850809118be023c0188def000a36ec02984511a3e1dcc6fe88370f7e1eac87991d719ae07140dd80431b5634e48e988591ad624ac6c0411581021ee202ac0551eee171c69c40918122365a083c70d0163144c77c4091806237bc0588df5045a023c01b80311bde00140488dba8163023c0028dbb05264fba048c4cf280e3792047c0310db637ba028c0311bde1ad47d14037806237bc0028dbb006e317c02880819ed2)))) (q (q (ReplayFast.packedGroup 6 0x5d443a837310aa3f0c3a7886c8f63216c481801f10b624fc31d8441087a10fc7f1914b02ea03a42db885f0f621524299486da3720e3448a486b90b6219e00f862b127d216e7c08302908b007c315862d133d21060c38191061120fe9fb88330316083241ec833041d20e6891883381f603dc011482f83d620ba3dec441087a1ef2417c43f088218ac8af44c183163f8a181c303003e23fc31584c08a770e3446644c1803e23fc21e844109821d3c7e1885d10f218ec2a4864a898316a426088f3105e05d40d4840f0a7520be00f88ff0c76110421e88330b6e05fc41744c1803e23fc31d84090a76130433e88ec9067110421f885b0f4a07ac417cfe311d914ee00f88ff0c76110421e843f0b6e0c5442f81eb0f6223b49da8ef70e1e03a429d47f1880e3bda3eac0fb25f119f6220843f03d6457a181c7d502f20c0c26089028ceb18ac27ec3df09f90c0e3ea81790cfa18ec18186750876110421f862b07be457c27e8be517da06d42c88bd68ceb05d47f189508b6b18aca9c8f5a89fb110421f8917077a457a181c3e7206e05e431d843b087e0c0c95884c112aa18dc3148f63018216d427e4303829e05d40bc84110c760c0c89988cb0c6e3cfc7b1894d018220b433a87f10ca519d643c847f0cea2512416c43b087e18a42a984fd8c9e575427e4303860601cc21d843d1b5e16446e047f192aa2544958855b11951f5633e843d088218ec2db885d10f2524a3bac7f1229519f600f893f103a256c0f587750c8605e433e899310c61fa43ea94af11c91f561f3801f26a61f544cf481d881e1fde1f683208fe7086421a47f181f61fc2348c3e708020c82347c21511c916d600f853f12b513060ba8fe2803f130400f85b5130e1a444c6868f11ea17944908f3f12ea0e4c3a383e10db21e0c4508ee11dde4b144c5468f89821a3c2dac7ef0c5e1a447e4929d0f421c3c3a786650cc614f42ee8937088210f421f86410a624bf42da452f888210f429747ef8f423a7c31992bd0c6644d48fc81ed1f9249a42c047d58c5a0c523dcc2eb1dcd1a462f986908f5718c495e47958c8a21a2348c6910982007c4c386d90f2a17bc34788f48f4f13a408b4795887610f43d34315888210f418a44c18f721eac3ca87ef0982106c4118f1f0faa23e42f78f3f12ee1d1ca3447d59f021eaa3dcc7ab0f2a13041cc838d11f23c644bb47ab8f2a130449747958c621e542ee86610ac23b8446286310f2a17743308ee10f5614f43dc89028f571fbc36c801f087610f420787fd1b5e370c230881a8f2b0f7c3fb87ab0fe61e523d5c7f70faa3b843f987aa8fef1fbc36c801f081e1ff43fb481b9f561b823fed14b23da43823fcc56122351fde21d843d1b8236bc6e18fab086d1f5677089028f5717cc3d547958fde18c400f86610ac21f54465879511d91fce3f786d90c6210f430086611b823f046ee47f181ee086496e47ef803e13044cb8ee112511f9e30087d98c6255ec33044ab887610f436c854709551f561fa843b087a1b642a384ab273221123e9c21d0046118c2cf47bd82fe4e4c7cb85b68f2b06c43ca47bb88ee3e4c336800708cd1e562f787948f730fd433347b78d9e0cca3cac111087610f40448c551b661e546e0466781de199a3d5c9370eea23a2297c52f23b51e9e6d98ddd215237023cac04100da029a260c541087610fc26047758c8619f47cb93668ee7207444b475387be15043a9401f9c5e007a3a9c7131f950afe3a98210803f41642ae853d057e10ec21f801f11c213061ef862d098113eeaac900e803f41642ae84fb125e007c3b5d14b0ea63f8a27dc4fb057d1d4e31983ed1dbe1d461ad841c803f41642ae82bf003e232c4aa84fb87be18b427d473988ba4c2235cc1a10ec241fa34cc3b3182513ee21d843f0aaa13063839292896b0bcc1cf92ce862b14bc42d85b6857f41642ae853d003e0afc2ae801f096a255418a892e896b3f2438787a10a7a007c27d89031d3e10ec21e84c1096a3a8a27dc43b087a10fc9bf80e90c5a1c1c29a904309f50afe21d843d087e262c4a8862d0e0e103c27d884710963db445c89210c66508c8a580e90a6a1c4c4b581011eb60afc4ba4667887a10fc3228f8f040d007e33385630aba14f400f85ff0d72238432280ef1dfe262c74f86988d73199c29e86450d71199e00f85ff0ccd1cb632280ef1c351b1e0b78ef48d270e64368401f8c8a1e8400f872d20b207ac220843f0a7a15742b188e10d261b1a396c7a10bfe1a1c82c853d0d8e03bc36046ed8c5a1b5e3838f3a8d8f1ae44c546c187ea0f7c1038ee907324422358c6312821007e00f85ff0d0e38bc32286b10a82153447046b18d72262c35888f88d7307ac344c43b088210fc3168869108e4a3200fc64507be007c2ff8687209a158c344862d1e6a2382349c62d0e0e4a52344c3df03d6110421f8869103e22c498d877728f11a0e3b085d8882f028c0f2401f882e1a0c322868920b207ac2ae85630d2618b400f88e08d270f7c220843f10d622eca3c8f5b0e824b144ce93bd12ed1a260f58441087a10fc32286930a7a15742b186b11316236c31686888d630c6434cc6990c5a24ba34cc1eb088210fc43687b1087a10fc95f85308d2718bc95e911b13191a463d092188d1303bc8fd886c8d07105c47d85ff087610f46e08db3095a446a20bc6830c86) (ReplayFast.packedGroup 6 0x286a186c3e51c0a0e7411482312801015e18689d900ae286c3b589c88a8b0c343b589d8863b052418e452f875e0db221ac399122d015e33a8a0d07be18ac21a89f107e6015c50b853f1fa5015e21a805713e110d633a8a0d0c56272418689d90a5e193c21a914c8a5f21dc7778f5b0a5d015e33a8a0d07be18ac1f98057275e3f4c7e886fd0e8214f42a285dd271e284a33ac30d13b21a444e4435387e63f4a18ec07503550c363228675143627240f6830d141a100c8fc92210f424a7494492b5248a0a141a9831c8ceb272433a8a0d07be55747708a168ceb07b429d89f10c560c644da914d293e4e9443b8a071dde0b547ad89fc8ccf21dc38390028a770fec2a480f32aa514be79f89fc89fb042c67c443f82b6526a186c30d13fa3c644da83df07324c6c41086e51dde4b1450b430d87be0e3498d881f10423ba47a08eef07da0f843a38f5b1fe618b437e8a1701ca45c40a7830d1fb208944f88277055510ee36c85471da910d6168843b1e26281c8a584351fc510ee31689c903ee285a21ac435078220847778f5b13fa3cfc4e442b5902620141f882b4886b01bc0c2883301ee10ec21a83c110420f7c777843e856b08e415a44418db23b5221fc38101223d6c3a0843d15ba2af4300887d258a2b6221ec30925cd10ee1c0952c886b18f432793790ca217742f4853d013e087421a8bb708ba4c0221ac63501ae118c895430b8d9e0c2a20bc63d2ab90ede301841686173ddc23c830380e6083a0b6c4090eb61e7a00fc16d003e24fc181830b1346179c7c088fe86f31e8c1a6430b803e05b449f863703da0c0c2ee85730c4a0c2c8368f5d0d520edc3a690510cf24bc42e981931f22007c0b6893f061641b418c89930a5e3df44c0874102c618dca15843e861705b400f893f03da18dc2b9862506061774220895b06161d8497881750c8a0de44c983f50a5e0f7c9a54379803e05b4220895b060617742b9830b0ec2191449f81ed0c6e189497881a303d610ec10c84eb133e1504344430b803e05b4220895b03d60c0c47f85ef133624fc0f686370ae618942ee898107f205dc1c3843507ce100c21d814f02de25ec178874707c20c2c406881307860de4137874f07b24bc42e984711f0910ee0b6801f257224fa21ac16d003e23fc4c08387060617bc4cd893f0c6e264c21d843528561d0421f443b803e05b447f844112b626041c38177060617bc4cd893f03da18dc2b986250bba10ec21e816f075213f410c84711b3913f600884ed1f0641fc6a2845b066d11060b6801f060623fc2f7899b127e07b431b85730c4a3f8c3338009017612aa21fc84501210ede00f816d127e0c0c2ee84fd0d1d0dae1f680d903f90c562af94d882db18ac2a4863d02da0dac76e870f0e2621d44878f6d081a0c5407483b6877b0f74aa843b782da110421f8869077a0edc3408fcd118a23f4490436b8a9214ea070c33706d61e5c2068c00819f033c07080228ccf18dc0cf821f04321ce2084c20f24ae01cc05d823f021105b61818f810c6e17b40b683ed083905b679f862b0bba110421f88f10bd2177c7ad88f711f622c40b688ed03d6507229dcedd109e19f21b0c40f06c107e60fc92e7078e0f1406980c7107d036e96e80db0c7207dc0a9883889fb05848cb92c90612064c04d81e082db15cc0ad816d09564c3c10f802308e2495a255c5730c6e07b4107912321da087a21ac6370ae612aa181c4fd060610d2297c01f06e60e041c68399130225ec82388fe895717d42d04435803e10d44d184ab131a14bc3488956895712ac60d88e28957007c4d1853b1e7e25e221ac4ab0a5e199c33a8fe3229610d405a80df043d10d621a840f2846452c2b9930f043119d660d88ca8ccf12ac33386750ab61a1479f894c8d0b18ac7ad9337117519d631586751eb622ec42686848ceb103c3d8862b03da110421f89750ae605bc9d980c10c7a24448af882d10ee0edc4c58eef285a542a333c4ab0a76199c1b98381073219d43b084090f2a46e44a68f1311e11e560d0819511d919d679f89728ccf18f433a44ab803e12ac4c98795108a1ef44ad877511ca08544bd8747071a106c00f88231e3e199c3bf47bd803e12ac3ca88450c12264c1ef83f50f7a23949b788ff07324d2c0bb893d13011ef61fa801f01de0854103897b1dd20e348844795803e12ac4c983df0f2a256c1fa8c1b11ca08544bd838d1e591e5600f84ab0ae61e544728fe3033e06648a58309261e1fca3cac01f132608544bd91870ccf1d3c74a44ab8806007c21e843f0f62256c3ca8609108a4ac4472854d01de199c8f0853307f205d4429898110861d84255907f0bea266a3cac01f08061ec44ad81eb088210fc79f897b1eb61e5445847b187ce0c8233ec43d087e18f429841598af606640ac913089fb219c00f893f09fa240c31f867c8a5f18fc41744fd89fa007c2a4893e89fb007c49f865310ea3db48a580e906290f061ef9550862b10f421f863d0a650c0e00f8441087a0c0c42d893f0c7613f44818fe31e2605d448c85b7062a218c1de83c110321d541a18385121113f642d84fd1242100c0f5886b003e24fc31d8303088210fc18a817502fe24641d0852f10d21d3c45891b91eb6245218ac85b10d6007c49f863b062913f642d801f127e18ec3d887bd123221ac20483f5088210f471a864f09fa)) (q (ReplayFast.packedGroup 6 0x3f8c0c284012846452c78981ef02be19d4158942907b2556c8f795230d6b19e433f95b287132ac4aab8a928683156ca37415f82be037caad42379f022b3a08fc0ad18c5031606283070712047c53f8ee11459047e08f8a3f02df0fd4376411f8ea6297415f8a2c818b0c1c1c480c502de047c770823707ea2a4a11bc05707be106440f8ee927922a4a08fc0571dc2047c1f88ac704ee07bc00a8ee10822169c20d88251046224c78f86b515461534387834124bd047e77081ef04ee015c1ef8419104a208c4498f1f023e08dc00a8abd07323c84381834184ee07bc00a8abd0e8e4ed43a794fb0d6908de13b946507be106441288931dc2153411b870f0e521b5436c8ad50aba17fc1dc4237958e09dca3281ef081a4ed474c8f570e9e4f7411b89e906822af2381c70f0d69047e1ef80570832208c78f882511263b840f782770822047c00a85a715461ad455e86db0e1e1d1c381411f87be015c20c88231e3e20944498ee10732047c55186b50db6153492f870f0f0a1c0ea3893b4823f015ca78811e8d6b2a8c1bac54d1e1d047e1cc83df083220943e688211dde207c4098ee1276a1d3c5638aa3101a15340438fcf023e03a41ba416f87121ad40b746ff910a21ba0b7c05707be1bfc1fa816f163d1bfe1ef8419103e20847748eef258a4f2458f46b5860e03141c482bf07be2b640b7d2c5073250d2062c16f07123b8455880571dc2031208ec2792b5503161f984f107be24cc07887130a9a3f5c4938ef3103e20949d786ff0e0620143e6889305720aec08f811d0e5209c404286b5018a1f043a18882803f007c438486f803e21ba441c01f11051ea600f87a8911311742d1416f87120c1c02b887d110e0f7c20c881f10423ba477792c515b22df458f81ed07da03b499c82010c1205dc9d7805d17521d045ca801505e605bc9d982890661221e1fa83f315f121f643e83df0832208477792c5103a2b6243ec3f307e22ac45b5887387da010a436c0f10e261c9a1c4c389060e29dc3e7c7ef14590e261c4830710da1f3a3d5c55d0f5521b63d08fc9253a1c5c1ff83e5085e0b9413b886d17c2412a436c7650e764f62433c6d90f01216e1ff83e504ee42cc3ee47cf90b60c1c4338fc9253a1b249ac909f0dea1f3c2ae93ca8f9f3f2438787a100ae1f3c07784fc8f9f2be458d80f10f9d219e31881ef08024dfcaa79429234e02ec68387a10cc618c47e4929d0ebe18942c0857f213e15f4a58406580ca228a42dc3070f42216c2b3861d8c5e187242dc7a1108718bc33247cf8ab21f3a393c7070aaa3f2c39383b507623bea1c4c389159d1f3e04486d90f9d0e2618387ef071120be06084f687133b841c4481b89aa1b3c88647cb8d36206a1c4c38900ae2c545d8862d0e0e1f2c9628f5b07622e349e493b30fc20304a3647cb8aaa22e4449925f16911f0e3a087868f2b19746d9473981da04743e487cb1dd221249148cc6857f2f4420582be87131dac183c7951086015c42d830714ee0f7c31e805b2aba220453f88290dca106c5338389149d139e1f88b6a860f015c2ad88c710b6210c39c805703de18f42a584e708160fb413b805b10ee3d0442483d905de1f0c5c683e122a6557437e8bb101ca45c4155814f1692089418347c38dca2ec438393070cd703049d94307871e0c1a273c0570a9618f45b980f100b621d443d8f6d0f9a19ac08f802701121c4c4178c3f0a6e14e481184e710761f0c062485b945a210c02b873903de219c42d486ba8860b540d548678c562b3c1ef863d00b623f444083f110522b1c20d82d507162af242dc84310b6015a431c2292769216e3158acf15620f7c2ad863d06a5210e39c88430d222b72421c7391086216c3488a2c90b71a4402b840103de156c172827710b6016c813887b2772224ca6b8aa290871ce44218a2d22961004a118fe307ce07bc8d394290012006405c8d072ab6381428348438d22210a42fc4e10a6d216e315880d0ab656c2421c84300ad213e22a86072a65210e558855b2a7e21ec4498842908b1dec38d900a90871c4c7878aa2907f4f7c81f482f80b603c443a8805057120661f0955c8e73015c39c881915062ed4591821517320fd4a2b867a90331ce402b862b103218fc41783f507be23f241cc37f27a920be02b8739103218fc2ad80ef215a1c1c5d8882d9dc22b3a40ccb15147e156c46347bd909a016a39cc7390f2b015c10a8b9907c22b747708bbd1de21b6c5ab473980ae1e543de863f10320b943ee8ee10e7229fc2ad87070f6303bc8564739903218ac0f6863f0e72156c3d8865116822ea443d86db0e0e4b2a40cc63f05ca18ac2ad865110ee3bbc7ad8abd145a3b9c39c8ac6901b3d6c55e47bd8f7a015a3cac0570c561ef431f8795101a07b41f388190ab61944770887510ee2df47748eef0e0e55747ed900b07c22dac3a08b611dce0e74179942f1c092066aab8056901b555c55847bd947e156c549862b2a7e21dc7778f3f1eb62c0a3d8c63f0c56156c32888771dde21d477483e7073a09dc6a480e9215a081c37e870707624e743c5874717291e56aab8a5c8e7305dc2ad86b68d1f17b49d246898c5648d4a4f405d8e8e017233ed2d1049a01d489940438c6647dc20e8043080e14a405a8ef68ceb4f5c96480b503151516322871301e63f647c68c3e80af27242a280570c7a) (q (ReplayFast.packedGroup 6 0xffc13b83e51ebe256cac7870c8feb07c43fa4969a40a0a9a4b1c51318f1258652183411461257e15191bf12b70aa435382a292af01a49e149559f721c223c7d50707b10c9e7ac878e83fb12a424e8ca280b7016c0fe8327138525364aa8df0929703cc499491392263b72494c0ef01e22bca488c1a3033615b2478c1692939016e488864711e2016c0b4949d0a92252a488c3270a363f744884917921e4bc42ec85d711c611c4237856d0e12038c22c945092230eb46d6936312223fd2478c6470f46230e32385690a92376a35cc7910d7123063a588f088ab15cc2e9807720fd0c9e49484f10ae6016c17f86470f462534a3184551b7a23042fa949b064e35b23c2c21f1fc51ae674c833680b707f402d89c30d721e1402d81fd2a9626e235cc785122e17d402d81fd1186220441483bd0d7227023c2c1fd00b626fa11bcf671db9016e0fe895b03fa016c11b838d0836207c774945b12ad08de3c28a8880b708dc02d495d8ec20db202dc1fd122e0f7c02d8881105215cc2fa895d2aa241bc3b08ab492bb288c9818ed31569245e0fe894d138615240fe894d0c56245c31f83f50ca222044149485137d245e0fe894d0c5626fc4dc89c507ba0e342f4863d122e0fc4a74495b846e2ada4abca89046f08dc96a4955890e37324a9d02f12a3038c2b6494f8bae174c0c98fe8929b156c323894b8ad652f24a3c45d09b525160208f50928706240c988bf0562544a476c8ed121b243424395ae921b370c2508c5091db36bc6da8495189d238e0f894028bd7010402581e08adb23b4068802283fb0fb42b685730c6e4dcc4a985f71eba058c7be890d03fa033445f90810baa17ac23881e511c60e9a495cfd913d9025e13b8096922b0fd4a424091870202422b6c64703da15cc31b862512563b8479f84f70ad24764a3b856d0a5a0ea448a85511b3d250682489ae927f0e6471849398eb224d417e9113066d24de31e8c3e926b19b4338866f05fa3fb2499c63f271915b6323852d075236842fa856d2a86367a491c6f5123f02ec277452d924614b448f49238a5a248a497c1a30336008a495cee11253191c2ad891a924f191c49e492387320e3453049219c6e241a48fca6b07262e0a48dc7a3279d24661c38b3a922b17b44d9491186fa26b2486c90d1eb9238e1f68161232e238a487c6190bad2436941906c92130f4c9aa490785e60dc2384c70b0e12045a476c8ed0045240e1dd8901a99a136a125c24b04b9115e385845728a123fe9758f4f2bb23a6a47dc2b1017d23e6a66919d0b3923de03f862491eb3a0c64f84891d1523ce9898e9891e31184aa248ed85624482474c61b017d23967bf91ed1ead15ee00c857b241522fe0c988be91c707f4441c0cd110523860c985d500da078246fc06d2a09236e1e79423056123662058ef70422066411f48d78bfa515246ac239067d234694092d711dd233e315863d11971c4c32595371e1d2326387874f11dd231687194de917f062401148b58bfa22d245dc2b107b122d6011834f25c122be23885d491470a8c153869b2405225692b921120fd222e12094b6910f06cc69248858aba11542ff84d6863b0c7416c488381be008a21fc577087d21f631e80f110e31c4c61f473b86c61ceca45486f830a0842417c6310c4920b603481ae8f7b0b9413b83e51ebe0a8c35391bf299a168a3d9c0e7205d07de8ff94c0818b181434340b1816203140fb84418f42486a0fbc0b1018a07dc22042758c02118c2d141f780ae07dc13a87bd1dc21eca3decf81152605bc56c4275959e09d47708bb084eb3c645c683e10c6618b438392c51172212c41793a883ef1ef41ef82d11e2609d40fb8ac70a9a0fc41c08415104a208c4498f1f0c02118c0b387d90b461b643a0872913061df213ac275057e2b6213acf1304ea0fc415f8ac684eb0f7c78982bf158e4b141c082748f7b0afc56747b387be3cc454947a98c024132220c7a9016203143d980570f7a2ac47eb8825112618043ec854d08811f061c0900e8f7b21f444386ed15b11ece56787a99f020312058c7a9082202c23d4c05701621ea43d98f0116451ece3d4940d018a2b743d8c22d05a11ea63d887a90162015c31583df0ab6555454947b18f5202c402b8ee10c560f7c2ad9555082e2c7a3d4d40d0f4653f23c2c55b2bbd19d622c852089cf0fcc273422d87da2682067c0cf1ec902e635a82fc816302e411680c501620c6456e40b1818a015c33a80b10e7a156c3158a93185a203239ec2e51dc502c6172827707ca0ffc062805703de458c7a4855b07b2362c16885690016038c17e8f5f0e7a02c233ac2e500ae3b842ad8e8e87131ea400f422d817220b411642378f7a22ea116cbb500ae156c5d88707045a2c5431f87b0845b2ec45da8acf018a18f4aae822d07c22e3205cc2370cea02e41c48ee115b91c0e36d83910f050e2602b8ee10711092e1348c7e81731004062914b234e50a400480b907ca092c15182a91e92498a125c1ef0802452c8d380b928523d941f283d91fc606140748f1304960e8c2159523211d147628e87031fc9092e5588ac704962a8a33ac82d046d10a6141828f07b10d0631f87b3289508de0628057046e0d0418c838915b90d0620080c500ae0d0478993eb0ad2362c6ed8d77085610a46cf86751546095c12f8d611ba21c0e3508fbc8ceb) (ReplayFast.packedGroup 6 0x273220fc6470a9215ac20f85e91b9d21fe0e1842b1b150b1e163883b80b6100c3ce878f0dea2ff462488c28d670ff4ae3468d8a92233a284c9171ac10b1e16391a900b62344a3b87610d9a5094985446d8bea1762163c05b07ca1a342b982c708da17d42848975014a0d749b093211ffe18d4451450980b6100c32394f71f561b8c34e94630ad215246c542c78d1a016c20186470856142428e85f521fa25d4163835d0a9225ea346c05b0806009c4ee862b0c7a14ec3898edd139a21d40f7937f234e3db407480bb187e31244f245098dd202b47f2446d8dd202b4a7b444daa4622ea20fc9ef0a76275214ac9110e3104667cf9377054901463898936804f016c013922500a1017e8b880e512bd014646c8119021601444c1888b004e16a424084f10a1233e425c84c5268237346de8df100be1a34359846d10763da4226411980a2016c9be90fd26fd01464c1848100b6009c44583e502324df42fe810b052a01440f382910532038c4a1429589e20e8428480511ee20a4428889868233260c02d8027111604640859529083e3b845fe805101c60a5443f949c8233260c240805b004e222c27883e50c8e10049bf855b1bb604642184887910e353a08cc40103de0f94a14821126064b4408c83ab262e3b247d389879c1e4f124c1c55b0c8e15ac4c149398f3624e43ce4983804e376a4b0cd2318a5254631e9252922f389c12d8e5e922309eca0748e587fa3ee246cc0272072016a445c0270c8e15a4284478fa6b21e6a1a4c2770f220bf421c862107b1009e02d802711160d2417d937d05ca09dc1f2878f2bd601c4817895b0d7223ba3c7c02700b6222c1a482fb05ae1cf49be83ff05ca09dc1f287910e4a25cc06888bf087218843c783a106d910e62ed85d70bfa239217dcbf51f9a0ffc17283e511b20e8412392cf05f60be44a8843891b30b941ff8fcd17ea1b3413b88d90e1215e4a1e90c7032622d246cc2e51f9a2fd439e83ff04ee0f947af82a501c6034445f943d218e08d400988b50c4224d245ac7910bb50b7e1728bf5048e0b7a457c62b2749222e02d802705ca2f8402d802705ca222c1a494770e2e3b9c1ff83e504ee3ee413287092982518a445c34900b6009c1728be107ca0b941ff87dd0d0609dc34293b91c164f7c385888b05451a161d587dc8d0709dc0f788d901c64f841d5434980b6009c2ad86470ad20d222e3c3ff0f221d749f8425385ca3f341298e3e86930b946c542658fba0b9413b83e52096216c6a49101261647b4af54099848e2fd2013c05b04ca4df40858099004e0f9432384030ad20d2421684cd8bfa15cca4e816702ae073c457856c869310ac19cd49d02ce055c45a80110ad9099602d83e506720994085950f0f3207bc200942912f2236c9f0842c84cb0ce402d83e50b8e0ff42168ee726fe009c32385690a7a0264a3b876123d2099434191a906920d5436685db099a1c62341c423122e068c48880e3175613442e8c35d1ffd099631589830d0a09922e3c05b26fe009c3238569067214f404c83e50806234421683ab0b8e108c2e886831d3223bc19b87590eba08c47ff84b723291a0e3c891e9122d17462b4918b29ee3eac371869d28c5171e315898312c2194c43a8ee9274e098a266c6212225108e26784cd29ed0ce6013809900b6191c2158423130e0b1c08590fd28464c0c126851c858f15a4211842b26fe0ce43b094770b8e390489386cd000e068c38c82c7237219bc26686828b8f1d8428e836d0346174219cc569084610ac468851d0b8e12e4268918b06720a4412b4987804e191c2b4805b084614f44c3810b03de469c05d8c48930f10ac9bf862b13062584329887510ee3ba477792d504ca261c3b094771302523488b498784c60d0457180f1287526063b08f028d0708d483045d189a20d7412b45c7899e13347f24457a3523dc40ca8682867317642ea84570d71098e56f9531164d009e04c848100b6098c085840126fa43f4a14821126063204968842b0a3a16a42ad8c531b3e333c6bb80270ba2373c2e385c91b7e000419c907c8ba316a40e290450ee236fc2e880008eef1a6ca6d426380b61ddc2ad8d8b0856367c131898128ee23bc607875d12f646f40e14981a24e2602131cc2b18a60a4413147778ab6016c04c8d8b26fe18ac2158d9f130e17f46e787790eee1dc46e88dd7218200024c3c9830bea373a4c1c5ed12c126060e191df12f735dca958d9e92f310049be93030b1b0eac21640998c8e15ac04c855b1b150b1e8d48f7112221762132cb2506822b8204cc05b0c8e10ac21186e90ad6156c6cf8dd104ca042c3cc937d2846084498180a525a2314c6bb87791b9e0b1c2e385c90b1216346df800111fe026468b42658c8e016c2b586e90ab63744215937f12f225ec6e88d9f038609948d18d6092f71b64595853b15cd25e62158d9f18560a646e9871b1baa1e443b78000814f15cc9908975014d25de13c80be92eb01a4036925692c73d6c553458b8552256c38645138f221762284c55b1bb509764b185130a11095e2c5825704be525a12bcd6504ae35ea125c25d0496327c1308e388b873184a1b8cd8858f10040f78211058e02ec2e1497385ca09dc1f292651ebd070e6e88d9f04be35da0d6c1ad186231340e18c5488bf117c4b4496f8cda456a4b6d1ed27c9098e1318d6092d7)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x7a3abc3ad25da36b23a2c6470e871e8c1738d98807700ec05545c3875e36b4221c443071e4172236c46d003e3cfc17483ff0dce07b42b986372a92170c31280c7258603f469382dc82b30ba413b858902b11afe1748ee704ee05622e1c3e72a924104184458981b21d9a29bc6292b2913961ce878488db007c17485ed0fba40e413b83e507fe191c270887510ee3ba477792d509ca1d9ca2180d5042e03d407e8eb90f222fd409e807500f211b42b244e58c522a2431f8fdb258a2ad41d88be119a63522270c5ed08a715443294357842e256a131c2eb12f1086e71690e31c5505661f380d911ce0d5caad401f803e009a02dd4990b85007e131805b003e296c31e85492a7e21d443b8ee91dde086c5b481591fb62bda0acceef25aa2d7c0ac8aae84371d84a3b92d511762d7a00fc62b04c6244c00f8a3d1dba21dc77792d514ca0564515401f80b6098c48988a90bda152431e864f10ea3db49bf80e90c8e1c4c29b853909c2139498193eb26fe07bc2b98625003e230c2fa812d1b9d007e0f785650eae35dc2c0857f0b12086c35f8d171bae36c43a1874508a620d400f48a98a9217b44678ae884c71544131487d81825522131c263004d133e43a8f6d10f9098e02d82eb04c510e6383925e84c7306c13188a900b623642ee84390bda1004108937f01ee087c22e86292b4a1004108937f01ee087c96a87072016288c3a084ce921318f49bd871310ea3db449b44cf82e2168a21cc5ed1439108e44592c484c710e431f82630bda288479f890884c7016c17584390c5218fc32888751dd207fc454805b099e23441318d8d0846362a131c2631485242640c8a5291d318fc5108fdb1551133e21c94770e1e1d84314863f0ca221dc77788751eda07ac45484e3126e14c4074846911d2068c0cd915f0ade174c4848309026e133c09d49098ec251dc02d88bb10fd23a63b0846c91b322a4461c5f51b191be637c84ee9177100c1ce898123721b34a1248a980b60bac32385651b1508ce3a581710465222e1f08a8890ff18a44b147578aca373a37cc6f907b110ce219812d26fd017e1f6805e856b0df415a47058ab61d5a031c0630e0920ee1f4890884eb059c13a45a78822169a334c3fd0cd114a620385288f7b009c058442580ce10923c2c2e5204d114e34a84528ecf1f7413b83ff05ca2f841f293e08eaf18fc856472f87ea4d2a382c6bf22811a0e1c394c4886b0f7c31585ed0869171e2a589b280b7152402d43c18e0e547215bc0d92765016e341805b056e0f041fa85c6878318fc3158651110220a4368839714850ade341805900b71a0c02d82b7118e28f215bc68300b60adc4638a32856f1a0c02d85a9078251dc31e870f066a18a43288881105221ec44988751eda20141f984e324fa14c41a9944f0db20ed483e82b6878318f431488c707811c0613c827b09dd0f06328888110520f0451b46ff94ea3f6c5ce46bb84623b92342c65110ee21243838819260e2a343358afc8d07016c3418b7115e618fc314865110ea3db452b8ee91fb62d94a3b870f09c614c42f6876110f23c7c43d88930b521c3c52b896700021aec594839b0db61e0c391872f0e0a1c0437f87568d07016c3418685162657147ec468580b61a14a3b86290c7a194443d889310ea3ba43878fd90ecd1a1602d863d0d061a145898b9d02ee3f6407987130d6e1f9430692988d0b016c31e86290ca221d477486830d0a18f4314865110ea3ba47ed871310f6224c3b3c7290d3b1b6c57246859fb22c1a341ca75147210e631483fb129501267cf804880b7016c21c86830c56296c31e8651110220a4769930316d11a0e21c862b0c7a17461ef8352862722044148fd680b710e402d83128b8f0f7c2f6839911510c4e46386290c7a4de443a8f6d0626220441483c11449016e0f7864700b510e6315863d08722dc4328887b1126569c5a344398c5610e2266d2d5156d12ae06a80c90f090c4ea3b925b0e1e0c4a21cc63d0c8e1e8c7f093790e1e21d47b6944d12a10bee0e3838707362cea02dc2fb00b50d2610f821082d715cc0b5930f01f6049c3f942fb9fc60664207815926060fb43d1893882d718dc25580d3224505660ac816b01a6031c419821f041d05ae0ac816b107a087c41982fa862703a44a8416b87d605ac0fa42fb9dee0f3c4749122850313b41404265a94e1b8a013c05b004e489402d802704ca379c02d802704ca1cf49be83ff05ca09dc1f2831305f61c94459897301a252dc45f8791069215e421c431380b64df41f280270fba1cf41ff82e504ee07dc2fb8319099a1ef2132c26500b6009c17290271e7e0e741ff83e50626171c5f085d08b8f09dc32385690a922fac70582a3099b1ecc9fe431380b6009c1ff826505ca409c1ce827707ca191c0f7868328ca3f3c9dc85690a920c4c2e39029099a00043b38dd084cb1a1402d802705ca1d8434e8be11892099442d85f525e11a76342876100b6191c01385690a922fac132885b0bea41fa342c05b0d0a009a2e8c3ff05ca409c1ce82772772171c3858ccd11dd13361ff82e507ca1a0cadd4457a5aa27aa20fd2d5139d0ce62e894f6804f009c41d42c783a2311a013c05b058e4df408580270bee115c20f888b0d3a133419c469d8806191c2b4854910fe3eac37186a108b61a744b0897b03ae168a445c9dd0a76) (ReplayFast.packedGroup 6 0xce420783e90c52007c2f681c705ce4fac1d684e10c76193c43a8879083e204c23f8f1f02f60d9459483f70d06099417d43658706072403e851c838f0ce420781ef003e071c13b80ff118e083a0e3c01f0bda0ce420783e927d60d94314863b0c9e21e478f847f10ea204c1d6841f02f6071c59483f712fe1a0c132cc13029e1d0498e41c7870607240e3807d029e099220fc92716750d9620784e0867318a400f81a908ae17841d68339160e2cec0bc839b1a550ce69d2817b15ca0e0c1d68d2a80a33cfc20183e9003e191c028841f03de0ce413b82e50f0a51947e78e0b27720a8c2b485491832357c07389bb2122142219cc01f00a2107c31480570bc218ec32788791e3e11fc43a8813138205ec19c908f13761d3c1c18345099a072219cd3eb08060ce421589bb1fc60d9428e4339a7d60ce229fd4a327690ce619c89ba84cb31cc7d582648673100c29f9423067114fe1f48fab205240d437144cd84c2496220fc0570d7e26e2028c40307d218a400f82eb083e18ec2f0864f10ea21e47b6847f099a07bc90e93eb22963f8c216942301d205d41b991550392444c03e853f29ee014454b453f9f564294ad944cd883e0bac00f81a9099a05ec69444cd8c52178431d864f10ee3bbc545937507624aba20fc01f083e4874266441f803e107c00f84cd8d6e2a4a0acc2b70c52007c0ac84cd07da14fc2f08c1b14024e944e9840f064114fe4c184cc88af18a429f894282b30adc22b8667101a056434886290c76178432788771dde1afca8189ce901b199c4c3921d0c5218ec29b89808ccf007c02b921d0c7a05649bd88751dd22b1c7ed8a9288af0adc00f880d0cce306c22b480d856e007c33386290bc218ec32788771dde20344c0914b10fe03a431485e10c76193c43a8f6d10e1203631485e10c76193c43a8ee90dfe23a2333c05718361adc549841fa29603a44848ab0856f191c20f82b706570b545fe84e50f450ade20f84090c52007c1958667101a18ec2f0864f056e249c4f0480d856e015a333c32b083e007c4068666924f1544493480d85e60fa42048647101a07bc889936d0f464f4a406c629101924861f4939704f2102417981ef222608c4117822904864ed4490820e901b2aac37f8a8c8ccf1024270c5510bda194c4938b488657107c270832b061a1d0431485e10c76199c327430d88120fa417981ed07b209e4889839d292a0c347bd911700ea3eca195c41f09c21ee41f4839d0c52178431d864f10ee3bbc17986bf13724e5c406828306561d0492549278736259a406c39d0bc2007c4988551124e26ea35fc63b0c5214de9ba83b12ab9138620f801f0f72015a20fc629003e138429b841f0d7e18ec41a881913ed1afe00f883500ad107e35f82df00ae03a431d85e10c9e21d443b8ee91dde4c64348841e8a6f007c29b84cd959e18a42f0863b0c9e21dc77784cc8a6f138400f8537101a48744c3480d8c52178431d864f10ee254431485e10c76193c43b8eef10ea3ba413b83e505ca1024211931901d20b644b58247042e2f8417c80968a6f18f429b88771dde203222bc6290c76178432788771dde1a4422b44e1803e13844bd8983183616d44fb49839836015a4bdc97b0c521a4400f89830bc218ec32788771dde115e20f86ff08ad260e02b897b81b25522270c01f09c225ec4c189878b6a26fa4c1c4e10bc218a431d864f10ea3db443b8eef099a10241f282eb22963f8c21680e906b24ed4387893692f7015c56781ef08120f94175914b1fc61f5421680f7032e0d2c1aa83590486085c88993b50e3219b47d58969007e53dc31e8819166d1386270897b130318a431d85e10c9e21dc777842292f718a431d85e10c9e1bfc43b8eef10fd138627088751dd22a4c7ec8ab0901b18a4406496790f23c7c43d88930db63c3c79c925892c309f446c48d58706235249cc17b1271257e12495ea92a33bbc96a89be929705ec3aa85b892872c54af28b9e924f0e6c36d8e471c9248bc72548c7a88221aa35bc629158e05dc2a886b68fc703fca2293488dff0fec9ba401f804e18ac37f854908da245c53a801f243a577451e46ff8dfe1d162a488c68dff245c236801f0b521ef437f921d16251bfe37f85a90f7a03641f6891708da17b431f8745173a05dc1fc93a5070e189ca5287e28e8b245c49346ff804e1d1437f443587e210d237fc9170c8e1e8c7ee86ff0a9254fa37fc46d1522220441488751dd2245c236863f0d261bfa48bc027003e05642368917145524e604383830391245e00f8917243a009a48bc027003e05642a4846d152211b400f863f0c560ba4328887510ee3ba47ed8ac5122e24c41ce83e328ee45845f08e04922f3bbc3158f5b157524461f886ec88db009c2368745a43a007a236c46d004d1d0e1ef955c88db1d0c013874508da007c0ac8a1c86af0d5c12047458e8a009a45ad25f14911d1600f846d0e8a18a431f801f0a92194443b815905d2245c48890390f0a1034a21884904ee0ba43b380c101aa085c07a80fd0e2e2fd47da90c7116a18849dc86fd260d244631f8910922f007c27289119032288a473c70701de1c12236c46d004d2366202902091770fb406c82e71dfa22ec38648c38aa2231a45dc3ed04ee03644ad48a981f203f4011483587da09dc06c82e726e6239c9318efc88db11b43a1c6470e86)) (q (ReplayFast.packedGroup 6 0x1f8a0a1c7130a82138c383862d03d619141fd8c3f258e214442b83b504e209cc4248eef0f4a1fa440584ff252249e410482b900661a543988143047608f41c448b581d203cc8a58b168a6f010c38385368fc70ae49098870803b007420587e2915f1e8c4394537915e487429b8aed07be4b142a092cc915f1e8c439853715f62bb41ef862d07e60e5c79e487f8136008a439c40f29c921ae2f18ddc906b2374552480d81e621c23f8c38d201d05560aa816500451f563748d8e8f0f17dc88a476d87c602be1d580ae8e7303c40778a328e4f28740bf8a248ddf0f8451146cd845e008a35fc92327691ade31785a08d331c94aa642cd859a11da344cfcd296e1c944b9467b84521e7a335c2f30661199e00089251bc61db46f6453f85ce2f82267cea71d8e127c65c4431875e23641d642cda2220b3216ed4ab1b6e3282166c6cb1efe0b72047c4df0d8a135a021c0431502023c4db821514d2540c45c88930aaa1c1c92f8a50811f306c0218a2e80b71d1c1c88e4c8087010c3d0808f246e016c51e83e50802489452d84312a9e4dfc5268fc9253a38dc1ac8d83047229ba02dc7a10fde07fc4d98fc9244a296c076924119f2380c9c1805a811f1fbc38387a11bee2ff41f28fc908064914377843105260a1c386905f1ada1a6c0478a1e840306a416640438086080454084cf117a20a47eb8a5f06f226dc785921d1481080602182010a7e49ac515453f808608040b7853f07be4b1445e88291fae513c521453f87be487496288bd1052513c51842018a7e26cc333866b14b63f5c1f9881f1dd2080451e84090cf50806076939f040229fc342c1750ec20152335c53f13663c0433546678a7e26cc3338a3d081e19ee3fb8a2a8cd728f415f8a2a8ccf0f7c53783f128b1169e0f683ed012d14fe1ef92c5117a20a47eb816f0a7e169c51988731441169e0b7827707be4b1445e88290836169c00a83e9272e07b450e453f87be4b1445e88291fae14fc333891114a9199e383862d057e3cec1f88a248a7f244451b45378c5a0fd479d404394f2289c9358a750e0e18b44d7855507da14dc0218a390a7e295c07687390e4e0304387947701624e7c3f08eef2a064ecc531453f87da15540f6870704ee236453195031172224c45a45378a6e1dac51c4537935e29aca1f87070c5a211c458950314c619ac9d4450991063b7a267d5e314f10b7e21a8f3f0c8e007c1b2830700a20b7c562862b099a21e423f85e1138e24e4550436586ca3cfc21a43658c560b7c028801f099e17841b2921d22963f8c07481750a120e1c02882df0bc2142431584cd10f23c7c23f8875102607243aa834524b2098459685490e264f32284cb690d1a2cfa1b2c62b003e014416f8365099f2ea42f693a5163e48745be8549119e2d4a21ac0510716142400f80b105be18ec26785b5086a2e1a284c5090d22007c1c580b105be01442f085b50a6d0e2e16f801f071614247f18d070a7d154e3aa900c8a7f452c20782df003e18dc6fd89230a7e13ba29bcb87115e2c021c5cc1b05be014400f862b15b20d962f08a91274a2b1216fc3651e7e0e2c028801f05be02c43a284cf8b6a2e2a16fc2df01a60d921c5c2df0d220d9216fc3651e7e18ac00f805106ca133c16f84cd110220a429b8b0116263f5c1c5883515ed14de26688751dd20d9402893670a6e20d4a7a8a0a899f0b7c5d88b1f172a18ac1fa88270cf50b7e2a9862b099a21d477484cf0dfe4c6407485b505be2d7a2a9cb1f0d122e52267c5b516010d96028801f0c560d9456c84cd10ea22047748829159a4d9c54881ef099e3f5c16a8aae8a6f4d9c37f8b7086cb102429b81ef0a120f8c179939706720d94889827902e21d2c1218229222d14de315801f00a22b642848a910dfe13945574509803e014456c8051099d0e2e2f0890b071623344eb44e187f21d5470944cf8b6a2aea184c0530fd9088e41f83d3280905661788158843314b41d48d2a81a71f543f880f704461fcc10c83c701a60c241219274899b18ec99841c787da03640e344578ad22faa028c8c300a1108e31d8742883f0fa49cb4383a6b21c643668f0283a7094c8d3405183a6014432385530222246a129c279002a341a0e9c2530d220f9412981ef03a60144088801f05ca09dc3de840f083e0e0c3c28e0b0546039c4358fe2870718a42f085530c76193443b8eef10ea204c1c1441f8c5204443de85e10aa618ec32684e510f6224c43b8eef0e0e540c92f8a98870718eca81955d156a0ec434c436587ca0e0a0e9c2530d220144129862902221ef42f085530c76193443b8eef10ea204c0e983b107660d9443f870718261e1c554874106710d96314811106ca1ef21c1c921073a45721b2c5e10aa618ec267864c83a704440e987bc86730f94490839d2271094e028811104a60bec31d85530c521a1431485e10aa618ec32688751dd253d217dc01f01610ade043927284a7094c08887bd2a92030431485e10aa618ec326887710921c1c9d44253856e04442a986470ad22fac17d8ced04a603c40778a8685f71c9408590330ecd0ade08886290f7a17842a9863b0c9a21dc7778537084509960bd817913a1074e31d955c838f3f8c8a5924703a607d20acc3f711a9014615b815900a218a400f81c7016228042f093a513a607bc2078fe32846341c43591a6838f) (q (ReplayFast.packedGroup 6 0x36c11681c7844610049be80b10746077ca0581c68447518455541c78c7626f454b8aa90ab6177c3aa862b0db60e1419c40db8172074c06d81c714a6088c05c81d301b6071c5ad843da5622a9a0e3c1c705be0e0e79f8a20838f071c20083e32b7a0bac2558ee7085a0dcc4c48a9715622aa4315863d0a921b6c3aa83398c960c1e956878084a718f480841c7ab7a2aaa06dc0b901b6294c0e3822380a22d7a0e3c0b901b627ac315855b14a654fc43b8eef1dc2258a06dc0db0172071c1118a20838f0b7c3238027060e18ec2f082230c56133443a887910aa11fc78f83e3080207bc0e38aa905e60ce4889874b0706218a0e3c635129625fc341856f029e1d0421e862481b702e40e9825316b5035e52b805116e102e60e98647038e02e4207869725f63c4c8a58fe328460c2c07b81850316027c06b80db05d60f9410b813f085a0e2c2b281d509b6013422f40db83f22ada06bc69701723f8c8a580f70316027c0c280e9081e508c97d830b038e074c06d80d7156e19d4175813f0a7a1c4c31e862b0efe177c32588cf10ea1e9459a477f966e2e442f488ce8ceb103c8a5855f0cea116487184d88d2f071c8a580e90d2e007c31584350c7a299c53285490e2624dc2ef95d28d2f071c3bf80b92562288c2a485ed0d2d098e1f282628f5f19e4a69477f838e074c3bf878f9dc22ada3bfca6300a22e2a31cc42b026a07a205cc639038e074c1168ab707ca3c4c7f18185081e508c8a581ef023a1e641ec844d017108b620781ef045a0fb44378f132846507c46d844d03ea0f649da91e923dd18e60e381d30c7226fc0e381d30c72288c0e381d30c721ef42ad85e10d2f233c54c46398c723b8421a46398d22298a150c887037e06e468841b5988a327c0da8c34838f103c0e382a1132e0c8e1758f4886170c2c8a893b48543071c97d82a11e26452c7f180b102ea0c8c31580e90bbe1a342ef863b132a277a191cf13074602c47f18175229603a40ef862b0bbe18ec2ad88cb0f1d0a860e392fb0645071e207825307d212ac31c82eb1dce10b40e382a1131a1a5a1c5c40f214a0e2c9da46978d1a287a150cfe3081e508c0d5814b1f5e0dcc923869703de191c16f80dd0c6a189421e91d32a821454281912d0bba1bf43a082a1276a1d3c3bf88a11dde402a3c7c63d0c8e2a8c54d87af132518e6255832387d2191c3d1832289570fa48a580f7081e07bc00f878f095618e41a482eb045e246c151870b07a61ae49da8c4902e2140c15083308c73191c469801e887b187c31a884f0b490e2e7d590c484470f8c20781ef2296088c7f19423023a543c33481aa84a7103c0f78fe304a6469a191c40f03de3f8484793590d9209ec41f4253804e094a111c9170c7244d419181fa83a7074c1118999081e0e2c7f19423030a10f4553438b844626640e98a5307163b8455349998822191c4578223133210d43a98a649333088c0e987750e8a288a4cbc647115d26262f685df14b91e967b687a48447104432388af1312007c207841103de191c3d18fe1211e1b241114989881e10440f786470f463f8484786c9131247a43b282f32809088e1f48222931b17b42ef8a2c9313104432388d38f461e3e7f0840f03de3124274878e8ceb157c07d883301ae19d20e9c98d03a627ac3a28a5325f63c4c4c441d3931a074c79f89bc83a726343de863b0bbe103c0e9943129262204414944f11a6290a0e9c7bd0bbe18ec1f4802707be524c43b88811dde20a4a7995510e82074c9288aa8932b15244c9c7130eaa575a0e9c1ef03a526361f987bd0c7618ac1ef898c83a7103c0e98fe2931b177c7e8498981622d642a58fd483bf058496480df019a062c10794c903bd1bde3a3877f113e228442a8eef0ded1f4e1fd9266841318d43e9415985d605645b6820885ef430c7f742b5830e53fa0acc159274608220cec7211b4505661048ee105ee08244c4841b103e204c15a8fe302ea125c00d840f05ce07bc5598aa50c6a0564564819d032e05b434a8709052e0a1c1498fab07b200141a58c62856b262420d881f05ce3f8c0ba8a2f1e26452c0748ab3154a0ad4564498985ce504c4c4498b8c7248224c4c20905ce3b841ee8419103e3ba45598fd91529261e2908fb708c21e9a4a8c1fd12a1260e1e3913e9303002c00381ae892f04b48a5420985d608220fec49703fa133a24bc49709461294653497b80de3ec48c64209841206c43d185c292d7346468681bb1861259e65c93b7092232b24a8cca5196d250e0258466926301dc0d3492780124d42492d2d1181e04e248dc0d527810d860b88360921304948a548e9800e05ca46cc7010c4923560c88187042d233603a81e6918f0bac8b148c385f2055c93a469581ae1a5245acb3905e22d0a448c0a30c0607a2433c39d05e638a437190970d863c0a42bc5e3244520e61cd8da6901735a47f78d648fc70fc441c47a58a8e4eb2398c5e310cd05b68f4816c8d2b148429184630a6f13ac01142f7871a4eaa169c3d905a60dc2139c3d305ee224210ec21d03c10826021820904e50ed600e88ae87130b9c13b903a84e73e0456d42718bee078200ec2e704ee007211ec2e704ee3bf415194e3026d08ee0648217117e026c0f34209808614dc5a5820916ea09dc173903b15a108264c78713116a050c58b92fb1e262ed45d086410472) (ReplayFast.packedGroup 6 0xfcc31583df2aba4ebc1a98a910e82155c9df8a8e882f0f7c06584171521082628d820882ab0e7c0aa4207803e081a34ac6350d291ace1f188668867100421942d785ae4b4217dc01f05f507f62ee81fc8d2f0f743f846838a92010a211c0d50845117e16f845e8ceb0f9446346738c56010a334c0d716c5058617f816080a30bfc028409185fe024216fc1b105bd193e20688c487a70f4c39d457b83e215ea325c01d0171192611b8f5a8bd317a436c85570ef6232439146398dd21baa305c63b0c7e2c522e8c63b0c52154491f4187830e230a2e3c5e915711386784949109c1146e0f9851a862b180c18a456d8dd237722a9c40906e1152ea288f78831b0634a67451b8c6a189427582088a2b18ac31d923f137d13861bd87550e61133690e85b50171115e2da80b0886b177c1bd8552865705a444842c18eaa4a3a0b2c165014207a215bc8592126136a13ec6db150909265608365159d074e2a580ef126505561798d5502aa04060f9896081fb2a6c1c08a9c81eb0bfc0b0864706560bfc0b0805f05ce09dc20680cb0a9218f407a88bb0cee1c549f840f5849203f407a810108be194443a88811dd220a40e98a1d2726513c5234249803e03f407a8a7f040e4dec4408829289e293a07ec05f05fe05842c480f50c560404065801f0a9218f432888751dd228b412482b680bf03d417f81610c8e017c07e82d50582115a07ec0f50f7a040402f8f3f08be512443a8ee90492287202fc2ff02c2017c07e82d50a362ff207ec0f50f7a040401381a91dc203f43938d3a81fb146c02fc7bd01ea0bfc0b0827702020ffc3c282e509ca489402f8767296e4ffc3c8887500023ba407e8249a726289207ec755146d03d617f81610c8e0cac07a40cb881a510c1f482e701962f8404b40f585fe058432380f50f461034a2182df07d204045fe809701961ef401381a91a7605e43ab40cb87d209dc17380dd0196108c154895b01fa008a07ac2ff02c21034a2182df04ee0b94912876701c603d43c887171e6610d438486ba81f3092448340cb84fa03e427580cb017d09ce2af8fde81fb03f413944b58e2e1d7447744ab91662292236c70709fd117e3148a2a85bb52ac16e8db717e61c4221ec48f1d750a8662a8ddd094236ca0dac2a10369040608082ff29fa058221ac2410aea10f2160c5510b8d040e9238fe28203191c3d18fe3086a16a417f8161081607bc22f914b0202040c16083e31aea19a4923445f85fe05848a5810307c610d42d4840b03de10b48aa8096887b1e4439f8240863b0f4c18e443585fe058490e87bc85af0b5ca1993e888470b9c13b83e926590f0603b830a876f15cca5a427f84fe07d21c1c73913490586028862b02c21f7ca24416181ae058405c8fd9056d0d969c9817f1dd221d491d94490c161924270430d87c61aca0b0c05101ae02e40b085e105be1b9418643239a7634ac2158d28856f3cfc50e41d394724e4c53541618c561bfa028c0b901ae058415b853b01620c8c58f81d300a10c8e05882eb01ba41dc51f8aeb01620bac36d839b06460e7458682391ade363c3bb909686472bac36d83e31c9625f443390971a422c3215bc161056e009c27881d308d90ade102816101ae02e415b83228673027c43f42b7804e0adc1d184b516162ba44688e6c856f100c7a492d30bee05a431c82b68647058406b80b9004e007c9588a1d0bda0c362a488cf150901460288a3e85f70b7c53f42b7a32e15cc31a81690bee3de447082090d2a07cc28a428b827e04ec03380aa845b04ec921813e828703cc0a1422381ba0a9a103c2df14ed05860b082058a76035a0f2cfd90a924bd20b0c0b901ae3cfc546863d0a9218ac2e840d781222a9c7c080d68243028c090409181ae02440e980b901ae02440b0831907c61ef4315944910ea3ba49c988771dde177c4de8aa924a21d043c583b125ed074e175907682c30c6454340918172035c9b4816103a618fc31582230bba177c2f483e915560fd41ef919b040a081caae817501d205a48a28091073e45741db81e5045e2ddc04d856c81232abc558857302d223c486f8b670e820242111c62b0ce62aaa0b0c1d302c2088c31f862b0c9e21d477483e90f7a08b492887412a762aaa116c7bd27262aa20b0c1d302c2088e2ef87bc82c318fc315864f10ee3bbc0b083eb04460e7c94d874129e6402c3838ee116e1088e31f862b0c9e21dc77788751dd23b843de939316ca0f045b441d3a6d22a1a0e3c15503d1035e06b8a53086a071c05c8aef03a62d84a4f887908fe10f406b8a5301722bbc0bc85ed13d60adc59241d381ae294c21a81c70b5210f43de41c781ae294c3a28b5a81af02e406b8383038e0b7c0e985ed0c564e941758ee725622aa20e9d2b1150d071e0e382df05f628cc52d863b26f618a443a88771dd23bbc9c98a5514421c1c3e1830c838f1b9451081c70dca009c4c487bd02f2527c43c847f137a0adc54b41c78dca2a1a06bc1c703a6007c06b836514ba108c52d41d383a61b943a28a2083a71b9455541c785da191ca3e40db85160a2429040b981b6071c7f1914b01ee062c0e980b904462d6c9be8b611e262d643aa817501d2177c31e85490c56192c43a887710f221549e68eef1e3e215c4228b5d0e82059c30188888447265c0efc4010645071e05c81d301b6071c55381d30172)))) (q (q (ReplayFast.packedGroup 6 0x528200fc0b91316007a05cc08500b2146c3de863b01723b8416f80d70f621d0c53240d78e862c0205cc7bd1dc202141fa863b0a3618ac1ef955d11fa27ea042c51b00be2adc28d805f010a2bf402c8ee10a36017c16f8a630f622ada042c51b00be021400f898b156d021628d805f0c5618fc4fb81d3076255743c78b8a80b3146c04280b9003a01643a281f680b3021428d805901ad02e628d80850f7a4ffc18980d6810b146c06b80b900be021400e816115fa298c2f681e4810b021428d80d70172017c770853b1519021628d80b901ae017c013860b0f7a152491d88751dd23db4042939f125221c45894239937203c454342378b6214ca0eac40d0ec20b4ca3b4183a89e2732042c92b13a5017e0c1805f003a007c174921d25620f9406e827701960aa437e808503aa18ac11b8a890d1e2ad211bca350c7e1bbc9fa41d58306017c174801f01ba09dc1f282a90dfa18ac1f082370f19021620182530e2e257a02fc1830806009c02f808509ca1cf4a21937f020608fa042c05f07ca100c19081830472017c01380b1057218ec2a483e503de025c17782af0c560754328887510f621e44098a230f9a3c7c16f82fb156a0e1c3aa8c1324b202141d8830085f709dc17294650806094c54c80c126090ae61f281ef012e09dc172946508063c4c7f187dd23ba33240e8864f29ee00043aa8b3083ab009c28a80b080bf060c0ea873d00bd075611c8549004e02c40ea85e10ca621ec44982df03063b8417d41d58472152401380b1030609dc17282b9060e075451a80ef0e0a1bf4383939d14c907562a4818305ca009c20186471dc21b9c7b785690bbe08f46e787170f2207540ee80011a5e38fc2d990eb1b7d0c1e0c182390a92009c058863b0c56194443d889305f7100c11e8a990e1e3c3a15cc02701620b944e789ab06ca27d4ac98514856b1b64802426387424b8c15a895304a709dc17283e51ebe2f844aa423d84ee0b943444183830606c40b0823d0172035c31585ed12261a34570423d830618ac2f6825325a9060e11e80b905fe0ae417d801f099a03748a580e904c6297431e92d50a921c4c0c188b114f63db442f827285f708f411c80b8857308f405c82ff07ca100c00e8f13031b3f8c0c29423229607bc08e879907b2113435a818c847b18ac11e864901ad08f611e81610c56192429d8a34847b0c6415c823d01ad0ae6315801d004e02c431d82fb0ab619441a0887510f6201444980f10e264bcc39482b904c22a1217dc01d0a7626e211ec01d0473009c22b4225870613f2109c3d308a103ae70f85af187234fc1308d3c810b05ec2f0863b0c9a084c43a887901d6021210ec5690ad61c249c441c98c6e419a0d3c069034d0216409885508fe0d142dc85bd127207242b880852231086e4918624842718ecaeb4207a24a3e4c102c073026d007e00e82df003e081431f820705f603d440c8a66840f0b7c00e80f5040e007407a82050c7e0b7caae8c1b0ddd081e2da8a64840b007410282df003e28fc31d8a3d01ea206451a4205a43a081c348801d05be07dc31e820510320bea103c01d01ea007c16f821b243a0b7c00e81f7040e007416f81f707ba19cc31e868306a6084a10dca3d147e174451a420794ea174410342139032296a102c01d05be1a0c31e845f247d07de0b080b9146907d6af18af683b73df41d3415f85d603740904153874e07a206cc18b231902463c8894e80a3180c10e401d80a20f941758647003a084c95880d926e207d40af8137027e054c2b284030dce076c81d82b100e6240c4b488a329720a9a00ec0510cea08140488551003a4b5438388b91126497c54d401d812218a4102805105e20dec00e874725aa10d493088b1116e053c7b688130ffe3c7c11c823d0c7e203200ec20506f60bc4048862909e20bfc00e80510cea0f94175896307c21d1c21a8707116222dc45c8ab1064e3c7c449937d0bd208945438aad03d60fe40518a9711a20f0c647826f03ed024610280510cea0bac048821b040a01441f282eb05e20fdc1bd862b07c21d1c96a843524c222c445b814f10261ffc4088f1f256e089411c8aa1047a03740f594c7054508e61fb86db047254f4135833f0bba01f4945423d950a4df4551421b840a0074028867505d62aa4557874725aa0dec06e88b702423c7ca4094691559081600e80510cea0bac06b820508063d2455a8a990e0e1b6c11c88d10435081600e80d700a20bac2018f4915762a6406e8549119e04842e34091958a03740c181211585007628d805107ca19d43ee922506e60ffc1c4801d0e7a09dc1758a89156a2a64315863f0db615240488abb0e0e138c5f083d929ce081455e84b527e2193c38787910e460c94446888f112e3db4424884d0a624a44acf84690896177426d85c6840b177c3aa830708a502461c486750e7a2ad43ee801d15120dcc1ff83e504ee0bac06e8f5f17c2048411e82a312e60f6455c86e912da03a4a7194cd00160bbca7382dd250e548c0ea85db157901467c0851b0122155c546863f156e0fa41028acd0c5215449bd887510ee3ba44248eef2aba1c1c1d8900b12661d04074864b00a24e4c9288ac08c970fa4173827725422f8466684ff0182256a102cab7019608122abc64707690246048851b8c56192220bceef2bc50246089864b1512105c02880910c76) (ReplayFast.packedGroup 6 0x5ac2b18561092e18943fe90e91a4e13bc2e9866f1eaa39ac2f78aac8ca71fe4021432796ee30fc20b885083fb3c4c90e92fb22963f8c1e080f7030a0ce40fe921d064e21cc3d08fe3030a452c07b833901b24bec5b787a903f201742b08497024e194a0fec56303f90c9e97d8673064e079490e846b16f90c9e90d867309024bec7f183c11e2648743d486010a7a15845b48b7d0db21d542f183271d7d19ce2a784f11fc606148a580f70672487406c92fb0782103c789870710e61e8437386730f5207e424b812708d62dcc329805c8ce73ad432e86728dcf103c4b7909f276a3b649ee870c8ce73ad46598ebd0952127c76081f71d4119a66d494dd1b45182ea4388cd21210a6617282eb0c16038c1a68ee1085619cc7c0860b08be17c405c8669071e369414c83208dcb2cac2b1845e8daf2f645df81b317b51b361728be08d7b30145e246bb8c1249b20dfcda518b206fc68e46b58be203cc3144697817217b2347cd7f04c2316a346c4cf02f2115a1e3c3e907b235d401480d5078d1a261ed924d0dad1a0e2ab85b1249a1c1c00e8f3a8cfb03547ba41a18a9e1c1c0d046738e0e0d4a270c1551322133422b84b509c2114a006c6030b460034028465387d2246c11792071ee9194616e8154878f0f1c66f464f87be3cf2325c2591b2635fc85b864b19ea378437484bb0c9b14ac6e3464b838a06ec6d390931a6d178624e882b10ca1782324cddd0b5a370a323cd6f189653dc12c8fbd0d42356207cc4050ec603e231fc5610d29007600e94128c7b007445a4159803a0562021c01d0085145e00e85168c770074abe433b803a0cea315c01d18c918a600e8a408c1700744f94605803a2bea2f8c01d14bd17b600e8a0e8bd3007450c45e1803a17c22efc01d1591176e00e8b888ba300745d345c7803a2eea2dcc01d15b916de00e8b1c8b6b007454a45b1803a2c822b8c01d161d156e00e8b048aaf007458b4551803a276a2a4c01d131d14ee00e8bb28a6300745d7451b803a27fa28ac01d14d113f600e8a8289ef007451744e7803a29f2267c01d14a1133600e8b56896b007459c445f803a2cba22bc01d15d9114e00e8b42889b00745a5443b803a2b4221ac01d15ad0f7600e893a87b7007456d43d3803a2afa1e1c01d13950de600e8b5486cb00745a84353803a2dfa1a6c01d15650d1600e8b74868300745dc433f803a285219bc01d1725061e00e8b7a818f4b9c0b181870c02031c420833903c10c9e91c93dd1eaa3acc32e8eba8427084c08643258bfe168a190c63709ed0c4e748825b1c650c1e26c865d09b50c0612187b485f71af478342df816a048ca8042d384ee545c77e421b8b6e1d3c2b7821b27690b3623585471d6d0b0675891f51aa5007e3b0801e85731d74a3942538bf21a1a124c40d0f3508ae1e29180842b007455241bd9a2608ac6d4858f036206b40de804120f1074e00e8da1189a34ac0f381bb0085068636e925c80bf01cc8a8405d803a017c56e81d300be068490e8f1309ce01720d0ca9307ea017602e862d03ca2b62042d58711d6000202fc1d3010a0ed400e8159152a068400e874700be2b5c1fa855f0429017e00e83f500bd068600e81a115ae028c1fa813f01ba0856926805c834300741fa874700bf0e3402f88ab105220d2042c1d3034202120fec605071613720d0d21d0e8e0e3431787a9101e158410a83f303f902163a3838d07ba1ea42b08563049206845478085116d09263a3838d07ea09242f186d90f0622844558eef1052540c46e8aa0849303445694215955a2abc2f186d9241a578a0fec6971e422094383889308762b4a0e9cabd003a074c55f41f79f5641a20e9c1d3151248745538753157607962b087a883a7190c0f586010c5e1ea42b0856315762ae431687070ea6138c2f1846b252a2a9c2b782e7059a2f848748ebc8393158c33041a1a4f62a420c1c43b27f61a5a0b0c79105020cda0aac01d188e2d42089c7930ec242aa080c95103fa0404267849b1d5504062538ea481ff00745d7838d172503d68f785a681c700741a640d7803a1b6c5a140d18c5a3cba05cc01d0429026600e8378810b3c7c02fc5e328d101660f7840504ee0f947af83d901c6034417c823f0132008a013c67d06ed007e49785d6803b016400f840d288603d405c805f003a009c13b83e90c8e035c0428059003e1034a2180f50172017c00e87bd27fe03fc2ad88811052106caef92ec81ff220441488751dd203fc9c9818281ff513c4ef408580b2007c206944301ea02e402f801d004e09dc1f48647010a035e0f793df0f463a548168fe0810b017c00f80f5003a1ef402c840d288602e4042862b289221e478f80d7160e4bb457285df0581035e07a801d004e092205cc3e9073e04040aa82f322ba35543664085803e017c07a801d0f7a18ec1f4805903da3b8416a862b0a92194443a88771dd221240428b130e0e4c1c06081c8810b4e4c50088e71739007e05c80590c56021400f851b081a03fc10780d704ee0b9c16c8075287a03fc1ed8827270d035e13b82e701fe0b6403a801d099a299c0d0943c803f146c00f808502262a2205cc0850c561ef431d85490ca221dc77794f301ae2204414887b1126106c2a4805f0c8e02e206bc01f01ae146c54440d78f7a18ec28d801f0c5602141fa83df11fa26fa05cd36d0e1e)) (q (ReplayFast.packedGroup 6 0x32e401582268297315c6e8849b1b6903662e2911f0f2d013e0a1853a80930b9c17580490c06180431d86e902b21e8c9b886010c0610d41a687130c02180c2fb8ed1223e06147624049809205a40ac862f24ee01240b4816302b2013c0e7816702ae20f406c814b031e0bac173805d1c5e0e8c37486dd032621ac5d84193923a050c546418f85d601240b1816901b201741738aaa83171c4c166414b809205a40b182eb01b2017454e40d98092013c0b482eb03b5013e024816902b218bc0b1816706fe0b9c17581e702ea013c02e911b0ae6063c0c981950a7a15842b1824d0dd223e4631863901b22b9c5a692170dc903662cd86e902d20b7405fc7af1f21013e1bf804902d2079c0ba816305ce0bac0ac862f0cc215842b1812d0dd2013c1d186610a7a02fc5ad8b71165218b43a381a0817f02fc5a38b8b16261b641c880f31a0102fe389921711163f2a047c0f3247a1f4a024c37f03d20dfc0f080bf0c5e0bac0ac87a3073e062c31a861b00920dfc17380d912ee03dc09690db011e116c0a584dd08f2072487387968393376c6f887211bed052e84e90a90f0d023e2d1808f1f76137a06cc0bf0c5e18d431b804902960b9c17580d8831702fc31786350c6e01240a5837f05ce0bac06480d903c102fe024814b06fe0b9c175836b017e037406481e1031638bc15b40bf809207241598049062a0dac0a5837f05ce0bac0ac832b03c20e7c1a480bf2a6616842bb80d9002225dc07b81ae81b3062c15b40bf85d605643d182e706560e7c40483e906fe1d248e980bf01b204e410a84c3010102fe008801904f206bc155883312de02fa1a4c15900920cac1bf81e107d20c540a58573117e16840f9827923a643a415540bf806e02fa15bc683056e14ec2a28344856f007434442b386d6012471782eb02b21e8c2d1814b06fe0cac0f082b723a6383c10a414b86fe117433e81590c5e0722024c349077e0124027c4970cc101261bf8349077e052c06a800700120dac17382eb021e04e42b082b3009e5334024859f0e6a1aaa027c1e103d2013c21985a109823d4c1aa44c1832a0e9a1aac98100ba0d546238a9c886715cc2c189810dd2107e1ac86668567001c004810f03c207a400583e9045e0e7c37481af049a48642b9809107ee0aac8748bef17e22f7c5ec8bbf056640921fbc3d711b10efe31783488297052c1a4c2eb03231ba41a4414ba54a56141bf87a90dd204b409992a503c20dac30f8621029615d42b9897723ea008c0c8807507ee0fa41df43f786fe07840a587a9026604b430f8977004606440f482eb074d0efe0f49031077e0aac1e4859505ba311c54f43bf850e3d444b782dd207e311c0008b4f0eaa2cf21dac61b0cc10ece48792da800b0014404437f86fe04d43d443a3975a26145888b6f02862d121bfc0a30dd2028c17583498f4618ec6f8433984f2032405f84ed0b15026e04d809f026204ac47d8338834b18bc7f48f9128ee19dc3ae857b276a069402a427b879e09dc13d952f0f350c9e49083c9083d0aee3a382b587be1b4439786bb104109be07b914a844704ac8a541fda29603dc20781fd069100be1df83b3005e0aea0efc817102a201c41184fa830b11ac2dc416b830a05ac207945d03be05647a583b483bf48740b581df115d071e2a388fe830b05ac069840f22963f8ca1180f7030a0ce41da82230746071a111c1590ffa3f8c0c2914b01ee0ce426092fb1e2648741c582dd009a011c09f85650a1e088a0b5c0d3229603dc7f1818506721ff430087a9092e1ba4a8d816b1cae12a472c416b8926125473440d3856a07dc069926b1595034e15a926b056a4874069816b229603dc7f181f704de010c97d80d900ba1ea43738497123509be0b582b50ac21ea451440d382d63c4c0698a2882d70c9c06982b5064e0e640b587131fc6065c1f9914b01d2103ca1183df201e1d4c40f8ad3100a158415d869504de1bf420f8f2115710c9e15a832724d62b0a193c3df056a05ac8a580e924d61f044108eef103e204c40283f32bc61c4c56982bb0ac20efc88d8c1315a90ad615a921d030d0ad621a86910a620f7c15a85d107ee482477081f90c4e0d04273870706fe3cf215ac0d3086902bead080ae83ef4dfcaa7921d0f424a740fb88730b924c0c81e812d0eda10ca0fec2eb07ca246c4bc41f78f4207dc24b884282d705ac3d081fc8437151c15a41fd82d618bc9bf92190cca04b40fbd21d2b923f24867929c82d705ac90e914b1fc60f040ba81fd03ee2dcc3178e2f16de179c36c854708d6086c19392a48437190407481ef16e2138c299885310ba086c2de43279c5e3f8c8a5840f03de158419341fd82d63f8c1e0914b081e07f490e81ef008629742b092a520d6296436c854708d60c9e7598fab086e3c34370869b0a4256441ad950a83ef48740fb8e2f02d62de432085e707323f8c0ba8327276a1d3c37b8b5d1e7e2ab2193c641229603a438783270eea2ab20fbc16b073218bc7f183c12296103c90e81ef03ee1e7484793c70cca198c8f486c90eca4c4c09583590afa23d20fbc16b229603dc2079423243a07dc32981270fe62ac2329c5470db238bca9a41f782d61b647178fe3078207dc2a3846b0ca507de36c85ef2296103c32e812b0df607dc6ee46538dd23aca0b5c1fd0ca6452c07b81ef243a18bc88d85730be6) (q (ReplayFast.packedGroup 6 0x36fa001c2e7281204440928ccf059a00cc6bb8167268620c441b87c50f7e030c00180b319da04a462982610125059e27890e700c90496088812f052204946298d6119da099c184413382ce2c62029c2e7036e47a4a048111026a04cc09685610ac6125c7f78053037a070436d8b4c838306dc2b08563092e0b9ca0491e9026a3fbc0888133025a014c0de86db037f1b942a28ae6837b1284486849d177e447c3658c552ac21bd408b40539fde315c6688cf100a6127c48681bd1bb9014e7f78c5700a606d427c8de9052630444058c470fd906f62f9911e836f0b9c0888dd5026a04cc09685610ac6125c62d8cd519ea06dc25086e91bd506de02981b509f237cc1498d690fda09641338d7f267e37aa0dacb7701e62c620cec64b04ce37aa025c1351baa0444097812919aa33d401984f50166030c3e288311f1637ac8bb864c8033012c00c904c832b1864330418386263862025c5ff009505ce14281d880c70a0c0ec404b82e600640c1802b00920bac0ce812f025201042c791370c5e446c2c88063075a0ebc025829305063e7c291862303b1018e3748591008202ac036858f00c60fa494d81b50736070c0ca8da31b3a12348a141b5836e06961cc891880c71ba402080ab00da53342218ce1034a367c6d18d9d1ae206f4695848d00c61faa0d2c6e904ad06760b9802b00920bac31785910b1e15f40ce8f9f034a0eb402583ae834b519c2218444833b15f42c88019223618bc0b981830056012417382eb01ba118409c86e90dae1894479911109d64d3c0ce83ad088a30cc1cc839b25da2d145a481790db235420cec4090452241c29741738032060c015804905ce0bac87f85910bfe1ba488d81a906d205cc2c78f9f08ce012c1d78443037d05ce06e897b0271012e1f4866a8033060c015804905d604cc2b085630032197402585f306d207042e1404b8032158c2b0858f0cae19740998135030600ac02482eb0b223e7c2be804b052e1a940e2832f06620bcc1d6404b836a0fdc2cc83ae803315842b18f9f026604d4015926b009206740c7804b24021614233862f0cde0fdc15583cb07d218940b9801909dd06762b08563026604d40c1802b24d60124173819d08ce1aa4a04862f1ea23e7c0d281c91dea06a20e4c1ad044e3c8a0d2c58520b60fdc2cc419d800e012c1b49073035a0d640d28f1a830701240f78183026604b42b085631dee083c7cf8227080e3d4431792470be6062e2b990e88307062c0c1819d03de0124175826f075a0ebc294840707d20bcc0259113066213bc2ca418ba2960bac9358129209a03ec1378183033a07bc17385ff0c5e15f4374862509de19dc1288c6315422a743a98a968307118406e92a5030604e407b804905d6062c1aa83ac8317012493592a51fc616440ba80dd030604e407b84c7033a00ac175818b059a318c0e4858f065d07262ee84430be6118c2948a9b15462a6432087550ded062e7f180dd254a060c09c80fb20e2131c0ce926b05ce4ed435c847904aa318c2ff8aa3152e062c54f419d83de0a44141828f009a53343178661030604e407b81c88057012402180dd0c621584015829305060a3c88192a52332148c02694cd0c4606740c18139039303ec2078d74833b012402186310ac200ac149911b01ba148c311828305d6076417582e70092010c2b0863101ba00ac1498523056e07248cc92a5098e188ca668283002a24940ce84c91fc9067617580490526010c8cc80dd05ce533414185230c46005449281df051e163c2c8832d079a1474abb81c3033a086c53941df9afa37a412f8da48057012402192a5005600be2ff86e880570bac024804301ba15840158ff723320a1c01781d9875a00541d7402f85d6012402185610c620374015851f05ce49ac95284eb233200bc0e48297050e3fdc15981df041600f412681730bfe004c0ec424d85ce0054127420b80861584318851f0392187c105824d22ba093e4928256849b1d343d7816d049e095a105d5cb0085077e09c934f18c500be02480430ac200ac95282b31fc6103c00d8fbd0bfe034cab181c680570124021856101ba0b9c175832b254a131c0c1813901d203dc07d8fe302ea00ac2fc84590a5209341d68c63148629245278a4707e61c4c3aa838103be00bc1a1402b8092010c2b080dd06564a940c1813905d60b9c7f1820b01ee131c069802b06920d562318528869353441a44183825243fc107402b808613c40888a431492060c36c8547003600aa195c04900860d54195436b8a4e3a221aac4c725490cae15980490086158406e82e705d60cac0e4834902da10241aa813918c6300c1d782f3002a3c5c13c875f231a0dc21aac2eb00920cac0218561254a0b9c0e483490252163c2f9859119c2095c9ae83af079200521a4c3ad04ad0cae1738049008603742b08925059a3a641598315881219ea166ce37224e04e215bca77147e045452e42b38092010c2b080dd0ce219b43858986844f0f1471e41c99462290c08a8a48837f1a942c881bf1b461c846cf41c58bfe0ebc021859108ce110c22285f306d107061f4858f265616447cf9384836f1ba46958da30db2450a0d0c4171041065669592331fc9064e0e28d30805300a4214418f92d6063c0d981c11a61063e62a81b7186d06165558a9d123a050c5664167822a2dda015cd6119b6) (ReplayFast.packedGroup 6 0x47fc4b78be127e240a487389350d4a055c2d180130c0617dc84884e0803b09dc33a8003003905f6a92816d08ce19420b6c60302aa119c0e3415f9f02038c5c783c282971b6c33440f7880610ac32340cb8362339c6778ce919e2075c2f08cdc80cb032c2068423288622a43408715117609dc00182d907d20ce40a5806502be03dc03a820f1d721c3c0b68a9115422b3456283f506fa0f7c20a8825112604f429e85630e521b74569416d81961034211944311521a0438a88bb04ee000c16c83e90672052c0af80f700ea083c16980c123b218b40b38a8d0e0e15045f091c50ade18bc31241678c5a11b490795e282bf108c2069443115209dc00182d901960fa419c814b00ea083c032868105a6030438a88bb07b608542ef85b50c5a1c1c1fc8bc709fe025c423884b05de22e4af1843b0e7a0cec27b817729d5052e5f083c682733f8c037914a8267516c22b412f81de03c430240bd817a0f62096c55b0d220f4a092cee9103e245207dc7471b42164c6d44025880e4e5c108819711b50076a44809f024625ca00dd0972bd50016002801d0036009465740f78f4202ba070cdf51cf21c7473340afa4360ffc1748093015d030e06183930722133a061c4b507361452059c55b08ae0e3c31440959cde1c747384093a44a1f741748405084e09dc0328be1012e3ee488082f906ae0b6a041c6db01031d1c1c8866880cb101493840639cfe3a142448c96809f000ca3e804980921a4410a404b80063d2a024d14b1fc64874200804b02b2013c02983e503fa10b41e08063276a11241ac83ab071605ac05189010091018e200804b02b23f8c8a58053009e4874a048317009208d401f94f680a73e1c71b879e809f012c0ac914b01ee1004a118fe3243a07bc1f28979085a05f4871804f032e090c1ac834b042e1e7c14e8295132225bc3d78223008200f4894404fa43a0eac0b5815f0dcd012e200800300961b6c8718d8e809748743dc800303fa0e2c9f6404980063a744c84033abc60f6a018c6db2b6e513a015d40923d24d1c36587a70a4500a60148e3b04b23872014c26704c2381a012c01d091a32ea00ec0050036128c2458cb08037129c252843c803319143f1400592ce4edc25484931d65000e00c81ef000605641f482e705d624248a5840f01ee03ec014827f000a085200cc00300920b9c17580191dc210ec2da811506990066021801900360e5422b845f0a8a0de200dc01d07be104c4108eef004a006c3024025abc604541a940198032113200dc7530b6100662a48345009e155a002c01b1212125c3d18fe128120b3418b80808007000c71786e8800738bc018800505d60b9c024802b0032000c387804b004a0e6c02940258096018c018812f000a00cc17582e7009200ac00c800307460e540124063806204bc00282e70032000c3878e99233203843858315181d00960998065050e00940ec8d9f0e3e368a029c063075e0eb41799477081205b4892879f07aa1d7c0ec84291e2e0a1c357404b806204bc002803305d60b9c024802b0032000c049804b0106014c1cc8065050e25bc23d83d503b20252041c031025e00141758049005600648cc8ff7050e07641cc80639b3e368c24c8d9a80971c4c594403180061c3c17582e70032001402580331c5e00c4049404b80920b9c175804b0106249409c840912e21e7a018c6d90295001601982eb05ce0124015801900061c3c09a85610ac61ba4002803111da17bc150865d0b8a1e5a029cb47165a04545744031837e2d32002c04b000a43e4830400580960a0c147805317020014018840906c61e7a018c39b006219740e94053875e05f40ec831f0dad012e6238fe505260a0c1d783ad03b208c4a3a83148067125c0f782eb05ce012400c80030e1e452c207801b1fc64ed4037825508f238bc37481c7025a311c28e82831c160eba001c0190056012417382eb0006012c0da8053036e00cc6f580630d4235a40ce8c5b024a04a4acb406397ee3ef41e781d9107100ce29e804905ce0bac0889409062e2fc40b390e71bd213cc04182cd19a200ccab288310f8a030c0598cf10252311c0318fe4836f36e46da9409062d06d624081b51b720bdc6da41b58902126c2418125281206d47f78c56836b3fbc8838dc2824b37ac62d91771b8d014e17582e7036d012e001802b05ce0bac0298499024a012c0da81b79c5e04b20dacbf70a7a0b9c62d868f033a09a46b48da705220a0c14791011249049624c82e705d638bc092812d81a6024a092c53d0daa1264717812d05ce5024175816721ce06d40698124836b111c279829118b2099c6b3416781ba0b34070412d85ce502400c82eb025e006c893816701260384092c1330745038600c804905d646647fb82870526076412b4093968a2cac08a8ae681070124175812f050a0a448308c0903b1014e00180191b7238bc00c926b05ce020c0498c4f00a62a7a049c2e7281214f409781290036059c67481b523324d1c2958dae8107129c2468c4f220e36ba001c01905ce000c5f38db91b62502409a812d0ac2158c24b8fef189e33a46da8053010612a44768db30f2a447c2df865726260382041c1bf0369014e5f3826704d209846ae8d9b010635ca001c01905ce06dca0480530126120400183171ba1024e173940901263fbc6e84093800612842438c53220e))))) (q (q (q (ReplayFast.packedGroup 6 0x33b434c80711f2a18942b7861710d21fa44588feb279101c603880731dbe374c6298d771b7e146414f808723e236c4a298d6081ef03dc2a28b1080df016c3d080190e0e2eb202dd26b0c66159c33240198062006493580310032016c74f92e52239016e77080191f02016c1f980ff0ed601ba07fc0430732106c40f8ee900324d9c2f980b080b7016c07f8a591f0200c207fc05b26d6208477795e316ee3b8401840e58cba3662069c1ef0be631240cc819f076e14da02dc0d300b600c42d382ef1e023e0451d83df26d620847a08eef2bc62c648b880e5029e0e649d98afe81a7016c00c803101a649ac4ea40d380620fd41ef84190b4e0bbc00c926b1f0226c44108f411dde578c508917101ca053c1cc93b313f21d1ca8f405b80620afc00cc411022a006402d8187071200c202dc01900b60fcc208801907be03fc9a6803103f216da02dd3710061006627383df01a616dc0a480192b723f7200cc4e700b60f7c06980190b6d0526a0c85c6822b026419f40f781a62822070cc7d0b5e30ea041c18f008501be3768b188063020c0188acb086a0384547954f26fe01bc07b8ab907c604540d887a11f9248ac421830d1a0e45b208ac0311596045421a40f780622b2c21a80e1151e553c0ba808315aa1e8494e874f01ee28a431786630bba0e4c32086f681ef00c45658441086903860418ad500622b2c21a80e100b64e4c3f08eef01ee180496c87d91572540c56940f780622b2c21a81ff01062b54070805b0f420802070c08315aa00c45658435253a1d3c0708ab901ee04562208a2881ef190c0bc85e707261bda070c031159610d4068c7a10619020e21a85f3086a00c45659237086a1f640188acb086a1e842b38f42806300c404183f107ea016c9818a8e810710d401886ed01c22b4a018cad50106034407b8a8f082200c43a08747157200941178171065e0c9c1d6402587d2103c09c8fe3004a341c0d59443234d00c60688a290732179c0188a9e81a310d404180f7151e3c4c02d83f10dda1f9c569408381a2016c21a81151e26020c068805b1efa045621a80d100b604543b094770be63c6c22a8fe8822b28a456a91a501a62a3a068c0d3151e10d44888ad30ac2034440f8ee92726446c56a40d181a63c2c547408380b6034404184111f02052402e8003291e0454556414981063e0406880b101ef190c1ef8f35138903460418f81151d020e0418b1b147603dc4108eef2bc62c64411847f01a2275451d8ae7072a021c5479171029e179c0e540f7a70e2b9a068c00315ce1ba49f6408381060344349881f1dd24d9c9358ad481a349ac514408387be02c432191a51e6a26c202dc0d101ee2e6c1ef81491612020c536805b174a57841ca8b3c80b7174407b8b9b01a20524584808314da406c36888211dde17ccaf1805b0ac22e8a0a4c0d301a1041e3188561257903460688b9b01ef17443f78ac281a303442e887d90c0210445398a6d14062cf405683ad28fd03862f987d881a32e8c2e886ed07ea3c5456182bf1611020e2e8808303ca2e8a041cac30ba23c640688b8480bf557c233405ba23a2b0a028c6a902a21654274846680370a6410a801b0699003602d80e100be01447c0800d02be020c1e986db1b1e5374ae0401b80364fb2041c3c3053210ac17280830ab60c442ed40818db6049a02dc0e100be01447c0800d074203dc02d8299020e1b5404083d2824f1d1c3344107878640241c8855b01da1b6c0858cf080b7016c1e986db0722392a02dd4dd00b60f4a07bc05f1f0200341e1815f07420ff4070805107ca0b9413b801b01ee1c5c3c8810704c653042b4854d0f59041e38b827705ca0f945f088e504821a9c351821d0a9a487a07bc3fd0479006e17283e529be357c34d801a81c33c4c07082e500a2003420083e503190386200805f02be0f948b1842d22961cdc16b80f680bf3e0410a40519f02003405c83c2803b1c4c1ba400d800641dc00684030095003633a83730092007400681d703ba0744051805f00a253346bc85a280bf22540834051801a028c3748675003a303c0018ffe801b0074024815f084219d40018f8107ca014402f80c901ba038409e8565024e53748d89215239212dc2d1800d039e01ea093c21513224a041a687131c2a32341338e7081c303740648003021e004c07082a517c247f2070c0c9021e01cc093918d25a2037406a837300060a3407094090292055434f860309ad0556968800309ba26442fe810682931ba4730854702a9038607094dd20a205b4a9285d909c103861b9817d213a1ba418b88d701c2041c64787690c063842083c45308be18f422b92bb0999017e00182a3027e04dc153827925a2043c039805f12d2157c28786e909c217dc328405f854e1c2c3bb86a50aca180c26d4051803a012433a80031f02014409b8927042a0eec8f194f680a3007433a815f0842000c1f280d501920a2411a86710cda50243cf8765117e014417e93d880a31fd4138401d8092057c210867500060f9413b801d02ae041c15480d5046a19b49f8879129be000c13b80d5046a19b49f880c9299a06740f88013012e50f40a481272102014402f81c70b6e0cdc2e892850b8d06760018277046a19b49f8853f1269041e00183e5053e498c3538be1027e002c04b82fd29ce19fc083415784ee000c15182a501ba) (ReplayFast.packedGroup 6 0x6ea122c6e9051d080e02892aa83d700049d887710ede37720c8c0b7032107766e882711b6106ee0dd8c4f18ae08ec62841d7829e07920e8c56701fd06ee0dd8db5047a370a0ddc25104e236ba0c8c50509dd06068929111027905ae60d805a82a306641348ed48283203c0b54135889e04d474385b31d2504d62d6836a826711547c8412b989a36840dd8d2a8117022c04484ce823721f408d41258c1a1824a7740af8aba1992030c4db051d017e8a786b70d920542028c12500a2017c3d0861c80bf014409281d103ba017c7e4903d2106398c30c85d480bf014409281dd00be18c4841405f824a014402f80610742421c7e487a1015e47a2030c125253a014202fc051024a1e840ee92490249014609281d103ba075c0c88051041e04ac09993f280a3064409a805f024a07440ee81d706e606c403e819917e2346c6ee8d3300a209545758b150282513c41288231b1e200478f81d304da09ac1578061030201840a087d70fb61f443fd83050efa0cf41224191813a028c09281d103ba075c14480a3024a07440ee80b10322021425c904c832307741019105046e02740508f81024a07440ee819127ba528c1d386870e1a18743c8879303d64514158423783e607c41a741eb87d20f649dc931703a60b7c2284191824a07ac0c8861c83d704940ee84c5209906461cf81dd03a204d405180b10506075c26a87911c2e56240c881eb0b5a377a0f5cd370e3634d20c8cdc50e36371a09ac12503a207740eb86e9014612fc26584d1032a1754058808521820c9202fc1eb0dd208dc0f5812503ba075c02f819525460a1a02fc05f03d608dc9948191026204d47cf82a680bf07ac0ee812500be08dc2b386310cc6074489280b1010a0a0c2808511008244bc7a693291f02118414a86251ec20f2c993429588c21e4431082950f260a5c18d830f1d92025c9dd821b152d0a5e1f49326852b0e9c9ca8314846f08dc0f586e8846f017c0f581dd01974494147405f83d604940e881dd03ae082c065805f032206fe4ba917e819707740e8812503d608dc10586e9051e484497888e3013607ac0ee86e9051e11ec7bf806d1fd216a40ff83731006456406582b9037d0a3e1478dc31bba08c46da41bf83a64eec7ff81bf13b9017e020805e851f0a3c126826f1b5d0a3e6e0823b1b6508de30c8949121d080e25c84b3097e206a0f5c0a31f0204940ee8687051e04940ee80a3052a02c47c0837300fa1cb43438acd0c5a155432181eb01de138c5cb87c91dd23db4434823704050a5604e80a3024a07440ee81d705110a3e4e3816f82de270a146c55508710a26317930922fe12cc0ca85d4850f0104142c62f2b09082e0ca8949041509fe30d8662832304940ee92a480a3014492b413383ae07740e88125025608442058799041d04ae10883cd041e027c0958833032a0532092c27f073e0e840c880a303ba0744092809d03ae3df405881330ebe1d6c7bb82850996532c2d142858db60a0e3248d32826702148bb8f770f5e199a092c05b096a11347f18457024a04ca0c8c27f0742064213fc00d04fe016c051819084ff0034088827f050600341d3428382221a5a13fc41100b602e41d34019893e0062138c4a1003109be24e80188117022c00c42698a8e0062133c5590031098e24d801884c3126400c425f894a006212bc5e5003109562f1801884a3125400c424f89260062126c4910031090e2468018847b122400c423b890e0062118c485003108a62418018844f12a400c4223894e006210ec4a30031086e36f8018831317dc0c44217871a0aea105c5fb0765023e322808e83fb0f340fe42098362110a02ec41100b907de0fb804e8403000c5f040d581aa08ea0fecf89063907e62ff81952935015600988e880a318bc02a85731dea1b3c2cf8f91000e01420f2c5390c2614d20efcee10085074e00182ec83971c1c5a341898ae6115483f818904110726071805a838f0e743598e4a810b021480c41c58abe157402d41c38c02010a0e0c6f90c4906fe07780f115bd02260448018837b141462440959cc20254730871f0e4239d2031c01908860ebc0568062836f006436c8df0835b07a40d68042836b006437482dc8107078404141a58a1613bc05d8136833b560400c41998db200620c6c14905aa110a080c10109be00620c3c54f003105f66c88d8f0e42362a0b6c5770b49057e01f806d224a05b40af83e9015202ac95291970672008a0b6c65d0bf629120afc47b0cda0af20accf9f02af14046244155803225346de414f88d600620a4c14907360e5c1c28a6a82930694636406380c64ba4649848f1cf9045649f8940811b023400c400589ba001400c40ff89b2071c00c40f785ba0062038c0b900b7016c79f83c280df16f430885ba80b7016c40e83c280b7016c1e185ed0a3615447708f2f0c5a17a202dc05b0bd20f0c28d863707ce540c31688b910964e2c236405b9dc20f0a018c5ef003300c4770805b0682006429886910b6e01c402d80190a6201bc17f85890a2d01c62a2818680df016c19b806f067e056431d87d480df016c1a08707256622e4449855524be0d9202dc06f0f42016a037c019175a01bc5b7886d003201bc5b780f7175901be00c806f24d62822037c019175a0afc58881eb055e18b4037863303da04447c085550086159c077864509c6)) (q (ReplayFast.packedGroup 6 0x85c3428056838f071c4e341fd881e1fdc4e341f783ee02c47c091a5008507de208833500b63e0408a804302ee0ad410b87410d8e27ea09fc047027d070694e87a12106070485e8d3a83bb053c75d41d79ca21eec72b41c18f42489a068c0d100b502be05781c0838f1fbc02d415f849e09341188c4b1b1e44f46c3409b88f619b4892813100da000c01f82350156057c8cb85fb04fe026a0e2c3c52459059e85792388297314c11e8dbe8287009c32e828e825306646ee40118cda01bc0088f90824330841118c24821f0484087826304c2326a090ce7f192e09c4746410f9926088c740410784c636d2082c26903ad03e62a084ff0ee61caa07bc0f71ea202e2079cbef17ce006402440e99a7e310c12c8d4081c71ba401340dda3ea06d205ed11f24721e7a05cc199197e3b2c1278ec0815f02f4312406f8cde1184277406583ba314a027cc55049a3142024cc5704da3152019c0f9021d009e05780271b6a08a46e1402784c2090c6d7401d833209543c0401b803610ec02483df009e16d400e8065069a009c7ec8ee9103e18ac98d40278066009c00ec01b009200cc02785b507a624f400e4033842a00cc2ef801b0092013c2da80030f4601bc36d8d431ce605fc3bb83170b72343c37140338092006c00180330f4606643748e728067006c21d83df0bbe013c2da864502ea1f8c27b80490146013c2da8645003610ec1fa800300de04dc09080e9252e00ca037c049003610ec06080dd02ce0f6a027c04f009101660a7825700dd012602d80e300361e8a013c071042a0e7c001801b08761e8c727401d85fe006c21d85b900ba242c27b401b803a016c027801b0bbe003427b838707ca007402d80030b6a100c013834d04ee01941e982f10e8e0164a768958804f0abc00d85df003a016c00182150db6363c90a8f10803b02e400e800d055e0a6400d83ff07ca163200ec01d0b6a0d3405c83d30222006c2ef82ab009210ac013821480930d3400e85b50036177c9f58f11042900761a680ed03fe02e41e981110036177c071837b001a13dc0838323020a33942158ce68037007400d834c803b012400e811101c601c41e983930e8e03cc215814b042903ce00e811100e20f4c3a38d9529ba4fb410a401d803a08542da83dd01e6050c1ed40f380b6000c09483e5042a0074024874700b6000c06e82af01e61c0c0188273038a13ac11640f3913e22847b68eef0e8e037400182af0b6a3d6c7f9805904f208b4079853d0249016600186fd0e0e0aa406e83da8093003427b401d8092016c78984f7042a0e6c0fb81ef07fa007414b83e512ca4c0c09c8fe322aa216c9e8401d9e2613dc10a839b0092016c0fb86db038e0f4c1f08747260616e42f387031142229c77788930f12007437e8059069907de10a800305320aac02d82af08564c0c00685b909ee021c8a586db0bce0e6c87e854d1932325c9178c9a82533b9c1e941078bbe05dc2da410387820c0c18540258086024c83586e90126010c31880250cc207bc08185010b2a1bac04980430c62009433081030a02103c0f78c490b2a37ec20f8fe28207024c021906b0ffa0a3c012c093008641ac3fe914b020607bc012850d0cba3f8413582cf015a395472d823d1921009604985f3011e040c021906b04d21ff48a58fe3004a18c40f7810701fe118c2be862509d60c0429683a903323a32083c043012641ac0564103804a024c207804304224a9471795632846040c09492a5243a041c2b081ef01fe15f485881d3027d04a68a5812902db06646c741038c621f2c7d58f53086e18fc0a2816c804b010c0498631081e00949528e2f28460d8408187cb1f5610dc31f8f0d02d9040e04980251c5e06640128093008638bc2b080d384d23742057cdbf1b6208ec6e84025815e07bc02180930c620094069840f0d0e1ff46fd82450b2a165c19340af83de010c0498631004a18942bb857501a6103c2ff857f0b0215f4a118fe322961ff46fd80af0cba423c7f0826b06b20904119823e815f44a40579148804b010c04980d3020600920b8c26903323742081c4e909d6187c069863108c605c42d2874b0e9256ac12088630205034e0f785f31892034c95283b7228a0422057c7cb18e203fa047c0930086041c049808f0f42553c112409380863b8427b408f8126023c27e40938f9e02bc3d0808f8562024c047869109ed023e02d854d02ea18a40fb85f10fa61c4c04787e10c1a3bbc7ad80710a2907de25581a9055e0a640fe85a70037139400d40938086013c001855f0352024c4bd9578815f0ac402180af035207dc071805b0006024c4bd86b519fd07de15887ab008502be0fb82ab0c6202ba155c69105550ac612a814f02ea0ac415b82b30f42181a159c1f704d20aca15bc2b1029e47d40d482b7012625ec3d086b50c0e341215bc2b1029e47d413484ab0f4218a42b58d0300b50ace16087a10ad50ac60a791f51b990aae07183c2854716b46e7426b8c6207bc20790711fc2423c36495190c4a427c2be94290a49092617283ff04ee0f947e694b70d9a1c9477e82a31c16498a112c0430c6219942ae8225008618c433182490b8a19946e68bfd04d60a860a780b084d717043128501015a09aa14ec4bd0976318a14bc54307b50a566c685ab1b110a2698a94be850f33141378caa84db09bc627426b8dd2) (q (ReplayFast.packedGroup 6 0x4440a9806f01ee02e42f58465008e439c4b78fb50e1a04dc4b486f3078a0b6c006892680df000c0888f9f0dfa0a9c44e80c90d5201bc0b180970b0a165c1fb83cb0231058e00186fd054e073c46a9231074d054e07d8192818f02649b481630632031c0a9414184aa053c10d8eba801b05040064253ab4600320a1c1430019017e02f800c84930a140064247a29e0032122d083001907e60fc800c8387070c006424384a60032105c20b001909067b5800c847f1adc006423384fe0032118c6b1001906560ca800c845b41340064229876a0032112c61d0019087692a800c842f0c1c0064215864a0032063c0c70019084e421800c84234a940064209905e0032062c0c50019081613a800c83f71e5400641df8d0e00320e8d2a3001907269de800c83734a7400641a59e3600320d1c9050019066e77a800c8327486c006418fa5b600320c3d2d9001905de95e800c82db4864006416ba23600320afd06b001904fe82a800c826b4164006412f9f920032096c89b001904ae300800c824f17ec006411b8bf20032088c62f001903ee3d0800c81eb158c00640ed8ac20032072c55d0019037e332800c81af198c00640cd8cc20032061c65f001902ce32e800c8147196c006409f8cae003204dc6310019026604c80031b1902660068099254a000c6c480a30006057a04cc00d254a028c04f87a9001a000c7a6813108f625bc04d82a6812f078c02881e080f700342b085630006018407b92010a32002c0c781ad026e0da409393e680f301e47288271191101e6113826f190501d637881a480d701d4035800302d901d6006804300c64a92035c00d00864a94033c6e900c717fc006402d801a00c40cc80e51bb9003e006863307da1074006802d07da09dc00784050fea1422007c02d001e424433c80f4805f220c190402d9dc200349358f810116021c00782470a5a0e94035807500f200b41f682bf03da010c01785910bfe018c04c807a805f02c40598134805b00341f68633083a0034007806700f201d42b985f30ba9003e7c081df001a3e040078087075214b4017802d07da0afc0f680970256539c0d48cc917fe3e1205ac707162502ce960809681330224626402f801a00bc9358f811dc2010c016800f010e0afc29683a9007a01ec62685ff011101ee00681a901620ea4296865d04ca353a01ec5f3001900be006802f0079019e00683ed04ee18cc20681fb0fea220a01ec00d010e3e04007852d074a00b41f686330bfe52ec087402d801a49ac7c0802d0bfe02b2016c00d001e49ac7c083ed00f600b49e1806700da3e04043800f074a00f2049cda11a5616b46ce403d801a021c93580b11f020fb40f68e9f012e084c2968791026900b6006800f00f649ac7c08633011600f42b985d50bae237c0169210811700341f6927e80f700347c083ed057e18cc99990a2801f00341f68633001e107201cc267030e0342007c00d001e037c76f400f9dc2003a00bc8850019003e006926b1f02010c04383af07da0afc31981fb019a003c148807b12ae0514497835b126200e400b835f0b4d00e600685ff0b221ba40e84017801a09dc20282e307da18cc0fd80cd010e3e040218209075e0cd40f68d27002e165c3458039000235c417d8d5a8073319c63a8c95193a326401c8c9280f70034043820924d63e041d7840507da18cc1b6836705f2141c045845100f602b43c8905680f70034095807b0bfe1712045c00d07da18cc0fd8087041249ac7c083af084a0b3c03992df025617fc32e859100c5003e00683ed0c6607ec06681ed04ee101416d82d9001e248c1b687910b02198a043c7ef00190206365801b9f22000c0368204801b006c006816a80fb001c89d40718006010409f405b844e3962006c09900361f1c3f7800c803f0734144400d8222072402d800d022201c414c812d003e0f9c348817512ae313405980ed07f647cc08d401f8d221fbc7c08093010e007c14c954908ae03041fd860e803f18dc00f83e700fa1d44aa4401f8fde044400f8f81012602c404580810bce34c2045c7ef0222007c7c08093010e02c4348868c81031fbc7c08f3f0c6e1774049808707ce030c25a808101f61072040c1110fde3e0404980871e7e12d43a3863707ce04b420e85931b29007e00f87ef063217d4045401f8fde1a440888071010205dc2b98725021625cc05a801e81030204067cf8103bd02060bb87ef02221a4403e812d01ae066c0d180cf025d01f63f7807d010238fa0bbc7ef0d223b84006807d0222010c0448569025e22cc08593e7244a0b943ee8249190240bc2388512825f04442b4807d1c7e04442b482e50a9a04bc676412d88560722093c3591e35035e03e812b0372064a040c1112a4d016e7f1842b0532000c02d80711dc2003406180430646035c0938457010204b2093c0ed02f2339c058895d1c6e51da06bc0c3055e234410881770bb6035c093421188ae15c41bb812c83fb089c10e8c8683ef322c72f825f1cd1071e11380191d5d07061438cbc824304840e08c23044e2f2a0e0c25f043a2f3a090c121179903460fe89d7038e27ec0fb8a0b00b64b6402183e301a228140bb862f038107de4e381c713f6016c78c804307d618cc0f681fd13ae07dc50282f30812469402b8573015d071e0e38a0b03fa275c02d89c71f02010c0fb8a05234a) (ReplayFast.packedGroup 6 0x1440f1406f82d2032c064812b022208740e4818f0ae601bc8cb88e10e96117425680230ba607cc02e816080cf068420d40658256044406680cb00ca1024179839f1e0a08dc268804b2b0501960958111019a032c0b480651e0a078c0b2809d22fe1344033882d05a2074cac140658196044409580d7016205a4064936906e601440f080d9000211e43c880811f0e42943b28793128e25bca8a81d300ca0b44a21945f035d0366803874f02ea025c36d87551582106c40f88251dd2224c394870f276a1e7c08683ef03a6042c404939127762bc2065c0cb025605a406c8051014d03660b4812b03c21ba406c80cb08c6037408c818881bb47d4027c04f0241032e3748169025601bc065812b02d201bc06e81e081b304ac01c856701a7044409580cc819303940fc40bf983602c205cc03d024d0046080801100090156374805480ff086c65d407b9c3e01ec11380e8805300a403f40a7807207a402092a8813f05ac0244083854636fa040c5750e6608fa03fc32918d101f620081a880f7310461e826f1885015601e810101ca01bc03d807d1dc2015203ec03d034602fc030407b83461d242b9803d022205740b488c1076e002407280a70dd2018403880f30c4901c627484eb022e11d4011406782220574496406589a6074a013c6bf2295002e033803d0016009c0958063015a06ec0cc8c5700ca02cc06c4065820e0192013c0630332009c03186e90166034a013c21300c6009c28686e903322fc2013c00b00c6159a005c00b0012018c001802702760804a1c807d0012038a013c00317c2002c004806300fa04ac374807f00f601c4013407f8012048ca1c80fe80fb00240318003007a060201dc009000604f409d806d0075002e03180090426019c0058009000605f203dc00900060a2a035c0090acd016e04d850102cd00e6004822c805b0ebc48383ac80370024066400d80b601ea004c08301da03d40018009001a45dc00d82071cc6007c4b7803d026239aa006c03901ea03b4004913d001a01ac001802c807303d401c818b028500e607a86e901ea0552004c0f50dd2020c001813700fa002401c806080fb020c07680f50006006c1038ea90cee247c03a4039813e002601c80f500060024336869f0d4a006c03e80b30265002601c8083000604dc07680f51286119c004800717c201fc03a80810f761ba405c407f923e01fc1708677019202cc3748133826639da064d5331e1a01f205cc0ed0072044407a800301ae002c03ec0c900fa02e2040c11118b900e60418003026e03b407a80391f3e02040a582a6810303b4491811108ca502445481f1217100e604080f50dd200e4030414b81da439a099ce730e3639ea098c03100d5020604180f50101016e098824f00b504c6642824d191502de5f7824d17d1006e04180f50035027e041800301ea00f41038039816600e203ac1111f490126024807504e2089c6d94083816e03d4374809f0146020c09880f50382071c76782711d5902de07a814b016e02cc3748083026203d46f8813318c102de098808301ea06d411981910cee19bc07680b701ea01fc23b807725e23d5407a8131010605120a5c18b02961884041813101ea067c05981bb23a203620cfc083026203d400180188073373401c823b04a232aa0c5c0f50dd1052e312814b010604c407a86e901e5052e31280b301ea1ba461480f5033104ce1388dbc810703b407a8003113a3e7c28c866f02220644041857d0c4a0f2c1eb82a48107472407a80ed0006227433781910cda04c4041412198ae37741278dc2810704440418c0d191639a412781211cb1020e088844b010632245e2824d190a04867c887bb00ee42bc83f40838222089c1288c0b03ae395c857813280fb1c3c735871b1cb2093c645400d81da03d4095800c8073331411e8eae8017020c00580b3007201f44b786e908fa009a01cc0830016558c00580b3007204ac0568dbf18a60944a9a4083824200e4041800b016634bc0a5894501c5052e0a58c531b62164468b81b3038504863748083001602cc03e80268107020c4b78476810700f4005c00b045901ee7348c8904a2395a03cc3691ff101d60908048801702cc374818b0016159c001896f001a2f8403a84770ae6094a00cc0791ca639a400c8c8a8017062c059807b033e01ec0f7818b016648047a881ad0106002c0038567000625bc90e8075213e094c2b994b30355067e374806112de0ccc23b8f91033e083a03dc5670086062c37480b30dfa000c4b7807500f62f8412984770b9604ca0c5c0b30dd225144b7816b88f60a3a0b1c1f515e505160248121044e09c40fd41219bba00646da404f809e089c1288dc0819337ac6f0822718b501f60388f508023004403e8f9880231eec2b981110242189400884671286001c06441278222029a08cc8bf0b9e031a054c16b0ae6159c2808208803f04640938099022205ac2b989752642091c00f80a88233049c04c81bf02d503de020806d096602a2061c61b25e21e4406140d5a6260a02064c1110492048400488f6818f026c0f98af4812f15042a680d080df15cc123405d8222062a025c0031e51011e761824f19810036063809900c23e7c00681ad12864804782866d017202640f381ad028a000c15381c501aa2354025805d0c1631cc0e5400d813201847cf80050006)))) (q (q (ReplayFast.packedGroup 6 0x192046c1990dd2095405e81dc8107018c0cc86e9017a053c1348009183e143475940658016004c00c89e10006019433c86db00ae01fc07283b880ff095423b81dc803b006400e405981f600d200ec0130106015c500875500fe26bc1c3817b02be0164430801c8107090c01e807f002626bc040c031033215b203fc0131f02270a015c02b006901f605c805480bb00f402e407b80c6251a03bc063087d012e0a9804a80e700f492b406d9eda2234030c28d1539016e2aa870724be1b6c4468ef11dd20ec49e4405189e20f7caf18ef1117a1b6c414936b00863c4c07e94a9153501360cd81a3007a1174256905b24ad012e7c08acc808f167410a8577008b00dca6a404180960eba01fc047049a089c65a403b8026042a008c0130ace004201cc013007a06c40448031033202e43748cba806b1ba40db403382a6023a016c041282900ae08d8230805300ac014824d04a22f32015cc25179e093c60f4029983a089c5e4400980160a3a003c0512ad5001609581d0800700243748003000e002c00280610a0200e410d80290056312460f824f184900ae01c8141016100a65e78cb118920a8200cc00b013900260038003002d001e0038071001203940564007813604ac00380e50199001e00380190036533200cc003000e020c09586e900c200fc006c051006e4aa2003c0d3000e039437440078256000c003800d000a1444030400d800e020c095803703be080a003c0c50006001c01b80510256029c147400782a604ac00280e500c2143c0068083264e0f2c003812b000a054c0e982c5059201843cf8f8705960782006c12b0019001e095800501ca0184287808302a600a499383e9000e020c0a98c6303b602c2003c12b1c3e093463185ad058e03a2001c00301ca001c25781d0800f000c00c802b000e03940968ff7006608a436980e5013604ac25e829d005a0eb41d7899105aa074a019c00300321c2409f402d80ee2642015c6c5096240a409f40198006006425d81de8033000c00c84bd03bd006600c80070006039404d810102363dcc6318c030256264403b8172800f001c00cc003095e077a003c003005a0064072800708e600ac0808051007e0844052402b8cda11bc239802b237e1b3c095829f025a13ac30f86fd178e06e41d783ad045e29c41a88f45004500ae8df80e5013604fc99d9591008a033445684eb046a04ac011830f0b9a05341a8807d0759001e00180e5005600b400c809b022e1a9c09f933b0536188c066812b023643ac0038f7301b62fd4218400780060394016802b022e0394353802b000e1c6404a402b813600aa016c0e501361b1425886a1022e00ae2748655053e090200cc01903be000a00cc003097a12bc08d8f7318e6001e1498291027d000e001809b00b60912001c01300061ba40038f7f22b20064015812b0b8a558c1b68149021e02cc125402b800e1ba400191590091006600191590dd2001c0159239223e002c08680188057000c8ac86e9000e00ac09580488057000c8ac86e9000e00acab180488057000c1d7831b061e0eb48ac86e9000e00ac07981d5003100ae1d7830f075a3dfc2e2855280071ba40038f7f005600d409585c52ac601b4001804d023e0eb401681d31321000e2df956302563dfc0018c7b075a0ebc98180c700760ccc039803280db00d402dc5c5037100d600386e9005600e401a804d803e02b201ac0070dd2040404d814501ad00b67be8405005900660e9801880573dfc892923923ea002c01c80b100f6387c04085af04de089c6544007a152001c009c00b0071001e0368f7f0136004c02686cb0156001c01a8c6300b600ac03bc42b01bd00ae04d85231efe318c6018fe900ee447c01580c3058604ac0ec405b80da43347bf8c03223e026c31291d1032900d61488986800f3fa4003911f00da3dfc02d81591786474c01a819a80b714447f4807700da3dfc04d8c0318c6143402d807f264e0fa44c183a6809b01b47bf8071009a300c2868e1f011a48e48fa80b10102089c070825b01d631ba046cf7f00da300c0ab407f8856035a026c0710a02004c356804d00163a6408b86cf00fe312422a90b480ff002c03680b10146054c047808d04ae01fa051c10d03a501c600581d0802701b4009850f0016028a009c013012a01c40368f7f18e6472c06e804d23a600d432c800b0456066c88891f5016230bc1068e6b04ae07841c140dd80da3dfc4c840719efe01b43568990802711847f480070026447c7bf806d00e21af462440ab8d4a0d1a051c0a303ed01b603680f70966010404180aa8193190c07794f51f8a1f9430a9298814707f464482231cb9026614a8000806f073401b4083825600e2040ce1f01d216bc6618e4304b2388201bc081018a007c04c812b01020284064808300a21bac0f5803727ba006c828403783260264040812b00a2028406480830dd6078c11b81eb0b36007c39985870f2202c43af80dd014612e43128093050600dc3bc8dde81bb0204095910c810713448bc81951a5e175404180b08193026404b40b782de26e2040c081003e4492040c193025602640648567003e02c406e8283028602dc165808081bb4d04064c12b04161ba406440d98136035a04cc12b01310326892819c813b026c122406f8cfe5432032c6712959006e0c3812b0222006c03780648103) (ReplayFast.packedGroup 6 0x342068055143a04ac00280e5033200cc394870f021a2a143ac8002800b00240038005143900360048007143a04ac543809f001a077c0a8400d8012001c02a8a1d111a223c7b68eef024a3d6c00d8a88801300d4006881d001a452c004800f0022131409a40118012003c22e80130022018c00681ef026a3f8c29484c30176165c2ca841f0359003e00680112606040c00980850bce003c0048063081e07bc0d88015003e085c3508fe30042014c12e8e110696010200fc00900c600340089303273604d42688fe3002602142f3840f03de06c404982770042063402981d900f2060a00ac01f0022002400681ef1fc6065c01182f31f9e025400a402380c6044402380450e9a15d4123401f801a00449818103001e00242078fbd042d004e0af8008802300240af800d022206c4008840f229637ec48f94a3004d0046004800d0362004409a81ef00ea01348a5806f123d0046006800903620042007c225001300340d8803101121ba401c8009033209a465d8cb901663312004c6e900264e6c00490bf06de4ed2006c007001e00347708a8c801f001c0068a8d000e2c4c31680b5013a2bcc00793b301821a7407c400d800e0e6420d801f10423bbc006815f2bc62a42006cf3f004602142f383990836007c03188211dde044400780cd000e14f407281630076015c006402383da04442b980230ec251dc0d286cb2626003c38c4023801e06c41d4839903a63612010ca9d00a22a82008c40f00c60fa40f781110ae64c0c02e807507ee02bc9ef82f5004200ac22e845b00460042015c573048e051c0d1402383de01d4031845d08b601f40b0821e804307bc20783e9022202bc7f0908f23b24c4c41d805e803f00c4374804e802f01ac01b400d80f63422003c0a70042066402a8017001a0194003802b0e261ca44468ee91eda1f4c08281e502ea02142348072800f029c00b800d005a007c021804b0046001a00fc0a70042005c006801f00b2289a00fc02d004210340538199001a01940a9812b01b2007c01980910af200ba019c08d0109007e09586e9021a342c76687b704aa00fc00f8084805b008437480a70332005c006870f025e0434513812b005a00be54e80a700b6000c025402d8cf21d6403f80848043029c00b800d0042054c016804b00b62a72016c00d002e0314010402b9442054c55540218086289c1218032802f07fc010803b00ca015400b8199006201eca90401783fe008401d801700ca00ac01680fb037204bc5ea93590dea01d2016c02d004200340c2402b8486005a010c017004203ec015802381f600340ff8022804300b400b800d0c8a00f40408243159a001c387947715823f6c3f2889300c1005e04281b10bce05e40108055002d00860bc8065036207fc69d80a119f1005e03281ff00d2028403d400d801a02fc7c0802f0812005c0338042802f02fc7c081ff0bce01b4050802104d2025c03b8931034e005a010c065004201ee67780b319d901b605f81790bce34ec02a80699a6202cc697402f801a02fc0438f8103fe06a40178f811e7e0862017c17902fe029c535400d801a022c0f6816d1e7e00f403a815b07da00bc380811308a90036121803d03da0032033c15f01060232016c0650c8a1b02003c0650c8a001c61f40219fba419401080bf0e9e1c3c2f3802c809f06646f881991bba02cc0b8403581f6089401a40378dd205c2011c27b1f8e06e420183e5085e0b941698be1011e01ec825943c8033057c00586e9004604a2006c09b019a06f462480a30a06152c00c80370019008e04d80cd04aa02140118019009e14442808c4900ce01a45df4023803e0292008c1a50ae604440088471022e0354011400780da001a030c061000d016e02d800680a3014400340a79e02001a01cc039000d00b606480068027004c01640a5802602e2051c0130151025e00980968143004c25540898112001a04fc013047102764368006812b004c08e4093802643f2047c0130f65021600980b080fb004c084407b8026039a03cc01306b901c6778800680d34d7c003406780264cba032c0ef000d015e078800680ab1534003404985a2074a014c0a100f500768a5840f004e3b6448f4019836a3f040244007800e006407d8111044a01ac0bb4019802600644e18013000e034400c862d0e0e0c8406084ff109622e47ad8f3f13ed006600980070032010c1cc806701a10046009846f0d8a02e40084019802600747898f81000e03444e083f10e0e006200ecf810026104400380b701a10066009800701a218b41c0864e801b004c03e400782be1ba4003800d0016199a006c0130016057c003800d00ae003404d80cd0032449400485010b2a088403480848033026c066801d051e00a400c401d8136033405e804907a200662c191ce801b004c0d2818908aa02e47f480550f3e0f440544007800e1d740af86e90016026c06b86b908c2027a003c15f001a1ba4005809b2472002482780d7019a006c3c885011d3216540038028801b057c00c86e9001900660af9239034600ac23086b8801b01c40af800b0136035c3c88e99001a013c003c0130016006420880b900ae0024230850f005a0c5403c81150126001ca8a400d8026002c0af8205001a002c0274019803a0064032808f04d2004c7be89af00621ba40cc8fdd1bba02cc6e8408f8486)) (q (ReplayFast.packedGroup 2 0x7415686c32a2900360048003211e528ca7e93c68013001c7898002800f000c0048024800b07bc001c009006a001c0018a391f022a32001c009019e001c1ef800304fa01c2001c009000e2a4404d8a1d025600342068003113220a40668009000e287409580e50066032c7be8a89077a2a2a001c009000e) (q (ReplayFast.packedGroup 1 0x1d3c3cf915101320b3c0e940018002006400b800927ba42740018035000e001408180290091001600480070032000c00294a327ba1c3400687910222) (ReplayFast.packedGroup 0 0x2000c97d80068003000c0058035010a103c8a581390002)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok33983 : (runProg 6 (evenMask 217) (s33983,get4 s33983 0) p33983).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H3_R1_H4_R1.H1 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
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
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z304 := (m.upC 6 0 [7, 4, 38] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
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
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z942 := (m.upC 18 0 [19, 22, 2] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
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
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1056 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1088 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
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
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1171 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1179 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1392 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1415 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1422 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1428 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1429 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1433 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1461 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1471 := (m.upC 28 0 [29, 12] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
  have Z1475 := (m.upC 28 0 [30, 12] (by decide))
  have Z1477 := (m.upC 28 0 [24, 20] (by decide))
  have Z1478 := (m.upC 28 0 [24, 12] (by decide))
  have Z1483 := (m.lowC 28 0 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [29, 30] (by decide))
  have Z1485 := (m.upC 28 1 [29, 24] (by decide))
  have Z1486 := (m.upC 28 1 [29, 20] (by decide))
  have Z1487 := (m.upC 28 1 [29, 12] (by decide))
  have Z1489 := (m.upC 28 1 [30, 24] (by decide))
  have Z1490 := (m.upC 28 1 [30, 20] (by decide))
  have Z1491 := (m.upC 28 1 [30, 12] (by decide))
  have Z1493 := (m.upC 28 1 [24, 20] (by decide))
  have Z1494 := (m.upC 28 1 [24, 12] (by decide))
  have Z1496 := (m.upC 28 1 [20, 12] (by decide))
  have Z1499 := (m.lowC 28 1 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1567 := (m.upC 30 0 [28, 22, 14] (by decide))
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
  have Z1606 := (m.sepC 31 (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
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
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2000 := (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2317 := (m.upC 44 1 [45, 12] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2324 := (m.upC 44 1 [40, 12] (by decide))
  have Z2326 := (m.upC 44 1 [36, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2397 := (m.upC 46 0 [44, 38, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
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
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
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
  have Z2574 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2587 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2589 := (m.upC 50 0 [48, 58, 34] (by decide))
  have Z2590 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2591 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2612 := (m.upC 50 1 [48, 54, 58] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2615 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2633 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2737 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2745 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2746 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2790 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2901 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2957 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3007 := (m.upC 58 0 [59, 50, 42] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3043 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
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
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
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
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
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
  have Z3902 := (m.poolC true [13] [16, 32] 0 1 (by decide))
  have Z3903 := (m.poolC true [13] [16, 32] 1 0 (by decide))
  have Z3979 := (m.poolC true [7, 13] [32] 0 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3983 := (m.poolC true [7, 14] [32] 0 0 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4015 := (m.poolC true [7, 37] [32] 0 0 (by decide))
  have Z4027 := (m.poolC true [7, 42] [32] 0 0 (by decide))
  have Z4031 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4051 := (m.poolC true [11, 13] [32] 0 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4055 := (m.poolC true [11, 14] [32] 0 0 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4071 := (m.poolC true [11, 25] [32] 0 0 (by decide))
  have Z4075 := (m.poolC true [11, 26] [32] 0 0 (by decide))
  have Z4079 := (m.poolC true [11, 31] [32] 0 0 (by decide))
  have Z4083 := (m.poolC true [11, 35] [32] 0 0 (by decide))
  have Z4087 := (m.poolC true [11, 37] [32] 0 0 (by decide))
  have Z4099 := (m.poolC true [11, 42] [32] 0 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4103 := (m.poolC true [11, 47] [32] 0 0 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4127 := (m.poolC true [13, 19] [32] 0 0 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4135 := (m.poolC true [13, 22] [32] 0 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4139 := (m.poolC true [13, 25] [32] 0 0 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4143 := (m.poolC true [13, 26] [32] 0 0 (by decide))
  have Z4144 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4145 := (m.poolC true [13, 31] [16] 0 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4149 := (m.poolC true [13, 35] [16] 0 0 (by decide))
  have Z4150 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4151 := (m.poolC true [13, 35] [32] 0 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4165 := (m.poolC true [13, 42] [16] 0 0 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4169 := (m.poolC true [13, 47] [16] 0 0 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4171 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4191 := (m.poolC true [14, 19] [32] 0 0 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4203 := (m.poolC true [14, 25] [32] 0 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4218 := (m.poolC true [14, 37] [16] 1 0 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4232 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4235 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4274 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4275 := (m.poolC true [19, 35] [32] 0 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4377 := (m.poolC true [22, 31] [16] 0 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4379 := (m.poolC true [22, 31] [32] 0 0 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4423 := (m.poolC true [25, 26] [32] 0 0 (by decide))
  have Z4427 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4435 := (m.poolC true [25, 37] [32] 0 0 (by decide))
  have Z4447 := (m.poolC true [25, 42] [32] 0 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4478 := (m.poolC true [26, 37] [16] 1 0 (by decide))
  have Z4495 := (m.poolC true [26, 47] [32] 0 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4513 := (m.poolC true [31, 35] [16] 0 0 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4533 := (m.poolC true [31, 47] [16] 0 0 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4555 := (m.poolC true [35, 37] [32] 0 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4571 := (m.poolC true [35, 47] [32] 0 0 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4675 := (m.poolC true [42, 47] [32] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [12] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 23] [12] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 27] [12] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [12] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 39] [12] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 43] [12] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [12] 1 0 (by decide))
  have Z6110 := (m.poolC false [6, 15] [12] 1 0 (by decide))
  have Z6166 := (m.poolC false [6, 63] [12] 1 0 (by decide))
  have Z6173 := (m.poolC false [9, 15] [12] 0 0 (by decide))
  have Z6174 := (m.poolC false [9, 15] [12] 1 0 (by decide))
  have Z6234 := (m.poolC false [10, 15] [12] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [12] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [12] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [12] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [12] 1 0 (by decide))
  have Z6309 := (m.poolC false [15, 33] [12] 0 0 (by decide))
  have Z6310 := (m.poolC false [15, 33] [12] 1 0 (by decide))
  have Z6314 := (m.poolC false [15, 34] [12] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 39] [12] 1 0 (by decide))
  have Z6321 := (m.poolC false [15, 43] [12] 0 0 (by decide))
  have Z6322 := (m.poolC false [15, 43] [12] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 51] [12] 1 0 (by decide))
  have Z6329 := (m.poolC false [15, 53] [12] 0 0 (by decide))
  have Z6330 := (m.poolC false [15, 53] [12] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 54] [12] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 57] [12] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 58] [12] 1 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [12] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [12] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 43] [12] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 51] [12] 1 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [12] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6522 := (m.poolC false [27, 57] [12] 1 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6570 := (m.poolC false [34, 39] [12] 1 0 (by decide))
  have Z6574 := (m.poolC false [34, 43] [12] 1 0 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6602 := (m.poolC false [39, 43] [12] 1 0 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6662 := (m.poolC false [51, 57] [12] 1 0 (by decide))
  have Z6670 := (m.poolC false [51, 63] [12] 1 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 58] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 58] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 58] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 27, 58] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 58] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 58] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 18, 23] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 58] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [10, 15, 53] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 15, 58] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 27, 58] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 57] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 58] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 58] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 34, 53] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 34, 57] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 39, 57] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 58] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 43, 53] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 43, 57] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 43, 58] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 51, 57] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 51, 58] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 53, 58] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 54, 58] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 57, 58] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 58, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 58] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 43, 58] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 51, 58] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 58] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 54, 58] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 34, 58] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [27, 43, 58] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 57, 58] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 58] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 43, 58] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  intro h14 h16 h24 h39 h56 h60 h62 h64 h80 h84 h86 h103 h106 h111 h120 h124 h126 h127
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u39 := posOk (f:=f) (i:=39) ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mpr h39)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u1 := Z1
  have u65 := Z2
  have u22 := (R u86 Z1095 86)
  have u29 := Z1466
  have u93 := Z1467
  have u42 := (R u106 Z2136 106)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u61 := (R u62 (R u45 (R u29 Z3115 29) 45) 62)
  have u125 := (R u127 (R u109 (R u93 Z3147 93) 109) 127)
  have u63 := (R u127 Z3211 127)
  have good : Claims4 f s33983 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3512,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R Z745 u16 16),Z4838,(R Z745 u16 16),(R Z745 u16 16)⟩,⟨(R u93 Z1582 93),Z6358,(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u106 Z2281 106),(R (R (R Z7488 u16 16) u64 64) u80 80),(R u106 Z2281 106),(R u106 Z2281 106)⟩⟩,⟨⟨Z147,Z3764,Z147,Z147⟩,⟨(R u93 Z1088 93),Z5024,(R u93 Z1088 93),(R u93 Z1088 93)⟩,⟨Z1818,(R Z6818 u24 24),Z1818,Z1818⟩,⟨(R u113 Z2516 113),Z7691,(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨Z340,(R Z4122 u14 14),Z340,Z340⟩,⟨Z1321,Z5238,Z1321,Z1321⟩,⟨Z1951,Z7122,Z1951,Z1951⟩,(R u56 Z2737 56)⟩,⟨⟨Z534,Z4495,Z534,Z534⟩,⟨(R u60 Z1420 60),Z5572,(R u60 Z1420 60),(R u60 Z1420 60)⟩,⟨(R u106 Z2166 106),(R (R Z7421 u16 16) u80 80),(R u106 Z2166 106),(R u106 Z2166 106)⟩,(R (R u60 Z3077 60) u64 64)⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3615,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u113 (R u65 Z875 65) 113),(R Z4907 u14 14),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1639,Z6602,Z1639,Z1639⟩,⟨(R u109 Z2324 109),Z7555,(R u109 Z2324 109),(R u109 Z2324 109)⟩⟩,⟨⟨Z182,Z3859,Z182,Z182⟩,⟨(R u86 Z1141 86),(R (R Z5079 u14 14) u84 84),(R u86 Z1141 86),(R u86 Z1141 86)⟩,⟨Z1834,Z6839,Z1834,Z1834⟩,⟨(R u113 Z2552 113),Z7736,(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨(R (R Z379 u16 16) u24 24),(R Z4147 u14 14),(R (R Z379 u16 16) u24 24),(R (R Z379 u16 16) u24 24)⟩,⟨Z1348,Z5280,Z1348,Z1348⟩,⟨Z1973,(R (R (R Z7201 u16 16) u64 64) u80 80),Z1973,Z1973⟩,(R u56 Z2852 56)⟩,⟨⟨Z557,Z4604,Z557,Z557⟩,⟨Z1445,Z5658,Z1445,Z1445⟩,⟨(R u106 Z2185 106),(R (R Z7437 u16 16) u80 80),(R u106 Z2185 106),(R u106 Z2185 106)⟩,(R u127 Z3300 127)⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3651,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z959,Z4932,Z959,Z959⟩,⟨(R u49 (R u1 Z1679 1) 49),Z6772,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u45 (R u39 Z2393 39) 45),Z7616,(R u45 (R u39 Z2393 39) 45),(R u45 (R u39 Z2393 39) 45)⟩⟩,⟨⟨Z247,(R Z3902 u14 14),Z247,Z247⟩,⟨Z1177,(R Z5127 u14 14),Z1177,Z1177⟩,⟨Z1855,Z6870,Z1855,Z1855⟩,⟨(R u113 Z2602 113),Z7782,(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨(R u1 Z408 1),(R Z4172 u14 14),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1382,(R Z5357 u84 84),Z1382,Z1382⟩,⟨(R u56 (R u39 Z2033 39) 56),Z7326,(R u56 (R u39 Z2033 39) 56),(R u56 (R u39 Z2033 39) 56)⟩,Z2946⟩,⟨⟨Z580,(R Z4756 u14 14),Z580,Z580⟩,⟨(R u29 Z1478 29),Z5974,(R u29 Z1478 29),(R u29 Z1478 29)⟩,⟨Z2218,(R (R Z7454 u16 16) u80 80),Z2218,Z2218⟩,Z3372⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3722,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z999,Z4979,Z999,Z999⟩,⟨(R u106 Z1755 106),(R (R (R Z6792 u16 16) u64 64) u80 80),(R u106 Z1755 106),(R u106 Z1755 106)⟩,⟨(R (R Z2483 u80 80) u111 111),(R Z7662 u24 24),(R (R Z2483 u80 80) u111 111),(R (R Z2483 u80 80) u111 111)⟩⟩,⟨⟨Z291,Z4015,Z291,Z291⟩,⟨Z1199,(R Z5195 u84 84),Z1199,Z1199⟩,⟨Z1871,(R (R Z7068 u16 16) u80 80),Z1871,Z1871⟩,(R (R Z2675 u120 120) u124 124)⟩,⟨⟨Z497,(R Z4274 u84 84),Z497,Z497⟩,⟨Z1403,Z5515,Z1403,Z1403⟩,⟨Z2071,(R (R Z7403 u16 16) u80 80),Z2071,Z2071⟩,(R u127 Z3044 127)⟩,⟨⟨(R Z613 u80 80),(R Z4788 u84 84),(R Z613 u80 80),(R Z613 u80 80)⟩,⟨(R u62 (R u29 Z1507 29) 62),(R (R (R Z6302 u16 16) u24 24) u80 80),(R u62 (R u29 Z1507 29) 62),(R u62 (R u29 Z1507 29) 62)⟩,⟨Z2249,(R (R Z7470 u16 16) u80 80),Z2249,Z2249⟩,Z3462⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3542,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z750,Z4849,Z750,Z750⟩,⟨(R u127 (R u93 Z1592 93) 127),Z6426,(R u127 (R u93 Z1592 93) 127),(R u127 (R u93 Z1592 93) 127)⟩,⟨(R u45 Z2297 45),Z7494,(R u45 Z2297 45),(R u45 Z2297 45)⟩⟩,⟨⟨Z159,Z3774,Z159,Z159⟩,⟨(R u86 Z1127 86),(R Z5060 u14 14),(R u86 Z1127 86),(R u86 Z1127 86)⟩,⟨Z1822,(R Z6822 u24 24),Z1822,Z1822⟩,⟨(R u113 Z2521 113),Z7703,(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨(R Z349 u103 103),(R (R Z4127 u14 14) u84 84),(R Z349 u103 103),(R Z349 u103 103)⟩,⟨Z1329,Z5248,Z1329,Z1329⟩,⟨Z1957,(R Z7157 u64 64),Z1957,Z1957⟩,(R u86 Z2770 86)⟩,⟨⟨Z542,Z4518,Z542,Z542⟩,⟨Z1424,Z5593,Z1424,Z1424⟩,⟨(R u106 Z2173 106),(R (R (R Z7425 u16 16) u24 24) u80 80),(R u106 Z2173 106),(R u106 Z2173 106)⟩,(R (R u62 (R Z3180 u61 61) 62) u64 64)⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3619,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R Z906 u22 22),(R Z4911 u14 14),(R Z906 u22 22),(R Z906 u22 22)⟩,⟨Z1647,(R Z6670 u64 64),Z1647,Z1647⟩,⟨(R u45 Z2331 45),(R Z7571 u24 24),(R u45 Z2331 45),(R u45 Z2331 45)⟩⟩,⟨⟨(R Z190 u84 84),Z3863,(R Z190 u84 84),(R Z190 u84 84)⟩,⟨(R u86 Z1145 86),(R Z5103 u14 14),(R u86 Z1145 86),(R u86 Z1145 86)⟩,⟨Z1838,Z6846,Z1838,Z1838⟩,⟨(R u113 Z2556 113),Z7745,(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨Z385,(R Z4151 u14 14),Z385,Z385⟩,⟨Z1354,(R Z5329 u84 84),Z1354,Z1354⟩,⟨(R u39 Z1983 39),(R (R (R Z7295 u16 16) u24 24) u80 80),(R u39 Z1983 39),(R u39 Z1983 39)⟩,(R (R u56 (R Z2865 u24 24) 56) u64 64)⟩,⟨⟨Z561,Z4737,Z561,Z561⟩,⟨(R Z1462 u124 124),Z5674,(R Z1462 u124 124),(R Z1462 u124 124)⟩,⟨Z2189,(R (R Z7441 u16 16) u80 80),Z2189,Z2189⟩,Z3325⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3672,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z980,(R Z4941 u84 84),Z980,Z980⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R Z6780 u16 16) u80 80),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨Z2446,(R Z7636 u24 24),Z2446,Z2446⟩⟩,⟨⟨(R u86 Z276 86),Z3982,(R u86 Z276 86),(R u86 Z276 86)⟩,⟨Z1181,(R Z5133 u14 14),Z1181,Z1181⟩,⟨Z1859,(R (R (R Z6934 u16 16) u24 24) u80 80),Z1859,Z1859⟩,⟨(R u113 Z2612 113),(R Z7811 u64 64),(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨(R u65 Z446 65),Z4200,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1388,(R Z5367 u84 84),Z1388,Z1388⟩,⟨(R u56 (R u39 Z2038 39) 56),Z7345,(R u56 (R u39 Z2038 39) 56),(R u56 (R u39 Z2038 39) 56)⟩,(R u106 Z2982 106)⟩,⟨⟨(R Z590 u16 16),(R Z4762 u14 14),(R Z590 u16 16),(R Z590 u16 16)⟩,⟨(R u93 Z1486 93),Z5994,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨Z2225,(R (R Z7458 u16 16) u80 80),Z2225,Z2225⟩,Z3392⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3733,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1009,Z4986,Z1009,Z1009⟩,⟨Z1765,Z6797,Z1765,Z1765⟩,⟨(R u49 Z2497 49),(R Z7667 u24 24),(R u49 Z2497 49),(R u49 Z2497 49)⟩⟩,⟨⟨Z300,(R Z4051 u14 14),Z300,Z300⟩,⟨Z1235,(R Z5199 u84 84),Z1235,Z1235⟩,⟨(R u109 Z1905 109),(R (R Z7072 u16 16) u80 80),(R u109 Z1905 109),(R u109 Z1905 109)⟩,(R (R (R Z2679 u84 84) u120 120) u124 124)⟩,⟨⟨(R u106 Z501 106),Z4378,(R u106 Z501 106),(R u106 Z501 106)⟩,⟨Z1408,Z5523,Z1408,Z1408⟩,⟨(R (R Z2080 u103 103) u120 120),(R (R Z7407 u16 16) u80 80),(R (R Z2080 u103 103) u120 120),(R (R Z2080 u103 103) u120 120)⟩,(R u60 Z3055 60)⟩,⟨⟨(R Z617 u80 80),(R Z4794 u84 84),(R Z617 u80 80),(R Z617 u80 80)⟩,⟨(R u93 (R u86 Z1531 86) 93),(R (R Z6314 u16 16) u80 80),(R u93 (R u86 Z1531 86) 93),(R u93 (R u86 Z1531 86) 93)⟩,⟨(R u60 Z2259 60),(R (R Z7474 u16 16) u80 80),(R u60 Z2259 60),(R u60 Z2259 60)⟩,Z3467⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3566,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R (R Z773 u80 80) u111 111),Z4859,(R (R Z773 u80 80) u111 111),(R (R Z773 u80 80) u111 111)⟩,⟨Z1606,Z6510,Z1606,Z1606⟩,⟨(R u45 Z2302 45),(R Z7505 u24 24),(R u45 Z2302 45),(R u45 Z2302 45)⟩⟩,⟨⟨Z163,Z3828,Z163,Z163⟩,⟨(R u86 Z1133 86),(R Z5064 u14 14),(R u86 Z1133 86),(R u86 Z1133 86)⟩,⟨Z1826,(R (R Z6828 u24 24) u64 64),Z1826,Z1826⟩,⟨(R u49 Z2528 49),Z7712,(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨Z353,(R Z4136 u14 14),Z353,Z353⟩,⟨Z1336,Z5258,Z1336,Z1336⟩,⟨Z1963,(R Z7187 u64 64),Z1963,Z1963⟩,(R u56 (R u39 Z2790 39) 56)⟩,⟨⟨Z546,Z4534,Z546,Z546⟩,⟨(R u60 Z1428 60),Z5611,(R u60 Z1428 60),(R u60 Z1428 60)⟩,⟨(R u106 Z2177 106),(R (R (R Z7429 u16 16) u24 24) u80 80),(R u106 Z2177 106),(R u106 Z2177 106)⟩,(R u127 Z3242 127)⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3635,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u86 Z927 86),(R Z4921 u84 84),(R u86 Z927 86),(R u86 Z927 86)⟩,⟨(R Z1655 u80 80),(R (R Z6749 u16 16) u80 80),(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨(R u109 Z2357 109),(R (R Z7577 u24 24) u64 64),(R u109 Z2357 109),(R u109 Z2357 109)⟩⟩,⟨⟨Z194,Z3873,Z194,Z194⟩,⟨Z1160,(R Z5109 u14 14),Z1160,Z1160⟩,⟨Z1847,Z6850,Z1847,Z1847⟩,⟨(R u49 Z2576 49),Z7769,(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨Z392,(R Z4156 u14 14),Z392,Z392⟩,⟨Z1358,(R Z5340 u84 84),Z1358,Z1358⟩,⟨(R u39 Z1998 39),(R (R Z7300 u16 16) u80 80),(R u39 Z1998 39),(R u39 Z1998 39)⟩,(R u49 Z2901 49)⟩,⟨⟨Z565,Z4741,Z565,Z565⟩,⟨(R u29 Z1468 29),Z5719,(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨Z2204,(R (R Z7445 u16 16) u80 80),Z2204,Z2204⟩,Z3335⟩⟩,⟨⟨⟨Z88,Z3682,Z88,Z88⟩,⟨(R Z985 u84 84),(R Z4947 u84 84),(R Z985 u84 84),(R Z985 u84 84)⟩,⟨(R Z1736 u42 42),(R (R Z6784 u16 16) u80 80),(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨(R (R Z2459 u16 16) u64 64),(R Z7645 u24 24),(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩⟩,⟨⟨(R u86 Z283 86),Z3994,(R u86 Z283 86),(R u86 Z283 86)⟩,⟨Z1186,(R Z5143 u14 14),Z1186,Z1186⟩,⟨Z1863,(R (R Z6940 u16 16) u80 80),Z1863,Z1863⟩,⟨(R u113 Z2616 113),(R Z7839 u64 64),(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨(R Z483 u42 42),Z4211,(R Z483 u42 42),(R Z483 u42 42)⟩,⟨Z1392,(R Z5377 u84 84),Z1392,Z1392⟩,⟨(R u56 Z2044 56),Z7364,(R u56 Z2044 56),(R u56 Z2044 56)⟩,(R u60 Z3002 60)⟩,⟨⟨Z599,Z4772,Z599,Z599⟩,⟨(R u93 Z1491 93),(R (R Z6042 u16 16) u80 80),(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨Z2235,(R (R Z7462 u16 16) u80 80),Z2235,Z2235⟩,Z3413⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3741,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u29 Z1056 29),Z4997,(R u29 Z1056 29),(R u29 Z1056 29)⟩,⟨Z1800,(R Z6805 u64 64),Z1800,Z1800⟩,⟨(R u113 Z2508 113),(R Z7674 u24 24),(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨(R u39 Z310 39),Z4071,(R u39 Z310 39),(R u39 Z310 39)⟩,⟨(R u29 Z1255 29),Z5223,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z1924,(R (R Z7076 u16 16) u80 80),Z1924,Z1924⟩,(R u113 Z2713 113)⟩,⟨⟨(R u106 Z505 106),Z4404,(R u106 Z505 106),(R u106 Z505 106)⟩,⟨Z1412,Z5533,Z1412,Z1412⟩,⟨(R u45 Z2096 45),(R (R Z7412 u16 16) u80 80),(R u45 Z2096 45),(R u45 Z2096 45)⟩,(R u60 Z3062 60)⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z4820,(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u29 Z1554 29),(R (R Z6326 u16 16) u80 80),(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R Z2264 u42 42),(R (R (R Z7478 u16 16) u64 64) u80 80),(R Z2264 u42 42),(R Z2264 u42 42)⟩,Z3493⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3579,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u49 (R u1 Z840 1) 49),Z4871,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R (R (R Z1630 u16 16) u24 24) u64 64),Z6546,(R (R (R Z1630 u16 16) u24 24) u64 64),(R (R (R Z1630 u16 16) u24 24) u64 64)⟩,⟨(R u109 Z2314 109),Z7515,(R u109 Z2314 109),(R u109 Z2314 109)⟩⟩,⟨⟨Z167,Z3832,Z167,Z167⟩,⟨(R u86 Z1137 86),(R (R Z5075 u14 14) u84 84),(R u86 Z1137 86),(R u86 Z1137 86)⟩,⟨Z1830,Z6832,Z1830,Z1830⟩,⟨(R u49 Z2532 49),Z7730,(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨Z366,(R Z4143 u14 14),Z366,Z366⟩,⟨Z1343,Z5268,Z1343,Z1343⟩,⟨Z1969,(R (R Z7195 u16 16) u80 80),Z1969,Z1969⟩,(R (R Z2836 u103 103) u120 120)⟩,⟨⟨Z551,Z4556,Z551,Z551⟩,⟨(R u60 Z1432 60),Z5638,(R u60 Z1432 60),(R u60 Z1432 60)⟩,⟨(R u106 Z2181 106),(R (R (R (R Z7433 u16 16) u24 24) u64 64) u80 80),(R u106 Z2181 106),(R u106 Z2181 106)⟩,(R u127 (R Z3259 u125 125) 127)⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3642,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z941,Z4926,Z941,Z941⟩,⟨Z1659,Z6765,Z1659,Z1659⟩,⟨(R u109 Z2364 109),(R Z7587 u64 64),(R u109 Z2364 109),(R u109 Z2364 109)⟩⟩,⟨⟨(R u65 Z232 65),Z3877,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R Z1171 u24 24),(R Z5117 u14 14),(R Z1171 u24 24),(R Z1171 u24 24)⟩,⟨Z1851,Z6857,Z1851,Z1851⟩,⟨(R u49 Z2588 49),Z7774,(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨(R Z401 u80 80),(R Z4168 u14 14),(R Z401 u80 80),(R Z401 u80 80)⟩,⟨Z1369,(R Z5347 u84 84),Z1369,Z1369⟩,⟨(R u39 Z2002 39),(R (R Z7305 u16 16) u80 80),(R u39 Z2002 39),(R u39 Z2002 39)⟩,(R u113 Z2933 113)⟩,⟨⟨Z573,(R Z4751 u14 14),Z573,Z573⟩,⟨(R u29 Z1473 29),Z5756,(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨Z2212,(R (R Z7449 u16 16) u80 80),Z2212,Z2212⟩,Z3352⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3716,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z992,Z4969,Z992,Z992⟩,⟨Z1751,(R (R Z6788 u16 16) u80 80),Z1751,Z1751⟩,⟨Z2473,(R Z7654 u24 24),Z2473,Z2473⟩⟩,⟨⟨(R u86 Z287 86),Z4006,(R u86 Z287 86),(R u86 Z287 86)⟩,⟨Z1195,(R Z5159 u14 14),Z1195,Z1195⟩,⟨Z1867,(R (R (R Z6945 u16 16) u64 64) u80 80),Z1867,Z1867⟩,(R u60 (R u56 Z2645 56) 60)⟩,⟨⟨Z491,Z4232,Z491,Z491⟩,⟨Z1396,Z5509,Z1396,Z1396⟩,⟨(R u56 Z2049 56),(R (R (R Z7399 u16 16) u24 24) u80 80),(R u56 Z2049 56),(R u56 Z2049 56)⟩,(R u127 Z3037 127)⟩,⟨⟨Z606,Z4778,Z606,Z606⟩,⟨(R (R u93 Z1499 93) u125 125),(R (R Z6174 u16 16) u80 80),(R (R u93 Z1499 93) u125 125),(R (R u93 Z1499 93) u125 125)⟩,⟨(R Z2240 u111 111),(R (R Z7466 u16 16) u80 80),(R Z2240 u111 111),(R Z2240 u111 111)⟩,Z3427⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3760,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u93 (R u86 Z1076 86) 93),Z5007,(R u93 (R u86 Z1076 86) 93),(R u93 (R u86 Z1076 86) 93)⟩,⟨(R Z1813 u103 103),Z6811,(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨(R u113 Z2512 113),(R Z7683 u24 24),(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨Z329,Z4087,Z329,Z329⟩,⟨(R u93 Z1292 93),Z5229,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z1943,(R (R (R Z7081 u16 16) u64 64) u80 80),Z1943,Z1943⟩,(R u113 Z2726 113)⟩,⟨⟨Z519,Z4447,Z519,Z519⟩,⟨Z1416,Z5545,Z1416,Z1416⟩,⟨(R u109 Z2121 109),(R (R Z7416 u16 16) u80 80),(R u109 Z2121 109),(R u109 Z2121 109)⟩,(R u60 Z3072 60)⟩,⟨⟨(R Z720 u80 80),Z4828,(R Z720 u80 80),(R Z720 u80 80)⟩,⟨(R u29 Z1565 29),(R (R Z6338 u16 16) u80 80),(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨Z2273,(R (R Z7484 u16 16) u80 80),Z2273,Z2273⟩,Z3500⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3517,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R Z746 u16 16),Z4839,(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R u127 (R u93 Z1583 93) 127),Z6378,(R u127 (R u93 Z1583 93) 127),(R u127 (R u93 Z1583 93) 127)⟩,⟨(R u106 Z2283 106),(R Z7489 u24 24),(R u106 Z2283 106),(R u106 Z2283 106)⟩⟩,⟨⟨Z148,Z3765,Z148,Z148⟩,⟨(R u86 Z1122 86),Z5042,(R u86 Z1122 86),(R u86 Z1122 86)⟩,⟨Z1819,(R Z6819 u24 24),Z1819,Z1819⟩,⟨(R u113 Z2517 113),(R Z7696 u64 64),(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨Z343,(R Z4123 u14 14),Z343,Z343⟩,⟨Z1322,Z5241,Z1322,Z1322⟩,⟨Z1953,Z7137,Z1953,Z1953⟩,(R u62 (R u56 Z2745 56) 62)⟩,⟨⟨Z536,Z4496,Z536,Z536⟩,⟨Z1421,Z5587,Z1421,Z1421⟩,⟨(R u106 Z2170 106),(R (R (R Z7422 u16 16) u64 64) u80 80),(R u106 Z2170 106),(R u106 Z2170 106)⟩,(R (R u60 Z3078 60) u64 64)⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3616,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u113 (R u65 Z876 65) 113),(R Z4908 u14 14),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1641,Z6606,Z1641,Z1641⟩,⟨(R u109 Z2326 109),(R Z7556 u64 64),(R u109 Z2326 109),(R u109 Z2326 109)⟩⟩,⟨⟨Z185,Z3860,Z185,Z185⟩,⟨(R u86 Z1142 86),(R (R Z5082 u14 14) u84 84),(R u86 Z1142 86),(R u86 Z1142 86)⟩,⟨Z1835,Z6840,Z1835,Z1835⟩,⟨(R u113 Z2553 113),(R Z7740 u64 64),(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨Z380,(R Z4148 u14 14),Z380,Z380⟩,⟨Z1349,Z5298,Z1349,Z1349⟩,⟨Z1974,Z7240,Z1974,Z1974⟩,(R (R u56 Z2861 56) u64 64)⟩,⟨⟨Z558,Z4675,Z558,Z558⟩,⟨Z1451,Z5663,Z1451,Z1451⟩,⟨(R u106 Z2186 106),(R (R Z7438 u16 16) u80 80),(R u106 Z2186 106),(R u106 Z2186 106)⟩,(R (R (R Z3316 u120 120) u124 124) u126 126)⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3654,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z960,(R Z4938 u84 84),Z960,Z960⟩,⟨(R u113 (R u65 Z1695 65) 113),Z6773,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u45 Z2395 45),Z7621,(R u45 Z2395 45),(R u45 Z2395 45)⟩⟩,⟨⟨(R Z270 u22 22),(R Z3903 u14 14),(R Z270 u22 22),(R Z270 u22 22)⟩,⟨Z1178,(R Z5128 u14 14),Z1178,Z1178⟩,⟨Z1856,Z6872,Z1856,Z1856⟩,⟨(R u113 Z2603 113),Z7783,(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨(R u1 Z421 1),(R Z4190 u84 84),(R u1 Z421 1),(R u1 Z421 1)⟩,⟨Z1383,(R Z5358 u84 84),Z1383,Z1383⟩,⟨(R u39 Z2034 39),(R (R Z7342 u24 24) u64 64),(R u39 Z2034 39),(R u39 Z2034 39)⟩,(R u62 (R u60 Z2947 60) 62)⟩,⟨⟨Z581,(R Z4757 u14 14),Z581,Z581⟩,⟨(R (R u29 Z1483 29) u61 61),Z5978,(R (R u29 Z1483 29) u61 61),(R (R u29 Z1483 29) u61 61)⟩,⟨Z2219,(R (R Z7455 u16 16) u80 80),Z2219,Z2219⟩,Z3373⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3724,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z1003,Z4980,Z1003,Z1003⟩,⟨(R u106 Z1756 106),Z6793,(R u106 Z1756 106),(R u106 Z1756 106)⟩,⟨(R (R Z2484 u80 80) u111 111),(R Z7663 u24 24),(R (R Z2484 u80 80) u111 111),(R (R Z2484 u80 80) u111 111)⟩⟩,⟨⟨(R u86 Z292 86),Z4027,(R u86 Z292 86),(R u86 Z292 86)⟩,⟨Z1200,(R Z5196 u84 84),Z1200,Z1200⟩,⟨(R u45 (R u39 Z1873 39) 45),(R (R Z7069 u16 16) u80 80),(R u45 (R u39 Z1873 39) 45),(R u45 (R u39 Z1873 39) 45)⟩,(R (R (R Z2676 u84 84) u120 120) u124 124)⟩,⟨⟨(R u106 Z498 106),(R Z4275 u84 84),(R u106 Z498 106),(R u106 Z498 106)⟩,⟨Z1404,Z5516,Z1404,Z1404⟩,⟨Z2074,(R (R Z7404 u16 16) u80 80),Z2074,Z2074⟩,Z3045⟩,⟨⟨(R Z614 u80 80),(R Z4789 u84 84),(R Z614 u80 80),(R Z614 u80 80)⟩,⟨(R u93 Z1527 93),(R (R Z6306 u16 16) u80 80),(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u60 Z2250 60),(R (R Z7471 u16 16) u80 80),(R u60 Z2250 60),(R u60 Z2250 60)⟩,Z3463⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3543,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z767,Z4850,Z767,Z767⟩,⟨(R u93 Z1593 93),(R Z6466 u24 24),(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u45 Z2298 45),Z7495,(R u45 Z2298 45),(R u45 Z2298 45)⟩⟩,⟨⟨Z160,Z3823,Z160,Z160⟩,⟨(R u86 Z1128 86),(R Z5061 u14 14),(R u86 Z1128 86),(R u86 Z1128 86)⟩,⟨Z1823,(R Z6823 u24 24),Z1823,Z1823⟩,⟨Z2522,(R Z7704 u64 64),Z2522,Z2522⟩⟩,⟨⟨(R Z350 u103 103),(R (R Z4128 u14 14) u84 84),(R Z350 u103 103),(R Z350 u103 103)⟩,⟨Z1330,Z5249,Z1330,Z1330⟩,⟨Z1960,Z7159,Z1960,Z1960⟩,(R u86 Z2779 86)⟩,⟨⟨Z543,Z4519,Z543,Z543⟩,⟨Z1425,Z5599,Z1425,Z1425⟩,⟨(R u106 Z2174 106),(R (R (R Z7426 u16 16) u24 24) u80 80),(R u106 Z2174 106),(R u106 Z2174 106)⟩,(R (R u62 (R Z3181 u61 61) 62) u64 64)⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3620,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z907,(R Z4912 u14 14),Z907,Z907⟩,⟨Z1650,(R (R Z6716 u16 16) u80 80),Z1650,Z1650⟩,⟨(R u62 (R u45 Z2332 45) 62),(R Z7572 u24 24),(R u62 (R u45 Z2332 45) 62),(R u62 (R u45 Z2332 45) 62)⟩⟩,⟨⟨(R Z191 u84 84),Z3864,(R Z191 u84 84),(R Z191 u84 84)⟩,⟨(R u86 Z1146 86),(R Z5104 u14 14),(R u86 Z1146 86),(R u86 Z1146 86)⟩,⟨Z1839,(R Z6847 u64 64),Z1839,Z1839⟩,⟨(R u113 Z2557 113),Z7748,(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨Z386,(R Z4152 u14 14),Z386,Z386⟩,⟨Z1355,(R Z5330 u84 84),Z1355,Z1355⟩,⟨(R u39 Z1984 39),(R (R Z7296 u16 16) u80 80),(R u39 Z1984 39),(R u39 Z1984 39)⟩,(R (R u56 (R Z2866 u24 24) 56) u64 64)⟩,⟨⟨Z562,Z4738,Z562,Z562⟩,⟨(R (R Z1463 u84 84) u124 124),Z5693,(R (R Z1463 u84 84) u124 124),(R (R Z1463 u84 84) u124 124)⟩,⟨Z2197,(R (R Z7442 u16 16) u80 80),Z2197,Z2197⟩,Z3328⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3675,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z981,(R Z4942 u84 84),Z981,Z981⟩,⟨Z1712,(R (R (R Z6781 u16 16) u24 24) u80 80),Z1712,Z1712⟩,⟨(R Z2456 u64 64),(R Z7637 u24 24),(R Z2456 u64 64),(R Z2456 u64 64)⟩⟩,⟨⟨Z277,Z3983,Z277,Z277⟩,⟨Z1182,(R Z5138 u14 14),Z1182,Z1182⟩,⟨Z1860,(R (R Z6936 u16 16) u80 80),Z1860,Z1860⟩,⟨(R u113 Z2613 113),Z7818,(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨(R u65 Z447 65),Z4202,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1389,(R Z5368 u84 84),Z1389,Z1389⟩,⟨(R u39 Z2039 39),Z7346,(R u39 Z2039 39),(R u39 Z2039 39)⟩,(R u106 Z2992 106)⟩,⟨⟨(R Z591 u16 16),(R Z4763 u14 14),(R Z591 u16 16),(R Z591 u16 16)⟩,⟨(R u93 Z1487 93),Z5998,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨Z2229,(R (R Z7459 u16 16) u80 80),Z2229,Z2229⟩,Z3393⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3735,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R Z1014 u24 24),Z4991,(R Z1014 u24 24),(R Z1014 u24 24)⟩,⟨(R u39 Z1770 39),Z6799,(R u39 Z1770 39),(R u39 Z1770 39)⟩,⟨(R u49 Z2505 49),(R Z7668 u24 24),(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨(R u39 Z304 39),(R Z4052 u14 14),(R u39 Z304 39),(R u39 Z304 39)⟩,⟨(R u86 Z1241 86),(R Z5202 u84 84),(R u86 Z1241 86),(R u86 Z1241 86)⟩,⟨(R u109 Z1906 109),(R (R Z7073 u16 16) u80 80),(R u109 Z1906 109),(R u109 Z1906 109)⟩,(R (R (R Z2680 u84 84) u120 120) u124 124)⟩,⟨⟨Z502,Z4379,Z502,Z502⟩,⟨Z1409,Z5526,Z1409,Z1409⟩,⟨(R (R Z2081 u103 103) u120 120),(R (R Z7409 u16 16) u80 80),(R (R Z2081 u103 103) u120 120),(R (R Z2081 u103 103) u120 120)⟩,(R u60 Z3056 60)⟩,⟨⟨(R u45 (R u29 Z634 29) 45),Z4813,(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R u93 Z1532 93),(R (R Z6318 u16 16) u80 80),(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨Z2260,(R (R Z7475 u16 16) u80 80),Z2260,Z2260⟩,Z3488⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3572,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R (R Z774 u80 80) u111 111),Z4862,(R (R Z774 u80 80) u111 111),(R (R Z774 u80 80) u111 111)⟩,⟨(R (R Z1627 u16 16) u24 24),Z6522,(R (R Z1627 u16 16) u24 24),(R (R Z1627 u16 16) u24 24)⟩,⟨(R u45 Z2303 45),(R Z7506 u24 24),(R u45 Z2303 45),(R u45 Z2303 45)⟩⟩,⟨⟨Z164,Z3829,Z164,Z164⟩,⟨(R u86 Z1134 86),(R Z5067 u14 14),(R u86 Z1134 86),(R u86 Z1134 86)⟩,⟨Z1827,Z6829,Z1827,Z1827⟩,⟨(R u49 Z2529 49),Z7716,(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨Z354,(R Z4138 u14 14),Z354,Z354⟩,⟨Z1337,Z5259,Z1337,Z1337⟩,⟨Z1964,(R (R Z7191 u16 16) u80 80),Z1964,Z1964⟩,(R u56 (R u39 Z2797 39) 56)⟩,⟨⟨Z547,Z4535,Z547,Z547⟩,⟨(R u60 Z1429 60),Z5612,(R u60 Z1429 60),(R u60 Z1429 60)⟩,⟨(R u106 Z2178 106),(R (R (R Z7430 u16 16) u24 24) u80 80),(R u106 Z2178 106),(R u106 Z2178 106)⟩,(R u127 Z3244 127)⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3637,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z929,Z4923,Z929,Z929⟩,⟨(R Z1656 u80 80),Z6756,(R Z1656 u80 80),(R Z1656 u80 80)⟩,⟨(R u109 Z2359 109),Z7581,(R u109 Z2359 109),(R u109 Z2359 109)⟩⟩,⟨⟨(R u1 Z195 1),Z3874,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1167,(R Z5110 u14 14),Z1167,Z1167⟩,⟨Z1848,Z6851,Z1848,Z1848⟩,⟨(R u49 Z2578 49),Z7770,(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨Z395,(R Z4165 u14 14),Z395,Z395⟩,⟨Z1359,(R Z5341 u84 84),Z1359,Z1359⟩,⟨(R u39 Z1999 39),(R (R Z7301 u16 16) u80 80),(R u39 Z1999 39),(R u39 Z1999 39)⟩,(R u113 Z2921 113)⟩,⟨⟨Z567,Z4742,Z567,Z567⟩,⟨(R u29 Z1469 29),Z5720,(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨Z2209,(R (R Z7446 u16 16) u80 80),Z2209,Z2209⟩,Z3339⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3683,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R Z986 u84 84),Z4966,(R Z986 u84 84),(R Z986 u84 84)⟩,⟨(R Z1737 u42 42),(R (R Z6785 u16 16) u80 80),(R Z1737 u42 42),(R Z1737 u42 42)⟩,⟨(R (R Z2460 u16 16) u64 64),(R Z7646 u24 24),(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩⟩,⟨⟨Z284,Z3996,Z284,Z284⟩,⟨Z1187,(R Z5148 u14 14),Z1187,Z1187⟩,⟨Z1864,(R (R Z6941 u16 16) u80 80),Z1864,Z1864⟩,(R u113 Z2617 113)⟩,⟨⟨Z486,Z4218,Z486,Z486⟩,⟨Z1393,(R Z5384 u84 84),Z1393,Z1393⟩,⟨Z2045,Z7370,Z2045,Z2045⟩,(R u60 Z3007 60)⟩,⟨⟨Z600,Z4773,Z600,Z600⟩,⟨(R u93 Z1493 93),(R (R Z6110 u16 16) u80 80),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R Z2236 u111 111),(R (R Z7463 u16 16) u80 80),(R Z2236 u111 111),(R Z2236 u111 111)⟩,Z3417⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3756,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u29 Z1057 29),Z5002,(R u29 Z1057 29),(R u29 Z1057 29)⟩,⟨Z1801,(R Z6806 u24 24),Z1801,Z1801⟩,⟨(R u113 Z2509 113),(R (R Z7677 u24 24) u64 64),(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨(R u39 Z320 39),Z4075,(R u39 Z320 39),(R u39 Z320 39)⟩,⟨(R u93 Z1281 93),Z5224,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z1936,(R (R Z7077 u16 16) u80 80),Z1936,Z1936⟩,(R u113 Z2714 113)⟩,⟨⟨Z506,Z4423,Z506,Z506⟩,⟨Z1413,Z5536,Z1413,Z1413⟩,⟨(R u109 (R u106 Z2110 106) 109),(R (R Z7413 u16 16) u80 80),(R u109 (R u106 Z2110 106) 109),(R u109 (R u106 Z2110 106) 109)⟩,(R u60 Z3066 60)⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z4821,(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u29 Z1555 29),(R (R Z6329 u16 16) u80 80),(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u106 Z2269 106),(R (R Z7479 u16 16) u80 80),(R u106 Z2269 106),(R u106 Z2269 106)⟩,Z3495⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3589,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u49 (R u1 Z846 1) 49),Z4889,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R (R (R Z1631 u16 16) u24 24) u64 64),Z6570,(R (R (R Z1631 u16 16) u24 24) u64 64),(R (R (R Z1631 u16 16) u24 24) u64 64)⟩,⟨(R u109 Z2315 109),Z7516,(R u109 Z2315 109),(R u109 Z2315 109)⟩⟩,⟨⟨Z172,Z3854,Z172,Z172⟩,⟨(R u86 Z1138 86),(R (R Z5076 u14 14) u84 84),(R u86 Z1138 86),(R u86 Z1138 86)⟩,⟨Z1831,Z6833,Z1831,Z1831⟩,⟨(R u113 Z2549 113),Z7733,(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨(R (R Z374 u16 16) u24 24),(R Z4144 u14 14),(R (R Z374 u16 16) u24 24),(R (R Z374 u16 16) u24 24)⟩,⟨Z1344,Z5271,Z1344,Z1344⟩,⟨Z1970,(R (R Z7196 u16 16) u80 80),Z1970,Z1970⟩,(R u56 Z2841 56)⟩,⟨⟨Z554,Z4571,Z554,Z554⟩,⟨(R u60 Z1433 60),Z5653,(R u60 Z1433 60),(R u60 Z1433 60)⟩,⟨(R u106 Z2182 106),(R (R Z7434 u16 16) u80 80),(R u106 Z2182 106),(R u106 Z2182 106)⟩,(R u127 (R (R Z3260 u111 111) u125 125) 127)⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3644,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z942,Z4927,Z942,Z942⟩,⟨(R u49 (R u1 Z1669 1) 49),Z6766,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u45 Z2383 45),Z7599,(R u45 Z2383 45),(R u45 Z2383 45)⟩⟩,⟨⟨(R u65 Z233 65),Z3878,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R Z1172 u24 24),(R Z5118 u14 14),(R Z1172 u24 24),(R Z1172 u24 24)⟩,⟨Z1852,Z6863,Z1852,Z1852⟩,⟨(R u49 Z2589 49),Z7776,(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨(R Z403 u80 80),(R Z4169 u14 14),(R Z403 u80 80),(R Z403 u80 80)⟩,⟨Z1370,(R Z5352 u84 84),Z1370,Z1370⟩,⟨(R u39 Z2003 39),(R (R (R Z7306 u16 16) u64 64) u80 80),(R u39 Z2003 39),(R u39 Z2003 39)⟩,(R u113 Z2934 113)⟩,⟨⟨Z574,(R (R Z4752 u14 14) u84 84),Z574,Z574⟩,⟨(R u29 Z1474 29),Z5774,(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨Z2213,(R (R Z7451 u16 16) u80 80),Z2213,Z2213⟩,Z3355⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3718,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z993,Z4970,Z993,Z993⟩,⟨(R u106 Z1752 106),(R (R Z6789 u16 16) u80 80),(R u106 Z1752 106),(R u106 Z1752 106)⟩,⟨Z2475,(R (R Z7659 u24 24) u64 64),Z2475,Z2475⟩⟩,⟨⟨Z288,Z4007,Z288,Z288⟩,⟨Z1196,(R Z5160 u14 14),Z1196,Z1196⟩,⟨Z1868,Z7010,Z1868,Z1868⟩,(R u60 (R u56 Z2646 56) 60)⟩,⟨⟨(R u106 Z492 106),Z4235,(R u106 Z492 106),(R u106 Z492 106)⟩,⟨Z1400,Z5510,Z1400,Z1400⟩,⟨(R u56 Z2050 56),(R (R Z7400 u16 16) u80 80),(R u56 Z2050 56),(R u56 Z2050 56)⟩,(R u127 Z3038 127)⟩,⟨⟨Z607,Z4779,Z607,Z607⟩,⟨Z1500,(R (R Z6234 u16 16) u80 80),Z1500,Z1500⟩,⟨(R Z2241 u111 111),(R (R (R Z7467 u16 16) u64 64) u80 80),(R Z2241 u111 111),(R Z2241 u111 111)⟩,Z3428⟩⟩,⟨⟨⟨Z139,Z3761,Z139,Z139⟩,⟨(R u93 (R u86 Z1077 86) 93),Z5015,(R u93 (R u86 Z1077 86) 93),(R u93 (R u86 Z1077 86) 93)⟩,⟨(R Z1814 u103 103),Z6812,(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨(R u113 Z2513 113),(R (R Z7684 u24 24) u64 64),(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨Z331,Z4099,Z331,Z331⟩,⟨(R u93 Z1293 93),Z5230,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z1945,(R Z7095 u24 24),Z1945,Z1945⟩,(R Z2731 u125 125)⟩,⟨⟨Z522,Z4451,Z522,Z522⟩,⟨(R u60 Z1417 60),Z5546,(R u60 Z1417 60),(R u60 Z1417 60)⟩,⟨(R u109 Z2122 109),(R (R Z7417 u16 16) u80 80),(R u109 Z2122 109),(R u109 Z2122 109)⟩,(R (R u60 Z3073 60) u64 64)⟩,⟨⟨(R Z721 u80 80),Z4829,(R Z721 u80 80),(R Z721 u80 80)⟩,⟨(R u29 Z1567 29),(R (R Z6342 u16 16) u80 80),(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨Z2275,(R (R (R Z7485 u16 16) u64 64) u80 80),Z2275,Z2275⟩,Z3505⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z3536,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R Z747 u16 16),Z4840,(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R u93 Z1590 93),(R Z6402 u24 24),(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨Z2286,Z7490,Z2286,Z2286⟩⟩,⟨⟨Z152,Z3771,Z152,Z152⟩,⟨(R u86 Z1124 86),(R (R Z5057 u14 14) u84 84),(R u86 Z1124 86),(R u86 Z1124 86)⟩,⟨Z1820,(R Z6820 u24 24),Z1820,Z1820⟩,⟨(R u113 Z2518 113),Z7697,(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨Z347,(R Z4124 u14 14),Z347,Z347⟩,⟨Z1327,Z5242,Z1327,Z1327⟩,⟨Z1954,Z7138,Z1954,Z1954⟩,(R u56 Z2746 56)⟩,⟨⟨Z539,Z4513,Z539,Z539⟩,⟨(R u60 Z1422 60),Z5588,(R u60 Z1422 60),(R u60 Z1422 60)⟩,⟨(R u106 Z2171 106),(R (R (R Z7423 u16 16) u24 24) u80 80),(R u106 Z2171 106),(R u106 Z2171 106)⟩,(R u62 Z3175 62)⟩⟩,⟨⟨⟨Z35,Z3617,Z35,Z35⟩,⟨Z883,(R Z4909 u14 14),Z883,Z883⟩,⟨Z1643,Z6630,Z1643,Z1643⟩,⟨(R (R (R u109 Z2328 109) u111 111) u125 125),(R Z7567 u24 24),(R (R (R u109 Z2328 109) u111 111) u125 125),(R (R (R u109 Z2328 109) u111 111) u125 125)⟩⟩,⟨⟨(R Z188 u84 84),Z3861,(R Z188 u84 84),(R Z188 u84 84)⟩,⟨(R u86 Z1143 86),(R (R Z5083 u14 14) u84 84),(R u86 Z1143 86),(R u86 Z1143 86)⟩,⟨Z1836,Z6841,Z1836,Z1836⟩,⟨(R u113 Z2554 113),Z7741,(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨Z382,(R Z4149 u14 14),Z382,Z382⟩,⟨Z1352,(R Z5327 u84 84),Z1352,Z1352⟩,⟨Z1975,(R Z7247 u64 64),Z1975,Z1975⟩,(R (R u56 (R Z2862 u24 24) 56) u64 64)⟩,⟨⟨Z559,Z4734,Z559,Z559⟩,⟨(R Z1460 u84 84),Z5666,(R Z1460 u84 84),(R Z1460 u84 84)⟩,⟨(R u106 Z2187 106),(R (R Z7439 u16 16) u80 80),(R u106 Z2187 106),(R u106 Z2187 106)⟩,Z3317⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3660,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z962,(R Z4939 u84 84),Z962,Z962⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z6778 u64 64),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u45 (R u39 Z2397 39) 45),(R Z7622 u64 64),(R u45 (R u39 Z2397 39) 45),(R u45 (R u39 Z2397 39) 45)⟩⟩,⟨⟨(R (R Z272 u14 14) u22 22),(R Z3979 u14 14),(R (R Z272 u14 14) u22 22),(R (R Z272 u14 14) u22 22)⟩,⟨Z1179,(R Z5129 u14 14),Z1179,Z1179⟩,⟨Z1857,(R Z6873 u64 64),Z1857,Z1857⟩,⟨(R u113 Z2604 113),(R Z7786 u64 64),(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨(R u65 Z434 65),(R Z4191 u84 84),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1384,(R Z5363 u84 84),Z1384,Z1384⟩,⟨(R u39 Z2035 39),Z7343,(R u39 Z2035 39),(R u39 Z2035 39)⟩,(R u62 (R u60 Z2957 60) 62)⟩,⟨⟨Z585,(R Z4758 u14 14),Z585,Z585⟩,⟨(R u93 Z1484 93),(R Z5982 u24 24),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨Z2223,(R (R Z7456 u16 16) u80 80),Z2223,Z2223⟩,Z3375⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3726,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1004,Z4982,Z1004,Z1004⟩,⟨(R u106 Z1758 106),(R Z6794 u24 24),(R u106 Z1758 106),(R u106 Z1758 106)⟩,⟨(R (R Z2485 u80 80) u111 111),(R Z7664 u24 24),(R (R Z2485 u80 80) u111 111),(R (R Z2485 u80 80) u111 111)⟩⟩,⟨⟨(R u86 Z293 86),Z4031,(R u86 Z293 86),(R u86 Z293 86)⟩,⟨(R u86 Z1229 86),(R Z5197 u84 84),(R u86 Z1229 86),(R u86 Z1229 86)⟩,⟨(R u45 (R u39 Z1885 39) 45),(R (R (R Z7070 u16 16) u24 24) u80 80),(R u45 (R u39 Z1885 39) 45),(R u45 (R u39 Z1885 39) 45)⟩,(R (R Z2677 u84 84) u120 120)⟩,⟨⟨Z499,(R Z4296 u84 84),Z499,Z499⟩,⟨Z1406,Z5521,Z1406,Z1406⟩,⟨(R (R Z2077 u103 103) u120 120),(R (R Z7405 u16 16) u80 80),(R (R Z2077 u103 103) u120 120),(R (R Z2077 u103 103) u120 120)⟩,(R Z3049 u124 124)⟩,⟨⟨Z615,(R Z4790 u84 84),Z615,Z615⟩,⟨(R u93 (R u86 Z1528 86) 93),(R (R Z6309 u16 16) u80 80),(R u93 (R u86 Z1528 86) 93),(R u93 (R u86 Z1528 86) 93)⟩,⟨Z2251,(R (R Z7472 u16 16) u80 80),Z2251,Z2251⟩,Z3464⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3563,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R Z771 u80 80),Z4853,(R Z771 u80 80),(R Z771 u80 80)⟩,⟨(R u127 (R u93 Z1594 93) 127),(R Z6470 u24 24),(R u127 (R u93 Z1594 93) 127),(R u127 (R u93 Z1594 93) 127)⟩,⟨(R u45 Z2299 45),(R Z7500 u64 64),(R u45 Z2299 45),(R u45 Z2299 45)⟩⟩,⟨⟨Z161,Z3826,Z161,Z161⟩,⟨(R u86 Z1131 86),(R Z5062 u14 14),(R u86 Z1131 86),(R u86 Z1131 86)⟩,⟨Z1824,(R Z6825 u24 24),Z1824,Z1824⟩,⟨(R u49 Z2525 49),Z7706,(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨(R Z351 u103 103),(R Z4134 u14 14),(R Z351 u103 103),(R Z351 u103 103)⟩,⟨Z1333,Z5252,Z1333,Z1333⟩,⟨Z1961,(R (R Z7173 u16 16) u80 80),Z1961,Z1961⟩,(R (R Z2781 u120 120) u126 126)⟩,⟨⟨Z544,Z4531,Z544,Z544⟩,⟨(R u60 Z1426 60),Z5602,(R u60 Z1426 60),(R u60 Z1426 60)⟩,⟨(R u106 Z2175 106),(R (R (R Z7427 u16 16) u24 24) u80 80),(R u106 Z2175 106),(R u106 Z2175 106)⟩,(R (R u62 (R Z3182 u61 61) 62) u64 64)⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3632,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R Z908 u22 22),(R Z4915 u14 14),(R Z908 u22 22),(R Z908 u22 22)⟩,⟨(R Z1653 u80 80),(R (R Z6733 u16 16) u80 80),(R Z1653 u80 80),(R Z1653 u80 80)⟩,⟨(R u62 (R u45 Z2337 45) 62),(R Z7573 u24 24),(R u62 (R u45 Z2337 45) 62),(R u62 (R u45 Z2337 45) 62)⟩⟩,⟨⟨(R Z192 u84 84),Z3866,(R Z192 u84 84),(R Z192 u84 84)⟩,⟨(R u86 Z1147 86),(R Z5105 u14 14),(R u86 Z1147 86),(R u86 Z1147 86)⟩,⟨Z1845,Z6848,Z1845,Z1845⟩,⟨(R u113 Z2558 113),(R Z7753 u64 64),(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨Z389,(R Z4154 u14 14),Z389,Z389⟩,⟨Z1356,(R Z5331 u84 84),Z1356,Z1356⟩,⟨(R u39 Z1987 39),(R (R Z7298 u16 16) u80 80),(R u39 Z1987 39),(R u39 Z1987 39)⟩,Z2893⟩,⟨⟨Z563,Z4739,Z563,Z563⟩,⟨(R (R Z1464 u84 84) u124 124),Z5708,(R (R Z1464 u84 84) u124 124),(R (R Z1464 u84 84) u124 124)⟩,⟨Z2198,(R (R (R Z7443 u16 16) u64 64) u80 80),Z2198,Z2198⟩,Z3331⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3677,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R Z983 u84 84),(R Z4943 u84 84),(R Z983 u84 84),(R Z983 u84 84)⟩,⟨(R Z1733 u42 42),(R (R Z6782 u16 16) u80 80),(R Z1733 u42 42),(R Z1733 u42 42)⟩,⟨(R Z2457 u16 16),(R Z7640 u24 24),(R Z2457 u16 16),(R Z2457 u16 16)⟩⟩,⟨⟨(R u86 Z281 86),Z3984,(R u86 Z281 86),(R u86 Z281 86)⟩,⟨Z1183,(R Z5139 u14 14),Z1183,Z1183⟩,⟨Z1861,(R (R Z6937 u16 16) u80 80),Z1861,Z1861⟩,⟨(R u113 Z2614 113),Z7819,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨Z455,Z4203,Z455,Z455⟩,⟨Z1390,(R Z5373 u84 84),Z1390,Z1390⟩,⟨(R u56 (R u39 Z2040 39) 56),Z7351,(R u56 (R u39 Z2040 39) 56),(R u56 (R u39 Z2040 39) 56)⟩,(R (R Z2994 u124 124) u126 126)⟩,⟨⟨Z593,(R Z4768 u84 84),Z593,Z593⟩,⟨(R u93 Z1489 93),Z6002,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨Z2230,(R (R (R Z7460 u16 16) u64 64) u80 80),Z2230,Z2230⟩,Z3395⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3738,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R Z1015 u24 24),Z4992,(R Z1015 u24 24),(R Z1015 u24 24)⟩,⟨Z1789,Z6800,Z1789,Z1789⟩,⟨(R u113 Z2506 113),(R Z7669 u24 24),(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨Z308,Z4055,Z308,Z308⟩,⟨(R (R Z1252 u84 84) u120 120),(R Z5203 u84 84),(R (R Z1252 u84 84) u120 120),(R (R Z1252 u84 84) u120 120)⟩,⟨(R u109 Z1917 109),(R (R Z7074 u16 16) u80 80),(R u109 Z1917 109),(R u109 Z1917 109)⟩,(R u49 Z2682 49)⟩,⟨⟨(R u106 Z503 106),Z4386,(R u106 Z503 106),(R u106 Z503 106)⟩,⟨Z1410,Z5527,Z1410,Z1410⟩,⟨(R Z2082 u120 120),(R (R (R Z7410 u16 16) u64 64) u80 80),(R Z2082 u120 120),(R Z2082 u120 120)⟩,(R u60 Z3060 60)⟩,⟨⟨(R u109 (R u93 Z654 93) 109),Z4815,(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨(R u93 (R u86 Z1534 86) 93),(R (R Z6321 u16 16) u80 80),(R u93 (R u86 Z1534 86) 93),(R u93 (R u86 Z1534 86) 93)⟩,⟨(R u60 Z2261 60),(R (R Z7476 u16 16) u80 80),(R u60 Z2261 60),(R u60 Z2261 60)⟩,Z3489⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3575,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R Z776 u111 111),Z4863,(R Z776 u111 111),(R Z776 u111 111)⟩,⟨(R (R Z1628 u24 24) u64 64),Z6534,(R (R Z1628 u24 24) u64 64),(R (R Z1628 u24 24) u64 64)⟩,⟨(R u45 Z2306 45),(R Z7508 u24 24),(R u45 Z2306 45),(R u45 Z2306 45)⟩⟩,⟨⟨Z165,Z3830,Z165,Z165⟩,⟨(R u86 Z1135 86),(R Z5068 u14 14),(R u86 Z1135 86),(R u86 Z1135 86)⟩,⟨Z1828,Z6830,Z1828,Z1828⟩,⟨(R u49 Z2530 49),Z7719,(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨Z357,(R Z4139 u14 14),Z357,Z357⟩,⟨Z1341,Z5262,Z1341,Z1341⟩,⟨Z1967,(R (R Z7193 u16 16) u80 80),Z1967,Z1967⟩,(R u127 Z2828 127)⟩,⟨⟨Z548,Z4536,Z548,Z548⟩,⟨Z1430,Z5619,Z1430,Z1430⟩,⟨(R u106 Z2179 106),(R (R (R Z7431 u16 16) u24 24) u80 80),(R u106 Z2179 106),(R u106 Z2179 106)⟩,(R u127 Z3246 127)⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3639,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R Z933 u84 84),Z4924,(R Z933 u84 84),(R Z933 u84 84)⟩,⟨(R Z1657 u80 80),(R Z6763 u64 64),(R Z1657 u80 80),(R Z1657 u80 80)⟩,⟨(R u109 (R u106 Z2360 106) 109),Z7582,(R u109 (R u106 Z2360 106) 109),(R u109 (R u106 Z2360 106) 109)⟩⟩,⟨⟨(R u65 Z221 65),Z3875,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R Z1169 u24 24),(R Z5115 u14 14),(R Z1169 u24 24),(R Z1169 u24 24)⟩,⟨Z1849,Z6852,Z1849,Z1849⟩,⟨(R u49 Z2579 49),Z7771,(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨Z398,(R Z4166 u14 14),Z398,Z398⟩,⟨Z1360,(R Z5342 u84 84),Z1360,Z1360⟩,⟨(R u39 Z2000 39),(R (R Z7302 u16 16) u80 80),(R u39 Z2000 39),(R u39 Z2000 39)⟩,(R u113 Z2927 113)⟩,⟨⟨Z568,Z4745,Z568,Z568⟩,⟨(R u29 Z1470 29),Z5738,(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨Z2210,(R (R Z7447 u16 16) u80 80),Z2210,Z2210⟩,Z3341⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3684,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z988,Z4967,Z988,Z988⟩,⟨(R u106 Z1749 106),(R (R Z6786 u16 16) u80 80),(R u106 Z1749 106),(R u106 Z1749 106)⟩,⟨(R (R Z2461 u16 16) u64 64),(R (R Z7651 u24 24) u64 64),(R (R Z2461 u16 16) u64 64),(R (R Z2461 u16 16) u64 64)⟩⟩,⟨⟨(R u86 Z285 86),Z3998,(R u86 Z285 86),(R u86 Z285 86)⟩,⟨Z1192,(R Z5151 u14 14),Z1192,Z1192⟩,⟨Z1865,(R (R Z6942 u16 16) u80 80),Z1865,Z1865⟩,Z2628⟩,⟨⟨Z488,Z4219,Z488,Z488⟩,⟨Z1394,(R Z5385 u84 84),Z1394,Z1394⟩,⟨(R u56 Z2046 56),(R Z7376 u64 64),(R u56 Z2046 56),(R u56 Z2046 56)⟩,(R u60 Z3009 60)⟩,⟨⟨Z601,Z4774,Z601,Z601⟩,⟨(R u93 Z1494 93),(R Z6166 u64 64),(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R Z2237 u111 111),(R (R Z7464 u16 16) u80 80),(R Z2237 u111 111),(R Z2237 u111 111)⟩,Z3422⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3758,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R Z1065 u22 22),Z5003,(R Z1065 u22 22),(R Z1065 u22 22)⟩,⟨Z1811,Z6807,Z1811,Z1811⟩,⟨(R u113 Z2510 113),(R Z7678 u24 24),(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨Z321,Z4079,Z321,Z321⟩,⟨(R u93 Z1286 93),Z5225,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z1937,(R (R Z7078 u16 16) u80 80),Z1937,Z1937⟩,(R u113 Z2719 113)⟩,⟨⟨Z512,Z4427,Z512,Z512⟩,⟨Z1414,Z5537,Z1414,Z1414⟩,⟨(R u109 (R u106 Z2115 106) 109),(R (R Z7414 u16 16) u80 80),(R u109 (R u106 Z2115 106) 109),(R u109 (R u106 Z2115 106) 109)⟩,(R u60 Z3067 60)⟩,⟨⟨(R Z718 u80 80),Z4826,(R Z718 u80 80),(R Z718 u80 80)⟩,⟨(R u29 Z1556 29),(R (R Z6330 u16 16) u80 80),(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u106 Z2270 106),(R (R Z7481 u16 16) u80 80),(R u106 Z2270 106),(R u106 Z2270 106)⟩,Z3496⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3613,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u113 (R u65 Z866 65) 113),(R Z4904 u14 14),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R (R (R Z1632 u16 16) u24 24) u64 64),Z6574,(R (R (R Z1632 u16 16) u24 24) u64 64),(R (R (R Z1632 u16 16) u24 24) u64 64)⟩,⟨(R u109 Z2317 109),Z7533,(R u109 Z2317 109),(R u109 Z2317 109)⟩⟩,⟨⟨Z176,Z3855,Z176,Z176⟩,⟨(R u86 Z1139 86),(R (R Z5077 u14 14) u84 84),(R u86 Z1139 86),(R u86 Z1139 86)⟩,⟨Z1832,Z6837,Z1832,Z1832⟩,⟨(R u113 Z2550 113),Z7734,(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨(R (R Z377 u16 16) u24 24),(R Z4145 u14 14),(R (R Z377 u16 16) u24 24),(R (R Z377 u16 16) u24 24)⟩,⟨Z1345,Z5272,Z1345,Z1345⟩,⟨Z1971,(R (R Z7197 u16 16) u80 80),Z1971,Z1971⟩,(R u56 Z2843 56)⟩,⟨⟨Z555,Z4599,Z555,Z555⟩,⟨Z1440,Z5654,Z1440,Z1440⟩,⟨(R u106 Z2183 106),(R (R Z7435 u16 16) u80 80),(R u106 Z2183 106),(R u106 Z2183 106)⟩,(R u127 (R (R Z3261 u111 111) u125 125) 127)⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3647,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z943,Z4928,Z943,Z943⟩,⟨(R u49 (R u1 Z1675 1) 49),Z6769,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u45 (R u39 Z2384 39) 45),(R Z7611 u64 64),(R u45 (R u39 Z2384 39) 45),(R u45 (R u39 Z2384 39) 45)⟩⟩,⟨⟨(R u65 Z239 65),Z3879,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R Z1173 u24 24),(R Z5121 u14 14),(R Z1173 u24 24),(R Z1173 u24 24)⟩,⟨Z1853,(R Z6868 u64 64),Z1853,Z1853⟩,⟨(R u49 Z2590 49),Z7777,(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨(R Z404 u80 80),(R Z4170 u14 14),(R Z404 u80 80),(R Z404 u80 80)⟩,⟨Z1380,(R Z5353 u84 84),Z1380,Z1380⟩,⟨Z2030,Z7307,Z2030,Z2030⟩,(R u113 Z2939 113)⟩,⟨⟨Z575,(R Z4754 u14 14),Z575,Z575⟩,⟨(R u29 Z1475 29),Z5802,(R u29 Z1475 29),(R u29 Z1475 29)⟩,⟨Z2214,(R (R (R Z7452 u16 16) u64 64) u80 80),Z2214,Z2214⟩,Z3357⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3719,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z997,Z4973,Z997,Z997⟩,⟨(R u106 Z1753 106),(R (R Z6790 u16 16) u80 80),(R u106 Z1753 106),(R u106 Z1753 106)⟩,⟨Z2478,(R Z7660 u24 24),Z2478,Z2478⟩⟩,⟨⟨(R u86 Z289 86),Z4008,(R u86 Z289 86),(R u86 Z289 86)⟩,⟨Z1197,(R Z5178 u14 14),Z1197,Z1197⟩,⟨Z1869,(R (R Z7038 u16 16) u80 80),Z1869,Z1869⟩,(R u56 Z2647 56)⟩,⟨⟨(R u106 Z495 106),(R Z4258 u84 84),(R u106 Z495 106),(R u106 Z495 106)⟩,⟨Z1401,Z5511,Z1401,Z1401⟩,⟨Z2067,(R (R Z7401 u16 16) u80 80),Z2067,Z2067⟩,(R u127 Z3042 127)⟩,⟨⟨Z611,(R Z4785 u84 84),Z611,Z611⟩,⟨(R u29 Z1501 29),(R (R Z6294 u16 16) u80 80),(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨Z2242,(R (R Z7468 u16 16) u80 80),Z2242,Z2242⟩,Z3434⟩⟩,⟨⟨⟨Z141,Z3762,Z141,Z141⟩,⟨(R u93 Z1082 93),Z5016,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1815,Z6816,Z1815,Z1815⟩,⟨(R u113 Z2514 113),Z7688,(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨Z332,Z4100,Z332,Z332⟩,⟨Z1304,Z5236,Z1304,Z1304⟩,⟨Z1946,(R Z7112 u24 24),Z1946,Z1946⟩,Z2734⟩,⟨⟨Z524,Z4470,Z524,Z524⟩,⟨Z1418,Z5553,Z1418,Z1418⟩,⟨(R u106 Z2164 106),(R (R Z7418 u16 16) u80 80),(R u106 Z2164 106),(R u106 Z2164 106)⟩,(R (R u60 Z3074 60) u64 64)⟩,⟨⟨Z722,Z4832,Z722,Z722⟩,⟨(R u93 Z1580 93),(R (R (R Z6346 u16 16) u64 64) u80 80),(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨Z2277,(R (R Z7486 u16 16) u80 80),Z2277,Z2277⟩,Z3506⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3540,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R Z748 u16 16),Z4843,(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R u93 Z1591 93),Z6406,(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R Z2293 u124 124),Z7492,(R Z2293 u124 124),(R Z2293 u124 124)⟩⟩,⟨⟨Z158,Z3773,Z158,Z158⟩,⟨(R u86 Z1125 86),(R Z5059 u14 14),(R u86 Z1125 86),(R u86 Z1125 86)⟩,⟨Z1821,(R Z6821 u24 24),Z1821,Z1821⟩,⟨(R u113 Z2519 113),Z7698,(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨(R Z348 u103 103),(R (R Z4126 u14 14) u84 84),(R Z348 u103 103),(R Z348 u103 103)⟩,⟨Z1328,Z5247,Z1328,Z1328⟩,⟨Z1956,(R Z7151 u64 64),Z1956,Z1956⟩,(R u62 (R u56 Z2748 56) 62)⟩,⟨⟨Z541,Z4515,Z541,Z541⟩,⟨(R u60 Z1423 60),Z5589,(R u60 Z1423 60),(R u60 Z1423 60)⟩,⟨(R u106 Z2172 106),(R (R (R Z7424 u16 16) u24 24) u80 80),(R u106 Z2172 106),(R u106 Z2172 106)⟩,(R (R u62 (R Z3179 u61 61) 62) u64 64)⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3618,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R Z904 u22 22),(R Z4910 u14 14),(R Z904 u22 22),(R Z904 u22 22)⟩,⟨Z1645,Z6662,Z1645,Z1645⟩,⟨Z2329,(R Z7570 u24 24),Z2329,Z2329⟩⟩,⟨⟨Z189,Z3862,Z189,Z189⟩,⟨(R u86 Z1144 86),(R Z5102 u14 14),(R u86 Z1144 86),(R u86 Z1144 86)⟩,⟨Z1837,Z6842,Z1837,Z1837⟩,⟨(R u113 Z2555 113),Z7742,(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨Z383,(R Z4150 u14 14),Z383,Z383⟩,⟨Z1353,(R Z5328 u84 84),Z1353,Z1353⟩,⟨Z1976,(R (R Z7294 u16 16) u80 80),Z1976,Z1976⟩,(R (R u56 (R Z2864 u24 24) 56) u64 64)⟩,⟨⟨Z560,(R Z4735 u84 84),Z560,Z560⟩,⟨(R (R Z1461 u84 84) u124 124),Z5667,(R (R Z1461 u84 84) u124 124),(R (R Z1461 u84 84) u124 124)⟩,⟨(R u106 Z2188 106),(R (R Z7440 u16 16) u80 80),(R u106 Z2188 106),(R u106 Z2188 106)⟩,Z3318⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3671,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z979,(R Z4940 u84 84),Z979,Z979⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R Z6779 u16 16) u80 80),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨Z2435,(R Z7635 u24 24),Z2435,Z2435⟩⟩,⟨⟨Z275,(R Z3980 u14 14),Z275,Z275⟩,⟨Z1180,(R Z5132 u14 14),Z1180,Z1180⟩,⟨Z1858,(R (R Z6886 u16 16) u80 80),Z1858,Z1858⟩,⟨(R u113 Z2605 113),Z7797,(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨(R u65 Z440 65),Z4198,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1385,(R Z5364 u84 84),Z1385,Z1385⟩,⟨(R u56 (R u39 Z2036 39) 56),Z7344,(R u56 (R u39 Z2036 39) 56),(R u56 (R u39 Z2036 39) 56)⟩,(R u62 (R u60 Z2959 60) 62)⟩,⟨⟨(R Z588 u16 16),(R Z4759 u14 14),(R Z588 u16 16),(R Z588 u16 16)⟩,⟨(R u93 Z1485 93),Z5986,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨Z2224,(R (R Z7457 u16 16) u80 80),Z2224,Z2224⟩,Z3382⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3729,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1005,Z4985,Z1005,Z1005⟩,⟨Z1761,Z6795,Z1761,Z1761⟩,⟨(R (R Z2486 u80 80) u111 111),(R Z7665 u24 24),(R (R Z2486 u80 80) u111 111),(R (R Z2486 u80 80) u111 111)⟩⟩,⟨⟨Z295,(R Z4050 u14 14),Z295,Z295⟩,⟨(R u86 Z1230 86),(R Z5198 u84 84),(R u86 Z1230 86),(R u86 Z1230 86)⟩,⟨(R u45 (R u39 Z1886 39) 45),(R (R Z7071 u16 16) u80 80),(R u45 (R u39 Z1886 39) 45),(R u45 (R u39 Z1886 39) 45)⟩,(R (R Z2678 u84 84) u124 124)⟩,⟨⟨(R u106 Z500 106),Z4377,(R u106 Z500 106),(R u106 Z500 106)⟩,⟨Z1407,Z5522,Z1407,Z1407⟩,⟨(R (R Z2079 u103 103) u120 120),(R (R Z7406 u16 16) u80 80),(R (R Z2079 u103 103) u120 120),(R (R Z2079 u103 103) u120 120)⟩,(R u60 Z3054 60)⟩,⟨⟨(R Z616 u80 80),(R Z4793 u84 84),(R Z616 u80 80),(R Z616 u80 80)⟩,⟨(R u93 Z1529 93),(R (R Z6310 u16 16) u80 80),(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R u60 Z2252 60),(R (R (R Z7473 u16 16) u64 64) u80 80),(R u60 Z2252 60),(R u60 Z2252 60)⟩,Z3465⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3564,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R (R Z772 u80 80) u111 111),Z4854,(R (R Z772 u80 80) u111 111),(R (R Z772 u80 80) u111 111)⟩,⟨(R u127 (R u93 Z1595 93) 127),(R (R Z6490 u24 24) u64 64),(R u127 (R u93 Z1595 93) 127),(R u127 (R u93 Z1595 93) 127)⟩,⟨(R u45 Z2301 45),(R Z7501 u24 24),(R u45 Z2301 45),(R u45 Z2301 45)⟩⟩,⟨⟨Z162,Z3827,Z162,Z162⟩,⟨(R u86 Z1132 86),(R Z5063 u14 14),(R u86 Z1132 86),(R u86 Z1132 86)⟩,⟨Z1825,(R Z6826 u24 24),Z1825,Z1825⟩,⟨(R u49 Z2526 49),(R Z7711 u64 64),(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨(R Z352 u103 103),(R Z4135 u14 14),(R Z352 u103 103),(R Z352 u103 103)⟩,⟨Z1335,Z5253,Z1335,Z1335⟩,⟨Z1962,Z7180,Z1962,Z1962⟩,Z2787⟩,⟨⟨Z545,Z4533,Z545,Z545⟩,⟨Z1427,Z5603,Z1427,Z1427⟩,⟨(R u106 Z2176 106),(R (R (R Z7428 u16 16) u24 24) u80 80),(R u106 Z2176 106),(R u106 Z2176 106)⟩,(R u62 (R Z3183 u61 61) 62)⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3633,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u86 Z926 86),(R Z4916 u14 14),(R u86 Z926 86),(R u86 Z926 86)⟩,⟨Z1654,(R Z6736 u24 24),Z1654,Z1654⟩,⟨(R u109 (R u106 Z2356 106) 109),(R Z7575 u24 24),(R u109 (R u106 Z2356 106) 109),(R u109 (R u106 Z2356 106) 109)⟩⟩,⟨⟨(R Z193 u84 84),Z3868,(R Z193 u84 84),(R Z193 u84 84)⟩,⟨Z1148,(R Z5106 u14 14),Z1148,Z1148⟩,⟨Z1846,Z6849,Z1846,Z1846⟩,⟨Z2574,(R Z7758 u64 64),Z2574,Z2574⟩⟩,⟨⟨Z391,(R Z4155 u14 14),Z391,Z391⟩,⟨Z1357,(R Z5335 u84 84),Z1357,Z1357⟩,⟨(R u39 Z1996 39),(R (R Z7299 u16 16) u80 80),(R u39 Z1996 39),(R u39 Z1996 39)⟩,(R u49 Z2895 49)⟩,⟨⟨Z564,Z4740,Z564,Z564⟩,⟨(R (R Z1465 u84 84) u124 124),Z5712,(R (R Z1465 u84 84) u124 124),(R (R Z1465 u84 84) u124 124)⟩,⟨Z2199,(R (R Z7444 u16 16) u80 80),Z2199,Z2199⟩,Z3333⟩⟩,⟨⟨⟨Z87,Z3680,Z87,Z87⟩,⟨(R Z984 u84 84),(R Z4946 u84 84),(R Z984 u84 84),(R Z984 u84 84)⟩,⟨Z1735,(R (R Z6783 u16 16) u80 80),Z1735,Z1735⟩,⟨(R (R Z2458 u16 16) u64 64),(R (R Z7642 u24 24) u64 64),(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩⟩,⟨⟨Z282,(R Z3986 u84 84),Z282,Z282⟩,⟨Z1184,(R Z5142 u14 14),Z1184,Z1184⟩,⟨Z1862,(R (R Z6938 u16 16) u80 80),Z1862,Z1862⟩,⟨(R u113 Z2615 113),(R Z7822 u64 64),(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨Z459,Z4210,Z459,Z459⟩,⟨Z1391,(R Z5376 u84 84),Z1391,Z1391⟩,⟨(R u56 Z2042 56),(R Z7352 u64 64),(R u56 Z2042 56),(R u56 Z2042 56)⟩,Z2999⟩,⟨⟨Z594,Z4771,Z594,Z594⟩,⟨(R u93 Z1490 93),Z6006,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨Z2231,(R (R Z7461 u16 16) u80 80),Z2231,Z2231⟩,Z3399⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3739,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1042,Z4993,Z1042,Z1042⟩,⟨Z1799,Z6804,Z1799,Z1799⟩,⟨(R u113 Z2507 113),(R Z7673 u24 24),(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨(R u39 Z309 39),Z4056,(R u39 Z309 39),(R u39 Z309 39)⟩,⟨Z1254,Z5222,Z1254,Z1254⟩,⟨(R Z1920 u103 103),(R (R Z7075 u16 16) u80 80),(R Z1920 u103 103),(R Z1920 u103 103)⟩,(R u113 Z2708 113)⟩,⟨⟨(R u106 Z504 106),Z4402,(R u106 Z504 106),(R u106 Z504 106)⟩,⟨Z1411,Z5532,Z1411,Z1411⟩,⟨Z2083,(R (R (R Z7411 u16 16) u24 24) u80 80),Z2083,Z2083⟩,(R u60 Z3061 60)⟩,⟨⟨(R u109 (R u93 Z660 93) 109),Z4816,(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨Z1553,(R (R Z6322 u16 16) u80 80),Z1553,Z1553⟩,⟨(R u60 Z2262 60),(R (R Z7477 u16 16) u80 80),(R u60 Z2262 60),(R u60 Z2262 60)⟩,Z3491⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3577,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z830,Z4870,Z830,Z830⟩,⟨(R (R Z1629 u16 16) u64 64),Z6538,(R (R Z1629 u16 16) u64 64),(R (R Z1629 u16 16) u64 64)⟩,⟨(R (R u45 Z2312 45) u61 61),(R Z7509 u24 24),(R (R u45 Z2312 45) u61 61),(R (R u45 Z2312 45) u61 61)⟩⟩,⟨⟨Z166,Z3831,Z166,Z166⟩,⟨(R u86 Z1136 86),(R (R Z5074 u14 14) u84 84),(R u86 Z1136 86),(R u86 Z1136 86)⟩,⟨Z1829,Z6831,Z1829,Z1829⟩,⟨(R u49 Z2531 49),(R Z7722 u64 64),(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨Z360,(R Z4142 u14 14),Z360,Z360⟩,⟨Z1342,Z5263,Z1342,Z1342⟩,⟨Z1968,(R (R Z7194 u16 16) u80 80),Z1968,Z1968⟩,(R u127 Z2831 127)⟩,⟨⟨Z550,Z4555,Z550,Z550⟩,⟨(R u60 Z1431 60),Z5620,(R u60 Z1431 60),(R u60 Z1431 60)⟩,⟨(R u106 Z2180 106),(R (R (R Z7432 u16 16) u24 24) u80 80),(R u106 Z2180 106),(R u106 Z2180 106)⟩,(R u127 (R (R Z3258 u111 111) u125 125) 127)⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3641,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z936,Z4925,Z936,Z936⟩,⟨(R Z1658 u80 80),(R (R Z6764 u16 16) u80 80),(R Z1658 u80 80),(R Z1658 u80 80)⟩,⟨(R u109 (R u106 Z2362 106) 109),Z7586,(R u109 (R u106 Z2362 106) 109),(R u109 (R u106 Z2362 106) 109)⟩⟩,⟨⟨(R u65 Z227 65),Z3876,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R Z1170 u24 24),(R Z5116 u14 14),(R Z1170 u24 24),(R Z1170 u24 24)⟩,⟨Z1850,Z6856,Z1850,Z1850⟩,⟨(R u49 Z2587 49),Z7772,(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨(R Z400 u80 80),(R Z4167 u14 14),(R Z400 u80 80),(R Z400 u80 80)⟩,⟨Z1368,(R Z5346 u84 84),Z1368,Z1368⟩,⟨(R u39 Z2001 39),(R (R Z7303 u16 16) u80 80),(R u39 Z2001 39),(R u39 Z2001 39)⟩,(R u113 Z2928 113)⟩,⟨⟨Z569,Z4746,Z569,Z569⟩,⟨(R u29 Z1471 29),Z5755,(R u29 Z1471 29),(R u29 Z1471 29)⟩,⟨Z2211,(R (R Z7448 u16 16) u80 80),Z2211,Z2211⟩,Z3351⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3688,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z991,Z4968,Z991,Z991⟩,⟨Z1750,(R (R Z6787 u16 16) u80 80),Z1750,Z1750⟩,⟨Z2472,(R Z7653 u24 24),Z2472,Z2472⟩⟩,⟨⟨Z286,Z4002,Z286,Z286⟩,⟨Z1193,(R Z5152 u14 14),Z1193,Z1193⟩,⟨Z1866,(R (R Z6944 u16 16) u80 80),Z1866,Z1866⟩,(R u60 (R u56 Z2633 56) 60)⟩,⟨⟨(R u106 Z489 106),Z4231,(R u106 Z489 106),(R u106 Z489 106)⟩,⟨Z1395,(R Z5403 u84 84),Z1395,Z1395⟩,⟨(R u56 Z2047 56),(R (R Z7398 u16 16) u80 80),(R u56 Z2047 56),(R u56 Z2047 56)⟩,(R Z3025 u63 63)⟩,⟨⟨Z605,Z4775,Z605,Z605⟩,⟨(R u93 Z1496 93),(R (R Z6173 u16 16) u80 80),(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R Z2238 u111 111),(R (R Z7465 u16 16) u80 80),(R Z2238 u111 111),(R Z2238 u111 111)⟩,Z3424⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3759,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u93 (R u86 Z1070 86) 93),Z5006,(R u93 (R u86 Z1070 86) 93),(R u93 (R u86 Z1070 86) 93)⟩,⟨(R Z1812 u103 103),Z6809,(R Z1812 u103 103),(R Z1812 u103 103)⟩,⟨(R u113 Z2511 113),(R (R Z7681 u24 24) u64 64),(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨Z328,Z4083,Z328,Z328⟩,⟨(R u93 Z1287 93),Z5226,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z1940,(R (R Z7080 u16 16) u80 80),Z1940,Z1940⟩,(R u113 Z2720 113)⟩,⟨⟨Z518,Z4435,Z518,Z518⟩,⟨Z1415,Z5542,Z1415,Z1415⟩,⟨(R u109 (R u106 Z2116 106) 109),(R (R Z7415 u16 16) u80 80),(R u109 (R u106 Z2116 106) 109),(R u109 (R u106 Z2116 106) 109)⟩,(R u60 Z3068 60)⟩,⟨⟨(R Z719 u80 80),Z4827,(R Z719 u80 80),(R Z719 u80 80)⟩,⟨(R u29 Z1564 29),(R (R Z6334 u16 16) u80 80),(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u106 Z2272 106),(R (R (R Z7482 u16 16) u64 64) u80 80),(R u106 Z2272 106),(R u106 Z2272 106)⟩,Z3498⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3614,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u113 (R u65 Z872 65) 113),(R (R Z4905 u14 14) u84 84),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1637,Z6578,Z1637,Z1637⟩,⟨(R u109 Z2322 109),Z7546,(R u109 Z2322 109),(R u109 Z2322 109)⟩⟩,⟨⟨Z178,Z3858,Z178,Z178⟩,⟨(R u86 Z1140 86),(R (R Z5078 u14 14) u84 84),(R u86 Z1140 86),(R u86 Z1140 86)⟩,⟨Z1833,(R Z6838 u64 64),Z1833,Z1833⟩,⟨(R u113 Z2551 113),Z7735,(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨(R (R Z378 u16 16) u24 24),(R Z4146 u14 14),(R (R Z378 u16 16) u24 24),(R (R Z378 u16 16) u24 24)⟩,⟨Z1347,Z5279,Z1347,Z1347⟩,⟨Z1972,(R (R Z7200 u16 16) u80 80),Z1972,Z1972⟩,(R u56 Z2846 56)⟩,⟨⟨Z556,Z4603,Z556,Z556⟩,⟨Z1442,Z5657,Z1442,Z1442⟩,⟨(R u106 Z2184 106),(R (R Z7436 u16 16) u80 80),(R u106 Z2184 106),(R u106 Z2184 106)⟩,(R u127 (R (R Z3263 u111 111) u125 125) 127)⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3649,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z957,Z4931,Z957,Z957⟩,⟨(R u49 (R u1 Z1678 1) 49),Z6771,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u45 Z2386 45),Z7612,(R u45 Z2386 45),(R u45 Z2386 45)⟩⟩,⟨⟨Z244,Z3881,Z244,Z244⟩,⟨Z1175,(R Z5122 u14 14),Z1175,Z1175⟩,⟨Z1854,Z6869,Z1854,Z1854⟩,⟨(R u49 Z2591 49),Z7780,(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨(R Z405 u80 80),(R Z4171 u14 14),(R Z405 u80 80),(R Z405 u80 80)⟩,⟨Z1381,(R Z5354 u84 84),Z1381,Z1381⟩,⟨(R u39 Z2032 39),Z7314,(R u39 Z2032 39),(R u39 Z2032 39)⟩,(R Z2942 u125 125)⟩,⟨⟨Z579,(R Z4755 u14 14),Z579,Z579⟩,⟨(R u29 Z1477 29),(R (R Z5970 u16 16) u80 80),(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨Z2217,(R (R Z7453 u16 16) u80 80),Z2217,Z2217⟩,Z3359⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3721,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z998,Z4974,Z998,Z998⟩,⟨Z1754,(R (R Z6791 u16 16) u80 80),Z1754,Z1754⟩,⟨(R Z2482 u111 111),(R Z7661 u24 24),(R Z2482 u111 111),(R Z2482 u111 111)⟩⟩,⟨⟨(R u86 Z290 86),Z4014,(R u86 Z290 86),(R u86 Z290 86)⟩,⟨Z1198,(R Z5194 u84 84),Z1198,Z1198⟩,⟨Z1870,(R (R Z7053 u16 16) u80 80),Z1870,Z1870⟩,(R u60 Z2648 60)⟩,⟨⟨Z496,(R Z4270 u84 84),Z496,Z496⟩,⟨Z1402,Z5512,Z1402,Z1402⟩,⟨Z2069,(R (R Z7402 u16 16) u80 80),Z2069,Z2069⟩,(R u127 Z3043 127)⟩,⟨⟨(R Z612 u80 80),(R Z4787 u84 84),(R Z612 u80 80),(R Z612 u80 80)⟩,⟨(R u62 (R u29 Z1504 29) 62),(R (R Z6298 u16 16) u80 80),(R u62 (R u29 Z1504 29) 62),(R u62 (R u29 Z1504 29) 62)⟩,⟨(R u60 Z2248 60),(R (R Z7469 u16 16) u80 80),(R u60 Z2248 60),(R u60 Z2248 60)⟩,Z3460⟩⟩,⟨⟨⟨Z146,Z3763,Z146,Z146⟩,⟨(R u93 Z1083 93),Z5023,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨(R Z1817 u103 103),(R Z6817 u64 64),(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u113 Z2515 113),Z7689,(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨Z334,Z4103,Z334,Z334⟩,⟨Z1307,Z5237,Z1307,Z1307⟩,⟨Z1948,(R (R Z7117 u24 24) u64 64),Z1948,Z1948⟩,(R u62 (R u56 Z2736 56) 62)⟩,⟨⟨Z531,Z4478,Z531,Z531⟩,⟨Z1419,Z5554,Z1419,Z1419⟩,⟨(R u106 Z2165 106),(R (R Z7419 u16 16) u80 80),(R u106 Z2165 106),(R u106 Z2165 106)⟩,(R (R u60 Z3075 60) u64 64)⟩,⟨⟨Z724,Z4833,Z724,Z724⟩,⟨(R u93 Z1581 93),Z6350,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u106 Z2279 106),(R (R (R Z7487 u16 16) u64 64) u80 80),(R u106 Z2279 106),(R u106 Z2279 106)⟩,Z3510⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p33983 ok33983)
