import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1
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
private def s25815 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 900803493190197272) (lf 57349) (lf 57349)) (node (lf 10478164998020038606860) (lf 7527082315773431414812) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 128107668971721) (lf 140749300678670) (lf 128107668971721) (lf 128107668971721)) (lf 7047028777)) (node (node (lf 40133852274697) (lf 1008913530995081268) (lf 40133852274697) (lf 40133852274697)) (node (lf 1400971) (lf 810743593928343592) (lf 1400971) (lf 1400971)) (node (lf 53331750412305) (lf 134152767569976) (lf 53331750412305) (lf 53331750412305)) (lf 7986913385)) (node (node (lf 87420906365063) (lf 711647911599128592) (lf 87420906365063) (lf 87420906365063)) (node (lf 134702591025301) (lf 963869282075787316) (lf 134702591025301) (lf 134702591025301)) (node (lf 778333) (lf 9003056034351061729318) (lf 778333) (lf 778333)) (lf 3195173)) (node (node (lf 1237015) (lf 900803493189976088) (lf 1237015) (lf 1237015)) (node (lf 4228243487) (lf 1044936279022436408) (lf 4228243487) (lf 4228243487)) (lf 1153045214564942032) (lf 3539291))) (node (node (node (lf 7158066364012550996100) (lf 783715955829489692) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 999886538786652302) (lf 918820091528314908) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 1679437) (lf 1098997066267262996) (lf 1679437) (lf 1679437)) (lf 15906726093)) (node (node (lf 7379382255801213173892) (lf 112163272949836) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 129754184581260) (lf 1008906378532012072) (lf 129754184581260) (lf 129754184581260)) (node (lf 123159329734800) (lf 14497218640) (lf 123159329734800) (lf 123159329734800)) (lf 140753999085790)) (node (node (lf 1224988445433233416) (lf 7895990169053459496976) (lf 1224988445433233416) (lf 1224988445433233416)) (node (lf 101717107957927) (lf 109956800561224) (lf 101717107957927) (lf 101717107957927)) (node (lf 1728667) (lf 972886384317087812) (lf 1728667) (lf 1728667)) (lf 3359031)) (node (node (lf 100615582834823) (lf 810731501447970840) (lf 100615582834823) (lf 100615582834823)) (node (lf 97926681115941660810297348) (lf 108860778528776) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (lf 1990851) (lf 3457393))) (node (node (node (lf 10000375941) (lf 1008913529384468508) (lf 10000375941) (lf 10000375941)) (node (lf 1368103) (lf 6641611579735509680158) (lf 1368103) (lf 1368103)) (node (lf 130306155323589) (lf 101166076067876) (lf 130306155323589) (lf 130306155323589)) (lf 202317522370640)) (node (node (lf 9887797105876965343236) (lf 1008923970718318659) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 131403384971431) (lf 7527082325669036064814) (lf 131403384971431) (lf 131403384971431)) (node (lf 65426780905495) (lf 135255500439656) (lf 65426780905495) (lf 65426780905495)) (lf 3449251)) (node (node (lf 936845489248256136) (lf 918813494055895056) (lf 936845489248256136) (lf 936845489248256136)) (node (lf 3825655861) (lf 10403020812) (lf 3825655861) (lf 3825655861)) (lf 14832738461) (lf 3211591)) (node (node (lf 1253401) (lf 963853888913047576) (lf 1253401) (lf 1253401)) (node (lf 98531217821732469624815622) (lf 1098975075229401096) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (lf 15638241477) (lf 3391869))) (node (node (node (lf 4765048839) (lf 112155286634531) (lf 4765048839) (lf 4765048839)) (node (lf 8486322024707295297670) (lf 7896026205547059920926) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 61028197523471) (lf 13288996934) (lf 61028197523471) (lf 61028197523471)) (lf 7852433461)) (node (node (lf 13758472325) (lf 6420169578360718196752) (lf 13758472325) (lf 13758472325)) (node (lf 16308953267) (lf 963865983540903982) (lf 16308953267) (lf 16308953267)) (node (lf 9076798002144061571270) (lf 1071953479344177188) (lf 9076798002144061571270) (lf 9076798002144061571270)) (lf 3277077)) (node (node (lf 46732801155093) (lf 7526974227183351070744) (lf 46732801155093) (lf 46732801155093)) (node (lf 499739) (lf 1769627) (lf 499739) (lf 499739)) (lf 1585320401457348688) (lf 3539279)) (node (node (lf 119309428007061) (lf 900805692213231644) (lf 119309428007061) (lf 119309428007061)) (node (lf 44535120437257) (lf 14496661516) (lf 44535120437257) (lf 44535120437257)) (lf 16040927463) (lf 900799095143686160)))) (node (node (node (node (lf 1204357) (lf 83568118489112) (lf 1204357) (lf 1204357)) (node (lf 120956816408716) (lf 8264952078723155656732) (lf 120956816408716) (lf 120956816408716)) (node (lf 8560262142083443769540) (lf 140751985033230) (lf 8560262142083443769540) (lf 8560262142083443769540)) (lf 128108541542600)) (node (node (lf 79791760605864921497911300) (lf 918844280247222339) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 11879669901) (lf 95663149137960) (lf 11879669901) (lf 11879669901)) (node (lf 6510223437) (lf 14497120324) (lf 6510223437) (lf 6510223437)) (lf 206716105818216)) (node (node (lf 96217938911367) (lf 819734300642836496) (lf 96217938911367) (lf 96217938911367)) (node (lf 1098979476296319124) (lf 8265105214304626065460) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 778323) (lf 1044936280431722552) (lf 778323) (lf 778323)) (lf 3162407)) (node (node (lf 47832447000599) (lf 1008889885857480728) (lf 47832447000599) (lf 47832447000599)) (node (lf 2097336) (lf 76974940848136) (lf 2097336) (lf 2097336)) (lf 1892581) (lf 3440993))) (node (node (node (lf 2483101701) (lf 878301993364799516) (lf 2483101701) (lf 2483101701)) (node (lf 417827) (lf 1008892084881047580) (lf 417827) (lf 417827)) (node (lf 59928820162573) (lf 101165136543766) (lf 59928820162573) (lf 59928820162573)) (lf 7449927759)) (node (node (lf 900803498022609028) (lf 1008918473160097859) (lf 900803498022609028) (lf 900803498022609028)) (node (lf 11142328850567594852390) (lf 1008916274136809512) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 5839151123) (lf 134154378182736) (lf 5839151123) (lf 5839151123)) (lf 16510730462)) (node (node (lf 79724190736521) (lf 810727102998806544) (lf 79724190736521) (lf 79724190736521)) (node (lf 135802102669479) (lf 963882476215320652) (lf 135802102669479) (lf 135802102669479)) (node (lf 6510321749) (lf 8560226106682844512324) (lf 6510321749) (lf 6510321749)) (lf 3359035)) (node (node (lf 118208171532435) (lf 819738700300075032) (lf 118208171532435) (lf 118208171532435)) (node (lf 125907571875973) (lf 129751499767816) (lf 125907571875973) (lf 125907571875973)) (lf 7315726437) (lf 3359091))) (node (node (node (lf 13221666949) (lf 810734797835231262) (lf 13221666949) (lf 13221666949)) (node (lf 30239724199943) (lf 783713202218582046) (lf 30239724199943) (lf 30239724199943)) (node (lf 130306155323533) (lf 17181212708) (lf 130306155323533) (lf 130306155323533)) (lf 13651122103080490516530)) (node (node (lf 112709673787531) (lf 684626310882066448) (lf 112709673787531) (lf 112709673787531)) (node (lf 1071953480082866318) (lf 8264952088618760306734) (lf 1071953480082866318) (lf 1071953480082866318)) (node (lf 12618104419007622332438) (lf 17181802604) (lf 12618104419007622332438) (lf 12618104419007622332438)) (lf 3383707)) (node (node (lf 10134659219) (lf 79170474983440) (lf 10134659219) (lf 10134659219)) (node (lf 31339638497305) (lf 10403102742) (lf 31339638497305) (lf 31339638497305)) (lf 6510338127) (lf 3408201)) (node (node (lf 1261038683667218452) (lf 6420178592157042720796) (lf 1261038683667218452) (lf 1261038683667218452)) (node (lf 963880284776317062) (lf 8560172030501967134728) (lf 963880284776317062) (lf 963880284776317062)) (lf 15906676901) (lf 3506557))) (node (node (node (lf 13355786375) (lf 95668451000366) (lf 13355786375) (lf 13355786375)) (node (lf 31338833174537) (lf 7896107270340352737310) (lf 31338833174537) (lf 31338833174537)) (node (lf 100949364644900102929465358) (lf 15839133804) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (lf 134706416615604)) (node (node (lf 43431850270731) (lf 7526974222785304559632) (lf 43431850270731) (lf 43431850270731)) (node (lf 64325255864357) (lf 8265105211006091182126) (lf 64325255864357) (lf 64325255864357)) (node (lf 9076798002144061472918) (lf 8707908128071660404772) (lf 9076798002144061472918) (lf 9076798002144061472918)) (lf 3391773)) (node (node (lf 99516071190675) (lf 711652306692849688) (lf 99516071190675) (lf 99516071190675)) (node (lf 417835) (lf 16375832692) (lf 417835) (lf 417835)) (lf 193520556818512) (lf 3473749)) (node (node (lf 972878684850667668) (lf 963856087935942684) (lf 972878684850667668) (lf 972878684850667668)) (node (lf 12101424440460528091144) (lf 82472901722126) (lf 12101424440460528091144) (lf 12101424440460528091144)) (lf 16577847527) (lf 107212048023568)))) (node (node (node (node (lf 1204359) (lf 963853888912908312) (lf 1204359) (lf 1204359)) (node (lf 10551960965571011592206) (lf 7896026204447548293148) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 8560262142083443769480) (lf 108861583835156) (lf 8560262142083443769480) (lf 8560262142083443769480)) (lf 15906726059)) (node (node (lf 84122371432583) (lf 109956800512067) (lf 84122371432583) (lf 84122371432583)) (node (lf 11879620749) (lf 900818886352863272) (lf 11879620749) (lf 11879620749)) (node (lf 5436416017) (lf 135253084520516) (lf 5436416017) (lf 5436416017)) (lf 206715971502136)) (node (node (lf 783713206245908618) (lf 79170474672144) (lf 783713206245908618) (lf 783713206245908618)) (node (lf 31339772698647) (lf 918834384776822838) (lf 31339772698647) (lf 31339772698647)) (node (lf 1827037) (lf 1107999869354557520) (lf 1827037) (lf 1827037)) (lf 3359023)) (node (node (lf 47832447049751) (lf 7527055291976643887128) (lf 47832447049751) (lf 47832447049751)) (node (lf 581699) (lf 8559955857719852957704) (lf 581699) (lf 581699)) (lf 1876131) (lf 3539297))) (node (node (node (lf 4630618117) (lf 918841536836894748) (lf 4630618117) (lf 4630618117)) (node (lf 1466531) (lf 810734797835272222) (lf 1466531) (lf 1466531)) (node (lf 100344827939109294114947084) (lf 127553416003606) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (lf 16040911023)) (node (node (lf 13624254603) (lf 117653516173347) (lf 13624254603) (lf 13624254603)) (node (lf 91277957943849737030778894) (lf 1008918473160097832) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 1089988771729391762) (lf 15839461484) (lf 1089988771729391762) (lf 1089988771729391762)) (lf 3195139)) (node (node (lf 114908697059465) (lf 7379517363785671557136) (lf 114908697059465) (lf 114908697059465)) (node (lf 135801968320663) (lf 117653516222542) (lf 135801968320663) (lf 135801968320663)) (node (lf 6241820749) (lf 8560226107782356140102) (lf 6241820749) (lf 6241820749)) (lf 3547567)) (node (node (lf 118209782210711) (lf 900803493995544600) (lf 118209782210711) (lf 118209782210711)) (node (lf 1026930679425286276) (lf 972867688592605192) (lf 1026930679425286276) (lf 1026930679425286276)) (lf 7852630117) (lf 3408249))) (node (node (node (lf 1543577607) (lf 918821190502998046) (lf 1543577607) (lf 1543577607)) (node (lf 88859811120682653817520134) (lf 810734799580200990) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 8707854109071898132676) (lf 114360350015526) (lf 8707854109071898132676) (lf 8707854109071898132676)) (lf 16577880275)) (node (node (lf 86321394720901) (lf 7379382255796850196496) (lf 86321394720901) (lf 86321394720901)) (node (lf 1450129) (lf 819750795330633774) (lf 1450129) (lf 1450129)) (node (lf 119311441748119) (lf 17181868148) (lf 119311441748119) (lf 119311441748119)) (lf 3326217)) (node (node (lf 14161207443) (lf 1008885487811330064) (lf 14161207443) (lf 14161207443)) (node (lf 12416639157) (lf 12349300792) (lf 12416639157) (lf 12416639157)) (lf 6375989279) (lf 3440973)) (node (node (lf 84122774184073) (lf 7526983236581629083676) (lf 84122774184073) (lf 84122774184073)) (node (lf 1646665) (lf 8560226073697495678984) (lf 1646665) (lf 1646665)) (lf 9003074085041038983332) (lf 684626310546522128))) (node (node (node (lf 11208417415) (lf 1008901984982138926) (lf 11208417415) (lf 11208417415)) (node (lf 57728185999397) (lf 7896125284738862252062) (lf 57728185999397) (lf 57728185999397)) (node (lf 44535523156041) (lf 2097328) (lf 44535523156041) (lf 44535523156041)) (lf 7986798679)) (node (node (lf 43433863553039) (lf 8264843985735028801552) (lf 43433863553039) (lf 43433863553039)) (node (lf 93091568025198314593337364) (lf 900818886755680308) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 119311441666201) (lf 1044931881714122790) (lf 119311441666201) (lf 119311441666201)) (lf 3522845)) (node (node (lf 99516071190661) (lf 7379409281792660979736) (lf 99516071190661) (lf 99516071190661)) (node (lf 1466523) (lf 747687708499165220) (lf 1466523) (lf 1466523)) (lf 141302345490641) (lf 3424599)) (node (node (lf 253979) (lf 7379481341585722294300) (lf 253979) (lf 253979)) (node (lf 128107132035271) (lf 108861181181966) (lf 128107132035271) (lf 128107132035271)) (lf 16577781927) (lf 1008885487811190800)))) (node (node (node (node (lf 1335435) (lf 878288799225069596) (lf 1335435) (lf 1335435)) (node (lf 122606218043535) (lf 900805693018800156) (lf 122606218043535) (lf 122606218043535)) (node (lf 15772262603) (lf 134150351650836) (lf 15772262603) (lf 15772262603)) (lf 1941613)) (node (node (lf 110510650499205) (lf 1008916280780783688) (lf 110510650499205) (lf 110510650499205)) (node (lf 96768433094796) (lf 963869282075574312) (lf 96768433094796) (lf 96768433094796)) (node (lf 123709085556881) (lf 127556637229126) (lf 123709085556881) (lf 123709085556881)) (lf 208914457788476)) (node (node (lf 9346855575561) (lf 6715398548333900709904) (lf 9346855575561) (lf 9346855575561)) (node (lf 93696104730989123407855654) (lf 1008906378532257846) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 1827027) (lf 9002902921859335503928) (lf 1827027) (lf 1827027)) (lf 3522863)) (node (node (lf 118207768879251) (lf 8264925054926368129048) (lf 118207768879251) (lf 118207768879251)) (node (lf 1630403) (lf 91268592222216) (lf 1630403) (lf 1630403)) (lf 1892515) (lf 3342691))) (node (node (node (lf 9463472261) (lf 107212853379100) (lf 9463472261) (lf 9463472261)) (node (lf 10773348927598900822020) (lf 86866653413406) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 114912724082829) (lf 17181098006) (lf 114912724082829) (lf 114912724082829)) (lf 7449944145)) (node (node (lf 1155085) (lf 123158389325902) (lf 1155085) (lf 1155085)) (node (lf 97318524477583) (lf 117653516222504) (lf 97318524477583) (lf 97318524477583)) (node (lf 12544308438262509879364) (lf 2097368) (lf 12544308438262509879364) (lf 12544308438262509879364)) (lf 3293443)) (node (node (lf 114910844559501) (lf 8264961079325340647440) (lf 114910844559501) (lf 114910844559501)) (node (lf 1107986675685179542) (lf 738675560167014408) (lf 1107986675685179542) (lf 1107986675685179542)) (node (lf 6241755165) (lf 1153055660595642472) (lf 6241755165) (lf 6241755165)) (lf 3260741)) (node (node (lf 7896026205551489900690) (lf 7896125281440327368728) (lf 7896026205551489900690) (lf 7896026205551489900690)) (node (lf 56630687948871) (lf 9002758780282980319240) (lf 56630687948871) (lf 56630687948871)) (lf 7852564517) (lf 3539321))) (node (node (node (lf 2617368583) (lf 86867056287774) (lf 2617368583) (lf 2617368583)) (node (lf 819750800901554310) (lf 7379517371482252951582) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 8707854109071898083468) (lf 135251071254566) (lf 8707854109071898083468) (lf 8707854109071898083468)) (lf 958579)) (node (node (lf 112710479126669) (lf 7895891089861657165840) (lf 112710479126669) (lf 112710479126669)) (node (lf 12282405043) (lf 8265042160611307880494) (lf 12282405043) (lf 12282405043)) (node (lf 119311441649815) (lf 972868789983297572) (lf 119311441649815) (lf 119311441649815)) (lf 3375377)) (node (node (lf 15944596496403) (lf 6420169582758764707864) (lf 15944596496403) (lf 15944596496403)) (node (lf 101717040857240) (lf 13288824902) (lf 101717040857240) (lf 101717040857240)) (lf 1827031) (lf 3359055)) (node (node (lf 119307280507017) (lf 8264852999531353325596) (lf 119307280507017) (lf 119307280507017)) (node (lf 57729796874311) (lf 1153049057083326472) (lf 57729796874311) (lf 57729796874311)) (lf 7449927751) (lf 878288798419763216))) (node (node (node (lf 1122313) (lf 98961684070435) (lf 1122313) (lf 1122313)) (node (lf 1400875) (lf 1008893184392675358) (lf 1400875) (lf 1400875)) (node (lf 53331750412361) (lf 14497022008) (lf 53331750412361) (lf 53331750412361)) (lf 16577781975)) (node (node (lf 43433863667727) (lf 6715326490739862650896) (lf 43433863667727) (lf 43433863667727)) (node (lf 99517816152213) (lf 918833285667848244) (lf 99517816152213) (lf 99517816152213)) (node (lf 123159866687640) (lf 8707691956389057855526) (lf 123159866687640) (lf 123159866687640)) (lf 3473695)) (node (node (lf 810733705035423890) (lf 7895918115857467949080) (lf 810733705035423890) (lf 810733705035423890)) (node (lf 499765) (lf 118758397141030) (lf 499765) (lf 499765)) (lf 141302345441489) (lf 3359067)) (node (node (lf 1269899) (lf 7895990175650529263644) (lf 1269899) (lf 1269899)) (node (lf 128106595147913) (lf 129751902421006) (lf 128106595147913) (lf 128106595147913)) (lf 7047274537) (lf 711652306357305368))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 900827138058944536) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 85837127663780156267462668) (lf 810733700068573212) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 119311039013001) (lf 8560226076996030562318) (lf 119311039013001) (lf 119311039013001)) (lf 128108541542600)) (node (node (lf 40134926016521) (lf 100060793061411) (lf 40134926016521) (lf 40134926016521)) (node (lf 1925291) (lf 819750793317302312) (lf 1925291) (lf 1925291)) (node (lf 5436465169) (lf 135252279214136) (lf 5436465169) (lf 5436465169)) (lf 7986913337)) (node (node (lf 96216999387271) (lf 7895918111459421437968) (lf 96216999387271) (lf 96216999387271)) (node (lf 134702322458773) (lf 1008905279020580916) (lf 134702322458773) (lf 134702322458773)) (node (lf 761939) (lf 1153055656166457382) (lf 761939) (lf 761939)) (lf 3227941)) (node (node (lf 30238247673875) (lf 918817891967893528) (lf 30238247673875) (lf 30238247673875)) (node (lf 17248493745) (lf 140751448268880) (lf 17248493745) (lf 17248493745)) (lf 1153045214564909264) (lf 3318163))) (node (node (node (lf 1089541) (lf 878297595318222876) (lf 1089541) (lf 1089541)) (node (lf 303139) (lf 7896125283639350624284) (lf 303139) (lf 303139)) (node (lf 59928551710789) (lf 1153055654958497812) (lf 59928551710789) (lf 59928551710789)) (lf 15906676941)) (node (node (lf 900799099506311300) (lf 963882476215304259) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 1433647) (lf 109956397858856) (lf 1433647) (lf 1433647)) (node (lf 123159329702032) (lf 127557308317776) (lf 123159329702032) (lf 123159329702032)) (lf 17181884654)) (node (node (lf 1225023080250851340) (lf 8264925050528321617936) (lf 1225023080250851340) (lf 1225023080250851340)) (node (lf 101717107957911) (lf 1008916274136858696) (lf 101717107957911) (lf 101717107957911)) (node (lf 1663131) (lf 8560181070686570725444) (lf 1663131) (lf 1663131)) (lf 3424567)) (node (node (lf 118207768879239) (lf 7896017195049270280216) (lf 118207768879239) (lf 118207768879239)) (node (lf 97926681115943859833552900) (lf 114358336749576) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (lf 1990819) (lf 3482023))) (node (node (node (lf 11074117765) (lf 89620801191966) (lf 11074117765) (lf 11074117765)) (node (lf 30239724216359) (lf 6715398556030482104350) (lf 30239724216359) (lf 30239724216359)) (node (lf 114912724033677) (lf 114360215797796) (lf 114912724033677) (lf 114912724033677)) (lf 202317522337872)) (node (node (lf 9887797112474035109892) (lf 1008923977362178134) (lf 9887797112474035109892) (lf 9887797112474035109892)) (node (lf 131403384938639) (lf 810743595673223214) (lf 131403384938639) (lf 131403384938639)) (node (lf 12618104422856248672326) (lf 17181769832) (lf 12618104422856248672326) (lf 12618104422856248672326)) (lf 3482023)) (node (node (lf 936845489248239752) (lf 918813494458548240) (lf 936845489248239752) (lf 936845489248239752)) (node (lf 31339772715033) (lf 10403037198) (lf 31339772715033) (lf 31339772715033)) (lf 123160135041180) (lf 3227975)) (node (node (lf 13745439023113) (lf 1008889885857841176) (lf 13745439023113) (lf 13745439023113)) (node (lf 127008023060679) (lf 7305793433487435923464) (lf 127008023060679) (lf 127008023060679)) (lf 15638241445) (lf 3416479))) (node (node (node (lf 9597689991) (lf 13086916648) (lf 9597689991) (lf 9597689991)) (node (lf 31338833174565) (lf 8264961087021922041886) (lf 31338833174565) (lf 31338833174565)) (node (lf 100949364644900102929465414) (lf 13960085584) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (lf 16443654372)) (node (node (lf 13758603405) (lf 6641530507245635469328) (lf 13758603405) (lf 13758603405)) (node (lf 8929043885775664726162) (lf 1008901980485697582) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 8191327264458147414166) (lf 1098975077108449316) (lf 8191327264458147414166) (lf 8191327264458147414166)) (lf 3162391)) (node (node (lf 46732801187861) (lf 702645109988229144) (lf 46732801187861) (lf 46732801187861)) (node (lf 516147) (lf 15570526312) (lf 516147) (lf 516147)) (lf 1585320401457348688) (lf 3375445)) (node (node (lf 119309428007049) (lf 918820090991149084) (lf 119309428007049) (lf 119309428007049)) (node (lf 57729259970569) (lf 127552744914956) (lf 57729259970569) (lf 57729259970569)) (lf 16577798375) (lf 918813493921603600)))) (node (node (node (node (lf 1335429) (lf 83568118751256) (lf 1335429) (lf 1335429)) (node (lf 990878240020267148) (lf 7379517370382741323804) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 7969930299079227113608) (lf 1153049057485979662) (lf 7969930299079227113608) (lf 7969930299079227113608)) (lf 15638249672)) (node (node (lf 79791760605869319544422404) (lf 918844288233209928) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 15906250923) (lf 963865983540641832) (lf 15906250923) (lf 15906250923)) (node (lf 53331750395921) (lf 127556503011396) (lf 53331750395921) (lf 53331750395921)) (lf 1693418338862825528)) (node (node (lf 6420178585566483398790) (lf 900799095143464976) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 1098977826827436180) (lf 7527172402059630149686) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 778315) (lf 1098979475960266808) (lf 778315) (lf 778315)) (lf 3211559)) (node (node (lf 30238650327059) (lf 6641611576436974796824) (lf 30238650327059) (lf 30238650327059)) (node (lf 2097328) (lf 78074452492296) (lf 2097328) (lf 2097328)) (lf 1925349) (lf 3473761))) (node (node (node (lf 4630585349) (lf 900805692213452828) (lf 4630585349) (lf 4630585349)) (node (lf 1351843) (lf 1008892084881096732) (lf 1351843) (lf 1351843)) (node (lf 59928551661581) (lf 108861718052886) (lf 59928551661581) (lf 59928551661581)) (lf 7449927727)) (node (node (lf 1138699) (lf 1008918479804039244) (lf 1138699) (lf 1138699)) (node (lf 11142328842320922066958) (lf 112155421147176) (lf 11142328842320922066958) (lf 11142328842320922066958)) (node (lf 16309215443) (lf 135253889826896) (lf 16309215443) (lf 16309215443)) (lf 2105569)) (node (node (lf 97316511015053) (lf 810727103401459728) (lf 97316511015053) (lf 97316511015053)) (node (lf 135802102669463) (lf 1008918473160114252) (lf 135802102669463) (lf 135802102669463)) (node (lf 6510321741) (lf 9002947964452679057476) (lf 6510321741) (lf 6510321741)) (lf 3391803)) (node (node (lf 118209782145171) (lf 819738700702728216) (lf 118209782145171) (lf 118209782145171)) (node (lf 1026932878649893058) (lf 135249057988616) (lf 1026932878649893058) (lf 1026932878649893058)) (lf 7852597349) (lf 3506547))) (node (node (node (lf 13221798021) (lf 810737553727979550) (lf 13221798021) (lf 13221798021)) (node (lf 56628540203047) (lf 7895990176750040891422) (lf 56628540203047) (lf 56628540203047)) (node (lf 130306960629957) (lf 11812519974) (lf 130306960629957) (lf 130306960629957)) (lf 16577896691)) (node (node (lf 10537246859) (lf 6420151563962208682000) (lf 10537246859) (lf 10537246859)) (node (lf 1450159) (lf 7379517380278345973806) (lf 1450159) (lf 1450159)) (node (lf 12618104422856248573974) (lf 134156391448686) (lf 12618104422856248573974) (lf 12618104422856248573974)) (lf 3178761)) (node (node (lf 12013707411) (lf 963849490866487312) (lf 12013707411) (lf 12013707411)) (node (lf 3825639465) (lf 11007123492) (lf 3825639465) (lf 3825639465)) (lf 6510338079) (lf 3457353)) (node (node (lf 10330428896601853558792) (lf 6641539521041959993372) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 1035937878814244998) (lf 7674737322161552801800) (lf 1035937878814244998) (lf 1035937878814244998)) (lf 16443547845) (lf 3539325))) (node (node (node (lf 10134610055) (lf 107214061289518) (lf 10134610055) (lf 10134610055)) (node (lf 57728185999399) (lf 8265042151815214858270) (lf 57728185999399) (lf 57728185999399)) (node (lf 100949364644900102929432590) (lf 15973351534) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (lf 16443539636)) (node (node (lf 25839664226311) (lf 702640711941718032) (lf 25839664226311) (lf 25839664226311)) (node (lf 64325255864341) (lf 819754093462863924) (lf 64325255864341) (lf 64325255864341)) (node (lf 9076798001593970114710) (lf 9003056033251550101540) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 3440925)) (node (node (lf 99516339626131) (lf 6420178589958019465240) (lf 99516339626131) (lf 99516339626131)) (node (lf 417819) (lf 16509747227) (lf 417819) (lf 417819)) (lf 193520556802128) (lf 3539285)) (node (node (lf 972878684850667656) (lf 1008892084880736284) (lf 972878684850667656) (lf 972878684850667656)) (node (lf 114912455614661) (lf 91268994875406) (lf 114912455614661) (lf 114912455614661)) (lf 16040911047) (lf 79170474893328)))) (node (node (node (node (lf 1335431) (lf 1008889885857701912) (lf 1335431) (lf 1335431)) (node (lf 10551960982613777399830) (lf 8264961085922410414108) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 8560262142083443753096) (lf 14496727060) (lf 8560262142083443753096) (lf 8560262142083443753096)) (lf 16040943819)) (node (node (lf 110510650499207) (lf 109964249694280) (lf 110510650499207) (lf 110510650499207)) (node (lf 15906250917) (lf 918833285130780712) (lf 15906250917) (lf 15906250917)) (node (lf 6510223377) (lf 17181474884) (lf 6510223377) (lf 6510223377)) (lf 208914994790492)) (node (node (lf 783713206245908614) (lf 963849490866176016) (lf 783713206245908614) (lf 783713206245908614)) (node (lf 65424767508519) (lf 7896125297933001785398) (lf 65424767508519) (lf 65424767508519)) (node (lf 1810643) (lf 134154915545204) (lf 1810643) (lf 1810643)) (lf 3408175)) (node (node (lf 84023517546404981246148614) (lf 783709903281045528) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 614467) (lf 9002677715489687502856) (lf 614467) (lf 614467)) (lf 1925351) (lf 3162467))) (node (node (node (lf 2483200005) (lf 85767142006812) (lf 2483200005) (lf 2483200005)) (node (lf 1351717) (lf 819741997224230942) (lf 1351717) (lf 1351717)) (node (lf 100344827939107644646129676) (lf 129752439291926) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (lf 131407344877742)) (node (node (lf 11476787339) (lf 117653516173379) (lf 11476787339) (lf 11476787339)) (node (lf 97318524510375) (lf 5637783592) (lf 97318524510375) (lf 97318524510375)) (node (lf 64327135158341) (lf 15973679214) (lf 64327135158341) (lf 64327135158341)) (lf 3219847)) (node (node (lf 114910844559503) (lf 7527091316375616405520) (lf 114910844559503) (lf 114910844559503)) (node (lf 828762948696850582) (lf 1008923970718318670) (lf 828762948696850582) (lf 828762948696850582)) (node (lf 761941) (lf 1044953874094161990) (lf 761941) (lf 761941)) (lf 3178821)) (node (node (lf 118209782145159) (lf 7896107267041817853976) (lf 118209782145159) (lf 118209782145159)) (node (lf 1026932878448541828) (lf 9002749773083725561864) (lf 1026932878448541828) (lf 1026932878448541828)) (lf 7315693637) (lf 3424633))) (node (node (node (lf 2617319431) (lf 89620801503262) (lf 2617319431) (lf 2617319431)) (node (lf 100617059360903) (lf 810734799982854174) (lf 100617059360903) (lf 100617059360903)) (node (lf 8117504253868195217548) (lf 14496874534) (lf 8117504253868195217548) (lf 8117504253868195217548)) (lf 16577880243)) (node (node (lf 9731940485) (lf 7526956208386795044880) (lf 9731940485) (lf 9731940485)) (node (lf 1466419) (lf 7896026214343152943150) (lf 1466419) (lf 1466419)) (node (lf 122610110881991) (lf 17181884534) (lf 122610110881991) (lf 122610110881991)) (lf 3178765)) (node (node (lf 14161436819) (lf 8265105194513416765456) (lf 14161436819) (lf 14161436819)) (node (lf 101717107974297) (lf 13153894427) (lf 101717107974297) (lf 101717107974297)) (lf 15101321431) (lf 3457357)) (node (node (lf 101715094462613) (lf 711654508266242076) (lf 101715094462613) (lf 101715094462613)) (node (lf 44535120453701) (lf 1044953869933412360) (lf 44535120453701) (lf 44535120453701)) (lf 7449944167) (lf 702640711203520528))) (node (node (node (lf 13355901063) (lf 1008913530592428078) (lf 13355901063) (lf 13355901063)) (node (lf 57727112224777) (lf 8265060166213724373022) (lf 57727112224777) (lf 57727112224777)) (node (lf 53331750412365) (lf 107764488110136) (lf 53331750412365) (lf 53331750412365)) (lf 7986667575)) (node (node (lf 25840603750411) (lf 711647908646338576) (lf 25840603750411) (lf 25840603750411)) (node (lf 93091568025198314593222676) (lf 900818887158333492) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 123709622395033) (lf 1098975077242667046) (lf 123709622395033) (lf 123709622395033)) (lf 3359007)) (node (node (lf 99516339626117) (lf 7526983234382605828120) (lf 99516339626117) (lf 99516339626117)) (node (lf 1400987) (lf 828752501791981604) (lf 1400987) (lf 1400987)) (lf 123709890961617) (lf 3473751)) (node (node (lf 1286299) (lf 7527055294175667142684) (lf 1286299) (lf 1286299)) (node (lf 114912455614601) (lf 114358739402766) (lf 114912455614601) (lf 114912455614601)) (lf 15503777959) (lf 1008913528579162128)))) (node (node (node (node (lf 1597579) (lf 89620666974236) (lf 1597579) (lf 1597579)) (node (lf 87421510402190) (lf 7896107269240841109532) (lf 87421510402190) (lf 87421510402190)) (node (lf 13758980235) (lf 135249863294996) (lf 13758980235) (lf 13758980235)) (lf 893035)) (node (node (lf 110511187370117) (lf 112155421147203) (lf 110511187370117) (lf 110511187370117)) (node (lf 129754184630436) (lf 1008905279020367912) (lf 129754184630436) (lf 129754184630436)) (node (lf 123709085524113) (lf 134153707094086) (lf 123709085524113) (lf 123709085524113)) (lf 1711431637323710524)) (node (node (lf 44531361898509) (lf 7379481334988652527632) (lf 44531361898509) (lf 44531361898509)) (node (lf 93696104730989123407855638) (lf 8265105215404137693238) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1827019) (lf 1044953873154637880) (lf 1827019) (lf 1827019)) (lf 3424565)) (node (node (lf 87421443301511) (lf 7379508360984463310872) (lf 87421443301511) (lf 87421443301511)) (node (lf 1663171) (lf 11812274184) (lf 1663171) (lf 1663171)) (lf 1990891) (lf 3285391))) (node (node (node (lf 10000343173) (lf 963856087936163868) (lf 10000343173) (lf 10000343173)) (node (lf 12148056197) (lf 86867056066590) (lf 12148056197) (lf 12148056197)) (node (lf 130305886871749) (lf 1153056754604359702) (lf 130305886871749) (lf 130305886871749)) (lf 7315726417)) (node (node (lf 15944059559947) (lf 117653516222531) (lf 15944059559947) (lf 15944059559947)) (node (lf 131403519221927) (lf 123151745450024) (lf 131403519221927) (lf 131403519221927)) (node (lf 12544200348022960848916) (lf 129757942218856) (lf 12544200348022960848916) (lf 12544200348022960848916)) (lf 3326211)) (node (node (lf 114910844559497) (lf 900799095546380304) (lf 114910844559497) (lf 114910844559497)) (node (lf 1107986125593821334) (lf 747682759421771784) (lf 1107986125593821334) (lf 1107986125593821334)) (lf 761885) (lf 3293509)) (node (node (lf 7896026202252887867526) (lf 8265060162915189489688) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 47834057990151) (lf 828759097586679816) (lf 47834057990151) (lf 47834057990151)) (lf 6778560549) (lf 3187075))) (node (node (node (lf 4764852231) (lf 963857187447791646) (lf 4764852231) (lf 4764852231)) (node (lf 1035927981531652258) (lf 7527091324072197799966) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 61028331806791) (lf 17181229094) (lf 61028331806791) (lf 61028331806791)) (lf 958549)) (node (node (lf 13758505101) (lf 8264825971336519286800) (lf 13758505101) (lf 13758505101)) (node (lf 12148170899) (lf 918829986730311726) (lf 12148170899) (lf 12148170899)) (node (lf 135804250415255) (lf 8707610890496253411364) (lf 135804250415255) (lf 135804250415255)) (lf 3408145)) (node (node (lf 15944596496389) (lf 6641530511643681980440) (lf 15944596496389) (lf 15944596496389)) (node (lf 516157) (lf 13959299099) (lf 516157) (lf 516157)) (lf 14967038111) (lf 3408207)) (node (node (lf 119309428007063) (lf 783712100156768284) (lf 119309428007063) (lf 119309428007063)) (node (lf 44535120453641) (lf 78074720927756) (lf 44535120453641) (lf 44535120453641)) (lf 7449927719) (lf 89619861667856))) (node (node (node (lf 13745036271623) (lf 98961684193332) (lf 13745036271623) (lf 13745036271623)) (node (lf 3154468875) (lf 963857187447930910) (lf 3154468875) (lf 3154468875)) (node (lf 5436465225) (lf 127555697705016) (lf 5436465225) (lf 5436465225)) (lf 16577781943)) (node (node (lf 81605370723237347941498886) (lf 7379409277394614468624) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (node (lf 134702322573477) (lf 7896125296833490157620) (lf 134702322573477) (lf 134702322573477)) (node (lf 119311374549144) (lf 9002839861568947552294) (lf 119311374549144) (lf 119311374549144)) (lf 3490079)) (node (node (lf 810731505810817156) (lf 8264852997332330070040) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 499741) (lf 1044926383417786406) (lf 499741) (lf 499741)) (lf 9445746397716005191888) (lf 3391835)) (node (node (lf 1286173) (lf 8264925057125391384604) (lf 1286173) (lf 1286173)) (node (lf 119311039013061) (lf 135249460641806) (lf 119311039013061) (lf 119311039013061)) (lf 860261) (lf 711652308504789016))))) (node (node (node (node (node (lf 1106053) (lf 918817891968114712) (lf 1106053) (lf 1106053)) (node (lf 86321998758028) (lf 810733700471226396) (lf 86321998758028) (lf 86321998758028)) (node (lf 128107132035209) (lf 8781587005880947834894) (lf 128107132035209) (lf 128107132035209)) (lf 15638249700)) (node (node (lf 79790579942186610048679940) (lf 100061195821110) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 11745452171) (lf 900815587817930792) (lf 11745452171) (lf 11745452171)) (node (lf 5436448841) (lf 108864805060676) (lf 5436448841) (lf 5436448841)) (lf 7986815033)) (node (node (lf 96217938927759) (lf 8264852992934283558928) (lf 96217938927759) (lf 96217938927759)) (node (lf 828761849185206420) (lf 963869282075836468) (lf 828761849185206420) (lf 828761849185206420)) (node (lf 761931) (lf 936849889374634040) (lf 761931) (lf 761931)) (lf 3309861)) (node (node (lf 30238650343447) (lf 83568118530072) (lf 30238650343447) (lf 30238650343447)) (node (lf 1507504) (lf 127557845606504) (lf 1507504) (lf 1507504)) (lf 1153045214430691536) (lf 3375457))) (node (node (node (lf 872488965) (lf 810733699330375708) (lf 872488965) (lf 872488965)) (node (lf 319523) (lf 8265060165114212745244) (lf 319523) (lf 319523)) (node (lf 59928820162629) (lf 91269531746326) (lf 59928820162629) (lf 59928820162629)) (lf 130307833233612)) (node (node (lf 900803497552822404) (lf 963882483530252364) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 61026049777679) (lf 109956800512040) (lf 61026049777679) (lf 61026049777679)) (node (lf 1728595) (lf 129756331606096) (lf 1728595) (lf 1728595)) (lf 17181884638)) (node (node (lf 1225023080250851336) (lf 6715425569931664982032) (lf 1225023080250851336) (lf 1225023080250851336)) (node (lf 135802102669491) (lf 8265105225299742343240) (lf 135802102669491) (lf 135802102669491)) (node (lf 999920077649821850) (lf 9002902928456405270596) (lf 999920077649821850) (lf 999920077649821850)) (lf 3506487)) (node (node (lf 118209782161559) (lf 8264952076524132401176) (lf 118209782161559) (lf 118209782161559)) (node (lf 125907840344261) (lf 14496628744) (lf 125907840344261) (lf 125907840344261)) (lf 1597603) (lf 3506545))) (node (node (node (lf 13221601413) (lf 783715955963707422) (lf 13221601413) (lf 13221601413)) (node (lf 25841275035655) (lf 7527055295275178770462) (lf 25841275035655) (lf 25841275035655)) (node (lf 130306960662733) (lf 127554355527716) (lf 130306960662733) (lf 130306960662733)) (lf 202317388120144)) (node (node (lf 86321394720907) (lf 5756068777307456864272) (lf 86321394720907) (lf 86321394720907)) (node (lf 792729753094504590) (lf 810743596075876398) (lf 792729753094504590) (lf 792729753094504590)) (node (lf 12617996332616565440534) (lf 134156257230956) (lf 12617996332616565440534) (lf 12617996332616565440534)) (lf 3514795)) (node (node (lf 1543675923) (lf 7896125277042280857616) (lf 1543675923) (lf 1543675923)) (node (lf 3825655849) (lf 140747891392526) (lf 3825655849) (lf 3825655849)) (lf 1826911) (lf 3293511)) (node (node (lf 31337759301641) (lf 8265105198911463276568) (lf 31337759301641) (lf 31337759301641)) (node (lf 118210990497927) (lf 7674728314962298044424) (lf 118210990497927) (lf 118210990497927)) (lf 16443613413) (lf 3441021))) (node (node (node (lf 10134560903) (lf 123158389325864) (lf 10134560903) (lf 10134560903)) (node (lf 22542605918217) (lf 900806792127774750) (lf 22542605918217) (lf 22542605918217)) (node (lf 100948774286038799349235726) (lf 1769648) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (lf 134706416615604)) (node (node (lf 7526974222789667537028) (lf 6715317483540607893520) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 1482805) (lf 963865983540953134) (lf 1482805) (lf 1482805)) (node (lf 9076798002144061571222) (lf 8707691955289546227748) (lf 9076798002144061571222) (lf 9076798002144061571222)) (lf 3424537)) (node (node (lf 83418980840614172431630340) (lf 7895909108658213191704) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 516139) (lf 15838961772) (lf 516139) (lf 516139)) (lf 193520556818524) (lf 3391829)) (node (node (lf 828746454143238280) (lf 85767141785628) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 57729796874249) (lf 135249326424076) (lf 57729796874249) (lf 57729796874249)) (lf 15638257863) (lf 79170071978000)))) (node (node (node (node (lf 1597573) (lf 107212584894488) (lf 1597573) (lf 1597573)) (node (lf 1302559) (lf 7527091322972686172188) (lf 1302559) (lf 1302559)) (node (lf 8560226109437932765320) (lf 1153051256509267982) (lf 8560226109437932765320) (lf 8560226109437932765320)) (lf 15638233288)) (node (node (lf 79791760605869320014209030) (lf 109956397858883) (lf 79791760605869320014209030) (lf 79791760605869320014209030)) (node (lf 11476967565) (lf 1008901980485435432) (lf 11476967565) (lf 11476967565)) (node (lf 5436448785) (lf 129755526299716) (lf 5436448785) (lf 5436448785)) (lf 206716105818168)) (node (node (lf 711647915559436422) (lf 918813493921382416) (lf 711647915559436422) (lf 711647915559436422)) (node (lf 1098979476296204436) (lf 7896107283534492270646) (lf 1098979476296204436) (lf 1098979476296204436)) (node (lf 680011) (lf 1044949474571255888) (lf 680011) (lf 680011)) (lf 3309863)) (node (node (lf 30238650327047) (lf 6715398552731947221016) (lf 30238650327047) (lf 30238650327047)) (node (lf 1597507) (lf 81372987424776) (lf 1597507) (lf 1597507)) (lf 1990885) (lf 3490145))) (node (node (node (lf 1409392645) (lf 900827138327379996) (lf 1409392645) (lf 1409392645)) (node (lf 1368227) (lf 8265105201110486532124) (lf 1368227) (lf 1368227)) (node (lf 100344827939109294114947140) (lf 114359276273686) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (lf 7449731119)) (node (node (lf 1006739467) (lf 5637783619) (lf 1006739467) (lf 1006739467)) (node (lf 11142328850567594852366) (lf 112155823800360) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 14430134419) (lf 17181573200) (lf 14430134419) (lf 14430134419)) (lf 3162371)) (node (node (lf 114908697059469) (lf 7896017190651223769104) (lf 114908697059469) (lf 114908697059469)) (node (lf 135801968418983) (lf 1008918473160163404) (lf 135801968418983) (lf 135801968418983)) (node (lf 794717) (lf 1044953873959944260) (lf 794717) (lf 794717)) (lf 3522875)) (node (node (lf 100615985488007) (lf 8264961083723387158552) (lf 100615985488007) (lf 100615985488007)) (node (lf 918844288368394372) (lf 17180983304) (lf 918844288368394372) (lf 918844288368394372)) (lf 7047258181) (lf 3252619))) (node (node (node (lf 1105927) (lf 810734798842003486) (lf 1105927) (lf 1105927)) (node (lf 88858040197222780681601030) (lf 8264925058224903012382) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 130305886822541) (lf 101166210285606) (lf 130305886822541) (lf 130305886822541)) (lf 16443662547)) (node (node (lf 112710479093899) (lf 6641512492847125954576) (lf 112710479093899) (lf 112710479093899)) (node (lf 11879702673) (lf 7527091332868290822190) (lf 11879702673) (lf 11879702673)) (node (lf 119311441748167) (lf 135255903092846) (lf 119311441748167) (lf 119311441748167)) (lf 3211529)) (node (node (lf 14161191059) (lf 1008885487811280912) (lf 14161191059) (lf 14161191059)) (node (lf 3825639449) (lf 11141341222) (lf 3825639449) (lf 3825639449)) (lf 6376054863) (lf 3375437)) (node (node (lf 1261038683667218440) (lf 6715326497336932417564) (lf 1261038683667218440) (lf 1261038683667218440)) (node (lf 8486466154191170060422) (lf 972886380290555912) (lf 8486466154191170060422) (lf 8486466154191170060422)) (lf 16443547813) (lf 3383707))) (node (node (node (lf 11208351879) (lf 107214061338670) (lf 11208351879) (lf 11208351879)) (node (lf 57727112241161) (lf 918821190637289502) (lf 57727112241161) (lf 57727112241161)) (node (lf 100949364644899552838074382) (lf 16376004724) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (lf 2023543)) (node (node (lf 25840603766799) (lf 702640712344371216) (lf 25840603766799) (lf 25840603766799)) (node (lf 64324987297813) (lf 7896026217641687826484) (lf 64324987297813) (lf 64324987297813)) (node (lf 123709622509769) (lf 828759099599945766) (lf 123709622509769) (lf 123709622509769)) (lf 3473693)) (node (node (lf 86321931657349) (lf 6641539518842936737816) (lf 86321931657349) (lf 86321931657349)) (node (lf 11584834534455200006170) (lf 16510050422) (lf 11584834534455200006170) (lf 11584834534455200006170)) (lf 123710025179345) (lf 3359063)) (node (node (lf 972878684850651272) (lf 6641611578635998052380) (lf 972878684850651272) (lf 972878684850651272)) (node (lf 119310502125765) (lf 11812323342) (lf 119310502125765) (lf 119310502125765)) (lf 16040911015) (lf 107212048072720)))) (node (node (node (node (lf 1597575) (lf 1008913529116033048) (lf 1597575) (lf 1597575)) (node (lf 10551960982613777399822) (lf 7527172387765978988572) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 5302231115) (lf 127553281785876) (lf 5302231115) (lf 5302231115)) (lf 16040943787)) (node (node (lf 110511187370119) (lf 963880277192015939) (lf 110511187370119) (lf 110511187370119)) (node (lf 15906250893) (lf 98961281417256) (lf 15906250893) (lf 15906250893)) (node (lf 123709085556937) (lf 114362497499206) (lf 123709085556937) (lf 123709085556937)) (lf 208914994790460)) (node (node (lf 783713206178758790) (lf 1008885487810969616) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 65424767508503) (lf 8265060179407863906358) (lf 65424767508503) (lf 65424767508503)) (node (lf 1810635) (lf 1071984266475061352) (lf 1810635) (lf 1810635)) (lf 3457327)) (node (node (lf 87421443301523) (lf 783709903683698712) (lf 87421443301523) (lf 87421443301523)) (node (lf 680003) (lf 82472499068936) (lf 680003) (lf 680003)) (lf 1990887) (lf 3195235))) (node (node (node (lf 4630683653) (lf 107212853329948) (lf 4630683653) (lf 4630683653)) (node (lf 10773348921001831055364) (lf 900806791724859422) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 114912724082885) (lf 134150485868566) (lf 114912724082885) (lf 114912724082885)) (lf 7449976937)) (node (node (lf 13624270987) (lf 117660831105102) (lf 13624270987) (lf 13624270987)) (node (lf 97318524510351) (lf 117653516173352) (lf 97318524510351) (lf 97318524510351)) (node (lf 46734814781461) (lf 16376332404) (lf 46734814781461) (lf 46734814781461)) (lf 3252619)) (node (node (lf 97316510998665) (lf 819734302253563920) (lf 97316510998665) (lf 97316510998665)) (node (lf 1107986675685277862) (lf 1008923970718318676) (lf 1107986675685277862) (lf 1107986675685277862)) (node (lf 6241820701) (lf 1098997069622706246) (lf 6241820701) (lf 6241820701)) (lf 3195205)) (node (node (lf 6715326495144419672198) (lf 8265042148516679974936) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 1630279) (lf 792724803009429512) (lf 1630279) (lf 1630279)) (lf 7315693605) (lf 3449251))) (node (node (node (lf 4764803079) (lf 86866653634590) (lf 4764803079) (lf 4764803079)) (node (lf 127005875364007) (lf 7896017198347805163550) (lf 127005875364007) (lf 127005875364007)) (node (lf 8707800064226900869260) (lf 127554489745446) (lf 8707800064226900869260) (lf 8707800064226900869260)) (lf 16309182643)) (node (node (lf 112709673787525) (lf 684626313432203280) (lf 112709673787525) (lf 112709673787525)) (node (lf 3691421747) (lf 8264961095818015064110) (lf 3691421747) (lf 3691421747)) (node (lf 122610110881943) (lf 792724804888477732) (lf 122610110881943) (lf 122610110881943)) (lf 3244301)) (node (node (lf 7748434236364146507923) (lf 5829873772398985314328) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 12416639129) (lf 13154607172) (lf 12416639129) (lf 12416639129)) (lf 1843423) (lf 3490125)) (node (node (lf 119307280507029) (lf 711654508668895260) (lf 119307280507029) (lf 119307280507029)) (node (lf 57729259987013) (lf 140751984984072) (lf 57729259987013) (lf 57729259987013)) (lf 7047274567) (lf 878287698908119056))) (node (node (node (lf 13356032135) (lf 98961281417251) (lf 13356032135) (lf 13356032135)) (node (lf 57728185999369) (lf 86867056377886) (lf 57728185999369) (lf 57728185999369)) (node (lf 5436465229) (lf 108863999754296) (lf 5436465229) (lf 5436465229)) (lf 16577880279)) (node (node (lf 43432789794827) (lf 6420178585559972954128) (lf 43432789794827) (lf 43432789794827)) (node (lf 101716973740197) (lf 8265042163909842763828) (lf 101716973740197) (lf 101716973740197)) (node (lf 123159866687688) (lf 7231952430489609371686) (lf 123159866687688) (lf 123159866687688)) (lf 3408159)) (node (node (lf 6641530511650192507012) (lf 711652309242986520) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 11946770586) (lf 118758262923300) (lf 11946770586) (lf 11946770586)) (lf 141302345474265) (lf 3490135)) (node (node (lf 1302683) (lf 783712102304301084) (lf 1302683) (lf 1302683)) (node (lf 128107668906183) (lf 14496677902) (lf 128107668906183) (lf 128107668906183)) (lf 1908841) (lf 702645109250031640)))) (node (node (node (node (lf 1335443) (lf 85766403588124) (lf 1335443) (lf 1335443)) (node (lf 122056462254230) (lf 8265042150715703230492) (lf 122056462254230) (lf 122056462254230)) (node (lf 15772246155) (lf 17181081620) (lf 15772246155) (lf 15772246155)) (lf 893029)) (node (node (lf 110511187435657) (lf 112163272900684) (lf 110511187435657) (lf 110511187435657)) (node (lf 129754184630412) (lf 918834384642424872) (lf 129754184630412) (lf 129754184630412)) (node (lf 123159329734856) (lf 135253218738246) (lf 123159329734856) (lf 123159329734856)) (lf 17249001711)) (node (node (lf 44531361898505) (lf 7527055287578597376016) (lf 44531361898505) (lf 44531361898505)) (node (lf 93696104703966975552176150) (lf 918844280784126024) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 1826971) (lf 8707908139066776682552) (lf 1826971) (lf 1826971)) (lf 3506485)) (node (node (lf 100615985504407) (lf 7527082313574408159256) (lf 100615985504407) (lf 100615985504407)) (node (lf 1728707) (lf 101164197019656) (lf 1728707) (lf 1728707)) (lf 1925315) (lf 3375473))) (node (node (node (lf 11074084997) (lf 963877533110681628) (lf 11074084997) (lf 11074084997)) (node (lf 15369412773) (lf 963857187447570462) (lf 15369412773) (lf 15369412773)) (node (lf 130305886871693) (lf 91270471270436) (lf 130305886871693) (lf 130305886871693)) (lf 1657385143260479568)) (node (node (lf 15944059559941) (lf 123151745450051) (lf 15944059559941) (lf 15944059559941)) (node (lf 131403519221903) (lf 1008923970718318632) (lf 131403519221903) (lf 131403519221903)) (node (lf 12544308438262509879316) (lf 130857453863016) (lf 12544308438262509879316) (lf 12544308438262509879316)) (lf 3350935)) (node (node (lf 792713258540826760) (lf 900799095949033488) (lf 792713258540826760) (lf 792713258540826760)) (node (lf 1515577) (lf 828747552714588168) (lf 1515577) (lf 1515577)) (lf 15101305037) (lf 3342661)) (node (node (lf 7896026205551489900678) (lf 963853888912998424) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 98530627489893313900199942) (lf 1044931879700856840) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (lf 15906709733) (lf 3219847))) (node (node (node (lf 2617434119) (lf 1008893184392585246) (lf 2617434119) (lf 2617434119)) (node (lf 1035923583015338118) (lf 819741998834958366) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 44535523106831) (lf 12349472824) (lf 44535523106831) (lf 44535523106831)) (lf 958517)) (node (node (lf 10537246853) (lf 5829873768000938803216) (lf 10537246853) (lf 10537246853)) (node (lf 16308936883) (lf 7896125293534955274286) (lf 16308936883) (lf 16308936883)) (node (lf 135804116164759) (lf 9002758795676143108132) (lf 135804116164759) (lf 135804116164759)) (lf 3457297)) (node (node (lf 29139004497941) (lf 6715317487938654404632) (lf 29139004497941) (lf 29139004497941)) (node (lf 499763) (lf 13959913552) (lf 499763) (lf 499763)) (lf 1826975) (lf 3457359)) (node (node (lf 101715094446217) (lf 810733698323644444) (lf 101715094446217) (lf 101715094446217)) (node (lf 57729259986953) (lf 11812306956) (lf 57729259986953) (lf 57729259986953)) (lf 7986798663) (lf 878297594512916496))) (node (node (node (lf 13745036271621) (lf 963869282075697204) (lf 13745036271621) (lf 13745036271621)) (node (lf 7181033515) (lf 1008893184392724510) (lf 7181033515) (lf 7181033515)) (node (lf 44535523123217) (lf 129754720993336) (lf 44535523123217) (lf 44535523123217)) (lf 16577650871)) (node (node (lf 87420906365067) (lf 7526983229984559317008) (lf 87420906365067) (lf 87420906365067)) (node (lf 101716973625493) (lf 8265060178308352278580) (lf 101716973625493) (lf 101716973625493)) (node (lf 1008925627905540248) (lf 1044953871946678310) (lf 1008925627905540248) (lf 1008925627905540248)) (lf 3522847)) (node (node (lf 810733704834072708) (lf 783709901133512728) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 4228309039) (lf 101166882185272) (lf 4228309039) (lf 4228309039)) (lf 1013431976714764496) (lf 3440987)) (node (node (lf 10478164980977407000588) (lf 6715425576528734748700) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 128107668906181) (lf 17181032462) (lf 128107668906181) (lf 128107668906181)) (lf 860233) (lf 783709901133471768))))) (node (node (node (node (node (lf 1138821) (lf 918841536568459288) (lf 1138821) (lf 1138821)) (node (lf 120956816408724) (lf 7896017197248293535772) (lf 120956816408724) (lf 120956816408724)) (node (lf 128107668906121) (lf 1153035863346249742) (lf 128107668906121) (lf 128107668906121)) (lf 128108541542600)) (node (node (lf 79791760533807327459983364) (lf 1008913531129298998) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 11879669925) (lf 918829986595848232) (lf 11879669925) (lf 11879669925)) (node (lf 44535388905489) (lf 114362363281476) (lf 44535388905489) (lf 44535388905489)) (lf 7852597305)) (node (node (lf 96217938911371) (lf 783705503087001616) (lf 96217938911371) (lf 96217938911371)) (node (lf 1098979476296319140) (lf 1008905279020630068) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 761883) (lf 118759605272632) (lf 761883) (lf 761883)) (lf 3326245)) (node (node (lf 47830836387863) (lf 83568521183256) (lf 47830836387863) (lf 47830836387863)) (node (lf 17181376688) (lf 1099005862830047336) (lf 17181376688) (lf 17181376688)) (lf 106994141370981130044981282) (lf 3408225))) (node (node (node (lf 1409359877) (lf 819740898585133084) (lf 1409359877) (lf 1409359877)) (node (lf 352291) (lf 963856087936253980) (lf 352291) (lf 352291)) (node (lf 44535388872717) (lf 11812388886) (lf 44535388872717) (lf 44535388872717)) (lf 1957999)) (node (node (lf 900803498022609030) (lf 1008918477656555596) (lf 900803498022609030) (lf 900803498022609030)) (node (lf 11142112669538808283150) (lf 963880277192015912) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 5839167571) (lf 130855843250256) (lf 5839167571) (lf 5839167571)) (lf 17181819102)) (node (node (lf 1225023080250834952) (lf 7527082309176361648144) (lf 1225023080250834952) (lf 1225023080250834952)) (node (lf 101717107859607) (lf 112155823816780) (lf 101717107859607) (lf 101717107859607)) (node (lf 1810525) (lf 1153030369411907652) (lf 1810525) (lf 1810525)) (lf 3522871)) (node (node (lf 100615985488019) (lf 7527091320773662916632) (lf 100615985488019) (lf 100615985488019)) (node (lf 112713432342661) (lf 127552476479496) (lf 112713432342661) (lf 112713432342661)) (lf 8929278100447367282850) (lf 3539313))) (node (node (node (lf 11074183301) (lf 878297595452440606) (lf 11074183301) (lf 11074183301)) (node (lf 56628003282983) (lf 783713201815928862) (lf 56628003282983) (lf 56628003282983)) (node (lf 121510062301325) (lf 135250937036836) (lf 121510062301325) (lf 121510062301325)) (lf 7852679251)) (node (node (lf 9731940491) (lf 5829855753602429288464) (lf 9731940491) (lf 9731940491)) (node (lf 1071953480082866342) (lf 7896017207143898185774) (lf 1071953480082866342) (lf 1071953480082866342)) (node (lf 12618104422856248672278) (lf 135255768875116) (lf 12618104422856248672278) (lf 12618104422856248672278)) (lf 3547567)) (node (node (lf 5570224147) (lf 8265060158517142978576) (lf 5570224147) (lf 5570224147)) (node (lf 3825655833) (lf 10403086356) (lf 3825655833) (lf 3825655833)) (lf 6510338135) (lf 3342663)) (node (node (lf 31337759285257) (lf 711654505716105244) (lf 31337759285257) (lf 31337759285257)) (node (lf 1035945575462789314) (lf 972885280778911752) (lf 1035945575462789314) (lf 1035945575462789314)) (lf 15906676933) (lf 3473789))) (node (node (node (lf 11208302727) (lf 810743593928343587) (lf 11208302727) (lf 11208302727)) (node (lf 57727112241189) (lf 900806792530427934) (lf 57727112241189) (lf 57727112241189)) (node (lf 100949364581849158054887438) (lf 15570698344) (lf 100949364581849158054887438) (lf 100949364581849158054887438)) (lf 16443654324)) (node (node (lf 1171471) (lf 7379400270195359711248) (lf 1171471) (lf 1171471)) (node (lf 31339638464533) (lf 1008901980485746734) (lf 31339638464533) (lf 31339638464533)) (node (lf 9076770979996205891734) (lf 1044953871812460580) (lf 9076770979996205891734) (lf 9076770979996205891734)) (lf 3375389)) (node (node (lf 86321931657363) (lf 8264843990133075312664) (lf 86321931657363) (lf 86321931657363)) (node (lf 516123) (lf 15973179502) (lf 516123) (lf 516123)) (lf 1585320401457348688) (lf 3424597)) (node (node (lf 972861642219094152) (lf 85767544438812) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 12101532530700077023300) (lf 17181016076) (lf 12101532530700077023300) (lf 12101532530700077023300)) (lf 15638257831) (lf 79170072240144)))) (node (node (node (node (lf 1138823) (lf 83568521404440) (lf 1138823) (lf 1138823)) (node (lf 10551816850382935736334) (lf 819740899323330588) (lf 10551816850382935736334) (lf 10551816850382935736334)) (node (lf 8560262138234951729288) (lf 1153055654555844622) (lf 8560262138234951729288) (lf 8560262138234951729288)) (lf 16040960235)) (node (node (lf 79791760605869320014209028) (lf 109964249645128) (lf 79791760605869320014209028) (lf 79791760605869320014209028)) (node (lf 15906201765) (lf 819754091852234792) (lf 15906201765) (lf 15906201765)) (node (lf 6510223433) (lf 134153572876356) (lf 6510223433) (lf 6510223433)) (lf 206716105719864)) (node (node (lf 783705509597364358) (lf 79170072018960) (lf 783705509597364358) (lf 783705509597364358)) (node (lf 1499191) (lf 8265042165009354391606) (lf 1499191) (lf 1499191)) (node (lf 12765570287955020955674) (lf 1098992670099800144) (lf 12765570287955020955674) (lf 12765570287955020955674)) (lf 3457321)) (node (node (lf 47830836371463) (lf 7379481339386699038744) (lf 47830836371463) (lf 47830836371463)) (node (lf 565315) (lf 792714907404632072) (lf 565315) (lf 565315)) (lf 1876163) (lf 3514795))) (node (node (node (lf 2483134469) (lf 918820090991370268) (lf 2483134469) (lf 2483134469)) (node (lf 1400995) (lf 783713199668396062) (lf 1400995) (lf 1400995)) (node (lf 100344237589254090412032012) (lf 14496743446) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (lf 16040943791)) (node (node (lf 9597722763) (lf 13086916686) (lf 9597722763) (lf 9597722763)) (node (lf 11142328850567594819598) (lf 963882476215304232) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 16309182611) (lf 15571026024) (lf 16309182611) (lf 16309182611)) (lf 3187075)) (node (node (lf 97316511015049) (lf 8264952072126085890064) (lf 97316511015049) (lf 97316511015049)) (node (lf 135801968418967) (lf 8265105227498765598796) (lf 135801968418967) (lf 135801968418967)) (node (lf 6510321693) (lf 1098997069488488516) (lf 6510321693) (lf 6510321693)) (lf 3350935)) (node (node (lf 118208171532423) (lf 900803493592891416) (lf 118208171532423) (lf 118208171532423)) (node (lf 8412634141899923931268) (lf 792723703497785352) (lf 8412634141899923931268) (lf 8412634141899923931268)) (lf 7047258149) (lf 3375481))) (node (node (node (lf 1006706695) (lf 900827138461597726) (lf 1006706695) (lf 1006706695)) (node (lf 88859811084653856798556166) (lf 7527082316872943042590) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 130306960629901) (lf 108862791794726) (lf 130306960629901) (lf 130306960629901)) (lf 16443662515)) (node (node (lf 13758472331) (lf 6715299469142098378768) (lf 13758472331) (lf 13758472331)) (node (lf 11879702673) (lf 819750794927980590) (lf 11879702673) (lf 11879702673)) (node (lf 135804250415315) (lf 135256305746036) (lf 135804250415315) (lf 135804250415315)) (lf 3293449)) (node (node (lf 12013723795) (lf 963849490866536464) (lf 12013723795) (lf 12013723795)) (node (lf 3825541145) (lf 1441947) (lf 3825541145) (lf 3825541145)) (lf 6376054815) (lf 3391821)) (node (node (lf 1261038683667202056) (lf 7379409283991684235292) (lf 1261038683667202056) (lf 1261038683667202056)) (node (lf 1035945575395639430) (lf 8560181037701221892104) (lf 1035945575395639430) (lf 1035945575395639430)) (lf 15369543845) (lf 13086916643))) (node (node (node (lf 13355835527) (lf 963865983540641827) (lf 13355835527) (lf 13355835527)) (node (lf 31338833158153) (lf 918821191039942686) (lf 31338833158153) (lf 31338833158153)) (node (lf 1712209) (lf 16510222454) (lf 1712209) (lf 1712209)) (lf 7986896983)) (node (node (lf 43432789811215) (lf 7895909104260166680592) (lf 43432789811215) (lf 43432789811215)) (node (lf 93091568025198314593337380) (lf 8264961099116549947444) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 123709622509721) (lf 936845490657034278) (lf 123709622509721) (lf 123709622509721)) (lf 3490077)) (node (node (lf 99516339658901) (lf 6715326495137909162008) (lf 99516339658901) (lf 99516339658901)) (node (lf 1466539) (lf 2097307) (lf 1466539) (lf 1466539)) (lf 141302345490649) (lf 3408215)) (node (node (lf 237595) (lf 6715398554930970476572) (lf 237595) (lf 237595)) (node (lf 119311039013063) (lf 101164599672846) (lf 119311039013063) (lf 119311039013063)) (lf 16577781959) (lf 1008885487810928656)))) (node (node (node (node (lf 1204363) (lf 711654507528044572) (lf 1204363) (lf 1204363)) (node (lf 86441664369572064459407374) (lf 900805692616146972) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 7181295691) (lf 129752305074196) (lf 7181295691) (lf 7181295691)) (lf 1071986469458493610)) (node (node (lf 84122371432581) (lf 963880284506996808) (lf 84122371432581) (lf 84122371432581)) (node (lf 15906152589) (lf 98961684070440) (lf 15906152589) (lf 15906152589)) (node (lf 114912724066449) (lf 14497136710) (lf 114912724066449) (lf 114912724066449)) (lf 208914994659388)) (node (node (lf 1187857) (lf 6641611572038928285712) (lf 1187857) (lf 1187857)) (node (lf 93694038668630720082395158) (lf 1008906378532208694) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 1810587) (lf 1099005864239333480) (lf 1810587) (lf 1810587)) (lf 3506479)) (node (node (lf 100615582834835) (lf 7895990173451506008088) (lf 100615582834835) (lf 100615582834835)) (node (lf 1614019) (lf 90169080578056) (lf 1614019) (lf 1614019)) (lf 1892547) (lf 3309923))) (node (node (node (lf 4630814725) (lf 85767544659996) (lf 4630814725) (lf 4630814725)) (node (lf 88255274414891845003001860) (lf 918821190502776862) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 130306155323595) (lf 135249997512726) (lf 130306155323595) (lf 130306155323595)) (lf 7449976913)) (node (node (lf 7453250302387237781643) (lf 123151745400899) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 131403519221931) (lf 123151745400872) (lf 131403519221931) (lf 131403519221931)) (node (lf 64327135043605) (lf 16510550134) (lf 64327135043605) (lf 64327135043605)) (lf 3260675)) (node (node (lf 114908697043081) (lf 7896026197850478526480) (lf 114908697043081) (lf 114908697043081)) (node (lf 1107986675685277846) (lf 10402988040) (lf 1107986675685277846) (lf 1107986675685277846)) (node (lf 761933) (lf 140751985573968) (lf 761933) (lf 761933)) (lf 3227973)) (node (node (lf 7895918115861830975622) (lf 918817892102406168) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 47834058006599) (lf 972868788104249352) (lf 47834058006599) (lf 47834058006599)) (lf 7852564549) (lf 3506553))) (node (node (node (lf 1543626759) (lf 107212987547678) (lf 1543626759) (lf 1543626759)) (node (lf 127005338427527) (lf 8264952079822667284510) (lf 127005338427527) (lf 127005338427527)) (node (lf 8707854107422429315212) (lf 134151559610406) (lf 8707854107422429315212) (lf 8707854107422429315212)) (lf 2007157)) (node (node (lf 10537279629) (lf 684626313834856464) (lf 10537279629) (lf 10537279629)) (node (lf 7717937171) (lf 900815588623450158) (lf 7717937171) (lf 7717937171)) (node (lf 135804250415303) (lf 6789149506826970382372) (lf 135804250415303) (lf 135804250415303)) (lf 3244303)) (node (node (lf 1220629) (lf 702645107438092312) (lf 1220629) (lf 1220629)) (node (lf 12416622745) (lf 13288128539) (lf 12416622745) (lf 12416622745)) (lf 15101321375) (lf 3539277)) (node (node (lf 101715094462601) (lf 7895918118056491204636) (lf 101715094462601) (lf 101715094462601)) (node (lf 40136939708425) (lf 9003056017858387312648) (lf 40136939708425) (lf 40136939708425)) (lf 7047274535) (lf 711647910458277904))) (node (node (node (lf 7305658333200028598407) (lf 98961281540148) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 10920940896786378440712) (lf 963857187447881758) (lf 10920940896786378440712) (lf 10920940896786378440712)) (node (lf 44535523155985) (lf 114361557975096) (lf 44535523155985) (lf 44535523155985)) (lf 16577880247)) (node (node (lf 43432789794823) (lf 6641539514444890226704) (lf 43432789794823) (lf 43432789794823)) (node (lf 101716973740181) (lf 918833285265195060) (lf 101716973740181) (lf 101716973740181)) (node (lf 1008925627905540248) (lf 8560118003799113007142) (lf 1008925627905540248) (lf 1008925627905540248)) (lf 3440927)) (node (node (lf 702645114753925252) (lf 711652309645639704) (lf 702645114753925252) (lf 702645114753925252)) (node (lf 4094074909) (lf 828753601303609382) (lf 4094074909) (lf 4094074909)) (lf 141302345474257) (lf 3539287)) (node (node (lf 1269907) (lf 783712102706954268) (lf 1269907) (lf 1269907)) (node (lf 119310502125705) (lf 127552879132686) (lf 119310502125705) (lf 119310502125705)) (lf 860263) (lf 878287699444989976)))) (node (node (node (node (lf 1597587) (lf 107212853018652) (lf 1597587) (lf 1597587)) (node (lf 122056462254222) (lf 918820091125661724) (lf 122056462254222) (lf 122056462254222)) (node (lf 1053954476615417994) (lf 118759068172308) (lf 1053954476615417994) (lf 1053954476615417994)) (lf 893005)) (node (node (lf 684626317392527492) (lf 112155823800387) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 129753781928076) (lf 963870381587218472) (lf 129753781928076) (lf 129753781928076)) (node (lf 114912656949392) (lf 17181491270) (lf 114912656949392) (lf 114912656949392)) (lf 17248936159)) (node (node (lf 44531361882121) (lf 783705505637187600) (lf 44531361882121) (lf 44531361882121)) (node (lf 93696104730989123407757334) (lf 8265060189303468556360) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 1728715) (lf 7674737355146901635140) (lf 1728715) (lf 1728715)) (lf 3522869)) (node (node (lf 118208171548823) (lf 810731501045317656) (lf 118208171548823) (lf 118208171548823)) (node (lf 97926681079912863791333380) (lf 107761266884616) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (lf 1925283) (lf 3408241))) (node (node (node (lf 13221568645) (lf 1008892084880957468) (lf 13221568645) (lf 13221568645)) (node (lf 1026919682161262724) (lf 1008893184392364062) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 121510062301381) (lf 11812503588) (lf 121510062301381) (lf 121510062301381)) (lf 202317522370664)) (node (node (lf 42333143965709) (lf 123158389325908) (lf 42333143965709) (lf 42333143965709)) (node (lf 96218744414351) (lf 6715425586424339398702) (lf 96218744414351) (lf 96218744414351)) (node (lf 1761367) (lf 134155988795496) (lf 1761367) (lf 1761367)) (lf 3416479)) (node (node (lf 936845489248256140) (lf 8265042144118633463824) (lf 936845489248256140) (lf 936845489248256140)) (node (lf 31339772813353) (lf 1044920334828765192) (lf 31339772813353) (lf 31339772813353)) (lf 15101304989) (lf 3162439)) (node (node (lf 7896026205551422750854) (lf 1008889885857792024) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 98531217785703672605851654) (lf 1071953477465128968) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (lf 16443580645) (lf 3375485))) (node (node (node (lf 4764917767) (lf 95668450738216) (lf 4764917767) (lf 4764917767)) (node (lf 1035927981061849222) (lf 819741999237611550) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 43435743043599) (lf 13154779204) (lf 43435743043599) (lf 43435743043599)) (lf 7852433461)) (node (node (lf 112710479093893) (lf 702640709391581200) (lf 112710479093893) (lf 112710479093893)) (node (lf 12282388627) (lf 8265060175009817395246) (lf 12282388627) (lf 12282388627)) (node (lf 135804116066455) (lf 1044931881579905060) (lf 135804116066455) (lf 135804116066455)) (lf 3522833)) (node (node (lf 46731190542357) (lf 7379400274593406222360) (lf 46731190542357) (lf 46731190542357)) (node (lf 499755) (lf 1769499) (lf 499755) (lf 499755)) (lf 1843297) (lf 3490127)) (node (node (lf 119307280490633) (lf 819740897712603164) (lf 119307280490633) (lf 119307280490633)) (node (lf 57729796874309) (lf 114358605185036) (lf 57729796874309) (lf 57729796874309)) (lf 6912794663) (lf 810737552788455440))) (node (node (node (lf 22541666230281) (lf 1008905279020490804) (lf 22541666230281) (lf 22541666230281)) (node (lf 1433771) (lf 8265105202209998159902) (lf 1433771) (lf 1433771)) (node (lf 6510223439) (lf 130854232637496) (lf 6510223439) (lf 6510223439)) (lf 1112522164304265398)) (node (node (lf 96216999387275) (lf 711647911196475408) (lf 96216999387275) (lf 96216999387275)) (node (lf 134702591025317) (lf 98961684283444) (lf 134702591025317) (lf 134702591025317)) (node (lf 123159866572952) (lf 8707908129171172032550) (lf 123159866572952) (lf 123159866572952)) (lf 3178789)) (node (node (lf 810733705035423876) (lf 810731499300388888) (lf 810733705035423876) (lf 810733705035423876)) (node (lf 4228309023) (lf 14496956571) (lf 4228309023) (lf 4228309023)) (lf 1153045214564942040) (lf 3473755)) (node (node (lf 10478164998020038606868) (lf 7379508363183486566428) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 119310502109321) (lf 1098975075632054286) (lf 119310502109321) (lf 119310502109321)) (lf 860201) (lf 810731499300347928))))))
set_option maxRecDepth 524288 in
private def p25815 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x19ae3358e4d188a09bc63d4e4d84e609d4620466b974e2e741388b968ccf19ac2c68666841303341044e4b892a14f422c4e498c961992723c32506e939160a481b69c871d3c3e1875a9c83120c249848d165508d6111802f046938fe0a4817a9c7b02bc0874e3b815e042a71ccd7f06ea194c1714e0786da381c3df4e378d56160a6d6c10f050202bc14f4585872e14f41d9421d9b5a08722c1c5850a22160a396c36d0e621cb2391c7b50e4538d614d82a105020392719c0af01c938c6057810c887710ec6864e2f85ee05d2716c22f050200823b3c0550ecd38ae15186329c53004c2d34e278bbe0efe1c883be9c4b0e4403083c09c470b641ba4e21809205da70fc22d0bda169a70ec7090d9505460a884d10961386e32e865b1255386604487018e0234463de86cc96fb1a7c292476787220efc044873f8e7e1eec36547038022005c08646d584fe0b1235ac47f0926243a226c4b90f8a10f63da87668877343c3408d1086e70e5c1ff803f07610bfe2e28625084210f4226869d0876386c33586630b2a2d041b98b6d0d0a1ad414c82ff16f91ad6172829316ba2d2c0178e190e061ad436a8e1d018202b431982bd168538760fc81f5022e046c08f8b43166e0af4031810a9c3717143268b629c33088c01785af0471385e1fe86028c9b1784302443d8b8a189421e8dfd0c9a0a2c1ba864f8c9e198a70ac9e508fe27aa709c5ff18f5381e3e687288c9b1714312843d1bfa193413f8e068f83088c6c982388d7f1f0435f87870ac9384633987b38f8a1a34360c6c10f65383e3e086bf0f6238362ff86909c17090c6784e098a5a1a4a703c6630b2a18ca702c6910f62380e35f87c10d250e7e1c7839e9c031eec39f4dff987e319c1338c4a9bfb145c29184528c9b10f432682989bf7088c11a464d8b8a0dd432782fb0cc9113e03280a0887b1a7c2e28625052a10f42278b4f0c991a561bc86949bf30e3c2d683df073d37de6b0863288971714331443b8b8a10ec225869f0c9b149432686629beb0b9c2d78033046d37ce13f80b3021537c60a481769bdf15743534ded8ab219f43524deb83e20dfc0c282129bd307c41c080f90429379e0fa821c9b9315546e44de584fe0b2c1644dd58a6e187c6a44dc98d561a9a630c54f03e2061c108817f898e366437b417982f200240bf40a9845600f42e682ff047d029e0548005014d313e02483ac8d671b34358c0030d661ac2612c613083d137626e8524879f01cc1e74b4985960e12372c7b50dc90f3e1cc84df0bde0f3a130c5c30c0d044e028805300aa013c026811317e230ac6308c4f057208b46f08c9904c217c464e868518ea0c9c12c42619bc232641168de304c231d4198868519390f262d782348227045c0288053009e01341cc83c916922fa46128c27057217cc08983cf0ab608721e4c11f00a6013c02683c918c62fcc62882b90be637846d38de319460cc463b868519550f2608b8053009e01346ea83c90be637246f38de517e9379e2f98dc905722fd26f1c22d1bc537261cc8dc89bab312c2f98dd49bcb369c2f98399022606c41e74de3864e097a6f0c22d0bce097215fc0b3057e042a6efc5bf0c09377617083749bb70b6419a4dd9809205ea6ebc14903750f260268c5307320f226eacdbd07de31926e9c4410941374613f82988e771e0c39d4dcf8f7a1c026e6c64b0cfd0f2626c83ef0791372e1f885e51b79372626c83ef0799371e0a583748e0f011c181817a8d7b1af438340b783f202da159c2b306e937161cc83c89b7b0e641e54db1873236f2363c6fd0ace1b1c3c846f39b621bca6e1c6c30df137063ac87be9b7f09842f685f10d5136f62f983ca9b7717c412f4db9829e06d26dbc149036936d624a857c9b6714fc1044db18f9a1e126d7c3750ca619fa6d6c14f06e936ae1cc83ce9b5336742b34d9583e636526d3c22d0be60982061c0c30e6e36963d686d48f3707cc10447598f9a1d6239cc1650e721b863cd86e09b47192c331471f8d8e1c7a6d0c7bd0e69367e2f9825e8edb1f343b6475d8dd21e1a361c6c30eb936766a287869b371db43e687be8eeb1e3c3ba4d998d821dc26cbc7750f1e1c926cac5410411364e39d87830e091bbe2a086ee9b2307d40fc810c9b1f19741bc86969b1b1c6c3da87c48c1b09fc163460b8c1616243064d8b8d8a1f226c4c0b90c3235f26c3c07f17351e8636187a09b0b35146bbc3771aed360e1ab83849b03037c1044d7f845e08c41ba4d7d84fe0a726bdc5ff0c8535e61338c468d931b24390831a9aef14ec32e86969aeb196c5524d738d861b7409146e98f861ba26b8c66d0c4e1aa210fc109043d35be1cd839d0a4935b625384bc9ad7129c2634d6981c208ec14f4d6785ea35826b2cd470c89358e16c8d6184fe0dd26afc1ef0a7607fa6aec16f040d356e1218c4a9ab30b5418d4d578a761a5a6aac1f5033a08726a9c5bf0c0535462e583b08f271bfc384c7bb0e110446088800f02251c6636387188d5f1abc3c985868e2b1e8c38a4d4f855a1e74388c7cd0e2135360a480209a9707d410f4d498c821a646a3c79f1a8b1f0c3e04d438f9a1bca37dc78f0df5350605c829c8a0b141423446ef83e6038c10446c58d8a1bba69fc47f1a7b15242b34d3b8b36164c0fa821d033e067433f420783e6081a2b5c41908a115a62b585010ad1) (q (ReplayFast.packedGroup 6 0x3b0a76ec06d1db93d1617282369c5738ac1274f438b2a3a3a7a0c39f1e7f39547134f278b9e3c9a792c0471e493aae2dd8eaa9e7b156c6a54f3b800a08fa79cc5c30c993cde2e7804b1de53cd612e8d631cc13cce3b784c29e63173c02583b29e5f02c46124f2d8056022a795c4d907da1e8a794c04706063c0a793c04b0761134e21a843f099b134c26685249aa301246a84f258b8616e617e823e85d30ba42dc4f238b760e7a2dcc5b9046d36fe2dd8dbe9e43170c3024f1f8832185a78ec2d9066d3c6e0358dac9e33176c1274f178802182a78ac5e507ea1822789c133021d097e12f85891e2308fc787c2f51e153c362f9825c9e170a1c1ba4f098b86399a783c6ad0da71b4c060444f83b2113a782c03d01450b9e01a82e7046d017602e831104a13c0e2e6823e9e0314442724eff81b6115277ec19902a93bee03281d701493be601e80671de91af639e86bd046d3bde032809e9deb179c2e18ef39cc209746b1823e9de3173c11f4eef807e028a776cdcf068208da775c067013d3ba6210849e9dcf018c04f4ee582de3b8e2a082069dc30af40874edf857a04aa755c0371d5608da762c5d704da093a22cc6cd1b9e37ea22ac4550a2a116273bc7091cee399400b8ec49cef177c03087091cee093a759c1491d66391276ec2c30dc112be257865302a93b6e1aa83849db3159476bc6b70f0d3b5616c83049da7164c3124ed18bc239b2767c5bd0c993b362ff88f29bf310946fc49858bfe2612765c32303753a0602e8e809d9317ac6d54ec78aba352a762c30f03751eee01887ba9d8716dc1d04ec183120f0275fc2d9060d3af622e8aa29d770b6c0aa4eb580ce028a758c0670f513a3620d80b69c5f1ae43864dbf884e0e7a6c0c5d5077d1f3671384d589aa39923e1c5bd0c051eee2138df88f6b031401047ab8aae352a3d4c2bb0dc317b412e40038dc2000a3d1c5f307991e66297856485ff183c17f4797845a36fa3c7c0391d691e360318eb08f0701847464781829638ba1e4c223079107fe0f781fe841f07c4107421583e20852398c5411b0108e61118238846f088c11b420183de0802101c1ef040507f60f781fc87470e3c1d1421783e2085a109c1f1042508460f88210849b089412643c187220f02127c225049d0ef61c883bc8e4f1cc439346fd8e621bf2378c7310de11b7e39886de8ebf1e3c3c647558f1e1d7a397c78f0ea91aee39786ba8da31cbc36846b98f061ae23a2c7830e891d4e3d187528e971e8c3a5470f8f461c3a36ec7a30db91c6e3da871a8d6f1f0c35b436d8f860db23a7c7c30e9d1dfe3e6877e8e571f3439547218f9a1c82356c7bb0d5919263d586488eff1ea432445878f32161a3bec7970b0d143e3c0850e8ef71df428747798efe143a395c7790a1d1ade3bd850e86db1cac1b640038d6e000a356c6ad00051ae635c80028d771aec0014e9180b63a42732c0611cc908d62da823482a30e740a84e2780c2389a612c39b184937a62a88de88f5b09c43d64c4f872e313a6f1c0711bc50afe03682be9b6707cc6d9415583ee055212ec22d04b9096e116825a883f0e6c20f420583e60812105c1f3041508fe115823e84b308b412c43ad872e0eb21d9c39707650f361cc83cc85c708c417144b1873a12c2110c1f50441086e0fa821a9aaf0dec6ab43af872e0eba1d5c397075536ee0388dba9d3f17bc74f4e6380e2398a73ec06d1cf9369e03a8da69d7300842cb825c9d6f06540104eb5826a027a759c0fd00413ac6097809e9d5f04bc72d4ead80d236f62f58dbc9d570b940bd4e8184d63a02754c32106e93a9e04f8ea5800e043a6ddc22d066236ea194c22d065217c412d425f845a097c12e8321056508262a08208878f17bc1e347658f861d921d0c38f0741094611282509d0308942eb8e809d4717a47364d9f845a367a3b8c50f0ee21ed43be4d9f864e367a750c06f1b553a660ee8e989ca301cc7284e9f873201cc26f83cc9d3b005c08a4e9b83be3a6601d80a49cbb170472e4e9787a2180a74ac5550b011ca63e6872906d9385e2e08e16811f178c0474e93880e182a748c5d908c20efa747c59b0c653a361888e649d17077c01d80a087970e642f283f907953a261168d9e8e87074405243b1872e0ec236bc2a5077e03ee07d86d70e853a1e3028e858b1618ca047c08f0cfd3a0e2f18dde8dc71eec3714e818622094217bc2f706e939fe1928e569ca317941cc83f51ca139f615c8de09cf7165c2cc80209cf30c8c1ba4e778546043a26ac4d50e8939d626d81ba9ce7156435347bd834a07aa196c32d06e91e563de87950b0d39c61fe860a825702bc095810e811f1634302408d8b7a1812000c08d0002023a737c38f00560e82736c60f0c65375e0e98dd69cbb0e5c72e4e6b8bc61812274c4e90c4934462de8e668e6b344439a4e5d80923972734c5bf1ccf179c3024e65844a177c1284e638bce378a730c22d04bd397e2ae86a49cbb0ff41d84e5b83c6029a72cc55d1bcd395e14483749cab36843a04e538cfe17a46e444d58f061c32268c4d509a21492274c59b0cc5139e273851909d136c603a8db086e7172c1b94d51872e35426fac08b0d9f1e0c36747ad844637d236bc7ad0dad394626c83cc9c9f002400281b49c9b00140db4d9f80ea367a1e3c4d7078d06f663c81c7182506e60de80110371) (ReplayFast.packedGroup 6 0xdc17646bd806e2d2a176cec305da1af25bbc5df00c21c247154b75806e3c8c21084e896e700dc2dd8dfa967f179c59f4b71802a38a25a5c39f1b2637ea59fc5bd1d2d0b9e17381c71bea1c1259dc5bb1ea50b9e2dd82e68dc71b8c466815f11c51b8e0b181611189064e37f86e303251d9e22e876687d716b41cf43af87d60eba59ccda90d31008e5a7802316c908e603682388f1b1e3459f8b3b04d62cf259bcb4b16722cec1318b3c8047008c28e8293166e2d1e2de8ecf168339ac3544b37968e2cda3c6c78d16812d2e5a5826f04d22dc25a5cb7704ca2dca5a3cb4b04e62d8a5a0cb8104da2dda3c6c27504d22dea303c1a503d108e60fc81f50572042a01fc1d1013d008e11c80231a222d32011c02316a2098c01f45d98bb209c41358b708bb32dcc1338b768473008c5a88b6304e200fe5bf8b4a8047008c0f18b6080471764011803f007a00e401d8b4f0f1a162c2c9862116822d2c5aa85bb16ea2d742138b4704721c1439d8f230f760f443038b62968f2d1c17282ed1ebe2da25bac13b16ea029a3c6c5d9000a2d3c01e878d20c60e0c7d2825d014e2d2c5b084071709418e3c68589014e176401c803f0c4a37f45bac40316c11e361688b4e8bb32dfc5a785d9013e39ec3c682cd0c0a39ec12e90708f1b07dc0fc90628bb341cc05383d1169e1e345ba806716fe41c4767829516ba01a403385d91682046c5a1507380ce2dfc049860b20e32d2c5c2cb4d04ce2d8a5bfc293169d2de62f4863296eb2dd409d8b4e96eb029c04f8403080a019c5bc8b7505262dfa5bacb7504ce2e12380c7010f591e4e3c98dfa877f0f5c1df506f826e00e4051506d8b7600dc70cce191bf541ae15e8110800309d40e28000a0d30994044505f83ee07e482f506780e20c9c12c5065800a045236bc53b06f61a622eccb4316822d645b38b4d015a116c2ec805b0dad3c3603a8f0c82cb14ec34c400380060592831c58f0b220082830c4050c151f0e2f387c2a0bf08ac01e80208bbb17741e0505d8bc61aa21d5c3fb08820eaa1e0c05507810c0e181817c9c3f183c70f43af8b8e0eba82dc23b05310ebe22083ae9cf707dc0fc8e7a9b7b0fbc6de50598af21272698c54b1a613ae61168eb8a0af061c1084f378be601d479b46138c26149282ac52f1f11414e0d481af0041414627f84e6a09f0e5c1cd8450a09b14ac7fd504b80fe049a824c55b0362379a334c5950b1219a2823c19d0435411623290438d861dca0cfc55b033e379a820c1ad043540fe0778481207b085481dc6f30ad140e62b48123206f1b7c3c850358a3e146c2724d31842a34a6379856497a334a45e883d71a6140ce1a78e0ca06305bc186502f80de13aa816c5590d49405e33e9016a057068c0f550299a8a3dea2bec55309de15f2813c6ab203540962f8825aa04714b46c750218cc20bc280fc2d306e9407623f893a9f9314fc10386ab0aaa3f241c4501b86ae0e2280cc06d04b13fde7fb87c4a02f069419b50158aaa15fa50bc47f142d404e0b782049edf0ab47b784689f47055c7d150118a6e1a62807c14d0ca212c2806c6530295402e3d98d56a013189c6e44e958d563a52803c0b9200d1bee37d82ac8e2f01c412c46fb8df61c5a6c6cd8d05dd401e0ab8204a00b0b541a082eea007197434a50018a5215827ffc0d91b293ff60ab84bc9ff710542184ff98cb61a327fbc43d09793fd635c877c9fe7187c34c4ff18f5e1a3a7f7c7cb1ef53fb632e8fc69fd71d7c3db4fe981ae08140b3816d1eca145404880211c5a3edc09780b69fcf1f243af8fe5891215827f0c0d31fc13f8e13f82cd05913f8606380209fbf0b641844fdd8b8e0ec27edc71f0ed53f663308fae9faf14cc3468f6d0d2d3f5630f84150d321cbe397842c9fa7036c0a14fd1882a10b27e7c5ff0d1d3f2e29f8fca9f9b187c2164fcb9b66081c02080cb02ce00827e4c1e10afd3f1e16a8faf86f23eba7e2c37f0a9e0644339821706361c8e39186f69f8717b412d4fc18a6e1a5a7dfc26519e13ef6129810305893eee378876a9f7314fc7b24fb781ae081414e829902da3ec27dac55101f2085a7d9c2991f63172411f4faf85e21c6c3e286968c8b17fc3224fad891a187c7d5cd650d253ea61bd853b0c321a627d3c16f06113e96165838a9f47195c184431984860c627d0c0d704093e7e2a984ef0afd3e7620a84689f3717fc3454f9980da00827cbc61f0d253d762c68f5c9f2b127c2c14f938cb619745794c01822230027c8c75f0ac13e3e2998d8e86030c043334f8d8aae355238ec2d11f01080e1bc866102c60bc438e871b0d8a1f14101869b01723e2e30c829c9f1305740ff4f879a8a363a7c2c30b1f070dbc14d4f818d560e2a7bfc5330cb61a5a7bec50b08613dee32d8d569d1f394c2f48e8e9ef310f425c4f77859e0e2a7bac53f040d3dce0c4831a9ee3179c12d4f6f8e321d827b6c6c10f891cbe39787c89ed71f147b4c6c10d213d9e3e3875308613d9606b879a9ec70a647b0c2830c493d7e2e286651ebb166c3124f5b86a20e126e2c0731b893d661aa83889eaf1b7437c4f5583a239127a9c1c705ce1c040004d4d80d6353274ec5df049d052e0a582e2837f01ac74e81be9ea300a43668f4f9b9e0f227a6c08b022600027a0c483091a3d027a5c5550d493d260378dbc9e8f17841304ec3896e))) (q (q (ReplayFast.packedGroup 6 0x3aae3788fee814707a40f284f100c6028c6efc0070215364e5318ad501da045c8a38a6315aa0e04076820f199609a48774ccb8df21b740928483162d32f61a290ee98ff44d45264b518336045c8898aa1147e31fc4c48185068e30a45f7806b1b722d4263fc19b2226429437a86f91a8a1b7463f89eb1ef62aea63fc6ef20262ac405c8d9295d3393c77b479f8f3e09bc1348c3c8f3f2e641318b968f3b1e741358269174d1e7662a82751731066e08b81f503360b641998eab036244a4341c2d9220a0cd41c4867b0d3a35fc1ba828705160c1c27c86831bbe19aa341c86520fe16fc6588cb30c6a32ba0cdc1172292067c0cd8ae915aa2c6c2ae90ed1bce352c50985ff0302039c3418c7b162e18b463f8ecf0c9a08f478d4683962e18b4241854d1af61e743cf87590eda35142348d570a1a1a0c2634ae9833e44d457483450bfe19cc641808f18f5066e54691492036045c0cd90ed221627aa0cdc19f157a2a845468865203607d408b86730aba43b46f389eb033606541bd853b02e20b7455b862d0906352430c8f1b047a0bec65e86a9199e19343438cc0997b1a7433f8ccb0bc61a1c65e5149822e452c4cc8a8d15aa01fc1a191491739452e8a5914f226a26b403f834f173944d61219134a29f0e244c48aa1068e442c4f586ef15622aec30f865b18fa13a4640510b8aba07d408b837b0a762adc84e862d09060dd463f8d490d3a18646418f1b047a0bec3268c810d0231ea851c37b03f6428c6c5910aa29b39b46d6514b822e45268a4912900ca0b6c04f81bb000e156c84d514984363a9e0318ea6a28f04445f5512980ca44a404f514584e230f2775ceeb225308ec8945143847605cc182423984722d0a8a0c06d00e22fa289fc6270d4d44f603281ba8f4f1b7409246df824a190c36f87a6a2771e3411e8604a20301c43d4417186ea44040b88e2c96a32d445f7837500d637ca715c23d1c5544e616482c50bda44de0338e60a26b0d1462651339dc6038c17e8298a263037414c512f8a6e10a434c512da04a369c12c807109cd44ae0c28c26a177357c6ab8157217544a601d8304a24f0dbc18550a78cfa1aa230bc117214d148e2918616a24b18c431790bea243120c8905123891a2cba890d09101de35ca88fc5fd0d2143461a9819d85b2067475583370be2434288ec631058e446e2f89086a23317fc633511795ce090c58c47978aba1e5a877c11721dd4456313866d210d444e54680ed147d43b62ae90eca223076c6f3510f83460f14273451f8a26147c22b510d84624302885d011156144267208c62a20f1a646c58e289b133514374853b1c52362434c510585060dd275bc19b1d6d440e03180a2a2030dd4182823b1c5935ce6b986f8a1ff0e0410a50fd83ee0b6c6b050c98212432287dc23b02e20c32630c4a718c13f5e32d8fd6a1f30d1c5f750f781da0e0483d50d19d560674868825ca1eb1c9c3e550f397de406462650f184863132877c11121422fba876d0e9202543ae1438306a1d3352c057909a9f4f0b640b78fa721cf0c1411e86630b2a19dc19a833721cb01c412e50e38aba3552870c5430a49437e3318308a1bb42741ba50db82d605cc01050d98aa237aa86bd0531bcd4356307829aa1a7106c84d50d180da086a3cbc79700da3b1a742c5891d09433e1ba82830c6543364e2819112f5432e1b78306a193041c01050c7935a2c6c0c38a62a18b14dc29d8a24a18705bc50950c185b6008285fcd611afe0b742d346fb9bd20e0437d50bd9b161a6285dc657061541fe33d907e843f15042e58207043e082485cc16b004142de16382c9216b01b47304c5798aa31643408c56a167047c5ee50b196e2169c857c01b021d42b61ba82f5053142ae16e8374a15316342c4867ea14f04448508bfca14b2a3455b8de9147d3c6e6f38f1b1a9542868508ae301de2932851cab1063e27aa850c0ed01e229e284fc281021d4276140909b9bce352c035810ea133027c2065097802e06ea224c449094142565cd8c4b2127019c12c4d6784fe2d3c6b3829885530da4154509181de154410a508f99261af4624508d84760a82845c29b21130bd41ba50878aba1aa2105c54101c6082c842c2fd0541420e31885a6a1030bd414f507f8cee169a83ec0f117d93c7e1418f1ea0f7153c10a507981c60a7283bc185041d41d60c8854f0425359630f848d1aca404630f9010a0e70e942e84f4189223d027f4cf991fd140fe2a4903ea0e314a425e50638a8e35aa1dfc055077d4136239904ca0af153c82b4f8986ee3e227a6c0251e993b860998ee09b7f00bc6df4ecb829e3b2a714c37b1c513d56099906a9e4700dc7914e9d80c23a72761c0351d853cae0328f548e6301cc79543c787320f1a2e5c1f30e61087e0fa821e8767172c1d947a380ea1e8a7f2c52b1fc93e8e1bd853b0dd235140ff8fa31aad4116299815f06f607fa18fc539063d3e6606b90128f33151c3cc417f82fe084a7c1c2151eae0492001c0ad005a000a7a9c54f030e084a762c2d107153aae0ce83329d2f0b1c16480af1f3138ae7c183069c5314ec1004df58cba0bba6c9c48d02450c7e05f8200863b0c7c1b1831c970b1534253904509892e060298ec496ff373c75543b380920eca5bdc065029207440dd44e98b8a13a21d5c5c707552d2e03581148d7b16ec35e42ed8b76) (ReplayFast.packedGroup 6 0x1c8e0c8854f06361c8c10950f380c6043a877c2790e5143b61658386a1bb1f243628f88a1870024008809ea17f14ec7d74f03853a0a6c0218f0297f32fe463d50bb823a2e6a85cc5c7081d420e3179082a14b38c403780630819428e0028176a1430b24163806d1c610af6763838b057a37ba84fc5ff1efe196c7b550958a06131a848c5c30b7e0c3282fc189030a29fa7abcf57041d164e2cd85930cfd1ee639387b885831a74160505d845e08b41634ff58ab21aa2160c2c1066935ce07784831ae63e9a7f7c1ad034e00827dfcf7300e20b127d3c37f21213dce16482c50bda39825ccc11f19592e5e5d38b9904ce2e5a79ac005021d3c6e2ae909a9dd719cc7b94e3d895a149271dc2410665229e37281c88b9707cc2a085cb041242e410345cd914e22ac010424b860a17341844249849609247fa4e1180d606d26f9c34f00fe073a6efc54d0eb21db4234850d098d36e62128f229b27057c77b4d91869e07326c3c55b0362088237dc62d0df5359e1c08d430e2208541568545227d33b633984a70322131a359c6b301151e763ce8b9d189a09b463d4cdf8bc2417266ac0f10245332e25684e2997b19cc253817f8a9e05fa630c53518c12ef671d80051c652ebe5d78cdf1f7e2ef25d7cbaf04da09cc66a4c6182be07fa5fcc26718992fa614883049797018c03382c4976b12846314baf975e099c5da4b95847644c25b1c345069e26b218fc0ed04af090c1a290f284730dec18f421986f6357a051c239014609fc16582192266045c250910884332d8c11c821901460b2c08b8b950bda095c6f28e311acd2e5605182cb022e08e41a8821904fe398485b8015172a2d3c8924b63814608641658b629777378c85a821a96c707d413f911d1ac63cd485a8071043521961ea8bca843308e41a883570432028c16580a304fe0b1430681170c5e18c4432801500d62d8c5dd823d1bfe023414d4bbb969e42fa5b1c117147e2a844c48b63156e06143778483094230b25cac005001e08f414d82990c4603925b1ca3f154227ac55b837f06f642446c486f490cb09fc0868d911c62006c14c823d2249086611c80a304fe0b2c1628107021207d4306911d21fa35846bf908b05ea02346ff886504322d9c01042399692028a10cc27f10ca27ac89290a3047a188c14d40a3814608e410c824106ae0d448498259203201c43cb8b95212a2fb488980ed00fe25ea58dc37b21751c4e1bd853b220d0a3e1478374843308e4051821916360d441ab8b6318c21c4c0318bed222603b46ad8a6296c701940358bba96370d441ab811717d22c6c5b18299054237cc5fc8c6195aa26648958a4c97f32d045f68ecf1bfe444a5b1c1171c7619ec5b18b95951a2b544cc8a4d00fe06145ca4b1b86ae0d445f481170476027c58d87138e262624550912b147d2fa608b8e4f036a027c00b810b17772c6c5b1c71322262fb210cc21910e7157434147139ab6361c4d646839bce01ac6a5421983ea028c11c83510d060d5c08b871304322d9c6bf83751c5a05ac102887316ce1a0c5b14b6782e603741024b638502414c5a8c4f918c92d3604f867b0076081210cc0a3022e08645a6821b10e6427c14c4b4d84321c4c0fa80a304720d443418357067a045c5a88d7f06ea2d8c0048b4c96c70a04716905302920c2c32b8c4b173630fc1328aa113d62af47088d5696a3045c04f867b00120a645a6c1bb0ab6427210cc71303ea028c11c83510d0608ec17e83751c5a08640aa85191bcd086610c8ec69683312c5f682a518d52c6e5468d871331086610c81170e2607d486e4713814608e41a88357022e0dbc16d82f505321c4c439ce3d04351c4e08b81bb0ab643a2341c873110e356c432467b8072027a2f8c34f0be119de33183068be301fc5dd452380ca06d2198c64d16810c56121834519d90afe1b7829884730e14051c0a3022e0e0c5b78f0f0c2e066e7638e5f033615740358de6833737bc2f4914c82e308f42df83068147028c0b8819b05b208b408b838904720cdc2f8869d04ba005403382bf060e39a433542bf85b208f4143829320fe148c1ba423985b201c41988de10f520974354851d06ea0a1c11c8eeb0cd508e62cb82d9047219ac11d82871cf60dd211cc1d1060a0a1c82f837483370b6408b8a8d0336444c51f8381048208e41ba827905160afc1538bf90e26187c7d18ab10dde27aa0cdc55d1bce352c1988edd210d05c60518241204a406412c807102e2066c12d85e7212643bc8508b8b04ea2fda0cdd113154243cc5f4831517f505c63cb80a3822e066c0518b1b07120b6419983350d3a19ec33b86830342065c5a6887110e605c42ff81f916c6008430285bf21f51a0e16c83350cfa19ec19991290d0644ec59b4b4d85b20ccc0d08197169a05c41ba858f050e198c8654b4d83f22d345b3810b054a2d0a58dc0a305b20ccc0c083350cda066c5469113147e0e0410786f50cfa2af47d189eb1f4e26246308aba8147066c5a880a3022e2c6c56a8a63135a03b403f834f17de2e7463fc0631bbe027a58dc117068a31fc6268243133201fc0c28b9d185201946dc91288d47181432685e30d45028e5a8819b022e32f456a8a6301da364c0c091470bfe298c56a80ed022e3c6c0f280a300f22c6c66590f6814707a405184f10c162fda78dc157222e430c77bc37b1abe)) (q (ReplayFast.packedGroup 6 0x364c44951178af22dbc8e8484fa22e47348e7884f03ea47448e551cf8aa2223a8e6d04f0a7a472e44c8549111d445e88b846f2396473c8e891cd113147462b685731add473e23791cd113215e45b751cd8a7615948c987870dd2086425b8892a397472c88bc53b072e413c29e8899222e15928e5d1cb113215e48e451cb88de464c32d8892a09f0e6c1cb904f08a6186405c8712a3930e5c64946118c1e184416451c782c205744f3497f952e27740af897ea38b019c74c51c3809e04741f28088a38301448e04ec18e12380476082509c3301540148e18a38300a40e2826f011546fe1658d88a34f16cc8d351bd995e32841ec8c96a37734341388d049e7f0f4c79f8db8a37317fc2fe8aa8a36f1aac2bf51b583c6029201fc065007d2f6e1f9813b17b546ce02d845d1b01469e01891a696f70c3c25f8b7a804f015401381c7011546c6861817a8b73011c2dc51af8276029a18bc225062d3cb602881c51e5946b60158df8a3571cfc1de46b18b5a0f8c737418383061ac226ac4d518990c0e0258302a353009408f8088a34f10ac1cf4f2d87c63cb26e2c4d91b893c160338f04a34b1bc411c417d82ee406c0be51a38912187c59c4c3d972e09cc1368c3c98c3057c4538c60a343124c076903d8a9640f28cfc54b167146760af821923371d743cc50cf8aae379a1d0c02b0b660e823e0c5bb0f8141a66b090ce8e87019401d87429c4b00a48344c4d8bbe3892620cc41189a09945ce47c18f820e8a8ccc19b128d465e033825ca14700448515195830a0dfc66c508186de42028c9c53b0ac236746ab51178f0e1ba46a28e290dae02e488b44238bfe0d1434843618cb614dc253854720021e143c387651a8a12e434b869306c2108c39551918aba3b1c6f381952191463e320918d8f421e2a3bac7750f6d462e2a385648df703e437d4ff79f1e19847fb516580da378279dc25b04b2162479d4ced8a9e33b2104c1f3041143161bf9164a0bb14b4862505586ee41527a8c02918853ace1368f50840714cc1014e7780d639da74bd05d1d2d2dd62e28b749c5701ac7594b398a5a2ce2690c5bf1c550b6e26c8d2082d305a416d48398cb620e286fc0ed21bd35067d18e2906de350285dd0bb11e943fe07690fe9a4301cc1e646f38de6159a5e9c3e512152f366dd84e0978f34845e38bcd17a5462612182b0a2ff08ac8bf518781660dd28c2c36f05b242da8c1cb9b18ce09b4625518183ea388a696cfa30f0d34866908d2d07ae34ca8bfc22f05352f361ea8bcc9a430f741f18d2085b712b416d5127a21a0c24183822b21b53bf62a586c70421035606a802085b70b6c77e4d298a9634a410850bb923241d44904e9f994632a43438c7697f32fe4620410b800e00140854cfda10e3a7c6f34bdf80760c2a5c5c54b1b512e265c58b8917be04645d14b89823604745c44bdb80d23c12379c6f304252e2e5f98bdb023e2e2a673cbed2176318a66cc54b1a52084a5dbd0a91b452ec66738bb104ce09cc5db4bb1976209b466c4ce799ce2f4c1328cfca167318c8598b9a9c6b170c2df8e3505420a6c0209126a2fb196c70450c19afe43041ba517b8b2a16243314677845608c42d185910ced45e62b386f30429437e1c08d3086330df418c464b985e2e940e18c1284970c24325824b21bd45de3af8568a12f151c2615063801e425a6cdcd9b20c545962a78191042d425684a8d8ea2b30a740238fb082cb0dec3748d451c52059405c9158a17f197485f41a18342094c19c50c786ea0c84162505fa0be431a5b8c65d22c90b9e01582e6803300645b885a6a2eb01ac0db50cda2e6384282fd05f219945be06e816d040931c61e887cc865f0cbc8b7419b833631c25eecbdd173604645f64f35800e3cd289ec1d71bcd39ce00380050219185e861913c864b00f404f419b83360a1c16583250c2e028c5b783750ca60b8c004823f0b12162c33f8b791ce50c960cd828707120b2c5b78375064a185e72f8616a2e7005c008810a8337066c165861683370b2c08b819aa2e3098c6214b7196e2006c085516f829e45b632982e2a2d71bd47d3472386fe1c8a154c243068a0aa418c516984b2424c03881e4a2cf07bc0f889d8a1af156c86b420f830a083a8a7c60b198543c60ae914e867f0cfc87851658cb62c1a869c66719a1146e28d90d28d370de434d51639a8a404220cc41916f1458614c860f0b9218926fac2331be9457e067829e80330064009810a8c5718ac8aec5f70c8538ee339868c854f0da41698e3b054d456e00b8011021d456630c82a0a2af0dec88351558caa12b4171515385aa0bba8a8c01701c93ebe330853302c23eba7c5c2791f15453e0b08a2aa29b0de4808514ba216362c7c750dd85be0cda717c53b21b90c5e1c8831685830dbc160431780c238bc74e420f86fe1c846a18317041e090407382c4914f229c3754d5f86f6357a8a4c40309f9451e69d8b78a27f0b141208316a2771724157513384fe35f414d913180860d962e1823e855f00f411f42ab855e0d94155512b8b7e18142ca8664a253170c15051178c321152889cd850de9437686e8d769abf1ba46a28d5f05d6355a810c1632041442e1bb853502c607fa7ecc53b02c63f626c4c37b1b11442630c864482eb00ec0ba51078472362c808507586fe41d287dd0251f861aa2778c04b1de1) (ReplayFast.packedGroup 6 0x37a4411c0a110452f161ee8bc4982b3b5c2b14be39bbe1e142b04b698ea61e2a5aec0b920992d66259872a96ab11cc2b348639aaa218a40cc0a11031230e2b088bf9f0e1e1a45cc1f30a8235ba45ac351071122be23a84151ecd22ae29a865f1ad922968858fbb0979226600f800d1131228632e8c6c81b30364229489981ae21060bd82048fe742141c24571814221042ce858f0fe63ffc31285711131227623a8ffa9133163c2d08663198a196c45f47f38fe60b9405088410b3a163c2d086650cba1bbc31285711989224e2508ca8910f0d441c3486d8c66421a432c01f002a0cac73a48638b2e16840cf867e8e470b541a086730e4520f68b1878690730b641a8830886670b641a88332905b1d742b448078fee20f40c388189007028441647ed975a099462d479f8f3e3102228c39b072e114414a84528f9f14742bf47c1821a37921cec1f307391e9e1658d7c8e731aac80a472f85aa3f62379c55309c51abe31282a08c131444103460382520a822e6c399192e0f442cb858f0c120e5c65783d5191116962ac85248aef00dc3e045718c3e22aa2b7c54b06fe1bca25bc0a11069113e1688384885716742c7842b0a821894227858f0b42198a227ccb1196a187c8e644098c0a1022215c0a10b3a163c89780c3092e1894418861f1961030e2d2859d0b2e163c2d080c321620b2c63243a39a7e1e9c3c540c3814204dc1e88397094210842238445191232c45f08bf5006202b406191a685d711fc41a4137814216742c7813705d614f429f86251062187c652830d88ea20d2175c0a105d6225a09bc30d026e0284175839d10590c3605082eb092a0c341ce8830861b028417584950b3a163c312861f06190e7629f8896861b0e8c66442eb83e6163c2d088390cc62da209bc399026d02861cc830d014204de09b82eb16c22d641e9862885d70bac1cd839d074610ac2b785750a4910ae1cc84b723790e8e1cd839d0ae215dc29242eb8b9a18a465c4137872e324c5aa88871911028618683d107320e5c30184b70142321464583dd173e322409b85690f0e35146ab82eb03c61a1c63942eb802a0034052413781420e5c1cc8c85061a180c25b8c8b07ba2e7c643889d0fe604ec62f40a1861a180c25b83d1002a1abc1eb83d5194632bc5d3872f18f6028405c81371c523a2c37486f1182a1e1c3e585691aae0bac3f940a1861a1abc1ea8603096e0f4465783d7174e1cbc63d8015001a2f8c018842b0f9e3a2c22780a1182a30c40e0814507461e1c2b488a48747224c6af873907451f3e1868603096e1abc1ea83d7174e328c09d8c66874735144498d570b6e0e8a215c59d0b1e1084215862519751cbe00a800d23691abe18684b707a20e6400a800d19320f8c5d08c970d5e46d463a46af8b1e1684331830d073212dc64c86871935180e186860307320e5c3578c8507b2322a357c3d307be3262301c4b7061917361cc839719260f4c64f44b787a2165c2c7860286db0f8c432422991320862113c22704520db225ac381234110a629d872f0dad0e363d0863c861b0e3421488bf100e0c3425a8ef7117e163c2d084b70cc632a225ac38d085222fc8a587f3100e200c1bd853b03f607bc2ce858f003e0054006801b092e17342a188b90c4a1054808861f0f7e1f245b286c51ade08642a284b50e5510a618684290c53445c5ae8887195910a618688030852126c65044298d5e200c214862911411abe2d0858f0cc6196c65a4629a2ae1fb21c6c30d0ad2201c18687870f161ba46a288930f4238a46ab86d7234e16dc399861b115e1f3c1c686590d5e18a48ae480d8cb6464a403c30d101a201c2b4837b0f0e1e2c6a287a11efe22bc8df886d10c620563168d7a901b20348e483970ae215dc5aa8d6e900f0c3440188a5102a201a452c7f3113b452c45f481591720dec29d801f002a003400d84971faa1732406c397190d201e2c785a1072e22fc331865b1a5510a624a904e861b200c4038429061a474440a430d861a203445f48878aea15bc6b74429884222043e486c51c5210a42ce858f072e1894646488186f64042406c58f0b42198c1cb865b191d0c368e5853b061a11cc44e8787114a13c44578d9310190c3629d88870f0e1ec41868880910f1ba46a2846f072e221a403c46f0a760e5c6c58807102a22fc44087870dd23514443ce290dae02e430c8455111d22062b28549115d2056237904f1141201e6c5880311261e1c3d8830d8b1e168433191d1239611bc1bd853b072e3dfc6c987c90d8a38a405c88071bfa0c3427888150aca1524406430d9dee055c32d914b08de14ec1cc8015001a0e5c45291cf1102230c20685f50d221a2419e866d0ce60c344438ef51bb5229645a8564900f007c00a800d00361734403879909e222928e8d1cb08de13cc8278d93100d473e8a58d930fe6027440a512f872e0e64897504f8a7a413a3f9c7f3014622028e6c65b1141472e1cc846f072e44be20485970b1e181245ac5490a8e22d244ec37b0dd235148978e28911f11fc244889c9117222c239888e9b17109c21287129133362c36b48938dd2351410c84b71aad213e23f888e9007224c32d88030b1e16843318cb49007213c445880306f616742c786250c3e468c5b28899112e15d466448978aaa35ba401d1cd112e200c8e551cd8a9a223a401c4ef1006)))) (q (q (q (ReplayFast.packedGroup 6 0x3ab2124c22504910aa61be82a8854f0d8c1534eeb868e3baa7fbc37b20412cee1378b3a99fb157467e4d218b7a34827f7c5591bfa1a9269ecd3d0f093fa60c88c389af32dbc6bf4d339af2316266ac48119a9301607c862d08ea301233bc3570ced1f3e1db8d328a2f145c3e74fe19b3a462a7eac4ed0b0533ce2a58dea997b064465e4ce38a9614b42b24c3d8a9643fa425c65d10952f066718cf304ca2f023efc5990b2208b411586051bfd0cd65a78374846319743ef401d845a004c00e8231066a06ea5cbcc3d172e31541328c449f97167c2c886ef0c4a45fa434c4950af5214e24a8582908b214c42280ef10d13eee296918a90a703b407888529f3b04645d642c984fe0b240f9837505be0b8417580cb01ba00827c3c4751f393d9e247901c9dfb124c23f88d49deb11fc24489b690070b2440182c49de711fc59c4eeda37e1e1a76bce89109d3ae609290370acd3ade051893e81cb003c00280e4914f229c10c4d5983220d04339837f1ab10c2616c835306113a5e29986b69883155c6204e758a9a11f4726c3b708d538b60c38cd89c57041410d4e2585ee0d6270fc53f1b66362c1034dfd8cf219d42d34d8ba19e32c43d542eb84fe0baa6b7c27f1fc60b34175c2c51afa0bac14c4d5f8aaa1aac3524d4d96d210b269ecd431bd134ae29f9014914b14d40b188a499770f8425b479380520994029879304a132ce04d8095004132c605780410019326e30785eb0b4d323e6558bfb023a2eaa646d03d06b62ce2643c5290ac9000e10c80031c5131d625385470989310629e84990b0130c62f682bb1d52096a5e1ce230cfd2df621b8b7c801b00346a6497f801a464245cc00d21ad22660069126912f0034886488f801a4302445c00d21b521ae0068fee90cb003475b4863801a420a2e5c00d0b95087e006821e905300348644823801a449240cc00d20fd201e0068e969007003470f47f7801a3f2a3f4c00d20a51f760068fe08fb300347f447c1801a38aa3dac00d1c59169e00685a680430034010477187c236e2042c051038a02123b3c5d700a609bc014876704a21dc41a3808a8ee316bc77686cc8ecf014c2d7826f00521c2c3868dcf0d9e08dc1a6808a8e6b3acc22941318262440a34ac11d0ecd18a60238ef48b3b129c2cbc5331fed07460a481d100762dfa2c7c7bf0d2915c60338e9a896f36fc39a91a888a7014c7124451826a396a16dc5f305b50e6e2408d3c860b0dbc18240d5801a032406a4399801a03443da432da38e25fa175c00d0b92387a173c0091c9904de0829046821b10f43a840c38f0e02862498568803f156c06c401b8c6a2ce200ac26f05cd003600a800d0035005609b852d0ae1003600a82d10b3a165c2c7800d003e360c302823f1bfe200c06b8fff0d5d006e09b8571003602842a580c31031028600d80c301422062061c01505a216742c780d71ffe0e1444c82050c4a4212050c10d026e15c42b387851a86006c06187f7232a0cb407382eb0ab21aa433e80a110510cb60618de518610bae77e80a1100d043600a81370ae2223c7ff82ea8037005416883850186317c843855d0ee2379c432810d002a16742c78fff0c4a006a086c0c3096e208c3168cb28037005416883850b1e035c10285b90541005600d839b0029006e19686ef0c51005619681370ae2030c00a801b0fb231043f4810d1bca1f74229838120790cb619683990dde0e6e2ce858f002a006c763810f0c4a0b2c1cd8b4887330cb4061801b002a04346f281370ae231041cc86ef09422fcc653845119290cb63e08ec701861f040fa9087065a0054857432d8186165c00a827f109e0cb473047c18186005400d87c1026e15c44118819096e0e0481f485786a2376a00fc0c30b2e007c165827f072e42da00fc01f002a003400d8eb8909f0b2c30642a598b233341528bfa908f035c14c4835a2ee1f22418c3511e391fb63f68c488fab0d5c81847718186421c2ae88628c5302843ea42eb81420baa2d0c3d907ca2f0a230c6ef0c49114e22987dd01de211a229c0f901e21f62228c46110ae21ac07687e8885714cc25381611fed0e763b88d6a873707d42c7800d04fe0a6c845823e872f0d545a4430d81ce34c2096c51109d503660828d4a818702840968571018631040968571018611bc18682eb07360e5c06c430d825a15c444780c2825b030c237839d025a02841868830825b14f42288b4f112d030e2ce85970c5207cc1ce86330596030c0968d6f0d3e0e2a061c42b0b3a163c31280c3073a16742cb8633059607cc13f83750b4213fc2c7883508a5168600f85a11db6360c171483581ae0b4410282a10b720e1240fc6ef094104b60f9859d0b1e15042508625059a09fc2cb858f002a003414e829b025a3bcc16248038142207a229c5970b1e0e6400a800d072e114a314c0a1106a030c31486270a5a15242b0878b0f4235ec40f46d585963e02314c6290ae117368c7856888a7181484c442b87360e5c2a080e308a5102616586d481b3150406c40c38b9a10ac061884f1172200a061c42b08122d84061884f8d3e32e2061c497018635ba204cca10b2e163c1cc839708de102409b85710b9a213a215c1370ae2173421591cb111510ae6508b61026e127465c869f085635ba639c09d0939317e0828ec68fef02843fb4c4188fe124c3f44c31896e) (ReplayFast.packedGroup 6 0x2fec01c8067195600cc01783cb193900be0338cb7080e46d405280291836179c0f4802f080e354c667403380ce00cc0ec8cb680671e3c637402f800232441e98ec30e6638046378e911d623332014c029005e2eaa014ceef195600046488b6d00f200ac1f08029186e01440198c471e4a18a47948c8300da333c0e28c8f0b6e021c3668da1007f0e7c2128427198e0a5c5f24033805230dc7778cab006609446414033800232442dd83e1005609bc22c91c0805300a425f85e700e200cc6d58c9c80672db40388629188e398c64185e721ca016c0a4800119223bbc65583e1005601e411683b500aa32ec8298be517f6323c02080330112102c36681d516fd00be2b88cb680533bbc0008c9100523c946238cab007e45946f08f0d17f601340338c9d08ba2eac1eb83bd0e8236843b8802e807f32ac63782bb199a18dc017403399560474073800119220f8403c890b02821f0c15d8cc70c6e3332014c60b00522eac6418b6d07a200cc64e83f100ea3c34314805b188e39f40008c9117562fec647804f20d900ce1e88001192200a45d5802b1906179c1da8055006645946f090e504b62fec61b9041038a00fc6558c8f210900fe20081eb09ce265c4bc80f9137900ce73e8c8300522eac02d83d1007e00ca02dcb6d04de311c023836505f2358201fc401196d00ce5fd8bab00aa0004648802b1956323c22e91ab011100a611680670076378415180290e86052401f83d1080a0fe4010811701fe32ac64e80ab17f6016c22e80fb077900a62f3913716da3be46238c37066e00a41e8840507f232ac64e805f006639f45fd40338002324422e83bd0e8236846dc802f9a22331a014c03b045a019c2f3913705be00846f08eb501fe35ba000c033005200bc000907f1755000601980010053330472e8cb6800300bc11a8001195600a47988c468003047c62c814d193a00bc1e8807900660e940c18cab0052311c11185b900da01c46418bfb191e30dc7fd873f000100a608f8c59029a32742ea827300521a545fd806d0445060e11a802e823f00bc0c183a5049e00cc08f85b9188d047e759811e830709b40178cb707da0fec7988c9d1956060c623411f805e0f4403c82ff188e114c11a8cab023e323a17fcf11049f09b401783d119061d9c6378c4705fe093c181c29117c90bfe01986cb0e123a043438c37199e05241d986ef0605093e02983d1235232ac11ac3fb196d088e63782230f523332111ccb7075e00ba0a6c02f07da32da017c0331aa2333c34390af190600bc5d5814d18b2088c1ee90b084470bfc0198d511aea333a0a6c033029a078465b414d996e088c0178bab006601245b68c4f076216240a683dd07ca327465584d30799053601980491fba331c627802f1756014c2eb82ff16da2604886824f088610d421f814d17ca133411a8c9d0dfe3b040a48c36844700bc5d582ff006601240088223193a01bc1278c4f02ee32ac6478fff17a5093e0248c4f02ee110c21f879a8447004402985d700520bfc0198d51199e16ac1ee8981030632ac1118bfb00d630dc76086ff1e8a3762111c223121604645f28443093d088e08b8e188307175c014824e805f088c17f80330092471477d8e9903ba316461b804d00c601a40538bfb193a31bc1c891af026a32ac5f283d91ff61174056802f13021d040c187cc85ff00cc1b98c8305fe311c13982671756471462c42ff8b9e16e2019ce711982094464182ff00660dce13890ae806709446418e711982177c17f8033193a09446418cb71ce2330460d837317563c9c1ee80270e02311a17fc033193a09446418cb71ce2330460d83d107fe0fec5d58cab04ea015401386cb1c023604343845b199e334c66682ff0e6900ce65b83ed006642ba0c9cdc5186d00ce65b8251190639c4660803316f62eaa019c19304a2320c7388cc10ba6316401987668ba732dc1f68db0832709446418cb718de39c46608c1b16da17542eb85d3193a316466683ed1e6e1cc43d18eb10576311c61b84bf1756369c3d68051038605141878192875f0fec881425198de0e0c669424f823e1a545fd403387a239c46608267048232dc637805307ba0f9464e8cab0066001c00280451b7a2f9412886ff0e12093c1518f130549094665b823504a100ce1d78cc71ce233041338c1b00660f2437f8709049e0a8c2f58635199917ae2f586330b160ec2788cc6f0096173c5b68f10a21b18ec65551038c7232aa86dccab1ff62fea86bcdb118b143268c3810ea1830bfc66950b19b623272857cf27188d1a561ed8694a13318dc663508588ba46ac0434e719ce232da73ece7d18dd420e7348cce9ddf3c5c65b411f98de047c5f282950e6b18ec663411f9dde2eac1f2811f0e693bbe6378063025e3bbc83fc3ff196d2dee1b985df8d0e333a1d5ccab1d5a3332128c3ab198d07462ef806103a21c2c3a0825116f63132829c4b7002a2f943d9ccb1183502c60588439184915b6296865d0f66363a266c525099a15b427b504f801200140dd50478af2100427e503fa336415255ac5490a8e2ad281bca9313c6452c55650218c3e1c4a80ed1bb188535be16f82e10fba35ba7dbcf991f6d32f61bf8cbc9157058c455501583ea3582796c2751e590db61ef836c807f00ec01f4571880e15c27fdc3d923650abe2e182ae9e3f188478f4ead87e6)) (q (ReplayFast.packedGroup 6 0x40148027081e11bc6378c91175600ac5b586cd0d96368470086b107d601841e084210a621054253854d0ef2334c3d08579094204cc09c8bfb17ca3a448d3864080cf009c1f78cb680c317541df405f8c12379a02dc0b9027901460288dab09b230da014c02918dd0166312804f888a2df2014c015198200a4663910d009e009a014c02700b20a4c623805b199a3ac462c8029002a33040008c91007e009c02f8ccf05da32dc60d83f7193a3fec0e88bfb025e3964835405f8c1e0004648803f0b8a189421086bc80b7005466080270c720166655804f880632da01fc0150bfe3302017c0151982175c86b4027802a33040008c91004e2eac015802f1b420fac01f8cab084e37e4637804d810e2f9201fccb7004e2eac017801519820004648802b1b420fac210905919a500ce00a8cc1000232441498c4704e62dca017c02717560054660800119222db4385874118de00bc13a826d04e617e46418c59188e36c464e83bf007e33340198fc3050e3aa201fcb6d1d22116c5fd8cab057204cc0368ea504bd00be0178cb6806f014c0288c591b3e30da017c6cd000232440138bab0056334c01781c10116014c028805518b230dc16d8c9c8067005466082a305762e0462c402f8d9a00046488027175600ac00a8cc10bee00dc64e8033199a18e4655857909fa136461b8051005e0222019c0011922009c5d5802b002a33047a48bfb009e470c0448033195500de3a086cd000232440138bab005601541df83c1011212fc24184fd0af232aa01ac57919a5009e6378cb70002324400a8cc1004e31647588ccd007e18d46638037188e019c74d8c1b05da333c01a804d190500d601f8035193a078c75791af17f63af4655403f804e316400a8cc1007e311c1388c6f19063ac46668cb703c646bc881403f804e316463780379e0a00546608eb10276440c6664035a1ae009e00a8cc1004e311c01e803504d6320c01b8c9d00d202940f18cb6806f00046488027188e0054660803518de0a4c663803717ca469c3998e0104d6320c65b8e5b1d5e04ec86d4037802a330401a826b190631bc2288cb6806b009c623805f004e311c01e801519820004648863b18de32ac5ed813b026232744858bfb006a36848d38302806b018438587411d3a03c46c04027802a33040138c9d006a331c31d8635075500d665b80151982099c6378027193a01a401b803f199e1c2c1208e9b1836013464181e31d5e46bc5fd8059218200d2026c0151982000464887ad0e0a1cec5ba403f800232441768cb71d36306a01bc001192200dc00a8cc104ce3d3a014c001192200dc00a80291981009e6378001192200dc00a8cc104ce009c655813b009a0f22014c2671e9e1d02013cc6f0002324401b80151982099c2d68f41121604d40978be517f61eec72a8ffa802b00545d58e93196d00560008c91002a0f840138cb6802b00a462c80530002324465b8015188e09946378f17195612dc5f2803f199a016c78a8c9d08b63cfc043c295198d016e2de9098807f32dc0148c59002a311c78b8cab04ca000464885e11d9e1934663860b0b161dc41fa873316ee327200accb70b863c5464e801519063c9460d85c3005231640008c911e2e32ac3268ccd08b6389c3a086371b4218146638ec30b2a112c66740279e2e32aa00ac02918b2014c0008c9100562dac1348015188e00fc013870b0e1a36843678745011632dc0e081c7038a306c61b81491ca21c1c64e8ccf189a389c2db854d073e39bc20a853109660e7201fc015188e000464883d107ae32742f28260804f00a462c826900a60004648802b004e1ccc39e8e010da2022c0448cb70382071408b8087186e394464e8c4d097e39da013c015188e0004648802b004e327402d8c3700e6372c655803f0b66017e02f8cc6807f000401f8c9080b70054623802918b209a4029800119220c4402e824d0bb60a8c6668ed1198e469c5f2829118dd009e00a8c47005231641348053000232440158b6d0f063a7461b82a300b61d1c36880270116022465b8c1b0382045c023814902f60be40428087802a311c0148c5904d2014c03c8c8f006a10047a3408580d6432202dc02918b209a4732830f1d3a0a8c3c18c37189a389c25f805b198e3b441529087037d016e2a68001192200ac5b585b307420e7c2538531082a016a02fc29318dd016e3bd8d99098d00560148c5904d2000464880150d9a373c5b9403598b233341528f18802b00a462c80530002324401a8015183609a419e802b00f247040458089196e30dc0e081170292394464e805b1956323c829800b003a2dfc25f87411899016e0008c910b761004026823705d20b9466786691aa50136382873b1dd23c8a01ac02918b209a40008c9100560f441eb83e1193a32dc65585e51ca230dc6a98ccf05d21c143678cd3010a00ce2bc802f822e128a013c3d7004d00a67778cab005e00d40198c83175600a460d800119220f8459d8f09188d00d673e8c8e806700bc5d58e63186e01440008c9107c200cc0148c1b006a021c3668da11d86420a019c02f175600a460d81c70386320c7318c36805f00046488029183600d45b68ef9188e00bc5f28e7d17f602b48308cab084e046c6378eb1199a03046d287370c6e36fc59f8cc6805f019c01c8033005e04a475a8407196d00ce202906e805f) (ReplayFast.packedGroup 6 0x20ac23e8832875f11dc44643ab8d5632e21d0c753017210ba1cfc1ef106509d61ca839104e90e767638f4919f90e662a6888c871b14f48db4373871e0e547c78661089908b61168f3286230e3c1c8808107d10c0e2fe83e6849f0e3c1c9824e85ff0544103425b8cbe229211bc25b046e0c0c15c87ea84eb08b43b784c4846f0bfc181849b0a7608dc867818103de0e541c888ad0d56357c7ea866d117613242a6827485ff196c18182418a6a0e3c1ca82fe846f0c0c0f7825b04821f5c24d86ab1faa216442d82370a9a2152181c24104b60c0c3eb8fb9102d0c0e12d81310e3a1f4a17fc44d1ef5096e12d82fe84a314ec1c7839504a10bfe120838f072a0e443558d5f0cda0bfc74a85830a4e14fc41b84ed102e20ec867818109921db432d876309710bfe6af866d0d56090474a85830a7a13b418181811cb2216442882ff234a1daa181c39507220c0c17f889f117613243b786e904710c0e1ca83910ec61dac3b686f1099208e445142ff8a760e3c1ca865b09710be63b284ba84a3196c1289044857314ec1c783951ef6196c2264275845a1dba12dc49508de09041c7839304b6226c42a861f026210a4419425b9b92189c24a846f04820e441c9825b10a204c43d5882f01ce07bc29d84670eb61ba4116854d1146067c4029045113d096e237838f0726096c29c80bf085e1d4c3e3837b1fe5096e6e486270d5611bc120825b102e34ac1c7839107f60fbc693425b871e0e441c987ab01ce14dc30f84671c8610b2120c2b90936125423786ab048209d444d85511a56096a13ac2b9093611bc3558241071e0e4c29b82750aa21f9c30f842d0eae1bc411c82ed9a5620ca118c54f03e20e541c98e9704610ba630f88a284631dbc11842db8c321e9a164c53d10d10ae61208e36854b0a9423a84830fc50a9644d848d0fcd09d60f8838f072a0e4c29b872b0e9a3f32130c53d1b69097e33e84e684b7096c29d8537105d096e0f883950726143c3bc86f10d86096c44d87e7047220ca12dc3910726402423142519ef21baa127c61f085109060f884ed09e60904408880f0a9e08de2998236848313b41208765049e153c128852704be14dc12d889e84bf07c41ca83931d2d096e24a8e9484a3153c0f8822c849f0e3c1ca88bb049b196c29984b8848313b43b782410a0208c429988ba848313b412085510a9e22ca120c76f03e208c445d8237871e0e541c9865b046b3de43bd4231872a0e440c384c4802707d42ab90cf002615fa117c28d21110846077903b042108b61c983950d6d08ae1bd8b3884473e3c2cb87c90a121d7c643421fa0c22e920ecc2e50cba199c64041d1905a41120e3ceb715e906fe1c687c68327064c0df895f02c626c20dfc15d02c228620c9c9ff1336057c579418383b60cac1ac400b80163fba0a8c00b196105360058cb28283002c64d413b801637f209cc00b1b1504d600582c88263002c70f412f80160e6206ac00b01a90036005800c824f002c4bf411f801622e208dc00b111503ee005886a8183002c43240ad8016218a055c00b0b950296005821e813f002c414408980162062043c00b0fd1019e00587dc80c3002c3ec405d80161fda02ac00b0f81014e00585a68043002c010403f8a22379a005c03f00161f7a028c52d0a9211e4461404d892e050a01fc00b045e08ac01f8fcb053602e440d86190e2500fe005822f04560a6201bc12f1d8d002e168800a806b11fc8cf40338ebe34fa017ccc304ce316a015c52d073500662968da91f1d004e0a88524801735fc2d185910b3e0b2c2cc81f5003200ac009800b070621145a2400b83ea210c2cc8591045a168c11585d9001618144258665197d00ae16580130056168c2c8859f041a166400c80ed168635fa015c59f0b2208b4117822b1af20e0c01588710a5a124c2a585670f0e1e2c6a286dd10be1e7c03c812701720a7c30c86250dae1bbc410402b8d5635e2009c013070635e2009c5990b2208b42d1822b00261f6c6bf86050cca08c42ec8b8680271f6c005c22d0016004c1158d7f0cee027c59b402997fa3e745f340279d122f3200ecfc3204a1a8200ac23b112d00060008c91002a330400e83d107aa0f7c1f18c9d19562eac0138c6f1b622f6c6994027802a33040008c91003a0f8c5d583df19560f5464e8027188e2f6c637402784a2320c00e83d10002324400a8cc107be32ac1ea8c9d005e0f8c5d58069196e31bc6d8813b18b23a2c60d87ad0dfe1c2402e8192803b00046488015198200a45d58c6f006a32ac00e86cd1b4246b43dd804c803b00540008029004e00d4209840d195632445d5802b007e33048e18bfb00de00740298c590be6014200ec015004e00040148035081a104c5d58033190632446608f2d186e1364015803f1956470c5fd808b235207040e38be5003a1eca019c029175600540138001006a103463780371956330431c863b199a331c02a86cd1b9e00ca02ac015004e00040148035081a32ac6378c91175600ac01f80892352323c5f2806f1dbd00d60148bab00ce327402a803f0002324401580610116070400a8cc10baa021c3998e01078212fc013840f006a125427c4087802a33040148bab0002324401583eb084200d60148bab00ce327402a803f0002324401580610112045c00a8027081e00d42504061802a33040338c9d0baa))) (q (q (ReplayFast.packedGroup 6 0x1d4421e824d10b1030e11a80c310b2093432d843d0f8a382430f86ef10a10be629688351b1d030e29680c31b1e0bb63e4875f0141030e2ac852d071e0e4c0618683092621ec055889f0ad2187c6a640c3849a1d940614235821a08d429988bc846b043445e810d049a196c21e87c50d26187c37788a882d712b40d4816b1d7508c611a810d107e08c440b854b05d909d62a583aa846320cc118810d08fe20fa118c10d107e15a43c287591d8e039c419822d87220e4c2a4846482db04341ca8391046205b441f8547045a205c2ae8e591aaa060441384c504ea1ddc1b3836b0e4e19cc18d8345103908b60b681f105f2043441f854704620e541c98275030206444138355045a1cac33687bf1e3a363c412427582da0be4086883f0a8e09d217cc16d046b0434296883e82db08c4377823502da0ebc086838f0726081405c82f90fe222a4181839f085d0c0e08683bf11790be60b68205075e0c0c17c87e306c211cc3f342f9875e0be41d6848111350eb62a3839507260eb41de8850875b081c28883910726017c6a5818101ce2e1444d42f98a8e0be410243038a8e02e41c7839507220e4c3f5889f091610bc3a6876d0e5613140f8818106050e7e23b88b682db05bc086839f02da0ebc1c7839507220e4c2a38ed916be2d4c1d68b56873f0e7c45e43bd83e2305217cc48b071e0e4c05c82f8875f04342968537115108d611883bd075e149c28085070a5a357411a43af9f42059c0b68157071e0e541e084bb0ec61db40b7810d075e0e7e1cf887e875f05bc0b3816d02ae0e4463a8181075e0ecc10d43c190b20ecc76343bf8ea210f412643bd877a08c21d6c3ed07590ef67cc854f03e20eac11ac10d117a08d443f43b3820203f401043af872a21642cb884c875707c41c983950a5a3b621d0c09f04350e7e2998372846b0e3c1ca83930a66198411a424f81823962118c231021a204c296810d10260e441ca824f0cda425c6cc87890a8e158423f880a849f04344098547073e093c17687fa873f04344098547072a0e441c984c504ea1dcc0f886c30ff615748438d4b0c4e039c236880a8733040482042ed872a0e4c0f88ed8846308c42a384bf072a0e4c29682ed1db10c462968fe11b1d0c0e02f885885f315945b4842e846308c408688bc85db04341c7839116be2d5c1818b5284a3043442e847310a908c6118810d072a0e44176883f04a2205a176c10d05f20bb442e430387da13da17cc533097e04341ca839306e613e417c8b5f0a8e3b6217cc10d10fe04341c8839301461fc472c8fff1d8e22dc0c088a901ce11d45c242ed8a8e321c1de878684a3151c64387850eda1314127c1811cb108de121831c821b043411b824f04a220ec1cc82f884a30c0c08682371b92357c313866d04a20bb418883999f9213ea188cdc90c4e0c0c6af866d04a2093c41942ed849e1aac17642f9849e1aac0868d2b1075093e188839f049e14d41c7839505f20e621cfc24f021a057c0b18811204e21f21ccc399062204346e4862706061d6c45983910726119c2a880e71d8e216a1ccc311021a372431381ef0606093c1ca839107263a5c3ad846311650c46188854f049e14d40f783a086230c0c18887ab01ce093c1c883030726433c0c08b850a6a0e3c1ca8d5f0cda13243b787650976057c0b1880b204e21da188cdc91abe189c336825110a90c0e23783030a4e3a52181c10d046e0c0c44a846f1abe3a54336853f105607bc1cc822c860711bc74a853f0a7a0c0c188839f0a9a0e866af866d04590e7e29e848511350c4608688a308e222ca181c1ef105e11c41cf4251872a0e441c9854d08c6410c261422d872a0e44116424f9abe19b412888370a7607bc127902710f6043445d83950722199c32e830310b2153c1164303846e15541c8839d1f1a34d4442911106823462127c251106e1aac2aa8237021a13ec2bf85830a7a11bc127889e84a3043411b86ab1f9213ec695410d8756094408642b985a23d6a086c10d10b20eac277880f0722357c3558ded09b6135c44281851855043615c810c84a3433c26d8d5e821b08dc0868251105611ec41942519f720c0c086846f04a21f8c29e8e948607043411b83030a7e36cc10380b902ae0c44242889086230e3c1ca83930a6212ec3b487530c3e10ca181c10d046e20ac2388832821b08dc188810d106e20ac12687690e960c0a086c251071e0e541c9853f1b66081c05c81571f721fac298842f021a12ea181c38f07220c0a188c237071e0e4418887690e960e841d7830311110ebe1288237071e0e447ff83030fc10e8618887690e9608dc1c78391060620aa188c311049a20da188c2510622227c7ff87ea862314fc1038157071e0e5429984ba84a30eac27783b3075e0944188889f077e2012188c251075e0eac277838f07260e8440783110e921d3c1e088371b6602e429b842e87830e3c1c980bf0a7210ba1d0c53107421da412643a184a20ebc1d584ef071e0e4c3a58753062210bc05c80bf1b661fd2128c3af07660eac2778237071e0e4c4448801112214c4128824d10561da41d08db2875f08dc1d983c1075e22221e0c3b3090e11f444d43b3875608dc1d984ef112217f44078081022e029c3058ba687670ae437783ab09de08dc3fa882b07660efe1888749077b1d94126c38f072a09321d9c2370dde) (ReplayFast.packedGroup 6 0x14ec30f848d05da25e43d580e720120fa2176c0bf05d9004e1f280a500260d9e3558dc91abe18c487682cb04fe0d9c5a78e4686cf19fc3298334841309fc73c8b488027004c1b380a507d6044429e81ef0aaa37243558d5f0bd22de473683af092a15ec2b582091c2e0f646068c0b0c76301a1d7cdc90c4e1aac0f783af07b209421d7ca4b14d229dc07883ec8413364c53d401383de0d9c052801304120ebc3559157165238bc57d90ed059636241a886f51f4e2c4a104c1f50f56433c08491571c5e082457d401383de0d9c1f380a51b921aac6af8013075e03b40888b79168a162c30a85931c4639248ab83bf181d004e6af86ab1b92155c3d583ef21362de405a859b002615cc65c43ef8f56433c03581f51abe37242f486ab0b060e2c1c4832b1b9a3b2c0c18dd71e1e0c2a1f3d15715b90ebe8ab8a7086cf02940f7836707de275c51380ef090637243558d5f0c4e17a41d790ed04fe0f9c50d84951706391c6d743af83de289c24189d70aa227e41d789e887df0fac05243ed89220f9a1f5c7ab219e01ac29e8dc90d56357c74a838b07123b84195906286cf07bc51183eb13ae37243558d5f0c4e289c2a880ef06ce3e1c4fc8761059609fc87686fd169e391c6f58a1087d71eac0738dc90d56189c1f48fa513f10fa630f848d1baa19041af835b1a9d0f9e04085fd0dbd0f9605880a487b303b40778ae08797195c34942ed81da048c36c86db1a861d3c7be90fe841343f46b181ba83a3152451340a583de02941e5416d8cce32d2052c16d03ea07bc0e8855d05da124c1048965137a27042a4865b200200643c389a31a8a0294704861f1371082610482ff8a9226f2176c1ef05da3b1c72c849309f232842508d950a820bfa176c1ef03ea0b2c17683e71b121e1c01542ed89260b2c13f8a2705da00ac1c2878b21161e8488489e88413124c2968eed0acd07460b681d104122594763855d1cb207d484d90e9000e005c0599063040a388c0bd4249906a3dea104c37b137a15241c789c083a315740f781d109f2124c650909b041212820e8c24903de0bb41f38481005607443c386e920aa2c12176c52d05da0ef2124c1ef07ca07bc1f3802b0f0e1ba46a290450432355c0ab865710722b940f7802b0f0e35146ab86d70b621ba410c81591c5202f405d862d015607bc078802b0f161e843c287590902152423484170cb235ec1ec8249153d0f9e6c98b3087cb27e424985690f161e84513862d1af627a21efd0ab17850f6601580f10f0a1c4415543cf86f2468a1e6c54914ed05b60b681ef079727140518b0906f238bc51686ef165e35942ff8abc877b363c503416d82da0b2c5a842779b121e1a0b6c1ef0a5a09dc2a583bd02da07cc1e584930ace1bbc3c2878715ba350c6a2861f234637ac704837915a6195c5638f5b06a20b648758e22879712d40f7416d877a152c29684b513f2124c1bd85670f0a1e1c6a186e91a8a37ac0ff8f891aae2b4c0ab816d158d09de249827713ae1bbc538861f147a15a48c6864484ef292c2498979147a01fc1e58a610686090c2b485ff0f161c3c13b43cb9c5e15a41748a5487930b647d143c194223e2457643bf8cba2bea1dec4b5132d0ebe076838100fe3e0a1d6c52d117e338a1d5cd8f158d0e7e32d8f6b1ef50e5667b8cdf0c0a16f42df85c10b8633e467d8cf519ae187c32e865b0aed0e4e32d8faa81633dd46d9853f03e615546e48d5f1d2a02c4807852487232d9c80980af01810dce2a883678c5a03e46f48dc31f0d07be1b381ef12a615244a542759c460d44044823d219507be0f7890306e6254c13a813111dd09d60f7890306e6254c2ab86ab1f4a09d44904373929614b41b9855f129e34fc23f87850f0e1bbc3a78d45128a128420a861f16b610b45ac8e08871f3dfc6ce8c8686e714b4477894b1a7e11fc3c3878b04561ba43d086191c5202e448987a7102a24821b5cd3f1b0a1e1a174c2d906a234b20f7c1ef05d2254c1b3c367051307cc6d98f750d56357c7e483891f020a2473f8e2486cf1aac1b38fa512410d9e47786ab0aaa09d2174c2e906ce23ba120c2410f0d0ba61748921059636243c38c87129d0d9e296894f0dde196c643894506371e1c30f8e02860703cc120c6e91a8a0902174c94b054b0e0423f80f9207909d6352891305460e241948c5b048624dc1aa835111b238bc496425182222ff2120c0ab06f614ec10c8201202205140168f0683df15444a541af830220c2086c5ef048102ae12880ab021a14bc0f7839507263b642a38549035e067c45941af821a02ac2978395072607bc0d78ed884a30434055852f072a0e4c0f78ed90a9222b46c9880a849b19f441842419b560f3c037821a846b0ecc6a5423185aa0d047ec410d821a22f432d82410155037e2ff8fac8187156c0618f3c819b033406f8020835f152c2a4885482db195c41c40ab846205b405540c382a2379a055c10d01862304296827510b6157434188bb049a196c1b9843d10fa1f1405582e91c11030e11a8275046a030c1288e591d8e06bc057822d81ba021a0d7c1af0fd63b1c07381af049a1d8c6ca87590fce0a9411641af833e39640d881af03523b1c09783b30a5a08141c7839102ae01240b986670606196c69784d91a490c0e407888510f60d347f642518a5a1f5c1c783931ffe2144128861f085a)) (q (ReplayFast.packedGroup 6 0x136426d8c950bba00020aac36f02aa1ed2285ce6d0a1510462ac90a68817104420585c10c991aee30a8f390d7331448b88c768d67067c82486b186b20e1231ac55f094618d2356c357226118d631a849318c51a86786912d0b4e139a34dca8104a228c234ac347069a2a3a31ac55f0946124c31a8111033e164231ac55f0946182c2498ca307063cf431a8695194631dc30a82711e0a310a34ac5fd150a2a8c1528a348c6b0e0c63b8b89052a329431a8ca70d3a1a14000450b8a1618ca345cd8f13d91a1e14e85db0c491a066c78af8836b393c07281b489bb156c0fa90870a86137233bc69d09cd010e3d38043053519962c5823e836b45440da463b892632b231ccbf90c7209ac8a24639988a098c62a4629975a2e645f340b58ab607d46f3811f016a1342310c2cb04fe3ecc3d34615994631dc1358c508c2306f45d243a9875217aa306c5891da5182629085d28bf33d2476b426f84de310a2fbccaf04d6314a2f9c27f0f4e176c30886248bdf07dc6e345eb9ec60a822f2cbe90409177e4be825112d116e614c85db0b71042e8b9810b02f5176e14e85c9053117660328b4c8bab377402945d3a2aa0dd2216c2810859173e6c6869a8b971c7c3c845bb81f213ca2d9cc870eba41122d6cd3d1a7d16ae2508ca08b4f06cc0d584868ad723ac4708de911b9147e2af856a8787132481a84e709ca14d41e283c3090e014c07083a70a3d15ae7b3856a8b47393c6f8459f8abe128428a8ca08b33157c25085151959161e34e85868b2313fc65045879e3e04ea2bdcd9d1a7d14a6294910b0dd21e1c2b2865f0a1222922bbc67d067115ce718857181c2121a2b5c4a31941010e0218e328a7305e42988c1c833306640d184530f6a457a29ac1f71c79121e24380cf0041046608c8bf48a631b8c47688d702ba24aa08cc11917c1145623f84891281143e2a5854911fd142e141829c8a0f1a0464045018a923e1a27bc5890b1a162c1718df689e7152c8bc44b5951212d451d44d796f21a9a269c1b30356008225ecedd0979133617185951cc113262898f00898723544948223129112f616c833a80a7188c3108052890f121c01044bb86ca12e6778840e896f188c1d2851e8967196c25e449b97a20db45e28d1e845b032c11644919bb200ec207422382c2088a243c7b51d1912166d88f490c1911f606584538346114a1fac0cb07e911e628984ad0f36081c06e817a88ef1a0c3da44738ab6352c6f381a9013d11c6278910e88db3f0c8128ff488cf11fc47f44658a5a152422ec62d0ac246346bd445b8c4e19b47fa4459968e44ca229c199004110c6244852b0cb6187c70487c50f8e1f2421e87530ebe158428585090862401c83844518f120d2c2ff8f68889b06640b381e8886f13c421b444b8696383a21fc7b506e910de010814d205510ce2a48473200110be14c82a10b7a3d82216c0cb016e14543cd4429802200140bd4427815a4282212c43709410fee01d91b087eb037401043f182260f7a1f6c62d1f0d017e0ca816700bd0fa61bb820087b30394718402b9ebe3c0a009c0130daa00aa009c02b07d2004c0f786ab204e04441ec83cd07d90fa601583e900250fb63338c0e87d3155c6e491471abd0f9632191150d150f3632e865b1609049e8b7812686e30e9c22a40cd819a36520ecc3e905c500ae0ec81ef0056028c584865d0596199c636404f8a960f32015c01303de0b2c1b8804f0756124c29683e51b121e1c01585670a9629da1f2c52d13ae2e2c1de43ab8596360a027c2cb04fe004c0f781f51db63e946c1849306ea318c093911d0942002407090b705c61e9c32a804e86e30b2c0f786ef09262ed2058c0b106e1095e3748d4083b307640098257075607bc0518b090cba1bbc5168d770f8a1b0455e83c98bfe0d2c34843ab838207bc37783e507560dec53b8549071e29ea1d5c3ed06aa124c296854b096a159c3c38d4507920eaa1f6c37b092614b42a584b5071e159c4378ad30f0e0dfc2b786e91a8a40f40c6818b1aee000a1ecc3d9149603c453b425783de095c0518b090aba43a46ca8a2d22962cd212bc0130aba3b1c84d90e9000e02cc12b8299053a360c7d8425783ea3b1c2ae909b016643a46ca83751cb2065407390e30f2e095c1ab838322da397a12bc1ef0926095c1c9807907da0fbe3cf83ef0f390fb61bd8ab5071e2ae21c9c1250dba1e2c2b4425793f2284412b89e884a3152c3638c3c83b3004c0f783ed04a20fec0ec83f103360fd41c943fb84a2360c33383f118da0e4c1fa8b7083b309441c183f107260fd40518b09069607621c9ca7f14e229ec296839287eb14b425a8add15ca0e4e2ff861f07250fc655e8a8b096a28f21f6c01303de0944871855d0f2e12846318cad18a20e0c63b839107da098c1358c4319460fbe2e1833087db2abc8ab89e8872339640ca855d0d063b1c87181f522de0e441f5c7b521d20dd4102814b22da0fa62ca859b10d90f9e0b781e887cb27e425a89d684a3124c89140ab81da0942001c0ab00050f7e05586b2877f02ac35d43af81561ab21b8c0ab0ef90d9e055879485db02ac2c340b181561ae2009c0a506ce004c0f780a5132e02c44b282ed07d625e40768dc90d56357c33685e913823dec32d8ef722961efc80581571346359c19e827904960dc41ef42ed932e07bc4dc80b112ca) (ReplayFast.packedGroup 6 0xffc1f7809501360fe4243819919950ffe1c1835707fd100603681bd033e07f41e884f104be167c0888401070a1e7431c82870522025404d8e8d090e114c2f781e888030e0c1ab866707fd0f462af860b1ece128c1e8860119450ffe70d8c6c83fb244422281fc87fb0dec8d141fd922223cc46f837b0a960e3a0dec1bd00da07f400ec5591bda00720fec1fd16de111c2cc8cb90dde14e41fe838b1e1e0e221fecc490fda101c01743a588fe11920e7c401188506f60e781bc83fb157c27f851e839f3c34036855908da429c33e85ed21ca0c84418866708f20e920dec4b700da14b40de8449070a319419e825903fa01e47538f3d0a1e15943c486e518c6145477e847f0dde073c4a4815f11d507f625b81bd089215640368c6504b214b48c18c6319be0ff428a8605011a1bbc22a85c30b7e02e487484270a1e3e142b281570f0a1e1c6a186e903fa15aa0dec06d096e15642af8383090a0fbc75381bd09aa0ffc20386390c2a0a4c14884550a29135663c8ca1069e3bf225bc06d088d121630580a70f39112630580a72305111e48888c91b26237c222c6ef0862243212bcfa904ad09762ac846d214e19f42f690e504ba0f0c3198831000a1992221c181049910fe8b6843e884f1bbc03683a58a6205e41d2401991c6006447643d1923624ec15288fa87870f0c31943a59c36306214fc62d0a0101b60368fa5053d038e77180e30b710a7e1d2829f084e01b431d840319710a7e21383d100da0a7c223819f09e20444221802903d60a4414a80e10331110e21083550c7600a4896829108861112223c42700da0a7c22381110c760f442108bad00520a442218c4919261af41398cb91e2e330a223c42707a201b414f84210abe3cf42498cad0712156c0fa90e91bce412480c808506b242047878dd3088b1fb484744278926157c251806d195910963da8298880b1714185440199de099c68643c3850643521d2c06d07150c9e80d8b6f1c710a7e036855f094218ea137cb79205902d613f869d05c60bac290837480db02d4137829f05c2067c165827f064e213c0368e310bb6161c7fa4327816a09bc14f82e105860eac0cf82cb04fe156434e8e730c42033c22982eb0a42174c1aa833885d713ac27284f109090b862048de505960c9c1aa8253202e0b8416f857105d50c9e1658de5081217b413f832700a612ac7b98e8903460c82193c2cb1bca10241d5827f0f4e0a6c07080cf08a63dcc744823f00220c8429084f68643156434e84ea826b0b2c204825302690c4e00484cc80870b2c13f804284df02d41658b4f016a0b2c189855f053e1564853867d0c623d6c5a484590dde4124187827f097e35846ee826f218e3aa4056805307a239cc1d285db1e061e048528e3108de2f2c1e291830ad21e1c6a28c5709ce13541968c1086270a7c05a82cb169e0b2c5a4831304fe0c8484590892156188c213829886430d645a4431384fe07d423980e1215a0d6214fc0b50926157c250829e85f71a7433c90b6853f0b2c631426f96920b2c13f8e470412431c75490511e92213a10fc65b14a502d605a819f022218d4278826f0abe128463284f104be1bbc0cf846f07060a7c278821e853f14b42b487871a8a2fd42ee825101e228e205ac0b5053e04448ad8f3503ea156c87486b308ee42b41c2429f816a0bec1c28f5b1e7a09bc2af84a108de18d42ac90a70cfa3d0c18983c31e1a0c8419385ed09d60a7c31943c384b20f0c0d985a701c22f7420283f3864a37fa189c52d05f21a6a17dcf3d04de157c25086ef016a11bc31a855908da0e141ac82fb04b20c4c1f98f1f1fea04ec311823d1bfe1094150844701c214d474181771f090fce34e8f4307850c4e2ac84a10dde2ba45ee91830892337c302823d0b7e168c7c242fb8a5a177c2b487851a8616d4128907d14710a7e290910484b3100c2009182816b09bc31a855f070602d40de81111d4e156c341904904b20fba0dec4a107063cf40de85590cfa429c14f87a91d6217b400281b30c661a8478e858b08021ae214fc67d0ab20fbc19c81b30d2906f625083830ab211b41f785f707e6101457484b7052218e205ac26f0abe1284377838308de1b0c073811122b63cd40fa855b21d2379c23b808502ee0e4c23785690f161e843c38d450302412437784e7037a0c4c05a84db088a00047fa829f0c4e0bec32186850a0d1b0e1c18f3d0a5a177c2b485590f0a1e1c6a18d4520461a6c361867d214e1aec88088308d8716d41288a39146603c487c46bb8cfa215a35cc23f0cd51a5620283250c7117de20184010f39087e63c8c530bee09a410f443992ae455c4c1425f9e1a44b40d2825e884b12842128439054117764ed85c19ef62a22273c9571ef6261a25bc4e709c612dc2c345b5945e33cc54143138ad21e243728695065a0722137c63507a209bc088855b033e3a9c8748de7209242cc80c838307de12fc2498c7718a2328426c84db192a000418984d487ef16f4894426f87ee124c631838318ee09bc2da8559214e3fd484986790d723c8430a45b59d621aea137cb8917460a4413743f7892618d46318f3d0a5a0f441c18c770b6a0fdc2788ca087ef31dc1e884bf0bbe0d1c65083f7080e325474f84d522f6465c62845b5897e2e245d18291052a3d446218ca50b6a37ec37f87051c021b3c8e08c2d1942))))) (q (q (q (ReplayFast.packedGroup 6 0x151c2b281990aba122428384468333007c28a85470aca1e1c6a28199080206f228fc55f05a22d4228ac55f09f2199c1e68cb48a1f14ac2a385650f0e3514188888111c50ff629585470aca1e1c6a2825c877b14ac1fe83bc8a0f1e24360878b0f4217fc6bd8d710d1d140627c85aa89e7062425244e7869e341c2f891491a09095612a884e89bb35146c4902311c513560c48673098d134606b8f6505a2081428883850d06375c6f344c3869e17fc6828d07208e342225bc52b096e0614244856e896f0ff450844ab93ae3e2452a4105820a3efc7154401870238b2097c481162101d62a58564803f0074097846300ea14b42008961025e007c4b9854b059e3bd413b8566894b01fc1a181cc880304bc200801f0039100600e812f08c604bc16784a500ea0ed42969195080201d429683b50a9615943c38d45025e11fc50f8d7709562bda252c12f059e01d425289d104ee15a2252c075025e152c29682cf0ace1e143c38d431bd6129450682cf1b11129625284ab910e0d4420882c1169e388a252cd450a5a36246c78a00880311fc588432193a23e245274075803a01d42ad80d9025d01d600e832100ea04bc231895512ea0b3c30f86d7169e1f1c3a98b49209a100405c8b4907a20d62200cd6104fe10448638ddd05be040c1e7c40101590c8600e80750a56152c0978ef50ace1e2c3d0878708c60b3c25283cf07162d2487e874f04fe0b3c1e880b901a6019c40381030c4e18c42048de31d120c84290908b0c3241344c2863c879f14ac2a58567079e1e1a252c52b1dea159c3c3812f08060f3e6c483cf12b501d603a801c890f035c1668d7d0c4a09fc06b85da890b03fc081802080eb04bc03a8463859e09fc214822288930b3c7ad827f044510a606b83d082d712240b5440386a22d2203ac12f059e2d241c5827f084e1e143c38d430e9e35146c4902308523d6c1e890fd0172034c033880702061024038807506421484201908b0a9637ac30c904d141d10a629589cb0a9637ac80889fd06b62d3c18690c6884f12242b4440180ce176a170cf6b1b1d0ab616886b2846b3cf42ac8de703520ecc16880b50d6608ec14c85eb046a162428584dc84af0b44358422381ae211c8ac8204825f04bc00e416598fe18a2097c12f0446264456d854908fe15a43c287871a86351412b8acd02ca37ac52241658ab2379c79e81a9076635148118ac100da08ec168816513e5095e33e84112046121456042238a5a04bc12b822312e626dc69f87871e7a156c6f381a907663514811899d00da0b4411d816512c1088e097825704460b8423f85491e7a039c31684650aca1e143888aad071e0d7c1ad82ac85c30ed42328a36844729b459382231b262bdc0368a1e84af0e0412b8ef50b7626da12bc38105c2338c8ca8cd90f0e2c440c08d450cfa095a1dac47f14d909665608f8913e5095e418902315ed04be244801d05a2095c0978259080210c45244257825e096412b855b1bce3cf407e81f50abe0ed4214425793920dec12b425985a209621dac12f0abe0ed40fa855b1e7a03f46f381330a86109c65043b58ad21e1c3c58d450f42112430f864484b309641da840180da1aca1dac259025e187c2188a750c5a173212cc3b5025e10042af855904b207d479e80fd1bce10a62a18c65084f136c2688c251fe9100e440861f22fa275212cc5690f0e3514224846d04b10ed609784010a56412420885690f0a1e1c7ad87590e9e351425586270a02039c6318c65080604f405c861f209909762229010825f0b4412e852b0a96159c3c28d43041a1004097846d076a0966632825918c50ed62da897c825f097420886270cfa1564295854b0ace1e1c6a287850eb207c42008487082a140423180e7076a10a40d981ab1db212942708427025e04f4201813e884f19f42088485084d10a66f6867d082220c419084270a2612b43cd8207085204ba243c3cf1eb62b0a12ec2d10802318c295838109e6039c12e8c650806035c09e425d8a9614ac2b3820d04ba121c12c8c648957363c528444586f61112243c7871a8a1e146a184491bd222044f2448586a21aec78e84558bda4392224c881138d11161bc89ca884f14ac440868a8803157c24e855f0b210c4e0028312865b124c19643ff892614521f3c35707cd0fce00e801287a32d2413f82cb169e42b2196c54b19190bee0e0832c85d726dc24088d285c303e4698425f8a5e14ac4f94257a3461524523423585020a0c20f4173910225620b5c56906f620f205ac0d3018e047a036c55b02d601b406880c50766021c110406d8ab605ac11a81730409007600e8fa5003a095c1cb801d04ae0eac0cf82cb04fe156403682e11ce61c0c31080cf2142114c34e80b509560baa036c06d003a0eac165827f0abe00ac25085151c3632a212bc01d04ae0b2c12f8b4f05960e141a8827f21160bec31188231fe9097e00e82cb00da157c12f43278c4e18f212fc4a10a2a318a12bc06d003a0066165855f0cce130c70d854908fe00643778892803314b42b287871b1200620fecd4504ad06f681189168333408c47b409b87e6460a00ec09b037a067c03685590d4a1a9c00e826f0b160a0c351901b1eb20664193802f001208fc6244199920e243c15288f2813715640de819f022201b40fe83d109e2097c2cf840119be18142e185bd0b7e) (q (ReplayFast.packedGroup 6 0x412048c0910041109e3398ced0eda3fc2202c0f907d90ffe6ed8f1d08aa1aa21fec60b18cd096e253825a879b25540c8895c877f0de41bd895a877b129c25942ed8cb6129c7fe42358d4e1a947a185e916f219fc267861282cb37948508e730c41000e7bd8002805f00bc4dd816511b6028c4d2914d0f8e1e84246861f0c8a26220b2c16501ae081401789c305a226ec30f865b046a13a463642358fe6199c6624165805e26ec30f896722ae236c1688b4f11021f1438d87bf0eb21c4c05c837b05da26640b2897b1d8e08d44df80e7138a15341f6416586f6187c38980b922ae236c16888810f8a1c6c5a7816505db0e1419e827f1ac20f4414c82d31bea26920ccc65d0696342a0b2c99906e626fa017c6ab005e1c740b289731f4a26441c490cf0f56260c6e48d5f1dba0cac62d8243134d05963558289041a234c6e48fa5132203b46008bfd177a3d540b2402f8512187c3558cc916de1c746e48f810c1e0e24149828b0c4a30c462485bd005e10e4464416b8bd60dbc202414583723fa2097c145000500b6174855f003e06641de81f50aba05ac2af801f011a029400c8199025e14b48c587890dca00b447484f313c500b600c8199011a157c00f80a5025e0d1c296918b0f121b940c481cd0f0e35146ab86d70b621ba410c81591c5200b436087850e420f3427980bb00f621841df861b0ce6196434782ed0bae0c721e6c90d0ce63f3a097c52d23161e1c6a286e90a8e28344998e290dae02e430c87a7159a2a7403f812f1d7203c458843bd8abe007c04680a5033200641de852d0a8e46541e643bd86420ef21e6c32114b629bc33983471ad61dd47fc43bd94b624cc2968d2901de2c421ddc17f0a0646521dcc6730ad90c860c4818714b50976249891c833309740cc81f31d8e0ba416c83511c4602cc8a181bc85d3007c2af84f9003214b43338cb5079a462c3c38d450cb61a0212ec25d033207cc71183510032007c2af82e9064214b48c587870eca09d4227865711fa124c5378d6d146e055c04d84e68643066412e835105d23eec13a86570f0a1e1c6a18d451ea60d6c296869685d3007c227801284bb007c00c819905d214b48c587851a860974200905701ce0c4409a8ac085d329c41d68afa84231204108425d8622293a12cc25914020584510425982ba057c57c420187720eec058408985b2022412e41998a5a006400f82e923161e1c3b2820104b20b6c0cc83050cae055c6b68a2085b70b641a88fa284b314b400f801905d2462c3c38d450dd20ef47c48e290dae02e430c87a704b22bdc23f846515250806296801f00320ba410082db13a2100420189f285b70b641a88d2d23150806296801f00320ba48c587871a8a1ba41908e2d08020d6c12c83fd040202e416d869887fb00641de42e98a5a288c5948e2f0a9215941748afa8783124c47e417f86fe19cc0bf43bd8622280218dc55d21390c1e1408e2320c50c16044829f86a23b520ccc08906a23afa00cc1990031094e00f8012839f01fc6c84199822e122c06cc01f0abe1402027c189030e23e200cc0d9009e006204dc2870609013e00f855f009e07cc046809b0aba05ae7638b671cb21a0c831800d112e081472b8b50813714ac0f785470aca1e146a181f30912026c85d827f21fa0b2c5a4908921162e5414c8619100e189c2e6409b8a8e15943c486c1080223e433983471d9a1a3a046c01f0a3d013e295801f0abe013c0f785470aca1e1c6a2816b03ea023413f82cb1692447480a908921160a6425083ff230a3b3c072829f1cc2073a046c01f009e05ac29581ef0a8e15943c486c10dca1e1c6a287850e42094c0c4808d1cbe0a7c3368343063a06640e6408d8f2e15740468383053e396430b83ee811b1e5c14f855d011a1a0c04d429f9102237a046ccdf011a38d43024253910223920ccc26d0d1d05ae29581ef0a8e15943c38d45088e220446e404f8a56007c168804f0a8e15943c287870f121d646a286e502d607d42ae8c5f0f2e3b1c72c83850d06039c0c0833d1d96073488280790332460c44089db053e27920ccc55d19be023c436416b809e0b4400f81b902d60624613416b8a56151c2b287871a8a05ac716835b1fe505ae44089cc809f007c0b58c5f009d05ae00f816b084e1e143c387591a8a094c0cc8881144d066676380e7053d05ae00f804f860e05ac4eb401981b2066402784630031013e027850f18be14ac2a383bd07f9013e00f81ef18be013c231852b1fca1e143c38d430dd20f046f584aa860f152c25b425d9a8a1ba458d4089a3020a0416c81f5220a08f411d808901f6421c25e821a81b3036412e830704ea195c29585470636159213ac2d903e60dd4140910506a2450c13a8899106201c46ed430781b2097415c83510a56151c2b287871a8a0b6422384492302130c14383070cae3e5a261c351003e221c26e84890986237a26ec52b0a8e15940fe878688933e8c46e44478a8e14ac1dece2d06b6468a12ec0d9003e0ae40f74253910227e206cc19901b2112400c40d98332007c06c825318be143a129c52b0a8e15943c382cb09ba14ac2a385650f0e35143c28d4304fe0b2c12e905701ce0b142f9825300ce2d3c16f8d6081b307bc1de854501b2013a1decfe50f0e35141de419983320cf4227834f088d06f607d8e588333007c28a851f0a56) (ReplayFast.packedGroup 6 0x61c01b82d906a2338c3c387890dca3e8c47081cf13b500de01b81870a8e24641088ace814302241f9854712d623d44e484930142464c3c387890cae1ba43728219145e055c2798839148502261f98ee30a8e14b40ab85650f0a1e1c6a187651a8a022483a8123033a0ef44ca419d8a5a38b41ad86970cae09d2091c3bd15a102261de8a48806f061c1dd4025806e022472c80250362067c56390e3157e19cc0c08ac30a9211fc29685610f0a1db46b58ac4817f13a43e44089804a00dc0448917033e2b1c05f89ed0a5e02d43c486c11502438c55f86730a0902fe01280370112017a05ac39b1585022605a819f00260d5c110819d0f2e097c04485470aba3b1c07380bf123a3f9c44040bf8926159c75c878b00f21b741f78123017e2a1a05ac19f00260d5c8718ee5011239640c087970a8e06ec48c8673016a247a0ddc52f1d8e039c2ae84931d72159c03c878707de35142e040898a8e23844ed89ef092619cc29685ff068a076201bc025011200dc4c581bb004a022401b898b1ffe27b46c98ac4806f00dc00f802d1322265c77a8361132900de7ff8e5903020b4401b8f5b070a023c3cb833d039225644c9897d132e0bfc4c6852f046d072616e826b0f121b940e681c900f2057c8c18a8885bb27d44ed89f913de14b42a4823788fe17fc33981d98ac203567f5868e81130094044898b01aa06ee00c8ac081ab009404489170a5a124c2b487871a8a1bbc34580a59ef62b12044c0250112232c24981bb12b209244ca40898abe00740528547037614b48c587850f0e1e243b687650dca07648ce808901a907664fb84a7077a13540ab830513dd035648f8ad109e62a22012c55f004a15740ec819f21c63b1c72c8683021a03f40ca80c1012e0354168806702860e14047849d03b6103c0a0c04b075103560ec80251cb23b1c07e80c1012e06540c080e721c61574341819f021a050406a82d705a2050c23782370c5a152429682dd0ac211943c283b115210b762328a98846f2bac5808af1152a17f411b42d78aba3b1c24b8371074e2d1c20641d98282009416882ad0615009601281410227438c05ece59032a15743418ec703ea0c6c79a8375087e0762045c52f0a8e124c2b3878b0f4218ac36e87850eb21d7c078862d19aa0e8c6bd86430c8211a416e80bb017a044c04583f10b52143420b86cd06ce196433782d70c91017e2ae81f522de017c6aa868307d5080632a82e2804b050422e8025119a238c1f985470b6624aa012c14108ba0fcc100895b133e14bc2a384930ace1e2c3d0862b0dba1e143ac87ff01e218b416e83a319aa12043218d7b004a044c7a680bb0a1a105c2fd83df0d9a0d9c32c866f05ae1dfa100c14108ba0fcc7dd87871a8a1ba43c2875909260fcc2a384dd1b26086471486d71aae056c0ac80bb0b62196457f887901e2186c100862d08d513762498a0308ca277222ec4dd08ba233226ec01d00261174377899d09260d844d0445d8dde0ba2183c65b14090506183814103630b446c1410d821a3b248434141860e067c8718ec71cb2004c0c081410a5a039c0d885ff046e0e9449a41b18a8e242448786b509b905068718357002639640c08ec701ce1e5c110855d0382151c296814123161e143c387110eb235142498eb9207201e41f781b10c5a140473a82ab08d619cc7a68e1d1cc906c67bd8ab28283151c249814108ba06c2183c307006e147a047c55d011e139c843430b8abe2d420d8c1410a92157c4f489df1c2a13720a0ca0f144e27942ff8236816b366c7bd40379d8e03f472c855d00da007c0d88037016a047c3cb82d104760e142318299067a188c1b785870662421c7a181410a0e157c331830b095600ec0a1849709fe2f1c5d889808a0f118c00f8623028208ec14c836f0302157c331830b02ae12ac01d8143092e13fc5e38bb1114e278211bc673068a08dc3dc868e8a0b0d147e74481890203c423444e799be3a1a0ddc55d03ea3b1c2738e590d060c6c8ad8e230375140624080f11bbd0c1e2ae81f51cb2426c00e830689d31d7c3aa85050ac10e8e24080f10745139e00f80c38a82081c061879a897b3dec4d5440b871e27da1d8c75905b909ae29785650f321524570403781b6397c6f785e90cea014c137850b0b160a0c72c803704d635a426f84db08160ec477f4371892e04041d980d506e10bfe2a382fe8363361c208867d036212f226ec62d0ce62f8a110c16f2026081c06e80cb0a22030411090f303c90106020803b0279130e32e868d0f5e1ec43b68d45212909c61c08fb4832f065c86e426784ce2ecc675826d19b909ae0998ec684cf09ac1338273177109ae680826517ad098e261826b04e2098c67f426b99d209ac66d44c39a3a33941338cf8896f001c83244b38132024c01044ab82923882231c0d321191156141800a88930b4476d444795360b54550417186a20b640b886051cce178c42b441586ba1b221afc185068e318216ec47b1c9909f64558fdb1fed09ee1b782dd1005091e20a8ae2848b0b3413f8fb6820b0b3413f8104828f0b3413f8d7d053244ec09e40318c5a11d420a861f0a6e07c42a883811f0e3dbc3ad876106be09ec13e874f1a8a1adc37e8719113a3f447e08217055600c42db8647028e091412380b087db0fb46e0914c887319cc1a2819119da365c11b4105826e))) (q (q (ReplayFast.packedGroup 6 0x54c16d8bc71f8a45b442781db140e1a7c27542e9917e34fa129c54b04a6356209fc2cd0ab23f8c09f869d01a6031c22984e4827f04f4639813e85bb14cc1de422385a2088a135c52b04d506c60d8901885b708ec189418f81a6063a09bc13721a108060018ac880330b9400c415382a60802016c1c100590b0e248817a85530414012427d947610c451b427b8bfa123c344845b0c7909d670a88c284d715245aa425f8a5a151c46188e2846f124c11b425d8a8e230a129cf910e49093629688c284930c4400941d98cbe0762120c34b1f3508de23f8928844f053427a41d9868238ea0e8c3410771072616a827c820f151c0e8410398be0092071c41f21c103862ff891081b3123c50b40a18a9615943c381f106f60e3c11380a0819f038406781c901b103861f980cf05ca006413f810716920b2c2018fa501c60f4485081d90d3a1e143c380011a86038483a8d8912b90386339896e819f0b9400c8403019d032687e82cd01922d3c6b040c984fe0b3406d80c9031e0a742ed81030041033e172801921fa00b413f81070abe2d2416580e307a2036c07080cf003a00840dc8bcb02ee13e432540c9850a03fc20d80c9016d040e081827a844318c433c8ff484271c0c8ba42118a5a1afc70441fd807a2f7a0e4c48905d506ee2af84f9194104268278e58820f39640dd84bf05ca00640fa81c91d8e041c08482b5111e388c82741cf8cda402a0e4c1bb097e0c2a0ddc2e50032317c1f941b18586446c85a418f859a09fc82d412f80e60432091c52d0bfe151c33983450d1e1ebc3d887b70e221c846a2875f05520c642b0863706ba1a6200cc0030032048c0dd802505720d4416c854703b21e143c38d43025e06c41c090f7042641ec3e888c5031e0c0a0d8cfa312a904be1a882d90a8e3eec3c287871a861d94097838121ee084c29688d703020ef44188157049504be46381b1025d06ee0dd81230032000c01281c903fa0e0429681cf19b206444d58431134d07f64b9848906c225da0e4c1230032000c0128fff03920e040e7417fa0ea06446a187852316140c0bf41cf9f7614b466c8787079a06446a284bc83933ffc2a3895506f60e3c4bb41bb804a0064091800303923eec3c28d430376231c097c977025e25ca0e4c1230032000c01281c9039d076677e8568839f073c3fc88c712aa022c4ba41cf836207260dd8d430f0a3eea0ddd075187a233a0d8c8c7092614b42b487871dc61d941768976824700640018025003e048a0d7c673187505ce61c8c290706309a091c02d0a5a462c3c387890eca1b94360812305b20d447d1817313aa196c81989c682e73ffc771827502ae195c6b689011be612d2091c52d23161e143b684bf0abe13e401681b90dde048c52f8189185d048e2a384a7233a13544e6401f8a5a100200cc003004a007c1f982d11b0605cc2a5812308420064244861f0456259421889c0824705cc091852d0b5a0fcc08b81af1162015a0d7ca271ffe004a0b9c013035e29c40d88172835f004c16880db1b0625e451e801305a217fc1a781af06a229841218c4b18ce0fdc73341af947a17fc6848d2102e2399c18a8a60833b090c1a2818b8bfe0e5200fc19d003d03ce59380f3143d007e0c5801d0006007c7ff8117035e03e4296838119b2060412681bb232a258c40480568377220c02b8a0e835f0e042968d30831706740c54091812e02420cec1b10039063623691348317000c012801d0a5a062c4ba862d08fe34fc3c587a11af625a20c5c18b1b2629d423f84651475062e00f8fff13a611fc23289c682e700644bc4123805a26e2050c37b0a9634c466c85650eba0282079c37b071d02d62b38fe5078100c607c8030814b036c15040578a5e0e042a58cd91a62159402b80f3048100de24984668007009401b8a410a96000c4f6837b0245000e01b852d004a2904052800308922afc1bf82d101ae0184186813c814b00dc48b83f302e627b429780b50f0e35140524173806e1bbc5628ac1025f122c1b04123871e2b12026c09d009903de237813e8113122412e4037800606c40128003006e0fcc296918b0f0a350c83a8787003a0d5c09180f70111048e6a28f7b1f460b6456840898a5a462c3c387650a9627dc2058089077a0d6c16c815719b2092c0d740f79dca03d45688431159903d60b781f306ae0b6476d8f0b1da900de0d8803707e62924124836113923b9452240a180ae04bc0ff408993f227dc65e89ee8007000c4c582e908420094520886701122b1c0c3852d19c634a43c387890dd21b9405081171ffe27b456182191c5203dc07a81228143000c4c580251482061c48b81cf15010226001898b05d20094520854b097e0fcc7ff89ed0b662b1201bc49311e9000e0128089006e02844ac852f004a25ac2a585650f0e000c16d898c800714bc012896b0a9615943c38d450dd21ff41bf8cd91a62062c0c6800281433ffc4ca84311321022601b802d01123ffc050412382b2056c1d786d28143152c29691950aca1e1c16880a106a207f4205835b1c5a336422189f881432b446c989ee81133ffc4e48d93149100de01b802d04a625ac4c885471fca14ac3c287871a86351483a898d02e6187c1e58274806f02241f98547014200dc465895909261e648c987850f0e195c6a186e920ea08644c68157107100de050808907e6) (ReplayFast.packedGroup 6 0x7c7ff81c1003201ec76380e7055a27e45138107204611fc31680be80f701d4019802d003e3ffc03d8089875a274a03dc47f05f101d67178032806f007c019802d1ffe14b481f85470abe022c13a401f80ea00dc001803303820064016852d003e437c24985690f161e241f987a10dca151c315807b01123b8c0ab8df31461022624985690f0e1ba4424852d13961114115919303fe38a430e861b0cb2056c0ac80bb016101ee03d80eb0725007e00f83f2806f00dc24982f8806f14b481187c90ebe338c69f88fe806700cc01282e5006e022404686ef01420ab44b282ff137a197423f9192811300cc03ac0e9004900de019802505ca00ac0894033806e14b403a800320461f24019899280eb00dc00c852d00ea25b4152899e80eb408c3e4875f1a7e01d44ba4037805600740098547006e1bbc05a80030112093205ac6ef0a5a00ac00e80130a8e030486f80b509261e2c3d086ef062209f432281230c3e296c07a8a4e81831bbc015801d0026151c060835702de360c07a90130bca45a414887d50cae193c10890910c3e18e448640c1862224ac2188926806f00dc07980028117408c32e844a806f14b4015801d0026151c01b808b0926159c12887850f16274c38887a101e218b475c8643055609b44e3408b806e00ac296801d0026151c1bd84930ace1e143c387110dd235140ff8d5702ae195c188852d21be030441c852d21be022c51c812314b9022e078862d0116089415540c194a221240454037805600dc46e82a511d500de296802b003a004c2a3837b018200dc2b387870dd235140ff8d5702ae195c07988f7107223e409188f281e700ac074c01d0491030601582a50fca015a00fc01f11ed01f60c485470ac603043c2878901d201f206cc4a10946014c83940d580ca06da03ec7210eda1b9418e84c7099613cc0e684a900fa0c5a060c54717c50286081802b014203040e889a8818312fc72c812f1d8e03f42968547011a00ac0d380fb1186123c4d784b305ad0286296854708fe230a046c08d005700ac06080a104fe0b3406a81fb0abe11247bb83ab009a0364079855909e2088430490b7027e18bc07f8b6101c503ce2a5852f06f636248d1878723162bea06cc0a101aa0134060854b00560b3429781fb04ee03dc07940c181aa027405082cd0756041406c802b018229442a4880d14a5030605082cd01aa027408280d916920cf4026844904fe00ac0a080c10a920b54080814714dd030652f8a5d1466296c32f845108650286060800304ba0e04015852f0382028212ec0c100060aa406a809d005614bc168804d01b2360c5278a510c3e18b41bd8d48818300ac06080d504ba0b44224804d04d609dc5888aab0cba090c2ff8c6d18ce39a462542778a960ddc8d1426b8a5e16b212ec0d5018200ac2a58377009a09748d18ada84bb14bc1b540c181aa0b441c2833d089200ac29780c106d60502026c2d101b601320a0ca5d0e5e29d2060c2d1070a112404e8ec71cb2067c07e808f018204bc0ed840f01a60e9c0a04101a002172c7fb40d988de12240a180db0769035606a80d9059a00ac29783ab020203dc578410187560b34080854b005614bc6bb8d890f921e1c362856707d211bc05c8143012e1882129c69d09c9040608282cd005614bc53280f784ee34fa06cc0d9005603540e0810105a2152c015852f0a522b5c1c08d770f7e1f246a186c50ebe08541f4856701ce02e407b410180060e0429780a081b303541688449070a182c06c911914690366015852f05523b1c72c819f020206540eb8067028611bc6bb865d0f8a1b0412e8b0d08462a9a06ac60b05a217f46334051848611b4678402b85a2157c01580611ffe035c7cc820522de04f40a18167093a0e140f08fb70f6a01bc25d85eb085e42e4150402b8892036402884890056408c30f87c70f4219144ef402b80a20364015865d204607443df87c50eb21b04211826b0a9610144f2402b81b20d0416a80510a56108417280d508920b4434583790cba074430f87bf0f8a1f1c4fc85cf0d821e840cf827b046627244f881f106fe02744ed846d0e522f0413c802a80a3036422482d100a2094c06c82d105aa0df41bc865d204607443df87c50e361b0480282330846278c13580db03e243bc14c426b938e067c4f4425381b2035422482d113de27cc32e90230682036c3e2804d0d82447c4f840d981aa000c1688d8314060e944ee40d588920b4413f8b49048a0cf406a80d904a6283c0a38b4f203d094e06c84890a560354135844916920cf4122827f05a20b5412981470912279451390230c3e17fc11087c7216e1e8419341478a560de432e90230c3e173c3e382330ea62d7414c40d981aa112412282d101b201465068a0f01b601440268a0a81b30354135824506fe036429682e9143d036612283ab05a2036c026814701b2039c81e426b88922d2419e8245020a0eac168852d139a271c4e983790cba408c0e880511f8e1f144eb89cf02ae1c6c1108559013a13c40f3915308b2378c1198bae81ab11245a4833d048a0eac13f82d113fa2774501852d0bfe11fc16d8a010c3e03545038221216e189c31e80330f49035633980d504d50b6e1228449075627f45a4810513960cf47d2827f05a2036c3d38b4f009a051c14c862106ea27fc30585f901ce44ec778800905a6)) (q (ReplayFast.packedGroup 6 0x694303833903ca13c478242ef8166460215fc197030e056200ac375111e005406982be85db187c07442eb8cce0ba615482a51a2d0b6e11f86ae859b312c5cd918304ca0cc42e18c3e855b19b46af4001800243c2155c001088d00be000802e838f00040e342a9800246e2153c00120bd0a960008b7084fb00048b3427b80022d8a13bc00112f509d6000893884db0004491426b8002293212fc001133109760008b2a84ab00044a3425380022b52128c001142509360008aee8493000458a424780022c3a11bc00114f908ce00089c28457000458c422780022b9a112c001166508860008b24843f00045354211800227620ffc00114e507a60008a6283bf000452b41db800224120e8c001125d073600089a48377000458341b7800227120d1c001135906860008966833700044da4197800226220bfc001157905960008a9a82b700045464159800228fa0a3c001154105060008a1c827f0004512412d80022822093c0011455048e00088f08227000455d4109800227aa083c001156104160008914820700045544101800228a207fc001162d03de0008ab681e700044a640eb8002236a074c00115bd037e00089fa819f000457140c1800226fa05fc00114f102ee0008b02816b000459140b180022c7a051c001127d02860008af4812b000456c408d800a0044420408b975a070c60e408989f6160a03ec27f22c235f2001c67d000501ee276855304c101d60378ec880bb197410f4031a2de00ac009819f006209fc1cb8fa50c121884065845300ba00642ac825280bb00ac00984ef00f900c68b786ef0056004c0cf80310a7e15f402e8075093d01de32d865d152d01d60158013034600440078471078a025421b811100e900c6000808900ee45bc377802b0026067c33e807b0cce2dc4636808b070646640cd87ef124624144a680311229022e0f9844d086e003c21f40898056004c03ec4f100f700043338b7100f501a60d181df00d2081c289812c80ef00048b7802b0026067c3338b7100f613c4238807702ce0084088842c80f700048dc860b197d01de8b78207040a11f42644075865201da02fc0011246251c4828c05129900ce000819a805700cc1d5802a806f00042ff8aa080670a24000803300562c1c54d85ff072e2bbc1a28427024e295a019c001006600ac0f9827f0dde45bc0938b491f4a0b2c310833d06ea0b4c0a9801916e20de4317869f1e5e149429386970f8a1c6c17782330536118427b80110e063dca019c39700570a24000802b0066080402b892280670e44000802b006600dc5838a7d12a22c6477280ed165a4314246861f0df21e843228aba80af00040514037800200cc01580f5160d00d60008950806700ac01a803300022bbc52b8439153500d60008533006a24bc5b886ef15fa037c54d403582de0b641a990e7061100ce00080a3120a32f449c402b85ca017c015402d800203bc0768ae280570a24000802b149a07c42a78ae7094e3e3c299859d0f7e1cac0ab82070a82091c56f402b80021974015802d14fa3e3c3e286c1079228fa016c0ed0702153c0f8865d0dde00b43df87c50f96350c388871b087a1b048628217030200cc00083c9154100ce000865d06f212fc0f98355054e1cb413c837505be00cc0ab82f106960b7455d4033840a07a40f280cb044d00b60008d8f1f1e14dc596402b800219744a88f8f0f8a1b041e48914803f01c4204401d81b61e9a00dc797067d000e26984e48003000c000802b011a0b3c62f8fff01b609fc064829d0c32006c00e852d003e00b46c489cb232a27f2016c6f50f0e34fc5288cf315d5007e4b6899f0a960efc779401d803a000c00082cf011a036c13f829d0c323ffc62f801f0a5a0de434c857b0111007e0018001059e023406d827f053a18642978377217a415200ec0030002023406d801b059e2d3c13f837505a60a64119829d0c323ffc015852d003a25741a08379003d0076000802b011a000c1678c5f01b609fc14e861900362d3c1ba82d3053208cc1bb801d06820ddc296801f8cba173a00ec9a9006a25ba00dc01f0c620952000c003003a015c2ae800108060eac87e8d4b0212027a000c01d002603a40018057046e157c000801b0dde00ca00dc00301d2015c00e80130002151c11b81f51ac20b4c16582a30a5a00dc2b387850f0e1e2c3c4872100ea1b74360802d1b12280c03d89fd068e19cc775868f00fa0d6c00d407b84fe0b2c88e801f13ba02e482540759b12256a000c1f51ac209fc165911d0aba438c72c8b4917760cbc0eb8459230600043398a8e806f007400985470a5a159c01b878680af000c02b83ab019d015e074823700ae15a43c587a10f0e00b400186ef00e9015e074801d0026000c13f82cb00ae01ec045896d133e03bc19686190c3e41e44ce408b81d208dc00182cb003a157c37783850716128400c8ca10c621a740ed81e3000230b467384c11d42325203dc00301d208dc00e80130a8e14b42b387870f161e8403ac2cb1b1200644ee86271af5015e00e8013059623dc466817f1db6249201bcd8904bd00ce25081ba804b0d540d081970ae6007e13f82cb0f4e2d3c2ea401984fe0b2c0b24003806607040168019003e3ffc01b80250006015c4e582a51405015e296811700ea294443a805680eb16b41d28a30806f01d401b8033005a) (ReplayFast.packedGroup 6 0x162485b8b4f09ed001616882971f6217245a78143001200146b082e3099a054c2cd8059109d018e13f82d105320a6c06380db0c1a2d3c85b8d610d3e18bc030c15301c500c613f844905a2025a010c6ef22de00841688f6500c2091406b84491f32144c2888205027a059c01881e103a63edc14187b500de138c02fc2db1d0a42a43544031889e00868b7801f0dde0404018802b02de404c1ab83ab0026032c0b48453086e00841f381e500d2018c34e860b09420aa402f8e4101e2300a080c1011d8a406c018410180663b14064c123020209d4064818f03a10326064809b02023d6c13a418f85ca38bc32e80eb06aa04141a5818d8bfe0372064c0c303b6048c0c681d11aee03243df418d820209d416c83510186076c0918fa30dea06b2080c123031e048c06181db06f60404151830f006a0d7c65e80eb03de0d5c0c6810483170e0c1664101824604040c5818f83a208c401a418b875609b2080c1230186076c075809b04da362407986f521b1030e091837b020203ac082834f018505fe0828243031504062ae8d5504ea067c0f7810103a20d5c6c1809b05461e5c0ce8104820319cc6bb865d0f8a1b0412081048193350c0d640b781360e1200ac17f002901c627781e6804714ec0ca4015831e43f4242827f05a20b1406480b7002a01c410d8fbd1fc601f405c862f090e008c1d5802f0202408412e4101820207fc82e8194820315440809021049104066f586f50dd238a2011c18f21fa121413f82d1058a032405b801500e2086c7de8fe300fa02e43178487020204fc0848251042214dc30f837f004622746b0874d05a60eac13d81a1030a06fa00acb4f002906fe6a18721227e039c10b8551020103c6016826b01e202fa0d6cde901e504a60ef801f0259025e89c8097025218820c1ce67109d05fe3558f7682f728c40b189c682d706b41908b12826704cc1a6834b032d04ce0b2834f039904be0ef8159069209da08dcb49059e09fc7de8b4f1ac2377475482df079e0b1a086c1790cce000460c40fd8bfe03ee32e834b01b9023e7178276810f057c0dd404b80960a82026c2d108c608ec025c16b05310116025821d003e042407b862d06f6023c022817b020d011662f8e85043a012c07b862d003e042476380fd0c9a0134043804500aa0e74154847b01f61864099817f09fa1f3a07dc1bf0dad021e2ae86831cb2125c04c83a70236104c26c810c809b0dec72c80fb010e093c0a3817f032e19cc1a3804c8237002408d408f811e113a08dc09905ad023e02590870cda007c084837b067a01367eb811280973b1c72c8c5f0aba089c168804d0236012c1c2812f045a421c0c1832b06b2023c022809d09720882116c22705a2157472c8ec70236013462f8e850c9a088411f803d2305046e6dd8edd0d51013611382d11d8e03f42ae8e5918be07d4359838520ce2d1c02681a706560c8c354828f07862ebc33484b305d1013662f855d06b20114026811a844f157416882270bfe2d1c633422798be0ae4168804b011e4462110c2d10c062eba10ecc5f0136056c00f80df06f60e1419e8207a13e089a0e5c0bf0c5a09aa0e1ce850c9905760ae849b06da16820decc331752070c60b41ad8642061453841958c3e22bc440417b88ea37520aec49b02ba0f841e98bce82bb2f241ed8d22826f0aa48a740b78502031c05b841d0d0d047e2aa827f0506135c7a540a58d5637b2048c78d1c45012e76380fd0266047a022c045033e1c7427a40458e3a0154168839d1cb2065476380fd0122093c0cf90e318be023c5e3804b008a050c24e84410149015638e805518be025202ac17b061e04dc050865d06f201540a08d770f7e1f1438886e50e361b0482480b5044218b42a690e31d8e39640cd80e703020d340ae84c305e6072c85f86910ce216bc1b483630f260ac202ad04900a904de09b819b035a0d3c08141ad86a2412427e82a90c16346a0bdc2a3048e1e5c16882a90c16382c081413385a2118c35941319b923a3c6af411b8c1a39b48438d3b2152189207acfd7082a1eba06ecc81225631ea068c6531ca5026e165809a8187427c01a409b85a209b4019826d00ae026c10080df2296089a04fc79f1bc219aa04dc6ef03e60e0c0ad82ed013e00c4809816f013603d414a829122d242ac81882630b7e198a04fc26d02b6097c03f805704020d2463e8b9d052a02345a6406d85962d3a01cc03101d5007e01c801f033e030c017855b1bce4124098822d0f36149c0368275006a04141a180c50cb617fc702406d803e067c824806d04ad00e600f855b1bce00e41168205022e06a40cf8f3d02623cd402b817a807f0d1c0a34039803e156c6f3822d022e030c098847305961284859803b0072081200fc055002600ac068801f1cb2418c78d401f81a22d2413f803f01ba081c1d083f5013e007a01fc79b007e144434140d19cb23b1c0d381ad01a20fd410240d1835a0154009802b026205b4177811a818b187c12a405582623ffc2688399018a0344102879b0a2235546a58de701fa04cc02a81a70236011c27c810d093a10bc16140d1818a08143cd85111aaa352c6f3805500760b440a140c581a203140de403f840a1e6c6eb803e82db13e4152816c840f07cc10e85110bde081a07cc25f01f209da10acd430a120852178c2d9005605bc0098ed50496)))) (q (q (q (ReplayFast.packedGroup 6 0xdfc05486730026156405b82a304ea0024075834721f605fa004c0090071014e01c8053203603aa029c0530cda09d4064801f03b60dfc0c280a90069014e064801f04ea00e435285110ab235740f782a7037206ba01cc0c9006a074401c8379069a427c082404d8146018c2ab8087014202540478059208a013427d838d163a08e402a893c809b021c04a808f00b2411471480b90432055c02980a300c61eac86781a900be2c7411c893d009a0eca02fc0630146412402f40598146018c2ab80a1005e0e3427d904900b1018e0318053812a023c04380a100a501a6034802e80c7018c38e80a280c7022404a808f010e08640ab80a30122018c16c83510496357a048c095011e028404889b111a226bc7d390290de9024604a808f010e41140c2893d012237ac37b86e5094a2a92048c5511641022604380a1012a023c4b8904514cd021e05186ab010e11bc0518dc90c4e1bb43d080891af62a92044c0951d56023a043c0a31abe19b404480870dd61b04050858309f6029426d8063068e30e47fc818514cd022605586e70146433c3558d5f0122022426d80ad0b05022635580a1011202b602a849e812337243138d5f0cda1aac3d580e7219e06042ab853d071a01a474a84db08de004c6ef8af1116a0162043c0ab0de21f2c05180a1012a023c017899b0122155c1c680551aae1b5c32b8619010e20e402c409181461aac050897101421b9c6a180ad11a202ac4cd80a3012226cc05280631f4e26ba048c0a31b92028405688d120ea43dc031898f110e0d4415d82b70c1626040538090815b02847bb89af1bd2263a055c6f10f9602546bb808e8147028c050819b012a023c08b8e2f038d028605590270142199c7c98cd0815704dc050c6ab000902563778094812f0d3c84f4095812e02c400f821f012a025c05082e50852071a04ac09506e602d2050c097014202ac051c0a305a20aa41fe40ab812e02c430f90030f8e1e8424686450205025e3558fb90a7e155424f8580810f14f4867801f0272075425587a70a36115a000c001034207340b1823280030004043812c811f025c0a0808f139e433c3d5806b015627fc05681c10d5637247c08089116a418c77040ad828202ac4ff902712bd02ae04b8a1b0156257c2158a18815705041bc808f139e025c50d8f8d00c628647bf8f6d03b1023e04b8a1b028202ac03190750dea15546a280ad011e409c1c689ff229a2852056c141041a025c50d80ab00c61aac0a240ab82821aac05589ff0cba434a055c141013b1aac45a40978282025c0528062812f050404e8a1909de257c04b89cf06fe061415680a9868e196c07a868c813b050438e81410aa60e340a08a1511ce1234355849f1a6d025e0a08553219e357c26d838d1c6e127c38e8140811f13bc50c8cbd1435018e031871d048d01a629e84991d29018e12380630512282a031c37b1262018c8838b0a80c701a412386ab00c624c456580ab14b101a636a824680c7091c02fc557071a01662ab81f50a7a1aac15e823480a707ec0c9821880430084002825e80430de41a6820702b500760ef808f0421006604d8005003a0064084806301bd007604d816500c6080200cc09b1c5e097c0318196800b006402f80590012008400280c90202014c00e85ff18ce44ac450406380c2446200ec12d03be093429d837b003a08046c4916b0175007600e824c80a7032404d8383059603f40ef831f049900962ff806e8033017c02c8009004200141aa8019004a104400980630136032403485f501f6014a037c65d01b9014e096805303bd01a60648e130696077c07685ff02222fda031c0c900d2018c2ff834b1a11018e03180c880d344ac0cc8063825a077c1008053a1ee1bd46a282a51aad00960808021000a016402f80190d3e032408880f11d0a0cc42ff8bf6803301640108005019204041aa805f00120b2c13f8061003218c434e8053004a3c0c2508e410875014e318827f05962d3c6ee80ad00a617242e280d91c824072030c2cb22663b3c2de818280bf438c02f82cb0012001405e405f80b2040476d83850aba3b1c89e81b103150166010810900b2452c089405980120592018cde901fd007605d8d73090618b437d80b91f163522004c021000a015c064400585a2360c227844905a2008419e8009013a182c00e800501520ba200ec109055605947ec8112800b002404e860b0892001484982d11bfd0026002804508920b440108009003a02e406d805900be44ac7b8803080bf01645d78fc308da417402f80df019e0654074405f80be072c31680bb01fe1c8c112405f99c22efc1398d1480b30424011c0f70046041a018c2a5178100761688299028604f4140828301ce406408a84b700de00742f584970c160baa00ec2a10c460fdc2e285c7093a103c27882a500be099c2a2815b01ee05941f6810680130014022844905a20084004813d096e08fc2ed84b704fa09e400e8109028e0aac0b2815906f635dc1bf8e06803b0d9479d9182801300142248f3b067a0b4401080d3018e036c356828d047e16342c4858b1d0a002428e837505a6460c0b282d10212080c08940098d5219fc304800905c60cd2004c1f701c50016080844905a2008413f803100c6001400e829d01a608fc2c490b70d3e034c11f858b018e00240fb80611ac10026168827f047e) (ReplayFast.packedGroup 6 0xe03781c10512007c08b8035019a016423c8e7302221884057800280df016403c811700dd033602c8079022e0334037c06f011d033602c8289022e007c07180db014a06ac0d980cd01c1038e1448079006e339a02cc289003e1bbc0028079022e00bc02f84a101c21c0c0888e111f4a0b2c5a48059216638c41e2867681c3045c250807919ce045c25082cb1c8203c45f940db87060222052cc79038a30ba037c02b06aa1ef201bc117103d00960fd8e590706026c1688009006a1bbc0028133005e05cc01b806f02b20094094406f81da061c5f780130aee3b742084037826607ec15182a708da02940c2824d006e01ba052c15903d20cfc094409d812e22043e387a10c3e0dec0048dc91abe0324313866d067a18fc7eb80e0812f036c47e80a5124e025c4748009204e00bc1bd809d12660d7c4a140a592860024052828911d1029600480e312660de47bf87c5087a22ac05281ee81c7002416a834105123f6447440db81d2249c071802f0012007c474834d0cba036a074c0e3005e002400f88e906f6027449983471abe19b47eb894281c700240cf802b11d23e344998013204e0324493833d0392250a06fcea31abd03760d28e3e81b7073c6af40d986fe41da069c5430a69028615284f90141034632d8112819f05640cb814706be044a030c01500c103263558388813b027400440978512002204ac65d05c1009e2a98e89004e1bca022c15f02c2272a00dc01b0012011404b8251000a06841a3801b00120b44108809501be09fc00a812d05aa1974069820f0b1d0256151809704a2006c00482d1021217fc6338f711ab500ce22780088037015c00d80050546026c04b86b0803700cc10880df00ae04b408b809704a20254064838300360422064c0df0066084404b82510f2e356c084403381be03b41068057025a045c04b825100660d0400281a1019205cc8668bed07062fba04bc0d1019e045c0198035025a0d3432e80970706063408440cf80120b4404bc0cf0212025c06840d385a2186430f829d01b604fa068c0050341025e1bc8097024d033e7ad812c803b002402b801c8063011406480311b2602c2018c185008a0324018815f045500c60c28045019208a416886190c3e092406d82190dce350c6be803104a5032e7ff80d7085d032612881850421014e029812c818f166c0a591048187067c00f80350003199c0008179054a3062050c667000205e46104091808a002400f81a106f601a4060848304663dfc32d87c50f8e1b043d090490346065c1a285ff07c901b60228008809b0134034c1b7018215340178091001200d40e680a104ee01a403640a1803e02840d04091818206dc01782d11ffe01140d082770122068c15380c3039a35dc87a8d588187011413b837f005e036c00a825f01f218b413886f50df2351438a86d70c320a7413c9189032d024616880911eb60732048c02f1ffe0684168865d1aee1f143608385067a38340cb406d8dde0682034c1fb039a006600c911321fd013602681f500d201b45a440698f5600bc29e86ab01221ce2026c0690d560132050cd770f8a10f44558232812b007c01980c28123155429e81f5188237bc72f84190a4a1944267915b096101b613f8d5f1ac2391c0684059859609fc6f290a100da39cc6be829921123ec2026c02f0a7a15542c08495005e14f42aa857f1e960f1c04a8581193e2dbc0268013037201640488c38809b133c2d28435009902562aa802f0a7a15fc6f684fa809b029c0264091935206444ba404d8c160132015c02b002501360268b9f174e02445d0404d809a322c04a8c98809b02840268c84818b02bc7188473021d01ae088810f00d6433a05ec015001102ee70d85310cce3062041c08300be065a05bc01f0242049405c846f040a0fec0858b88816308dc3558a3b0bfe02c448080b712ee01fc11b80bb13aa2eb46619157014e101c4298a6e81770a2411b40b7846e1aac11b8a3b1f4a3d645248a5f0486155481390fb00ba199c68140b18e3a08da051c40f014502ae00280b101560d540eb81e303ba37246af80b51ca612bc3298f43029a0a141ba40b1800a075c0f180b1016b372471b87391d5a144c37940b1800a078c058853d0e7102c600280b1016a0d547298dc90d563ddc7a140b59abe0012058c0050d56078c7ca8004815b13247cf40ab83f207dc0a640a3995e325c0488c8880c70b44031404d87c60132041c083009902861ee804c812b0f5c026409187aa0132001c5590005023e377802e80430084100408980660022043c06b205d02060ac800504ee17fc1a78081042208dc32d85331c0a187c37781fe8103001413b834f0bfe0e7c11b405f81020132023c04d0bfa330a020c2d1008e017c02040678bfa0132031c0670849004600b80110229017e16880d31ba212da02cc3b700990156152810c80a7015c6c981ba807310340ae804c806b015c004c03900120d4406482f1006a004c064803900120d440f98e231bda19f4208855905820ffa01ac0c9003e076c0758035007200241a882d903e6014c3b182dd02ae3f7c125917b1bb620c46b190e480a714cc25381870a9e07c46a1876d0e56415c262845f01e5002613a80390192014c00480eb068e01541c181050bfe00d4299865b1c0a186410580c480ab00d4064801f03b609d400480eb030a)) (q (ReplayFast.packedGroup 6 0x11c00b8014808f00640234081868e0202044c021008d013e25f804e810f006415e408181520d6c7eb40799c5e01e4510861f091a0b9404183791f821f1c3d0864513cd01e6330816105ca199c00581790032308a027c041187205ac0c4804f030e455c4e6406380c601e203dc0412186035203bc179017501ce0208110808f182c023406f811630e2026c00b009901a600386a680ab027447240218042006c02a406382c2058c4aa4049802e012202dc00b09f500461c1801080af01dc17d8c1880a3000c005802f022e00640288bad00fe40da028c02f218605d412c8c1c801701ac01383550016012a024c0090065009e1658030803b0b4405982b500b5002e005801900e5002e037800b003a3192005c04906ae002c7788355003a0e0c0288513004e015c5cb807680af01241ab838321a5002e03d8069009200741aa8357060202041c1805700c640341ba828b050e031c2e8800a810301ec024808100d20c04636408180920d5c040807681071974183408180f601a40248355003a028c744835723062e5c1c1805700c64034785407b803a01ea024c01d03d6012403dc0a309be00f2024c01d03d607b40a480490032000c0be403f800e00fa03cc15f139501ce7d281c3004501c60338bd880df02ac035406d8a661a4a000c0df000101ae064800080d301c40004027804e0002031c0ad0001018605a800080b701ac000405980f6000202bc51700010156164800080a7047c00040519f3e0002025c1310001010638e8000807f0984000403d9abe000201bc853000100d67a5800080673a5400040319f020002016ce53000100ae2c28000804b392c00040239b920002010c553000100762778000803713b400040198d56000200bc495000100562c08000802315fc000400f8af20002006c5750001002629e8000800f155400040059eea0002001c2890003001c00281c100020034003800503820064001800905a2035c08d8385040a088c046830106de003c33e84110dc20cec02080dc801f000c00382a5000a070400482d109f2344a006c0050382001c00182570011001e00a801d0022000c00482d1001e3d6c0158717000e02e406b801b004a008a003c00f000a070400c800300120b447ad8e4f002a001c00b804b001a36dc032813c802f000c00482d1169e00640078f5b005600140e081b90ab20054003801d047a0bf417a8205220a04ec3548c25169604f40698522801f000c00482d1000a008406b8f5b001e005a010c00300120b4400c8081003a3d6c0158021040a3d9418082fd0a2243ec0028011000600241688dff028e03440c28c348043000c00482d11eb6003c0028017806205ca00ac00300120b447ad800300123ffc00d8015000a070400c837b019d003e00281c104f600fa003c02b000600240078007002e018c0fc82812111007600180bc802b0044001800905a24462002c003002a00247ff8005005d00560028001000a000c00482d11eb6065c2ff8015032e068c034801100060024168805104bd00460088003001200740308f70803b00442f380030012046c78482d1078605c4001800905a2004478480cb000a10440504011803a0064001800905a20044157803d0b8600147ad844f1cd6182c326860506620bd47928ff5012639ec28c81b902aa0dd2008c01d00060024016860b0132024c031811b05a23d6c010801900222d042f083c2805b001400e801900060024168844f0c163a4c1ac83f90132024c031802d0ab212b45a384e309c236dc7418f84805b006415381b9185d007600e802b005a000c0048fff067a17d4083861f0a6e0344702402d803a001400d801900060024168837b02b2182c0cb8e2f02ca3d6c0a3802d0f7e1f246a186c501b238a4073805a805b000c0049011005a041a015c00300650076001800905a2182c00e8c4b173600ac132818b187e1a7c2e18c6b0c0a00b43068c690c6e318c78b8c64805b0b4424b8fd28057312c62e8269173500966ff8b4f045d00760018ec5001100660368003800a000c060802b04ee154400e82e5004a00640d04025800a0092015c00500060242012c003011d007602b8003000a0732001c057000607040b64003804a00ac0e08117003a000c01b80bf0906318a015c117018500960128057041a045c208802b0006026c06d906b00a603b41a68bee8057083408b802b022200b45f6402b804a19f42088559022e015c10681c100561bbc23c813500fa39cc04380c48057015c0e0802a804b070402b80250057015402940258382015c35880038512045c0448025000a045c01a809b0546036c001801f030217645ce812f01da0e047ab80b68007045c00f80790512000c015806900fe017c02c80730106026c06d8611014a052417380571082056405c81b9061e03b41c0912100dd020e02c8289022e000c015806900fe007c01a808305ce05940898e3f02c2307a041c07300b230ba039c289022e000c015806900fe004c00f82be80df39140a8914100e62fac6388bf080b30a2408b8003005613e2001c08300060a2408b803500b201bc2788133054a199c04a80db190102565ff811d1a1d020e001805909e20a2400f80e7022e00d4099808300fe073411985330bfe0252041c19702b2059408981611f5e3e3c2cb8363042a1efa037c289006d016614480050105) (ReplayFast.packedGroup 5 0x20e41a882d922f6092c19b88570026439402a8b3d056500861a78013802a000c05880051b26271a001c0190026070400181788027000c010838900260d4401381c12146375c72c8049009d009e02d80268043008402f801f0c1601c2013c05f003e2f52010c01b1971007e01e8015004e00840588029000a00bc0e0807b003e3a4c016805d003200546118d390bfe05ea016c029005e07040108839005a164c01185950ca644dc0fe80a508122de200fc02100260014013801f006a20e400c8037009d00d600a8005004e02c401081c1006900be00a8029000a009c0588021003e070400d802f006b01740318c20805f007c00d8027004200a40e080911072148c03040298382024401440218382024401080298076000c0bb4021804e00a400f803d000a368c2c5801900460084029826e805300f45db866700520ccc1a8801900463ac41c34029807a199c5db802703820194795808f053d007e0e0808a8023007c008808d00ee187c502808313ba19146a3806c804f006476381c1057a0282005c00b009a00bc00c8088802b011c00a800b005e01640264015841a005401a807300fe012c01380670052453a013c20d002a00d4039802700fe006c00c8c08806b009c00c80890032000c1068052804f004c0e08015030e00d40258026806b00540c3807f0382083461c804117f9009e00a807f041a009c020802997ea003c5f94027985e003c6164015802a000c106802700e627d4040801917f9005600a81fb041a0064029820d00e60054005802f03f600d40348185187202740144069811a2c42014c0a3005100d60178ded0026061c61c8035065601aa029c05300d200f487682cb00fa2d3c04d80951c8e3dca028c0511749005e03c801680a3046400b401180a2005a003c00700210106020821280bf017c00b40a580823b9a014c029002d010e02080428147010457440a180823a9a04ec0410369026e02083d88133001c23b409780823cd2009c0410025025602080e48127010486640918082430a047c041064902368ab8016810f010478d4085808236b2040c0ed002d01fe077801680ef123400b405580fe005a025c483002f001c0208017002a025c00c86a7007a17a4001800b00aa01dc03580271cda3a1402584550c3e01040178b6505ee41a484080e5036a19ec0de40778082000c00c800b0a71015602080030032002c45a8076802f000c00c800b00aa22d400b40559cb2060402a4001800e01044398e591d8e07d400c86a70716021c0358085025600048404055808200f43368003002a002c0178055013a0204476408b8082029a00bc0410a71005600380090032))) (q (q (ReplayFast.packedGroup 3 0x10c1ac8f0f0109001e001801f000e1842008c011002641244398e59034e3b1c0fa81c1070a3b2c1ba8209012e0262008c015002621cc8248e591d8e07d40e080110596005c765801d06e9005e00f809f0cce000c00280568023005400988731cb241240fa81c100223b2c78540118006001400f861100b60a441498ef1004a005c00840158026000c182401380263d6c00a80130162008401380150006001400f89c700aa2e3a009c0150162000c002801f0026008401389cb138e17fc32f8055172644ac5c84027802a0084001801f18262e3402f8055003628c412d8a3c8043005400180050089004e0108003003e) (ReplayFast.packedGroup 2 0xf2001c0010006006c02340038022000c00f81c1037200640374001800200c400f80030022192c0e08005000e0274165809300a1001e004800718c9000600f8001007e017c5d240019d8e07d400f80030c960044018801d06ea053c0098f5d00020b8a009c03110e63b1c0fa801f0006184400880050382)) (q (ReplayFast.packedGroup 1 0x440e08001008e006c831800f1f4a021a002c0030002011c00d8ec7003e001401c8075004500160018e590022070400080470036413c019802b2152) (ReplayFast.packedGroup 0 0x58003000a0004023801b002200cc006803d21521a8a001c0031cb2))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok25815 : (runProg 6 (evenMask 217) (s25815,get4 s25815 0) p25815).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.H2 := by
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
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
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
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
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
  have Z306 := (m.upC 6 0 [7, 2, 22] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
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
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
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
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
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
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z942 := (m.upC 18 0 [19, 22, 2] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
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
  have Z1042 := (m.sepC 20 (by decide))
  have Z1056 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1171 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1174 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1273 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1415 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1422 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1428 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1429 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1433 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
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
  have Z1493 := (m.upC 28 1 [24, 20] (by decide))
  have Z1494 := (m.upC 28 1 [24, 12] (by decide))
  have Z1496 := (m.upC 28 1 [20, 12] (by decide))
  have Z1499 := (m.lowC 28 1 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1567 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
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
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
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
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2000 := (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2037 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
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
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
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
  have Z2313 := (m.upC 44 1 [45, 46] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2317 := (m.upC 44 1 [45, 12] (by decide))
  have Z2318 := (m.upC 44 1 [46, 40] (by decide))
  have Z2319 := (m.upC 44 1 [46, 36] (by decide))
  have Z2321 := (m.upC 44 1 [46, 12] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2324 := (m.upC 44 1 [40, 12] (by decide))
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
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2397 := (m.upC 46 0 [44, 38, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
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
  have Z2574 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2587 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2589 := (m.upC 50 0 [48, 58, 34] (by decide))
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
  have Z2637 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2639 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2745 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2793 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2794 := (m.upC 54 0 [55, 50, 22] (by decide))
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
  have Z2901 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2916 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3007 := (m.upC 58 0 [59, 50, 42] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3043 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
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
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3946 := (m.poolC true [41] [16, 32] 0 1 (by decide))
  have Z3973 := (m.poolC true [7, 11] [16] 0 0 (by decide))
  have Z3979 := (m.poolC true [7, 13] [32] 0 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3983 := (m.poolC true [7, 14] [32] 0 0 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4011 := (m.poolC true [7, 35] [32] 0 0 (by decide))
  have Z4015 := (m.poolC true [7, 37] [32] 0 0 (by decide))
  have Z4017 := (m.poolC true [7, 38] [16] 0 0 (by decide))
  have Z4019 := (m.poolC true [7, 38] [32] 0 0 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4023 := (m.poolC true [7, 41] [32] 0 0 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4029 := (m.poolC true [7, 47] [16] 0 0 (by decide))
  have Z4031 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4051 := (m.poolC true [11, 13] [32] 0 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4053 := (m.poolC true [11, 14] [16] 0 0 (by decide))
  have Z4055 := (m.poolC true [11, 14] [32] 0 0 (by decide))
  have Z4065 := (m.poolC true [11, 22] [16] 0 0 (by decide))
  have Z4069 := (m.poolC true [11, 25] [16] 0 0 (by decide))
  have Z4083 := (m.poolC true [11, 35] [32] 0 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4087 := (m.poolC true [11, 37] [32] 0 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4089 := (m.poolC true [11, 38] [16] 0 0 (by decide))
  have Z4091 := (m.poolC true [11, 38] [32] 0 0 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4095 := (m.poolC true [11, 41] [32] 0 0 (by decide))
  have Z4099 := (m.poolC true [11, 42] [32] 0 0 (by decide))
  have Z4103 := (m.poolC true [11, 47] [32] 0 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4127 := (m.poolC true [13, 19] [32] 0 0 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4139 := (m.poolC true [13, 25] [32] 0 0 (by decide))
  have Z4143 := (m.poolC true [13, 26] [32] 0 0 (by decide))
  have Z4144 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4151 := (m.poolC true [13, 35] [32] 0 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4159 := (m.poolC true [13, 38] [32] 0 0 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4163 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4171 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4201 := (m.poolC true [14, 25] [16] 0 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4203 := (m.poolC true [14, 25] [32] 0 0 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4222 := (m.poolC true [14, 38] [16] 1 0 (by decide))
  have Z4223 := (m.poolC true [14, 38] [32] 0 0 (by decide))
  have Z4224 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4235 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4277 := (m.poolC true [19, 37] [16] 0 0 (by decide))
  have Z4288 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4369 := (m.poolC true [22, 25] [16] 0 0 (by decide))
  have Z4390 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4392 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4397 := (m.poolC true [22, 42] [16] 0 0 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4437 := (m.poolC true [25, 38] [16] 0 0 (by decide))
  have Z4439 := (m.poolC true [25, 38] [32] 0 0 (by decide))
  have Z4441 := (m.poolC true [25, 41] [16] 0 0 (by decide))
  have Z4443 := (m.poolC true [25, 41] [32] 0 0 (by decide))
  have Z4447 := (m.poolC true [25, 42] [32] 0 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4481 := (m.poolC true [26, 38] [16] 0 0 (by decide))
  have Z4487 := (m.poolC true [26, 41] [32] 0 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4555 := (m.poolC true [35, 37] [32] 0 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4559 := (m.poolC true [35, 38] [32] 0 0 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4563 := (m.poolC true [35, 41] [32] 0 0 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4567 := (m.poolC true [35, 42] [32] 0 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4591 := (m.poolC true [37, 38] [32] 0 0 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4602 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4623 := (m.poolC true [38, 41] [32] 0 0 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4625 := (m.poolC true [38, 42] [16] 0 0 (by decide))
  have Z4627 := (m.poolC true [38, 42] [32] 0 0 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4631 := (m.poolC true [38, 47] [32] 0 0 (by decide))
  have Z4632 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4655 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4675 := (m.poolC true [42, 47] [32] 0 0 (by decide))
  have Z4676 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 26, 38] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 38, 42] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [12] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 27] [12] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [12] 1 0 (by decide))
  have Z6110 := (m.poolC false [6, 15] [12] 1 0 (by decide))
  have Z6166 := (m.poolC false [6, 63] [12] 1 0 (by decide))
  have Z6174 := (m.poolC false [9, 15] [12] 1 0 (by decide))
  have Z6234 := (m.poolC false [10, 15] [12] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [12] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [12] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [12] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [12] 1 0 (by decide))
  have Z6309 := (m.poolC false [15, 33] [12] 0 0 (by decide))
  have Z6310 := (m.poolC false [15, 33] [12] 1 0 (by decide))
  have Z6313 := (m.poolC false [15, 34] [12] 0 0 (by decide))
  have Z6314 := (m.poolC false [15, 34] [12] 1 0 (by decide))
  have Z6317 := (m.poolC false [15, 39] [12] 0 0 (by decide))
  have Z6318 := (m.poolC false [15, 39] [12] 1 0 (by decide))
  have Z6321 := (m.poolC false [15, 43] [12] 0 0 (by decide))
  have Z6322 := (m.poolC false [15, 43] [12] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 51] [12] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 53] [12] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 54] [12] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 57] [12] 1 0 (by decide))
  have Z6341 := (m.poolC false [15, 58] [12] 0 0 (by decide))
  have Z6342 := (m.poolC false [15, 58] [12] 1 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [12] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 43] [12] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [12] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 43] [12] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [12] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 43] [12] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6626 := (m.poolC false [39, 63] [12] 1 0 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6662 := (m.poolC false [51, 57] [12] 1 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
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
  have Z6791 := (m.poolC false [3, 15, 58] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 58] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 58] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 57] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 57, 63] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 58] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [10, 15, 53] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [10, 15, 57] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 15, 58] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [10, 58, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 57] [] 0 0 (by decide))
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
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 57] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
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
  have Z7480 := (m.poolC false [15, 53, 57] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 53, 58] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 54, 57] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 54, 58] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 57, 58] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 58, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 63] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 58] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 43, 57] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  intro h16 h24 h44 h56 h60 h62 h64 h80 h84 h86 h96 h103 h106 h120 h124 h126 h127
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u1 := Z1
  have u65 := Z2
  have u22 := (R u86 Z1095 86)
  have u29 := Z1466
  have u93 := Z1467
  have u94 := (R u96 (R u93 (R u86 Z1528 86) 93) 96)
  have u95 := (R u127 (R u96 (R u93 Z1583 93) 96) 127)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u61 := (R u62 (R u45 (R u29 Z3115 29) 45) 62)
  have u125 := (R u127 (R u109 (R u93 Z3147 93) 109) 127)
  have good : Claims4 f s25815 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4083,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R Z695 u16 16),Z5118,(R Z695 u16 16),(R Z695 u16 16)⟩,⟨Z1861,(R (R Z7117 u24 24) u64 64),Z1861,Z1861⟩,(R u60 Z2648 60)⟩,⟨⟨Z159,Z4452,Z159,Z159⟩,⟨(R u93 (R u86 Z1076 86) 93),(R Z5327 u84 84),(R u93 (R u86 Z1076 86) 93),(R u93 (R u86 Z1076 86) 93)⟩,⟨Z2039,(R (R Z7441 u16 16) u80 80),Z2039,Z2039⟩,(R u60 Z3054 60)⟩,⟨⟨Z331,(R Z4777 u106 106),Z331,Z331⟩,⟨Z1349,(R Z5626 u103 103),Z1349,Z1349⟩,⟨(R u45 Z2297 45),Z7620,(R u45 Z2297 45),(R u45 Z2297 45)⟩,Z3489⟩,⟨⟨Z512,(R Z4942 u84 84),Z512,Z512⟩,⟨(R u29 Z1567 29),Z6510,(R u29 Z1567 29),(R u29 Z1567 29)⟩,(R Z2485 u80 80),Z3741⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4134,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R Z776 u95 95),(R Z5158 u106 106),(R Z776 u95 95),(R Z776 u95 95)⟩,⟨Z1924,(R Z7275 u44 44),Z1924,Z1924⟩,(R u86 Z2770 86)⟩,⟨⟨Z189,(R Z4596 u106 106),Z189,Z189⟩,⟨(R (R u86 Z1147 86) u94 94),(R Z5358 u84 84),(R (R u86 Z1147 86) u94 94),(R (R u86 Z1147 86) u94 94)⟩,⟨(R (R Z2080 u103 103) u120 120),(R (R (R Z7461 u16 16) u44 44) u80 80),(R (R Z2080 u103 103) u120 120),(R (R Z2080 u103 103) u120 120)⟩,(R u127 (R Z3258 u125 125) 127)⟩,⟨⟨(R (R Z374 u16 16) u24 24),Z4820,(R (R Z374 u16 16) u24 24),(R (R Z374 u16 16) u24 24)⟩,⟨Z1388,(R (R Z5761 u103 103) u106 106),Z1388,Z1388⟩,⟨(R u109 Z2324 109),(R Z7734 u44 44),(R u109 Z2324 109),(R u109 Z2324 109)⟩,Z3572⟩,⟨⟨Z546,(R Z4984 u106 106),Z546,Z546⟩,⟨Z1736,(R (R Z6784 u16 16) u80 80),Z1736,Z1736⟩,(R u113 Z2518 113),Z3829⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4172,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z936,Z5222,Z936,Z936⟩,⟨Z1962,(R (R Z7400 u16 16) u80 80),Z1962,Z1962⟩,(R (R u56 (R Z2864 u24 24) 56) u64 64)⟩,⟨⟨(R Z270 u22 22),Z4675,(R Z270 u22 22),(R Z270 u22 22)⟩,⟨Z1187,Z5512,Z1187,Z1187⟩,⟨Z2209,(R (R Z7477 u16 16) u80 80),Z2209,Z2209⟩,Z3333⟩,⟨⟨(R Z404 u80 80),(R Z4868 u103 103),(R Z404 u80 80),(R Z404 u80 80)⟩,⟨(R u60 Z1417 60),(R (R Z6042 u16 16) u80 80),(R u60 Z1417 60),(R u60 Z1417 60)⟩,(R u109 Z2364 109),Z3644⟩,⟨⟨Z565,(R Z5036 u106 106),Z565,Z565⟩,⟨Z1789,(R Z6826 u24 24),Z1789,Z1789⟩,(R u113 Z2551 113),Z3874⟩⟩,⟨⟨⟨(R u1 Z104 1),(R Z4277 u84 84),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z988,Z5252,Z988,Z988⟩,⟨Z1996,(R (R (R Z7425 u16 16) u24 24) u80 80),Z1996,Z1996⟩,(R u62 Z2965 62)⟩,⟨⟨(R u86 Z292 86),Z4754,(R u86 Z292 86),(R u86 Z292 86)⟩,⟨(R u93 Z1293 93),(R Z5560 u103 103),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z2236,(R Z7508 u24 24),Z2236,Z2236⟩,Z3417⟩,⟨⟨Z475,Z4912,Z475,Z475⟩,⟨(R u29 Z1471 29),(R (R (R Z6322 u16 16) u44 44) u80 80),(R u29 Z1471 29),(R u29 Z1471 29)⟩,(R (R Z2456 u44 44) u64 64),Z3688⟩,⟨⟨Z607,(R Z5078 u84 84),Z607,Z607⟩,⟨Z1831,(R (R (R Z6939 u16 16) u44 44) u80 80),Z1831,Z1831⟩,(R u113 Z2602 113),Z4011⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4089 u103 103),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R (R Z721 u80 80) u94 94),Z5122,(R (R Z721 u80 80) u94 94),(R (R Z721 u80 80) u94 94)⟩,⟨Z1865,(R (R Z7157 u44 44) u64 64),Z1865,Z1865⟩,(R (R Z2678 u84 84) u124 124)⟩,⟨⟨Z164,Z4555,Z164,Z164⟩,⟨(R u86 Z1124 86),(R (R Z5333 u84 84) u106 106),(R u86 Z1124 86),(R u86 Z1124 86)⟩,⟨(R u56 Z2044 56),(R (R (R Z7446 u16 16) u44 44) u80 80),(R u56 Z2044 56),(R u56 Z2044 56)⟩,(R (R u60 (R Z3073 u44 44) 60) u64 64)⟩,⟨⟨Z343,(R Z4787 u84 84),Z343,Z343⟩,⟨(R Z1356 u94 94),Z5638,(R Z1356 u94 94),(R Z1356 u94 94)⟩,⟨(R u45 Z2302 45),(R Z7637 u24 24),(R u45 Z2302 45),(R u45 Z2302 45)⟩,Z3498⟩,⟨⟨Z522,(R Z4947 u84 84),Z522,Z522⟩,⟨(R u96 (R (R (R Z1655 u80 80) u94 94) u95 95) 96),(R (R Z6716 u16 16) u80 80),(R u96 (R (R (R Z1655 u80 80) u94 94) u95 95) 96),(R u96 (R (R (R Z1655 u80 80) u94 94) u95 95) 96)⟩,(R u113 Z2506 113),Z3760⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4144,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u49 (R u1 Z850 1) 49),(R Z5167 u103 103),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1940,(R (R Z7296 u16 16) u80 80),Z1940,Z1940⟩,(R u56 Z2793 56)⟩,⟨⟨(R Z193 u84 84),Z4603,(R Z193 u84 84),(R Z193 u84 84)⟩,⟨(R Z1170 u24 24),(R Z5377 u84 84),(R Z1170 u24 24),(R Z1170 u24 24)⟩,⟨(R u45 Z2096 45),(R (R Z7465 u16 16) u80 80),(R u45 Z2096 45),(R u45 Z2096 45)⟩,(R u127 (R (R Z3263 u95 95) u125 125) 127)⟩,⟨⟨Z380,(R Z4830 u103 103),Z380,Z380⟩,⟨Z1395,(R Z5790 u103 103),Z1395,Z1395⟩,⟨(R u45 Z2330 45),Z7742,(R u45 Z2330 45),(R u45 Z2330 45)⟩,Z3589⟩,⟨⟨Z551,(R Z4994 u103 103),Z551,Z551⟩,⟨Z1754,(R (R Z6788 u16 16) u80 80),Z1754,Z1754⟩,(R u49 Z2523 49),Z3833⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4201,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z953,(R Z5228 u106 106),Z953,Z953⟩,⟨Z1966,(R (R (R Z7410 u16 16) u64 64) u80 80),Z1966,Z1966⟩,(R Z2916 u61 61)⟩,⟨⟨Z277,(R Z4735 u84 84),Z277,Z277⟩,⟨(R Z1198 u95 95),Z5516,(R Z1198 u95 95),(R Z1198 u95 95)⟩,⟨(R Z2213 u44 44),(R (R (R Z7482 u16 16) u64 64) u80 80),(R Z2213 u44 44),(R Z2213 u44 44)⟩,Z3341⟩,⟨⟨(R u65 Z434 65),(R (R Z4876 u103 103) u106 106),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1427,(R (R Z6234 u16 16) u80 80),Z1427,Z1427⟩,(R u45 Z2384 45),Z3653⟩,⟨⟨(R (R Z588 u16 16) u44 44),Z5059,(R (R Z588 u16 16) u44 44),(R (R Z588 u16 16) u44 44)⟩,⟨(R Z1813 u103 103),Z6842,(R Z1813 u103 103),(R Z1813 u103 103)⟩,(R u113 Z2555 113),Z3878⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z4390 u103 103),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z997,Z5271,Z997,Z997⟩,⟨Z2001,(R (R (R Z7429 u16 16) u24 24) u80 80),Z2001,Z2001⟩,(R (R Z2996 u106 106) u124 124)⟩,⟨⟨Z304,Z4759,Z304,Z304⟩,⟨Z1322,Z5572,Z1322,Z1322⟩,⟨Z2240,Z7552,Z2240,Z2240⟩,Z3452⟩,⟨⟨Z488,(R Z4921 u84 84),Z488,Z488⟩,⟨(R u29 Z1477 29),(R (R Z6338 u16 16) u80 80),(R u29 Z1477 29),(R u29 Z1477 29)⟩,(R (R (R Z2460 u16 16) u44 44) u64 64),Z3712⟩,⟨⟨(R Z614 u80 80),(R Z5082 u84 84),(R Z614 u80 80),(R Z614 u80 80)⟩,⟨(R Z1840 u44 44),(R (R Z7053 u16 16) u80 80),(R Z1840 u44 44),(R Z1840 u44 44)⟩,(R u113 Z2612 113),(R Z4020 u103 103)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4099,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R Z746 u16 16),Z5132,(R Z746 u16 16),(R Z746 u16 16)⟩,⟨Z1869,(R (R Z7193 u16 16) u80 80),Z1869,Z1869⟩,(R u113 Z2714 113)⟩,⟨⟨Z172,(R Z4563 u106 106),Z172,Z172⟩,⟨(R u86 Z1133 86),(R Z5342 u84 84),(R u86 Z1133 86),(R u86 Z1133 86)⟩,⟨(R u56 Z2049 56),(R (R Z7451 u16 16) u80 80),(R u56 Z2049 56),(R u56 Z2049 56)⟩,(R (R u60 (R Z3078 u44 44) 60) u64 64)⟩,⟨⟨(R Z350 u103 103),(R (R Z4792 u84 84) u106 106),(R Z350 u103 103),(R Z350 u103 103)⟩,⟨Z1368,(R Z5672 u103 103),Z1368,Z1368⟩,⟨(R u109 Z2313 109),(R Z7665 u24 24),(R u109 Z2313 109),(R u109 Z2313 109)⟩,Z3536⟩,⟨⟨Z531,Z4970,Z531,Z531⟩,⟨(R u49 (R u1 Z1675 1) 49),Z6758,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,(R u113 Z2510 113),Z3764⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4156,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u113 (R u65 Z876 65) 113),(R Z5195 u84 84),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1948,(R (R Z7301 u16 16) u80 80),Z1948,Z1948⟩,(R u127 Z2831 127)⟩,⟨⟨(R u65 Z227 65),(R Z4625 u103 103),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1174,(R Z5385 u84 84),Z1174,Z1174⟩,⟨(R Z2133 u106 106),(R (R (R Z7469 u16 16) u44 44) u80 80),(R Z2133 u106 106),(R Z2133 u106 106)⟩,Z3319⟩,⟨⟨Z386,Z4839,Z386,Z386⟩,⟨Z1406,(R (R Z5817 u103 103) u106 106),Z1406,Z1406⟩,⟨(R u45 Z2334 45),Z7770,(R u45 Z2334 45),(R u45 Z2334 45)⟩,Z3620⟩,⟨⟨Z557,(R Z5014 u106 106),Z557,Z557⟩,⟨(R Z1762 u106 106),(R Z6799 u44 44),(R Z1762 u106 106),(R Z1762 u106 106)⟩,(R u49 Z2527 49),Z3859⟩⟩,⟨⟨⟨(R u1 Z90 1),Z4219,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z960,(R Z5239 u103 103),Z960,Z960⟩,⟨Z1971,(R (R Z7415 u16 16) u80 80),Z1971,Z1971⟩,(R u113 Z2933 113)⟩,⟨⟨Z284,Z4741,Z284,Z284⟩,⟨(R u96 (R u86 Z1241 86) 96),(R Z5525 u106 106),(R u96 (R u86 Z1241 86) 96),(R u96 (R u86 Z1241 86) 96)⟩,⟨Z2219,(R (R (R Z7487 u16 16) u64 64) u80 80),Z2219,Z2219⟩,Z3359⟩,⟨⟨(R u65 Z447 65),(R Z4884 u106 106),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u96 Z1440 96),(R (R Z6306 u16 16) u80 80),(R u96 Z1440 96),(R u96 Z1440 96)⟩,(R u45 Z2397 45),Z3674⟩,⟨⟨Z593,Z5064,Z593,Z593⟩,⟨Z1818,Z6857,Z1818,Z1818⟩,Z2574,Z3973⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4402,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1004,Z5279,Z1004,Z1004⟩,⟨Z2031,(R (R (R (R Z7433 u16 16) u24 24) u64 64) u80 80),Z2031,Z2031⟩,(R u60 Z3007 60)⟩,⟨⟨Z310,Z4763,Z310,Z310⟩,⟨Z1330,(R Z5609 u103 103),Z1330,Z1330⟩,⟨Z2277,(R Z7572 u24 24),Z2277,Z2277⟩,Z3458⟩,⟨⟨Z499,Z4927,Z499,Z499⟩,⟨(R u93 Z1494 93),Z6350,(R u93 Z1494 93),(R u93 Z1494 93)⟩,Z2469,Z3719⟩,⟨⟨(R u45 (R u29 Z634 29) 45),Z5105,(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨Z1850,(R (R Z7073 u16 16) u80 80),Z1850,Z1850⟩,(R u113 Z2616 113),Z4031⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z4124,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z768,(R Z5150 u106 106),Z768,Z768⟩,⟨(R u109 Z1905 109),(R (R Z7199 u16 16) u80 80),(R u109 Z1905 109),(R u109 Z1905 109)⟩,Z2734⟩,⟨⟨Z180,Z4572,Z180,Z180⟩,⟨(R (R u86 Z1142 86) u94 94),(R Z5346 u84 84),(R (R u86 Z1142 86) u94 94),(R (R u86 Z1142 86) u94 94)⟩,⟨Z2071,(R (R Z7455 u16 16) u80 80),Z2071,Z2071⟩,(R (R u62 (R Z3182 u61 61) 62) u64 64)⟩,⟨⟨Z354,Z4814,Z354,Z354⟩,⟨Z1382,(R Z5688 u106 106),Z1382,Z1382⟩,⟨(R u109 Z2318 109),Z7702,(R u109 Z2318 109),(R u109 Z2318 109)⟩,Z3543⟩,⟨⟨Z542,Z4974,Z542,Z542⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R Z6780 u16 16) u80 80),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,(R u113 Z2514 113),Z3774⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4164 u106 106),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R Z908 u22 22),(R (R Z5200 u84 84) u103 103),(R Z908 u22 22),(R Z908 u22 22)⟩,⟨Z1954,(R (R (R Z7306 u16 16) u64 64) u80 80),Z1954,Z1954⟩,(R u56 Z2846 56)⟩,⟨⟨Z247,(R Z4632 u103 103),Z247,Z247⟩,⟨Z1180,(R (R Z5397 u84 84) u106 106),Z1180,Z1180⟩,⟨(R Z2157 u44 44),(R (R (R (R Z7473 u16 16) u44 44) u64 64) u80 80),(R Z2157 u44 44),(R Z2157 u44 44)⟩,Z3325⟩,⟨⟨Z395,Z4844,Z395,Z395⟩,⟨(R Z1411 u95 95),Z5974,(R Z1411 u95 95),(R Z1411 u95 95)⟩,⟨(R u45 Z2338 45),(R Z7841 u64 64),(R u45 Z2338 45),(R u45 Z2338 45)⟩,Z3637⟩,⟨⟨Z561,Z5023,Z561,Z561⟩,⟨Z1782,Z6815,Z1782,Z1782⟩,(R u49 Z2531 49),Z3864⟩⟩,⟨⟨⟨(R u1 Z100 1),(R Z4227 u106 106),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R Z983 u84 84),Z5248,(R Z983 u84 84),(R Z983 u84 84)⟩,⟨Z1976,(R (R Z7421 u16 16) u80 80),Z1976,Z1976⟩,(R u62 (R u60 Z2947 60) 62)⟩,⟨⟨Z288,Z4745,Z288,Z288⟩,⟨(R u93 Z1281 93),Z5546,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z2224,(R Z7494 u44 44),Z2224,Z2224⟩,Z3392⟩,⟨⟨Z460,Z4907,Z460,Z460⟩,⟨(R (R Z1463 u84 84) u124 124),(R (R Z6314 u16 16) u80 80),(R (R Z1463 u84 84) u124 124),(R (R Z1463 u84 84) u124 124)⟩,(R u127 (R u109 Z2420 109) 127),Z3680⟩,⟨⟨Z600,Z5068,Z600,Z600⟩,⟨Z1824,(R Z6873 u64 64),Z1824,Z1824⟩,(R u49 Z2587 49),Z3984⟩⟩,⟨⟨⟨Z141,(R Z4441 u106 106),Z141,Z141⟩,⟨Z1042,(R Z5287 u103 103),Z1042,Z1042⟩,⟨Z2035,(R (R (R Z7437 u16 16) u44 44) u80 80),Z2035,Z2035⟩,(R u127 Z3042 127)⟩,⟨⟨Z320,Z4772,Z320,Z320⟩,⟨Z1341,(R Z5618 u106 106),Z1341,Z1341⟩,⟨(R (R Z2291 u106 106) u124 124),Z7583,(R (R Z2291 u106 106) u124 124),(R (R Z2291 u106 106) u124 124)⟩,Z3464⟩,⟨⟨(R Z508 u106 106),Z4931,(R Z508 u106 106),(R Z508 u106 106)⟩,⟨(R u62 (R u29 Z1507 29) 62),(R Z6422 u44 44),(R u62 (R u29 Z1507 29) 62),(R u62 (R u29 Z1507 29) 62)⟩,Z2478,Z3733⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z5109,(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨Z1854,(R (R Z7077 u16 16) u80 80),Z1854,Z1854⟩,(R u60 Z2637 60),Z4053⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z4084,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z696,(R Z5119 u103 103),Z696,Z696⟩,⟨Z1862,Z7146,Z1862,Z1862⟩,(R (R Z2675 u120 120) u124 124)⟩,⟨⟨Z160,(R Z4481 u103 103),Z160,Z160⟩,⟨(R u93 (R u86 Z1077 86) 93),(R Z5328 u84 84),(R u93 (R u86 Z1077 86) 93),(R u93 (R u86 Z1077 86) 93)⟩,⟨(R u56 Z2040 56),(R (R Z7442 u16 16) u80 80),(R u56 Z2040 56),(R u56 Z2040 56)⟩,(R u60 Z3056 60)⟩,⟨⟨Z332,Z4778,Z332,Z332⟩,⟨Z1353,(R Z5627 u103 103),Z1353,Z1353⟩,⟨(R u45 Z2298 45),(R Z7631 u64 64),(R u45 Z2298 45),(R u45 Z2298 45)⟩,Z3491⟩,⟨⟨Z515,(R Z4943 u84 84),Z515,Z515⟩,⟨(R u96 Z1650 96),(R Z6626 u64 64),(R u96 Z1650 96),(R u96 Z1650 96)⟩,(R Z2486 u80 80),Z3756⟩⟩,⟨⟨⟨Z35,Z4136,Z35,Z35⟩,⟨(R u49 (R u1 Z840 1) 49),Z5159,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1930,(R Z7291 u64 64),Z1930,Z1930⟩,(R u86 Z2779 86)⟩,⟨⟨(R Z190 u84 84),Z4599,(R Z190 u84 84),(R Z190 u84 84)⟩,⟨Z1148,(R (R Z5374 u84 84) u103 103),Z1148,Z1148⟩,⟨(R (R Z2081 u103 103) u120 120),(R (R Z7462 u16 16) u80 80),(R (R Z2081 u103 103) u120 120),(R (R Z2081 u103 103) u120 120)⟩,(R u127 (R (R Z3259 u95 95) u125 125) 127)⟩,⟨⟨(R (R Z377 u16 16) u24 24),Z4821,(R (R Z377 u16 16) u24 24),(R (R Z377 u16 16) u24 24)⟩,⟨Z1389,(R Z5763 u103 103),Z1389,Z1389⟩,⟨(R u109 Z2326 109),Z7735,(R u109 Z2326 109),(R u109 Z2326 109)⟩,Z3575⟩,⟨⟨Z547,Z4985,Z547,Z547⟩,⟨Z1737,(R (R Z6785 u16 16) u80 80),Z1737,Z1737⟩,(R u113 Z2519 113),Z3830⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4190 u84 84),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z941,Z5223,Z941,Z941⟩,⟨Z1963,(R (R Z7403 u16 16) u80 80),Z1963,Z1963⟩,(R (R u56 (R Z2865 u24 24) 56) u64 64)⟩,⟨⟨(R Z272 u22 22),Z4676,(R Z272 u22 22),(R Z272 u22 22)⟩,⟨Z1193,(R Z5513 u103 103),Z1193,Z1193⟩,⟨(R Z2210 u44 44),(R (R (R Z7478 u16 16) u64 64) u80 80),(R Z2210 u44 44),(R Z2210 u44 44)⟩,Z3335⟩,⟨⟨(R Z405 u80 80),(R Z4869 u106 106),(R Z405 u80 80),(R Z405 u80 80)⟩,⟨Z1421,(R (R Z6110 u16 16) u80 80),Z1421,Z1421⟩,(R (R Z2381 u106 106) u126 126),Z3645⟩,⟨⟨Z567,(R Z5037 u106 106),Z567,Z567⟩,⟨Z1799,Z6839,Z1799,Z1799⟩,(R u113 Z2552 113),Z3875⟩⟩,⟨⟨⟨(R u65 Z115 65),(R (R Z4288 u84 84) u106 106),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z991,Z5253,Z991,Z991⟩,⟨Z1998,(R (R (R Z7426 u16 16) u24 24) u80 80),Z1998,Z1998⟩,(R (R (R Z2993 u106 106) u124 124) u126 126)⟩,⟨⟨(R u86 Z293 86),Z4755,(R u86 Z293 86),(R u86 Z293 86)⟩,⟨Z1304,(R Z5561 u103 103),Z1304,Z1304⟩,⟨Z2237,(R Z7509 u24 24),Z2237,Z2237⟩,Z3422⟩,⟨⟨Z478,(R Z4913 u103 103),Z478,Z478⟩,⟨(R u29 Z1473 29),(R (R Z6326 u16 16) u80 80),(R u29 Z1473 29),(R u29 Z1473 29)⟩,(R (R Z2457 u16 16) u44 44),Z3707⟩,⟨⟨Z611,(R Z5079 u84 84),Z611,Z611⟩,⟨Z1834,(R (R Z6940 u16 16) u80 80),Z1834,Z1834⟩,(R u113 Z2603 113),Z4015⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4091 u103 103),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R Z722 u94 94),Z5128,(R Z722 u94 94),(R Z722 u94 94)⟩,⟨Z1866,(R Z7162 u64 64),Z1866,Z1866⟩,(R (R (R Z2679 u84 84) u120 120) u124 124)⟩,⟨⟨Z165,Z4556,Z165,Z165⟩,⟨(R u86 Z1125 86),(R Z5334 u84 84),(R u86 Z1125 86),(R u86 Z1125 86)⟩,⟨Z2045,(R (R Z7447 u16 16) u80 80),Z2045,Z2045⟩,(R (R u60 Z3074 60) u64 64)⟩,⟨⟨Z347,(R Z4789 u84 84),Z347,Z347⟩,⟨(R Z1358 u94 94),Z5663,(R Z1358 u94 94),(R Z1358 u94 94)⟩,⟨(R u45 Z2303 45),(R Z7640 u24 24),(R u45 Z2303 45),(R u45 Z2303 45)⟩,Z3500⟩,⟨⟨Z524,Z4966,Z524,Z524⟩,⟨(R u96 (R (R (R Z1656 u80 80) u94 94) u95 95) 96),(R (R Z6733 u16 16) u80 80),(R u96 (R (R (R Z1656 u80 80) u94 94) u95 95) 96),(R u96 (R (R (R Z1656 u80 80) u94 94) u95 95) 96)⟩,(R u113 Z2507 113),Z3761⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4151,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u113 (R u65 Z866 65) 113),(R Z5173 u106 106),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1943,(R (R Z7298 u16 16) u80 80),Z1943,Z1943⟩,(R u56 Z2794 56)⟩,⟨⟨Z194,Z4604,Z194,Z194⟩,⟨(R Z1171 u24 24),(R (R Z5382 u84 84) u103 103),(R Z1171 u24 24),(R Z1171 u24 24)⟩,⟨(R u109 Z2121 109),(R (R Z7466 u16 16) u80 80),(R u109 Z2121 109),(R u109 Z2121 109)⟩,(R u127 (R u96 Z3300 96) 127)⟩,⟨⟨Z382,(R Z4831 u106 106),Z382,Z382⟩,⟨Z1396,(R Z5791 u103 103),Z1396,Z1396⟩,⟨(R u45 Z2331 45),Z7745,(R u45 Z2331 45),(R u45 Z2331 45)⟩,Z3591⟩,⟨⟨Z554,(R Z4995 u106 106),Z554,Z554⟩,⟨(R Z1759 u106 106),(R (R Z6791 u16 16) u80 80),(R Z1759 u106 106),(R Z1759 u106 106)⟩,(R u49 Z2524 49),Z3840⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4202,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z954,Z5229,Z954,Z954⟩,⟨Z1967,(R (R (R Z7411 u16 16) u24 24) u80 80),Z1967,Z1967⟩,(R u113 Z2921 113)⟩,⟨⟨(R u86 Z281 86),Z4737,(R u86 Z281 86),(R u86 Z281 86)⟩,⟨(R u96 (R u86 Z1229 86) 96),Z5522,(R u96 (R u86 Z1229 86) 96),(R u96 (R u86 Z1229 86) 96)⟩,⟨(R Z2214 u44 44),(R (R Z7483 u16 16) u80 80),(R Z2214 u44 44),(R Z2214 u44 44)⟩,Z3351⟩,⟨⟨(R u65 Z440 65),(R Z4877 u103 103),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u60 Z1428 60),(R (R Z6294 u16 16) u80 80),(R u60 Z1428 60),(R u60 Z1428 60)⟩,(R u45 Z2386 45),Z3656⟩,⟨⟨(R Z589 u44 44),Z5060,(R Z589 u44 44),(R Z589 u44 44)⟩,⟨(R Z1814 u103 103),Z6848,(R Z1814 u103 103),(R Z1814 u103 103)⟩,(R u113 Z2556 113),Z3879⟩⟩,⟨⟨⟨(R u65 Z125 65),(R Z4392 u103 103),(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z998,Z5272,Z998,Z998⟩,⟨Z2002,(R (R (R Z7430 u16 16) u24 24) u80 80),Z2002,Z2002⟩,(R (R (R Z2998 u106 106) u124 124) u126 126)⟩,⟨⟨Z306,(R Z4760 u103 103),Z306,Z306⟩,⟨Z1323,(R Z5590 u103 103),Z1323,Z1323⟩,⟨Z2241,Z7554,Z2241,Z2241⟩,Z3454⟩,⟨⟨Z491,Z4923,Z491,Z491⟩,⟨(R u29 Z1478 29),(R (R Z6341 u16 16) u80 80),(R u29 Z1478 29),(R u29 Z1478 29)⟩,(R (R (R Z2461 u16 16) u44 44) u64 64),Z3715⟩,⟨⟨(R Z616 u80 80),(R Z5083 u84 84),(R Z616 u80 80),(R Z616 u80 80)⟩,⟨Z1845,(R (R Z7069 u16 16) u80 80),Z1845,Z1845⟩,(R u113 Z2613 113),(R Z4023 u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4103,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R Z747 u16 16),Z5133,(R Z747 u16 16),(R Z747 u16 16)⟩,⟨Z1870,(R (R (R Z7195 u16 16) u44 44) u80 80),Z1870,Z1870⟩,(R u113 Z2719 113)⟩,⟨⟨Z174,(R Z4564 u106 106),Z174,Z174⟩,⟨(R u86 Z1134 86),(R Z5343 u84 84),(R u86 Z1134 86),(R u86 Z1134 86)⟩,⟨(R u56 Z2050 56),(R (R (R Z7452 u16 16) u64 64) u80 80),(R u56 Z2050 56),(R u56 Z2050 56)⟩,(R (R u62 (R Z3179 u61 61) 62) u64 64)⟩,⟨⟨(R Z351 u103 103),(R Z4793 u84 84),(R Z351 u103 103),(R Z351 u103 103)⟩,⟨Z1369,Z5674,Z1369,Z1369⟩,⟨(R u109 Z2314 109),(R (R Z7670 u24 24) u44 44),(R u109 Z2314 109),(R u109 Z2314 109)⟩,Z3538⟩,⟨⟨Z536,(R Z4971 u103 103),Z536,Z536⟩,⟨(R u49 (R u1 Z1678 1) 49),Z6761,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,(R u113 Z2511 113),Z3765⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z4159 u103 103),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z883,(R Z5196 u84 84),Z883,Z883⟩,⟨Z1949,(R (R Z7302 u16 16) u80 80),Z1949,Z1949⟩,(R (R Z2836 u103 103) u120 120)⟩,⟨⟨(R u65 Z232 65),(R Z4627 u103 103),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1175,(R (R (R Z5390 u84 84) u103 103) u106 106),Z1175,Z1175⟩,⟨Z2144,(R (R (R Z7470 u16 16) u44 44) u80 80),Z2144,Z2144⟩,Z3320⟩,⟨⟨Z389,Z4840,Z389,Z389⟩,⟨(R Z1407 u95 95),(R Z5823 u103 103),(R Z1407 u95 95),(R Z1407 u95 95)⟩,⟨(R u62 (R u45 Z2335 45) 62),(R Z7776 u44 44),(R u62 (R u45 Z2335 45) 62),(R u62 (R u45 Z2335 45) 62)⟩,Z3632⟩,⟨⟨Z558,Z5015,Z558,Z558⟩,⟨(R Z1763 u106 106),Z6803,(R Z1763 u106 106),(R Z1763 u106 106)⟩,(R u49 Z2528 49),Z3860⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z4222 u103 103),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z979,(R Z5240 u106 106),Z979,Z979⟩,⟨Z1972,(R (R (R Z7416 u16 16) u44 44) u80 80),Z1972,Z1972⟩,(R u113 Z2934 113)⟩,⟨⟨(R u86 Z285 86),Z4742,(R u86 Z285 86),(R u86 Z285 86)⟩,⟨Z1254,Z5526,Z1254,Z1254⟩,⟨Z2220,(R (R (R Z7488 u16 16) u64 64) u80 80),Z2220,Z2220⟩,Z3372⟩,⟨⟨(R u65 Z452 65),Z4889,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1442,(R (R Z6309 u16 16) u80 80),Z1442,Z1442⟩,(R u109 Z2409 109),Z3675⟩,⟨⟨Z594,(R Z5065 u103 103),Z594,Z594⟩,⟨Z1819,(R Z6863 u44 44),Z1819,Z1819⟩,(R u49 Z2576 49),Z3979⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4404,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1005,Z5280,Z1005,Z1005⟩,⟨Z2032,(R (R Z7434 u16 16) u80 80),Z2032,Z2032⟩,(R u60 Z3009 60)⟩,⟨⟨Z314,(R Z4768 u84 84),Z314,Z314⟩,⟨Z1333,(R Z5610 u106 106),Z1333,Z1333⟩,⟨Z2286,(R Z7575 u24 24),Z2286,Z2286⟩,Z3460⟩,⟨⟨Z502,Z4928,Z502,Z502⟩,⟨(R u93 Z1496 93),Z6358,(R u93 Z1496 93),(R u93 Z1496 93)⟩,Z2472,Z3721⟩,⟨⟨(R u109 (R u93 Z654 93) 109),Z5106,(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨Z1851,(R (R Z7074 u16 16) u80 80),Z1851,Z1851⟩,(R u113 Z2617 113),Z4032⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R Z4126 u84 84),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R (R Z771 u80 80) u95 95),Z5151,(R (R Z771 u80 80) u95 95),(R (R Z771 u80 80) u95 95)⟩,⟨(R u109 Z1906 109),(R (R Z7200 u16 16) u80 80),(R u109 Z1906 109),(R u109 Z1906 109)⟩,(R u62 (R u56 Z2736 56) 62)⟩,⟨⟨Z182,(R Z4591 u103 103),Z182,Z182⟩,⟨(R (R u86 Z1143 86) u94 94),(R Z5347 u84 84),(R (R u86 Z1143 86) u94 94),(R (R u86 Z1143 86) u94 94)⟩,⟨Z2074,(R (R Z7458 u16 16) u80 80),Z2074,Z2074⟩,(R u62 (R Z3183 u61 61) 62)⟩,⟨⟨Z357,Z4816,Z357,Z357⟩,⟨Z1383,Z5693,Z1383,Z1383⟩,⟨(R u109 Z2319 109),(R Z7712 u44 44),(R u109 Z2319 109),(R u109 Z2319 109)⟩,Z3566⟩,⟨⟨Z543,Z4981,Z543,Z543⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R (R Z6781 u16 16) u24 24) u80 80),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,(R u113 Z2515 113),Z3823⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4167,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u86 Z926 86),(R (R Z5201 u84 84) u106 106),(R u86 Z926 86),(R u86 Z926 86)⟩,⟨Z1956,(R Z7397 u64 64),Z1956,Z1956⟩,(R u56 Z2852 56)⟩,⟨⟨Z249,(R Z4651 u106 106),Z249,Z249⟩,⟨Z1181,(R (R Z5398 u84 84) u106 106),Z1181,Z1181⟩,⟨(R Z2158 u44 44),(R (R Z7474 u16 16) u80 80),(R Z2158 u44 44),(R Z2158 u44 44)⟩,Z3327⟩,⟨⟨Z398,(R Z4860 u103 103),Z398,Z398⟩,⟨(R Z1412 u95 95),Z5978,(R Z1412 u95 95),(R Z1412 u95 95)⟩,(R u62 (R u45 Z2339 45) 62),Z3639⟩,⟨⟨Z562,Z5024,Z562,Z562⟩,⟨Z1783,(R Z6818 u24 24),Z1783,Z1783⟩,(R u49 Z2532 49),Z3866⟩⟩,⟨⟨⟨(R u1 Z101 1),Z4231,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R Z984 u84 84),Z5249,(R Z984 u84 84),(R Z984 u84 84)⟩,⟨Z1983,(R (R (R Z7422 u16 16) u64 64) u80 80),Z1983,Z1983⟩,(R u62 (R u60 Z2958 60) 62)⟩,⟨⟨(R u86 Z289 86),Z4746,(R u86 Z289 86),(R u86 Z289 86)⟩,⟨(R u93 Z1286 93),(R Z5551 u103 103),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z2225,Z7496,Z2225,Z2225⟩,Z3393⟩,⟨⟨Z470,Z4908,Z470,Z470⟩,⟨(R u29 Z1468 29),(R (R Z6317 u16 16) u80 80),(R u29 Z1468 29),(R u29 Z1468 29)⟩,(R u109 Z2421 109),Z3682⟩,⟨⟨Z601,(R Z5074 u84 84),Z601,Z601⟩,⟨Z1825,(R (R Z6886 u16 16) u80 80),Z1825,Z1825⟩,(R u49 Z2588 49),(R Z3986 u84 84)⟩⟩,⟨⟨⟨Z146,(R Z4443 u106 106),Z146,Z146⟩,⟨(R u29 Z1056 29),(R Z5292 u106 106),(R u29 Z1056 29),(R u29 Z1056 29)⟩,⟨(R u56 Z2036 56),(R (R Z7438 u16 16) u80 80),(R u56 Z2036 56),(R u56 Z2036 56)⟩,(R u127 Z3043 127)⟩,⟨⟨Z323,Z4774,Z323,Z323⟩,⟨Z1342,Z5619,Z1342,Z1342⟩,⟨(R (R Z2292 u106 106) u124 124),Z7585,(R (R Z2292 u106 106) u124 124),(R (R Z2292 u106 106) u124 124)⟩,Z3465⟩,⟨⟨(R Z509 u106 106),Z4932,(R Z509 u106 106),(R Z509 u106 106)⟩,⟨(R u62 (R u29 Z1510 29) 62),Z6426,(R u62 (R u29 Z1510 29) 62),(R u62 (R u29 Z1510 29) 62)⟩,Z2482,Z3735⟩,⟨⟨Z671,Z5110,Z671,Z671⟩,⟨Z1855,(R (R Z7080 u16 16) u80 80),Z1855,Z1855⟩,(R u60 (R u56 Z2639 56) 60),Z4055⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z4087,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R (R Z718 u80 80) u94 94),(R Z5120 u106 106),(R (R Z718 u80 80) u94 94),(R (R Z718 u80 80) u94 94)⟩,⟨Z1863,Z7148,Z1863,Z1863⟩,(R (R (R Z2676 u84 84) u120 120) u124 124)⟩,⟨⟨Z162,(R Z4487 u106 106),Z162,Z162⟩,⟨(R u93 Z1082 93),(R Z5330 u84 84),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨(R u56 Z2042 56),(R (R Z7444 u16 16) u80 80),(R u56 Z2042 56),(R u56 Z2042 56)⟩,(R u60 Z3061 60)⟩,⟨⟨Z334,Z4779,Z334,Z334⟩,⟨(R Z1354 u94 94),(R Z5632 u106 106),(R Z1354 u94 94),(R Z1354 u94 94)⟩,⟨(R u45 Z2299 45),(R Z7635 u24 24),(R u45 Z2299 45),(R u45 Z2299 45)⟩,Z3495⟩,⟨⟨Z518,(R (R Z4944 u84 84) u103 103),Z518,Z518⟩,⟨(R u96 (R (R (R Z1653 u80 80) u94 94) u95 95) 96),(R Z6630 u44 44),(R u96 (R (R (R Z1653 u80 80) u94 94) u95 95) 96),(R u96 (R (R (R Z1653 u80 80) u94 94) u95 95) 96)⟩,(R Z2487 u80 80),Z3758⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4139,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u49 (R u1 Z846 1) 49),Z5160,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1936,(R (R Z7294 u16 16) u80 80),Z1936,Z1936⟩,(R (R Z2781 u120 120) u126 126)⟩,⟨⟨(R Z191 u84 84),Z4600,(R Z191 u84 84),(R Z191 u84 84)⟩,⟨Z1167,(R (R Z5375 u84 84) u106 106),Z1167,Z1167⟩,⟨Z2083,(R (R Z7463 u16 16) u80 80),Z2083,Z2083⟩,(R u127 (R (R Z3260 u95 95) u125 125) 127)⟩,⟨⟨(R (R Z378 u16 16) u24 24),Z4826,(R (R Z378 u16 16) u24 24),(R (R Z378 u16 16) u24 24)⟩,⟨Z1390,Z5774,Z1390,Z1390⟩,⟨(R (R u109 Z2328 109) u125 125),Z7738,(R (R u109 Z2328 109) u125 125),(R (R u109 Z2328 109) u125 125)⟩,Z3578⟩,⟨⟨Z548,Z4986,Z548,Z548⟩,⟨Z1750,(R (R (R Z6786 u16 16) u44 44) u80 80),Z1750,Z1750⟩,(R u113 Z2520 113),Z3831⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4198,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z942,Z5226,Z942,Z942⟩,⟨Z1964,(R (R Z7405 u16 16) u80 80),Z1964,Z1964⟩,(R (R u56 (R Z2866 u24 24) 56) u64 64)⟩,⟨⟨Z275,Z4733,Z275,Z275⟩,⟨(R Z1195 u95 95),(R Z5514 u106 106),(R Z1195 u95 95),(R Z1195 u95 95)⟩,⟨(R Z2211 u44 44),(R (R Z7480 u16 16) u80 80),(R Z2211 u44 44),(R Z2211 u44 44)⟩,Z3337⟩,⟨⟨(R u1 Z408 1),Z4870,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R u60 Z1422 60),(R Z6166 u64 64),(R u60 Z1422 60),(R u60 Z1422 60)⟩,Z2382,Z3649⟩,⟨⟨Z573,Z5042,Z573,Z573⟩,⟨Z1800,Z6840,Z1800,Z1800⟩,(R u113 Z2553 113),Z3876⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z4296 u84 84),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z992,(R Z5269 u103 103),Z992,Z992⟩,⟨Z1999,(R (R (R (R Z7427 u16 16) u24 24) u44 44) u80 80),Z1999,Z1999⟩,(R (R Z2994 u124 124) u126 126)⟩,⟨⟨Z295,Z4756,Z295,Z295⟩,⟨Z1307,(R Z5566 u106 106),Z1307,Z1307⟩,⟨Z2238,Z7517,Z2238,Z2238⟩,Z3434⟩,⟨⟨Z483,Z4915,Z483,Z483⟩,⟨(R u29 Z1474 29),(R (R Z6330 u16 16) u80 80),(R u29 Z1474 29),(R u29 Z1474 29)⟩,(R (R (R Z2458 u16 16) u44 44) u64 64),Z3708⟩,⟨⟨(R Z612 u80 80),(R (R Z5080 u84 84) u103 103),(R Z612 u80 80),(R Z612 u80 80)⟩,⟨Z1837,(R (R Z6944 u16 16) u80 80),Z1837,Z1837⟩,(R u113 Z2604 113),(R Z4017 u103 103)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4092 u103 103),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z724,Z5129,Z724,Z724⟩,⟨Z1867,(R Z7166 u64 64),Z1867,Z1867⟩,(R (R (R Z2680 u84 84) u120 120) u124 124)⟩,⟨⟨Z166,(R Z4559 u103 103),Z166,Z166⟩,⟨(R u86 Z1127 86),(R Z5335 u84 84),(R u86 Z1127 86),(R u86 Z1127 86)⟩,⟨(R u56 Z2046 56),(R (R Z7448 u16 16) u80 80),(R u56 Z2046 56),(R u56 Z2046 56)⟩,(R (R u60 (R Z3075 u44 44) 60) u64 64)⟩,⟨⟨(R Z348 u103 103),(R Z4790 u84 84),(R Z348 u103 103),(R Z348 u103 103)⟩,⟨(R Z1359 u94 94),Z5666,(R Z1359 u94 94),(R Z1359 u94 94)⟩,⟨(R u45 Z2306 45),(R Z7661 u24 24),(R u45 Z2306 45),(R u45 Z2306 45)⟩,Z3505⟩,⟨⟨Z529,Z4967,Z529,Z529⟩,⟨Z1659,(R (R Z6749 u16 16) u80 80),Z1659,Z1659⟩,(R u113 Z2508 113),Z3762⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4152,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u113 (R u65 Z872 65) 113),Z5178,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1945,(R (R Z7299 u16 16) u80 80),Z1945,Z1945⟩,(R u56 Z2797 56)⟩,⟨⟨(R u1 Z195 1),(R (R Z4623 u103 103) u106 106),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R Z1172 u24 24),(R (R Z5383 u84 84) u106 106),(R Z1172 u24 24),(R Z1172 u24 24)⟩,⟨(R u109 Z2122 109),(R (R (R Z7467 u16 16) u64 64) u80 80),(R u109 Z2122 109),(R u109 Z2122 109)⟩,Z3317⟩,⟨⟨Z383,Z4832,Z383,Z383⟩,⟨Z1401,(R Z5797 u106 106),Z1401,Z1401⟩,⟨(R u62 (R u45 Z2332 45) 62),(R Z7748 u44 44),(R u62 (R u45 Z2332 45) 62),(R u62 (R u45 Z2332 45) 62)⟩,Z3596⟩,⟨⟨Z555,Z4997,Z555,Z555⟩,⟨(R Z1760 u106 106),(R (R (R Z6792 u16 16) u64 64) u80 80),(R Z1760 u106 106),(R Z1760 u106 106)⟩,(R u49 Z2525 49),Z3854⟩⟩,⟨⟨⟨Z88,Z4203,Z88,Z88⟩,⟨Z957,Z5230,Z957,Z957⟩,⟨Z1969,(R (R Z7412 u16 16) u80 80),Z1969,Z1969⟩,(R u113 Z2927 113)⟩,⟨⟨Z282,Z4738,Z282,Z282⟩,⟨(R u86 Z1230 86),Z5523,(R u86 Z1230 86),(R u86 Z1230 86)⟩,⟨Z2217,(R (R Z7484 u16 16) u80 80),Z2217,Z2217⟩,Z3352⟩,⟨⟨(R u65 Z441 65),(R Z4878 u103 103),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u60 Z1429 60),(R (R Z6298 u16 16) u80 80),(R u60 Z1429 60),(R u60 Z1429 60)⟩,(R u45 Z2393 45),Z3671⟩,⟨⟨(R (R Z590 u16 16) u44 44),Z5061,(R (R Z590 u16 16) u44 44),(R (R Z590 u16 16) u44 44)⟩,⟨Z1815,(R Z6849 u44 44),Z1815,Z1815⟩,(R u113 Z2557 113),Z3881⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z4396 u106 106),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z999,(R Z5277 u103 103),Z999,Z999⟩,⟨Z2003,(R (R (R Z7431 u16 16) u24 24) u80 80),Z2003,Z2003⟩,Z2999⟩,⟨⟨Z308,(R Z4761 u106 106),Z308,Z308⟩,⟨Z1327,Z5592,Z1327,Z1327⟩,⟨Z2273,(R Z7567 u24 24),Z2273,Z2273⟩,Z3455⟩,⟨⟨Z496,Z4924,Z496,Z496⟩,⟨(R (R u29 Z1483 29) u61 61),(R (R Z6342 u16 16) u80 80),(R (R u29 Z1483 29) u61 61),(R (R u29 Z1483 29) u61 61)⟩,Z2466,Z3716⟩,⟨⟨(R Z617 u80 80),Z5102,(R Z617 u80 80),(R Z617 u80 80)⟩,⟨Z1846,(R (R (R Z7070 u16 16) u24 24) u80 80),Z1846,Z1846⟩,(R u113 Z2614 113),(R Z4024 u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4104,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R Z748 u16 16),Z5148,(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R u45 Z1873 45),(R (R Z7196 u16 16) u80 80),(R u45 Z1873 45),(R u45 Z1873 45)⟩,(R u113 Z2720 113)⟩,⟨⟨Z176,Z4567,Z176,Z176⟩,⟨(R u86 Z1137 86),(R (R Z5344 u84 84) u103 103),(R u86 Z1137 86),(R u86 Z1137 86)⟩,⟨Z2067,(R (R Z7453 u16 16) u80 80),Z2067,Z2067⟩,(R (R u62 (R Z3180 u61 61) 62) u64 64)⟩,⟨⟨(R Z352 u103 103),(R Z4794 u84 84),(R Z352 u103 103),(R Z352 u103 103)⟩,⟨Z1370,Z5675,Z1370,Z1370⟩,⟨(R u109 Z2315 109),(R Z7674 u24 24),(R u109 Z2315 109),(R u109 Z2315 109)⟩,Z3540⟩,⟨⟨Z539,(R Z4972 u106 106),Z539,Z539⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R Z6764 u16 16) u80 80),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,(R u113 Z2512 113),Z3767⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4160 u103 103),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R Z906 u22 22),(R Z5198 u84 84),(R Z906 u22 22),(R Z906 u22 22)⟩,⟨Z1951,(R (R Z7304 u16 16) u80 80),Z1951,Z1951⟩,(R u56 Z2841 56)⟩,⟨⟨(R u65 Z233 65),(R Z4628 u103 103),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1177,(R (R Z5391 u84 84) u103 103),Z1177,Z1177⟩,⟨Z2145,(R (R (R Z7471 u16 16) u44 44) u80 80),Z2145,Z2145⟩,Z3322⟩,⟨⟨Z391,(R Z4841 u103 103),Z391,Z391⟩,⟨(R Z1408 u95 95),(R Z5838 u106 106),(R Z1408 u95 95),(R Z1408 u95 95)⟩,⟨(R u45 Z2336 45),(R Z7779 u44 44),(R u45 Z2336 45),(R u45 Z2336 45)⟩,Z3633⟩,⟨⟨Z559,Z5016,Z559,Z559⟩,⟨Z1765,(R Z6806 u24 24),Z1765,Z1765⟩,(R u49 Z2529 49),Z3861⟩⟩,⟨⟨⟨(R u1 Z92 1),(R Z4223 u103 103),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z980,Z5241,Z980,Z980⟩,⟨Z1973,(R (R Z7417 u16 16) u80 80),Z1973,Z1973⟩,(R u113 Z2939 113)⟩,⟨⟨Z286,(R Z4743 u103 103),Z286,Z286⟩,⟨(R u29 Z1255 29),Z5527,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z2222,(R Z7489 u24 24),Z2222,Z2222⟩,Z3375⟩,⟨⟨Z455,Z4904,Z455,Z455⟩,⟨(R u96 Z1445 96),(R (R Z6310 u16 16) u80 80),(R u96 Z1445 96),(R u96 Z1445 96)⟩,(R u127 (R u109 Z2411 109) 127),Z3677⟩,⟨⟨Z595,(R Z5066 u106 106),Z595,Z595⟩,⟨Z1821,(R (R Z6868 u44 44) u64 64),Z1821,Z1821⟩,(R u49 Z2578 49),Z3980⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z4437 u103 103),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1009,(R (R Z5285 u103 103) u106 106),Z1009,Z1009⟩,⟨(R u56 Z2033 56),(R (R Z7435 u16 16) u80 80),(R u56 Z2033 56),(R u56 Z2033 56)⟩,(R u127 Z3037 127)⟩,⟨⟨Z315,Z4770,Z315,Z315⟩,⟨Z1335,Z5612,Z1335,Z1335⟩,⟨(R (R Z2289 u106 106) u124 124),Z7578,(R (R Z2289 u106 106) u124 124),(R (R Z2289 u106 106) u124 124)⟩,Z3462⟩,⟨⟨Z506,(R Z4929 u103 103),Z506,Z506⟩,⟨(R (R (R (R u93 Z1499 93) u94 94) u95 95) u125 125),(R Z6374 u44 44),(R (R (R (R u93 Z1499 93) u94 94) u95 95) u125 125),(R (R (R (R u93 Z1499 93) u94 94) u95 95) u125 125)⟩,Z2473,Z3722⟩,⟨⟨(R u109 (R u93 Z660 93) 109),(R Z5107 u103 103),(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨Z1852,(R (R (R Z7075 u16 16) u44 44) u80 80),Z1852,Z1852⟩,Z2628,Z4051⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z4127 u84 84),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R (R Z773 u80 80) u95 95),Z5152,(R (R Z773 u80 80) u95 95),(R (R Z773 u80 80) u95 95)⟩,⟨(R u109 Z1917 109),(R (R (R Z7201 u16 16) u64 64) u80 80),(R u109 Z1917 109),(R u109 Z1917 109)⟩,(R u62 (R u56 Z2745 56) 62)⟩,⟨⟨Z185,(R Z4592 u103 103),Z185,Z185⟩,⟨(R (R u86 Z1145 86) u94 94),(R Z5354 u84 84),(R (R u86 Z1145 86) u94 94),(R (R u86 Z1145 86) u94 94)⟩,⟨(R (R Z2077 u103 103) u120 120),(R (R Z7459 u16 16) u80 80),(R (R Z2077 u103 103) u120 120),(R (R Z2077 u103 103) u120 120)⟩,(R u127 Z3242 127)⟩,⟨⟨Z360,Z4817,Z360,Z360⟩,⟨Z1384,(R Z5754 u106 106),Z1384,Z1384⟩,⟨(R u109 Z2321 109),Z7718,(R u109 Z2321 109),(R u109 Z2321 109)⟩,Z3569⟩,⟨⟨Z544,Z4982,Z544,Z544⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R Z6782 u16 16) u80 80),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,(R u113 Z2516 113),Z3826⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4168,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u86 Z927 86),(R Z5202 u84 84),(R u86 Z927 86),(R u86 Z927 86)⟩,⟨Z1960,(R (R Z7398 u16 16) u80 80),Z1960,Z1960⟩,(R (R u56 Z2861 56) u64 64)⟩,⟨⟨Z258,(R Z4655 u106 106),Z258,Z258⟩,⟨Z1184,(R Z5403 u84 84),Z1184,Z1184⟩,⟨(R Z2159 u44 44),(R (R Z7475 u16 16) u80 80),(R Z2159 u44 44),(R Z2159 u44 44)⟩,Z3328⟩,⟨⟨(R Z400 u80 80),(R Z4861 u106 106),(R Z400 u80 80),(R Z400 u80 80)⟩,⟨Z1413,Z5986,Z1413,Z1413⟩,(R u109 Z2357 109),Z3641⟩,⟨⟨Z563,(R Z5030 u103 103),Z563,Z563⟩,⟨Z1787,(R Z6823 u24 24),Z1787,Z1787⟩,(R u113 Z2549 113),Z3868⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4235,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨(R Z985 u84 84),(R Z5250 u103 103),(R Z985 u84 84),(R Z985 u84 84)⟩,⟨Z1984,(R (R (R Z7423 u16 16) u24 24) u80 80),Z1984,Z1984⟩,(R u62 (R u60 Z2959 60) 62)⟩,⟨⟨(R u86 Z290 86),Z4751,(R u86 Z290 86),(R u86 Z290 86)⟩,⟨(R u93 Z1287 93),Z5553,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z2231,Z7498,Z2231,Z2231⟩,Z3395⟩,⟨⟨Z471,Z4909,Z471,Z471⟩,⟨(R u29 Z1469 29),(R (R Z6318 u16 16) u80 80),(R u29 Z1469 29),(R u29 Z1469 29)⟩,(R u127 (R u109 Z2424 109) 127),Z3684⟩,⟨⟨Z605,(R Z5075 u84 84),Z605,Z605⟩,⟨Z1828,(R (R (R Z6934 u16 16) u24 24) u80 80),Z1828,Z1828⟩,(R u49 Z2589 49),Z3996⟩⟩,⟨⟨⟨Z152,Z4447,Z152,Z152⟩,⟨(R u29 Z1057 29),(R Z5293 u106 106),(R u29 Z1057 29),(R u29 Z1057 29)⟩,⟨Z2037,(R (R Z7439 u16 16) u80 80),Z2037,Z2037⟩,(R u127 Z3044 127)⟩,⟨⟨Z328,Z4775,Z328,Z328⟩,⟨Z1347,Z5620,Z1347,Z1347⟩,⟨(R Z2293 u124 124),(R Z7612 u44 44),(R Z2293 u124 124),(R Z2293 u124 124)⟩,Z3467⟩,⟨⟨(R Z510 u106 106),(R Z4938 u84 84),(R Z510 u106 106),(R Z510 u106 106)⟩,⟨(R u29 Z1564 29),(R Z6450 u24 24),(R u29 Z1564 29),(R u29 Z1564 29)⟩,(R Z2483 u80 80),Z3737⟩,⟨⟨(R Z693 u16 16),Z5115,(R Z693 u16 16),(R Z693 u16 16)⟩,⟨Z1858,(R (R (R Z7081 u16 16) u64 64) u80 80),Z1858,Z1858⟩,(R u60 (R u56 Z2645 56) 60),Z4065⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),Z4088,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R (R Z720 u80 80) u94 94),Z5121,(R (R Z720 u80 80) u94 94),(R (R Z720 u80 80) u94 94)⟩,⟨Z1864,(R Z7151 u64 64),Z1864,Z1864⟩,(R (R Z2677 u84 84) u120 120)⟩,⟨⟨Z163,Z4496,Z163,Z163⟩,⟨(R u86 Z1122 86),(R Z5331 u84 84),(R u86 Z1122 86),(R u86 Z1122 86)⟩,⟨Z2043,(R (R Z7445 u16 16) u80 80),Z2043,Z2043⟩,(R u60 Z3067 60)⟩,⟨⟨Z340,(R Z4785 u84 84),Z340,Z340⟩,⟨(R Z1355 u94 94),(R Z5633 u106 106),(R Z1355 u94 94),(R Z1355 u94 94)⟩,⟨(R u45 Z2301 45),(R (R Z7636 u24 24) u44 44),(R u45 Z2301 45),(R u45 Z2301 45)⟩,Z3496⟩,⟨⟨Z519,(R (R Z4945 u84 84) u106 106),Z519,Z519⟩,⟨(R u96 (R (R Z1654 u94 94) u95 95) 96),Z6662,(R u96 (R (R Z1654 u94 94) u95 95) 96),(R u96 (R (R Z1654 u94 94) u95 95) 96)⟩,(R u49 Z2505 49),Z3759⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4143,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u49 (R u1 Z849 1) 49),(R Z5166 u103 103),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1937,(R (R (R Z7295 u16 16) u24 24) u80 80),Z1937,Z1937⟩,Z2787⟩,⟨⟨(R Z192 u84 84),Z4602,(R Z192 u84 84),(R Z192 u84 84)⟩,⟨(R Z1169 u24 24),(R Z5376 u84 84),(R Z1169 u24 24),(R Z1169 u24 24)⟩,⟨(R u45 Z2084 45),(R (R Z7464 u16 16) u80 80),(R u45 Z2084 45),(R u45 Z2084 45)⟩,(R u127 (R (R Z3261 u95 95) u125 125) 127)⟩,⟨⟨(R (R Z379 u16 16) u24 24),Z4829,(R (R Z379 u16 16) u24 24),(R (R Z379 u16 16) u24 24)⟩,⟨Z1394,(R (R Z5789 u103 103) u106 106),Z1394,Z1394⟩,⟨Z2329,(R Z7740 u64 64),Z2329,Z2329⟩,Z3579⟩,⟨⟨Z550,Z4993,Z550,Z550⟩,⟨Z1751,(R (R Z6787 u16 16) u80 80),Z1751,Z1751⟩,(R u113 Z2521 113),Z3832⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4200,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z943,(R Z5227 u103 103),Z943,Z943⟩,⟨Z1965,(R (R Z7409 u16 16) u80 80),Z1965,Z1965⟩,(R u49 Z2901 49)⟩,⟨⟨(R u86 Z276 86),Z4734,(R u86 Z276 86),(R u86 Z276 86)⟩,⟨(R Z1196 u95 95),Z5515,(R Z1196 u95 95),(R Z1196 u95 95)⟩,⟨(R Z2212 u44 44),(R (R Z7481 u16 16) u80 80),(R Z2212 u44 44),(R Z2212 u44 44)⟩,Z3339⟩,⟨⟨(R u1 Z421 1),Z4871,(R u1 Z421 1),(R u1 Z421 1)⟩,⟨(R u60 Z1423 60),(R (R Z6174 u16 16) u80 80),(R u60 Z1423 60),(R u60 Z1423 60)⟩,(R u45 Z2383 45),Z3651⟩,⟨⟨Z579,(R Z5057 u84 84),Z579,Z579⟩,⟨(R Z1812 u103 103),(R Z6841 u44 44),(R Z1812 u103 103),(R Z1812 u103 103)⟩,(R u113 Z2554 113),Z3877⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4369,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z993,(R Z5270 u106 106),Z993,Z993⟩,⟨Z2000,(R (R (R Z7428 u16 16) u24 24) u80 80),Z2000,Z2000⟩,(R (R (R Z2995 u106 106) u124 124) u126 126)⟩,⟨⟨Z300,Z4758,Z300,Z300⟩,⟨Z1321,(R Z5567 u106 106),Z1321,Z1321⟩,⟨Z2239,(R Z7546 u44 44),Z2239,Z2239⟩,Z3451⟩,⟨⟨Z486,Z4916,Z486,Z486⟩,⟨(R u29 Z1475 29),(R (R Z6334 u16 16) u80 80),(R u29 Z1475 29),(R u29 Z1475 29)⟩,(R (R Z2459 u16 16) u64 64),Z3710⟩,⟨⟨(R Z613 u80 80),(R (R Z5081 u84 84) u106 106),(R Z613 u80 80),(R Z613 u80 80)⟩,⟨(R Z1839 u44 44),(R (R (R Z6945 u16 16) u64 64) u80 80),(R Z1839 u44 44),(R Z1839 u44 44)⟩,(R u113 Z2605 113),(R Z4019 u103 103)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z4095 u106 106),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R Z745 u16 16),(R Z5130 u103 103),(R Z745 u16 16),(R Z745 u16 16)⟩,⟨Z1868,(R Z7171 u64 64),Z1868,Z1868⟩,(R u113 Z2708 113)⟩,⟨⟨Z167,(R Z4560 u103 103),Z167,Z167⟩,⟨(R u86 Z1128 86),(R Z5340 u84 84),(R u86 Z1128 86),(R u86 Z1128 86)⟩,⟨(R u56 Z2047 56),(R (R Z7450 u16 16) u80 80),(R u56 Z2047 56),(R u56 Z2047 56)⟩,(R (R u60 (R Z3077 u44 44) 60) u64 64)⟩,⟨⟨(R Z349 u103 103),(R (R Z4791 u84 84) u103 103),(R Z349 u103 103),(R Z349 u103 103)⟩,⟨Z1360,Z5667,Z1360,Z1360⟩,⟨(R (R u45 Z2312 45) u61 61),(R Z7664 u24 24),(R (R u45 Z2312 45) u61 61),(R (R u45 Z2312 45) u61 61)⟩,Z3512⟩,⟨⟨Z530,Z4969,Z530,Z530⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z6752 u24 24),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,(R u113 Z2509 113),Z3763⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4155,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u113 (R u65 Z875 65) 113),(R Z5194 u84 84),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1946,(R (R (R Z7300 u16 16) u44 44) u80 80),Z1946,Z1946⟩,(R u127 Z2828 127)⟩,⟨⟨(R u65 Z221 65),(R (R Z4624 u103 103) u106 106),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R Z1173 u24 24),(R Z5384 u84 84),(R Z1173 u24 24),(R Z1173 u24 24)⟩,⟨(R u109 Z2128 109),(R (R (R Z7468 u16 16) u44 44) u80 80),(R u109 Z2128 109),(R u109 Z2128 109)⟩,Z3318⟩,⟨⟨Z385,Z4833,Z385,Z385⟩,⟨Z1402,Z5802,Z1402,Z1402⟩,⟨(R u45 Z2333 45),(R Z7751 u44 44),(R u45 Z2333 45),(R u45 Z2333 45)⟩,Z3613⟩,⟨⟨Z556,(R Z5013 u103 103),Z556,Z556⟩,⟨Z1761,(R Z6794 u24 24),Z1761,Z1761⟩,(R u49 Z2526 49),Z3858⟩⟩,⟨⟨⟨(R u1 Z89 1),Z4216,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z959,Z5238,Z959,Z959⟩,⟨Z1970,(R (R Z7414 u16 16) u80 80),Z1970,Z1970⟩,(R u113 Z2928 113)⟩,⟨⟨(R u86 Z283 86),Z4739,(R u86 Z283 86),(R u86 Z283 86)⟩,⟨(R u96 Z1235 96),(R Z5524 u103 103),(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨Z2218,(R (R Z7486 u16 16) u80 80),Z2218,Z2218⟩,Z3357⟩,⟨⟨(R u65 Z446 65),(R Z4883 u106 106),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u60 Z1433 60),(R (R (R Z6302 u16 16) u24 24) u80 80),(R u60 Z1433 60),(R u60 Z1433 60)⟩,(R u45 Z2395 45),Z3672⟩,⟨⟨(R (R Z591 u16 16) u44 44),Z5063,(R (R Z591 u16 16) u44 44),(R (R Z591 u16 16) u44 44)⟩,⟨(R Z1817 u103 103),Z6850,(R Z1817 u103 103),(R Z1817 u103 103)⟩,(R u113 Z2558 113),(R Z3946 u106 106)⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4397,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1003,(R Z5278 u106 106),Z1003,Z1003⟩,⟨Z2030,(R (R (R Z7432 u16 16) u24 24) u80 80),Z2030,Z2030⟩,(R u60 Z3002 60)⟩,⟨⟨Z309,Z4762,Z309,Z309⟩,⟨Z1329,Z5593,Z1329,Z1329⟩,⟨Z2275,(R Z7570 u24 24),Z2275,Z2275⟩,Z3456⟩,⟨⟨Z497,Z4925,Z497,Z497⟩,⟨(R u93 Z1493 93),(R (R (R Z6346 u16 16) u64 64) u80 80),(R u93 Z1493 93),(R u93 Z1493 93)⟩,Z2467,Z3718⟩,⟨⟨(R u45 (R u29 Z628 29) 45),Z5103,(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨Z1849,(R (R Z7071 u16 16) u80 80),Z1849,Z1849⟩,(R u113 Z2615 113),Z4029⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4123,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z750,(R Z5149 u103 103),Z750,Z750⟩,⟨(R u45 Z1885 45),(R (R Z7197 u16 16) u80 80),(R u45 Z1885 45),(R u45 Z1885 45)⟩,(R Z2731 u125 125)⟩,⟨⟨Z178,Z4568,Z178,Z178⟩,⟨(R u86 Z1140 86),(R (R Z5345 u84 84) u106 106),(R u86 Z1140 86),(R u86 Z1140 86)⟩,⟨Z2069,(R (R (R Z7454 u16 16) u44 44) u80 80),Z2069,Z2069⟩,(R (R u62 (R Z3181 u61 61) 62) u64 64)⟩,⟨⟨Z353,Z4813,Z353,Z353⟩,⟨Z1381,(R Z5682 u103 103),Z1381,Z1381⟩,⟨(R u109 Z2317 109),(R Z7675 u24 24),(R u109 Z2317 109),(R u109 Z2317 109)⟩,Z3542⟩,⟨⟨Z541,Z4973,Z541,Z541⟩,⟨(R u113 (R u65 Z1695 65) 113),(R (R Z6779 u16 16) u80 80),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,(R u113 Z2513 113),Z3773⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4163 u106 106),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z907,(R Z5199 u84 84),Z907,Z907⟩,⟨Z1953,(R (R Z7305 u16 16) u80 80),Z1953,Z1953⟩,(R u56 Z2843 56)⟩,⟨⟨Z244,(R Z4631 u103 103),Z244,Z244⟩,⟨Z1178,(R (R Z5392 u84 84) u103 103),Z1178,Z1178⟩,⟨Z2156,(R (R (R Z7472 u16 16) u44 44) u80 80),Z2156,Z2156⟩,Z3323⟩,⟨⟨Z392,Z4843,Z392,Z392⟩,⟨(R Z1409 u95 95),(R (R Z5970 u16 16) u80 80),(R Z1409 u95 95),(R Z1409 u95 95)⟩,⟨(R u62 (R u45 Z2337 45) 62),(R (R Z7802 u44 44) u64 64),(R u62 (R u45 Z2337 45) 62),(R u62 (R u45 Z2337 45) 62)⟩,Z3635⟩,⟨⟨Z560,(R Z5021 u103 103),Z560,Z560⟩,⟨Z1770,(R Z6811 u44 44),Z1770,Z1770⟩,(R u49 Z2530 49),Z3863⟩⟩,⟨⟨⟨(R u1 Z99 1),(R Z4224 u103 103),(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z981,Z5242,Z981,Z981⟩,⟨Z1975,(R (R Z7420 u16 16) u80 80),Z1975,Z1975⟩,Z2946⟩,⟨⟨(R u86 Z287 86),(R Z4744 u106 106),(R u86 Z287 86),(R u86 Z287 86)⟩,⟨(R u29 Z1273 29),(R Z5544 u106 106),(R u29 Z1273 29),(R u29 Z1273 29)⟩,⟨Z2223,Z7490,Z2223,Z2223⟩,Z3385⟩,⟨⟨Z459,(R Z4905 u84 84),Z459,Z459⟩,⟨(R u96 Z1451 96),(R (R Z6313 u16 16) u80 80),(R u96 Z1451 96),(R u96 Z1451 96)⟩,(R u109 Z2412 109),Z3679⟩,⟨⟨Z599,Z5067,Z599,Z599⟩,⟨Z1822,Z6871,Z1822,Z1822⟩,(R u49 Z2579 49),Z3983⟩⟩,⟨⟨⟨Z139,(R Z4439 u103 103),Z139,Z139⟩,⟨(R Z1014 u24 24),(R Z5286 u103 103),(R Z1014 u24 24),(R Z1014 u24 24)⟩,⟨Z2034,(R (R Z7436 u16 16) u80 80),Z2034,Z2034⟩,(R u127 Z3038 127)⟩,⟨⟨Z318,Z4771,Z318,Z318⟩,⟨Z1336,(R Z5617 u103 103),Z1336,Z1336⟩,⟨(R Z2290 u106 106),Z7582,(R Z2290 u106 106),(R Z2290 u106 106)⟩,Z3463⟩,⟨⟨(R Z507 u106 106),(R Z4930 u106 106),(R Z507 u106 106),(R Z507 u106 106)⟩,⟨(R u29 Z1506 29),Z6406,(R u29 Z1506 29),(R u29 Z1506 29)⟩,Z2475,Z3724⟩,⟨⟨(R u109 (R u93 Z663 93) 109),(R Z5108 u106 106),(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨Z1853,(R (R Z7076 u16 16) u80 80),Z1853,Z1853⟩,(R u60 (R u56 Z2633 56) 60),Z4052⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R Z4128 u84 84),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R (R Z774 u80 80) u95 95),(R Z5157 u103 103),(R (R Z774 u80 80) u95 95),(R (R Z774 u80 80) u95 95)⟩,⟨(R Z1920 u103 103),(R (R Z7231 u24 24) u44 44),(R Z1920 u103 103),(R Z1920 u103 103)⟩,(R u62 (R u56 Z2748 56) 62)⟩,⟨⟨(R Z188 u84 84),(R Z4595 u106 106),(R Z188 u84 84),(R Z188 u84 84)⟩,⟨(R (R u86 Z1146 86) u94 94),(R Z5357 u84 84),(R (R u86 Z1146 86) u94 94),(R (R u86 Z1146 86) u94 94)⟩,⟨(R (R Z2079 u103 103) u120 120),(R (R (R Z7460 u16 16) u64 64) u80 80),(R (R Z2079 u103 103) u120 120),(R (R Z2079 u103 103) u120 120)⟩,(R u127 Z3245 127)⟩,⟨⟨Z366,(R Z4819 u106 106),Z366,Z366⟩,⟨Z1385,Z5756,Z1385,Z1385⟩,⟨(R u109 Z2322 109),Z7733,(R u109 Z2322 109),(R u109 Z2322 109)⟩,Z3570⟩,⟨⟨Z545,(R Z4983 u103 103),Z545,Z545⟩,⟨Z1735,(R (R Z6783 u16 16) u80 80),Z1735,Z1735⟩,(R u113 Z2517 113),Z3827⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4171,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R Z933 u84 84),(R Z5203 u84 84),(R Z933 u84 84),(R Z933 u84 84)⟩,⟨Z1961,(R (R (R Z7399 u16 16) u24 24) u80 80),Z1961,Z1961⟩,(R (R u56 (R Z2862 u24 24) 56) u64 64)⟩,⟨⟨Z262,(R Z4656 u106 106),Z262,Z262⟩,⟨Z1186,Z5509,Z1186,Z1186⟩,⟨Z2189,(R (R Z7476 u16 16) u80 80),Z2189,Z2189⟩,Z3331⟩,⟨⟨(R Z403 u80 80),Z4863,(R Z403 u80 80),(R Z403 u80 80)⟩,⟨Z1415,Z6006,Z1415,Z1415⟩,(R u109 Z2359 109),Z3642⟩,⟨⟨Z564,(R Z5031 u103 103),Z564,Z564⟩,⟨Z1788,(R Z6825 u24 24),Z1788,Z1788⟩,(R u113 Z2550 113),Z3873⟩⟩,⟨⟨⟨(R u1 Z103 1),(R Z4258 u84 84),(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R Z986 u84 84),(R Z5251 u106 106),(R Z986 u84 84),(R Z986 u84 84)⟩,⟨Z1990,(R (R (R Z7424 u16 16) u24 24) u80 80),Z1990,Z1990⟩,(R u60 Z2962 60)⟩,⟨⟨Z291,(R Z4752 u84 84),Z291,Z291⟩,⟨(R u93 Z1292 93),Z5554,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z2235,(R Z7506 u24 24),Z2235,Z2235⟩,Z3399⟩,⟨⟨Z472,Z4911,Z472,Z472⟩,⟨(R u29 Z1470 29),(R (R (R Z6321 u16 16) u44 44) u80 80),(R u29 Z1470 29),(R u29 Z1470 29)⟩,Z2435,Z3686⟩,⟨⟨Z606,(R Z5076 u84 84),Z606,Z606⟩,⟨Z1830,(R (R Z6938 u16 16) u80 80),Z1830,Z1830⟩,(R u49 Z2591 49),Z3998⟩⟩,⟨⟨⟨Z158,Z4451,Z158,Z158⟩,⟨(R u93 (R u86 Z1070 86) 93),Z5298,(R u93 (R u86 Z1070 86) 93),(R u93 (R u86 Z1070 86) 93)⟩,⟨(R u56 Z2038 56),(R (R Z7440 u16 16) u80 80),(R u56 Z2038 56),(R u56 Z2038 56)⟩,(R Z3049 u124 124)⟩,⟨⟨Z329,(R Z4776 u103 103),Z329,Z329⟩,⟨Z1348,(R (R Z5625 u103 103) u106 106),Z1348,Z1348⟩,⟨(R (R Z2294 u106 106) u124 124),Z7618,(R (R Z2294 u106 106) u124 124),(R (R Z2294 u106 106) u124 124)⟩,Z3488⟩,⟨⟨(R Z511 u106 106),(R Z4939 u84 84),(R Z511 u106 106),(R Z511 u106 106)⟩,⟨(R u29 Z1565 29),(R (R Z6466 u24 24) u44 44),(R u29 Z1565 29),(R u29 Z1565 29)⟩,(R Z2484 u80 80),Z3738⟩,⟨⟨(R Z694 u16 16),Z5117,(R Z694 u16 16),(R Z694 u16 16)⟩,⟨Z1859,(R Z7115 u24 24),Z1859,Z1859⟩,(R u60 (R u56 Z2646 56) 60),Z4069⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p25815 ok25815)
