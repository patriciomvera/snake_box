import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1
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
private def s21081 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 1080943082922901520) (lf 57349) (lf 57349)) (node (lf 1400875) (lf 1008905279020531764) (lf 1400875) (lf 1400875)) (node (lf 1761367) (lf 7231952413996934955016) (lf 1761367) (lf 1761367)) (lf 114852565098911132447113276)) (node (node (lf 9740205143287027277828) (lf 8855446045267516456984) (lf 9740205143287027277828) (lf 9740205143287027277828)) (node (lf 1482805) (lf 1130481580922486792) (lf 1482805) (lf 1482805)) (node (lf 8389369885) (lf 9076536757075279380502) (lf 8389369885) (lf 8389369885)) (lf 3424565)) (node (node (lf 79724190736521) (lf 1080949679992766492) (lf 79724190736521) (lf 79724190736521)) (node (lf 1548459) (lf 1130537656821645332) (lf 1548459) (lf 1548459)) (node (lf 7047274567) (lf 1108013059601662000) (lf 7047274567) (lf 7047274567)) (lf 3383707)) (node (node (lf 119307280507017) (lf 131956428636256) (lf 119307280507017) (lf 119307280507017)) (node (lf 11953940559313576148996) (lf 1130534360702631992) (lf 11953940559313576148996) (lf 11953940559313576148996)) (lf 141303419363565) (lf 7895891089861657165840))) (node (node (node (lf 872488965) (lf 702645109585575960) (lf 872488965) (lf 872488965)) (node (lf 90673421238059478307651596) (lf 1008906378532159542) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 135804116066455) (lf 9003056017858387312648) (lf 135804116066455) (lf 135804116066455)) (lf 141304291786976)) (node (node (lf 24740957888523) (lf 139648446742556) (lf 24740957888523) (lf 24740957888523)) (node (lf 134702591025301) (lf 1130522262853320712) (lf 134702591025301) (lf 134702591025301)) (node (lf 1843297) (lf 7969741127546529169444) (lf 1843297) (lf 1843297)) (lf 3227973)) (node (node (lf 46731190542357) (lf 11543314476) (lf 46731190542357) (lf 46731190542357)) (node (lf 4362575901) (lf 891802896575283236) (lf 4362575901) (lf 4362575901)) (node (lf 15503777959) (lf 1153055657374416952) (lf 15503777959) (lf 15503777959)) (lf 10939990040)) (node (node (lf 103914386137229) (lf 7896071249239915102252) (lf 103914386137229) (lf 103914386137229)) (node (lf 7047028807) (lf 140754334285892) (lf 7047028807) (lf 7047028807)) (lf 7852433461) (lf 94567664025616))) (node (node (node (lf 13221601413) (lf 7895981166252251250712) (lf 13221601413) (lf 13221601413)) (node (lf 91277957943850287122169870) (lf 8265105220901695832128) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 6510288981) (lf 7231862345302922264590) (lf 6510288981) (lf 6510288981)) (lf 3195149)) (node (node (lf 10537246853) (lf 7895990175650529263644) (lf 10537246853) (lf 10537246853)) (node (lf 135802102669463) (lf 1130493675819008012) (lf 135802102669463) (lf 135802102669463)) (node (lf 1925351) (lf 8560172045895129923620) (lf 1925351) (lf 1925351)) (lf 3359063)) (node (node (lf 810733705035423876) (lf 131953475846196) (lf 810733705035423876) (lf 810733705035423876)) (node (lf 532543) (lf 891803996086911014) (lf 532543) (lf 532543)) (node (lf 16175177963) (lf 9076843028238220197958) (lf 16175177963) (lf 16175177963)) (lf 12080930868)) (node (node (lf 532497) (lf 8264961095818015064110) (lf 532497) (lf 532497)) (node (lf 15906414733) (lf 1130537661385048152) (lf 15906414733) (lf 15906414733)) (lf 140204310323415) (lf 774698306382430224))) (node (node (node (lf 10134560903) (lf 8855301930079440338968) (lf 10134560903) (lf 10134560903)) (node (lf 35737416605713) (lf 123153624596552) (lf 35737416605713) (lf 35737416605713)) (node (lf 1827037) (lf 7305793440084505690132) (lf 1827037) (lf 1827037)) (lf 3309861)) (node (node (lf 1140973581) (lf 9371765730346996776988) (lf 1140973581) (lf 1140973581)) (node (lf 4362543129) (lf 747682759824424974) (lf 4362543129) (lf 4362543129)) (node (lf 7852564549) (lf 972878680487821360) (lf 7852564549) (lf 7852564549)) (lf 3252619)) (node (node (lf 963870386017198226) (lf 139650862661696) (lf 963870386017198226) (lf 963870386017198226)) (node (lf 4362543153) (lf 138003205521456) (lf 4362543153) (lf 4362543153)) (lf 16040943791) (lf 1008901984982138926)) (node (node (lf 10773348927598900822020) (lf 9371954891426951331886) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 184725470248976) (lf 140754334679156) (lf 184725470248976) (lf 184725470248976)) (lf 7852597305) (lf 810727106085814288)))) (node (node (node (node (lf 1204357) (lf 1080943082922999824) (lf 1204357) (lf 1204357)) (node (lf 11745452171) (lf 1008905279020630068) (lf 11745452171) (lf 11745452171)) (node (lf 65426780905495) (lf 8707745983091911983112) (lf 65426780905495) (lf 65426780905495)) (lf 115457101795695841518534718)) (node (node (lf 684626317392527492) (lf 1143997876692549656) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 64324987412517) (lf 1130493675550572552) (lf 64324987412517) (lf 64324987412517)) (node (lf 6510338135) (lf 7305793441184017317910) (lf 6510338135) (lf 6510338135)) (lf 3522871)) (node (node (lf 9731948680) (lf 8855401011470265925660) (lf 9731948680) (lf 9731948680)) (node (lf 1564843) (lf 891797948437413910) (lf 1564843) (lf 1564843)) (node (lf 7986798663) (lf 140753326932016) (lf 7986798663) (lf 7986798663)) (lf 3506559)) (node (node (lf 119309428007061) (lf 17046683772) (lf 119309428007061) (lf 119309428007061)) (node (lf 125357547602052) (lf 891820488761327684) (lf 125357547602052) (lf 125357547602052)) (lf 140753663541484) (lf 9371630615761105649680))) (node (node (node (lf 1409392645) (lf 8855139800492854706200) (lf 1409392645) (lf 1409392645)) (node (lf 846771849111306380) (lf 1008906378532257846) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 9076770979996205891734) (lf 1153055654153191432) (lf 9076770979996205891734) (lf 9076770979996205891734)) (lf 141303352131776)) (node (node (lf 86321394720907) (lf 7084324429206577840156) (lf 86321394720907) (lf 86321394720907)) (node (lf 9002839869819446395028) (lf 1130533257969762312) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 123709958095064) (lf 891802890870849572) (lf 123709958095064) (lf 123709958095064)) (lf 3211591)) (node (node (lf 83418980840614172431630340) (lf 100067235512366) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 8389107765) (lf 1130531060825522212) (lf 8389107765) (lf 8389107765)) (node (lf 131957033582820) (lf 9002902928456405270596) (lf 131957033582820) (lf 131957033582820)) (lf 783715955829489692)) (node (node (lf 990895282651873428) (lf 9371810775139363586092) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 57729259986953) (lf 1130531063107223622) (lf 57729259986953) (lf 57729259986953)) (lf 16443654324) (lf 105562780467216))) (node (node (node (lf 7231862348606289805445) (lf 7084333434206809341976) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 855780147877691534) (lf 9371954901322555981888) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 6510288969) (lf 8707601871202370748430) (lf 6510288969) (lf 6510288969)) (lf 3277077)) (node (node (lf 1171471) (lf 810733699665920028) (lf 1171471) (lf 1171471)) (node (lf 7010591510958326464662) (lf 828747552983023628) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1990891) (lf 8560262117887677497380) (lf 1990891) (lf 1990891)) (lf 3318163)) (node (node (lf 5838659591) (lf 12214501430) (lf 5838659591) (lf 5838659591)) (node (lf 8523341879) (lf 1130531060959739942) (lf 8523341879) (lf 8523341879)) (node (lf 132507057823917) (lf 1153055659521900632) (lf 132507057823917) (lf 132507057823917)) (lf 1597512)) (node (node (lf 6509797401) (lf 8265006131814288850990) (lf 6509797401) (lf 6509797401)) (node (lf 15839494284) (lf 1130533264412213352) (lf 15839494284) (lf 15839494284)) (lf 1144050111280365750) (lf 6641611572038928285712))) (node (node (node (lf 11208351879) (lf 1008889885857742872) (lf 11208351879) (lf 11208351879)) (node (lf 11215908654132681342992) (lf 1080981565829988436) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 1827027) (lf 9076689878363098628116) (lf 1827027) (lf 1827027)) (lf 3309863)) (node (node (lf 139279) (lf 8265006121918684200988) (lf 139279) (lf 139279)) (node (lf 106115288703129) (lf 972862741193359374) (lf 106115288703129) (lf 106115288703129)) (node (lf 16443580645) (lf 1107986671322202160) (lf 16443580645) (lf 16443580645)) (lf 3449251)) (node (node (lf 13745439023113) (lf 16107044936) (lf 13745439023113) (lf 13745439023113)) (node (lf 106115624304824) (lf 134150821412912) (lf 106115624304824) (lf 106115624304824)) (lf 9372026984762366017710) (lf 107214598111286)) (node (node (lf 1026919682161262724) (lf 8264961099116549947444) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 5839167571) (lf 8559955857719852957704) (lf 5839167571) (lf 5839167571)) (lf 1693418338862694456) (lf 819734302656217104)))) (node (node (node (node (lf 1204359) (lf 9371954874934276915216) (lf 1204359) (lf 1204359)) (node (lf 24741897609229) (lf 9371954894725486215220) (lf 24741897609229) (lf 24741897609229)) (node (lf 135804250415315) (lf 8560181037701221892104) (lf 135804250415315) (lf 135804250415315)) (lf 9445881521099734106334)) (node (node (lf 83572548509828) (lf 100066027552796) (lf 83572548509828) (lf 83572548509828)) (node (lf 64324987297813) (lf 137997836484616) (lf 64324987297813) (lf 64324987297813)) (node (lf 778327) (lf 8560262110191096102934) (lf 778327) (lf 778327)) (lf 3473723)) (node (node (lf 10134659219) (lf 1008892086760243228) (lf 10134659219) (lf 10134659219)) (node (lf 1466523) (lf 1062934734277804054) (lf 1466523) (lf 1466523)) (node (lf 16577798375) (lf 7305793459875714990136) (lf 16577798375) (lf 16577798375)) (lf 10939924496)) (node (node (lf 972878684850667656) (lf 8855220876281263800364) (lf 972878684850667656) (lf 972878684850667656)) (node (lf 15503909063) (lf 1044942876092203076) (lf 15503909063) (lf 15503909063)) (lf 16443662547) (lf 6641530507245635469328))) (node (node (node (lf 4630683653) (lf 105563317338136) (lf 4630683653) (lf 4630683653)) (node (lf 1062952877763625100) (lf 1144014369366966326) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 53332287348821) (lf 1098955282677366796) (lf 53332287348821) (lf 53332287348821)) (lf 3514795)) (node (node (lf 10537246859) (lf 8264916049926136627228) (lf 10537246859) (lf 10537246859)) (node (lf 31339772698647) (lf 1130537656016338952) (lf 31339772698647) (lf 31339772698647)) (node (lf 140752589652184) (lf 1107975676205858852) (lf 140752589652184) (lf 140752589652184)) (lf 3342663)) (node (node (lf 86321931657349) (lf 131953073193006) (lf 86321931657349) (lf 86321931657349)) (node (lf 12953559221) (lf 1130534359360454692) (lf 12953559221) (lf 12953559221)) (node (lf 16108036326) (lf 8707908145663846449220) (lf 16108036326) (lf 16108036326)) (lf 107212853379100)) (node (node (lf 1288081174635397134) (lf 1008900882853265452) (lf 1288081174635397134) (lf 1288081174635397134)) (node (lf 57730333745221) (lf 1107994370387132486) (lf 57730333745221) (lf 57730333745221)) (lf 7986896983) (lf 123154966773776))) (node (node (node (lf 2617319431) (lf 8264952076524132401176) (lf 2617319431) (lf 2617319431)) (node (lf 1071961176664227982) (lf 117653516222536) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 123709622509721) (lf 7305793436785970806798) (lf 123709622509721) (lf 123709622509721)) (lf 3522845)) (node (node (lf 9731956875) (lf 8855247889082935050268) (lf 9731956875) (lf 9731956875)) (node (lf 9076653869361651826838) (lf 1130512367516958732) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1990819) (lf 8781695104366632828964) (lf 1990819) (lf 1990819)) (lf 3178857)) (node (node (lf 118207768879251) (lf 12214829110) (lf 118207768879251) (lf 118207768879251)) (node (lf 12953575607) (lf 140754334040102) (lf 12953575607) (lf 12953575607)) (node (lf 1957999) (lf 1153055660595642472) (lf 1957999) (lf 1957999)) (lf 15033983072)) (node (node (lf 303139) (lf 95663149350958) (lf 303139) (lf 303139)) (node (lf 16040845455) (lf 1130537662458789992) (lf 16040845455) (lf 16040845455)) (lf 9372058511608756486326) (lf 8855220860888101011472))) (node (node (node (lf 13356032135) (lf 963853888913047576) (lf 13356032135) (lf 13356032135)) (node (lf 1466419) (lf 1144046255204073556) (lf 1466419) (lf 1466419)) (node (lf 1728667) (lf 1153055654958497812) (lf 1728667) (lf 1728667)) (lf 3457325)) (node (node (lf 1140957193) (lf 85767544700956) (lf 1140957193) (lf 1140957193)) (node (lf 105565532897432) (lf 1071941932995690510) (lf 105565532897432) (lf 105565532897432)) (node (lf 15906676933) (lf 140750642249776) (lf 15906676933) (lf 15906676933)) (lf 3375485)) (node (node (lf 31337759301641) (lf 15033172052) (lf 31337759301641) (lf 31337759301641)) (node (lf 140750441922744) (lf 17181138992) (lf 140750441922744) (lf 140750441922744)) (lf 62129856913457) (lf 83572547584016)) (node (node (lf 10847144912192639614982) (lf 864790090139303988) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 1089988771729391762) (lf 8707538817509052563464) (lf 1089988771729391762) (lf 1089988771729391762)) (lf 1040507) (lf 864770298930003984)))) (node (node (node (node (lf 1597579) (lf 85772107743256) (lf 1597579) (lf 1597579)) (node (lf 59926672416781) (lf 8265006136212335362102) (lf 59926672416781) (lf 59926672416781)) (node (lf 135804250415303) (lf 1153030365385375752) (lf 135804250415303) (lf 135804250415303)) (lf 141304358904033)) (node (node (lf 11476770955) (lf 117658213859356) (lf 11476770955) (lf 11476770955)) (node (lf 93091568025198314593222676) (lf 1130511267736879112) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 17114603743) (lf 9076897045045469675542) (lf 17114603743) (lf 17114603743)) (lf 3440961)) (node (node (lf 7748434236364146507923) (lf 1144000075715805212) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 9224227824150015983770) (lf 90170355744804) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 16040911047) (lf 1153029269094957112) (lf 16040911047) (lf 16040911047)) (lf 1080971122617221136)) (node (node (lf 1269899) (lf 8264952087519248678956) (lf 1269899) (lf 1269899)) (node (lf 48933166964805) (lf 1071964473856475204) (lf 48933166964805) (lf 48933166964805)) (lf 9224480056519836713138) (lf 702640712344371216))) (node (node (node (lf 11074084997) (lf 123155503644696) (lf 11074084997) (lf 11074084997)) (node (lf 61026184060943) (lf 1008911876090396736) (lf 61026184060943) (lf 61026184060943)) (node (lf 6510288983) (lf 6051207674188580175886) (lf 6510288983) (lf 6510288983)) (lf 3227913)) (node (node (lf 95118293082253) (lf 6715398554930970476572) (lf 95118293082253) (lf 95118293082253)) (node (lf 93696104730989123407855638) (lf 140754333794312) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1925349) (lf 8560118002699601379364) (lf 1925349) (lf 1925349)) (lf 3375445)) (node (node (lf 702645114753925252) (lf 12080185396) (lf 702645114753925252) (lf 702645114753925252)) (node (lf 12685058205) (lf 137999849750566) (lf 12685058205) (lf 12685058205)) (node (lf 16040943787) (lf 1153055658179723332) (lf 16040943787) (lf 16040943787)) (lf 1144021518205829148)) (node (node (lf 794653) (lf 810743596075876398) (lf 794653) (lf 794653)) (node (lf 5973286921) (lf 1130531064315183192) (lf 5973286921) (lf 5973286921)) (lf 7986667575) (lf 6420241635954756255760))) (node (node (node (lf 2617434119) (lf 8264961083723387158552) (lf 2617434119) (lf 2617434119)) (node (lf 62125695688749) (lf 139646433132616) (lf 62125695688749) (lf 62125695688749)) (node (lf 123159866687640) (lf 8560262105793049591822) (lf 123159866687640) (lf 123159866687640)) (lf 3490079)) (node (node (lf 11745222795) (lf 819740898920677404) (lf 11745222795) (lf 11745222795)) (node (lf 4362543159) (lf 1071941932861472780) (lf 4362543159) (lf 4362543159)) (node (lf 7047258181) (lf 1153055656032239652) (lf 7047258181) (lf 7047258181)) (lf 3285391)) (node (node (lf 118209782145171) (lf 117660629778496) (lf 118209782145171) (lf 118209782145171)) (node (lf 17114325175) (lf 138001863180336) (lf 17114325175) (lf 17114325175)) (lf 17114734831) (lf 783720904101576748)) (node (node (lf 1400995) (lf 1080959575597416494) (lf 1400995) (lf 1400995)) (node (lf 15973728398) (lf 1071986464089030764) (lf 15973728398) (lf 15973728398)) (lf 7986815065) (lf 810727102596153360))) (node (node (node (lf 79791760533807327459983364) (lf 8265105198911463276568) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 16308936883) (lf 9371954913417183887446) (lf 16308936883) (lf 16308936883)) (node (lf 8389402717) (lf 7231862349700968775702) (lf 8389402717) (lf 8389402717)) (lf 3211569)) (node (node (lf 3288473609) (lf 85770229055516) (lf 3288473609) (lf 3288473609)) (node (lf 417835) (lf 85222083657748) (lf 417835) (lf 417835)) (node (lf 15369543845) (lf 1108004263508508720) (lf 15369543845) (lf 15369543845)) (lf 3473789)) (node (node (lf 84122774184073) (lf 123159664394326) (lf 84122774184073) (lf 84122774184073)) (node (lf 1614019) (lf 1130522266074546232) (lf 1614019) (lf 1614019)) (lf 7584194609) (lf 6715299469142098378768)) (node (node (lf 819750800901554310) (lf 864790092823658548) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 102762974726248130400632900) (lf 882780298319101960) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (lf 14020088513050675347548) (lf 9371810759746200797200))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 79173159288848) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 3154485291) (lf 1080962874132201524) (lf 3154485291) (lf 3154485291)) (node (lf 65426915254343) (lf 7305739390291907379208) (lf 65426915254343) (lf 65426915254343)) (lf 2089087)) (node (node (lf 84122371432583) (lf 9371954879332323426328) (lf 84122371432583) (lf 84122371432583)) (node (lf 31339638579237) (lf 698139315229851656) (lf 31339638579237) (lf 31339638579237)) (node (lf 1843421) (lf 9076545764274534137878) (lf 1843421) (lf 1843421)) (lf 3522869)) (node (node (lf 79724123619464) (lf 85770229153820) (lf 79724123619464) (lf 79724123619464)) (node (lf 1548443) (lf 140754333892628) (lf 1548443) (lf 1548443)) (node (lf 7047274535) (lf 140753058463792) (lf 7047274535) (lf 7047274535)) (lf 3408255)) (node (node (lf 119309428007063) (lf 15033401440) (lf 119309428007063) (lf 119309428007063)) (node (lf 97926681115941660810297348) (lf 1130537659237564472) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (lf 141303419363561) (lf 8264825971336519286800))) (node (node (node (lf 1409359877) (lf 702645110390882328) (lf 1409359877) (lf 1409359877)) (node (lf 130303739125925) (lf 1080963973643829302) (lf 130303739125925) (lf 130303739125925)) (node (lf 9076798002144061571270) (lf 9076842994153359736840) (lf 9076798002144061571270) (lf 9076798002144061571270)) (lf 141304291786944)) (node (node (lf 9887580933094851559428) (lf 6420241642551826022428) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 6936804533563976614036) (lf 1044920334828765192) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 794713) (lf 8560036937906308562980) (lf 794713) (lf 794713)) (lf 3260741)) (node (node (lf 46732801155093) (lf 11543412780) (lf 46732801155093) (lf 46732801155093)) (node (lf 8389140541) (lf 1130512369127571492) (lf 8389140541) (lf 8389140541)) (node (lf 1908841) (lf 7969885260326791331908) (lf 1908841) (lf 1908841)) (lf 1008913529116033048)) (node (node (lf 121506572181645) (lf 8265006130714777223212) (lf 121506572181645) (lf 121506572181645)) (node (lf 4899528713) (lf 972886381565771846) (lf 4899528713) (lf 4899528713)) (lf 68727329169461) (lf 95667175669776))) (node (node (node (lf 11074183301) (lf 8264916047727113371672) (lf 11074183301) (lf 11074183301)) (node (lf 131403384971431) (lf 8855401031261475225664) (lf 131403384971431) (lf 131403384971431)) (node (lf 53332287332377) (lf 7305649321597894688782) (lf 53332287332377) (lf 53332287332377)) (lf 3244301)) (node (node (lf 11610988677) (lf 8855220867485170778140) (lf 11610988677) (lf 11610988677)) (node (lf 135801968418983) (lf 747682759690207244) (lf 135801968418983) (lf 135801968418983)) (node (lf 1990887) (lf 9002893903664964468772) (lf 1990887) (lf 1990887)) (lf 3424599)) (node (node (lf 1237015) (lf 12080611380) (lf 1237015) (lf 1237015)) (node (lf 8523358271) (lf 972868789379727398) (lf 8523358271) (lf 8523358271)) (node (lf 132507057873069) (lf 9076897071433748742214) (lf 132507057873069) (lf 132507057873069)) (lf 12215148598)) (node (node (lf 794641) (lf 864786790799114286) (lf 794641) (lf 794641)) (node (lf 15839494340) (lf 1130538760896692312) (lf 15839494340) (lf 15839494340)) (lf 140204310323383) (lf 8855211853688846254096))) (node (node (node (lf 11208302727) (lf 9371810764144247308312) (lf 11208302727) (lf 11208302727)) (node (lf 62126769446957) (lf 1144037459110920264) (lf 62126769446957) (lf 62126769446957)) (node (lf 1810643) (lf 8560172037099036901396) (lf 1810643) (lf 1810643)) (lf 3162407)) (node (node (lf 26939175854093) (lf 864776895194464284) (lf 26939175854093) (lf 26939175854093)) (node (lf 106115288719541) (lf 85221681004558) (lf 106115288719541) (lf 106115288719541)) (node (lf 7852564517) (lf 1044936275599491120) (lf 7852564517) (lf 7852564517)) (lf 3375481)) (node (node (lf 963870386017198214) (lf 688200) (lf 963870386017198214) (lf 963870386017198214)) (node (lf 11806208975238779568176) (lf 127553751547952) (lf 11806208975238779568176) (lf 11806208975238779568176)) (lf 17114718439) (lf 1080959579020197934)) (node (node (lf 99517413499013) (lf 9372026949020989390894) (lf 99517413499013) (lf 99517413499013)) (node (lf 184725470445584) (lf 140754334695542) (lf 184725470445584) (lf 184725470445584)) (lf 7047159865) (lf 9371756716550672252944)))) (node (node (node (node (lf 1335429) (lf 79173159387152) (lf 1335429) (lf 1335429)) (node (lf 8633859947400709554314) (lf 98964368687156) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 103367511432038939215151174) (lf 9002893888271801679880) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (lf 141304358953199)) (node (node (lf 79174032212100) (lf 94568469331996) (lf 79174032212100) (lf 79174032212100)) (node (lf 31339638464533) (lf 747682759421771784) (lf 31339638464533) (lf 31339638464533)) (node (lf 8523620447) (lf 8560172038198548529174) (lf 8523620447) (lf 8523620447)) (lf 3359035)) (node (node (lf 9731932296) (lf 963856090486456348) (lf 9731932296) (lf 9731932296)) (node (lf 1564827) (lf 1130522263792844822) (lf 1564827) (lf 1564827)) (node (lf 7986798631) (lf 140753461166128) (lf 7986798631) (lf 7986798631)) (lf 3539327)) (node (node (lf 119309428007049) (lf 7084333445201925619756) (lf 119309428007049) (lf 119309428007049)) (node (lf 1630279) (lf 1130512371275055172) (lf 1630279) (lf 1630279)) (lf 140753663541480) (lf 85771570872336))) (node (node (node (lf 2483134469) (lf 9371648634557661675544) (lf 2483134469) (lf 2483134469)) (node (lf 1062952877763674276) (lf 8265105215404137693238) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 9076798002144061472918) (lf 6051171644292049518604) (lf 9076798002144061472918) (lf 9076798002144061472918)) (lf 3227907)) (node (node (lf 95117487743115) (lf 774704902646890524) (lf 95117487743115) (lf 95117487743115)) (node (lf 9002857884217955877012) (lf 1071941932593037320) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 1153045214564942040) (lf 972867685371478052) (lf 1153045214564942040) (lf 1153045214564942040)) (lf 3227975)) (node (node (lf 86321931657363) (lf 105564793733166) (lf 86321931657363) (lf 86321931657363)) (node (lf 4094009373) (lf 1062939682415673380) (lf 4094009373) (lf 4094009373)) (node (lf 131957033582820) (lf 9076689904751377694788) (lf 131957033582820) (lf 131957033582820)) (lf 878307490923020316)) (node (node (lf 990895282651873420) (lf 1080958476085690412) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 5973286981) (lf 1062958374113345606) (lf 5973286981) (lf 5973286981)) (lf 134706416615604) (lf 9664266256))) (node (node (node (lf 1105927) (lf 783709902878392344) (lf 1105927) (lf 1105927)) (node (lf 1071961176664260774) (lf 1080969472007602240) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 6510288921) (lf 9002749776382260445198) (lf 6510288921) (lf 6510288921)) (lf 3277079)) (node (node (lf 3154255887) (lf 810733700471226396) (lf 3154255887) (lf 3154255887)) (node (lf 9076653869361651925158) (lf 882790748511567884) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1925315) (lf 8707836070477622345764) (lf 1925315) (lf 1925315)) (lf 3514795)) (node (node (lf 5838921751) (lf 117659958689846) (lf 5838921751) (lf 5838921751)) (node (lf 516143) (lf 1062940781927301158) (lf 516143) (lf 516143)) (node (lf 16175177901) (lf 8781713156148537688168) (lf 16175177901) (lf 16175177901)) (lf 1335380)) (node (node (lf 4362313745) (lf 8855301942174068244526) (lf 4362313745) (lf 4362313745)) (node (lf 129757137633420) (lf 1071984265065775208) (lf 129757137633420) (lf 129757137633420)) (lf 1144050111280234678) (lf 7084333429808762830864))) (node (node (node (lf 13355835527) (lf 1080947480969412632) (lf 13355835527) (lf 13355835527)) (node (lf 11216124826914795126800) (lf 1080987063388209236) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 2056415) (lf 9002983966861419020308) (lf 2056415) (lf 2056415)) (lf 3326247)) (node (node (lf 3288473615) (lf 8855301932278463594524) (lf 3288473615) (lf 3288473615)) (node (lf 105565532897460) (lf 1130522263255973902) (lf 105565532897460) (lf 105565532897460)) (node (lf 15638241477) (lf 891820483057057840) (lf 15638241477) (lf 15638241477)) (lf 3539321)) (node (node (lf 31337759301653) (lf 1015880) (lf 31337759301653) (lf 31337759301653)) (node (lf 1153027620231151800) (lf 138005084799024) (lf 1153027620231151800) (lf 1153027620231151800)) (lf 1974385) (lf 100066497888310)) (node (node (lf 8412526040113556504708) (lf 819754096549871668) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 16309215443) (lf 7231799291609604079624) (lf 16309215443) (lf 16309215443)) (lf 1693418338057388088) (lf 8264961079325340647440)))) (node (node (node (node (lf 1335431) (lf 1080943083728535568) (lf 1335431) (lf 1335431)) (node (lf 59926403964965) (lf 864791188845625398) (lf 59926403964965) (lf 59926403964965)) (node (lf 119311441748119) (lf 8707754990291166740488) (lf 119311441748119) (lf 119311441748119)) (lf 9445881521099733975230)) (node (node (lf 1138699) (lf 105563585773596) (lf 1138699) (lf 1138699)) (node (lf 93091568025198314593337380) (lf 828747552714588168) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 1040479) (lf 9002983967960930648086) (lf 1040479) (lf 1040479)) (lf 3522875)) (node (node (lf 14161191059) (lf 9371954881531346681884) (lf 14161191059) (lf 14161191059)) (node (lf 2056371) (lf 140754333909014) (lf 2056371) (lf 2056371)) (node (lf 15638257863) (lf 8560172056890246201400) (lf 15638257863) (lf 15638257863)) (lf 13087408144)) (node (node (lf 972878684850651272) (lf 9371729710346070769708) (lf 972878684850651272) (lf 972878684850651272)) (node (lf 14430036103) (lf 1130531062973005892) (lf 14430036103) (lf 14430036103)) (lf 16577880275) (lf 6715317483540607893520))) (node (node (node (lf 4630814725) (lf 10201137176) (lf 4630814725) (lf 4630814725)) (node (lf 1433647) (lf 1008911876090298432) (lf 1433647) (lf 1433647)) (node (lf 48934106603593) (lf 8560172032700990390284) (lf 48934106603593) (lf 48934106603593)) (lf 3547567)) (node (node (lf 86321394720901) (lf 8855211860285916020764) (lf 86321394720901) (lf 86321394720901)) (node (lf 65424767508519) (lf 1107970729612066824) (lf 65424767508519) (lf 65424767508519)) (node (lf 843877) (lf 140748494602276) (lf 843877) (lf 843877)) (lf 3178833)) (node (node (lf 99516339658901) (lf 11677958190) (lf 99516339658901) (lf 99516339658901)) (node (lf 12953559213) (lf 1130537657895387172) (lf 12953559213) (lf 12953559213)) (node (lf 16108036324) (lf 9003056050843736145988) (lf 16108036324) (lf 16108036324)) (lf 1008913529384468508)) (node (node (lf 237593) (lf 9371954890327439704108) (lf 237593) (lf 237593)) (node (lf 48933166948361) (lf 140750777180230) (lf 48933166948361) (lf 48933166948361)) (lf 7986896951) (lf 131951059927056))) (node (node (node (lf 4764803079) (lf 9371756720948718764056) (lf 4764803079) (lf 4764803079)) (node (lf 8781505959233624260750) (lf 123151745450056) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 15034163414) (lf 8560172033800502018062) (lf 15034163414) (lf 15034163414)) (lf 3408159)) (node (node (lf 96216999387271) (lf 810733703155580956) (lf 96216999387271) (lf 96216999387271)) (node (lf 9076653868811560468630) (lf 1044920335097200652) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 8929278100447367282850) (lf 9076843009546522525732) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3211625)) (node (node (lf 100615582834823) (lf 139650191573046) (lf 100615582834823) (lf 100615582834823)) (node (lf 12953575599) (lf 101165472088112) (lf 12953575599) (lf 12953575599)) (node (lf 69826572574767) (lf 1153056760912593012) (lf 69826572574767) (lf 69826572574767)) (lf 16107462768)) (node (node (lf 319523) (lf 963865983540854830) (lf 319523) (lf 319523)) (node (lf 15973728454) (lf 1108013062084804712) (lf 15973728454) (lf 15973728454)) (lf 7986913385) (lf 9371729694952907980816))) (node (node (node (lf 1122313) (lf 1008889885857841176) (lf 1122313) (lf 1122313)) (node (lf 3691421747) (lf 139646433460308) (lf 3691421747) (lf 3691421747)) (node (lf 1126021967398977690) (lf 6125057705276382412822) (lf 1126021967398977690) (lf 1126021967398977690)) (lf 3408175)) (node (node (lf 3288473613) (lf 963856087936204828) (lf 3288473613) (lf 3288473613)) (node (lf 499763) (lf 1130534357884059662) (lf 499763) (lf 499763)) (node (lf 15906676901) (lf 1044943972181000240) (lf 15906676901) (lf 15906676901)) (lf 3391869)) (node (node (lf 31337759285257) (lf 16107044948) (lf 31337759285257) (lf 31337759285257)) (node (lf 140750441906360) (lf 17181925424) (lf 140750441906360) (lf 140750441906360)) (lf 7584210993) (lf 6346364587667236257808)) (node (node (lf 88859811120685952352403462) (lf 7896071253637961613364) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 64327403610181) (lf 738665108900970504) (lf 64327403610181) (lf 64327403610181)) (lf 2089211) (lf 8265006115321614434320)))) (node (node (node (node (lf 1335443) (lf 6346382606463792283672) (lf 1335443) (lf 1335443)) (node (lf 59926403915789) (lf 8855301946572114755638) (lf 59926403915789) (lf 59926403915789)) (node (lf 119311441649815) (lf 8707836055084459556872) (lf 119311441649815) (lf 119311441649815)) (lf 141304358904001)) (node (node (lf 11476787339) (lf 123155772080156) (lf 11476787339) (lf 11476787339)) (node (lf 101716973740181) (lf 891797947497889800) (lf 101716973740181) (lf 101716973740181)) (node (lf 1827031) (lf 1153055655092715542) (lf 1827031) (lf 1827031)) (lf 3522881)) (node (node (lf 1220629) (lf 95669054717996) (lf 1220629) (lf 1220629)) (node (lf 1548349) (lf 137999715532836) (lf 1548349) (lf 1548349)) (node (lf 16040911015) (lf 9003074058645175894072) (lf 16040911015) (lf 16040911015)) (lf 107212048400400)) (node (node (lf 1286173) (lf 810742499248603180) (lf 1286173) (lf 1286173)) (node (lf 57729259987013) (lf 1130534361507938372) (lf 57729259987013) (lf 57729259987013)) (lf 2007157) (lf 8264843985735028801552))) (node (node (node (lf 13221568645) (lf 10201563160) (lf 13221568645) (lf 13221568645)) (node (lf 61026049810471) (lf 1080969471202066496) (lf 61026049810471) (lf 61026049810471)) (node (lf 53332287348761) (lf 6125057700878335901710) (lf 53332287348761) (lf 53332287348761)) (lf 3260681)) (node (node (lf 10537279629) (lf 7084333436405832597532) (lf 10537279629) (lf 10537279629)) (node (lf 93696104730988573316399126) (lf 698136016963354636) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 1990885) (lf 9076626836764408348708) (lf 1990885) (lf 1990885)) (lf 3391829)) (node (node (lf 810733705035423890) (lf 12080283700) (lf 810733705035423890) (lf 810733705035423890)) (node (lf 12684992669) (lf 1130504672680280102) (lf 12684992669) (lf 12684992669)) (node (lf 1941613) (lf 8560262136579375169606) (lf 1941613) (lf 1941613)) (lf 11544059948)) (node (node (lf 204817) (lf 810743598760230958) (lf 204817) (lf 204817)) (node (lf 7047028745) (lf 1062968269717995608) (lf 7047028745) (lf 7047028745)) (lf 69826975031351) (lf 6641602564839673528336))) (node (node (node (lf 4764917767) (lf 8855256894083166552088) (lf 4764917767) (lf 4764917767)) (node (lf 35737416622097) (lf 1008923970718318664) (lf 35737416622097) (lf 35737416622097)) (node (lf 15034163352) (lf 9076897040647423164430) (lf 15034163352) (lf 15034163352)) (lf 3178789)) (node (node (lf 11745222791) (lf 819740899725983772) (lf 11745222791) (lf 11745222791)) (node (lf 3825655833) (lf 1098963530625744908) (lf 3825655833) (lf 3825655833)) (node (lf 7047258149) (lf 9002839861568947552294) (lf 7047258149) (lf 7047258149)) (lf 3408241)) (node (node (lf 118209782145159) (lf 123158187999296) (lf 118209782145159) (lf 118209782145159)) (node (lf 17114325167) (lf 108862053597232) (lf 17114325167) (lf 17114325167)) (lf 140203907735727) (lf 810742501865848876)) (node (node (lf 1466531) (lf 1144009971320127534) (lf 1466531) (lf 1466531)) (node (lf 130856783495310) (lf 140754334613612) (lf 130856783495310) (lf 130856783495310)) (lf 7986815033) (lf 810727103401459728))) (node (node (node (lf 9740205138888510980100) (lf 8855401009271242670104) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 12282388627) (lf 698134917183275016) (lf 12282388627) (lf 12282388627)) (node (lf 6510321693) (lf 7305649325995941199894) (lf 6510321693) (lf 6510321693)) (lf 3244337)) (node (node (lf 139273) (lf 1144000075715379228) (lf 139273) (lf 139273)) (node (lf 11585104751533025017898) (lf 1130504671472320532) (lf 11585104751533025017898) (lf 11585104751533025017898)) (node (lf 1892455) (lf 1062977062656868400) (lf 1892455) (lf 1892455)) (lf 3506557)) (node (node (lf 101715094462613) (lf 131955757547606) (lf 101715094462613) (lf 101715094462613)) (node (lf 1630403) (lf 1044936279022436408) (lf 1630403) (lf 1630403)) (lf 7584161841) (lf 7084234350616960499728)) (node (node (lf 1035923583015338118) (lf 9371810779537410097204) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 102762974726248130400632852) (lf 891787497708060680) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (lf 14020088513050675347516) (lf 79170474934288))))) (node (node (node (node (node (lf 1106053) (lf 1143993478645612560) (lf 1106053) (lf 1106053)) (node (lf 11745468587) (lf 98964368588852) (lf 11745468587) (lf 11745468587)) (node (lf 48934106488855) (lf 7305793433487435923464) (lf 48934106488855) (lf 48934106488855)) (lf 14093884496544902398014)) (node (node (lf 84122371432581) (lf 1080947481775046680) (lf 84122371432581) (lf 84122371432581)) (node (lf 64325255864371) (lf 698140414741495816) (lf 64325255864371) (lf 64325255864371)) (node (lf 15101304989) (lf 1107967979624464406) (lf 15101304989) (lf 15101304989)) (lf 3359031)) (node (node (lf 79724123619464) (lf 1144000075715477532) (lf 79724123619464) (lf 79724123619464)) (node (lf 2056381) (lf 85222217875478) (lf 2056381) (lf 2056381)) (node (lf 7449927751) (lf 1071986461069115440) (lf 7449927751) (lf 7449927751)) (lf 3441023)) (node (node (lf 101715094446217) (lf 139653010145376) (lf 101715094446217) (lf 101715094446217)) (node (lf 11953940565910645915652) (lf 1130538758749208632) (lf 11953940565910645915652) (lf 11953940565910645915652)) (lf 141303419347177) (lf 8855121781696298680336))) (node (node (node (lf 2483101701) (lf 7895909108658213191704) (lf 2483101701) (lf 2483101701)) (node (lf 130304812884133) (lf 100063880216630) (lf 130304812884133) (lf 130304812884133)) (node (lf 8191327264458147414166) (lf 1153051256106614792) (lf 8191327264458147414166) (lf 8191327264458147414166)) (lf 141304291655872)) (node (node (lf 9887652990688889487364) (lf 6641602571436743295004) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 9002857885867424759972) (lf 1130531058946473992) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 141302345490649) (lf 828752495148138532) (lf 141302345490649) (lf 141302345490649)) (lf 3293509)) (node (node (lf 46732801187861) (lf 123156845821996) (lf 46732801187861) (lf 46732801187861)) (node (lf 4094074925) (lf 1130522264732368932) (lf 4094074925) (lf 4094074925)) (node (lf 7584161865) (lf 8560181070686570725444) (lf 7584161865) (lf 7584161865)) (lf 10940022812)) (node (node (lf 846763051944411276) (lf 8855301941074556616748) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 57730333745223) (lf 1130522267014070342) (lf 57730333745223) (lf 57730333745223)) (lf 16443654372) (lf 98965710602256))) (node (node (node (lf 13221666949) (lf 8855211858086892765208) (lf 13221666949) (lf 13221666949)) (node (lf 131403384971407) (lf 9371909865326282195008) (lf 131403384971407) (lf 131403384971407)) (node (lf 5973385289) (lf 7969732108252646506510) (lf 5973385289) (lf 5973385289)) (lf 3244303)) (node (node (lf 11611119757) (lf 9371729701549977747484) (lf 11611119757) (lf 11611119757)) (node (lf 135802505322663) (lf 1130494775330652172) (lf 135802505322663) (lf 135802505322663)) (node (lf 1892547) (lf 7969885242734605287460) (lf 1892547) (lf 1892547)) (lf 3490135)) (node (node (lf 3691192343) (lf 105565330604086) (lf 3691192343) (lf 3691192343)) (node (lf 4228309039) (lf 1130522264866586662) (lf 4228309039) (lf 4228309039)) (node (lf 15906726061) (lf 1153055658313941062) (lf 15906726061) (lf 15906726061)) (lf 12886237248)) (node (node (lf 794689) (lf 864786791604420654) (lf 794689) (lf 794689)) (node (lf 14765555852) (lf 140754334449752) (lf 14765555852) (lf 14765555852)) (lf 140204310192311) (lf 774698309066784784))) (node (node (node (lf 13355786375) (lf 83568521445400) (lf 13355786375) (lf 13355786375)) (node (lf 62125695672337) (lf 131949717749832) (lf 62125695672337) (lf 62125695672337)) (node (lf 2056413) (lf 9002893894868871446548) (lf 2056413) (lf 2056413)) (lf 3211559)) (node (node (lf 1140973577) (lf 864776895999770652) (lf 1140973577) (lf 1140973577)) (node (lf 101717107974297) (lf 882790748645785614) (lf 101717107974297) (lf 101717107974297)) (node (lf 6778560549) (lf 1062950674377408560) (lf 6778560549) (lf 6778560549)) (lf 3408249)) (node (node (lf 963870385950048390) (lf 14362001480) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 141300197744825) (lf 138004279394352) (lf 141300197744825) (lf 141300197744825)) (lf 16040911023) (lf 98966986260532)) (node (node (lf 810742502000967812) (lf 819754093060210740) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 1513271053890682896) (lf 8707502788712033533960) (lf 1513271053890682896) (lf 1513271053890682896)) (lf 1693418338862825560) (lf 7084369458605781860368)))) (node (node (node (node (lf 1597573) (lf 1143993478645710864) (lf 1597573) (lf 1597573)) (node (lf 1417261) (lf 1144013269855010868) (lf 1417261) (lf 1417261)) (node (lf 103367511432038939215151126) (lf 9076680864566774104072) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 141304358953151)) (node (node (lf 83572078723204) (lf 95667980976156) (lf 83572078723204) (lf 83572078723204)) (node (lf 64325255864357) (lf 1130494775062216712) (lf 64325255864357) (lf 64325255864357)) (node (lf 794719) (lf 7969885235038023893014) (lf 794719) (lf 794719)) (lf 3391803)) (node (node (lf 1204243) (lf 9371909845535072895004) (lf 1204243) (lf 1204243)) (node (lf 2056383) (lf 1044920335768289302) (lf 2056383) (lf 2056383)) (node (lf 6912794663) (lf 140753863868464) (lf 6912794663) (lf 6912794663)) (lf 878285499884830736)) (node (node (lf 828746454143238280) (lf 783720898799976492) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 12027736542807803314182) (lf 972885282054144068) (lf 12027736542807803314182) (lf 12027736542807803314182)) (lf 140753663525096) (lf 6346382602065745772560))) (node (node (node (lf 4630618117) (lf 95667712540696) (lf 4630618117) (lf 4630618117)) (node (lf 1062944631225090188) (lf 1008906380411404342) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 9076798001593970114710) (lf 6051207673089068548108) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 3449251)) (node (node (lf 9731940491) (lf 774704903452196892) (lf 9731940491) (lf 9731940491)) (node (lf 9002857885867424645268) (lf 1130534357481406472) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 140752589668572) (lf 1044925280483147812) (lf 140752589668572) (lf 140752589668572)) (lf 3260743)) (node (node (lf 99516071190675) (lf 11677532206) (lf 99516071190675) (lf 99516071190675)) (node (lf 8389107757) (lf 1130533259848810532) (lf 8389107757) (lf 8389107757)) (node (lf 131957033582820) (lf 1153030369411907652) (lf 131957033582820) (lf 131957033582820)) (lf 89620667236380)) (node (node (lf 8117414155484147122316) (lf 1008900880974118956) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 7047028805) (lf 1130533262130511942) (lf 7047028805) (lf 7047028805)) (lf 16443539636) (lf 9664364560))) (node (node (node (lf 1006706695) (lf 9371729699350954491928) (lf 1006706695) (lf 1006706695)) (node (lf 1071952929991475342) (lf 9372026958916594040896) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 5973286937) (lf 9076536752677232869390) (lf 5973286937) (lf 5973286937)) (lf 3391773)) (node (node (lf 9961448974183116652550) (lf 7896017197248293535772) (lf 9961448974183116652550) (lf 9961448974183116652550)) (node (lf 9076653869361651925142) (lf 1130511268005314572) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1925283) (lf 9076770951952484466724) (lf 1925283) (lf 1925283)) (lf 3195235)) (node (node (lf 84023517546404981246148614) (lf 123157516910646) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 8523341871) (lf 1071947981182058534) (lf 8523341871) (lf 8523341871)) (node (lf 15906676909) (lf 1153051262549065832) (lf 15906676909) (lf 15906676909)) (lf 14362632278)) (node (node (lf 4362280977) (lf 864786794288775214) (lf 4362280977) (lf 4362280977)) (node (lf 14966907023) (lf 1130534363923857512) (lf 14966907023) (lf 14966907023)) (lf 1112522164304265398) (lf 783705505637187600))) (node (node (node (lf 11208417415) (lf 83571205799960) (lf 11208417415) (lf 11208417415)) (node (lf 11216124835161333678096) (lf 123153624596564) (lf 11216124835161333678096) (lf 11216124835161333678096)) (node (lf 1826971) (lf 9003056024455457079316) (lf 1826971) (lf 1826971)) (lf 3375405)) (node (node (lf 1140957193) (lf 864776898684125212) (lf 1140957193) (lf 1140957193)) (node (lf 864792845495992472) (lf 1044920335231418382) (lf 864792845495992472) (lf 864792845495992472)) (node (lf 15638241445) (lf 1044942872669356080) (lf 15638241445) (lf 15638241445)) (lf 3187075)) (node (node (lf 1677910025) (lf 17046683720) (lf 1677910025) (lf 1677910025)) (node (lf 1153027620231151800) (lf 135250333057072) (lf 1153027620231151800) (lf 1153027620231151800)) (lf 7584211053) (lf 1008913531800387648)) (node (node (lf 1368103) (lf 9371765743541136310324) (lf 1368103) (lf 1368103)) (node (lf 14430134419) (lf 7305586267904576503816) (lf 14430134419) (lf 14430134419)) (lf 1693417238545760312) (lf 9371765723749927010320)))) (node (node (node (node (lf 1597575) (lf 9372026932528314974224) (lf 1597575) (lf 1597575)) (node (lf 26941055082509) (lf 864791189650931766) (lf 26941055082509) (lf 26941055082509)) (node (lf 122610110881991) (lf 9002902895471056437256) (lf 122610110881991) (lf 122610110881991)) (lf 9445881521099197104318)) (node (node (lf 1006739467) (lf 10469572636) (lf 1006739467) (lf 1006739467)) (node (lf 93091568025198314593337364) (lf 1130504670667014152) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 15101321431) (lf 9076770944255903072278) (lf 15101321431) (lf 15101321431)) (lf 3350935)) (node (node (lf 14161207443) (lf 1080949680798302236) (lf 14161207443) (lf 14161207443)) (node (lf 1400987) (lf 747687708499165220) (lf 1400987) (lf 1400987)) (node (lf 15638257831) (lf 9002893914660080746552) (lf 15638257831) (lf 15638257831)) (lf 774698305241579536)) (node (node (lf 1286299) (lf 7084360466799689891884) (lf 1286299) (lf 1286299)) (node (lf 1035945575395639430) (lf 1062957274601717828) (lf 1035945575395639430) (lf 1035945575395639430)) (lf 16577880243) (lf 7084252365015470014480))) (node (node (node (lf 9463472261) (lf 10201235480) (lf 9463472261) (lf 9463472261)) (node (lf 26941189316623) (lf 105561438355520) (lf 26941189316623) (lf 26941189316623)) (node (lf 5973401685) (lf 9076897039547911536652) (lf 5973401685) (lf 5973401685)) (lf 3178761)) (node (node (lf 95117487743109) (lf 774704906136551452) (lf 95117487743109) (lf 95117487743109)) (node (lf 65424767508503) (lf 1130538755527983112) (lf 65424767508503) (lf 65424767508503)) (node (lf 106994141370981130044981282) (lf 7305739405685070168100) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3211601)) (node (node (lf 99516071190661) (lf 100067638165556) (lf 99516071190661) (lf 99516071190661)) (node (lf 12953559197) (lf 140754334023716) (lf 12953559197) (lf 12953559197)) (node (lf 16040960235) (lf 9076843027138708570180) (lf 16040960235) (lf 16040960235)) (lf 1080971123422527516)) (node (node (lf 237585) (lf 1080958476891324460) (lf 237585) (lf 237585)) (node (lf 57729259970569) (lf 140754334302278) (lf 57729259970569) (lf 57729259970569)) (lf 8523800663) (lf 9664692240))) (node (node (node (lf 2617368583) (lf 819738699897421848) (lf 2617368583) (lf 2617368583)) (node (lf 35737416622125) (lf 131948912214088) (lf 35737416622125) (lf 35737416622125)) (node (lf 123159866687640) (lf 7969885230639977381902) (lf 123159866687640) (lf 123159866687640)) (lf 3440927)) (node (node (lf 9731956871) (lf 9371756723147742019612) (lf 9731956871) (lf 9731956871)) (node (lf 1515577) (lf 1130531059214909452) (lf 1515577) (lf 1515577)) (node (lf 1876069) (lf 9003074047650059616292) (lf 1876069) (lf 1876069)) (lf 3309929)) (node (node (lf 118207768879239) (lf 12885491776) (lf 118207768879239) (lf 118207768879239)) (node (lf 17114341567) (lf 138001057775664) (lf 17114341567) (lf 17114341567)) (lf 16175194347) (lf 1335420)) (node (node (lf 1351843) (lf 95665833705518) (lf 1351843) (lf 1351843)) (node (lf 14899789966) (lf 1130538761970434152) (lf 14899789966) (lf 14899789966)) (lf 7986913369) (lf 6715425569931664982032))) (node (node (node (lf 40133852274697) (lf 1080947480969510936) (lf 40133852274697) (lf 40133852274697)) (node (lf 12282405043) (lf 8855446079352376918102) (lf 12282405043) (lf 12282405043)) (node (lf 1810525) (lf 738672805482364950) (lf 1810525) (lf 1810525)) (lf 3457327)) (node (node (lf 139277) (lf 1008892084880998428) (lf 139277) (lf 139277)) (node (lf 499755) (lf 140754333843470) (lf 499755) (lf 499755)) (node (lf 16443547845) (lf 1044953867785797680) (lf 16443547845) (lf 16443547845)) (lf 3416479)) (node (node (lf 48929945329673) (lf 1015892) (lf 48929945329673) (lf 48929945329673)) (node (lf 565315) (lf 1130511270958104632) (lf 565315) (lf 565315)) (lf 7584194665) (lf 6420151563962208682000)) (node (node (lf 100617059360903) (lf 8265006135112823734324) (lf 100617059360903) (lf 100617059360903)) (node (lf 48933972254741) (lf 7305649318299359805448) (lf 48933972254741) (lf 48933972254741)) (lf 2056435) (lf 8855301925681393827856)))) (node (node (node (node (lf 7158066364012550996100) (lf 6420169582758764707864) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 90671650296583557193433100) (lf 9371810780636921724982) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 135804250415255) (lf 8707908112678497615880) (lf 135804250415255) (lf 135804250415255)) (lf 141304358772929)) (node (node (lf 765696608578928779) (lf 131951865233436) (lf 765696608578928779) (lf 765696608578928779)) (node (lf 101716973625493) (lf 1130512367248523272) (lf 101716973625493) (lf 101716973625493)) (node (lf 17114587351) (lf 6789149506826970382372) (lf 17114587351) (lf 17114587351)) (lf 3547567)) (node (node (lf 46731190509587) (lf 98967589650476) (lf 46731190509587) (lf 46731190509587)) (node (lf 4362575925) (lf 1130504672546062372) (lf 4362575925) (lf 4362575925)) (node (lf 16577781959) (lf 1153051259327840312) (lf 16577781959) (lf 16577781959)) (lf 1144021517400522768)) (node (node (lf 1946329101) (lf 8264961094718503436332) (lf 1946329101) (lf 1946329101)) (node (lf 40136939708425) (lf 1130538759554515012) (lf 40136939708425) (lf 40136939708425)) (lf 8389566549) (lf 702640715028725776))) (node (node (node (lf 10000375941) (lf 139648178307096) (lf 10000375941) (lf 10000375941)) (node (lf 61026049777679) (lf 105561438453824) (lf 61026049777679) (lf 61026049777679)) (node (lf 5973401673) (lf 738668407435853838) (lf 5973401673) (lf 5973401673)) (lf 3293449)) (node (node (lf 11611021453) (lf 783712101901647900) (lf 11611021453) (lf 11611021453)) (node (lf 101717107859607) (lf 698139315498287116) (lf 101717107859607) (lf 101717107859607)) (node (lf 1876163) (lf 7305793448880598712356) (lf 1876163) (lf 1876163)) (lf 3424597)) (node (node (lf 810731505810817156) (lf 117659824472116) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 1564735) (lf 882796796832153638) (lf 1564735) (lf 1564735)) (node (lf 68726792478765) (lf 8707908146763358076998) (lf 68726792478765) (lf 68726792478765)) (lf 13087637548)) (node (node (lf 532505) (lf 9371756733043346669614) (lf 532505) (lf 532505)) (node (lf 15906611397) (lf 1130533263338471512) (lf 15906611397) (lf 15906611397)) (lf 140204310421719) (lf 7084324422609508073488))) (node (node (node (lf 4765048839) (lf 864774696171208728) (lf 4765048839) (lf 4765048839)) (node (lf 62126769446959) (lf 117656066375752) (lf 62126769446959) (lf 62126769446959)) (node (lf 778333) (lf 6051207677487115059220) (lf 778333) (lf 778333)) (lf 3195173)) (node (node (lf 783705509597364358) (lf 7896026204447548293148) (lf 783705509597364358) (lf 783705509597364358)) (node (lf 4362543157) (lf 1107970729880502284) (lf 4362543157) (lf 4362543157)) (node (lf 7315693637) (lf 9076680881059448520742) (lf 7315693637) (lf 7315693637)) (lf 3457393)) (node (node (lf 819738705199775878) (lf 131954281152576) (lf 819738705199775878) (lf 819738705199775878)) (node (lf 1144019871287656622) (lf 138001997414448) (lf 1144019871287656622) (lf 1144019871287656622)) (lf 16175194287) (lf 878300894926897196)) (node (node (lf 1351717) (lf 8265105211006091182126) (lf 1351717) (lf 1351717)) (node (lf 7584096329) (lf 140754334629998) (lf 7584096329) (lf 7584096329)) (lf 7986683961) (lf 8264952072126085890064))) (node (node (node (lf 9740205143286557491204) (lf 963853891463200792) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 16308920467) (lf 1130480481410842632) (lf 16308920467) (lf 16308920467)) (node (lf 8389369941) (lf 7969732112650693017622) (lf 8389369941) (lf 8389369941)) (lf 3375413)) (node (node (lf 3288473609) (lf 963856087936303132) (lf 3288473609) (lf 3288473609)) (node (lf 1564861) (lf 1044920335634071572) (lf 1564861) (lf 1564861)) (node (lf 7449944167) (lf 1071984262045827120) (lf 7449944167) (lf 7449944167)) (lf 3539325)) (node (node (lf 119307280507029) (lf 14362312790) (lf 119307280507029) (lf 119307280507029)) (node (lf 1728707) (lf 1130531062167699512) (lf 1728707) (lf 1728707)) (lf 13577312605488510992432) (lf 684626313029550096)) (node (node (lf 1035927981061849222) (lf 98961684234292) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 102762974708232082422267924) (lf 1044909887320358920) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (lf 14020088513050675216444) (lf 963849490866438160))))) (node (node (node (node (node (lf 1138821) (lf 1008885487811330064) (lf 1138821) (lf 1138821)) (node (lf 11611234443) (lf 1144013269854912564) (lf 11611234443) (lf 11611234443)) (node (lf 65426915254295) (lf 8560172030501967134728) (lf 65426915254295) (lf 65426915254295)) (lf 14093884496544365527102)) (node (node (lf 684626317392527492) (lf 9372026936926361485336) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 29140480991253) (lf 738675560167014408) (lf 29140480991253) (lf 29140480991253)) (node (lf 1810589) (lf 7969822184643240591382) (lf 1810589) (lf 1810589)) (lf 3424567)) (node (node (lf 9731948684) (lf 8265105201110486532124) (lf 9731948684) (lf 9731948684)) (node (lf 1564851) (lf 882790749182656534) (lf 1564851) (lf 1564851)) (node (lf 7449927719) (lf 1099008059235991600) (lf 7449927719) (lf 7449927719)) (lf 3473791)) (node (node (lf 119307280490633) (lf 139654083887216) (lf 119307280490633) (lf 119307280490633)) (node (lf 15369543813) (lf 140754334187576) (lf 15369543813) (lf 15369543813)) (lf 132507124990184) (lf 684626316519211024))) (node (node (node (lf 4630585349) (lf 8264843990133075312664) (lf 4630585349) (lf 4630585349)) (node (lf 130303739076749) (lf 1144014369366540342) (lf 130303739076749) (lf 130303739076749)) (node (lf 9076798002144061571222) (lf 9076897037348888281096) (lf 9076798002144061571222) (lf 9076798002144061571222)) (lf 1157564758318907584)) (node (node (lf 9887652997286160605188) (lf 6715389547731715719196) (lf 9887652997286160605188) (lf 9887652997286160605188)) (node (lf 9002857885867424759956) (lf 1062934733338279944) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 141302345474265) (lf 882795691481890852) (lf 141302345474265) (lf 141302345474265)) (lf 3162439)) (node (node (lf 46732801122309) (lf 131952938975276) (lf 46732801122309) (lf 46732801122309)) (node (lf 4094074909) (lf 1044925283906158628) (lf 4094074909) (lf 4094074909)) (node (lf 13282160193960349040712) (lf 8707755023276515573828) (lf 13282160193960349040712) (lf 13282160193960349040712)) (lf 878296495806578716)) (node (node (lf 990878240020267148) (lf 864785694777147436) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 48933166964745) (lf 1044943975603830854) (lf 48933166964745) (lf 48933166964745)) (lf 134706416615604) (lf 100065222246416))) (node (node (node (lf 13221798021) (lf 9371720692151699734552) (lf 13221798021) (lf 13221798021)) (node (lf 131403384938639) (lf 1008911877969543232) (lf 131403384938639) (lf 131403384938639)) (node (lf 5973385241) (lf 8560027918612425900046) (lf 5973385241) (lf 5973385241)) (lf 3293455)) (node (node (lf 6346382602072256233604) (lf 6715425576528734748700) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 135801968320663) (lf 85221546786828) (lf 135801968320663) (lf 135801968320663)) (node (lf 1892515) (lf 8560181053094384680996) (lf 1892515) (lf 1892515)) (lf 3277145)) (node (node (lf 5838675991) (lf 12214403126) (lf 5838675991) (lf 5838675991)) (node (lf 516151) (lf 1044926383417786406) (lf 516151) (lf 516151)) (node (lf 16175177957) (lf 8707908156658962727000) (lf 16175177957) (lf 16175177957)) (lf 1335368)) (node (node (lf 1946361873) (lf 7896071250339426730030) (lf 1946361873) (lf 1946361873)) (node (lf 15839297676) (lf 1062977065811017832) (lf 15839297676) (lf 15839297676)) (lf 1144050111280365782) (lf 9371720687753653223440))) (node (node (node (lf 10134610055) (lf 963853888912949272) (lf 10134610055) (lf 10134610055)) (node (lf 62126769446929) (lf 139646433460296) (lf 62126769446929) (lf 62126769446929)) (node (lf 1810587) (lf 8560181044298291658772) (lf 1810587) (lf 1810587)) (lf 3227943)) (node (node (lf 3288473615) (lf 7896071240443822080028) (lf 3288473615) (lf 3288473615)) (node (lf 106115288719513) (lf 1130511268139532302) (lf 106115288719513) (lf 106115288719513)) (node (lf 15906709733) (lf 1098979471933243440) (lf 15906709733) (lf 15906709733)) (lf 3424633)) (node (node (lf 1253401) (lf 15033172040) (lf 1253401) (lf 1253401)) (node (lf 141300197728441) (lf 129752774836272) (lf 141300197728441) (lf 141300197728441)) (lf 17114718383) (lf 100066497462326)) (node (node (lf 1026915284114751620) (lf 819754093865517108) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 1728595) (lf 7305577260705321746440) (lf 1728595) (lf 1728595)) (lf 1693418338862825528) (lf 819734301850910736)))) (node (node (node (node (lf 1138823) (lf 1008885489690476560) (lf 1138823) (lf 1138823)) (node (lf 26941055131685) (lf 1008905280899776564) (lf 26941055131685) (lf 26941055131685)) (node (lf 119311441748167) (lf 1153029265873731592) (lf 119311441748167) (lf 119311441748167)) (lf 140204310388927)) (node (node (lf 83572548509830) (lf 98966515908636) (lf 83572548509830) (lf 83572548509830)) (node (lf 64325255864341) (lf 85221278351368) (lf 64325255864341) (lf 64325255864341)) (node (lf 8523604055) (lf 8560181045397803286550) (lf 8523604055) (lf 8523604055)) (lf 3440955)) (node (node (lf 1543675923) (lf 8855446047466539712540) (lf 1543675923) (lf 1543675923)) (node (lf 1466539) (lf 1130531059885998102) (lf 1466539) (lf 1466539)) (node (lf 16040927463) (lf 140753998102576) (lf 16040927463) (lf 16040927463)) (lf 878287698908119056)) (node (node (lf 972878684850667668) (lf 8264925065921484406828) (lf 972878684850667668) (lf 972878684850667668)) (node (lf 98531217821732469624815622) (lf 1130522266879852612) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (lf 16577896691) (lf 6420169578360718196752))) (node (node (node (lf 2483200005) (lf 98966247473176) (lf 2483200005) (lf 2483200005)) (node (lf 1062952877763674252) (lf 9371954895824997842998) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 1777753) (lf 7969732107153134878732) (lf 1777753) (lf 1777753)) (lf 3482023)) (node (node (lf 95118293049483) (lf 7895981168451274506268) (lf 95118293049483) (lf 95118293049483)) (node (lf 1499191) (lf 1098963530357309448) (lf 1499191) (lf 1499191)) (node (lf 140752589668568) (lf 1098968476816900132) (lf 140752589668568) (lf 140752589668568)) (lf 3293511)) (node (node (lf 99516339626131) (lf 123156980039726) (lf 99516339626131) (lf 99516339626131)) (node (lf 8389107741) (lf 1071946881670430756) (lf 8389107741) (lf 8389107741)) (node (lf 15638249700) (lf 8560262135479863541828) (lf 15638249700) (lf 15638249700)) (lf 107212853280796)) (node (node (lf 188431) (lf 1080958476085788716) (lf 188431) (lf 188431)) (node (lf 4899512329) (lf 1071965573368102982) (lf 4899512329) (lf 4899512329)) (lf 2023543) (lf 117657408552976))) (node (node (node (lf 1543577607) (lf 810731500642664472) (lf 1543577607) (lf 1543577607)) (node (lf 1071961176664260750) (lf 1144019866925105216) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 103971162662587912732344344) (lf 1098956382188994574) (lf 103971162662587912732344344) (lf 103971162662587912732344344)) (lf 3490077)) (node (node (lf 96216999387275) (lf 8264952078723155656732) (lf 96216999387275) (lf 96216999387275)) (node (lf 9076626847213796245654) (lf 891797947766325260) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 1990851) (lf 8707908128071660404772) (lf 1990851) (lf 1990851)) (lf 3342691)) (node (node (lf 100615582834835) (lf 131953610063926) (lf 100615582834835) (lf 100615582834835)) (node (lf 1040447) (lf 1130534359494672422) (lf 1040447) (lf 1040447)) (node (lf 1080994218402152620) (lf 9076897090125446414440) (lf 1080994218402152620) (lf 1080994218402152620)) (lf 15033720928)) (node (node (lf 6510092313) (lf 9371810776238875213870) (lf 6510092313) (lf 6510092313)) (node (lf 16040648847) (lf 1099005862830047336) (lf 16040648847) (lf 16040648847)) (lf 1144050110474928310) (lf 8264925050528321617936))) (node (node (node (lf 13355901063) (lf 1143997876692123672) (lf 13355901063) (lf 13355901063)) (node (lf 11216124835161333661712) (lf 1144037459110920276) (lf 11216124835161333661712) (lf 11216124835161333661712)) (node (lf 2056403) (lf 9076843000750429503508) (lf 2056403) (lf 2056403)) (lf 3391789)) (node (node (lf 26939175837705) (lf 9371810766343270563868) (lf 26939175837705) (lf 26939175837705)) (node (lf 101717040857240) (lf 1130531059349127182) (lf 101717040857240) (lf 101717040857240)) (node (lf 16443613413) (lf 1107993268392067120) (lf 16443613413) (lf 16443613413)) (lf 3219847)) (node (node (lf 5972893719) (lf 14362001492) (lf 5972893719) (lf 5972893719)) (node (lf 140750441922748) (lf 138005219033136) (lf 140750441922748) (lf 140750441922748)) (lf 7584211049) (lf 5756068777307456864272)) (node (node (lf 10847144907794593103878) (lf 864790089333997620) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 16309182611) (lf 8559964864919107715080) (lf 16309182611) (lf 16309182611)) (lf 1024123) (lf 864770298124697616)))) (node (node (node (node (lf 1204363) (lf 1143993478646038544) (lf 1204363) (lf 1204363)) (node (lf 59926672416805) (lf 7896071254737473241142) (lf 59926672416805) (lf 59926672416805)) (node (lf 122610110881943) (lf 9076689871766028861448) (lf 122610110881943) (lf 122610110881943)) (lf 9408965512754617893054)) (node (node (lf 9597722763) (lf 10469670940) (lf 9597722763) (lf 9597722763)) (node (lf 93091568025196665124454420) (lf 882790748243132424) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 1843423) (lf 9076843001849941131286) (lf 1843423) (lf 1843423)) (lf 3408193)) (node (node (lf 14161436819) (lf 9372026939125384740892) (lf 14161436819) (lf 14161436819)) (node (lf 2056363) (lf 1130494776941264932) (lf 2056363) (lf 2056363)) (node (lf 16577847527) (lf 9076680890955053170744) (lf 16577847527) (lf 16577847527)) (lf 783715955024183312)) (node (node (lf 1269907) (lf 810742495758942252) (lf 1269907) (lf 1269907)) (node (lf 4899528773) (lf 1130533261996294212) (lf 4899528773) (lf 4899528773)) (lf 16309182643) (lf 702640711539064848))) (node (node (node (lf 10000343173) (lf 117657945423896) (lf 10000343173) (lf 10000343173)) (node (lf 61026184060967) (lf 963875879145603136) (lf 61026184060967) (lf 61026184060967)) (node (lf 48934106603545) (lf 6051198666989325418510) (lf 48934106603545) (lf 48934106603545)) (lf 3211529)) (node (node (lf 9731940485) (lf 9371720694350722990108) (lf 9731940485) (lf 9731940485)) (node (lf 65424633159703) (lf 140747891343368) (lf 65424633159703) (lf 65424633159703)) (node (lf 1892581) (lf 7969822192339821985828) (lf 1892581) (lf 1892581)) (lf 3244369)) (node (node (lf 99516339626117) (lf 105565196386356) (lf 99516339626117) (lf 99516339626117)) (node (lf 12685058221) (lf 91269867372582) (lf 12685058221) (lf 12685058221)) (node (lf 15906726059) (lf 9076870048736472842308) (lf 15906726059) (lf 15906726059)) (lf 107212853706780)) (node (node (lf 532509) (lf 7084360467899201519662) (lf 532509) (lf 532509)) (node (lf 7047159881) (lf 1044953871208480856) (lf 7047159881) (lf 7047159881)) (lf 8523800631) (lf 139647641436176))) (node (node (node (lf 4764852231) (lf 7896026202248525037592) (lf 4764852231) (lf 4764852231)) (node (lf 26941189365777) (lf 8322187336) (lf 26941189365777) (lf 26941189365777)) (node (lf 14564376728) (lf 8560181040999756775438) (lf 14564376728) (lf 14564376728)) (lf 3473695)) (node (node (lf 11745239183) (lf 7084369465202851627036) (lf 11745239183) (lf 11745239183)) (node (lf 3825655861) (lf 1062934733606715404) (lf 3825655861) (lf 3825655861)) (node (lf 7852597349) (lf 9076897052742051069988) (lf 7852597349) (lf 7852597349)) (lf 3342697)) (node (node (lf 118209782161559) (lf 12885590080) (lf 118209782161559) (lf 118209782161559)) (node (lf 12819292335) (lf 107762541953072) (lf 12819292335) (lf 12819292335)) (lf 16175194343) (lf 17046986878)) (node (node (lf 1368227) (lf 1008901980485746734) (lf 1368227) (lf 1368227)) (node (lf 15973531790) (lf 140754334580840) (lf 15973531790) (lf 15973531790)) (lf 7986913337) (lf 7084360451406527102992))) (node (node (node (lf 9739988966106397196292) (lf 1143997876692221976) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 12148170899) (lf 1008923972597448790) (lf 12148170899) (lf 12148170899)) (node (lf 6510321749) (lf 6789140491931134230550) (lf 6510321749) (lf 6510321749)) (lf 3178801)) (node (node (lf 3288473613) (lf 1080949679992668188) (lf 3288473613) (lf 3288473613)) (node (lf 516147) (lf 1130493676355878932) (lf 516147) (lf 516147)) (node (lf 16443547813) (lf 1098997064119550000) (lf 16443547813) (lf 16443547813)) (lf 3441021)) (node (node (lf 48932092846089) (lf 17046683732) (lf 48932092846089) (lf 48932092846089)) (node (lf 581699) (lf 1130512370469748792) (lf 581699) (lf 581699)) (lf 62129722695729) (lf 6641512492847125954576)) (node (node (lf 127005875298439) (lf 8855301945472603127860) (lf 127005875298439) (lf 127005875298439)) (node (lf 64327135043605) (lf 8560036922513145774088) (lf 64327135043605) (lf 64327135043605)) (lf 2056427) (lf 864770301614358544)))) (node (node (node (node (lf 1089541) (lf 7084252369413516525592) (lf 1089541) (lf 1089541)) (node (lf 90673421238059478307651620) (lf 963870381587365942) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 135804116164807) (lf 8781695088973470040072) (lf 135804116164807) (lf 135804116164807)) (lf 141303419248833)) (node (node (lf 1155085) (lf 10469998620) (lf 1155085) (lf 1155085)) (node (lf 134702591025317) (lf 972862740790706184) (lf 134702591025317) (lf 134702591025317)) (node (lf 2089183) (lf 7305658340891777351716) (lf 2089183) (lf 2089183)) (lf 3195205)) (node (node (lf 29139004497941) (lf 105564659515436) (lf 29139004497941) (lf 29139004497941)) (node (lf 4362575917) (lf 1130511269615927332) (lf 4362575917) (lf 4362575917)) (node (lf 16577781927) (lf 9003083065844430651448) (lf 16577781927) (lf 16577781927)) (lf 878287699444989976)) (node (node (lf 10478164998020038557708) (lf 864785692092792876) (lf 10478164998020038557708) (lf 10478164998020038557708)) (node (lf 5973286983) (lf 140750642962500) (lf 5973286983) (lf 5973286983)) (lf 8389566517) (lf 9371648630159615164432))) (node (node (node (lf 11074117765) (lf 774702703623634968) (lf 11074117765) (lf 11074117765)) (node (lf 91276186993368266130636814) (lf 1144019866924777536) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 5973401625) (lf 6789140487533087719438) (lf 5973401625) (lf 5973401625)) (lf 3326217)) (node (node (lf 95118293049477) (lf 783712102706954268) (lf 95118293049477) (lf 95118293049477)) (node (lf 135802102669479) (lf 698140415009931276) (lf 135802102669479) (lf 135802102669479)) (node (lf 1876131) (lf 7969876235535350530084) (lf 1876131) (lf 1876131)) (lf 3539285)) (node (node (lf 810733704834072708) (lf 123157382692916) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 4362592303) (lf 1130511269750145062) (lf 4362592303) (lf 4362592303)) (node (lf 68727060930605) (lf 9003056051943247773766) (lf 68727060930605) (lf 68727060930605)) (lf 11678277678)) (node (node (lf 794649) (lf 819750794525327406) (lf 794649) (lf 794649)) (node (lf 14832672909) (lf 1130534362850115672) (lf 14832672909) (lf 14832672909)) (lf 140204310421687) (lf 774698305577123856))) (node (node (node (lf 9597689991) (lf 8265006119719660945432) (lf 9597689991) (lf 9597689991)) (node (lf 62125695688721) (lf 1080987063388209224) (lf 62125695688721) (lf 62125695688721)) (node (lf 761939) (lf 7969732111551181389844) (lf 761939) (lf 761939)) (lf 3227941)) (node (node (lf 1187857) (lf 819740902410338332) (lf 1187857) (lf 1187857)) (node (lf 3825639449) (lf 738675560569667598) (lf 3825639449) (lf 3825639449)) (node (lf 7315693605) (lf 8560181054193896308774) (lf 7315693605) (lf 7315693605)) (lf 3482023)) (node (node (lf 963853893275631750) (lf 12885917760) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 1581121) (lf 118757658394672) (lf 1581121) (lf 1581121)) (lf 17114718443) (lf 1080958479508570156)) (node (node (lf 10773348923200854310916) (lf 1008901982364893230) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 7583899665) (lf 1130538762775740532) (lf 7583899665) (lf 7583899665)) (lf 7852597337) (lf 8855247882485865283600))) (node (node (node (lf 9740205143287027277830) (lf 9371909843336049639448) (lf 9740205143287027277830) (lf 9740205143287027277830)) (node (lf 8929043885775664726162) (lf 698136016694919176) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 6241820701) (lf 8560027923010472411158) (lf 6241820701) (lf 6241820701)) (lf 3391797)) (node (node (lf 401425) (lf 1008892084881096732) (lf 401425) (lf 401425)) (node (lf 1548467) (lf 1130531059751780372) (lf 1548467) (lf 1548467)) (node (lf 7986815079) (lf 1099005860212703280) (lf 7986815079) (lf 7986815079)) (lf 3359103)) (node (node (lf 101715094462601) (lf 139652339056726) (lf 101715094462601) (lf 101715094462601)) (node (lf 1613893) (lf 1130533261190987832) (lf 1613893) (lf 1613893)) (lf 132507192107241) (lf 684626313834856464)) (node (node (lf 8486322024707295297670) (lf 963869282075738164) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 102762974726248130400518164) (lf 1098953083654111240) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (lf 14020088513050138345532) (lf 1008885487811231760))))))
set_option maxRecDepth 524288 in
private def p21081 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x163c2e34e918a22173425d852e9d1f0a3c1fb81289cd312cc1c64e5f80ba397c7344e8d83ae36720bcc1790119397e72f866a9d130ccc1144e0b80ba39a21c4c37907111a7e4a38e8912a919de34f86ef00ba382a136c1ef04da198e33b86629d17055c2e34e8986a20b2417f836880ff074c03f414d821e053271ec51306f638f2743c04107113a1626284c7003939261bb82b71c9239a472cce590d5d3a0e1df84728a5313ac2944db586f614446da42c385860b1418c4e8189661a9a366c6ef0d9a12d273fc5131ced39f615085aa9c171aa4701408189ce14aa03fc50b1c15000603f8001010107f615f81fc9bb70de46ed4e7b8b0a14aa73cc50d0d4d39de275852e9ceb035c0844e738a2639c61bd83949cdf0f3c0844e6d834204fa6f0c0271bc139ae2748da09cd3074c28681f09ccf14546db4e6583ae07f2731c37909d60e226fcc1d302e20ac46fc807e9cc308d40f74e5f8d2a1ac47014e5d8316023a6b1c005002a358a72dcd9f0d5139663648668882f13242b44413882e104c2394e579baa1b4272ac23703dd394e2a784c90b4937861ba84e107e60e0a215c37b1bc110a62148469085539462c784f509a5393e1fa83829c9b13d46f14e4b86f2358a156c2b7055939262848409071d18f6364863c9c8f0604722c06101190b4628e806507290b3e167830705a1390e274852e855b074c1564e418cce191637086449c7f133c2618e3d88360e5271dc009000a057271cc00502bd0ab6281805903e10aa615682ff055136760388d9c9c6f125c2564da7893e1564308499b86b6369a0b1c16313f20cb44ca416386460c7418f899a82c3058c00881608b5b075401f81e48b5316b425d85a88dbf1be4338c6df0ce128f62cf85a1147938d604b80c69c67163c27a85a69c6306ec0e088609c5f0d5c1644e2d8222057a715c4b7097215a2714c46b07a9357612085f11ab91b5e34a86d69c4f13c46c84e25822204f2711c09701b9388624d84729c3f17cc31245cf8b1e16aa2e5c5cb0986173a0ffc1d70a3e07fa70ec4831b7905060a081c7036a20a26d4c3531b51386e23083d29c27125c1e944b18386384a257c4b108c212ba70cc4851b79385e385869385f61a743494e1585721c14343c6e90d0d384e0dd81b5104d38460e181bb0382217a212c5c90b8e0b1c21241ab832a06aa707c3530ad133a60e081bb036a207a671cce919c538360ec820700391a9e02986a69c170acc0f84e0986a60da2703c0d50211381600984d29c0714341c6c3770719380623683d49bff0ddc02e838e9bfb011409c4dfb83ae146c2694cdf99be304402e8bf699bf01440298cde9bf307c46fbcd610c6937d608a841307e137ce6f987e10b3a1f6a6f9c59f0b42202a6f8c07b0cbb197437786368cf71b8433d4def8a4e07bc376cd610da119de37686768dff375435946a786ee0e3403d86a70dda18d235cc6ff0e021ae26f6c1b90f1537ae1dd83a115392c065c1828b160137a602f83d49bcf167449d4de58dee1af637486bc9bc70de46f0c03b0711377e26985f50b2611ca6eec1b70f51029e0ce80a69bb701141c4433f867e0d8a373c6f70bd218b631686e69bb311e42fc438186ea0e026ebc65b1bab1bb43534dd388ce0f126e8c2b3128d077e0e881de91c7238c0de88208bf717bc2fd4dcf836e1dea6e6c05f00ca0f526e5c06707a9372658681af15d917e62f785f89b8f1e040a587789b8b17bc19485fa8b2316942fa85909b870dd426c83ad0701370641c844712e136fe27785a49b7b125c25445918b2211ca67cc5f3093a17143094cf5893217cc30e837386aa18521b8c6c30ca905060dd8828827704ec004814081230dcc17e8370811f0244002808e99c733d467185dd1a0133a66748ce10bb633e2674c5e30bb233a26ddc35b0c2d36e626d81de9b6f075c15e81fc9b6b10641ca46178be6185a579c37903aa011c00e4af195e62bc423946a58d921a926d9c6ef0cb936c62c785cc813b066404e46c78db21b1a6d7c51f03f936b60eb81fe8c9f12143274dab8992169a6d4c205049d366e0ca8d9a9b4f17cc24f85670c29369619a836e8d431a84321c6e10c8536660ca8d989b471a8c324c6d90c9136862c785a48d07120c1e246338c661a0a6cfc6ef0d3d367629081fc8d831c04360466f8dea19ba365c6c10e021bc2362c6cb0d891b0e31686c29b37121c6ccc3350355365e35286c90cc135562438d549b2b1a7c37786d29b27167c19485fc9b2314d42a74d8f852a1bfc380867c9b1b14442944533896e1722298c531096e14ca36ec5170b9118be31786dc9ae70cac6b94d8b9ab21bc26c4c7030de635f26c3c1b51009361619983689afb0c9c6be4d8385d2355a129c30f04a5360606081aa9aff07640ed83189ae335c44008261135535962f78d649afb17bc240859f0bf9193637a864c9adb35b41b1467f8dea19fa6bdc37d08e535e621a83e907f535de1f4840c9aeb14fc1104d73890214fc2ff4d7184c6099c3df4d6f8bde0b742cf83630bf635b637986969ad70ce409981a89ad307044004d6784e60ae26b2c4810bf9358e27a83889ac31bb43314d5f8e160d8c34dc6330d35357630387070ceb1b7c33a46f38dea1bca6adc7090cb31b2c32c4d598e021bfa6abc33106d135560ca80c50c9f0cec0d546318c62193a0d4c1950351) (ReplayFast.packedGroup 6 0x1d24621805b080a31dc6238c9d1dc131de01685011b86396c1c7474980ca39cc76f8c46805300a465a8c9d1d8900a63a48029196a32746624029996a3274049806505a235cc720802898bb0ac44a346a198fe31dc2ed8c8080531d246688029030a0b3c76681af18fa320463984a305662882014c1af185a31f463f8c5d196e31e404a869d0052028e35080a2993b36e40328e73193a32fc1d68cc89dc331140498c391db2310c2028a5b89461c0452d4ccb8bbe332a76fc2d10bb23132762c7491db233160498701020e1ffa65bcc2d033a31723ffc7ff035e128c63e4cb59db63b7a650cc9f194231dc65a8ee1196d328666282b11d8a31f264fcc73193e3284770c4a3080a296a662c9671cbe331276fc03b0d2a0e2476ec4f1079133162518cc49db700ec652c06519493b660328e729da700ec7314ecb98fa0e7c63d4e6996422c8c2394daf835e31fa6cac1af18e5331e0d78c7698bf39a41c040938126317a617c4e70deb15fc2964093998e018437a8e73012600dc01a8c2e998f018437a8e73012600ec0048db90302057a65dcc43072e310237ac6f518bf0184049800902bd1bd637a8093001200ec01a8cbb006e30be0c080850e921ff434a8701034e1ffc3cb87fb086230bc0ce8c5e8deb024c004806102be01847208d730842024c004803b006a32ec04286f519a21d247694cbb80c2327465d84211ae6057c37ac17f03021bd465b4cbd9b2a3b42376c6ed1da132ee7658cc7075a32f264ec3b70756330237fced109b200c43698d9f0705024e04980610dfe39cc045808d1c8e037c0bf8701196e32d4251839f14b6100c65d8daf1c9e327276bc4390896219a755c0551d553b5628181ee9da313642934e418a3239c237fce410dfd32e662383ad1881329673884b707111bfe04980611da21424045808d01be05fc61f8cb7197232d46528057094614042bd838d0dfe0f92769c4a30ffd3b46049806108423b340bf808c9d9f31141db8c469d9b32dc65d85d91971312672c8e0a810315ac2bc808118913b2e1d0839719813b1e7638e02999f15ec2bc8cce9c83060422b4d75999a14c2054c0a90039333630f809099970e2427a8c4a994712140d3474981d203d46154645819a39040f745099aea33141d08cc881270184045808d1c8e037c0838ca303ae36bc6b983d70e02146c0fd8e650466053c6658db91d8a31146628ccd00ae14241c686ab0c8a033404987490039332e1bc80ad0039328e65183d70e02332c7628c451942331465580571d93380c28682351d8f1ac433581ee9d8b128c4b34e518b0614c2727ce030d561a3c1f28e498ad614c2665cdb9078239246228ca1198a32ac66580570a1a0d8411a857904d939262518d75073e143c2758ca9193e310c29682350aba24ba651ce71084239cc27d851919461bd425183b712ce334624b83d8994732b46238ca319a20d8411a80550ae609b26f7c51b03f536e66dc8cc5072e32fa6dcc3ab073e32f26c9c3e5094211626c0c85f036e209a37acc4519923284666805500fe140c02a86690d221bd466283a1071935d61db839f198d35ce2908e708e03125c1ea46f58842176c66644258a3e1092377c5031bdd1ba61968d748dc3014473046cf86f23942364c05d1c9118060e88db8870b121c6c043758bde18020f0c1d103c107ce1ba838483a7074c0f9438f86ee0e3a0f7c1d303dd18262f886088c0b17c430246b78bde35ca357c5ef1b2517f62f785fc8bff17bc2ff46078be2181a34ec3b11c9d1a2634e86888ca31a7432846918d921aba323c6c90c8d1a0637486808c571bd431546858e021a12347c6e10d6d19063778640896b1b3c25a42fb8d1e0bea346c69105f518ae34682fa800718ac0014e5389de394a71fc4c90a9d37d60378e3e85a30dec168437d86fa37d26d3c5f31b4d380e02e8e029d870d4c6c243738be60dca6dbc06d1b6d193e0ca864e8233065c08c45998bea1662105c1d9041518462f986108c2717cc30946158be618520fdc1d703f506960ca81a4834f06540d341ad832a06b20f5c1d503d507a60ea81e883cf07540f341f983ae07e213fc1db04fd0fc61be83f083cb07540f24d65865e35926d7c06d1b5d3a9624f8ea49ccf01b47334cf986b233e2118c30f06120b2a116c22d060208c2727c0311c9d3b0600b80c69d7f0dec20c82d08d2b11841ea41fd80c607f2335c6950cd53ace28b8eb29bdf074c11b85711bdd3af637685269d7700ec7234eb9896e16926d7c1d7058e36ba72bce570a4d07f60eb81fc8d771bd435d4e4f86ea13647274eaf86ee3aba6d8c51f057e36c275bc11308e50a8615085a888431474210438386ea0e0a1cac37b00e214841ca41f183a607c275ac4f50b493ace30585c69d6313bc6d04d9d83ae367206cc0d900393abe202838e9cab074c72a4ead8306115a6cec2bd1b393aae2818e609cfb136427e85710a4d1b5e2c784f51cf907f628f81fc8c7f18fc36b85269d531b5c31f4ea78b6e21ba752c5671b753a6e0c28e9a9d4737dc03b4e3d80de38f21e6c3cd08e510861bd806f08420e52750c5130a5d3a7e331826a84db074c1364e9d830e3a6e01b808c9d3313ac6ed4e8786f23a1a74bc6190db31264256468b81ae023a325c7010d160bea31dc64b0db218ea294c5130a513a561aa861b06dd39860e98e609d27)) (q (ReplayFast.packedGroup 6 0x3b2e083810b0452017c76548e39aaa02f447b88f51e0a0d3c24988e3020e032430387030e121bcc32c81b1028a23646ab88f1119223e4783c47d0d5d238e2a88553117a035c6d447ef91c61fbc2428a329e0b3bec47d80b91b313c0e0dd81b31aaa1e5a42ec61f1c6d1fbe78088e31d923c0c42e81bb0fdd3c0e0e081bd0ef93c06199833b11c7238c0db81b310b93bfe2cf812518e13bf638186f30d5d3bee1aa861d06dd3be623e859d0bf93bde2ce8d649deb362c2fe4ef38bd23bc631687049ddf362c7724eed86a60dba775c353049d3ba624287489dcf16ec3024ee586923b8e2db86049dc3084414b4edf84e6192a768c125033d3b3e6c586049d9b18b437b4ecb80720232362c6c50e11324637b862d0bd9316662c81af19213b2605c81aa9aaf0d441718d569d8f010c0f24d99890a3662762c1b311ed3abe1a882e706d932de2728cb69d2700e40f341a3807a04fc0ca81a308e539b628681ee9cb732dc0778df0986f01a461b468d848219d434646ad87ee1ab2616c0691859395e325866d044139561408e4f831204ea27cc4f9008e079a701c03f03cd19de33b838089c7138c14880770cba07826eac03d1cd936e626d8cb69b630d446c1463f8a020ea401284db0c7d14e629c820a9b5f136c27e857118f632da6cac41b1ae5364e076807a8c7f18fc03d4d7589f2011c1c44415882a103c239445989fa1162665c0451c9533262838e54998f0f8431cc68f0c71331614684e303c132fe14589388a0b13941c040f18a0a008407886a6997b09d41664cbb80f637dc0f74cb98a4207ea65bc02b042a077a0f8c059056207c265ac27506ae0b32650c4ed1d41327e05e83c6993b054408c4c7f86c2255263ec4ed03cd31ee6d986d30a4d10ae275842a98f305fc7224c7587ea0e0a162c57b058a149a639c055046a140c1364405880a0e7c1c74c5f89f207a2626c33306d20c2411740038c86000a043c087000e0372625c0370115311e16a82cf0562252a622c1330672310e24381a8988300cc26d85270da6367c1c04c3f8202388a34ec5030d3930f6286805d046e3b1a61dce1b078930e628083a1071a1aac34783e0986f091c28d8dac985b091c6f74c2b997a00b202dc05b1d5d297e173836894b715ec3d9486787c21ad43598d9f1baa317a3ffc27505451e0628f81fa88d3093c1878209003a046423483d88ddb046400e469f9baa1a7a04cc09904151b462878c2e8d8f0d6418c46a1889610e43c0469f8da23b4234eceab0af61bb222cc38d0ade395a162c6d102df3754701408189060f0a014c08100c600a404780a3811a00d4083402d805a370a049c58f1d65020634e8c3d01463b646218c3b012630e416280291c061aac347808f01be02040b78459188902066218867080a0f5c622850f0102364a34ec0931b2a1a840148093058a028c34e869e8d5b13841c1469f9c061aac347808f01be1b1c22cc53108b215ac34f46a181463b6404986a118f5028e051809318721a8616280290d39028e04982c501461ab234fc4a107c9028e014809300ca023c04680df003e00ec01a8037035e028a34ec833028e2592051cc7f18f230b465b80950145191617e82d2858b00a422b82c48a1308d4322444f896e378a162c2c51d9e311476c839f18850b46288852e858b00a404982c5035e3b2a162cc9d00760194046402981261424227818703161a7461b8c3f0052020c61e836105a20b1462385151c8607ec73282a918960d5c14789ef1aea0da4500833503722322162c2d1187e30f41b08c390af625944aa85db12d2052c6668c4d128e259c16281b906d20cd444a42d1987e30f41b08c3918760ac434f4029889e1a7416880930a1200a401a8ca5187230ec621818b0d4230fa34ec44f05a2142401480350126296c61580830ffe297c34e4c2b994a1ab252dca5b00c606bc63f8c7507ae15ec28d89690aba07ea52dc18b19691d2619a81a8889f0b442278c43012630e462284050a12296a227c44f05a2142404987490106327c52fc51503f630ac1eb46c798fa31cc2518e4e8d5b1ffc34ec1af00ae32e4639444f85a21424014803502ce024c34e8a5f1872311c6228c430a02101402d838f0d5a1b1c2518ccb089e31041f985d90bc6312c6268db1187d297e34e80930a120b4403183d70e02146c0fd855d035e31f463f8c75094615ec52f469d85a214240148035012632840c28c9f187230dc6238c3b188a310c281805d080a0e3c3548d9f0d3a332c6204c9f85a214240498701193e06bc65d4ca185a214240498701194132d66ca8cb51977015463d8cb99d9231d265accc71b2a0ac46d78d950a0601540f886690d22380c3ffc1af18f51d2638080e90ffd1a861588e5e85a31424049806505a239cc6b9874903161a82640c27702311d26049874900ca39cc16881af18fa31fc2ec8c808e931d246224c2b8aba14c2284c509012630aa652c063011531762888e928a13142462e83d5092e114a63bc1d70a36399400e827b0231142662e8029006a398c2844c5d805200d46524029812632d4014818b1856317434a83c48147028c6e14c5d80ca0b447398d730d430b3c3508c39187e317461d46a1835e1a82615cc2b19723b6465d4c2b985606bc63d839718f130ae0328e73035e31fc1d68c78805332d40498c9d005230ac6208c39188a) (q (ReplayFast.packedGroup 6 0x154c303c34f0926181a3b4c8550ed20cd417e82ff0122187444a896b12da1adc1a784930de235647728605128e16bc2da82cd02ae25923b4c331066a0b54173889512d624e44a384810b3e09cc3b4812512c5215678c88950372259a427c1330349212e27981e688d320cc0dd87ab1e3211a220bc4c3082d20fe1018e56904317c42db82731c2e18123bec4850db11cbe77d896c88d3213c120877d10d221bc1a7849308d220fc410886d0d6e1bc46ac86070aa2154c42580d719a111a60d988ab11f206cc3be832d0a7e3b1423487030de61cb677c88f088d31cb43978493069e21a43be86070c0a3b942a885530b6a21546de88bd11e60d4406b8d5704a2041c08483d7027607d401a841b08d13b16249834f08c211d42ff86f11ab2181c2a8855307b2035c45e486f90d221bc0d98ea711f521be4378ea78c3a21ae2418e3690cb0cc4776484f9e3e3c8c432884f10d606cc78e886e90d73c7447d48659d8a21aa427c4930c063c8c78f861f095e333421782d5109e0b8c42a8eff10da3a9c4324eff83662252427c84f027616a477f81b311f223c42cf812318e13bfe410886d1dfe2192793c5e91de21812792c14b0c1318246ad81b09e473c7c790c85d12d11b6630e86d89e3f259c0df883291b3192c336821e90d3236441081b910d123660d981bf11e91df63be81bb03661e5a3bec821036a1df242ac85503662362427c84f0366232267ac55919e93c762418e969e37035c127429384e60b5c1494f198176366a78bc20304b20882107c2f9041e0a4a78ac55d01ae0f62789c3e9086a1032788c49509593c3e35e83fa9e1b07d471745498b5235222a1c5490a86134a785c08502153c262478a1e94bf0d4452f4ecf81ae0922706c48b1dc9281e19d80b9034a04ac09880831c1a281a35cc3e9086a16d41fd86b90c093b36248834f0b6a3b3c77b40b5816a3b32782c20501ae159c1ad824e9e0730b41674ee38aa6181a766c0ab00393b26068809c9bb30f246d4c3c51b1313c41c446bf9ada17f2319c6330d7d354e2d187689933124c7724a6588fa17a476685fc815f1214057464f8c3212ba057c64f035200f4057812b003912ae0c484aa8ed30ca43b44a53868e12440a585b903620ae434386549447124c77142418482255451181c10f551fbe19d87ee9447090452989550676288a529c2410fce294c4aa4a5d83ea034c12446518ca21afa529c7ef144706dc44a4a1f8b6a18123f7c4851d911f9e4b381c512a9090619987ef0fce09041aa8efb06d2360c173894712ce06e450f8895140f02e45034a1f840224e41a3827312d617bc23c83290c961bc43574a07834a08bc114813113a50906120896c93a713cc0f447e78532274c3f349e5912a06d43d549d386663bea3f3c7ef04820a643b383331b0e23ec24281a9023604cc1998eaf144e281c1398a5914ce168c194847d05ae1da614a86810dee17f23b3c61d12d9166631080908533274c3d5424184821fbc19989d30b323abc1b7809106120ba44b582d50ed228843f389e50ece11e405c83290b3e1abc0d282290dee046c0ee868105311da616a84930b6e3b9438187050de63b2c31685e912ce11e4357844113f9166612089d304821fbc199859905ce0ba450f87670ed229840dc88f8943f124c50f87e710061fec78187d8943f02e40d2818502151666249834f0c060ccc310836906a2288c2cc8a61144a28142db82d70c0a1c1452b862d088228062d085e88b33288c199836906a2124c1a785990ece1da62498ee50e061bcc3b488f51afa28023b4c1b908f21abc4644767944206e446c459986660da41a883070b52294c3788d590c0e181477285510b5e16d43b487670fce287c76480b90936118c626859907a615242a1839109a5294e7658a5d14a63c1c5004a5d88f23764357853b0fb202e46264a2386660da41a88a651446298440181b914ba23e2532ca210fce06e446c8a5d82662972511c33309263b9438186f31446299452981b911e1299609987fb14bb02e40d24a238b3a11f46b285f90a76313478287aa93a7070c4b342418fde09041998eaf01220ba4257860308a2060c2e585a913a6280e7658d530b6a16dc50f49d3944a281452e8a570b6e052c2d08c9893a310bc6de42419aaa124c1a787ef0c3e090417382e913a2274c30386050aa2154c2db88d9137e06d46d480d70fcd274e6aa88950e061bcc6aa87ef04820ba44e9896a93ab168452b49d39d9635924e8c8f714ca288c5018d891dc9090630f84930666090447b8a6506d20d445118ee50e061bcc6b2859d14a909067618493069e090430386050aa616bc2da85b7092e274c4df815708a2109c2318dbc84831c0c37989d10aa609024e8cec3117a27546b2859d13a109064b587030de6090444a832f090217fc29d8c4c8483027c38386750e061bcc326834f06660da41838351017a120c1208f0b036a35946be8481033e166c78487d89e171c2432c8493069e1e5c46c80cb0362052c47982f588a236f2120c2f5065e09043cb4f0982360a9a781ceef1e0d090612f80cb04813c06228839302aa10a20d1c3f103453b2e2ce859f13f91fbe3f7883290bb121442e4ea78b3a21bc7538ef31dc9238e772859d0e061bcc6ec47ef82ce06f40d981bf1e023c0c3f788e312ce059c30f836f06123b2c782c0b91129) (ReplayFast.packedGroup 6 0x474001407987c218e403c4b6993fe139c25985211cf639fc0c78ab7075e2e7a321ccc7071d18fe03d8df7199112ce2598513062a11b418581990c86092c31f83d88dc301447518cc88c8730bc4ff45058afe14a2259c02b00920c540cb830303322b4c5518b4701de2da45e584b317222bcc1148b27042a14143d044b396d22f2c02880ef00420ebc03d86370c6a367c6b0838109661b843214b6980a203bc0108197033215cc11b8cc90cce19a433d863d04d601ec10a83af164e2bcc5c84acb82061e8a013c021004e2b2a5a9c9a3037222a2582c30306160da23e8c7d10f861ef412c87f48f87095412e87c28fa31ee43e882630f95190e1e78aec84732a6c1cd8a96805708e40c78049032e06643568af315f229ec5438215005636e41d0865f1536190c1e780a514fd2be61dd818e8473063c0cb819904722bcc356c3bb075a2a5a11cc18f009206641dd8a7b15562a1c2b882151b7203dc32f867b047209ac53f82330c7f042c06e45cf80a618fa2d5c46d07a514ae02e86ee8a0b0f3c082438f81fa000214fc053071d04e60cb819502710126024852b16c627fc2ec8b6d0bbe33d2024c52b16c6312c024829f07762a3a14fc03b075a2d5a024cc4b08ce01240f1c03b078901262958b631896078c282801f16be2b1c4ff8a8f160a364c6b4804916a5078e26c84db16ae011c58c40498c6e36cc6cf801f03c62db42e78b570092010c57c86ad16d2163c14f85aa8093007c0ca8b19009239540f045cf803e011c0228b1915f2078414082910b9e2da20f1c63d0daa13fc293856b0ba62da418a83031ca616a40f182289ad335a42ed8b6c9ad3178467aceb116d12c160cb805300a2013c5ad8b37160a106c0b282c7057a2db42ed8b528a0b312c00f8b5f0a5627fc26a84f109e613bc5ab8b6919ea01245b18a8f076a2c640ca85050cc2078466282811c9e2d4a282c6a50a0933d65b48b1916ae0c0c188803715f20aac65bc3f718f70a4449d4c4b93fe36246e94b71897e0e22578c525031d05de029817700f929460cb81991d0914ae4ff8ae109ce29442954ae188da143c28983d294b30e5c0c74a5789ce14ba49ac2b31269057e0cb830b0622057c0b281830595294e1dc818e94a316145b8465d8cba01da50fccb70cc21a941d7850481c7013c0b48076814b025407180a48cf30eec1e78ba68cc736cc33c414d809e05a40a642398472038c1354507846e141c028826b0cc607ba502c4190599280e5018239046a2d32501c46d08ce11c4570823715e1280659e823515c927fe23383c893fb31ec30045418a82151c26949e583b2075c12449d588b610a24dfc209049d265e1bc83c291ef03040d648f183721e52128c397075e300a120c0d504a1063e0c781bd048220ca3f3c41507a9063e0c789548483063c12087e690070c7c12a8802909f13bc6d5854e87b701ac216425189360e4c1ed424d84a20c2412648058672213a120c18f11e20902401c203044109060c7824112a91cb630c84698ab623da120c241112a21b4242834103821cb44cb87d90f7e201418e8e97100635c42348d68932f22543cbc48501762754651472d9c321e5c12083410926265c21787fd0b6a1cb23fec6051de226fa3cbc2410682124c4cb82dd0c06386421784510f2e294438285b50c5a1ff42f449d5826237624cbc86d13fa21b44cb831f090a36f4436845113fe16d430287030de63be450249bf85ba280247dc5b51e2523de1ad861491e306dc4aa486d890a35aa3cbca59143e2942257c0bb034d11a629f8d6e831f11a40c788f10f2e0cd419889690c3e21b417384af13c921b60c78969199a23c23cbc469031e23c43cb82e9199a25a23cbc469031e23c43cb89690c3e297c66684af895e0b540c584510212032449c894712ca09cc529467d8d0a19f23cbc9bf031e21b43cb88f690db26fc4ea88fb08d223c430f8eaf095e11442e5886d0b52280a4eaccf511e123ee6c388fa937f063c79088f091f309cc16b80cb14a523c64b381b903861eac78c889490ab11e435747fd8b3e27523cbc1b510011cbe2d1829485330fb408c418f8e5e063c14c44ab87260f520c7c72f08d2063c25589e4831f25b4120846912420d3c249896b031e0cd424281a902660cb429f8ecb0bf61bc46ac86050b6a36f4396c45112c9063e234872f0482248442a896b065a0b9c249834f0f2e06d439686f11ab218142d785b5031e23ca3cbc493069e1e5c35b86f11ab218142d785b50ffa063e22881571e020644625818e90db200c0da88f890ab251c2498241124221544368eef0d6d21b612089210a7e21b4196849308d23b9438186f31df217ec2cf88f1066a06a409989fc90db0cb424984751dde17fa42ac72f10da21540da880290db0904234872f1242124c1a78803036a23e419a81a914ae046c0998a05064a09cc2db82d70b42363c3024855890a23e23b4c493069e16ec79244ab890a0cd40d483550c3a1264255836c8e5f11a4120872f12411d9e19882e906d91cbe4b587690ece3bb475788550e5e26fc43647679ae61d9a4dfc7030de626fa6b9c7030de625ac4dfc32d1df2258a3b3c8550c3a1d9c173836512da181c436855101ae094445ece8d07ad22ae2108d7305951d9e3b48e090ece181c2a9892c8ecf1d9c42a486f9e1e1bda436c4930c0e3b942a989be90d3)))) (q (q (ReplayFast.packedGroup 6 0x2d6a156c50301c21a9c5d7416d8006012c0708b6315a62d1c5e580210c7d04e6001876d00d21414070863902722e9c5698b47004239e209cc76d0c72000c025800501c205b4334863d00f60004010802302ce04e455e416d8eda18e4001804b01c205b428086a7071a00843558ac70d1e15ec1f0416d8a0a1db44ff863902da0e04001806700d22d0458482ad1762145c4948bb282db000c0338069009608cc0698a03174e2d040b68ed49407000c02580e114062b4c5a380210a1a32ea501c003009603840b68ed514b62cda0b6c00300960384334863d00f60004010816c94032b4c55f8ac315ba0ea436449ff870216042828bb313fe008456983a9031d27fe07080030a0a1db403483810b022ecc4ff83a31cf22d1a4ffc5010752038435349298a6a182c2c08568905b0e8c1dd8ba68edb3804282c00301c201cc282882d16c51416001806b00e20384039876d0a0a20b61dd806b020a1eaa3b6c30b000601ac18a8071049203840398aca8e6700fc399475f89ce39ea3acc045027105b60b68abe8e7b2e9c1ce8b908e6713cc11381e68e571cac0db81c50e651cae39581b90ed91ca60808002896712cc5d3471799d21c5a391c4e71d411c5e6e7876e819b065c0cc80cc8dc3017c700466388da3732321c39d031d0e06236838107aa198c3218ad70dc201041bc8197033201945b8801c8cc70e04331864315ae0c54181822b021219e238ac1970332075c038801c8dc3119c1e1466789ca00cc320cdf103bd0e065b386631656190c56b8315032e0c0c0cc822b0cce19e406f8101154e0094370806b0e2a00740eb8b4b031e19041e78b1107022f6238ac6630c862b5c18a8303045619e40808aa700822e5437ac3af031d1b86331864315ae0c54181822b0cf204045538529175519e60ca84670332031c02083c28ccf119c4cb4663831e198c55383a307762eac6508bc68cc7198c3218ad7007e0c0c188806517560e841cb839f178e2e545dd84ed18fa3a646b181e9017a397415346638c862b5c01f81d5032e0664579801d06f62e541cb8baa8c8f014403d4643813e27fa320c3a307760ee45d58bc71c7a2eea31cc3a30cf114a61d1818e8a13256c0db889a871f120419785fe870305b437042c580e232e2135cdb90cc609aa07bc235123502561d180f080f327fc07b8003012a29fc035807884d308dc74f8cc881ef000c04a8a7f00d62a6c0348a8b0a1a019c5428a7b151e03840098aa301ee08dc555857b07421b246158ab3152e145c4ff85350d9e2abc26b82c481ef29fc5478aa300d22a2c025806b153614340f786670cf60e045538005032a03dc134838f01a606dc3c5438f832a06dc44641e3856224a204ac003012a2a6c03781e2870308642bb826a812b000c04a806d03c706bc54240f7841a03da0b9c2391545025604a8a8a81ef08544258a86812b000c547850d14f60254070804b0a11038600180f7158e03b40708a8f00be2b8a07bc0f901e6039c53d805f1575029e07b80a707360ec45d140f797122e441d28b8c814f029c5d340cd897a12fc00e40a787322eda050cd97070100ae1d083ad1711000e001802b08ce075c3204049803a00b61bd83d28057000c18a830b03320284015802d049616ac06e837b032e0664024873f003901260ca8085111a06cc416402d814227fc0248003014e0c0c18a8229071e05cc016402b814227fc0248003014e0c0c18a8229071e00ac5708a56805700b4066802b162a08dc597402b842a00ac07b8b47167a2d341d68dae81ef08dc5cc8bcb075a15ec2818c2a819b2b0c11b8ad8805b11b42338471079e2b3c7348ba7042a36e42bd86610d4a00b45c48bb30c7216043af40a186060c540538229000601244ff81e30142280c06680f7042a14146dc86610d4a00ac0168a00805700ec015450595da08d45a340f7962a08d456f40cd88da15fc6e9852907a9028602481e301ee0c2c18a8249071e0c0c053822913fe065423686430eb21ca410a80a116422c5456f80551ba60f6406686470cd2141458a8eab164d190e00184670c830f1431cc19703320de401d801c83c70e3c001819708ce0664567837b0c72078c00e463986160c54124804915862aec0758235020e1c5a1c7c38b000627fc2d58173071e063c1d084b3872e2e421c7c03b1b1105d639081b30e4905ce4ff84e715c21bd208ec38b1c01029e0cc819715e6374a052c72303661cca015c19703321cec39e801c803f0a3448e4003809200ac001801f13fe01e623686d107a5007e5698aa3174e03f40cb84670332007c5938af30789007e02983a300423a0472d4003805601242598b691546000c5e58573014a2b4c0cc819715e62c9c10a837b03ae00740228afd01fa007c03c83b9176e365458680a701c501e65698199032e2bcc593821506f6075c00e804515fa03f400f8079161a36545db8175071e029e31b8641014d0296024802b16d2000c5e58573154603f45698199032e0dec25981d7003a007c5c883af143e2c9c0218afd014a01e458640a58332065c1bd81d7003a007c5698a1f164e010c57e83af01fa36745bd81730c8501e6027816900f1000e23383c500562da45698199032e0dec25981d7003a012418a830315e608a459381d1042a011457e8aa301fa2b4c00f8195079e041457687c10f1a1c540268095014a) (q (ReplayFast.packedGroup 6 0xa525abc51309a52d3617f82cc96970b644f44b479ab2116229cc03d1d823752122c2450a712d0e673884f19c92d0617c828304392cf61a485bb1c2a18d259bc6930dfa17ea597cd8b1e111cbe092872e965715742c44b21890204946a94b1589022c4677e8c98808f011c62f4b0d89d2169a584c03f007a0a8a515cb09145628ba584c5b70b7229e200cc4db03c1003600c800d018d2c1e19c8afc8acb159401c82a295fb04cc56c8804883f159c20f4af38aba0f62206c45f08192bb627684e9055122f645e824c8983132426085cc8dd714fc11046898d121baa574c51f0b992b7e06c8ade95cb0cb4132853f0dd21b7e36f85fa8acb0a8c27b81e68ac315842b284d295c713042a74ae18aa2181a56fc24d137e07d400e42798bea09e255fcabf049d14e604d8538826f121c19c81368a67163c29985a495bb0fb42394adb83da0b2256cc4f71c060a8a27bc2a309ee0a9a110c32d04421b7c1ba4ad7865a3be2569c06702b918561aa8614959f010471a476786aa186c3b34acb8a3a1722564c5b907d210d40a5840c958f147c2e44ac386aa186c1b546158c361852557c50f155d2afe2b28e6504912af60a98f0c8f231e444ad47298e52256a55dc51b0ad128ae2da8a2a956f09d41644ab38de2356431a4aaf8a22185a555c49b07a52a9e01a808895471694155408780be021a54fc5110b91287e2a88a1e95370d347844a978a2e105c2e44a9380c61e02547c0631cc912ce272803309652a2e2ac858a950f126c1ac85c514b52a160628a83890e0f2253fc27702220a8a53dc3230bf929962e2861694b7156430b4a579932253252ac54b0459287e2d786168c2b156430a4a07893e15641134a038ab6107a33cc1db0cf1280629f8203043d185624f861481b3036c06c42bb847e0be415d48f78b3a111c5324137826e23da4ffc5a5054924a603681fa91c71694153482d825e04dc00e441f832a127c243841f07a5207e2d282a88f870b644a6479185c220e23bbc14b10f11dbe096801c8edb21640a38a2a8ec70a94153804303cd19e613b801c8b27092c3b1824e883f17cc6dd84730a3a164c20f85cc88cf119c33c83c88ec701a4732427984f20c623b0c4bb096e1732394c25b125d1c8e2c984d28e2b018c0fc46ff8136082a33bc971124a11f429f85fe853b0a7411645578676031411745558aaa155c26944e3867206a2259c3df0ced0e9e26c8a06805f00bc271405b8a1a016a08ec3a1023905de1d38176841f0c94107448b8916238a22cc34d1dc508e6244845881c7096c3e1402b805612ca011c02301c5057e0af82388ddf00c463a46e188923b5a36bc0551cc1181624986048c6b0d2431a46c989060f22358c51712511ab602e8e6c8d570ecc6f0469f80de365234ec3231add198e6b68dc4870b06541c241eb89e607aa302c34f0c0918d62478ee68b5712641ac86128a0b147420f8e7089ff3b741e240af867602ba26cc0b91009135e12e833e88b310c46bb440586463be2113c22707b10ef60228d888357121c0d5438d9aea0f1a113ce2303ff01ac1e941eb807e089c0f541ef877a11ca02dc05b1cb207c2078c197033203c20afc3a9076a2e22039c06f084201ca08ec05d08b101e603780738836057a02bcebd03dd009e1c0846d004e1414202805700f201cc54d4079880a047202bc505004e101453f84d7153e2a3c03c8381154615ec1db81ff1536015c28083c1071a1a7c54b41ff89ae009c2828a9f15460edc547840514fe01e41c0837b03fe1c54545869d07822a5a0ffca9f15460edc547857b00f20014020803d152e2a0c34e85ab07ea2a2c52a86ff09fe13f45598aab0aba0afc0ff44a389b20ec43774405804e1414251806b1536135c54f8067150a01a4545850d00962a3c1c0839f187a10143648aab0d622acc33585171cda08cc4948ab68947135c0138505153e01e423684670952128c31a8a970c7f0eac0c74635832e06641bc80410e9e0072282c6350a0a017c39445058702135c0c7850500ca3802282c505062a065c236830b08ce066400183c1095218fc1bd8715003a09241ec866316ae2e345728b3d094608d43b0466386160c5412483ad07562edc5af8ae9168615fc11a876107ba1d8a31fc63f17460eac5c4463f872e0e7c5c646358a0a198c04544d789ae18d42828065011618d426b80650a0a000c1c083c114a239c420d863f08da04041ec86d11b9118fe00185050116040431c8ae5035e2c1a31cc3ad031d18d60c7802700f20e041e084d70e461ab455145ab952601e41818311007a00fc54182a3197e2a1a26bc0270702135c2d58079078208e40c745ab89ae0e043708003078200ac0c744d789ae009c551838108da37a400183c10966063a282c005006a000a26bc531070215fc2d5407387b2144c6174015802a3812013c073004e16aa156c1b9103d009e1c086d1004d05b62c28e52827304e43bb81210f2104e609281230edd01ce01387230701009e0398381004e063c1e086ad031e009c1c083c1075e2e42078c1d5007e007203dc57b0b9d009e00185050eda01a409c882d004e2b0c5a080f11699009e001876d00d204e4282882d02da019c02580e10a0601ec013802100462b1c5678abf14022b6455e852b1bf2135c56486d715b501ee28180030096038403d86351ac23b5415682370d4e) (ReplayFast.packedGroup 6 0x17c41018e1708b121be78385a310dd26a61a781b080930124615482189222b220bbc02502ed157e1a3855e845f0c54013853b060608ba3f3c49b0fcd1ae624786b886930d244104867872e219a455c143188d1ff603788aa848b0d0c3fe404980923c6412248f1898e14ba3d1c4bd0a5d1c7e0dc81bf0e3d012602484ce8edf106c2c8473186f6075c5e5472b9e32133e0dc81bf103112e61528ccb0545064e19685fc80930124250819305d21892246c4a10e5507fe17e82cc8327064c122858103fe123426c86ec891b02f462641ff891a091406880d50092128431283311b06042c1838b0915b204b40ff801d099e12f45d8448d8212091206ec12d01b9064e25080490c4a091419882e90216355c084809701aa12340c988f103fe30f43b7448d8662091408582e90212035404b84a103fe114c24d802d07a61dbc25c429b8e62167439b424593a60124250862517b204cc5dd855d0536091402482e91ad6355c0c686950836070c24687a70f5a1ebc3d186c51591264e1ca83d68dc311ac1ec429b93a60a6c0c9813317b116460378e70801f003c00280c689f31484269429b853630aa1e8c2571351096e12d826113250d9618382fd054909161228bbb0b022a145ec429b85d2274a122c24517760f442c08c2b06620da4183830b17b2266c24384f9054a13d42c84245977609141e7855d0b020124615833105d20d941718ad308ce09e436e81c90942121c0d4829b08b6275418c86e1154214a45d24c5f88d60f4a625c3311c1130f624d802c985f0eec6d7482d905a06a2615c4a1009218923d1c7a30f6e2a6c3d740dd87da03725ddc4a113a601243128bbb17b3070c6f64bcb8a4215025e3c157156d2eee1748d6b026612e470d41c9838607225d8c5a50ec52db627484ed054907263c581c90ee12b7e0e1871295471f1c3e982550ff1280e2db88dc93ff06fc3c449d3838606fc3b8499b890e0f0a13bc0b70039037613b8c9c800f001c00280dc8093012430d86ed838a1bb2478c193032204b40b248e3829e2db245ac47908f611dc481476f807a1dba156c1c505591bb60dc8892855b06fc156432186420c7c19188b48d8f06140bf86ec889717cc13a86c68893112c22488328f3739c426183f08f0709dc09681188b7f019c0348ab689c7070c0e288f08093156424f804907b112e60c9818d0836114a160c4c31d7107fe0ea809b83b6026a0f3c54b1509012619c8049035702ec0d5409b89a212fc4ff404980920d6c04d4049867206542ac849f0be635fc30b804906720354068802d105a138c0d2846301660f4c00e8421190106b6224818e826f39c41e940498092280c04d412f838a070c3d4409b8c36281c402867c80931e0c0ca83390be60d6413a83190136156424f8617097204dc6bf861b035a04bc02481ff0cfa02e408540498ab2127c02f8048835b065419c85f306b209d418c809b0ab2127c30b84b90b7e35fc2c781e7058206b433ec4a11c2206fc33e41ad8ab2127c05c80d5005a06b400e8463023112e613a833902660b942c741ff826e156424f83590c2e16fc19c85f3032a35fc13a83190c36079c09781ff01ae2b7c2508e11041706fc38641ff8ab2127c1ac86170b7e065419c85f304ea0c646bf813703ce04bc04d820b099607fc00e41e784ea0ce42c782c103ce12f425c86ff15be046423184e283cf079c55147838ab2127c1ec467d838a1dea2c7c2a70b1e13da336c2d90ef113de27b88e28ac70b6c3f2455f8922052c0d843738686357c78442b98cda3c5a110c93f0f060d546d2878306aa274c11089810f06266c24f83730aa20d5415c861285f719f414a42b98b5e2494497825911362534492892f130609cc1a2820305f60ae2110c78306aa36943c1835513a61e0c4cd849f06e6157c2b183550c2616fc4c087510e9e226c492892f0696134c193825904061e6c17382211305274e199836e881b1034357478397623c643c14043845e010c4e94bb1927e261444d8bb1129a2c544c14bb194022d1e1738090908706cc4214a018f36226a336cb470cd91e6e0d988388f0719dc3d8468d8f3606cc3c142fb864e17bc240853f0c962364378828d17310ae612c8203064e0d1413985ef05f61a3434381af057108862f7859f09021adc29f8bb10df20884338821114012ec62cf853f1a4213bc68e4b8d9b1617fa33bc677171307044ad43cb813e0f2a33bc67706aa36945d847778b52283c686476d8eee1db2507cb89171a283a5c4c59f17112b4e5d98ad28eef05143bb4bb7817e04c40d24bb3802e004406e47239af61c8c23946778cee26125d7c32708fe3b4233bc1c10cee256a5b4c48702622eba33bc6771aaa2ec252bcef10bd519de4c08b6901220b9c4c18925065a295c6c58676976306d444d4b3d82962cf25b4c1bb10712cde08f8b6884230c94108828d05062cda5cfc53f173d1a7629f869c975f03040d349ad9e0e26b25d5c51d1bbd2e9e1a3834f145d2e8e10183250c552e7e2cf85fa8aaf152c2ab4b9986520dd2144c66f0c560a2410f4b679b2214d45b34b958b7210d42f44adb85f209c456d823e97230d1476f4b8d8b4229b25c4c59d14112dee6c58c9896972dec5a589f496f70b7416b8a1896e311841ec4b6d87de04625b4c12311fd2d9e25b856896bf09ec1664a6586b229925adc1250b42))) (q (ReplayFast.packedGroup 6 0x13a42d2405b970e016c1b5c733166a0a0414680a18b522f8202dcbd700b635bc75f8bb50e662cd426d836b1c9a2e84019839b014207821b5cbd7170e17845f0405b970e2f142ee805b16a2075c1b584f90732139c3c08b2b0a610e665de8bc486d72f145da818f001a075c2fb85f5074a0e645eb8ba10a2a13ac269405b978a2e1c1b58b13080e2ed41cf805a880f0c3418981ed05922b2c58981ed178a2e1c235846f17c6109c20388aa86d72f145c3836b084217721b5cb8716e62f140f68305061a0dac18b8bb50e321c4c5ee824b046e0e7c1b089c28e332f145c385dd8bba2f8a389c517073e3322387c4b70b8d170e18683130b5e357a20fc4970ace36ec20f8cd107a6170c2e280db1ce10ef61e483bd078909ae10a826a8d2b1a545a981b7116109de2f986228167003405682768153003405980a8888735c4647443b8e1e10de21b8971087625ba21bc443086e25e2387c835107210c441b40f1801a03c4001470d801238e234ac1b9038a22a2308c1b9037e206a265c2e5196909162da8244898b167423e86b8897b126430844b3865e067a22cc35108b1123605c822888b30b8c65e4453869a1162126c0d7049905ce19881731b550dee5a68a5e805b0cd452f400d805a00341bd83d30936114c0c74379862e1cf214dc3a107763012016c00d0059057e05e83c4801b057c3a88483001a265c2c08e3684170b9c7614173860e360a0afc37902be0f0c4cd8dd3193e06e439b8727065a1cdc0068d770e7211d42a886070e061bcc14d85fc82bf06e4006854b0a7635dc2a881731ba2121c38e815f15c21c0c37984790bfe0ca4196875d1ad6082a0b9c7390e6e1c9c23c832d018b2e34303400d801a03144cb853b0906009c6b940c5899612f42468173018a153a246c7510e3e0fd61ee818e82e70de44cd415f83861c6a052c15f02e50036052837b091a00341ea84970ea21c7c1bd848d001a0f5424b8751014a0de434a83c501760fd2006c4c5099615a425e837901ae00342a7899a891b13142658569014a031424680d71b1e1c62246c37b06f21a541ea83c5092e02f43a883f583861c62052c4c5099615a41bd80a507ea125c241899707aa14ec12380271af603fc399837b06f22d7458d8b5909662ce21fac0a503861d42052c4c5099615a43d180a50e260dec1bc80d70d2a0f541e2849701761d4424683f50b3102961bd83790e1a035c34a83d5078a125c05d80a48e1b1c3456f81b30ea2364c387473d8e6608aa1fac18b021105ce39e8172876b0ed461543f387e60fd2062c379090e03141e2471d83861c72006c4cb097a0de4006854f078d374e0dc81c30e1d1cd619a83688417070c105471f83721cd2229c4530e3d0db6171836c9aef0dec24f8d7688ff11fc2d08d789ba30de424380bb0789313609e81a4853b0a746264dcf842a067a257c487095d36e617480908d7f0c8c35f4d6d865235b47834daf86a20b226d5c2ab03120a926cbc39717410fd61fa8c709b27132c25e89971aaa153a6c7c1b50e691e8e0c7871f9b1e364c3d1871e9b2b0d846754d938756363a38fc37b06f20e7c1db8d24814b1c7c0524d8f898a12f41bd8d8f1b2614bc69d4d9386f6363c1bc8d23875a348a6c7c4c5097a14bc6c74d9186663a526c7c37907420e5c69747a3898a1e8a4cbc483132d00b624b802c9b0f125c2394bc785ca2f1a6c0c33106dd35de2ac83d29ae717cc24c8d7a83e70fdc0f94d718246047c44b4c8f9276223c090882e991b018c74d407d809e01f2320c053004a1902293c4db0a4d01f6012817100f9316619a8eec98af0cb429f84790bfd2eee26f8bba98ab316462a83b7191e06bc62b4c55991a06bc62a4c59873e0e8462c45098dda14224b3c9810a4a259a1c1c03307051b3e28e86ce977b2e1c2f18bd696ff2ef42f18b7e9adf311c5eb46478a0603f42bd8646997711ac6f44abf80ca3afc0468e4703160b322efcab10ba6177c55a8ce51541015e028805681df03bc0288cba8b07160c62f4715957e1c526b4c5f50be6147c15f85c8856b102415a894a9abf0b2c6e84a9d97ae174c5f047339aea11941e2873307850ed61da8a9d07362a62346c5f30c4112c625881c90d19354e5d48397172509a61588361128901562b8805504d1347623283c2997317d42f9851d197128167468a05072932fe65f8b830bbe2de227cc5f70bea0dec27c4cf58bea17cc28f85c699cb17d42f98ce4959717d42f98aca99d30edc5504ce58a3a10642e346478a4e3aa43234cc98bea17cc2e385c908020abc6244cc78b6a2f8a624cc4915b12d5e2fb85f506f62d5a5d5c37b175532fe2f185e1178132e620c85d0876b0ea41da8b8a873b2e841ce8ab899430c1418685f3193b0da43114a9f8bea17cc54f4c3d876e0eb45c74bdf96f20e945bb4b85987a2e142f08bde987b176c61e4c818bb62dd2156c2ad1b0206f40d988e8988f2e1c2ed8be29787311c5e14c7d87420eb45c54bc397862de263ac41b03020582623c5e30bb22e1261ec5d317052f0e2ed8bc298572ea45c9839d15492f2e02e80569777085c0ef4bb180aa08d402b4ba5866a069202bc50300ad2e260978b890f6105e6030803702f12c2602f808895b314346ff4663863a098c29f866295a70ba46c18ac981220d543104a7b8dce29ea542c2dd06e527561a78f0888b3) (q (ReplayFast.packedGroup 6 0x60058d1d0c7215ec3998b1f09b600041068215159a015459f8071153203961dd8077804a191a038cb3f0e662c7c26d830508ca00d40388bb115ce017c08080891c6a06140d44071806a2cfc63e80650116037c0808ae718e60d7c13b85810dc101563998b1f000208545668af9153200d4031808d031630f40c740018e662c7c2bd805515320eec07e80250c02197c330867b0d1e18f41378001039e0f9202ac317060a1ccc0388229163e136c2bd803500ee2e6c05a8b3f023a2e2c032808b01be040402a8ae6816b003401a831308de075c6468063194a31e408c80b480ef003418b83050e6608a401a846f0b0201fc03b851b1b6e32340318ca5015631da03fc5f708d617cc2b4851907aa02f403ec05f1c4501de59f8733163e136c18b830d046609241e78b8b18fa2f2a038c57b00e22a644908c7d187a062c07f80770b02249a03bc065062e0c3403b852103f63c6c047407797361ccc58f8317061a2cfc125823700aa1ee41358ae702022b32038c733163e0eec01289ab0c0216046d98b9b0da613f4293406f806a0232036c57709ba00cc10b89fc80c3002c03085131cfe1d7c68e4061801600662c18530801701b40058bb5003201c40308bd700162ed40368d9709d611ac2f9846f05a22f8c0378b13085a10244bf401980da01845eb800b176a00642888076803301b40058bb508d611bc00c8423085a365c037cebb07462ae200cc00b176a01845eb806d00de2f8c00c830d062616dc4a582d30a2a01de73b8d96803301b40058bb5003201c61cf8bc480333ab400c406f80c22f5c0058bb5003210040378be3080610245e28ead162501be2fa85f30a22171a036c5f300de10040368b5119ea331c4b6406d801a01845eb807117ba143c037840100162ed43998b350bee17d42f9874712d625b472184d317c213542758ba100da199470582af0b7617445f140718016154462f406f8016317c006896500c22f5c0058bb500321ccc59a85f70bea11ac237850f0e8e25ac72184d317c213542758ba100da1aa456c8b511cce35a4216406d8066367c6d983830b460782030c00b176a0e8400c80611ad22d443998b3509b6002c5da8cc90a2e2f742958b7280c3002c5da846b08de2f8c0308ab9075201b4589842d08122592036c00b176a018455c83a90e662cd40128be30a02136c291837703a217cc0368b51153a01c4157806f1c1631245ed86650cd616d42d88db3096a299c29e860080e3002c5da83a90e662cd4012850109b617cc038807d0b7201dc14f8dd703bd01f662485b5144d01de1068523153a0ea43998b35004a140426d837703a216e42d9829f0d521a446d986cd0daa078429e852705022f6c2b5884e80e317cc53385b7144901be2fa8dbe80db002c5da80190be60af41d4896d0b6e251a030cbe3031e002c5da8523073601b45d040158742063a005c00d0bee17d4030801517ae144c27584d300160e2200ac061002a2f8c291818f07762ae4036ce4d153901860c78ba100c20eb45eb4061974201841d78ab880c3144c5d08061178a1ccc59a83050626019474e8e4316060aac65b8be080c301845d083ab001a00545f185d917ae144c2fb85f500da1d1c269406d89d217545f04061802a2f8c73f85d917ad00560c7806117ae33945e2851d00da17dc2fa8065002a2ae427583b3174101b66728bc500da0ee455c406d803201845eb8ce5178a14743998b35060a0c4c73f8e431d362e845f08b0305560fcc63d406199ca2f1402dc3b7031d006600c8b8700b62a7c5f185d707322f8202dcb870be62f5c2f08c470a662f8200cc06100da2ed41ca801917ae2ef462384191789006603081d700da2ed427c852100322e1c3998b3500b62ae4012830d062613a42758be11742331433086a50d562f146da876f059901b6006806103ae17dc2fa806d17ae145403b84d280db2e1c3998b3500b62ae401283a909b601b4589807d0c6e36cc1b581e080db01841638c4680c30abc5c38733166a016c55c8025061a17cc1898b5105960b242108bb51c1619943348db30c7a33140bb8be1178a0dac20e81e118ba136c5eb4019970e1ccc59a805b1572009418685f306260184157806d00e22d44164815b00de2ed470586651b6633145f08c5d06d600645eb407180c21ccc59a805b157200942fb85f500d201c40fb81f515ea2ed400a807717ae0ea4280892d01961a9a03bcb870e662cd402d8305062613a42758b6d17c20e74146893880db0c3418982cb00da0b32030cb8708d611bc030807100da2ed4589807717c610b415a40778bea17cc563406180c22f8c03b8acb176901de5a88b8708d60e2c28680770cd207c46e58b1280ef2d44286806117c62e1c3998b3500b62ae401285f50be618f40bb8bc500ee2f84662865b1ac21ab40f88b1300ce107457a85d1047a145c5ee40778be614ca030cb5100962e1c3998b3500b62ae401282b300fe19946d98cc517c201840378bb501ca397a030cb870e662cd402d8ab9004a2d44025807f0cca36cc6628be10cd218f4589807d02e201dc0728061176903966b1839c80c301ac0728af480b72e1c18b830d06262dcc02d805f00c6018457a824916a22c4c164823503c5016e5c3805b074a1ccc182831307322f841528de712850e662fa8398874b1ccc59a85f505020a345868be08733) (ReplayFast.packedGroup 6 0x11444b1896500af2cbc2024021801600040198019031e148c028804d0076328401082471b12161a010c051061a0c141b48e1f0a46013401d8063061a0c4c0108ebb011a0b342288cf480ab0fa4029c47d10dd01462908313061a1dbc5024033803200042fb805103ae00cc5e18cbf0d9e0152025c781059a07e2019c05300a20064000804b171e015401986b50da62d8473e8bbf079e2bac2bd80eb07c100ce3998b250066367c6e140558bea11ac2f9846f084a2f0a025c01900021ccc02585e31639012e02880530032000400585f70be601545ba8b550096015c2b5857115762e0202bcb7500e2015c2328581078501c62fb85f31576015a025cb55060a0c3423285f30af6015c2ae804a80af2e0427e8c4080ab178c00c40538002006402880530b3632fa029c1d700a62de45ef8b83076213e427a8b7480a7178c5e08c3d001a075c2fb85f509ea134c28f8bc280a3006402a80530032000439980550be6002c182830d06262f0c65f805700a23272036cd8b0c09015e66582a31c6501462b5873300a2178c5508b61164a2d1426d807680a32f0c3998b79163a2d5454a8b3b16ea136c02b850300a2128c036823317021ac45bf4055800200640c7805502f20c34182836900e202541b085e316c101c63998313060a0a8c038893680ab0c34182836906260b240458055012b0edc5bc405580aa0ac41db8b0a811711ac2328945038a12a44a640718b520222025c3691b7a189a00fcab5152a0c34189809515190066025800100161ccc18b85f5060a119405a8019161a32842c2822b00e2007c04580891d320f0a045c733062e0c141158939123a0ebc1d1808b042e2c7c73f8b2281172e5c73f8bac80e3022c5488939075e0e8c5ac8e7f16b9007e3998a95151201c400f8ab080330c141898b6d11e22d5c00c40b580963b4c0058001061a0c141b482770b0a3472045c73316aa2c6c1468b6a81131ccc0448b1d16660a3c57b408996020a341488afa810f1454547404b8002012c5c98087031d012e3998b7d060a0c4c04484b9009502263998b29051a0a2c5e88ccb15fd021e043837f0099021e043873316522df45b28305061a0c4c05a808b051a0a2c5e88aff02f2332c5878b9301120da45a482c904d102d6032873316fa2d94182830d06260a94151803702f2332c0468b0f1726360c0448b49156e09a2045c5f5061a17cc189804b172602240458b4916fa0c341898bd5012b0b2c49a4089861a0c4c1ca83ab1772106c50240878e662ca45be830506262a9404a82a517a20a3449c808900972d943998b290096247410b8215010d02565528b7d16ca039407e80b50f5603bc5a480950b862f52077c74708d613e416284ef1e2a2f242bc896881cb2df45b28305061a03941b48c7e81cb01fc1da40b5875e01fc5c940958bea0c342f983130117108428e82c90b9102261d78b92810f2b541e08bc880c3184442188b08043018c18b830d0e2900060c7806100022d94000806100420edc5b0407b87760eb454c402180420eb46728b5916de01ec03fc5f51d6901ee2e98b6a80a70eec674404d98fa354a010cb6507422d72000c001004200ec6c4818f004211ac6e6800b00c20004010804d0076119463c808d0116062c1e4810118a9013601d85f5060a11ac23285f308de31e4046818b0952014c02686e11c82109c36e8a5f1c3d01561db8b4480a711ac23781fd084e0e52026c317061a0f3c1258c3f00990086000804b00c2002c399802100aa01ec03f8ccf16522a2459180fd00a501fe03f8deb124101fe5e48aa5175203f426f83a30c8101ee02585f709e2153c2c08c5e80ab012c39985f700aa13c41e0854f0ad6160403d8a8916462b0404a8b3080f7085456a8a7d15a203f42e740558e6601c407e8055165a2f2403d8bac80ab01c407e8733042e15e45948b2300a7014c61c4021800201840058733004201540388af91652085c5e440718e662a2410b8aa880ab015402580210af601c41e78587124d01c602a804b004201c403f8a81062e0c3412480f7151901fe00686e10bee17d46fd84f50bbd01c62bd83bb01fa26ac3df8e6f0b0d0156010873316522f24552857909be03f401281df0cbe19ec347826f06be0f8c2508e1e809b11941e44021809617dc2fa84f10782153c2b585810e62013418b830d049600843998a8d162e2d3c6178ac480431ccc281805500e22a245988ac1077608dc01080ee80e3136c10a80e514f90156490891b077608dc556404d8e662ca45528ad5179a2d2407e82150a0d012e3998317060a08a41e083788003003403087330bea34740008b291726139402a820d00e22a941d780fd0cce1904025804d009e01445d48aef161e2d241e782bd03ae14846d68bcd0a86035c2b9880080e30c5c18287330452083459484e5006602d45a481df0cb619846b086a500fe2ea4038818b030a2ee457f83ab0ddd01fe1cb816e80e300d4032808902022bbc0c786d70756142c5dc8ce517a9015603080011726347400584650be6063c1d783ab154a2ee40c5805500e21b840438101078901c62c08b6680ab0c5c186868b049e27942c0805508ca0f1202ac055062e11ac186831308de00d4038807f1c520924290839503fa36747328abf084d01fe0068035062611bc08080970d8e0222038c5f300fe2d9a02ac0651975))))) (q (q (q (ReplayFast.packedGroup 6 0xb5c779435b959e0f0a1a4c0111ce107c633781f0868b29142db8a168347068c07f87ae85bf252c2db897e85870b0c2ca8ae88347068c4be4279897638fa0d1c1a3036a1eba0f1c2731641068e16f827903c61ebc0d18345069224240ae861f199a0b9c11a81311a1d0d261ef88f2868b06544368ee90236120c24b8e1d085e000423983e712de014c49e41a385be078c3d78ea7034621ac30f88f307be24220d1c2791dd204ac6cc886d092e21741138001082e068a0f1c35b0f5e0d2413c82df068a0dbc522849316d206542418a45092e21ac31181e30002157457986f108e6384c06d80511ab214141ca812b022e045477281a90c8a285a1b7c7af0382107c1a4434586b60b7c13c87af068a0d2452289c70f5e124c0658b691aaa2684101836b8036125c2a8822706190d161a282df0f5e07441a44345868a0d6e0e087ae868b1ebc1a28349836a239a1a2c27905be1ebc6aa81c110da271c52189f31342167c10180f515c90cfe19d8bb685bf0b7c4bc433d8182366a18bc61b08d104c6501890c817f04c405f8ba4818f031c1864119823200620bbc17719a109e613c88368627030c028430d8d92362434142f780020f32179c551044d078e0f189a1065a3be451b427983761eba03dc27900f50b7e0e187ae858f111c2ce8c911ded09262cf8248857314fc15c42c58b5e23da15ecef91b16383215dc3590b8a0ac624f82b0818302c40608018856b121c3a442b386aa186c6d242b18c26185c2ac8628854b053c0a980a885470194720429f823612ba147c5250bc90a362178e1c851301047254277888a063a129c2530d861c144ea426f87fa117c1ff426b893e296a129c45f08ba16d420541d980d639ca0eac4791dfa38320e8c4851d2d05e618382528027004c0bc407f802601fa045c0130115036600980d88153004c05440b3802602ca0b8c01316ad0036009800c82df004c391411d80262eaa038c01300e1018e009806280a3004c028402180260082019c01300650076009801c8033004c00c401b869a3572009c4c7097e076426881d502e2004c3a2816f037a07041a084850e421c4443681db0e82006c39d82dd0eaa169c08e81f70ea63a5c17a87570e9a171c4ea83730b6a1c0c66b86f3042e3712009c01303a21c440da8d550e490746009833303a105c63a7826b02e2070c009826f01721c42137c1d903aa3a2400941ab867206aa135c745038a1d3a134c0bb1505093e77a89d484930b7435f4179806e05e400c8113084d08f623c859f0dce1aba11ac2e70b9508ce02383c68343068429c408d8e660232112c12508fd07ce01881f281fb0d6c07e4223892626a210ac7331635084610d821083fb0bdc56d41fb868a0aea006c339001907e61928b9e83ef098c34e41f185e62d020f1c2050aad078605e8a5483bf0d6c18c41db867612320ebc3551c1d07460ec81d5039f02f411441cd84e62cf20bbce4107a905d61be847282df1c940db874482bb1264396409b88fa167421a8a7a80370c7418f875a802705bc1aa875709a205bc1aa8351098e17240bb817506a60cf40eb80130036026c174815d039a124c39f87210b6e05146418235046e18220e6c7210b6e0514642409b83aa05bc17e809b02e905de0b783510e8505d60b783510e8605bc1aa875702ee05bc1a9873f0e761d04249832d02e905de0b783550eae05bc1a9873f02ee1d940b78351067a1d0c2f8827317461cea0bbc16f06a20cf43b58703144505d6101834882df00040b7417182e21c920b7c16f02ea05dc198811d097e13440ea85a70e76343410b8cd882ef0dbc0bac16f03b2076c0ba8319032a1c943aa873b037214fc3a7861f0ea505d61b383350e4a1d5439d853f0ea633340b8c1b90e9d05be0138d7f06620cd418d816f06ce05c416a8175168e1c943aa8743090209cc2cf83750dee1a04397874a82e30cc43a0416f82de024426684bf03ae076426887410eaa169c2cf8cdb19ce346c2a785810496347c11b873e82df024426684c7097e075c26881db0e4a1d043aa873b071e1bec318817105be0b5c2a787210e86186c0b78e8b059505c63aa84810e8212fc26881d50b3e169c6838cd50516373a0b7c1d703b636ba08ec7410b3e1d5207ec55b0c2d03de0a582d70b720d1c6b340ef84ea0b9415340eb863a2a12072c255067d03662e085bd003902d61448b98815f126430e83550c2502562cf82dd14f5023611182250631022e29a85190039022624184ac80ff053c0a980b280f7173422585c6801b00344164077801a19e2038c00d0ac1018e006855480a3003406c4033801a02ba010c00d0a81007e00683a6803b00342694019801a0072005c6210ced000600080190066002c0c78733060a0c34189802100a210843b782cb096e31d403d8ddb054601fc04483bb003d0146010830d06260b2465c805100fe018c1d68b9c80c70eb403f8c8080a300841868313059232e45c2404d929a070c3d34021862637ac291804d1c9a17d418685f31d760b245c2844f0b91002e0c7800b0002006401980210a460144026803b00c60c34189808d00c6060402540218002006401980511bd5002e0008019006601440108deb000200cc01080510032000439985f312da25ac0058033194215ac182830d06d2387c4aa807110660b8458e8b77152a07342e740718686) (q (ReplayFast.packedGroup 6 0xfd60dc88d28767168416b846a86f70aec3124373838220221b6c5af06b20ac2097c12f053a1bb2169c5a31e0e37941ff429d96d2137a130c35905a504fe09f81971d6d08f6173837a844b10e411242398b6a16e4470422585ae08f20dfc273037d0826486891911c2168c16b85b902a901562188054837f0b5c1124049809211dc1048239035606fc0e1877e84730124104847708f606fc4114209809211d46b588b483b716dc2f54049809213720aac6e70325012602481c302aa133c78c83311d2a0fd41b9415589ca01260aa804909ad072604e84e301a607160598f0b0031055602481c5037223bc250869511da0cb43128155053a0984127415589421a540e281b911da0cb415681550e061bcc2ff8c570a762cac47541559932275430288d702aa239a024c049037e070c25084d509fa072478c878713fe1dcc3bf83b30ef107261a982e304120db2024c3310942012427e81c91dda355c1da862080930cc425082e90a16131c0488d8314be0c1c28681b903b60a741a580490aca08e408d88e1098a237a263c4a10a160a740ed83310372188475784c70a1b06e444b44c78a1a0d2c11c84c7165e238211cc2391141143645b8239114d142e1748209012108e60a582388a0f06e445044c791be315c4a7442985ca131a104cc4b0c4905a674684291cc9033e0f98da302d1027610480cf015a0272214c51f0851140e2da89528a032db43b144fd853a13f46ab81bf037213f40e185011e322062280c40102c212843508dc70ef21e1c2dc84550efe32542ce87611b42324a27ec4a1099619f226dc4bb096e1742268c5f3093e11ca245c4c901310a7626e84db09a213f414e81a309b2140a14ecd571b220cc40e185010f5e02e40df887d034a21fc42b8871053a14ec24544fd89fa1354281c1b9113113f61988e951aae13f2280c1bf0372209227ec1bf09fa210443e8857076621c2268c4db09ba06fc0dc81c30f5e140426888988a033c6441244fd837e21fa27cc57d143e1792270c1b9113d136e26e84e109f2070c0dc80dd09fa36e4271804901aa034426d44fd988a1d9c1ba879f0f1a1e74196879909fa0af43c944fd86620d440ab8eaf178e1164549804889f3139417484f589421662272c3551b05138e0848107010602ca270c4dd0e56274a212c0850849137e2438269017636a226ec4a109ae142226dc0850031135e0d5867d188a138a116c0bd045912ae24d84aa89a71c143618820899b186c5a344c784ea0ce40998805054a11a20edc1db1266133426381b909a6136444644d383720ba419884d3158636c426a88bf114623141d988b889ab360c18382e906622bf2269c1b909a20fd446144d185d212846dc862106aa1cd2263cc45098d13360e281b9038622ec0d587ca898f06e40e1878e83b7131c0df81db037220720edcf1903b5131e0e284c6899706ac15644c7837e212213fc59704fd0d162da8344896b16e43f6438d8236131216cc2d90969078605e854b071a078225fc25d113912d62dc809a847316ec31a86c5047108ce05e854b04660782108c32506960842206c59f0bd21b8c37286c10de61032235c0f70d122e5208cc085030a0462142c621044109e613c83f08507053c5af40b5865217bc37980b48423080c29f85ef050a0a0c108846a877b121c1de42858bde2364142821f8dbe087a256c2ff0c890596004800502c912a65078d20822304446fe404b80960b2220bc417130110b624d81510859128e2ae824c893b06dc4674445888a28ca246c139016511fe12a892e88f324fc139894c88df03241b8446b84b220fa234c56503190c9e06a80b2844b0894319832682ab16bc0aa446586be142222ec49f01ae117222fc2dd127d0ef605d83bc88bb159c1ec437190420dc42af444f8b6a3bcc54d444781aa0062193c32716b5110e5d786510449109e35e8225147110960418018884706dc488441f85ba135a20ec12d026a006220bc25d125d081e1038ec8880f123c2da8f130d963be2202c34f0989100e2cf8329049d05060a0878487fb1e241fdc1b51055031619780c487e7356c2af437787d20dda02bc34300ad0f9630c8e970c9e15646d38b711c36162c06a8db487c3105c1f8428f93aa16d421e87050c5a0a3a1ebc1b710550f462a980c4877707043c4425f90d20c7416e825f0e1508f62dc823c86db0cc41b643b98e1a3892071c0e30fa10ede17187fe848315445b8406f81ae15740848107048201ba1dac0d70aba22f21d4c0d70aba0ea21d9c32d0579076e0df81c30ee9010e19a80b903b6010c5d243b18406096437543a5865e0e921cec819106a0494417416980623a3a071c16901be038a045c417011507ce27081f2842317bc108432182ce110a130c59d11c9039618f80e484bf1a6c26b416982d2272c132898a82d3097c12b89a482c70f444e740e384ce038c1308990811738ac045404f86420e740b1402f809e05a401743ab902621a440b43a98b1616241eb84e7072214ba1d3c49d14c90e9619488d0873b0ca419388ec80c7018c1c883d28273065c56e411f82721e643bf811f0fb5077e2f9820503bd0e66336877a85c30b842b1438b867606a21c1ca3d13f216744f843798a9a151400e43778b3a0fea0aac157099505460aa815086eb35545ec415182a200621b9c1bf0f090dbe2d08e0d0b6e) (ReplayFast.packedGroup 6 0x20243fd843d0a4a17b431687cd0d320892029c2dd06be0f9c6b6811b0716038a00dc0490016070400f835f100e0b741d9809b06da1faa005c05300362174005407d8b6a12d2029c0490016006c6aa8053092201f44e2899f0196095c1018f1d16d20dac51f407d850201241c1800b00363554029832908fa074403e824f02c501f6024800b003611f40e8807d0806273a03ec00b003601240298281070616a406580fa80a71fc423e840303a21fe200dc00b0036007c14080490b52283c19483350802039c01680f300a63a542e5814300f903ce00f89d711f228a2029c47d01e6007c02983711381014e30a831b00a60ef2079c01f0196185420189e081cf185405a407d81ce03cc07c8c5b186a01f46134143803e28aa05ac01f100e204423e824e80a70d2c19485ef029609cc2dd855f0ed2194c32b86550c5619d4343823b03f5006e00f80490652167c00d8a49049e11f451c401b803e012400d8a39003e1fcc2cf89c91346095c10184870696032c248847d086a0dc450c835900a6194c33981b1047e050c0f683e1090e06a417f84ad059216bc16a815480a710d423e83e90406167c19485ef0cde1aec05a8ba31af20fe429d828706fe0f2c10e401b803e01240058a3906760f8450381a48017006c0058049051a3ba43be811b07ea35540248ee902361df415c834f00a626347848d8b03f1014e1f4805287eb278c20289d885730f9c4ed428d9256006e15c800b07ea1df46cc80cb092201246aa83a507fe29c44d782570406006c2a88497044d014e146805287ff0f8477443f58572032c14083830b52355407180fb989e03d407d8c3100fa2ffa1f0c11b07cd0ae6005804905721f2c774877d0f9a046c20287d28573002c02483e11b323ba43be809f023612446aa832907ce202440682b90f810f8600580490fe211f43fa84850d5e0f9c37c811b0ce2328c0d4809f0676038c3de82030dd1002e0f8801f0cee0f8400543e787d210d402943e18c521a341aa8d55066a0a042008195005a121c6cd84d10e92045c095831909160fc21dec01f129901263da81c100910eae0e0880e844707040f84049877a012442e830083fb007c49741f1803e1ec2024c933077a01246cd809f1aaa07c40658049069a0ef46aa85f113aa1c0c38287070e121a1c33a865901ee088c0a183a5129e26d41a882e704ae07f45d141f1891e180c140880b10261f141d5832504b21c0c6f9843508a607c422743dd803e25c21dec049091e2da46aa8377134e273410187f704ae032c1b543a587be063a1bbc01f148d01261bb8989009200b41b74377803e291c3fb8a4f1e3a292c1ef8a3486eb0f84113436f803e1df44ef8a6d145a0d1606583708443007c110431b803e2612180c01f13050b4e00f895a8093007c40b877d101d007e00f84cf003e012478c89d28093007c0ff867c803f007c1ba80488527035c24d81ad091a041a051c0d71cea06b4051426784ce098c3e342398f6e099c4c3412780a23a942b38126843f099c13187c083ff0ef425741dd8c5233e20bccd7d17221bc2093c12702f1075628a82ce826308e409841cf801e2a9a0d3c5ad1d8e069a0dcc2ff03fd04be2da85b9143902fe25180d70aba264a00fc1b900920784024812f0666007c024812f029202fc4a78333122a17bc0ea83551b0623441d282730b3e215437886f70d020a4c1a381dd0c9608040e741d5922a128431089170122075417488d0817f04bc0248333043e007e00f80b9034a02fc081812b058702ac22342bd88fa0b4a122c435048909fe301834484b7133c500423d88fa0dda0b1c25b02c5049e67a8126844b0c7420f420988923702103c4d90851070e19a8e08835b035425541498666297a08bc11704fd02ae055820680273a740094127861e0b0a058cc990b6e295a024c0b1025e012478c81b9111502c602481c30f4101561048e088093070c0a487ad0386063c0a48441025e08940248301035a37cc30a856b066a06540008477090e2da46cd80b10352046c09580c100aa049c3d787b510aa0b4c02986f7075a0f9c31685e50b5e08f202ac81700a601541f38e210f5d08f61c9842c835b11dc3f08df3065a064c3788d590c2a2da46cd80b10fc606b415e86050f5e1f542d7815106a208f2180c14907ba1eca112c14917b106b64ea87e2829306b40a44209860208220a4c149025e18540978f19044905260978f19025e05241b782e702ae0d4452f82ff059a16bc18d84e110aa1bc46ac86050a0d0c6e097836f06a205240ab82e714be0c6c17f82cd0b5e01241fa81b900db232c46a806d1df10dbe1ff836f037222440ea88a086df06e41b743ff80920fd419681b91196235415e88c6844b06e4112436f9232240c1b788de844b227410fc3dd1129082606b8eea829304bc78c81b9009204bc10f83ff116a052448188fd044a100c46d84cd1209052644c8049025e087c1ff856b116a037c1048b470c362284093c3e9091216841a789d50b6a1ae43818705024e1aec36183f911f6102c0a4886684130ecc45a88df0806185410443ff916a06e446988cb119a0cb477c859d049e1bc446a86c10c3620845a388c6843f06e444b8899025e01241ff83b311220b9c27a845d113a1684192889f111a17bc42a80550a7e0d2c10186fd0d260a1c12c821e87ff06e446883dd1191))) (q (ReplayFast.packedGroup 6 0x6dc447406d82be02fc0db806d1e3a2452036c06d113a0b740ae86190c9e3a5c21784750d5e025437e85af0b721a6c2d580e5117102fe0af81a700da06dc0d48919092203ac1228255017e22fa0d3c1b702be01b40d381a98352245a0d3c31f0682069c0d880bf118906c616e82551ada24120d3c4910682167c16e85b5049e3c9c23a89d080db01b40db8f1d11a101b60d881b7063e23542da806c82bf07b40e6815f034e07ec0db890d115e0d04105825d1e0a2302105c2dd1ada23f20f6c1b703da227a0fcc01f113507b60db815f039a063c2cf82dd087a14942f686e50de63c1c44b41cd803e073421181cd034e06dc48a83e5123107360af81a7036e007c0e6890f046622c20e6c1cd116e3c7445941cd85ba0d040e68f0507ca240446184bf1ad907360f0891682bf057c0d8c1b711a5057e0e6801f093a06dc45283231196167423e8ef90dee1af41f4843507f20dfc241815e834f069c0d881ed03f207ee0db890a83f307b40db86030ad6188c0fc86f11ab2007c483825f1182181c71b80d7048107e678388fc83db0b7418e83430b6a123c0758f09048a1c0c38286f30c5a07b40db890283db167c2fd85770bcd069e0d381b1839a180c2da81b711a60c8c03641a7834e08cc0d841df836e22620d8c1b10353123c12281a8839b06dc46641b1836e24220d4c1b71201069e24981a9036e069a0d4c1b71159069e12288ae834b007c4cc89ad1361058e093813282ab007c2228a388267007c2d484a8824f007c22f895a81f703ec4ba859f127503ee2ce85a1128503e600f828481d303a462740f3984214a469f40a197121214026c00b05ea068a019c01f0eed002e622800b009a00cc1a98ee91c3a062439a40338142070401987a4814324dc019c03300160134774811b0efa028407983290b3e0f9c4a4827305ae0bec07b40f381e62754382868701ee2542079ca31076629ca050cee90256046c3be820b05ce02842f783290b3e0f9c4bb89d5069e1c0c33f86f31b8a0cf455e8271052e18ac1098922814326244ba89d50e0a18b438186bb069e16d42d084350d7209bc2f28253073625aa019c0a1006612440798245024d03ce005804d02ba07043db40a192be0284201847d12ad0286019804d001605744b0403381e6028401982dd01f20ecc0e6813281f312440e087ed048a1fa2079c033014203cc16b83b3039a28fa079ca1d142a253c2d0828f1425028601980f901e60704050837300ae2052050c03301f2167c07981c106820b7405086630f5a015c3e340f3806603e41c180f31476293423e840281e703cc4b040f981f200cc24880fb06e609140e088148297168421a8d490312348207dc0f9014200cc07d821f01d604ce0e0880c81f703e4050834109220b7418e80330b4210d4122826706c61a6431685ed0a4a25b2050c03300160d5c0268485032a0cec10281a90236049c2d080fb04e20c6431180a0824f07043d640fb8682124416e831d0b42091414a867f0d2e08e41b140f99496255c01985a1149e03ce147818e806703e44ae80fb0b3e03cc0268485001616a4019891f04ca07e437b862d12ae069c1f38435195e0a2c2f6852512a903ee4af80f9838203ce07987a90f6a1e841a081f70f6503ce026800b006710040ca833b00660cfc0ef8011024d013600f893f01e6007c4b883b3009903ce0168b888197007c492401b83820b4a005c00b003621b406580f31dd21df44dc811b137a0d3c26289ba81e7002c00d886d019626dc0e087c88197006c436800b01e63ba43be811b01f204cc774811b0efa21b401680fb069a3c24262870913ce1964065855e82671f8c3ed834b098903e6005801b01e603e4016886d13d60d1450540fb941a0d144f640f38036002c07980fb02660704242886d13f60d2c78487030de6052c4ca8ad713e1052e19d81a9071a27c2099c01b10da002c3eb87e300ae1f6a07dc01b001603e40e0886d13f103e600d886d00161f82079c0f3038203cc00d886d00163c744fb83df13dd03ce00d849910da002c3f087d71aaa1eec78e8b690fbe1f6429f8525061a095404f88030cde1b6c179857c80a710d46f2823c80932acc2fe401b803e006c3e7801f13ae07044e4802d138203a41b8401b803e01241a5801b00a629bc4038a291e12032c1f9405380360124029801f01960dc44a64053803e1fac40884d31931006e016800b01e6006c19c813304ea0b94077859b0016006c09983390092163c07c832300a503e600f862514921fcc2da87291a1d03ce016801f07560dda024c01f009225c2071c01f1471006e00f801b13e902d600f8a088093002c05a80f901e6038c272804881e7007c05a80f300920dbc40740f9803e1f741a289e881e7007c1d540b5816a002c07c802d01e503e60ca801b067204cc13a844b05ca13dc264809981322012079c01f188a27d205ac01f001602d43d883450099039e00f893e81c7070400f82d90fd502d600f8359127e0cec099827505ca03bc2c782cb058224a465e4049803e1fcc1a28a188037007c0e087dc8017002c0e080b5090a0124005801b06820b7424880e3048a2754385869b1aaa1f3407287c081c70b741af880d07ce35b408d838b154502d600d804900160ca42cf8053838202d200dc01b0382002a00dc01b03a2002c00d848500920d042cf82dd00a6) (q (ReplayFast.packedGroup 6 0x16a409d8363003e31aa10ec25118020e8c688421785c20e6205fc0bf071104f60008e1d08ae029624a8351066a0e147748487032a07a409c87e7027a0cf417185be80ef02941e4807719a1084e0de87a88363099415c8125043d007e00f824504de049417d401f803e06c4109420b9aea12e20f2c57b1a9907860de82d2839b1bcc0e641df83be004c0f841df9aaa04d2069c331076d02d6191832d047901be25d870e80ab015403780d7092e39d470e8ebf07a901560ef830101a6355c109806f0b5e015413286050e061bcc77b80b483bf015418d830101a601bc2d786050e061bcc783820b00de16bc30287030de635f418040d381a601bc1a98735057e128a069c0551aae03e202ac05506a636945a3825a80ab01bc3058055057e093202ac06f0c160152037c0d300de0c02081ccfb0ada33f2037c10300de034c173819b04b5034e08182e7014501be08182e700de028e06b80a30e0239d41518cd0807307942d68039021501be0378c5903f101be037856b1d4a1882037c1fb02060b9c06980d900de08e2069cf1902060d9c74a82e705aa355c1228213043e034c0378296820701540ef81e106ae1cd470482ff06060c1416582cd048e027410b825b00fe0a0c2128102842f041c059811503d3120c6c341e186ae29720efc2430461075e31283630a91018e2a38063004107361b18d648363048405a41338c4a04ca0a8c18f02a20eb414d41a98726115a0d3c2df0b72140a0b1c4150f35057602b8a6882a305441d783971821054660383a31a490536228809a829706d444e409b91d6242402bc09b00ae06dc0de882880af059c0db80568137066c0de805780ae221414e891480af22740a581ab0fde250416e834112e635b402b809b0b5e249c12a89871d4a24c20a5c1b1049e31141af862912820b740d485a9029612ba09ec3ed027904be097823d04ba0d0a097c25904c6073208ccd090aea340a078c2590195038613f812f1489034e24785b5087e1032053c1bb0475022e24b870101160f62052c48306b61b2203bc00f1c821c02034c33d00d6384a015c4b715c5000e0cb802b01a602cc001402b832e00ac189822e808f0c841ce402b81e200ac1818195001e011c0a680e1004e1ecc3d0853f0f69011e0ca84b080570464173831506a600ac125859300d23a34528851500060104052818e80570c0c013853b005604641748315079e063c03b853106da02945b1804704562c9c10b80ca80ef046401582e705d211b418b819500ed00ae18a8353031e00ac05383cf0495029e06d811906060534298818f014a065c0cc80190082000a052c0a703160292015c1190606053429882e7032e06640348e8d0032000c020802a829b187c776411986063822078c0f1023104d60da81f882330c5418180270a7608ac2334105992217e206cc1470475031616980cb04c607ea05fc4eb09e21632011c0230c760532055c629069a04ca04ac5790ae615ec6a5408d800204e203bc1f90602039c1de8b15063501261bd8162802702ac05e804903c202540418085084a01dc25d84c3099209f4296808d017e054414c801301b236841b683630c42354205fc0ab012a109403b83ef0bea02f411781e100920234239808304fa031426484c3053a39c470d80bf0666075c1b4408d89760214230810480ef01dc04a8085017a12dc046810587120f12046c095010a012425b81e9010602f414e80ab08c6023405f833304520c3c1848369018b05fc08c408d872210b428b8aaa80ef0de41164049817a042c05580bd020e035406b8105066e08bc14e8085084a0784116807701ba14ec1468d89078a30ec23184750aa21b443c18181029e31e453f82a7011a166c09a835503be0124161828f018a0e8469140c5834e0874062815c851f34ec52c8d2e826b0d74169860f02690a3605580bd020e035421280dd1ce2130c082808500ee0cdc76d83c508c61e0c63c84f680930b6410582f300920ae20efc297050e0a340ef828f065e0f42161c433034e08740ae832900930cbc024413586e6338a082c0ab026a04b421282c3020908b605e83c71aea08b21c6c0bd0a960f1a00fc01f166d0e2e00f847886e7007c20b436f803e11fa1b6c01f12cd0dae00f876c86c7007c507434f803e2e9a1a6c01f16950d2e00f8790868b007c3e14343803e263a19fc01f13d10ca600f8a20863f007c50c431d803e28ba17dc01f10e50bce00f8a2885b3007c53642b9803e29ba14bc01f120d0a5600f8a40851f007c53a428d803e29da143c01f14f10a1600f885e84e3007c4cc426f803e2142133c01f13e9099600f8a1084bf007c43c4257803e2162129c01f1105093e00f8880848b007c4134241803e267211fc01f136108f600f89a28477007c41c4239803e25e2112c01f11d1087e00f8912843b007c47a4213803e233a105c01f11fd07ee00f898083db007c1f141df803e27720e6c01f139106c600f890e8353007c53541a7803e29820afc01f1365057600f8a6281d700140088c4c803b17d42fb801c81cb019473840bf803e01b44748a41003e27d45238d7d084e1bda04ac0bd021501b60ef8465036e057c0368095017e0d040fb889e817f06dc24c8263119610d446488d30a4a14fc2ce8ad705b21bdc37c88c70c5a18bc1ac84f8812b057c0368095036e098c07588a0812b) (ReplayFast.packedGroup 6 0xdfc13380e3057a0dda00bcb89000207d41498016818b048c0ab819119f20b941738b890026075c0198155018a0ea409e412382ae048c0c8412782fe049c099401d8106015400e8a5e82470b9c5c48629001a189208ec41902a103f629782d103a902d66ab8b8881330104085407b82ae3892029c5a906c609f200ec2ff0095003630a850903c618540f38123001a0ac41ac81ab093e03f409e8345003a0c1c4028d6b045a2c1c054846302f61e0a00ec45508760bc4670400d835611942ac811d0b0e39ac00e849f155e079c091861503c6065419c807b061e140400684c1076a0264178400d8602079c09181ab0c2a02d40f18207001a115421d8053027a33dc2ce824a823b079c09181ab0ab2127c0f1853b004e119419c811d0896003429b86ff07b10476260876107a6121c08e401d8356127c0f1830b06b2183426087611516144400e848708c906ae30a81e3052a038c0f38301016a1564091820f04be0a141a581ab063e0d64162826a83570abc0d5425f840e35ac18f846f16e1048e107829d03ce0c0410782b3016a078c1b185a908aa10ec02981bd01c60a5413381470246324c1dc8c6a80a7097c17d829f00a5007e1b184550876007a107c6150a1105ee0bd84ae8357078c1b58161055a115421d8c8703560bb20ffcd1906c233c20f3c61503ce14220f1c30103fe07e40f1828d03c607fc0d581f883ff07fc0cd850883ff078c1aa81fe83c7185454382eb069a083c0fc81b703c5083e1a682d30646039c1a083bd07ba09cc2d4836319ce35542f78f070de21bdc3258681041e032a146c1f105073114053427f84fe18e452c8d3c84ff34c400a8d2684fb30a469c86431a890096012865d1775098e1318a590a523022131cd270dea304a12ec25d1e32256212ec1bd0f2e20da12dcbe9002a2f9a12ac95712b2224c221893684a3120c12886c9061a00ac0028e711c25094e4ac822f00a6255a127c24f14b214a4607424f98321bd4696424986ae0e543fe8e2e848b05f41528ca2847b1bd460e413f95da0aa4160852e825701ac068841d003204ac09f421f843e34a42948c0a843f1bd4122405780ae25ea0fac483090e355c284400d86ae035c251855d137e07d45b8800c802f08b410f801701a2138a10fc41d043e053c03f84250215087e172827508d20bf4025401f8b52007c09d8c6a83ff186c6c040c7802e002406341e580d608f20cfc23b09061b6401e824e828307ec0a080891d4e218471881b70f6607fc4144141833e1ecc718819f03f600f40a0419f90ea07940fd819f1282355c42d8885007a20a40fbcb7b1ded067e0fd81e5007a20a443a812503f60794442803d105235f437d863109020cbc241819f013e09da0f2c60303f62184241862300ae3c4443d40a38af20792044c08910c6094c051884703ee1fbc1eb41f78146211c044825a8147222404488630682028c44381b7105607043c481ab03ee214a051c08910c60eec444887708fa022443183410146213412a824910a606dc0d5882a8147087c1294089814621341318253092e00f441580891112187c240888704a6120c43b859d04ee027c05e825c84ef0f14137c4ff1bc6042a051c25304de028c3c4426f84a600f41fd426384a600f41fe425d8762211a12dcd550e2d090e1238956805b00b409a400b8016068a0e5c3c10485052e578814a8227072c0894259981a296460b424594b23052114cebf0451072e0e5889c842b0854655824514a62fca122c215195609641228ca884b30854655863f00b6329c2158cac84530e541674215842a32b41148af917e508a610a8cad0c7200546538ca91c9a3afc65785d3196108561148bf3042a32a452c8ed3194d08a610a85291951074e6b081d2842b096458c8229042a019411e84a7196508a6114825997e61bd473f8ca68453144c22d8e43031608a465741218242014a128cb670791093e41a8837107a20ec766881880d301a411d424d8a321642029c0531df1092e0de80e2848f16744af422388a201b20d2caf10f650676631819d1865064e0c9878b0382224a0c9c1b51bb9026e578809b036e2bc44ae417f82fe062c70e417f81ee0b9c0bf8b88830b01bc168417f81ee0b9c172818b030a0b4c0bf84af00d905fe1bd8cf907ba09dc0eb416983be069207bc17f01ee0b4c1758223010605a46b588050152118c3c141698a1203de07b81f1026a061415a40f781ee3c640fc40f78602120417480e70b3e17bc04181df01960c941c583bd02fe062c0c986f10d0a0d1c07b8b110c9608e418d8201040605a41aa8ecf03f9063e226818e848b0e7c0c740eb867603aa031c49b00c501b61af806c842309f4471411182fa04420b7c2590421007600e816e844b186425e41e384ce0c7c07181e3044904f61b780ca822706d4475410380ce0f6a03ac20506660d4c18c406980ea063a01ec1030ad638746aa8d991dd200f4242877d032a00040f4811308ae0cf43f3806901b62d9c71583890785040e09e81031aaa2174422888519321c0c3798ad710e904f63be883c8207040c6cc80bb027a0e943bc410390ba04f442d4095812a040c2b785751a09090e0a883cf0b1508f62898231882a39c2117c9571126049449b421d843a063a0aec15d147508b60418e068453061c154836280fb01f43d7421f892e3c52104c20908b6)))) (q (q (ReplayFast.packedGroup 6 0x1054720405b913a25cc221897a8087016c021815704c5016e021805b1826005460e405b95f214a469e404380b6010c31c823c80b7010c0af80b900b618fc60d80691849057e37a8aa8817302e471e838103ca016c5f881af17c9016e37a80438702016c0af816900360204020816f1cc6010a0b7c08100be10540aa416997922e5c275817082bf016c6048c1d02af13ac743801a80b72be4604815700b6306a0abc157081e2aa41c080f082af2aa41c08155803603c40208389097612dc1a483f0829b053400a863918c105366338a5918c5052e00a8c68828b005457c8c168287096437a85291a5504f66a180151a9d04de412814511b904d6676801519d504ce5f5863917dd04be64481af18a104b60358230824f365468841258b0a3632091ced903b2042208dc19301f204660a581a4804702ac08c80231c41046602f819908e5036602f80d8801b0914006410784ba003207fc2230019031e063800c81f3333400640a5814a003203bc07700190206040800c81ef089400640f59d4e0032078c1e90019022e045800c81db053400640eb861a0032074c1d10019039e709800c81c71c0400640af815e003206ec86b0019036617a800c81af1b6400640d19e3a0032065ccd100190316651800c817336f400640b58d060032055c495001902a6252800c814f114400640a3892e003204ec6190019026624c800c811b187c006407b8c3a0032034c4a700190186242800c80bf120c006404d81460462021ca531a8d00f60268065007900b6006802d0085013600680390d0600f4080804c80a7003400084970906035c1498176809b39046684043801a120c1378682807b003424183c502021c0201cc00d09063b6c380810104ed00de70e800c803f007c37a86391845007e69a8af91819003e0068483092e094403b800f16ce00ac09b401b8d920032009cc8b1a6a1024692400d802600f4026800d01f1004e01c805306b2013400f801302ce006c0f880b900be015439a8ba5008603ac150830f00c217141d38def04c201ec01b810a80c301341b1801302ce38b422a84371926036411c405f80a601340098167001a18a40ee85a906c6115421b8d4880a701340098167001a014c17680aa80a7007c1aa8d85009a004c0b382ee809b013400d81f10026059c265404d803607c478c8038803f013400f800d0c4200f44328220809b007c00d845d03e1007e00f803983f206cc009401f803e004c0b3800d03f604bc31482ad003607c405d8487009a003468181fb04d20f14713856f1a15004e11d801300360a740f84013847600342848ad303f2142400d81f103be004c02a8053047e090413885ef065e05a41a38b1504e61bc40af80390c95014e07385090026006c0f88055077a004c284830104e607e400681fb0d6e1bc42f7832b003607c41a38b150c960c6c01cc20100a5004e0fc801303be032c0fe8203077a039c01c8300802714240fe81df001a07ec17380f10196039c18080130b3e14fc5a1405381ae159c775404d801a14c2009c01b03e20244180800d03f6004c31080cb06aa0da419880e705ae05bc1de805503f9004e0068ac91b09003600d81f1001a004a01cc32f0bde05e2009c04d0366004c180803901120bec0fb82568073017c01c801b00a607c202fc013009a06cc01e803906620c0400d81f10286067c1748d83060e01843788d650b360a9c096805e80c335643608605063a0ae4410828680a7037402f403980260c04026819b0072014c0ef815f04822c541384053803607c41198060807301340098301033600e40348d7d0de23564092805305e501a60098301009a099419f8c99039a1c0a01cc20d069e0c04240801b03e201a4132833f19321c0c32686f309660e3c10d821900720852034c481065e17bc2cf8d7d0dee1bec37e86810c6212cc034838b0d2501a617c8ee080bf08b427180d10389014e64c81b0809b00f40fc801f80360132009c03d1aae014c009801f007a0d4400d81f100aa0b9c116836905fe017c06881c5029e012a02fc10700fe012a009c05300260822029c01b007a013678c81f08093163408481cb021500f601e81e1047500f600d81f1053a142201dce63006700ec04c401b826a006c06f833500660a0c05380ff007a0d8c2d48e0901d22ffc02f80f51c4630c201ec01b006603fc17383630b5203dc5ff4033807a037c019800b014d00ce01e80df051a0cd403480ff0026039c18083dd01f616a41de847d16220c6c74a8032807b037c24281bb009a00f2019c1fb0a622bc467f402d8906125c0d6808d0165008e0cb8018803b322c0d78c52802f02840c940138026005c5c482bb003a0274011401d8026005c00e817f1712020c15d815700960c2401180ad1d91008e21280dd024d00765c48083061e09ec2128ec90152142200bc01302fe055c1a8801d005a07c2009c017016a0d8c2d4801703e203fc00982e706a2055c5ff818d06c616a40f880ff03be0da40d080ed1861005e00982e7018a126c0ab8db1160a297c2d48363060a06e420c841102163a0c10f40139712004c06282bb0c4a055c20082af002e0b940c485a917120d8c06f8c711936008c6144017818a0aec312800102ae005c0dc804904ea07d465e820b061610541274017818a0aec3128157031a046c2178419002e04cc019805306c2) (q (ReplayFast.packedGroup 6 0x2c14063807704f203c200dca5f006e036401482e706a60bfc124801a802307240088052805300742984025820e068a00ec037014e003400580dd011a064a004c05f02aa07bc6c48009000a058a00dc0e701c6004c61682c88033070400ac1bb1061004e00a801d002602ac0ad8159003600640308001005e031200cc0151d76004c20d801d02b6056400d8025014e00646ba819301a6011a00dc111008a030400d402584b600ac2948c668027115c0148015003a00b400c8ebb0306002c1268d750026034c2d48024805300a4073402f80820e2406684bb02e900b60be845680572be412d40298d3e37d403980cb06fa017c17b4025823603ec0794021828a308c2948d40803b007400a801b0042029c71d4021803a00540b2801b9b12006a00ec019002a35d41df804105120e2425d84b706fa1dbc0008021003a3a0c04c84db02c2060c0be82a901f6069c09e401d9aea0c440ca830302c236ac0c1801c804335d4053841306220654181875905560bbc00ec0fb02362f3a00cc0151d76042c020838909760df4084800100ce03340784015802a06047228035016900560a88df506fa106c1ca842100f2000407840138016064a006c0a7006200bc00680130076048c00a80f90032061c0438e91004200740128e5103fd009607b81a6803b007428780b8804300ec68b802106c233ba010c0f90ad6037c00e84fb0a1e144469b8d2b19ba0174677823704d900762978e4309da2bb401f4019805e005407c80a70026048c01d800d00ca08741b080191d22050a00cc059017100562988013801a00bc0538013030e021400a8d751c963b6c6c48de3095e0aa43b0806d007200644a0894f12f625cc0df889c803312bc07c80d1045e03840a58c6e802b00f4009c00d0002029c0858109002a00640a8801300d6390404c8e710a3a185c18580bd005605ba00cc0a7001a0054085809f1aea00cc7258d890176013402d8057128205cc4ae40158212059c06f8049013a172c0098d75006636242c38043079e30dc0d3814519a6337c68080251845004e2e5804e801b0034017801d0062029c0098021002a061c0c08229026a01540a6804b014e008400a8187004203e41c68e93016a020c08080b30052084440f8018802b01240548069002900860198388802b0424085800102a202dc03f812b0319004e006801d005e029c25d84b70026042c084804900d20274037801500420f0a00ac4f100fe3c0c2c34013896e003400e802f0062029c0c3818101ca00b40a681350096015400980150bb634b4695809d00dd004e07c809109de161c2c6809300262562048c4bb01f234cc04884f30b0e163475981b901de0e0a048ccc10552006202acd13002a3442025c12706c20054689400d805e007407c8031014e00ec0068187030203f42748aed09da00fc07f8c4301d206140dc403f870631946618d1500330a2c49b400d814e048c01d802f003a03e4032821d06c2003407e84e90486087a006c03b014e048c032802f043a0d840858109012e027c00e80f902fa054c006814f003200fc09f8254803b14c4017801d14be0d4402a82ff012202fc041818100950246048807b14be029c019838900de06e40c0807f02150076017801d1aea00cc7258d89005a042c084804d013e02ec056807f012a06341b285bf083900760178031014e02fc0c38181045204d400e8101018a026c689819d06c2224a00ec01d002a04ba05fc0a7021604240a8839500d639c428e807f059d02e62d780f701c100be0c5810b013e062405384af016e00bc17480b9078200e405f805b128102fe04680be817300bc0c580a701ea08d417380b90193023406e40b98a62013e0d3801e805f062c08580b7017a00bc6ba884b010100be0c5810b017a017c0848001005e14ec1e08027009e14c40a8802b0259013e017853b004e062c08583c1014e013c091857f01cd013e068818b021602f40c484af00be042400080a702a201ac1e68505003e069c172804e805f062c08580b7017a062425780a70102398c026802f009f01b4027825312bd0256053806d02ba03b44a08443148500be0c5810b016e0e241448e63031212bc08480c90306000405382e50ec202542388155005e069c06880ed036e02e2017c0df028a325c6378d4f184600bc66940b982ba286c1b88a42812b062c084810b03061e0c193403186fe00c404040599ca2093a018c6390dea0dfc00080a701be14ec013805f012a042c084803102460e540358e411ce20f345fe8bf70166307c27d851d046e04542b9801f026607b415b805903a61aca018c09502161bd452c837f02ce02e410f80d517ce00c40f983f70d461924067818317da043c0948281052207ac5fa40cf97ce04240858167031a300c03380cf021a02ca06ac09506fe02e410f86f514b20624601837f02a2139c06e81250bae050a05cc09506fe054408580bd02da037204ac37f007b029c01e406580ca296437a8bfa80cb2fe42948cea809b010c2ba8579012a2ff42948e6f19e500e601c8e49012a04241e781511c92025401c856b02ae029c08581090066027c1df80bb071203fc12a80d71c5603540294039805a00e41c08e4904fe02540328e41009a01a40008414807302e4016c02d0071055e01684568173392404a85790aea2d94676804d16c629640348cf300ca) (ReplayFast.packedGroup 4 0x14c420d8dc88007028c00b802b00be04e40058051000603c420a83eb01ce01c427f83870186073c010402b8146017c09c8195067a036c3f34029802a005c01b800b085e1ecc3bd87e515e20b6c058401f802e01f400f402380be008a013c32f0241009600b80090141006600480a4800b028c1ea80db000a0fac073800b00420e2406e8019011a01ec7154021810205440318530803f007c0088009028e005c01287af038e04da00fc5cb00120584008818f08ae325200ec0150a61006600b801904261dc200ac0c9003a006c00b80150f51006e00b81bd03821dc200ac01d0029005e01b800d02ad0046004819e801f16d4203840502d623da006c0370017003400b800981ea006c005801101b2007400781490016006c00f80090235007e06c85cb0016006c00f8011003a00845d9800700522f545e980a301e20dd40754021803a14c406c85cb0016006c00f8bd517a6004401b801d01c6022c0b7401f80fa06d409840098012036407a823480130b9c06c80af034e00dc000801d0a6205fc00d800b01b2007c010811917a6028c004401b801a00da005c0d91e32002a008c03700220ad40c481c28023006c000801100be0d4c06c801d01ba360c0158367004e01dc04082051aea08aa013c53b004e03c408b8075018e09e2015c05f1d86))) (q (ReplayFast.packedGroup 3 0x1e00b8009023e001a006c01d0025001e00b80091be616a409d8c6c800b005c3db40038006001400b80f5001202243f682db101a205c00a8017001202240c787b315e2167423e82c7020a1e7c29f8d550f41001600a8017001a085c3bd87b315e2063c3f8824712be11f416381050f2a14fc6aa87bc8007005400b8003000a1f2c3d988690e0a18b43f28037085e002c10b8af103b500163018009003e000400b8015014600dc0108007161203ac1138e23152e0f3c00281028043028c00a801700be0f5404587e7081e06a41e484670186008a001c0a3002a005c301805f0f6600dc014801f00022bc400183d50fce) (q (ReplayFast.packedGroup 2 0xc0038009004a0012003c015028100061d28000800b000400a8112800706ec000c0370016006c00b80030f5203d400b800100221ebc00280071aaa1e2c3da80270f59001e00b87a1002e1ed43d6832d001d000600a80170f6600dc0008af1001a006400b8009003a023c003833104ea0b8c22c820b0239) (ReplayFast.packedGroup 0 0x2))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok21081 : (runProg 6 (evenMask 217) (s21081,get4 s21081 0) p21081).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1.H2 := by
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
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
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
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z355 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z361 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z362 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z367 := (m.upC 7 0 [5, 15, 23] (by decide))
  have Z368 := (m.upC 7 0 [5, 15, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z371 := (m.upC 7 0 [3, 15, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z373 := (m.upC 7 0 [15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z572 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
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
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1211 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1311 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1332 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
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
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1429 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1461 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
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
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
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
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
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
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2313 := (m.upC 44 1 [45, 46] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2316 := (m.upC 44 1 [45, 60] (by decide))
  have Z2317 := (m.upC 44 1 [45, 12] (by decide))
  have Z2318 := (m.upC 44 1 [46, 40] (by decide))
  have Z2320 := (m.upC 44 1 [46, 60] (by decide))
  have Z2321 := (m.upC 44 1 [46, 12] (by decide))
  have Z2323 := (m.upC 44 1 [40, 60] (by decide))
  have Z2324 := (m.upC 44 1 [40, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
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
  have Z2524 := (m.upC 49 0 [48, 51, 57] (by decide))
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
  have Z2575 := (m.sepC 50 (by decide))
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2577 := (m.upC 50 0 [51, 48, 58] (by decide))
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
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2850 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2856 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2859 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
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
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3043 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3055 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3060 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3062 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3991 := (m.poolC true [7, 21] [32] 0 0 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4058 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4150 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4274 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4286 := (m.poolC true [19, 41] [16] 1 0 (by decide))
  have Z4290 := (m.poolC true [19, 42] [16] 1 0 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4298 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4474 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 10] [12] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 23] [12] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 27] [12] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [12] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [12] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 43] [12] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 53] [12] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 54] [12] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 57] [12] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 58] [12] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 63] [12] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 10] [12] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 57] [12] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 58] [12] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6142 := (m.poolC false [6, 43] [12] 1 0 (by decide))
  have Z6144 := (m.poolC false [6, 43] [60] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6254 := (m.poolC false [10, 33] [12] 1 0 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6268 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6274 := (m.poolC false [10, 53] [12] 1 0 (by decide))
  have Z6292 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6364 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6376 := (m.poolC false [17, 43] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 53] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6388 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 43] [12] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 53] [12] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [23, 27] [12] 1 0 (by decide))
  have Z6452 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 33] [12] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 34] [12] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6466 := (m.poolC false [23, 43] [12] 1 0 (by decide))
  have Z6468 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6470 := (m.poolC false [23, 51] [12] 1 0 (by decide))
  have Z6472 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6474 := (m.poolC false [23, 53] [12] 1 0 (by decide))
  have Z6482 := (m.poolC false [23, 57] [12] 1 0 (by decide))
  have Z6484 := (m.poolC false [23, 57] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 58] [12] 1 0 (by decide))
  have Z6488 := (m.poolC false [23, 58] [60] 0 1 (by decide))
  have Z6490 := (m.poolC false [23, 63] [12] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6542 := (m.poolC false [33, 43] [12] 1 0 (by decide))
  have Z6544 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 53] [12] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 54] [12] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 63] [12] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 43] [12] 1 0 (by decide))
  have Z6576 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 53] [12] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 54] [12] 1 0 (by decide))
  have Z6594 := (m.poolC false [34, 58] [12] 1 0 (by decide))
  have Z6598 := (m.poolC false [34, 63] [12] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [43, 53] [12] 1 0 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6662 := (m.poolC false [51, 57] [12] 1 0 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [51, 58] [12] 1 0 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [53, 54] [12] 1 0 (by decide))
  have Z6688 := (m.poolC false [53, 63] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [54, 63] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6743 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 57, 58] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 57, 58] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 57] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 57, 58] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 58] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 51, 58] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [10, 18, 58] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 23, 58] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [10, 43, 57] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [10, 43, 58] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [10, 51, 58] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [10, 57, 58] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [10, 57, 63] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 58] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 58] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 43, 58] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 57, 58] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 33, 58] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 58] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 33, 58] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 43, 57] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 43, 58] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 51, 58] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 58, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 33, 58] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [27, 54, 57] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 54, 58] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 57, 58] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [43, 57, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [51, 57, 58] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [57, 58, 63] [] 0 0 (by decide))
  intro h15 h16 h20 h40 h60 h64 h79 h80 h84 h88 h100 h102 h103 h104 h106 h124 h126
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u40 := posOk (f:=f) (i:=40) ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mpr h40)
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u29 := Z1466
  have u93 := Z1467
  have u38 := (R u102 Z1924 102)
  have u39 := (R u103 Z1977 103)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u13 := (R u45 (R u29 (R u15 Z634 15) 29) 45)
  have u101 := (R u109 (R u103 (R u102 Z1899 102) 103) 109)
  have good : Claims4 f s21081 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R Z4864 u100 100),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z1042,(R Z5612 u100 100),Z1042,Z1042⟩,⟨Z2189,Z6829,Z2189,Z2189⟩,Z3183⟩,⟨⟨(R Z167 u20 20),Z5047,(R Z167 u20 20),(R Z167 u20 20)⟩,⟨Z1307,Z5960,Z1307,Z1307⟩,⟨(R u45 Z2339 45),Z7318,(R u45 Z2339 45),(R u45 Z2339 45)⟩,Z3566⟩,⟨⟨Z380,(R Z5174 u106 106),Z380,Z380⟩,⟨(R u93 Z1486 93),Z6224,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u49 Z2578 49),(R Z7676 u88 88),(R u49 Z2578 49),(R u49 Z2578 49)⟩,Z3881⟩,⟨⟨Z600,(R (R Z5408 u20 20) u84 84),Z600,Z600⟩,⟨(R Z1735 u38 38),Z6520,(R Z1735 u38 38),(R Z1735 u38 38)⟩,Z2868,Z4745⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4911 u100 100),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1119,(R Z5667 u100 100),Z1119,Z1119⟩,⟨Z2235,Z6871,Z2235,Z2235⟩,(R (R Z3311 u124 124) u126 126)⟩,⟨⟨Z255,(R (R Z5087 u20 20) u84 84),Z255,Z255⟩,⟨Z1349,Z6004,Z1349,Z1349⟩,⟨Z2435,Z7494,Z2435,Z2435⟩,Z3635⟩,⟨⟨Z472,(R (R (R Z5317 u20 20) u84 84) u100 100),Z472,Z472⟩,⟨(R u29 Z1503 29),Z6366,(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u113 Z2617 113),(R Z7731 u64 64),(R u113 Z2617 113),(R u113 Z2617 113)⟩,(R (R Z4058 u20 20) u84 84)⟩,⟨⟨Z714,Z5458,Z714,Z714⟩,⟨(R u40 Z1824 40),(R Z6568 u64 64),(R u40 Z1824 40),(R u40 Z1824 40)⟩,(R u60 Z2962 60),(R (R Z4784 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4960,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1172,Z5738,Z1172,Z1172⟩,⟨(R u60 Z2254 60),Z7085,(R u60 Z2254 60),(R u60 Z2254 60)⟩,Z3373⟩,⟨⟨(R u102 Z291 102),Z5109,(R u102 Z291 102),(R u102 Z291 102)⟩,⟨Z1396,Z6048,Z1396,Z1396⟩,⟨(R u113 Z2511 113),Z7525,(R u113 Z2511 113),(R u113 Z2511 113)⟩,Z3716⟩,⟨⟨(R Z511 u106 106),(R (R Z5348 u20 20) u84 84),(R Z511 u106 106),(R Z511 u106 106)⟩,⟨(R u29 (R u15 Z1556 15) 29),Z6414,(R u29 (R u15 Z1556 15) 29),(R u29 (R u15 Z1556 15) 29)⟩,⟨(R u102 Z2763 102),Z7785,(R u102 Z2763 102),(R u102 Z2763 102)⟩,(R (R Z4262 u20 20) u84 84)⟩,⟨⟨(R u16 (R u15 Z785 15) 16),Z5527,(R u16 (R u15 Z785 15) 16),(R u16 (R u15 Z785 15) 16)⟩,⟨(R u102 Z1969 102),Z6644,(R u102 Z1969 102),(R u102 Z1969 102)⟩,Z3042,(R Z4806 u106 106)⟩⟩,⟨⟨⟨(R u65 Z116 65),Z5008,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1215,(R (R Z5781 u100 100) u126 126),Z1215,Z1215⟩,⟨(R u109 Z2313 109),Z7248,(R u109 Z2313 109),(R u109 Z2313 109)⟩,Z3495⟩,⟨⟨(R u16 Z355 16),Z5137,(R u16 Z355 16),(R u16 Z355 16)⟩,⟨(R u60 Z1432 60),Z6118,(R u60 Z1432 60),(R u60 Z1432 60)⟩,⟨(R u49 Z2530 49),(R Z7636 u88 88),(R u49 Z2530 49),(R u49 Z2530 49)⟩,Z3854⟩,⟨⟨(R Z561 u79 79),(R (R Z5372 u20 20) u84 84),(R Z561 u79 79),(R Z561 u79 79)⟩,⟨(R u16 Z1623 16),(R Z6468 u88 88),(R u16 Z1623 16),(R u16 Z1623 16)⟩,(R u103 Z2829 103),Z4402⟩,⟨⟨(R Z907 u20 20),Z5580,(R Z907 u20 20),(R Z907 u20 20)⟩,⟨(R u40 (R (R Z2053 u38 38) u39 39) 40),(R Z6708 u64 64),(R u40 (R (R Z2053 u38 38) u39 39) 40),(R u40 (R (R Z2053 u38 38) u39 39) 40)⟩,(R u60 Z3067 60),(R Z4836 u126 126)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4885 u106 106),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u93 Z1082 93),(R Z5633 u106 106),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z2209,Z6843,Z2209,Z2209⟩,Z3237⟩,⟨⟨(R Z189 u100 100),(R Z5056 u126 126),(R Z189 u100 100),(R Z189 u100 100)⟩,⟨Z1316,Z5976,Z1316,Z1316⟩,⟨(R u45 Z2383 45),Z7353,(R u45 Z2383 45),(R u45 Z2383 45)⟩,Z3579⟩,⟨⟨(R (R (R Z404 u80 80) u88 88) u104 104),Z5179,(R (R (R Z404 u80 80) u88 88) u104 104),(R (R (R Z404 u80 80) u88 88) u104 104)⟩,⟨(R u93 Z1490 93),Z6258,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u49 Z2589 49),(R (R Z7681 u64 64) u88 88),(R u49 Z2589 49),(R u49 Z2589 49)⟩,Z3885⟩,⟨⟨Z607,(R (R (R Z5417 u20 20) u84 84) u126 126),Z607,Z607⟩,⟨(R (R Z1762 u100 100) u106 106),Z6534,(R (R Z1762 u100 100) u106 106),(R (R Z1762 u100 100) u106 106)⟩,(R (R Z2890 u88 88) u104 104),Z4750⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4917,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R Z1142 u88 88),(R Z5688 u106 106),(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨Z2239,(R Z6882 u64 64),Z2239,Z2239⟩,(R (R Z3316 u124 124) u126 126)⟩,⟨⟨Z275,Z5091,Z275,Z275⟩,⟨Z1357,Z6012,Z1357,Z1357⟩,⟨(R (R Z2483 u80 80) u104 104),(R Z7503 u88 88),(R (R Z2483 u80 80) u104 104),(R (R Z2483 u80 80) u104 104)⟩,Z3644⟩,⟨⟨Z483,(R (R Z5328 u20 20) u84 84),Z483,Z483⟩,⟨(R u29 Z1507 29),Z6380,(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R (R Z2675 u100 100) u124 124),Z7738,(R (R Z2675 u100 100) u124 124),(R (R Z2675 u100 100) u124 124)⟩,Z4134⟩,⟨⟨(R Z720 u80 80),Z5463,(R Z720 u80 80),(R Z720 u80 80)⟩,⟨Z1828,Z6580,Z1828,Z1828⟩,(R (R (R Z2995 u106 106) u124 124) u126 126),(R (R Z4788 u20 20) u84 84)⟩⟩,⟨⟨⟨Z87,Z4968,Z87,Z87⟩,⟨(R Z1195 u88 88),Z5746,(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨(R u60 Z2259 60),Z7090,(R u60 Z2259 60),(R u60 Z2259 60)⟩,Z3417⟩,⟨⟨Z300,(R Z5117 u100 100),Z300,Z300⟩,⟨Z1407,Z6058,Z1407,Z1407⟩,⟨(R u113 Z2515 113),Z7546,(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3756⟩,⟨⟨(R u15 Z530 15),(R (R (R Z5356 u20 20) u84 84) u106 106),(R u15 Z530 15),(R u15 Z530 15)⟩,⟨(R u29 Z1566 29),Z6428,(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨Z2773,(R Z7831 u64 64),Z2773,Z2773⟩,(R (R (R Z4276 u20 20) u84 84) u100 100)⟩,⟨⟨(R u16 Z790 16),Z5537,(R u16 Z790 16),(R u16 Z790 16)⟩,⟨(R (R u102 (R Z1974 u101 101) 102) u104 104),Z6656,(R (R u102 (R Z1974 u101 101) 102) u104 104),(R (R u102 (R Z1974 u101 101) 102) u104 104)⟩,(R Z3047 u124 124),Z4813⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z5016 u100 100),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R Z1222 u20 20),(R Z5839 u106 106),(R Z1222 u20 20),(R Z1222 u20 20)⟩,⟨(R u109 Z2318 109),Z7263,(R u109 Z2318 109),(R u109 Z2318 109)⟩,Z3505⟩,⟨⟨(R u40 (R u16 Z362 16) 40),Z5143,(R u40 (R u16 Z362 16) 40),(R u40 (R u16 Z362 16) 40)⟩,⟨Z1451,Z6142,Z1451,Z1451⟩,⟨(R u113 Z2550 113),(R Z7641 u88 88),(R u113 Z2550 113),(R u113 Z2550 113)⟩,Z3861⟩,⟨⟨Z567,(R (R (R Z5378 u20 20) u84 84) u100 100),Z567,Z567⟩,⟨(R (R Z1653 u80 80) u88 88),(R Z6482 u88 88),(R (R Z1653 u80 80) u88 88),(R (R Z1653 u80 80) u88 88)⟩,Z2835,(R Z4476 u100 100)⟩,⟨⟨(R Z933 u84 84),Z5593,(R Z933 u84 84),(R Z933 u84 84)⟩,⟨(R u45 Z2084 45),Z6758,(R u45 Z2084 45),(R u45 Z2084 45)⟩,(R (R u60 Z3075 60) u64 64),(R Z4842 u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4897,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1101,Z5646,Z1101,Z1101⟩,⟨Z2218,Z6850,Z2218,Z2218⟩,Z3258⟩,⟨⟨(R (R Z193 u84 84) u100 100),(R (R Z5076 u20 20) u84 84),(R (R Z193 u84 84) u100 100),(R (R Z193 u84 84) u100 100)⟩,⟨Z1327,(R Z5984 u88 88),Z1327,Z1327⟩,⟨(R u45 (R u15 Z2395 15) 45),Z7377,(R u45 (R u15 Z2395 15) 45),(R u45 (R u15 Z2395 15) 45)⟩,Z3594⟩,⟨⟨(R u65 Z434 65),(R Z5185 u126 126),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u93 Z1494 93),Z6274,(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u113 Z2603 113),Z7688,(R u113 Z2603 113),(R u113 Z2603 113)⟩,(R (R Z3986 u20 20) u84 84)⟩,⟨⟨(R Z616 u80 80),Z5427,(R Z616 u80 80),(R Z616 u80 80)⟩,⟨(R u103 Z1808 103),Z6546,(R u103 Z1808 103),(R u103 Z1808 103)⟩,(R u113 Z2927 113),Z4755⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z4941 u20 20) u84 84),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R Z1147 u88 88),(R Z5707 u126 126),(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨Z2243,(R Z6979 u88 88),Z2243,Z2243⟩,Z3337⟩,⟨⟨(R u102 Z282 102),Z5097,(R u102 Z282 102),(R u102 Z282 102)⟩,⟨Z1368,Z6020,Z1368,Z1368⟩,⟨(R (R Z2487 u80 80) u104 104),(R Z7510 u88 88),(R (R Z2487 u80 80) u104 104),(R (R Z2487 u80 80) u104 104)⟩,Z3651⟩,⟨⟨Z496,(R (R Z5336 u20 20) u84 84),Z496,Z496⟩,⟨(R u93 Z1527 93),Z6388,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R (R (R Z2679 u84 84) u100 100) u124 124),Z7754,(R (R (R Z2679 u84 84) u100 100) u124 124),(R (R (R Z2679 u84 84) u100 100) u124 124)⟩,(R Z4164 u106 106)⟩,⟨⟨(R u15 (R Z750 u13 13) 15),(R Z5501 u126 126),(R u15 (R Z750 u13 13) 15),(R u15 (R Z750 u13 13) 15)⟩,⟨Z1832,Z6594,Z1832,Z1832⟩,(R u60 Z3002 60),(R (R Z4794 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4986,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R Z1199 u88 88),(R (R Z5768 u100 100) u106 106),(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨Z2275,Z7128,Z2275,Z2275⟩,Z3458⟩,⟨⟨(R u103 Z330 103),Z5123,(R u103 Z330 103),(R u103 Z330 103)⟩,⟨Z1411,Z6068,Z1411,Z1411⟩,⟨(R u113 Z2519 113),Z7553,(R u113 Z2519 113),(R u113 Z2519 113)⟩,Z3793⟩,⟨⟨Z542,(R (R (R Z5361 u20 20) u84 84) u126 126),Z542,Z542⟩,⟨(R u93 Z1580 93),(R Z6448 u64 64),(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨Z2787,(R Z7841 u64 64),Z2787,Z2787⟩,(R (R Z4296 u20 20) u84 84)⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R (R Z5544 u100 100) u106 106),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u103 Z2023 103),Z6664,(R u103 Z2023 103),(R u103 Z2023 103)⟩,Z3051,Z4822⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z5036 u106 106),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1254,(R Z5849 u106 106),Z1254,Z1254⟩,⟨(R u109 Z2324 109),(R Z7291 u64 64),(R u109 Z2324 109),(R u109 Z2324 109)⟩,Z3531⟩,⟨⟨(R u40 Z366 40),(R (R Z5150 u100 100) u106 106),(R u40 Z366 40),(R u40 Z366 40)⟩,⟨(R (R Z1464 u84 84) u124 124),Z6154,(R (R Z1464 u84 84) u124 124),(R (R Z1464 u84 84) u124 124)⟩,⟨(R u113 Z2554 113),(R (R Z7651 u64 64) u88 88),(R u113 Z2554 113),(R u113 Z2554 113)⟩,Z3873⟩,⟨⟨Z573,(R (R (R Z5398 u20 20) u84 84) u106 106),Z573,Z573⟩,⟨(R (R Z1657 u80 80) u88 88),(R (R Z6490 u64 64) u88 88),(R (R Z1657 u80 80) u88 88),(R (R Z1657 u80 80) u88 88)⟩,Z2847,(R (R Z4735 u20 20) u84 84)⟩,⟨⟨(R Z960 u20 20),(R Z5601 u106 106),(R Z960 u20 20),(R Z960 u20 20)⟩,⟨(R Z2133 u106 106),Z6774,(R Z2133 u106 106),(R Z2133 u106 106)⟩,(R u45 (R u29 Z3121 29) 45),(R Z4852 u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R (R Z4905 u20 20) u84 84),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1111,Z5658,Z1111,Z1111⟩,⟨Z2223,(R Z6855 u64 64),Z2223,Z2223⟩,Z3298⟩,⟨⟨(R u65 Z226 65),(R (R Z5082 u20 20) u84 84),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1333,Z5992,Z1333,Z1333⟩,⟨(R u109 Z2411 109),Z7395,(R u109 Z2411 109),(R u109 Z2411 109)⟩,Z3616⟩,⟨⟨Z455,(R Z5192 u126 126),Z455,Z455⟩,⟨(R u93 Z1499 93),(R Z6354 u88 88),(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u113 Z2613 113),(R Z7696 u64 64),(R u113 Z2613 113),(R u113 Z2613 113)⟩,Z4036⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z5438,(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨Z1820,Z6554,Z1820,Z1820⟩,Z2942,(R Z4761 u106 106)⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R Z4947 u20 20) u84 84),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1158,(R Z5733 u106 106),Z1158,Z1158⟩,⟨(R u60 Z2248 60),Z7054,(R u60 Z2248 60),(R u60 Z2248 60)⟩,Z3353⟩,⟨⟨Z287,Z5103,Z287,Z287⟩,⟨Z1383,(R Z6028 u64 64),Z1383,Z1383⟩,⟨(R u113 Z2507 113),Z7516,(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z3707⟩,⟨⟨(R Z507 u106 106),(R (R (R Z5342 u20 20) u84 84) u100 100),(R Z507 u106 106),(R Z507 u106 106)⟩,⟨(R u93 Z1532 93),(R Z6404 u88 88),(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u113 Z2720 113),(R Z7767 u64 64),(R u113 Z2720 113),(R u113 Z2720 113)⟩,Z4188⟩,⟨⟨(R u16 (R u15 Z781 15) 16),(R Z5514 u106 106),(R u16 (R u15 Z781 15) 16),(R u16 (R u15 Z781 15) 16)⟩,⟨(R u40 Z1836 40),Z6632,(R u40 Z1836 40),(R u40 Z1836 40)⟩,(R u60 Z3009 60),Z4799⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4997,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z1205,(R (R Z5773 u100 100) u106 106),Z1205,Z1205⟩,⟨(R (R Z2293 u100 100) u124 124),Z7152,(R (R Z2293 u100 100) u124 124),(R (R Z2293 u100 100) u124 124)⟩,Z3465⟩,⟨⟨(R u103 Z342 103),(R Z5128 u100 100),(R u103 Z342 103),(R u103 Z342 103)⟩,⟨(R u60 Z1420 60),Z6086,(R u60 Z1420 60),(R u60 Z1420 60)⟩,⟨(R u49 Z2525 49),(R Z7565 u64 64),(R u49 Z2525 49),(R u49 Z2525 49)⟩,Z3823⟩,⟨⟨Z554,(R (R Z5367 u20 20) u84 84),Z554,Z554⟩,⟨(R u93 Z1592 93),(R Z6456 u88 88),(R u93 Z1592 93),(R u93 Z1592 93)⟩,(R u103 Z2821 103),Z4314⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R Z5568 u106 106),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R (R u103 (R Z2027 u101 101) 103) u104 104),Z6674,(R (R u103 (R Z2027 u101 101) 103) u104 104),(R (R u103 (R Z2027 u101 101) 103) u104 104)⟩,(R u60 Z3060 60),(R Z4828 u100 100)⟩⟩,⟨⟨⟨Z163,Z5042,Z163,Z163⟩,⟨(R u93 Z1287 93),Z5856,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R u45 Z2332 45),Z7310,(R u45 Z2332 45),(R u45 Z2332 45)⟩,Z3546⟩,⟨⟨(R u16 Z370 16),(R (R Z5155 u100 100) u126 126),(R u16 Z370 16),(R u16 Z370 16)⟩,⟨(R u29 Z1477 29),(R Z6186 u88 88),(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u113 Z2558 113),(R Z7671 u88 88),(R u113 Z2558 113),(R u113 Z2558 113)⟩,Z3877⟩,⟨⟨Z593,(R (R Z5403 u20 20) u84 84),Z593,Z593⟩,⟨(R u113 (R u65 Z1695 65) 113),Z6508,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,(R u40 Z2856 40),Z4739⟩,⟨⟨(R Z983 u84 84),(R Z5606 u126 126),(R Z983 u84 84),(R Z983 u84 84)⟩,⟨Z2157,(R Z6819 u88 88),Z2157,Z2157⟩,(R Z3179 u64 64),Z4858⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),(R (R Z4866 u100 100) u126 126),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u29 Z1044 29),(R Z5613 u100 100),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z2197,Z6830,Z2197,Z2197⟩,Z3211⟩,⟨⟨Z172,Z5050,Z172,Z172⟩,⟨Z1309,Z5962,Z1309,Z1309⟩,⟨(R u109 (R u102 Z2357 102) 109),Z7330,(R u109 (R u102 Z2357 102) 109),(R u109 (R u102 Z2357 102) 109)⟩,Z3570⟩,⟨⟨(R (R Z400 u80 80) u88 88),(R (R Z5176 u106 106) u126 126),(R (R Z400 u80 80) u88 88),(R (R Z400 u80 80) u88 88)⟩,⟨(R u93 Z1487 93),(R Z6232 u64 64),(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u49 Z2579 49),(R (R Z7677 u64 64) u88 88),(R u49 Z2579 49),(R u49 Z2579 49)⟩,Z3882⟩,⟨⟨Z601,(R (R (R Z5410 u20 20) u84 84) u126 126),Z601,Z601⟩,⟨Z1736,Z6524,Z1736,Z1736⟩,Z2871,Z4746⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4914 u106 106),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1128,(R Z5668 u100 100),Z1128,Z1128⟩,⟨Z2236,Z6872,Z2236,Z2236⟩,(R (R Z3312 u124 124) u126 126)⟩,⟨⟨(R Z269 u38 38),Z5088,(R Z269 u38 38),(R Z269 u38 38)⟩,⟨Z1354,Z6006,Z1354,Z1354⟩,⟨(R u40 (R u16 Z2453 16) 40),Z7495,(R u40 (R u16 Z2453 16) 40),(R u40 (R u16 Z2453 16) 40)⟩,Z3637⟩,⟨⟨Z475,(R (R (R Z5320 u20 20) u84 84) u106 106),Z475,Z475⟩,⟨(R u29 Z1504 29),Z6368,(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨Z2628,Z7734,Z2628,Z2628⟩,Z4104⟩,⟨⟨Z715,Z5459,Z715,Z715⟩,⟨(R u40 Z1825 40),Z6574,(R u40 Z1825 40),(R u40 Z1825 40)⟩,Z2965,(R (R Z4785 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4961,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1187,Z5739,Z1187,Z1187⟩,⟨Z2255,Z7086,Z2255,Z2255⟩,Z3375⟩,⟨⟨(R u102 Z292 102),Z5111,(R u102 Z292 102),(R u102 Z292 102)⟩,⟨Z1401,Z6050,Z1401,Z1401⟩,⟨(R u113 Z2512 113),Z7528,(R u113 Z2512 113),(R u113 Z2512 113)⟩,Z3719⟩,⟨⟨Z512,(R (R (R Z5350 u20 20) u84 84) u126 126),Z512,Z512⟩,⟨(R u29 Z1557 29),Z6422,(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨Z2764,Z7794,Z2764,Z2764⟩,(R (R Z4266 u20 20) u84 84)⟩,⟨⟨(R u16 (R u15 Z786 15) 16),(R Z5532 u100 100),(R u16 (R u15 Z786 15) 16),(R u16 (R u15 Z786 15) 16)⟩,⟨(R (R u102 (R Z1971 u101 101) 102) u104 104),Z6648,(R (R u102 (R Z1971 u101 101) 102) u104 104),(R (R u102 (R Z1971 u101 101) 102) u104 104)⟩,Z3043,Z4809⟩⟩,⟨⟨⟨(R u65 Z117 65),Z5011,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1216,(R Z5782 u100 100),Z1216,Z1216⟩,⟨(R u109 Z2314 109),Z7251,(R u109 Z2314 109),(R u109 Z2314 109)⟩,Z3498⟩,⟨⟨Z356,(R Z5138 u100 100),Z356,Z356⟩,⟨Z1440,(R Z6122 u88 88),Z1440,Z1440⟩,⟨(R u49 Z2531 49),(R Z7637 u88 88),(R u49 Z2531 49),(R u49 Z2531 49)⟩,Z3858⟩,⟨⟨(R Z563 u79 79),(R (R (R (R Z5375 u20 20) u84 84) u100 100) u106 106),(R Z563 u79 79),(R Z563 u79 79)⟩,⟨(R Z1628 u64 64),(R Z6470 u88 88),(R Z1628 u64 64),(R Z1628 u64 64)⟩,(R u103 Z2830 103),Z4406⟩,⟨⟨Z926,Z5583,Z926,Z926⟩,⟨(R u40 (R (R Z2054 u38 38) u39 39) 40),(R Z6712 u64 64),(R u40 (R (R Z2054 u38 38) u39 39) 40),(R u40 (R (R Z2054 u38 38) u39 39) 40)⟩,(R u60 Z3072 60),Z4837⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z4887 u106 106) u126 126),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1091,(R (R Z5636 u106 106) u126 126),Z1091,Z1091⟩,⟨Z2210,Z6845,Z2210,Z2210⟩,Z3242⟩,⟨⟨(R (R Z190 u84 84) u100 100),(R (R Z5073 u20 20) u84 84),(R (R Z190 u84 84) u100 100),(R (R Z190 u84 84) u100 100)⟩,⟨Z1321,Z5978,Z1321,Z1321⟩,⟨(R u45 Z2385 45),Z7356,(R u45 Z2385 45),(R u45 Z2385 45)⟩,Z3589⟩,⟨⟨(R (R (R Z405 u80 80) u88 88) u104 104),(R Z5181 u126 126),(R (R (R Z405 u80 80) u88 88) u104 104),(R (R (R Z405 u80 80) u88 88) u104 104)⟩,⟨(R u93 Z1491 93),Z6268,(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u49 Z2590 49),(R (R Z7684 u64 64) u88 88),(R u49 Z2590 49),(R u49 Z2590 49)⟩,Z3886⟩,⟨⟨Z611,Z5420,Z611,Z611⟩,⟨Z1765,Z6536,Z1765,Z1765⟩,(R (R Z2891 u88 88) u104 104),(R (R Z4752 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4920,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R Z1143 u88 88),Z5693,(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨Z2240,Z6887,Z2240,Z2240⟩,Z3321⟩,⟨⟨Z276,(R Z5092 u100 100),Z276,Z276⟩,⟨Z1358,Z6014,Z1358,Z1358⟩,⟨(R Z2484 u80 80),(R Z7505 u88 88),(R Z2484 u80 80),(R Z2484 u80 80)⟩,Z3645⟩,⟨⟨Z486,(R (R Z5329 u20 20) u84 84),Z486,Z486⟩,⟨(R u29 Z1508 29),Z6382,(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R (R Z2676 u84 84) u124 124),Z7739,(R (R Z2676 u84 84) u124 124),(R (R Z2676 u84 84) u124 124)⟩,Z4148⟩,⟨⟨(R Z721 u80 80),(R Z5469 u100 100),(R Z721 u80 80),(R Z721 u80 80)⟩,⟨(R u40 Z1829 40),Z6582,(R u40 Z1829 40),(R u40 Z1829 40)⟩,(R (R Z2996 u106 106) u124 124),(R (R (R Z4789 u20 20) u84 84) u100 100)⟩⟩,⟨⟨⟨Z88,(R Z4969 u100 100),Z88,Z88⟩,⟨(R Z1196 u88 88),(R Z5748 u126 126),(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨(R u60 Z2261 60),Z7092,(R u60 Z2261 60),(R u60 Z2261 60)⟩,Z3427⟩,⟨⟨(R u15 Z308 15),(R Z5120 u106 106),(R u15 Z308 15),(R u15 Z308 15)⟩,⟨Z1408,Z6062,Z1408,Z1408⟩,⟨(R u113 Z2516 113),Z7547,(R u113 Z2516 113),(R u113 Z2516 113)⟩,Z3763⟩,⟨⟨(R u15 Z531 15),(R (R Z5357 u20 20) u84 84),(R u15 Z531 15),(R u15 Z531 15)⟩,⟨(R u29 (R u15 Z1567 15) 29),Z6430,(R u29 (R u15 Z1567 15) 29),(R u29 (R u15 Z1567 15) 29)⟩,⟨(R u102 Z2776 102),Z7833,(R u102 Z2776 102),(R u102 Z2776 102)⟩,(R (R (R Z4286 u20 20) u84 84) u106 106)⟩,⟨⟨(R u16 Z791 16),Z5538,(R u16 Z791 16),(R u16 Z791 16)⟩,⟨(R u102 (R Z1975 u101 101) 102),Z6658,(R u102 (R Z1975 u101 101) 102),(R u102 (R Z1975 u101 101) 102)⟩,(R Z3048 u124 124),Z4815⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z5017 u100 100),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R Z1224 u20 20),(R Z5843 u106 106),(R Z1224 u20 20),(R Z1224 u20 20)⟩,⟨(R u109 Z2320 109),Z7275,(R u109 Z2320 109),(R u109 Z2320 109)⟩,Z3506⟩,⟨⟨(R u40 Z363 40),Z5144,(R u40 Z363 40),(R u40 Z363 40)⟩,⟨(R (R Z1461 u84 84) u124 124),Z6144,(R (R Z1461 u84 84) u124 124),(R (R Z1461 u84 84) u124 124)⟩,⟨(R u113 Z2551 113),(R Z7643 u88 88),(R u113 Z2551 113),(R u113 Z2551 113)⟩,Z3864⟩,⟨⟨Z568,(R (R (R (R Z5380 u20 20) u84 84) u100 100) u126 126),Z568,Z568⟩,⟨(R Z1654 u88 88),(R Z6484 u88 88),(R Z1654 u88 88),(R Z1654 u88 88)⟩,Z2840,(R Z4506 u126 126)⟩,⟨⟨Z934,(R Z5596 u126 126),Z934,Z934⟩,⟨(R u109 Z2121 109),Z6769,(R u109 Z2121 109),(R u109 Z2121 109)⟩,(R (R u60 Z3077 60) u64 64),Z4844⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z4899 u126 126),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1102,(R Z5653 u100 100),Z1102,Z1102⟩,⟨Z2219,Z6851,Z2219,Z2219⟩,Z3260⟩,⟨⟨Z194,(R (R Z5077 u20 20) u84 84),Z194,Z194⟩,⟨Z1329,Z5986,Z1329,Z1329⟩,⟨(R u45 (R u15 Z2398 15) 45),Z7380,(R u45 (R u15 Z2398 15) 45),(R u45 (R u15 Z2398 15) 45)⟩,Z3596⟩,⟨⟨(R u65 Z441 65),Z5186,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u93 Z1495 93),(R Z6292 u64 64),(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u113 Z2604 113),Z7691,(R u113 Z2604 113),(R u113 Z2604 113)⟩,(R (R Z3988 u20 20) u84 84)⟩,⟨⟨(R Z617 u80 80),Z5430,(R Z617 u80 80),(R Z617 u80 80)⟩,⟨(R u103 Z1809 103),Z6548,(R u103 Z1809 103),(R u103 Z1809 103)⟩,(R u113 Z2933 113),Z4756⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R (R Z4942 u20 20) u84 84) u100 100),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1148,(R Z5712 u100 100),Z1148,Z1148⟩,⟨Z2244,Z6995,Z2244,Z2244⟩,Z3339⟩,⟨⟨Z284,Z5098,Z284,Z284⟩,⟨Z1369,Z6022,Z1369,Z1369⟩,⟨(R u49 Z2490 49),(R (R Z7511 u64 64) u88 88),(R u49 Z2490 49),(R u49 Z2490 49)⟩,Z3689⟩,⟨⟨Z497,(R (R (R Z5338 u20 20) u84 84) u126 126),Z497,Z497⟩,⟨(R u93 Z1528 93),Z6392,(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R (R (R Z2680 u84 84) u100 100) u124 124),Z7756,(R (R (R Z2680 u84 84) u100 100) u124 124),(R (R (R Z2680 u84 84) u100 100) u124 124)⟩,Z4172⟩,⟨⟨(R u16 (R u15 Z778 15) 16),Z5502,(R u16 (R u15 Z778 15) 16),(R u16 (R u15 Z778 15) 16)⟩,⟨Z1833,(R Z6598 u64 64),Z1833,Z1833⟩,(R u60 Z3003 60),(R (R Z4795 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4990,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1200,(R (R Z5769 u100 100) u106 106),Z1200,Z1200⟩,⟨(R (R (R Z2289 u100 100) u106 106) u124 124),Z7131,(R (R (R Z2289 u100 100) u106 106) u124 124),(R (R (R Z2289 u100 100) u106 106) u124 124)⟩,Z3462⟩,⟨⟨Z332,(R Z5125 u126 126),Z332,Z332⟩,⟨Z1412,Z6078,Z1412,Z1412⟩,⟨(R u113 Z2521 113),Z7555,(R u113 Z2521 113),(R u113 Z2521 113)⟩,Z3794⟩,⟨⟨Z546,(R (R Z5362 u20 20) u84 84),Z546,Z546⟩,⟨(R u93 Z1581 93),(R Z6450 u88 88),(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨Z2796,(R Z7852 u64 64),Z2796,Z2796⟩,(R (R Z4298 u20 20) u84 84)⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R Z5545 u100 100),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R (R u103 (R Z2024 u101 101) 103) u104 104),Z6666,(R (R u103 (R Z2024 u101 101) 103) u104 104),(R (R u103 (R Z2024 u101 101) 103) u104 104)⟩,(R u60 Z3054 60),Z4825⟩⟩,⟨⟨⟨Z141,(R Z5037 u106 106),Z141,Z141⟩,⟨(R u29 Z1255 29),(R (R Z5852 u106 106) u126 126),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R u109 (R Z2328 u101 101) 109),Z7307,(R u109 (R Z2328 u101 101) 109),(R u109 (R Z2328 u101 101) 109)⟩,Z3538⟩,⟨⟨(R u16 Z367 16),(R Z5151 u100 100),(R u16 Z367 16),(R u16 Z367 16)⟩,⟨(R u29 Z1469 29),Z6156,(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R u113 Z2555 113),(R Z7654 u88 88),(R u113 Z2555 113),(R u113 Z2555 113)⟩,Z3874⟩,⟨⟨Z579,(R (R (R Z5399 u20 20) u84 84) u106 106),Z579,Z579⟩,⟨(R (R Z1658 u80 80) u88 88),(R (R Z6492 u64 64) u88 88),(R (R Z1658 u80 80) u88 88),(R (R Z1658 u80 80) u88 88)⟩,(R u40 Z2850 40),Z4736⟩,⟨⟨Z962,Z5602,Z962,Z962⟩,⟨Z2150,(R Z6794 u88 88),Z2150,Z2150⟩,(R u109 (R u93 Z3147 93) 109),Z4854⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4906,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1114,Z5659,Z1114,Z1114⟩,⟨Z2224,Z6864,Z2224,Z2224⟩,Z3299⟩,⟨⟨(R u65 Z232 65),(R (R Z5083 u20 20) u84 84),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1336,Z5994,Z1336,Z1336⟩,⟨(R u109 (R u103 Z2419 103) 109),(R Z7396 u64 64),(R u109 (R u103 Z2419 103) 109),(R u109 (R u103 Z2419 103) 109)⟩,Z3619⟩,⟨⟨Z459,(R (R Z5313 u20 20) u84 84),Z459,Z459⟩,⟨Z1500,(R Z6356 u88 88),Z1500,Z1500⟩,⟨(R u113 Z2614 113),Z7724,(R u113 Z2614 113),(R u113 Z2614 113)⟩,(R Z4044 u126 126)⟩,⟨⟨Z671,(R Z5441 u126 126),Z671,Z671⟩,⟨Z1821,Z6556,Z1821,Z1821⟩,Z2946,Z4763⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R (R Z4950 u20 20) u84 84) u126 126),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1161,(R Z5734 u106 106),Z1161,Z1161⟩,⟨Z2249,Z7082,Z2249,Z2249⟩,Z3355⟩,⟨⟨(R u102 Z288 102),Z5104,(R u102 Z288 102),(R u102 Z288 102)⟩,⟨Z1386,Z6030,Z1386,Z1386⟩,⟨(R u113 Z2508 113),Z7520,(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z3708⟩,⟨⟨(R Z508 u106 106),(R (R (R Z5345 u20 20) u84 84) u106 106),(R Z508 u106 106),(R Z508 u106 106)⟩,⟨(R u93 Z1534 93),Z6408,(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨Z2734,Z7776,Z2734,Z2734⟩,(R (R Z4254 u20 20) u84 84)⟩,⟨⟨(R u16 (R u15 Z782 15) 16),(R Z5519 u126 126),(R u16 (R u15 Z782 15) 16),(R u16 (R u15 Z782 15) 16)⟩,⟨(R u40 Z1837 40),Z6634,(R u40 Z1837 40),(R u40 Z1837 40)⟩,Z3018,Z4800⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4998,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z1209,(R Z5774 u100 100),Z1209,Z1209⟩,⟨(R (R (R Z2294 u100 100) u106 106) u124 124),Z7170,(R (R (R Z2294 u100 100) u106 106) u124 124),(R (R (R Z2294 u100 100) u106 106) u124 124)⟩,Z3488⟩,⟨⟨(R u103 Z345 103),(R Z5131 u106 106),(R u103 Z345 103),(R u103 Z345 103)⟩,⟨(R u60 Z1423 60),Z6090,(R u60 Z1423 60),(R u60 Z1423 60)⟩,⟨(R u49 Z2526 49),Z7585,(R u49 Z2526 49),(R u49 Z2526 49)⟩,Z3827⟩,⟨⟨Z558,(R (R Z5368 u20 20) u84 84),Z558,Z558⟩,⟨(R u93 Z1594 93),(R Z6458 u88 88),(R u93 Z1594 93),(R u93 Z1594 93)⟩,Z2822,Z4318⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R Z5571 u106 106),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u103 (R Z2029 u101 101) 103),(R Z6688 u64 64),(R u103 (R Z2029 u101 101) 103),(R u103 (R Z2029 u101 101) 103)⟩,(R u60 Z3061 60),(R Z4831 u106 106)⟩⟩,⟨⟨⟨(R Z164 u20 20),Z5043,(R Z164 u20 20),(R Z164 u20 20)⟩,⟨(R u93 Z1292 93),Z5954,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R u45 Z2333 45),Z7311,(R u45 Z2333 45),(R u45 Z2333 45)⟩,Z3547⟩,⟨⟨(R u40 (R u16 Z371 16) 40),(R Z5156 u100 100),(R u40 (R u16 Z371 16) 40),(R u40 (R u16 Z371 16) 40)⟩,⟨(R u29 (R Z1483 u13 13) 29),Z6192,(R u29 (R Z1483 u13 13) 29),(R u29 (R Z1483 u13 13) 29)⟩,⟨Z2575,(R Z7673 u88 88),Z2575,Z2575⟩,Z3878⟩,⟨⟨Z594,(R (R Z5404 u20 20) u84 84),Z594,Z594⟩,⟨(R u113 (R u65 Z1701 65) 113),Z6510,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,(R u40 Z2859 40),Z4740⟩,⟨⟨(R Z985 u84 84),Z5607,(R Z985 u84 84),(R Z985 u84 84)⟩,⟨Z2159,(R Z6820 u88 88),Z2159,Z2159⟩,(R Z3180 u64 64),(R (R Z4861 u100 100) u106 106)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),(R Z4867 u100 100),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u93 Z1070 93),(R (R Z5615 u100 100) u126 126),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z2198,Z6839,Z2198,Z2198⟩,(R Z3234 u64 64)⟩,⟨⟨Z178,(R Z5052 u126 126),Z178,Z178⟩,⟨Z1311,Z5966,Z1311,Z1311⟩,⟨(R u109 Z2359 109),(R Z7341 u88 88),(R u109 Z2359 109),(R u109 Z2359 109)⟩,Z3572⟩,⟨⟨(R (R Z402 u88 88) u104 104),(R Z5177 u106 106),(R (R Z402 u88 88) u104 104),(R (R Z402 u88 88) u104 104)⟩,⟨(R u93 Z1488 93),(R Z6246 u88 88),(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u49 Z2587 49),(R Z7678 u88 88),(R u49 Z2587 49),(R u49 Z2587 49)⟩,Z3883⟩,⟨⟨Z605,(R (R Z5411 u20 20) u84 84),Z605,Z605⟩,⟨(R Z1737 u38 38),Z6528,(R Z1737 u38 38),(R Z1737 u38 38)⟩,Z2877,Z4747⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4915,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1139,(R (R Z5670 u100 100) u126 126),Z1139,Z1139⟩,⟨Z2237,(R Z6877 u64 64),Z2237,Z2237⟩,(R (R Z3313 u124 124) u126 126)⟩,⟨⟨(R Z270 u38 38),Z5089,(R Z270 u38 38),(R Z270 u38 38)⟩,⟨Z1355,Z6008,Z1355,Z1355⟩,⟨Z2467,(R Z7501 u88 88),Z2467,Z2467⟩,Z3639⟩,⟨⟨Z478,(R (R Z5322 u20 20) u84 84),Z478,Z478⟩,⟨(R u29 Z1505 29),Z6376,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u60 Z2645 60),Z7735,(R u60 Z2645 60),(R u60 Z2645 60)⟩,(R (R Z4126 u20 20) u84 84)⟩,⟨⟨(R Z718 u80 80),Z5460,(R Z718 u80 80),(R Z718 u80 80)⟩,⟨Z1826,Z6576,Z1826,Z1826⟩,(R (R (R Z2993 u106 106) u124 124) u126 126),(R (R Z4786 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4962,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1190,Z5742,Z1190,Z1190⟩,⟨(R u60 Z2256 60),Z7088,(R u60 Z2256 60),(R u60 Z2256 60)⟩,Z3385⟩,⟨⟨(R u102 Z293 102),Z5114,(R u102 Z293 102),(R u102 Z293 102)⟩,⟨Z1404,Z6052,Z1404,Z1404⟩,⟨(R u113 Z2513 113),Z7532,(R u113 Z2513 113),(R u113 Z2513 113)⟩,Z3722⟩,⟨⟨(R u15 Z518 15),(R (R Z5352 u20 20) u84 84),(R u15 Z518 15),(R u15 Z518 15)⟩,⟨(R u29 Z1564 29),Z6424,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u102 Z2770 102),(R Z7795 u64 64),(R u102 Z2770 102),(R u102 Z2770 102)⟩,(R (R Z4270 u20 20) u84 84)⟩,⟨⟨(R u16 (R u15 Z787 15) 16),(R Z5535 u106 106),(R u16 (R u15 Z787 15) 16),(R u16 (R u15 Z787 15) 16)⟩,⟨(R (R u102 (R Z1972 u101 101) 102) u104 104),(R Z6652 u64 64),(R (R u102 (R Z1972 u101 101) 102) u104 104),(R (R u102 (R Z1972 u101 101) 102) u104 104)⟩,Z3044,(R Z4811 u126 126)⟩⟩,⟨⟨⟨(R u65 Z118 65),(R (R Z5014 u100 100) u106 106),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1217,(R (R Z5784 u100 100) u126 126),Z1217,Z1217⟩,⟨(R u109 Z2316 109),Z7254,(R u109 Z2316 109),(R u109 Z2316 109)⟩,Z3500⟩,⟨⟨(R u40 Z360 40),(R Z5141 u106 106),(R u40 Z360 40),(R u40 Z360 40)⟩,⟨Z1442,Z6130,Z1442,Z1442⟩,⟨(R u49 Z2532 49),(R Z7638 u88 88),(R u49 Z2532 49),(R u49 Z2532 49)⟩,Z3859⟩,⟨⟨(R Z564 u79 79),(R (R (R Z5376 u20 20) u84 84) u100 100),(R Z564 u79 79),(R Z564 u79 79)⟩,⟨Z1639,(R Z6472 u88 88),Z1639,Z1639⟩,(R u103 Z2832 103),(R Z4462 u126 126)⟩,⟨⟨(R Z930 u84 84),(R Z5588 u100 100),(R Z930 u84 84),(R Z930 u84 84)⟩,⟨(R u40 (R Z2055 u39 39) 40),Z6743,(R u40 (R Z2055 u39 39) 40),(R u40 (R Z2055 u39 39) 40)⟩,(R (R u60 Z3073 60) u64 64),Z4838⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4888 u106 106),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1095,(R Z5637 u106 106),Z1095,Z1095⟩,⟨Z2212,Z6846,Z2212,Z2212⟩,Z3244⟩,⟨⟨(R (R Z191 u84 84) u100 100),(R (R Z5074 u20 20) u84 84),(R (R Z191 u84 84) u100 100),(R (R Z191 u84 84) u100 100)⟩,⟨Z1322,Z5980,Z1322,Z1322⟩,⟨(R u45 (R u15 Z2386 15) 45),Z7363,(R u45 (R u15 Z2386 15) 45),(R u45 (R u15 Z2386 15) 45)⟩,Z3591⟩,⟨⟨Z406,Z5182,Z406,Z406⟩,⟨(R u93 Z1492 93),Z6270,(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u49 Z2591 49),(R (R Z7686 u64 64) u88 88),(R u49 Z2591 49),(R u49 Z2591 49)⟩,Z3976⟩,⟨⟨(R Z612 u80 80),(R Z5424 u106 106),(R Z612 u80 80),(R Z612 u80 80)⟩,⟨(R Z1788 u39 39),Z6542,(R Z1788 u39 39),(R Z1788 u39 39)⟩,(R (R Z2892 u88 88) u104 104),Z4753⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z4938 u20 20) u84 84),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R Z1144 u88 88),(R Z5700 u126 126),(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨Z2241,Z6918,Z2241,Z2241⟩,Z3333⟩,⟨⟨(R u102 Z277 102),(R Z5095 u106 106),(R u102 Z277 102),(R u102 Z277 102)⟩,⟨Z1359,Z6016,Z1359,Z1359⟩,⟨(R (R Z2485 u80 80) u104 104),(R Z7506 u88 88),(R (R Z2485 u80 80) u104 104),(R (R Z2485 u80 80) u104 104)⟩,Z3647⟩,⟨⟨Z488,(R (R (R Z5330 u20 20) u84 84) u100 100),Z488,Z488⟩,⟨(R u29 Z1509 29),Z6384,(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R (R Z2677 u84 84) u100 100),(R Z7740 u64 64),(R (R Z2677 u84 84) u100 100),(R (R Z2677 u84 84) u100 100)⟩,(R Z4150 u100 100)⟩,⟨⟨Z722,(R Z5489 u106 106),Z722,Z722⟩,⟨(R u40 Z1830 40),Z6584,(R u40 Z1830 40),(R u40 Z1830 40)⟩,(R (R (R Z2998 u106 106) u124 124) u126 126),(R (R (R Z4792 u20 20) u84 84) u106 106)⟩⟩,⟨⟨⟨(R u1 Z89 1),Z4978,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R Z1197 u88 88),Z5749,(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨(R u60 Z2262 60),Z7093,(R u60 Z2262 60),(R u60 Z2262 60)⟩,Z3452⟩,⟨⟨(R Z323 u39 39),Z5121,(R Z323 u39 39),(R Z323 u39 39)⟩,⟨Z1409,Z6064,Z1409,Z1409⟩,⟨(R u113 Z2517 113),Z7550,(R u113 Z2517 113),(R u113 Z2517 113)⟩,Z3767⟩,⟨⟨Z536,(R (R Z5358 u20 20) u84 84),Z536,Z536⟩,⟨(R u29 Z1568 29),Z6434,(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u102 Z2779 102),(R Z7836 u64 64),(R u102 Z2779 102),(R u102 Z2779 102)⟩,(R (R Z4290 u20 20) u84 84)⟩,⟨⟨(R u16 Z794 16),(R Z5540 u126 126),(R u16 Z794 16),(R u16 Z794 16)⟩,⟨(R u103 Z2021 103),Z6660,(R u103 Z2021 103),(R u103 Z2021 103)⟩,(R Z3049 u124 124),(R Z4819 u106 106)⟩⟩,⟨⟨⟨(R u65 Z128 65),(R (R Z5019 u100 100) u126 126),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R Z1226 u20 20),(R (R Z5845 u106 106) u126 126),(R Z1226 u20 20),(R Z1226 u20 20)⟩,⟨(R u109 Z2321 109),Z7280,(R u109 Z2321 109),(R u109 Z2321 109)⟩,Z3527⟩,⟨⟨(R u16 Z364 16),(R Z5146 u126 126),(R u16 Z364 16),(R u16 Z364 16)⟩,⟨(R Z1462 u124 124),Z6146,(R Z1462 u124 124),(R Z1462 u124 124)⟩,⟨(R u113 Z2552 113),(R Z7646 u88 88),(R u113 Z2552 113),(R u113 Z2552 113)⟩,Z3866⟩,⟨⟨(R u16 Z570 16),(R (R (R Z5381 u20 20) u84 84) u100 100),(R u16 Z570 16),(R u16 Z570 16)⟩,⟨(R Z1655 u80 80),(R Z6486 u88 88),(R Z1655 u80 80),(R Z1655 u80 80)⟩,(R u40 Z2843 40),Z4536⟩,⟨⟨Z936,Z5597,Z936,Z936⟩,⟨(R u109 Z2122 109),Z6770,(R u109 Z2122 109),(R u109 Z2122 109)⟩,(R (R u60 Z3078 60) u64 64),Z4848⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4900,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1107,(R Z5656 u106 106),Z1107,Z1107⟩,⟨Z2220,Z6853,Z2220,Z2220⟩,Z3261⟩,⟨⟨(R u1 Z195 1),(R (R (R Z5078 u20 20) u84 84) u100 100),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1330,Z5988,Z1330,Z1330⟩,⟨(R u109 Z2409 109),Z7381,(R u109 Z2409 109),(R u109 Z2409 109)⟩,Z3613⟩,⟨⟨(R u65 Z447 65),(R Z5188 u126 126),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u93 Z1496 93),Z6350,(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u113 Z2605 113),Z7694,(R u113 Z2605 113),(R u113 Z2605 113)⟩,Z3991⟩,⟨⟨(R u109 (R u93 Z654 93) 109),Z5432,(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨(R Z1815 u100 100),Z6550,(R Z1815 u100 100),(R Z1815 u100 100)⟩,(R u113 Z2934 113),Z4757⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R (R Z4945 u20 20) u84 84) u106 106),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1154,(R (R Z5715 u100 100) u126 126),Z1154,Z1154⟩,⟨(R u60 Z2245 60),Z7034,(R u60 Z2245 60),(R u60 Z2245 60)⟩,Z3351⟩,⟨⟨Z285,(R Z5100 u126 126),Z285,Z285⟩,⟨Z1370,Z6024,Z1370,Z1370⟩,⟨(R u49 Z2505 49),Z7513,(R u49 Z2505 49),(R u49 Z2505 49)⟩,Z3690⟩,⟨⟨Z499,(R (R Z5340 u20 20) u84 84),Z499,Z499⟩,⟨(R u93 Z1529 93),(R Z6400 u64 64),(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R u113 Z2708 113),Z7757,(R u113 Z2708 113),(R u113 Z2708 113)⟩,Z4176⟩,⟨⟨(R u16 (R u15 Z779 15) 16),(R Z5504 u126 126),(R u16 (R u15 Z779 15) 16),(R u16 (R u15 Z779 15) 16)⟩,⟨Z1834,(R Z6600 u64 64),Z1834,Z1834⟩,(R u60 Z3005 60),(R (R (R Z4797 u20 20) u84 84) u126 126)⟩⟩,⟨⟨⟨(R u1 Z100 1),(R Z4992 u100 100),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1203,(R (R Z5770 u100 100) u106 106),Z1203,Z1203⟩,⟨(R (R Z2291 u106 106) u124 124),Z7138,(R (R Z2291 u106 106) u124 124),(R (R Z2291 u106 106) u124 124)⟩,Z3463⟩,⟨⟨(R u103 Z333 103),Z5126,(R u103 Z333 103),(R u103 Z333 103)⟩,⟨Z1413,Z6080,Z1413,Z1413⟩,⟨Z2522,Z7558,Z2522,Z2522⟩,Z3799⟩,⟨⟨Z547,(R (R (R Z5363 u20 20) u84 84) u100 100),Z547,Z547⟩,⟨(R u93 Z1583 93),(R Z6452 u88 88),(R u93 Z1583 93),(R u93 Z1583 93)⟩,(R u103 Z2816 103),(R (R (R Z4306 u20 20) u84 84) u126 126)⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R (R Z5549 u100 100) u126 126),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R (R u103 (R Z2025 u101 101) 103) u104 104),Z6668,(R (R u103 (R Z2025 u101 101) 103) u104 104),(R (R u103 (R Z2025 u101 101) 103) u104 104)⟩,(R u60 Z3055 60),Z4826⟩⟩,⟨⟨⟨Z159,(R Z5038 u106 106),Z159,Z159⟩,⟨(R u93 Z1281 93),Z5853,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z2329,(R Z7308 u88 88),Z2329,Z2329⟩,Z3540⟩,⟨⟨(R u40 (R u16 Z368 16) 40),(R Z5152 u100 100),(R u40 (R u16 Z368 16) 40),(R u40 (R u16 Z368 16) 40)⟩,⟨(R u29 Z1470 29),(R Z6168 u64 64),(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u113 Z2556 113),(R Z7667 u88 88),(R u113 Z2556 113),(R u113 Z2556 113)⟩,Z3875⟩,⟨⟨Z580,(R (R (R (R Z5401 u20 20) u84 84) u106 106) u126 126),Z580,Z580⟩,⟨(R u49 (R u1 Z1669 1) 49),Z6496,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,(R u40 Z2852 40),Z4737⟩,⟨⟨Z979,Z5603,Z979,Z979⟩,⟨Z2151,Z6797,Z2151,Z2151⟩,(R u109 (R u93 Z3150 93) 109),Z4855⟩⟩⟩,⟨⟨⟨⟨(R u65 Z34 65),Z4907,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1116,Z5662,Z1116,Z1116⟩,⟨Z2225,Z6869,Z2225,Z2225⟩,Z3300⟩,⟨⟨(R Z244 u101 101),(R (R Z5084 u20 20) u84 84),(R Z244 u101 101),(R Z244 u101 101)⟩,⟨Z1347,Z5996,Z1347,Z1347⟩,⟨(R u109 Z2420 109),Z7490,(R u109 Z2420 109),(R u109 Z2420 109)⟩,Z3620⟩,⟨⟨Z466,(R (R Z5314 u20 20) u84 84),Z466,Z466⟩,⟨(R u29 Z1501 29),Z6360,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u113 Z2615 113),(R Z7726 u64 64),(R u113 Z2615 113),(R u113 Z2615 113)⟩,Z4048⟩,⟨⟨(R u16 Z682 16),Z5449,(R u16 Z682 16),(R u16 Z682 16)⟩,⟨Z1822,Z6564,Z1822,Z1822⟩,(R u60 Z2958 60),(R Z4766 u126 126)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z4951 u20 20) u84 84),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1167,(R (R Z5736 u106 106) u126 126),Z1167,Z1167⟩,⟨(R u60 Z2250 60),(R Z7083 u88 88),(R u60 Z2250 60),(R u60 Z2250 60)⟩,Z3357⟩,⟨⟨(R u102 Z289 102),(R Z5105 u100 100),(R u102 Z289 102),(R u102 Z289 102)⟩,⟨Z1394,Z6034,Z1394,Z1394⟩,⟨(R u113 Z2509 113),Z7522,(R u113 Z2509 113),(R u113 Z2509 113)⟩,Z3710⟩,⟨⟨(R Z509 u106 106),(R (R Z5346 u20 20) u84 84),(R Z509 u106 106),(R Z509 u106 106)⟩,⟨Z1553,Z6410,Z1553,Z1553⟩,⟨Z2743,Z7782,Z2743,Z2743⟩,(R (R Z4256 u20 20) u84 84)⟩,⟨⟨(R u16 (R u15 Z783 15) 16),Z5520,(R u16 (R u15 Z783 15) 16),(R u16 (R u15 Z783 15) 16)⟩,⟨(R u102 Z1967 102),Z6636,(R u102 Z1967 102),(R u102 Z1967 102)⟩,Z3037,Z4802⟩⟩,⟨⟨⟨(R u1 Z104 1),(R Z5002 u100 100),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1210,(R (R Z5777 u100 100) u126 126),Z1210,Z1210⟩,⟨(R u45 Z2297 45),Z7174,(R u45 Z2297 45),(R u45 Z2297 45)⟩,Z3489⟩,⟨⟨(R Z347 u79 79),Z5132,(R Z347 u79 79),(R Z347 u79 79)⟩,⟨(R u60 Z1426 60),Z6094,(R u60 Z1426 60),(R u60 Z1426 60)⟩,⟨(R u49 Z2528 49),Z7595,(R u49 Z2528 49),(R u49 Z2528 49)⟩,Z3829⟩,⟨⟨(R Z559 u79 79),(R (R Z5369 u20 20) u84 84),(R Z559 u79 79),(R Z559 u79 79)⟩,⟨(R Z1604 u79 79),(R Z6460 u88 88),(R Z1604 u79 79),(R Z1604 u79 79)⟩,(R u103 Z2823 103),Z4320⟩,⟨⟨Z883,Z5572,Z883,Z883⟩,⟨(R u40 Z2047 40),(R Z6700 u64 64),(R u40 Z2047 40),(R u40 Z2047 40)⟩,(R u60 Z3062 60),Z4833⟩⟩,⟨⟨⟨(R Z165 u20 20),(R Z5045 u126 126),(R Z165 u20 20),(R Z165 u20 20)⟩,⟨(R u93 Z1299 93),Z5956,(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨(R u45 Z2335 45),Z7313,(R u45 Z2335 45),(R u45 Z2335 45)⟩,Z3563⟩,⟨⟨(R u40 Z372 40),(R Z5172 u106 106),(R u40 Z372 40),(R u40 Z372 40)⟩,⟨(R u93 Z1484 93),Z6210,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u49 Z2576 49),(R Z7674 u88 88),(R u49 Z2576 49),(R u49 Z2576 49)⟩,Z3879⟩,⟨⟨Z595,(R (R (R Z5406 u20 20) u84 84) u126 126),Z595,Z595⟩,⟨(R u113 (R u65 Z1705 65) 113),Z6512,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,(R Z2862 u64 64),(R Z4741 u100 100)⟩,⟨⟨(R Z986 u84 84),(R (R Z5610 u100 100) u106 106),(R Z986 u84 84),(R Z986 u84 84)⟩,⟨Z2160,(R Z6823 u88 88),Z2160,Z2160⟩,(R Z3181 u64 64),(R Z4862 u100 100)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),(R Z4884 u106 106),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u93 Z1076 93),(R Z5616 u100 100),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z2199,Z6842,Z2199,Z2199⟩,(R Z3235 u64 64)⟩,⟨⟨(R Z188 u84 84),Z5053,(R Z188 u84 84),(R Z188 u84 84)⟩,⟨Z1315,Z5974,Z1315,Z1315⟩,⟨(R u109 (R u102 Z2364 102) 109),Z7346,(R u109 (R u102 Z2364 102) 109),(R u109 (R u102 Z2364 102) 109)⟩,Z3575⟩,⟨⟨(R (R (R Z403 u80 80) u88 88) u104 104),Z5178,(R (R (R Z403 u80 80) u88 88) u104 104),(R (R (R Z403 u80 80) u88 88) u104 104)⟩,⟨(R u93 Z1489 93),Z6254,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u49 Z2588 49),(R Z7679 u88 88),(R u49 Z2588 49),(R u49 Z2588 49)⟩,Z3884⟩,⟨⟨Z606,(R (R Z5414 u20 20) u84 84),Z606,Z606⟩,⟨(R u102 Z1757 102),(R Z6532 u64 64),(R u102 Z1757 102),(R u102 Z1757 102)⟩,(R (R Z2889 u88 88) u104 104),(R Z4749 u126 126)⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4916,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1140,(R Z5671 u100 100),Z1140,Z1140⟩,⟨Z2238,Z6881,Z2238,Z2238⟩,(R Z3314 u126 126)⟩,⟨⟨(R Z273 u38 38),Z5090,(R Z273 u38 38),(R Z273 u38 38)⟩,⟨Z1356,Z6010,Z1356,Z1356⟩,⟨Z2473,(R Z7502 u88 88),Z2473,Z2473⟩,Z3642⟩,⟨⟨Z479,(R (R Z5323 u20 20) u84 84),Z479,Z479⟩,⟨(R u29 Z1506 29),Z6378,(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R Z2651 u20 20),Z7736,(R Z2651 u20 20),(R Z2651 u20 20)⟩,Z4132⟩,⟨⟨(R Z719 u80 80),(R Z5462 u126 126),(R Z719 u80 80),(R Z719 u80 80)⟩,⟨Z1827,Z6578,Z1827,Z1827⟩,(R (R Z2994 u124 124) u126 126),(R (R Z4787 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4965,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1193,(R Z5745 u126 126),Z1193,Z1193⟩,⟨(R u60 Z2258 60),Z7089,(R u60 Z2258 60),(R u60 Z2258 60)⟩,Z3388⟩,⟨⟨Z294,Z5115,Z294,Z294⟩,⟨Z1406,(R Z6054 u88 88),Z1406,Z1406⟩,⟨(R u113 Z2514 113),Z7533,(R u113 Z2514 113),(R u113 Z2514 113)⟩,Z3729⟩,⟨⟨(R u15 Z519 15),(R (R (R Z5353 u20 20) u84 84) u100 100),(R u15 Z519 15),(R u15 Z519 15)⟩,⟨(R u29 (R u15 Z1565 15) 29),Z6426,(R u29 (R u15 Z1565 15) 29),(R u29 (R u15 Z1565 15) 29)⟩,⟨(R u102 Z2772 102),Z7818,(R u102 Z2772 102),(R u102 Z2772 102)⟩,(R (R (R Z4274 u20 20) u84 84) u100 100)⟩,⟨⟨(R u16 Z788 16),Z5536,(R u16 Z788 16),(R u16 Z788 16)⟩,⟨(R (R u102 (R Z1973 u101 101) 102) u104 104),Z6654,(R (R u102 (R Z1973 u101 101) 102) u104 104),(R (R u102 (R Z1973 u101 101) 102) u104 104)⟩,(R Z3046 u124 124),Z4812⟩⟩,⟨⟨⟨(R u65 Z125 65),(R Z5015 u100 100),(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1221,(R (R Z5788 u100 100) u126 126),Z1221,Z1221⟩,⟨(R u109 Z2317 109),Z7259,(R u109 Z2317 109),(R u109 Z2317 109)⟩,Z3501⟩,⟨⟨(R u16 Z361 16),Z5142,(R u16 Z361 16),(R u16 Z361 16)⟩,⟨Z1445,Z6132,Z1445,Z1445⟩,⟨(R u113 Z2549 113),(R Z7640 u88 88),(R u113 Z2549 113),(R u113 Z2549 113)⟩,Z3860⟩,⟨⟨Z565,(R (R (R Z5377 u20 20) u84 84) u100 100),Z565,Z565⟩,⟨Z1645,(R Z6474 u88 88),Z1645,Z1645⟩,(R u103 Z2833 103),(R Z4474 u100 100)⟩,⟨⟨(R Z932 u84 84),(R Z5591 u106 106),(R Z932 u84 84),(R Z932 u84 84)⟩,⟨Z2083,Z6755,Z2083,Z2083⟩,(R (R u60 Z3074 60) u64 64),(R Z4839 u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z4896 u126 126),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1096,(R Z5645 u126 126),Z1096,Z1096⟩,⟨Z2217,(R Z6847 u64 64),Z2217,Z2217⟩,Z3255⟩,⟨⟨(R (R Z192 u84 84) u100 100),(R (R Z5075 u20 20) u84 84),(R (R Z192 u84 84) u100 100),(R (R Z192 u84 84) u100 100)⟩,⟨Z1323,(R Z5982 u88 88),Z1323,Z1323⟩,⟨(R u45 Z2394 45),Z7364,(R u45 Z2394 45),(R u45 Z2394 45)⟩,Z3593⟩,⟨⟨(R u1 Z408 1),Z5183,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R u93 Z1493 93),Z6272,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u113 Z2602 113),(R (R Z7687 u64 64) u88 88),(R u113 Z2602 113),(R u113 Z2602 113)⟩,Z3980⟩,⟨⟨(R Z614 u80 80),Z5426,(R Z614 u80 80),(R Z614 u80 80)⟩,⟨Z1789,Z6544,Z1789,Z1789⟩,(R u113 Z2921 113),Z4754⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R Z4939 u20 20) u84 84),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R Z1145 u88 88),Z5701,(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨Z2242,Z6952,Z2242,Z2242⟩,Z3335⟩,⟨⟨Z281,Z5096,Z281,Z281⟩,⟨Z1360,Z6018,Z1360,Z1360⟩,⟨(R (R Z2486 u80 80) u104 104),(R Z7509 u88 88),(R (R Z2486 u80 80) u104 104),(R (R Z2486 u80 80) u104 104)⟩,Z3649⟩,⟨⟨Z491,(R (R Z5335 u20 20) u84 84),Z491,Z491⟩,⟨(R u29 Z1510 29),Z6386,(R u29 Z1510 29),(R u29 Z1510 29)⟩,⟨(R (R (R Z2678 u84 84) u100 100) u124 124),Z7748,(R (R (R Z2678 u84 84) u100 100) u124 124),(R (R (R Z2678 u84 84) u100 100) u124 124)⟩,(R Z4152 u100 100)⟩,⟨⟨(R u16 (R u15 Z729 15) 16),(R Z5490 u106 106),(R u16 (R u15 Z729 15) 16),(R u16 (R u15 Z729 15) 16)⟩,⟨(R u40 Z1831 40),Z6586,(R u40 Z1831 40),(R u40 Z1831 40)⟩,Z2999,(R (R Z4793 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u1 Z90 1),(R Z4981 u100 100),(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R Z1198 u88 88),(R Z5752 u126 126),(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨Z2264,(R Z7115 u88 88),Z2264,Z2264⟩,Z3456⟩,⟨⟨Z329,Z5122,Z329,Z329⟩,⟨Z1410,Z6066,Z1410,Z1410⟩,⟨(R u113 Z2518 113),Z7552,(R u113 Z2518 113),(R u113 Z2518 113)⟩,Z3774⟩,⟨⟨Z541,(R (R Z5359 u20 20) u84 84),Z541,Z541⟩,⟨(R u29 (R u15 Z1569 15) 29),Z6436,(R u29 (R u15 Z1569 15) 29),(R u29 (R u15 Z1569 15) 29)⟩,⟨(R Z2782 u126 126),Z7840,(R Z2782 u126 126),(R Z2782 u126 126)⟩,(R (R Z4294 u20 20) u84 84)⟩,⟨⟨(R u16 Z796 16),Z5541,(R u16 Z796 16),(R u16 Z796 16)⟩,⟨(R u103 Z2022 103),Z6662,(R u103 Z2022 103),(R u103 Z2022 103)⟩,(R Z3050 u124 124),Z4821⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z5020 u100 100),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R Z1227 u20 20),(R Z5846 u106 106),(R Z1227 u20 20),(R Z1227 u20 20)⟩,⟨(R u109 Z2323 109),Z7281,(R u109 Z2323 109),(R u109 Z2323 109)⟩,Z3528⟩,⟨⟨Z365,Z5147,Z365,Z365⟩,⟨(R (R Z1463 u84 84) u124 124),Z6148,(R (R Z1463 u84 84) u124 124),(R (R Z1463 u84 84) u124 124)⟩,⟨(R u113 Z2553 113),(R Z7650 u88 88),(R u113 Z2553 113),(R u113 Z2553 113)⟩,Z3868⟩,⟨⟨(R u16 Z572 16),(R (R (R Z5397 u20 20) u84 84) u106 106),(R u16 Z572 16),(R u16 Z572 16)⟩,⟨(R (R Z1656 u80 80) u88 88),(R Z6488 u88 88),(R (R Z1656 u80 80) u88 88),(R (R Z1656 u80 80) u88 88)⟩,(R u40 Z2846 40),Z4733⟩,⟨⟨(R Z959 u20 20),(R Z5598 u100 100),(R Z959 u20 20),(R Z959 u20 20)⟩,⟨(R u109 Z2128 109),Z6773,(R u109 Z2128 109),(R u109 Z2128 109)⟩,(R u45 (R u29 Z3115 29) 45),(R Z4849 u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z4903 u126 126),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1108,Z5657,Z1108,Z1108⟩,⟨Z2222,Z6854,Z2222,Z2222⟩,Z3263⟩,⟨⟨(R u65 Z221 65),(R (R (R Z5081 u20 20) u84 84) u106 106),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1332,Z5990,Z1332,Z1332⟩,⟨(R u109 (R u103 Z2410 103) 109),Z7386,(R u109 (R u103 Z2410 103) 109),(R u109 (R u103 Z2410 103) 109)⟩,Z3615⟩,⟨⟨(R u65 Z452 65),Z5189,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨(R u93 Z1497 93),Z6352,(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u113 Z2612 113),Z7695,(R u113 Z2612 113),(R u113 Z2612 113)⟩,Z3994⟩,⟨⟨(R u109 (R u93 Z663 93) 109),(R Z5433 u100 100),(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u40 Z1819 40),Z6552,(R u40 Z1819 40),(R u40 Z1819 40)⟩,(R u113 Z2939 113),(R Z4758 u100 100)⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z4946 u20 20) u84 84),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1155,(R Z5732 u106 106),Z1155,Z1155⟩,⟨Z2246,Z7039,Z2246,Z2246⟩,Z3352⟩,⟨⟨(R u102 Z286 102),Z5101,(R u102 Z286 102),(R u102 Z286 102)⟩,⟨Z1380,(R Z6026 u64 64),Z1380,Z1380⟩,⟨(R u113 Z2506 113),Z7515,(R u113 Z2506 113),(R u113 Z2506 113)⟩,Z3691⟩,⟨⟨Z502,(R (R Z5341 u20 20) u84 84),Z502,Z502⟩,⟨(R u93 Z1531 93),(R Z6402 u88 88),(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u113 Z2714 113),Z7764,(R u113 Z2714 113),(R u113 Z2714 113)⟩,(R Z4184 u126 126)⟩,⟨⟨(R u16 (R u15 Z780 15) 16),Z5510,(R u16 (R u15 Z780 15) 16),(R u16 (R u15 Z780 15) 16)⟩,⟨(R u40 Z1835 40),Z6630,(R u40 Z1835 40),(R u40 Z1835 40)⟩,(R u60 Z3006 60),(R (R Z4798 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u1 Z101 1),Z4996,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z1204,(R (R (R Z5772 u100 100) u106 106) u126 126),Z1204,Z1204⟩,⟨(R (R (R Z2292 u100 100) u106 106) u124 124),Z7139,(R (R (R Z2292 u100 100) u106 106) u124 124),(R (R (R Z2292 u100 100) u106 106) u124 124)⟩,Z3464⟩,⟨⟨(R u103 Z336 103),Z5127,(R u103 Z336 103),(R u103 Z336 103)⟩,⟨(R u60 Z1417 60),Z6082,(R u60 Z1417 60),(R u60 Z1417 60)⟩,⟨(R u49 Z2524 49),Z7564,(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3800⟩,⟨⟨Z548,(R (R (R Z5366 u20 20) u84 84) u106 106),Z548,Z548⟩,⟨(R u93 Z1590 93),(R Z6454 u88 88),(R u93 Z1590 93),(R u93 Z1590 93)⟩,(R u103 Z2819 103),(R (R Z4310 u20 20) u84 84)⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R Z5567 u106 106),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R (R u103 (R Z2026 u101 101) 103) u104 104),(R Z6672 u64 64),(R (R u103 (R Z2026 u101 101) 103) u104 104),(R (R u103 (R Z2026 u101 101) 103) u104 104)⟩,(R u60 Z3056 60),Z4827⟩⟩,⟨⟨⟨(R Z162 u20 20),(R Z5041 u106 106),(R Z162 u20 20),(R Z162 u20 20)⟩,⟨(R u93 Z1286 93),(R Z5855 u126 126),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R u45 Z2330 45),Z7309,(R u45 Z2330 45),(R u45 Z2330 45)⟩,Z3545⟩,⟨⟨(R u40 Z369 40),(R Z5153 u100 100),(R u40 Z369 40),(R u40 Z369 40)⟩,⟨(R u29 Z1473 29),Z6180,(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u113 Z2557 113),(R Z7670 u88 88),(R u113 Z2557 113),(R u113 Z2557 113)⟩,Z3876⟩,⟨⟨Z585,(R (R (R Z5402 u20 20) u84 84) u106 106),Z585,Z585⟩,⟨(R u49 (R u1 Z1675 1) 49),Z6500,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,Z2853,Z4738⟩,⟨⟨Z982,Z5604,Z982,Z982⟩,⟨Z2156,Z6812,Z2156,Z2156⟩,(R u109 (R u93 Z3151 93) 109),(R Z4857 u126 126)⟩⟩⟩,⟨⟨⟨⟨Z35,Z4910,Z35,Z35⟩,⟨Z1117,(R Z5666 u100 100),Z1117,Z1117⟩,⟨Z2229,Z6870,Z2229,Z2229⟩,Z3310⟩,⟨⟨Z247,(R (R (R Z5086 u20 20) u84 84) u126 126),Z247,Z247⟩,⟨Z1348,Z6002,Z1348,Z1348⟩,⟨(R u109 (R u103 Z2422 103) 109),Z7492,(R u109 (R u103 Z2422 103) 109),(R u109 (R u103 Z2422 103) 109)⟩,Z3633⟩,⟨⟨Z471,(R (R Z5316 u20 20) u84 84),Z471,Z471⟩,⟨(R u29 Z1502 29),Z6364,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u113 Z2616 113),Z7727,(R u113 Z2616 113),(R u113 Z2616 113)⟩,Z4052⟩,⟨⟨(R Z696 u13 13),(R Z5457 u106 106),(R Z696 u13 13),(R Z696 u13 13)⟩,⟨(R u40 Z1823 40),(R Z6566 u64 64),(R u40 Z1823 40),(R u40 Z1823 40)⟩,(R u60 Z2959 60),Z4767⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4956 u100 100),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1169,(R Z5737 u106 106),Z1169,Z1169⟩,⟨(R u60 Z2252 60),Z7084,(R u60 Z2252 60),(R u60 Z2252 60)⟩,Z3359⟩,⟨⟨Z290,(R Z5108 u106 106),Z290,Z290⟩,⟨Z1395,Z6038,Z1395,Z1395⟩,⟨(R u113 Z2510 113),Z7524,(R u113 Z2510 113),(R u113 Z2510 113)⟩,Z3715⟩,⟨⟨(R Z510 u106 106),(R (R Z5347 u20 20) u84 84),(R Z510 u106 106),(R Z510 u106 106)⟩,⟨(R u29 Z1555 29),Z6412,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨Z2749,Z7784,Z2749,Z2749⟩,(R (R Z4258 u20 20) u84 84)⟩,⟨⟨(R u16 (R u15 Z784 15) 16),(R Z5522 u100 100),(R u16 (R u15 Z784 15) 16),(R u16 (R u15 Z784 15) 16)⟩,⟨(R u102 Z1968 102),Z6640,(R u102 Z1968 102),(R u102 Z1968 102)⟩,Z3038,(R Z4803 u100 100)⟩⟩,⟨⟨⟨(R u65 Z115 65),Z5007,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1211,(R Z5779 u100 100),Z1211,Z1211⟩,⟨(R u45 Z2298 45),Z7208,(R u45 Z2298 45),(R u45 Z2298 45)⟩,Z3491⟩,⟨⟨Z353,(R Z5136 u126 126),Z353,Z353⟩,⟨(R u60 Z1429 60),Z6114,(R u60 Z1429 60),(R u60 Z1429 60)⟩,⟨(R u49 Z2529 49),Z7599,(R u49 Z2529 49),(R u49 Z2529 49)⟩,Z3830⟩,⟨⟨(R Z560 u79 79),(R (R (R Z5371 u20 20) u84 84) u126 126),(R Z560 u79 79),(R Z560 u79 79)⟩,⟨Z1606,(R Z6466 u88 88),Z1606,Z1606⟩,(R u103 Z2827 103),Z4354⟩,⟨⟨(R Z906 u20 20),(R Z5579 u126 126),(R Z906 u20 20),(R Z906 u20 20)⟩,⟨(R u40 Z2049 40),Z6704,(R u40 Z2049 40),(R u40 Z2049 40)⟩,(R u60 Z3066 60),Z4834⟩⟩,⟨⟨⟨(R Z166 u20 20),Z5046,(R Z166 u20 20),(R Z166 u20 20)⟩,⟨Z1304,Z5958,Z1304,Z1304⟩,⟨(R u45 Z2336 45),Z7314,(R u45 Z2336 45),(R u45 Z2336 45)⟩,Z3564⟩,⟨⟨(R u40 (R u16 Z373 16) 40),(R Z5173 u106 106),(R u40 (R u16 Z373 16) 40),(R u40 (R u16 Z373 16) 40)⟩,⟨(R u93 Z1485 93),Z6212,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u49 Z2577 49),(R Z7675 u88 88),(R u49 Z2577 49),(R u49 Z2577 49)⟩,Z3880⟩,⟨⟨Z599,(R (R Z5407 u20 20) u84 84),Z599,Z599⟩,⟨Z1712,Z6516,Z1712,Z1712⟩,Z2867,(R Z4744 u106 106)⟩,⟨⟨Z988,(R Z5611 u100 100),Z988,Z988⟩,⟨Z2162,(R Z6826 u88 88),Z2162,Z2162⟩,(R Z3182 u64 64),(R Z4863 u100 100)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p21081 ok21081)
