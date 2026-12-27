import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1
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
private def s37301 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3211569) (lf 675616913140924428) (lf 57349)) (node (lf 8191210140077751713934) (lf 112163272900684) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 4228309039) (lf 109962706092076) (lf 4228309039) (lf 4228309039)) (node (lf 8929278100447367282850) (lf 1044920335097200652) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 9739988966106397196292) (lf 3285391) (lf 1098959680723877908) (lf 9739988966106397196292)) (node (lf 33538393350157) (lf 9297933711458680799248) (lf 33538393350157) (lf 33538393350157)) (node (lf 4899528713) (lf 7379517379178834346028) (lf 4899528713) (lf 4899528713)) (node (lf 68727060930667) (lf 1107970730551590934) (lf 68727060930667) (lf 68727060930667))) (node (node (lf 711647915559436422) (lf 864780748853870616) (lf 1153055656032239652) (lf 711647915559436422)) (node (lf 8929043885775664726162) (lf 123155503644696) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 6510190609) (lf 8265006135112823734324) (lf 6510190609) (lf 6510190609)) (node (lf 16577896691) (lf 138005219033136) (lf 16577896691) (lf 16577896691))) (node (node (lf 10256524826167014998022) (lf 864785697394393132) (lf 1153049060304551992) (lf 10256524826167014998022)) (node (lf 35737953558581) (lf 95668115193886) (lf 35737953558581) (lf 35737953558581)) (node (lf 1827027) (lf 9298239987019668127816) (lf 1827027) (lf 1827027)) (node (lf 141304224686305) (lf 1130537662458789992) (lf 141304224686305) (lf 141304224686305)))) (node (node (node (lf 1335435) (lf 3522875) (lf 8560117989505461846028) (lf 1335435)) (node (lf 303139) (lf 1135039055815114819) (lf 303139) (lf 303139)) (node (lf 141300197728441) (lf 116560312827956) (lf 141300197728441) (lf 141300197728441)) (node (lf 16443613413) (lf 1130494775464869902) (lf 16443613413) (lf 16443613413))) (node (node (lf 900803497552822404) (lf 3506557) (lf 9003083046053221351444) (lf 900803497552822404)) (node (lf 1062952877763625100) (lf 7527091316375616405520) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 128106595147913) (lf 8265060173910305767468) (lf 128106595147913) (lf 128106595147913)) (node (lf 132507057627309) (lf 1062939682415673380) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 1140957193) (lf 1135014318682636312) (lf 1062950674377408560) (lf 1140957193)) (node (lf 103916265447589) (lf 7379481339386699038744) (lf 103916265447589) (lf 103916265447589)) (node (lf 48933972369429) (lf 9298239976024551850036) (lf 48933972369429) (lf 48933972369429)) (node (lf 134705544077493) (lf 1130538758749208632) (lf 134705544077493) (lf 134705544077493))) (node (node (lf 12282159251) (lf 918841538044854318) (lf 8781713136357328388164) (lf 12282159251)) (node (lf 864792845495992472) (lf 7822194193255813709854) (lf 864792845495992472) (lf 864792845495992472)) (node (lf 761941) (lf 1130481580922486792) (lf 761941) (lf 761941)) (node (lf 3482023) (lf 140754334629998) (lf 3482023) (lf 3482023)))) (node (node (node (lf 11074084997) (lf 3293511) (lf 1153056753933271052) (lf 11074084997)) (node (lf 1026919682631049378) (lf 6346391609265000529936) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 46734412161093) (lf 13422411848) (lf 46734412161093) (lf 46734412161093)) (node (lf 6912794663) (lf 1107970730014720014) (lf 6912794663) (lf 6912794663))) (node (node (lf 5167751181) (lf 774708755769425936) (lf 8560181045397803286550) (lf 5167751181)) (node (lf 131403384971407) (lf 7822338300747308433424) (lf 131403384971407) (lf 131403384971407)) (node (lf 5167947789) (lf 819750794927980590) (lf 5167947789) (lf 5167947789)) (node (lf 7449927727) (lf 1130512369261789222) (lf 7449927727) (lf 7449927727))) (node (node (lf 9731932296) (lf 107212987547678) (lf 1071984262045827120) (lf 9731932296)) (node (lf 31339772796967) (lf 7379517368183718068248) (lf 31339772796967) (lf 31339772796967)) (node (lf 134704470204565) (lf 8265096208204882935862) (lf 134704470204565) (lf 134704470204565)) (node (lf 7986913337) (lf 1130538759554515012) (lf 7986913337) (lf 7986913337))) (node (node (lf 1677893641) (lf 1135007172595253302) (lf 140753863868504) (lf 1677893641)) (node (lf 1564843) (lf 7822230222052832739358) (lf 1564843) (lf 1564843)) (node (lf 15101321375) (lf 85221278679048) (lf 15101321375) (lf 15101321375)) (node (lf 3162391) (lf 8707538817509052563464) (lf 3162391) (lf 3162391)))) (node (node (node (lf 4764852231) (lf 3440987) (lf 8560181040999756775438) (lf 4764852231)) (node (lf 3154485291) (lf 112159850332176) (lf 3154485291) (lf 3154485291)) (node (lf 8412670172895966150788) (lf 138552693194836) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 132506789388489) (lf 1130533258775068692) (lf 132506789388489) (lf 132506789388489))) (node (node (lf 25840603766799) (lf 1008895936393117712) (lf 1098968476816900132) (lf 25840603766799)) (node (lf 62126769446957) (lf 7379409281792660979736) (lf 62126769446957) (lf 62126769446957)) (node (lf 7449731087) (lf 8855355985369596788782) (lf 7449731087) (lf 7449731087)) (node (lf 62129856913457) (lf 138001057775664) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 99516071190675) (lf 13423370312) (lf 8781532985775163473976) (lf 99516071190675)) (node (lf 135802505339063) (lf 9298059816646293913624) (lf 135802505339063) (lf 135802505339063)) (node (lf 6510288981) (lf 1135012667535769664) (lf 6510288981) (lf 6510288981)) (node (lf 1711436585663037532) (lf 140754334302278) (lf 1711436585663037532) (lf 1711436585663037532))) (node (node (lf 828746454143238280) (lf 918844280247222307) (lf 1153056760509939822) (lf 828746454143238280)) (node (lf 499765) (lf 7822338308443889827870) (lf 499765) (lf 499765)) (node (lf 106994141370981130044981282) (lf 1130484879725854732) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3309861) (lf 8560172030501967134728) (lf 3309861) (lf 3309861))))) (node (node (node (node (lf 155659) (lf 3391797) (lf 738667310608580620) (lf 155659)) (node (lf 794655) (lf 1080976073842098252) (lf 794655) (lf 794655)) (node (lf 516143) (lf 131952938975276) (lf 516143) (lf 516143)) (node (lf 7047258181) (lf 1071941932861472780) (lf 7047258181) (lf 7047258181))) (node (node (lf 9740205143287027277830) (lf 3252619) (lf 7305793440084505690132) (lf 9740205143287027277830)) (node (lf 90673421238059478307651596) (lf 7527055287578597376016) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 5973286981) (lf 7527136367765052981292) (lf 5973286981) (lf 5973286981)) (node (lf 59930162339885) (lf 1130494776941264932) (lf 59930162339885) (lf 59930162339885))) (node (node (lf 783713206178758790) (lf 900827138058944536) (lf 882796792335859750) (lf 783713206178758790)) (node (lf 29140480991253) (lf 6641602569237720039448) (lf 29140480991253) (lf 29140480991253)) (node (lf 7584096273) (lf 7822320306140008218676) (lf 7584096273) (lf 7584096273)) (node (lf 16577880243) (lf 1130511270958104632) (lf 16577880243) (lf 16577880243))) (node (node (lf 10256632915856606773254) (lf 94568939372588) (lf 9003083065844430651448) (lf 10256632915856606773254)) (node (lf 4362543159) (lf 109961766567966) (lf 4362543159) (lf 4362543159)) (node (lf 1728715) (lf 8855392030659290234956) (lf 1728715) (lf 1728715)) (node (lf 141304157569248) (lf 140754334580840) (lf 141304157569248) (lf 141304157569248)))) (node (node (node (lf 1089541) (lf 3522881) (lf 8560172032700990390284) (lf 1089541)) (node (lf 1368227) (lf 6420151563962208682000) (lf 1368227) (lf 1368227)) (node (lf 140750441922748) (lf 109963377180726) (lf 140750441922748) (lf 140750441922748)) (node (lf 16443547813) (lf 1130511268139532302) (lf 16443547813) (lf 16443547813))) (node (node (lf 1006739467) (lf 3408255) (lf 6789149499130388987926) (lf 1006739467)) (node (lf 61026184060967) (lf 7527136352371890192400) (lf 61026184060967) (lf 61026184060967)) (node (lf 1044945627757707400) (lf 1080958476085739564) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 9298240007368016167116) (lf 1098968479434702884) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 139277) (lf 810734798842003486) (lf 891820483057057840) (lf 139277)) (node (lf 134702591025317) (lf 8264925054926368129048) (lf 134702591025317) (lf 134702591025317)) (node (lf 64327403610181) (lf 7822284278442500816950) (lf 64327403610181) (lf 64327403610181)) (node (lf 1103514964915290292) (lf 1130512371275055172) (lf 1103514964915290292) (lf 1103514964915290292))) (node (node (lf 12282159239) (lf 1008901984982138926) (lf 1098987168514900038) (lf 12282159239)) (node (lf 499763) (lf 6641611579735509680158) (lf 499763) (lf 499763)) (node (lf 15101305045) (lf 738675560167014408) (lf 15101305045) (lf 15101305045)) (node (lf 3178761) (lf 140754334695542) (lf 3178761) (lf 3178761)))) (node (node (node (lf 13221601413) (lf 3457359) (lf 8781388847497343172622) (lf 13221601413)) (node (lf 1368103) (lf 7526983229984559317008) (lf 1368103) (lf 1368103)) (node (lf 97926681115941660810297348) (lf 138551887888456) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 15638257831) (lf 747682760227078164) (lf 15638257831) (lf 15638257831))) (node (node (lf 112711552835723) (lf 878301992559493136) (lf 8707908120375079010326) (lf 112711552835723)) (node (lf 1071961176664260774) (lf 1080943082922950672) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 130306960629957) (lf 864786791201767470) (lf 130306960629957) (lf 130306960629957)) (node (lf 132507192058031) (lf 1130531060959739942) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 12013707411) (lf 1008913529518686238) (lf 1071986461069115440) (lf 12013707411)) (node (lf 30239992635415) (lf 8855256894083166552088) (lf 30239992635415) (lf 30239992635415)) (node (lf 1098995421161226388) (lf 900825483825446976) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 7852597337) (lf 138001997561926) (lf 7852597337) (lf 7852597337))) (node (node (lf 48929945329673) (lf 918841539252813888) (lf 9076861061328427384936) (lf 48929945329673)) (node (lf 1466523) (lf 7527091324072197799966) (lf 1466523) (lf 1466523)) (node (lf 794713) (lf 1062934733338279944) (lf 794713) (lf 794713)) (node (lf 3440925) (lf 8707601867903835865096) (lf 3440925) (lf 3440925)))) (node (node (node (lf 9597689991) (lf 3514795) (lf 9003056021156922195982) (lf 9597689991)) (node (lf 11611234443) (lf 131951059927056) (lf 11611234443) (lf 11611234443)) (node (lf 98531217785703672605851654) (lf 7084333445201925619756) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 128108541542600) (lf 1130537656821645332) (lf 128108541542600) (lf 128108541542600))) (node (node (lf 43433863667727) (lf 1135014318145765392) (lf 8560172045895129923620) (lf 43433863667727)) (node (lf 11216124826914795126800) (lf 8264852997332330070040) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 6510207053) (lf 1080959575597367342) (lf 6510207053) (lf 6510207053)) (node (lf 7584194609) (lf 138001997414448) (lf 7584194609) (lf 7584194609))) (node (node (lf 117110136316053) (lf 1335374) (lf 891813887195267128) (lf 117110136316053)) (node (lf 100617327796375) (lf 8855355973274968883224) (lf 100617327796375) (lf 100617327796375)) (node (lf 6510288921) (lf 9298167925027583557696) (lf 6510288921) (lf 6510288921)) (node (lf 14020088509751603462204) (lf 138004547862616) (lf 14020088509751603462204) (lf 14020088509751603462204))) (node (node (lf 1269907) (lf 109956397858883) (lf 1269907) (lf 1269907)) (node (lf 1024061) (lf 954849988058923038) (lf 1024061) (lf 1024061)) (node (lf 1876163) (lf 747682759690207244) (lf 1876163) (lf 1876163)) (node (lf 3227943) (lf 891787498916200456) (lf 3227943) (lf 3227943))))) (node (node (node (node (lf 1204357) (lf 3408183) (lf 76971719917580) (lf 1204357)) (node (lf 204817) (lf 131954482479182) (lf 204817) (lf 204817)) (node (lf 12953575583) (lf 109962840309806) (lf 12953575583) (lf 12953575583)) (node (lf 7315693605) (lf 1107970729880502284) (lf 7315693605) (lf 7315693605))) (node (node (lf 110511187370119) (lf 3449251) (lf 9002902902068126203924) (lf 110511187370119)) (node (lf 103915460010125) (lf 7084360451406527102992) (lf 103915460010125) (lf 103915460010125)) (node (lf 48933166948361) (lf 8855301941074556616748) (lf 48933166948361) (lf 48933166948361)) (node (lf 132507057873101) (lf 882795697320525860) (lf 132507057873101) (lf 132507057873101))) (node (node (lf 26939175854093) (lf 954852741401444376) (lf 8560181054193896308774) (lf 26939175854093)) (node (lf 93089501971846011145191444) (lf 7527046284777389129752) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 12396716473472877395984) (lf 8855355988668131672116) (lf 12396716473472877395984) (lf 12396716473472877395984)) (node (lf 8389566549) (lf 138001058037816) (lf 8389566549) (lf 8389566549))) (node (node (lf 87421443301511) (lf 1008913530458210348) (lf 9002902928456405270596) (lf 87421443301511)) (node (lf 3825639449) (lf 123155906297886) (lf 3825639449) (lf 3825639449)) (node (lf 1663131) (lf 1008922871206674510) (lf 1663131) (lf 1663131)) (node (lf 141303352131776) (lf 1130537662727225452) (lf 141303352131776) (lf 141303352131776)))) (node (node (node (lf 4630585349) (lf 3227973) (lf 1098955282677694476) (lf 4630585349)) (node (lf 29140078338053) (lf 7379382255796850196496) (lf 29140078338053) (lf 29140078338053)) (node (lf 581699) (lf 109964048269376) (lf 581699) (lf 581699)) (node (lf 7449944167) (lf 137998239465486) (lf 7449944167) (lf 7449944167))) (node (node (lf 11476787339) (lf 3539327) (lf 1071939182068629526) (lf 11476787339)) (node (lf 61026049777679) (lf 8855301925681393827856) (lf 61026049777679) (lf 61026049777679)) (node (lf 1663051) (lf 7084360467899201519662) (lf 1663051) (lf 1663051)) (node (lf 9298226494919463764140) (lf 140748495478820) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 3288473609) (lf 878301993499017246) (lf 1098986069003108400) (lf 3288473609)) (node (lf 134702322458773) (lf 7379508360984463310872) (lf 134702322458773) (lf 134702322458773)) (node (lf 64327135043605) (lf 900819986267308086) (lf 64327135043605) (lf 64327135043605)) (node (lf 974963) (lf 1130531062973005892) (lf 974963) (lf 974963))) (node (node (lf 13745439023113) (lf 98966985883700) (lf 1062977062656868440) (lf 13745439023113)) (node (lf 417835) (lf 783713201815928862) (lf 417835) (lf 417835)) (node (lf 16980353237) (lf 85221278351368) (lf 16980353237) (lf 16980353237)) (node (lf 3293449) (lf 639585919782993928) (lf 3293449) (lf 3293449)))) (node (node (node (lf 7231862348606289805445) (lf 3391829) (lf 7231952417295469838350) (lf 7231862348606289805445)) (node (lf 10847144912192639614982) (lf 8855148803294062952464) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 117111478853765) (lf 131955086458956) (lf 117111478853765) (lf 117111478853765)) (node (lf 16577781959) (lf 1130511268542185492) (lf 16577781959) (lf 16577781959))) (node (node (lf 112711552835717) (lf 900827137522073616) (lf 8707610890496253411364) (lf 112711552835717)) (node (lf 8781505959233624260750) (lf 8855446040869469945872) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 1062962225558880396) (lf 7527172397661583638574) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 131957436268718) (lf 1130534359494672422) (lf 131957436268718) (lf 131957436268718))) (node (node (lf 1220629) (lf 1135014319085289502) (lf 1099009158747635760) (lf 1220629)) (node (lf 93696104730989123407855654) (lf 864774696573861912) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 16577716423) (lf 9298059838636526469184) (lf 16577716423) (lf 16577716423)) (node (lf 1693418338862825560) (lf 1130533262130511942) (lf 1693418338862825560) (lf 1693418338862825560))) (node (node (lf 48932092846089) (lf 954868679756505152) (lf 9076897090125446414440) (lf 48932092846089)) (node (lf 2056347) (lf 9297978755151535980574) (lf 2056347) (lf 2056347)) (node (lf 140752589668572) (lf 1098963530357309448) (lf 140752589668572) (lf 140752589668572)) (node (lf 3359007) (lf 74772696662024) (lf 3359007) (lf 3359007)))) (node (node (node (lf 10134610055) (lf 3228009) (lf 8707538824106122330132) (lf 10134610055)) (node (lf 15771984011) (lf 6715389541134645952528) (lf 15771984011) (lf 15771984011)) (node (lf 1035937878814244998) (lf 8264925065921484406828) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 16040960235) (lf 85222217875478) (lf 16040960235) (lf 16040960235))) (node (node (lf 87420906365067) (lf 10939990040) (lf 9002902910864219226148) (lf 87420906365067)) (node (lf 3691421747) (lf 95667712540696) (lf 3691421747) (lf 3691421747)) (node (lf 7583948873) (lf 8855446057362144362542) (lf 7583948873) (lf 7583948873)) (node (lf 141303419363565) (lf 138004279394352) (lf 141303419363565) (lf 141303419363565))) (node (node (lf 954862087250813074) (lf 15033720928) (lf 1044936275599753272) (lf 954862087250813074)) (node (lf 135801968320663) (lf 1080947480969461784) (lf 135801968320663) (lf 135801968320663)) (node (lf 778323) (lf 8855355999663247949896) (lf 778323) (lf 778323)) (node (lf 9445872513900345000124) (lf 138005219033176) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 1302559) (lf 1008916280780783688) (lf 1302559) (lf 1302559)) (node (lf 12685058221) (lf 8265096195010743402526) (lf 12685058221) (lf 12685058221)) (node (lf 1892547) (lf 828747552983023628) (lf 1892547) (lf 1892547)) (node (lf 3375405) (lf 1062924286098604040) (lf 3375405) (lf 3375405))))) (node (node (node (node (lf 1204359) (lf 3391803) (lf 1107962482066325516) (lf 1204359)) (node (lf 794641) (lf 1080980466318344259) (lf 794641) (lf 794641)) (node (lf 1581121) (lf 131953073193006) (lf 1581121) (lf 1581121)) (node (lf 15906709733) (lf 698139315632504846) (lf 15906709733) (lf 15906709733))) (node (node (lf 110511187435657) (lf 3391869) (lf 9003056024455457079316) (lf 110511187435657)) (node (lf 1062952877763674276) (lf 8855247882485865283600) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 7047028745) (lf 8265042159511796252716) (lf 7047028745) (lf 7047028745)) (node (lf 132507057823949) (lf 90170356072484) (lf 132507057823949) (lf 132507057823949))) (node (node (lf 1140973577) (lf 1008913529116033048) (lf 9076861025044543668262) (lf 1140973577)) (node (lf 93091568025198314593222676) (lf 8855211858086892765208) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 14295916691) (lf 8265096207105371308084) (lf 14295916691) (lf 14295916691)) (node (lf 139104664576181) (lf 1130533261190987832) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 10268893319) (lf 864786796906020910) (lf 1098986069003272260) (lf 10268893319)) (node (lf 101717107974297) (lf 6641602572536254922782) (lf 101717107974297) (lf 101717107974297)) (node (lf 8389402717) (lf 9298240000213807661152) (lf 8389402717) (lf 8389402717)) (node (lf 3219847) (lf 1130537662861443182) (lf 3219847) (lf 3219847)))) (node (node (node (lf 4630683653) (lf 3162439) (lf 9003074034455920082956) (lf 4630683653)) (node (lf 10773348927598900822020) (lf 8264825971336519286800) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 1630403) (lf 123158187999296) (lf 1630403) (lf 1630403)) (node (lf 7449927751) (lf 1130533258372415502) (lf 7449927751) (lf 7449927751))) (node (node (lf 1155085) (lf 711647910458277904) (lf 8560117995003019984918) (lf 1155085)) (node (lf 91277957943850287122137102) (lf 8265042144118633463824) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 15772246155) (lf 8855247898978539700270) (lf 15772246155) (lf 15772246155)) (node (lf 7584211023) (lf 1130504672680280102) (lf 7584211023) (lf 7584211023))) (node (node (lf 79724123619464) (lf 918821190502998046) (lf 129749620555824) (lf 79724123619464)) (node (lf 9002839869819446395028) (lf 8264952076524132401176) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 102762974726246480931749908) (lf 9298059833138968330294) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 16577781943) (lf 1130534361507938372) (lf 16577781943) (lf 16577781943))) (node (node (lf 5972893719) (lf 864791194952532022) (lf 140753058463832) (lf 5972893719)) (node (lf 1548459) (lf 9297942726354516951070) (lf 1548459) (lf 1548459)) (node (lf 778319) (lf 882790748243132424) (lf 778319) (lf 778319)) (node (lf 3162383) (lf 666607517547266056) (lf 3162383) (lf 3162383)))) (node (node (node (lf 2617319431) (lf 3277145) (lf 7305793436785970806798) (lf 2617319431)) (node (lf 1035923583015338118) (lf 98965710602256) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 8412670172896167502018) (lf 16107044942) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 1908841) (lf 137998642118676) (lf 1908841) (lf 1908841))) (node (node (lf 918828891648401546) (lf 79170072240144) (lf 90165859450916) (lf 918828891648401546)) (node (lf 35737416622097) (lf 6346391613663047041048) (lf 35737416622097) (lf 35737416622097)) (node (lf 5302214727) (lf 8855337970971087274030) (lf 5302214727) (lf 5302214727)) (node (lf 62129856946281) (lf 1130538757541249062) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 46732801155093) (lf 12080930868) (lf 7305793459875714990136) (lf 46732801155093)) (node (lf 101717107957927) (lf 900803493592891416) (lf 101717107957927) (lf 101717107957927)) (node (lf 135254830104726) (lf 8855355995265201438784) (lf 135254830104726) (lf 135254830104726)) (node (lf 2072827) (lf 1130537660177088582) (lf 2072827) (lf 2072827))) (node (node (lf 101715094446217) (lf 1080969471201927232) (lf 9076870070726705397868) (lf 101715094446217)) (node (lf 4362575917) (lf 7822284265248361283614) (lf 4362575917) (lf 4362575917)) (node (lf 876645) (lf 140747891343368) (lf 876645) (lf 876645)) (node (lf 3244321) (lf 1107960283043069960) (lf 3244321) (lf 3244321)))) (node (node (node (lf 13355901063) (lf 3244397) (lf 882786895388868628) (lf 13355901063)) (node (lf 26941055131661) (lf 774698305979777040) (lf 26941055131661) (lf 26941055131661)) (node (lf 57729259987013) (lf 7822230229749414133804) (lf 57729259987013) (lf 57729259987013)) (node (lf 16040943787) (lf 1044920335768289302) (lf 16040943787) (lf 16040943787))) (node (node (lf 96217938927759) (lf 878297595049787416) (lf 8707908128071660404772) (lf 96217938927759)) (node (lf 16308936883) (lf 109961363914776) (lf 16308936883) (lf 16308936883)) (node (lf 6510190665) (lf 8855256909476329340980) (lf 6510190665) (lf 6510190665)) (node (lf 140753663541484) (lf 138004682096688) (lf 140753663541484) (lf 140753663541484))) (node (node (lf 1237015) (lf 16107724912) (lf 8707908139066776682552) (lf 1237015)) (node (lf 9076626847213796245654) (lf 8855446045267516456984) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 1810643) (lf 8855392028460266979400) (lf 1810643) (lf 1810643)) (node (lf 210014640652350) (lf 1130533264412213352) (lf 210014640652350) (lf 210014640652350))) (node (node (lf 855771350710796430) (lf 1135017065582231619) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 1564735) (lf 9298167906335885885470) (lf 1564735) (lf 1564735)) (node (lf 1925283) (lf 891797947766325260) (lf 1925283) (lf 1925283)) (node (lf 3408175) (lf 9003074032256896827400) (lf 3408175) (lf 3408175)))))) (node (node (node (node (node (lf 90119) (lf 3244337) (lf 6789077436038792790028) (lf 90119)) (node (lf 253977) (lf 954875276826345539) (lf 253977) (lf 253977)) (node (lf 4228309023) (lf 112161729380396) (lf 4228309023) (lf 4228309023)) (node (lf 1876069) (lf 1130531059214909452) (lf 1876069) (lf 1876069))) (node (node (lf 79791760533807327459983364) (lf 3309935) (lf 828743701202665492) (lf 79791760533807327459983364)) (node (lf 59926672416781) (lf 6641611572038928285712) (lf 59926672416781) (lf 59926672416781)) (node (lf 57730333745223) (lf 7527091331768779194412) (lf 57730333745223) (lf 57730333745223)) (node (lf 68727060930637) (lf 140747891458070) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 783705509597364358) (lf 864774695835664408) (lf 7231952430489609371686) (lf 783705509597364358)) (node (lf 1482805) (lf 131951596797976) (lf 1482805) (lf 1482805)) (node (lf 7583932433) (lf 8855301945472603127860) (lf 7583932433) (lf 7583932433)) (node (lf 16443662547) (lf 17181138992) (lf 16443662547) (lf 16443662547))) (node (node (lf 10256632915856673923090) (lf 900814494413422636) (lf 8781713129760258621496) (lf 10256632915856673923090)) (node (lf 31339772813337) (lf 98966650126366) (lf 31339772813337) (lf 31339772813337)) (node (lf 1827019) (lf 1008918473160114252) (lf 1827019) (lf 1827019)) (node (lf 141304224686273) (lf 1108013062084804712) (lf 141304224686273) (lf 141304224686273)))) (node (node (node (lf 1597579) (lf 3350935) (lf 8707691942095406694412) (lf 1597579)) (node (lf 319523) (lf 5829855753602429288464) (lf 319523) (lf 319523)) (node (lf 106115624304824) (lf 123157382692916) (lf 106115624304824) (lf 106115624304824)) (node (lf 15906676933) (lf 85221681004558) (lf 15906676933) (lf 15906676933))) (node (node (lf 900803498022609030) (lf 3539325) (lf 9076897043945958047764) (lf 900803498022609030)) (node (lf 1433647) (lf 819734302253563920) (lf 1433647) (lf 1433647)) (node (lf 128106595131529) (lf 8855355984270085161004) (lf 128106595131529) (lf 128106595131529)) (node (lf 139104127590605) (lf 1130533259848810532) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 26939175837705) (lf 10940039198) (lf 1071957873766367280) (lf 26939175837705)) (node (lf 103916265447573) (lf 7527055291976643887128) (lf 103916265447573) (lf 103916265447573)) (node (lf 46734814781461) (lf 7379562420672666271798) (lf 46734814781461) (lf 46734814781461)) (node (lf 1135041812513980628) (lf 140749837656120) (lf 1135041812513980628) (lf 1135041812513980628))) (node (node (lf 100615985488007) (lf 95668451000366) (lf 9076861041537218084932) (lf 100615985488007)) (node (lf 101717040857240) (lf 8264916051025648255006) (lf 101717040857240) (lf 101717040857240)) (node (lf 8389369933) (lf 698139315229851656) (lf 8389369933) (lf 8389369933)) (node (lf 3514795) (lf 1130538762775740532) (lf 3514795) (lf 3514795)))) (node (node (node (lf 13221568645) (lf 3342663) (lf 6789077437138304417806) (lf 13221568645)) (node (lf 1026915284114751620) (lf 6420178585559972954128) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 97926681115943860034904130) (lf 116561655005256) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 16040927463) (lf 698140415546802196) (lf 16040927463) (lf 16040927463))) (node (node (lf 81000834017446539126980612) (lf 783715955024183312) (lf 1044917583902081046) (lf 81000834017446539126980612)) (node (lf 131404458746023) (lf 8855355968876922372112) (lf 131404458746023) (lf 131404458746023)) (node (lf 7315496973) (lf 8264961095818015064110) (lf 7315496973) (lf 7315496973)) (node (lf 7449731119) (lf 91269867700262) (lf 7449731119) (lf 7449731119))) (node (node (lf 1204243) (lf 954849988058832926) (lf 1099005860212703280) (lf 1204243)) (node (lf 31339772796951) (lf 7527091320773662916632) (lf 31339772796951) (lf 31339772796951)) (node (lf 1098999269653364932) (lf 8855446061760190873654) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 7986815065) (lf 140750642962500) (lf 7986815065) (lf 7986815065))) (node (node (lf 3825410069) (lf 1135007169977540662) (lf 140753998102616) (lf 3825410069)) (node (lf 1564827) (lf 8264952079822667284510) (lf 1564827) (lf 1564827)) (node (lf 1826975) (lf 137997836812296) (lf 1826975) (lf 1826975)) (node (lf 3277079) (lf 8781325793804024987656) (lf 3277079) (lf 3277079)))) (node (node (node (lf 2617434119) (lf 3490139) (lf 1044913185855569934) (lf 2617434119)) (node (lf 3020251147) (lf 9664315408) (lf 3020251147) (lf 3020251147)) (node (lf 1630279) (lf 131956428636256) (lf 1630279) (lf 1630279)) (node (lf 1080992019110461640) (lf 1071941933398343700) (lf 1080992019110461640) (lf 1080992019110461640))) (node (node (lf 43432789811215) (lf 1080953530431176720) (lf 1107975676205858852) (lf 43432789811215)) (node (lf 62125695672337) (lf 7526983234382605828120) (lf 62125695672337) (lf 62125695672337)) (node (lf 61028197523471) (lf 9298077843139431333934) (lf 61028197523471) (lf 61028197523471)) (node (lf 7584210993) (lf 107762541953072) (lf 7584210993) (lf 7584210993))) (node (node (lf 117108257235091) (lf 13690830883) (lf 9002893914660080746552) (lf 117108257235091)) (node (lf 101717107859607) (lf 918817892102406168) (lf 101717107859607) (lf 101717107859607)) (node (lf 5973385289) (lf 8265096213702441074752) (lf 5973385289) (lf 5973385289)) (node (lf 1711436585663037500) (lf 127553751547992) (lf 1711436585663037500) (lf 1711436585663037500))) (node (node (lf 101165338640520) (lf 918844286085726280) (lf 1153056760912593012) (lf 101165338640520)) (node (lf 8389107765) (lf 8265060166213724373022) (lf 8389107765) (lf 8389107765)) (node (lf 1892581) (lf 698140415009931276) (lf 1892581) (lf 1892581)) (node (lf 3326245) (lf 8707745983091911983112) (lf 3326245) (lf 3326245))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3424565) (lf 747674507178983436) (lf 77978150488493595035746308)) (node (lf 4362330129) (lf 1135019264605519939) (lf 4362330129) (lf 4362330129)) (node (lf 516127) (lf 138550008840236) (lf 516127) (lf 516127)) (node (lf 7047258149) (lf 1130534357749841932) (lf 7047258149) (lf 7047258149))) (node (node (lf 9740205143287027277828) (lf 3375481) (lf 8560172037099036901396) (lf 9740205143287027277828)) (node (lf 95119232770189) (lf 783705505234534416) (lf 95119232770189) (lf 95119232770189)) (node (lf 7047028805) (lf 864785691690139692) (lf 7047028805) (lf 7047028805)) (node (lf 68726792233005) (lf 90170355744804) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 1187857) (lf 918841536568459288) (lf 8560172046994641551398) (lf 1187857)) (node (lf 31339638464533) (lf 6715389545532692463640) (lf 31339638464533) (lf 31339638464533)) (node (lf 12396716473472877428808) (lf 8265042163909842763828) (lf 12396716473472877428808) (lf 12396716473472877428808)) (node (lf 16309182643) (lf 891813891691561016) (lf 16309182643) (lf 16309182643))) (node (node (lf 87421443301523) (lf 107213927071788) (lf 9076897063737167347768) (lf 87421443301523)) (node (lf 3825655833) (lf 112160789856286) (lf 3825655833) (lf 3825655833)) (node (lf 2056403) (lf 8855446073854818779212) (lf 2056403) (lf 2056403)) (node (lf 141304157569216) (lf 1071986464089030764) (lf 141304157569216) (lf 141304157569216)))) (node (node (node (lf 872488965) (lf 3547567) (lf 8560181039900245147660) (lf 872488965)) (node (lf 1400995) (lf 6641512492847125954576) (lf 1400995) (lf 1400995)) (node (lf 140750441922744) (lf 112162400469046) (lf 140750441922744) (lf 140750441922744)) (node (lf 15369543845) (lf 891797947900542990) (lf 15369543845) (lf 15369543845))) (node (node (lf 9597722763) (lf 3441023) (lf 9076545764274534137878) (lf 9597722763)) (node (lf 61026184060943) (lf 864770298527350800) (lf 61026184060943) (lf 61026184060943)) (node (lf 1044945627757707400) (lf 8265096202707324796972) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 9298240007368016167084) (lf 1130537657895387172) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 3288473613) (lf 878300893987373086) (lf 107758045659184) (lf 3288473613)) (node (lf 134702591025301) (lf 8855220865286147522584) (lf 134702591025301) (lf 134702591025301)) (node (lf 48933972254741) (lf 8265006136212335362102) (lf 48933972254741) (lf 48933972254741)) (node (lf 9298262528114529304756) (lf 107762542116932) (lf 9298262528114529304756) (lf 9298262528114529304756))) (node (node (lf 6715326495144419672198) (lf 1135002771931029550) (lf 9003056051943247773766) (lf 6715326495144419672198)) (node (lf 499755) (lf 6715398556030482104350) (lf 499755) (lf 499755)) (node (lf 15101305037) (lf 1130493675550572552) (lf 15101305037) (lf 15101305037)) (node (lf 3211529) (lf 5239505895649074839560) (lf 3211529) (lf 3211529)))) (node (node (node (lf 11074183301) (lf 3178833) (lf 828740400520232974) (lf 11074183301)) (node (lf 30239724199943) (lf 711647911196475408) (lf 30239724199943) (lf 30239724199943)) (node (lf 117111747322053) (lf 13690847308) (lf 117111747322053) (lf 117111747322053)) (node (lf 16577847527) (lf 85222083657748) (lf 16577847527) (lf 16577847527))) (node (node (lf 95117487743109) (lf 864780748316999696) (lf 9076861016248450646038) (lf 95117487743109)) (node (lf 1071952929991475342) (lf 1134986279256702992) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 130305886822541) (lf 7822284274044454305838) (lf 130305886822541) (lf 130305886822541)) (node (lf 131957436268774) (lf 1062940781927301158) (lf 131957436268774) (lf 131957436268774))) (node (node (lf 12013723795) (lf 1080953531370700830) (lf 1099008059235991600) (lf 12013723795)) (node (lf 65424633258023) (lf 9297978751853001097240) (lf 65424633258023) (lf 65424633258023)) (node (lf 9003002017000365523092) (lf 7822320312737077985344) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 7852597305) (lf 1044943975603830854) (lf 7852597305) (lf 7852597305))) (node (node (lf 3825410057) (lf 105564055650368) (lf 1153051262549065832) (lf 3825410057)) (node (lf 2056371) (lf 819741998834958366) (lf 2056371) (lf 2056371)) (node (lf 140752589668572) (lf 1130533257969762312) (lf 140752589668572) (lf 140752589668572)) (node (lf 3473693) (lf 7231871349203642138632) (lf 3473693) (lf 3473693)))) (node (node (node (lf 10134560903) (lf 3162467) (lf 9076861011850404134926) (lf 10134560903)) (node (lf 15772000427) (lf 138548129792016) (lf 15772000427) (lf 15772000427)) (node (lf 12027736542807803314182) (lf 7379481350381815316524) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 131957033582792) (lf 140747891441684) (lf 131957033582792) (lf 131957033582792))) (node (node (lf 81604190059559036492267526) (lf 734173610880778264) (lf 8781532974780047196196) (lf 81604190059559036492267526)) (node (lf 11216124835161333678096) (lf 8855148807692109463576) (lf 11216124835161333678096) (lf 11216124835161333678096)) (node (lf 7583948877) (lf 1135002771931119662) (lf 7583948877) (lf 7583948877)) (node (lf 7584161841) (lf 10402594864) (lf 7584161841) (lf 7584161841))) (node (node (lf 117110136283269) (lf 1597518) (lf 8560181064089500958776) (lf 117110136283269)) (node (lf 135801968418983) (lf 9298077831044803428376) (lf 135801968418983) (lf 135801968418983)) (node (lf 5973286937) (lf 9298239982621621616704) (lf 5973286937) (lf 5973286937)) (node (lf 141304224719085) (lf 130852286480472) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 1269899) (lf 109964249645128) (lf 1269899) (lf 1269899)) (node (lf 12953559221) (lf 1008893184392675358) (lf 12953559221) (lf 12953559221)) (node (lf 1876131) (lf 1130494775330652172) (lf 1876131) (lf 1876131)) (node (lf 3260711) (lf 8560181037701221892104) (lf 3260711) (lf 3260711))))) (node (node (node (node (lf 1335429) (lf 3424567) (lf 1044912086343614476) (lf 1335429)) (node (lf 532505) (lf 138546787237955) (lf 532505) (lf 532505)) (node (lf 12819292335) (lf 112161863598126) (lf 12819292335) (lf 12819292335)) (node (lf 7852564549) (lf 1130538755796418572) (lf 7852564549) (lf 7852564549))) (node (node (lf 84122371432581) (lf 3187075) (lf 1044916484390453268) (lf 84122371432581)) (node (lf 130304812884133) (lf 7379508356586416799760) (lf 130304812884133) (lf 130304812884133)) (node (lf 57729259970569) (lf 9298023798844391161900) (lf 57729259970569) (lf 57729259970569)) (node (lf 132507057873069) (lf 1130511269615927332) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 1140973581) (lf 954846689523949592) (lf 1044926379995103270) (lf 1140973581)) (node (lf 93091568025198314593337380) (lf 774702704026288152) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 12396716473472743178256) (lf 1008905279020580916) (lf 12396716473472743178256) (lf 12396716473472743178256)) (node (lf 8389566517) (lf 1044936279022436408) (lf 8389566517) (lf 8389566517))) (node (node (lf 100615985504407) (lf 1080958479508570156) (lf 1153030369411907652) (lf 100615985504407)) (node (lf 4362543129) (lf 131951999451166) (lf 4362543129) (lf 4362543129)) (node (lf 9224371956932425629850) (lf 1080987063388209230) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 3162371) (lf 1108015261108060268) (lf 3162371) (lf 3162371)))) (node (node (node (lf 2483134469) (lf 3260741) (lf 8707908114877520871436) (lf 2483134469)) (node (lf 10773132750418740527108) (lf 7526956208386795044880) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 614467) (lf 112163071557696) (lf 614467) (lf 614467)) (node (lf 7986815079) (lf 1044920335231418382) (lf 7986815079) (lf 7986815079))) (node (node (lf 13624270987) (lf 734170311808974864) (lf 1107967979624464406) (lf 13624270987)) (node (lf 91277957943850287122169894) (lf 9298023783451228373008) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 5302231115) (lf 7527082325669036064814) (lf 5302231115) (lf 5302231115)) (node (lf 9298240007367613317292) (lf 140754334023716) (lf 9298240007367613317292) (lf 9298240007367613317292))) (node (node (lf 401425) (lf 864780749256523806) (lf 108857557303344) (lf 401425)) (node (lf 6936804533563976614036) (lf 7527082313574408159256) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 102762974726248130400632900) (lf 7822320307239519846454) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 974903) (lf 1062957274601717828) (lf 974903) (lf 974903))) (node (node (lf 31337759301653) (lf 954862087988478004) (lf 1071984262045827160) (lf 31337759301653)) (node (lf 1414164371881738282) (lf 7822203200455068467230) (lf 1414164371881738282) (lf 1414164371881738282)) (node (lf 16980353229) (lf 137997836484616) (lf 16980353229) (lf 16980353229)) (node (lf 3326217) (lf 9002650693891923230728) (lf 3326217) (lf 3326217)))) (node (node (node (lf 1105927) (lf 3424597) (lf 828740402667782158) (lf 1105927)) (node (lf 100617059360903) (lf 9297870661063897497616) (lf 100617059360903) (lf 100617059360903)) (node (lf 125907571875973) (lf 138552156323916) (lf 125907571875973) (lf 125907571875973)) (node (lf 16577781927) (lf 891797948303196180) (lf 16577781927) (lf 16577781927))) (node (node (lf 774698310208405636) (lf 918823943845543952) (lf 828752495148138532) (lf 774698310208405636)) (node (lf 35737416622125) (lf 9298167898639304491024) (lf 35737416622125) (lf 35737416622125)) (node (lf 1062970472097464460) (lf 900815588220796974) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 131957436235950) (lf 1098969578946330662) (lf 131957436235950) (lf 131957436235950))) (node (node (lf 5704425491) (lf 11544059948) (lf 1108016358136594480) (lf 5704425491)) (node (lf 93696104730989123407855638) (lf 7822284261949826400280) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 16577519767) (lf 918839882334961728) (lf 16577519767) (lf 16577519767)) (node (lf 1693418338862825528) (lf 1071965573368102982) (lf 1693418338862825528) (lf 1693418338862825528))) (node (node (lf 84122774184073) (lf 1008911880586788928) (lf 1153055660595642472) (lf 84122774184073)) (node (lf 9224227824150015983770) (lf 7379562407478526738462) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 17181712606) (lf 1130537656016338952) (lf 17181712606) (lf 17181712606)) (node (lf 3408159) (lf 1044909887320358920) (lf 3408159) (lf 3408159)))) (node (node (node (lf 11208351879) (lf 3309929) (lf 9002686729286012026900) (lf 11208351879)) (node (lf 8633859947400709554314) (lf 7084324422609508073488) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 1646665) (lf 8855220876281263800364) (lf 1646665) (lf 1646665)) (node (lf 15906726091) (lf 882790749182656534) (lf 15906726091) (lf 15906726091))) (node (node (lf 96216999387275) (lf 13087473688) (lf 1044925280483475492) (lf 96216999387275)) (node (lf 7717969971) (lf 98966247473176) (lf 7717969971) (lf 7717969971)) (node (lf 7584096335) (lf 9298167915131978907694) (lf 7584096335) (lf 7584096335)) (node (lf 141303419363561) (lf 129752774836272) (lf 141303419363561) (lf 141303419363561))) (node (node (lf 7822230218758660702340) (lf 15033172035) (lf 1062950674377670712) (lf 7822230218758660702340)) (node (lf 7010591510958326464662) (lf 1134990677303214104) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 778315) (lf 1008916274136858696) (lf 778315) (lf 778315)) (node (lf 9445872513899808129212) (lf 17181139032) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 2080563215) (lf 1080973872671359048) (lf 2080563215) (lf 2080563215)) (node (lf 16980091061) (lf 8855392005370522796062) (lf 16980091061) (lf 16980091061)) (node (lf 1892515) (lf 1130504670935449612) (lf 1892515) (lf 1892515)) (node (lf 3391789) (lf 1071931485487562760) (lf 3391789) (lf 3391789))))) (node (node (node (node (lf 1335431) (lf 3440955) (lf 140746883989516) (lf 1335431)) (node (lf 794689) (lf 1135023665269669972) (lf 794689) (lf 794689)) (node (lf 4362543153) (lf 109963242962996) (lf 4362543153) (lf 4362543153)) (node (lf 16443580645) (lf 738675560569667598) (lf 16443580645) (lf 16443580645))) (node (node (lf 684626317392527492) (lf 3416479) (lf 9076843000750429503508) (lf 684626317392527492)) (node (lf 1062944631225090188) (lf 9297969740255699828752) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 57730333745161) (lf 8855337969871575646252) (lf 57730333745161) (lf 57730333745161)) (node (lf 132507057823917) (lf 137999715860516) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 3288473615) (lf 1080947480969371672) (lf 882806686598234160) (lf 3288473615)) (node (lf 101716973740197) (lf 9297933715856727310360) (lf 101716973740197) (lf 101716973740197)) (node (lf 1990867) (lf 8855392017465150701620) (lf 1990867) (lf 1990867)) (node (lf 139104664461525) (lf 1071957876786708536) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 12282175639) (lf 864786790463569966) (lf 8707908145663846449220) (lf 12282175639)) (node (lf 106115288719513) (lf 7084324430306089467934) (lf 106115288719513) (lf 106115288719513)) (node (lf 794717) (lf 698134917183275016) (lf 794717) (lf 794717)) (node (lf 3260675) (lf 1108016360619688046) (lf 3260675) (lf 3260675)))) (node (node (node (lf 4630814725) (lf 3211591) (lf 9076861010750892507148) (lf 4630814725)) (node (lf 99517413499013) (lf 8855121781696298680336) (lf 99517413499013) (lf 99517413499013)) (node (lf 1663171) (lf 131954281152576) (lf 1663171) (lf 1663171)) (node (lf 7449927719) (lf 1071941932995690510) (lf 7449927719) (lf 7449927719))) (node (node (lf 3020005387) (lf 878288798419763216) (lf 7305793441184017317910) (lf 3020005387)) (node (lf 91277957943849737030778894) (lf 8855337954478412857360) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 1053954476615417994) (lf 7084369475098456277038) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 7584210991) (lf 882796796832153638) (lf 7584210991) (lf 7584210991))) (node (node (lf 79724123619464) (lf 918841536971112478) (lf 130849266401328) (lf 79724123619464)) (node (lf 9002857884217955877012) (lf 8855247886883911794712) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 102762974726248130400518164) (lf 8265060179407863906358) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 135805928259766) (lf 1098986071620747332) (lf 135805928259766) (lf 135805928259766))) (node (node (lf 31337759301641) (lf 900819985864613942) (lf 1071986461069115480) (lf 31337759301641)) (node (lf 1548443) (lf 6715425577628246376478) (lf 1548443) (lf 1548443)) (node (lf 6375989279) (lf 1130511267736879112) (lf 6375989279) (lf 6375989279)) (node (lf 3244303) (lf 8707529810309797806088) (lf 3244303) (lf 3244303)))) (node (node (node (lf 4764803079) (lf 3342681) (lf 882783598196326414) (lf 4764803079)) (node (lf 1035927981061849222) (lf 100065222246416) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 7822338331541218279556) (lf 16912449614) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 7584161865) (lf 1044920335634071572) (lf 7584161865) (lf 7584161865))) (node (node (lf 918828891447050372) (lf 107212048023568) (lf 1044925280483147812) (lf 918828891447050372)) (node (lf 62126769446959) (lf 6420178589958019465240) (lf 62126769446959) (lf 62126769446959)) (node (lf 6375989319) (lf 9298059828740921819182) (lf 6375989319) (lf 6375989319)) (node (lf 7584211053) (lf 140748629696550) (lf 7584211053) (lf 7584211053))) (node (node (lf 3556941829) (lf 12215148598) (lf 882806687940509752) (lf 3556941829)) (node (lf 101717107957911) (lf 7822320290746845429784) (lf 101717107957911) (lf 101717107957911)) (node (lf 135254024700054) (lf 954868679756595264) (lf 135254024700054) (lf 135254024700054)) (node (lf 2056435) (lf 1107994370387132486) (lf 2056435) (lf 2056435))) (node (node (lf 828746454143238280) (lf 1135012670153392192) (lf 1153052362329145452) (lf 828746454143238280)) (node (lf 532541) (lf 8265006123018195828766) (lf 532541) (lf 532541)) (node (lf 827427) (lf 140754333794312) (lf 827427) (lf 827427)) (node (lf 3178789) (lf 828737104132898824) (lf 3178789) (lf 3178789)))) (node (node (node (lf 13356032135) (lf 3309933) (lf 1044916484390125588) (lf 13356032135)) (node (lf 24741897609229) (lf 7822194185559232315408) (lf 24741897609229) (lf 24741897609229)) (node (lf 40136939708425) (lf 8264952087519248678956) (lf 40136939708425) (lf 40136939708425)) (node (lf 15772246187) (lf 1062934734277804054) (lf 15772246187) (lf 15772246187))) (node (node (lf 96217938911371) (lf 810737553325326360) (lf 8781695104366632828964) (lf 96217938911371)) (node (lf 12282388627) (lf 112160387203096) (lf 12282388627) (lf 12282388627)) (node (lf 7583932489) (lf 7379562419573154644020) (lf 7583932489) (lf 7583932489)) (node (lf 140753663541480) (lf 134150821412912) (lf 140753663541480) (lf 140753663541480))) (node (node (lf 30238650343447) (lf 16912769148) (lf 8781695115361749106744) (lf 30238650343447)) (node (lf 9076653869361651826838) (lf 9298167903037351002136) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1810635) (lf 9298113886230101524552) (lf 1810635) (lf 1810635)) (node (lf 210014640521278) (lf 1071984265065775208) (lf 210014640521278) (lf 210014640521278))) (node (node (lf 999886538786652302) (lf 1135017070347386952) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 4362592311) (lf 9298239963929923944478) (lf 4362592311) (lf 4362592311)) (node (lf 1990851) (lf 1130512367516958732) (lf 1990851) (lf 1990851)) (node (lf 3457327) (lf 9076861008551869251592) (lf 3457327) (lf 3457327)))))) (node (node (node (node (node (lf 155655) (lf 3309873) (lf 738667307924226060) (lf 155655)) (node (lf 253969) (lf 954875284275494988) (lf 253969) (lf 253969)) (node (lf 516151) (lf 11543363628) (lf 516151) (lf 516151)) (node (lf 7315726437) (lf 1062934733606715404) (lf 7315726437) (lf 7315726437))) (node (node (lf 9740205138888510980100) (lf 3408241) (lf 8560117993903508357140) (lf 9740205138888510980100)) (node (lf 59926403915789) (lf 7084333429808762830864) (lf 59926403915789) (lf 59926403915789)) (node (lf 48933166964745) (lf 8264961094718503436332) (lf 48933166964745) (lf 48933166964745)) (node (lf 68727060930605) (lf 140754333909014) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 783713206245908618) (lf 878307490654584856) (lf 9002839861568947552294) (lf 783713206245908618)) (node (lf 31339638579237) (lf 138548666662936) (lf 31339638579237) (lf 31339638579237)) (node (lf 7584096329) (lf 9298023803242437673012) (lf 7584096329) (lf 7584096329)) (node (lf 16443662515) (lf 17181925424) (lf 16443662515) (lf 16443662515))) (node (node (lf 10256632912558071889926) (lf 918828892922937388) (lf 9003074058645175894072) (lf 10256632912558071889926)) (node (lf 3825655861) (lf 100066161770526) (lf 3825655861) (lf 3825655861)) (node (lf 2056415) (lf 1080976068271784012) (lf 2056415) (lf 2056415)) (node (lf 141304224555201) (lf 1130538761970434152) (lf 141304224555201) (lf 141304224555201)))) (node (node (node (lf 1335443) (lf 3375425) (lf 9002839847275296391180) (lf 1335443)) (node (lf 417827) (lf 83572547584016) (lf 417827) (lf 417827)) (node (lf 1153027620231151800) (lf 138550545711156) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 15906676901) (lf 137998239137806) (lf 15906676901) (lf 15906676901))) (node (node (lf 900803498022609028) (lf 3359103) (lf 1153055654958497812) (lf 900803498022609028)) (node (lf 26941189349415) (lf 8855256889685120040976) (lf 26941189349415) (lf 26941189349415)) (node (lf 127556839325892) (lf 9298077842039919706156) (lf 127556839325892) (lf 127556839325892)) (node (lf 130307497500845) (lf 1071946881670430756) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 1140957193) (lf 13087522846) (lf 1098979471933243440) (lf 1140957193)) (node (lf 134702859493557) (lf 783709903281045528) (lf 134702859493557) (lf 134702859493557)) (node (lf 64327135158293) (lf 7527136373262611120182) (lf 64327135158293) (lf 64327135158293)) (node (lf 1135041812513980596) (lf 140754334187576) (lf 1135041812513980596) (lf 1135041812513980596))) (node (node (lf 10671546503) (lf 107214061289518) (lf 1044943972181147718) (lf 10671546503)) (node (lf 105565532897432) (lf 8855211861385427648542) (lf 105565532897432) (lf 105565532897432)) (node (lf 761933) (lf 1130484879457419272) (lf 761933) (lf 761933)) (node (lf 3547567) (lf 140753864188020) (lf 3547567) (lf 3547567)))) (node (node (node (lf 10000375941) (lf 3457357) (lf 6125057700878335901710) (lf 10000375941)) (node (lf 1026919682161262724) (lf 6715326490739862650896) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 97926090784102505085681668) (lf 123158724870216) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 16577798375) (lf 738675560972320788) (lf 16577798375) (lf 16577798375))) (node (node (lf 95117487743115) (lf 878297594512916496) (lf 1071939182068957206) (lf 95117487743115)) (node (lf 131403384938639) (lf 9298077826646756917264) (lf 131403384938639) (lf 131403384938639)) (node (lf 59928551661581) (lf 7379562416274619760686) (lf 59928551661581) (lf 59928551661581)) (node (lf 110620845065368920025317422) (lf 137999850078246) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 1543675923) (lf 954870333990141982) (lf 1108013059601662000) (lf 1543675923)) (node (lf 31339772698647) (lf 819738700300075032) (lf 31339772698647) (lf 31339772698647)) (node (lf 990909030104334484) (lf 9298167919530025418806) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 7986815033) (lf 140754334285892) (lf 7986815033) (lf 7986815033))) (node (node (lf 5972893717) (lf 900827140743299136) (lf 8781713156148537688168) (lf 5972893717)) (node (lf 2056383) (lf 8855247890182446678046) (lf 2056383) (lf 2056383)) (node (lf 1843297) (lf 1044920334828765192) (lf 1843297) (lf 1843297)) (node (lf 3375389) (lf 738665108900970504) (lf 3375389) (lf 3375389)))) (node (node (node (lf 4764917767) (lf 3539291) (lf 1098956382189322254) (lf 4764917767)) (node (lf 3154468875) (lf 116557896908816) (lf 3154468875) (lf 3154468875)) (node (lf 12027736546106405347394) (lf 138553498501216) (lf 12027736546106405347394) (lf 12027736546106405347394)) (node (lf 131957033582820) (lf 1130534358286712852) (lf 131957033582820) (lf 131957033582820))) (node (node (lf 43433863553039) (lf 1134996725959720976) (lf 140748494602276) (lf 43433863553039)) (node (lf 62126769446929) (lf 711652309242986520) (lf 62126769446929) (lf 62126769446929)) (node (lf 100949364644899552838074382) (lf 954858784151945262) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 7584194665) (lf 138001863180336) (lf 7584194665) (lf 7584194665))) (node (node (lf 99516071190661) (lf 13691543628) (lf 9076680890955053170744) (lf 99516071190661)) (node (lf 135802102669479) (lf 7822338305145354944536) (lf 135802102669479) (lf 135802102669479)) (node (lf 5973385241) (lf 9298113881832055013440) (lf 5973385241) (lf 5973385241)) (node (lf 1711436585662906428) (lf 138004279394392) (lf 1711436585662906428) (lf 1711436585662906428))) (node (node (lf 101165338624136) (lf 918844280247222339) (lf 101165338624136) (lf 101165338624136)) (node (lf 499757) (lf 8855355976573503766558) (lf 499757) (lf 499757)) (node (lf 1925349) (lf 738675560435449868) (lf 1925349) (lf 1925349)) (node (lf 3162407) (lf 9002893888271801679880) (lf 3162407) (lf 3162407))))) (node (node (node (node (lf 1106053) (lf 3506485) (lf 828739301008605196) (lf 1106053)) (node (lf 6509813777) (lf 116553870327875) (lf 6509813777) (lf 6509813777)) (node (lf 12953575607) (lf 100067235512366) (lf 12953575607) (lf 12953575607)) (node (lf 7852630117) (lf 1098963530625744908) (lf 7852630117) (lf 7852630117))) (node (node (lf 84122371432583) (lf 3408249) (lf 8707745989688981749780) (lf 84122371432583)) (node (lf 130303739125925) (lf 8264925050528321617936) (lf 130303739125925) (lf 130303739125925)) (node (lf 4899512329) (lf 7822284272944942678060) (lf 4899512329) (lf 4899512329)) (node (lf 110016382146554406048989228) (lf 137999715532836) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 9346855575561) (lf 83568118751256) (lf 8707745999584586399782) (lf 9346855575561)) (node (lf 64325255864357) (lf 7084324427007554584600) (lf 64325255864357) (lf 64325255864357)) (node (lf 12396644405983100600336) (lf 8855337974269622157364) (lf 12396644405983100600336) (lf 12396644405983100600336)) (node (lf 9224480056519836713138) (lf 1130512370469748792) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 100615582834835) (lf 954857689941966892) (lf 891820484265033796) (lf 100615582834835)) (node (lf 35737953542169) (lf 10603839518) (lf 35737953542169) (lf 35737953542169)) (node (lf 1728667) (lf 9298167931624653324364) (lf 1728667) (lf 1728667)) (node (lf 141304157438144) (lf 1130534364192292972) (lf 141304157438144) (lf 141304157438144)))) (node (node (node (lf 1409359877) (lf 3178821) (lf 1044912086343942156) (lf 1409359877)) (node (lf 1466531) (lf 6715299469142098378768) (lf 1466531) (lf 1466531)) (node (lf 140750441906360) (lf 12214452278) (lf 140750441906360) (lf 140750441906360)) (node (lf 9003074085041038983332) (lf 1130512367651176462) (lf 9003074085041038983332) (lf 9003074085041038983332))) (node (node (lf 11476770955) (lf 3473791) (lf 828744798566744086) (lf 11476770955)) (node (lf 25841409253391) (lf 7822284257551779889168) (lf 25841409253391) (lf 25841409253391)) (node (lf 127556839325832) (lf 8855446056262632734764) (lf 127556839325832) (lf 127556839325832)) (node (lf 8855504637150434525356) (lf 1107975678689460260) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 3288473609) (lf 819744752982736926) (lf 1044942872669356080) (lf 3288473609)) (node (lf 103915996881045) (lf 9297942723055982067736) (lf 103915996881045) (lf 103915996881045)) (node (lf 64327403610133) (lf 8855301946572114755638) (lf 64327403610133) (lf 64327403610133)) (node (lf 1135041811574325428) (lf 138001863344196) (lf 1135041811574325428) (lf 1135041811574325428))) (node (node (lf 1253401) (lf 819754099167117364) (lf 1153049061244076102) (lf 1253401)) (node (lf 516147) (lf 7084333437505344225310) (lf 516147) (lf 516147)) (node (lf 16980386013) (lf 747682759421771784) (lf 16980386013) (lf 16980386013)) (node (lf 3227913) (lf 630578717843881992) (lf 3227913) (lf 3227913)))) (node (node (node (lf 13221666949) (lf 3211601) (lf 1044913185855242254) (lf 13221666949)) (node (lf 10846928735012479320070) (lf 7822131135164449013776) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 112713432342661) (lf 116561923440716) (lf 112713432342661) (lf 112713432342661)) (node (lf 16040911047) (lf 828747553519894548) (lf 16040911047) (lf 16040911047))) (node (node (lf 112709673787525) (lf 864770297789153296) (lf 747687701318516772) (lf 112709673787525)) (node (lf 1071961176664260750) (lf 8855391997673941401616) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 1062970472097464516) (lf 8265006131814288850990) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 1080995317913796782) (lf 1130533259983028262) (lf 1080995317913796782) (lf 1080995317913796782))) (node (node (lf 14161207443) (lf 1080950779504255006) (lf 1108015258624950320) (lf 14161207443)) (node (lf 34638307581975) (lf 7379562404179991855128) (lf 34638307581975) (lf 34638307581975)) (node (lf 16577618119) (lf 8265042170506912530496) (lf 16577618119) (lf 16577618119)) (node (lf 7852466233) (lf 1130531063107223622) (lf 7852466233) (lf 7852466233))) (node (node (lf 5972893705) (lf 105558351306816) (lf 9003083092232709718120) (lf 5972893705)) (node (lf 1400987) (lf 8264961087021922041886) (lf 1400987) (lf 1400987)) (node (lf 15101313244) (lf 1071941932593037320) (lf 15101313244) (lf 15101313244)) (node (lf 3490077) (lf 882780298319101960) (lf 3490077) (lf 3490077)))) (node (node (node (lf 11208302727) (lf 3178857) (lf 6789077440436839301140) (lf 11208302727)) (node (lf 11745452171) (lf 6420241635954756255760) (lf 11745452171) (lf 11745452171)) (node (lf 15503794375) (lf 7527055302971760164908) (lf 15503794375) (lf 15503794375)) (node (lf 131957033566408) (lf 738675561106538518) (lf 131957033566408) (lf 131957033566408))) (node (node (lf 81605370723237347941498886) (lf 711652308504789016) (lf 891802892078989348) (lf 81605370723237347941498886)) (node (lf 11216124835161333661712) (lf 9297870665461944008728) (lf 11216124835161333661712) (lf 11216124835161333661712)) (node (lf 5302231057) (lf 8265096203806836424750) (lf 5302231057) (lf 5302231057)) (node (lf 13577312605488510992432) (lf 16845045808) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 810731505810817156) (lf 14228676692) (lf 9002902921859335503928) (lf 810731505810817156)) (node (lf 135801968418967) (lf 954846689524039704) (lf 135801968418967) (lf 135801968418967)) (node (lf 12691792317210304249880) (lf 918844280381472840) (lf 12691792317210304249880) (lf 12691792317210304249880)) (node (lf 141304224719037) (lf 138004682096728) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 172045) (lf 954873077803057219) (lf 172045) (lf 172045)) (node (lf 12953559213) (lf 1080950779504345118) (lf 12953559213) (lf 12953559213)) (node (lf 1925351) (lf 85221546786828) (lf 1925351) (lf 1925351)) (node (lf 3309863) (lf 1153030365385375752) (lf 3309863) (lf 3309863))))) (node (node (node (node (lf 1597573) (lf 3211577) (lf 1071933684510490636) (lf 1597573)) (node (lf 794649) (lf 138551552344142) (lf 794649) (lf 794649)) (node (lf 12819292319) (lf 11677581358) (lf 12819292319) (lf 12819292319)) (node (lf 7852564517) (lf 140747891376140) (lf 7852564517) (lf 7852564517))) (node (node (lf 110510650499205) (lf 3219847) (lf 1098959680724205588) (lf 110510650499205)) (node (lf 130303739076749) (lf 7527082309176361648144) (lf 130303739076749) (lf 130303739076749)) (node (lf 7047159881) (lf 7527172396562072010796) (lf 7047159881) (lf 7047159881)) (node (lf 130307900154029) (lf 891802896575283236) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 1140973577) (lf 954870333587488792) (lf 8707908129171172032550) (lf 1140973577)) (node (lf 93091568025198314593337364) (lf 7822194189957278826520) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 1728595) (lf 1080962874132250676) (lf 1728595) (lf 1728595)) (node (lf 7852433461) (lf 1130531062167699512) (lf 7852433461) (lf 7852433461))) (node (node (lf 10671562903) (lf 1135001675037114412) (lf 1044942872669519940) (lf 10671562903)) (node (lf 11511056563710617616408) (lf 138549069316126) (lf 11511056563710617616408) (lf 11511056563710617616408)) (node (lf 1810525) (lf 1135030259721961550) (lf 1810525) (lf 1810525)) (node (lf 3187075) (lf 1130538762238869612) (lf 3187075) (lf 3187075)))) (node (node (node (lf 4630618117) (lf 3293509) (lf 9003056020057410568204) (lf 4630618117)) (node (lf 10773348927599370608674) (lf 684626313432203280) (lf 10773348927599370608674) (lf 10773348927599370608674)) (node (lf 680003) (lf 12885540928) (lf 680003) (lf 680003)) (node (lf 7047274567) (lf 1130531059349127182) (lf 7047274567) (lf 7047274567))) (node (node (lf 13624500363) (lf 878285499884830736) (lf 7231952421693516349462) (lf 13624500363)) (node (lf 91277957880799342247591950) (lf 900799095546380304) (lf 91277957880799342247591950) (lf 91277957880799342247591950)) (node (lf 15772262603) (lf 810743595673223214) (lf 15772262603) (lf 15772262603)) (node (lf 1957999) (lf 91269867372582) (lf 1957999) (lf 1957999))) (node (node (lf 79724190736521) (lf 864777994370547742) (lf 1044943972181000240) (lf 79724190736521)) (node (lf 9002857885867424759972) (lf 810731501045317656) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 102762089264516544363790356) (lf 8265042165009354391606) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 7986896951) (lf 1130533261996294212) (lf 7986896951) (lf 7986896951))) (node (node (lf 48929945346069) (lf 1008905283517022260) (lf 1099005860212703320) (lf 48929945346069)) (node (lf 1564861) (lf 8264925058224903012382) (lf 1564861) (lf 1564861)) (node (lf 1826911) (lf 828747552714588168) (lf 1826911) (lf 1826911)) (node (lf 3195149) (lf 5534689829625983565832) (lf 3195149) (lf 3195149)))) (node (node (node (lf 1006706695) (lf 3178841) (lf 8560117990604973473806) (lf 1006706695)) (node (lf 819750800901554310) (lf 94567664025616) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 125908377247941) (lf 14227767374) (lf 125908377247941) (lf 125908377247941)) (node (lf 15503777959) (lf 1130512368053829652) (lf 15503777959) (lf 15503777959))) (node (node (lf 918813498284261508) (lf 918841536031588368) (lf 882795691481890852) (lf 918813498284261508)) (node (lf 26941189365777) (lf 9298239956233342550032) (lf 26941189365777) (lf 26941189365777)) (node (lf 8707854107422429315212) (lf 7822320302841473335342) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 131407344877742) (lf 1130537658029604902) (lf 131407344877742) (lf 131407344877742))) (node (node (lf 3556974613) (lf 13087637548) (lf 140753461166128) (lf 3556974613)) (node (lf 93696104703966975552176150) (lf 8265006119719660945432) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 135254830104774) (lf 7822338327135587500096) (lf 135254830104774) (lf 135254830104774)) (node (lf 1693418338862694456) (lf 1130534361642156102) (lf 1693418338862694456) (lf 1693418338862694456))) (node (node (lf 101715094462613) (lf 1008913531800387648) (lf 1153056760107286632) (lf 101715094462613)) (node (lf 1548349) (lf 7527136360068471586846) (lf 1548349) (lf 1548349)) (node (lf 17181712604) (lf 1107970729612066824) (lf 17181712604) (lf 17181712604)) (node (lf 3490079) (lf 1062924286098276360) (lf 3490079) (lf 3490079)))) (node (node (node (lf 13355835527) (lf 3342697) (lf 738671705970737172) (lf 13355835527)) (node (lf 1417261) (lf 7379472327789397770256) (lf 1417261) (lf 1417261)) (node (lf 4899528773) (lf 7527082324569524437036) (lf 4899528773) (lf 4899528773)) (node (lf 15906726059) (lf 891797948437413910) (lf 15906726059) (lf 15906726059))) (node (node (lf 87420906365063) (lf 774708756306296856) (lf 1062939679261392932) (lf 87420906365063)) (node (lf 12282405043) (lf 100065759117336) (lf 12282405043) (lf 12282405043)) (node (lf 6510206993) (lf 9298239972726016966702) (lf 6510206993) (lf 6510206993)) (node (lf 141303419347177) (lf 138004547862576) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 954862087049461892) (lf 15033983072) (lf 1098979471933505592) (lf 954862087049461892)) (node (lf 9076653869361651925158) (lf 8265096191712208519192) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1558297154291384394) (lf 1080973869248528456) (lf 1558297154291384394) (lf 1558297154291384394)) (node (lf 9335178535360133824700) (lf 17181925464) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 10551960982613777367054) (lf 1080973869248479299) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 16980091053) (lf 9298113863140357341214) (lf 16980091053) (lf 16980091053)) (node (lf 1990891) (lf 882790748511567884) (lf 1990891) (lf 1990891)) (node (lf 3457325) (lf 1098953083654438920) (lf 3457325) (lf 3457325))))) (node (node (node (node (lf 1597575) (lf 3473723) (lf 7231952416195958210572) (lf 1597575)) (node (lf 6510092305) (lf 1135023662652096579) (lf 6510092305) (lf 6510092305)) (node (lf 11806208975238779568176) (lf 112162266251316) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 15638241477) (lf 1130493675953225742) (lf 15638241477) (lf 15638241477))) (node (node (lf 7379382255801213173892) (lf 3441021) (lf 8781713109969049321492) (lf 7379382255801213173892)) (node (lf 1062952877763674252) (lf 7084369458605781860368) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 128106595147973) (lf 918828887218683948) (lf 128106595147973) (lf 128106595147973)) (node (lf 139104396091597) (lf 1044925283906158628) (lf 139104396091597) (lf 139104396091597))) (node (node (lf 139279) (lf 1134996726496591896) (lf 101160975794224) (lf 139279)) (node (lf 99517816152213) (lf 6715398552731947221016) (lf 99517816152213) (lf 99517816152213)) (node (lf 1728659) (lf 8855446060660679245876) (lf 1728659) (lf 1728659)) (node (lf 139104664461493) (lf 1130534360702631992) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 100615985488019) (lf 900827139535339566) (lf 9003056050843736145988) (lf 100615985488019)) (node (lf 106115288703129) (lf 7527046288075924013086) (lf 106115288703129) (lf 106115288703129)) (node (lf 6241820749) (lf 1130480481410842632) (lf 6241820749) (lf 6241820749)) (node (lf 3350935) (lf 1130538762373087342) (lf 3350935) (lf 3350935)))) (node (node (node (lf 9463472261) (lf 3227975) (lf 9003083041655174840332) (lf 9463472261)) (node (lf 125906229502117) (lf 9297843639466133225488) (lf 125906229502117) (lf 125906229502117)) (node (lf 1728707) (lf 138551351017536) (lf 1728707) (lf 1728707)) (node (lf 7986798663) (lf 1130534357884059662) (lf 7986798663) (lf 7986798663))) (node (node (lf 3020038157) (lf 10939924496) (lf 8560172038198548529174) (lf 3020038157)) (node (lf 96218744414351) (lf 9298059812248247402512) (lf 96218744414351) (lf 96218744414351)) (node (lf 1679437) (lf 7379517380278345973806) (lf 1679437) (lf 1679437)) (node (lf 62129856700463) (lf 1130511269750145062) (lf 62129856700463) (lf 62129856700463))) (node (node (lf 9731948684) (lf 89620801503262) (lf 135247849783344) (lf 9731948684)) (node (lf 9002857885867424645268) (lf 9297969744653746339864) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 117112149942421) (lf 8855355989767643299894) (lf 117112149942421) (lf 117112149942421)) (node (lf 7986913385) (lf 1130537660042870852) (lf 7986913385) (lf 7986913385))) (node (node (lf 48929945346057) (lf 100060793167926) (lf 1108015258624950360) (lf 48929945346057)) (node (lf 2056381) (lf 7084360459103108497438) (lf 2056381) (lf 2056381)) (node (lf 778271) (lf 891797947497889800) (lf 778271) (lf 778271)) (node (lf 3195157) (lf 6789077433839769534472) (lf 3195157) (lf 3195157)))) (node (node (node (lf 1543626759) (lf 3359067) (lf 8560172033800502018062) (lf 1543626759)) (node (lf 8486322024707295297670) (lf 105562780467216) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 8412634141899923931268) (lf 123159530176596) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 13282160193960349040712) (lf 1130531059751780372) (lf 13282160193960349040712) (lf 13282160193960349040712))) (node (node (lf 918828891648401540) (lf 954842291477438480) (lf 1062939679261065252) (lf 918828891648401540)) (node (lf 62125695688721) (lf 6641539518842936737816) (lf 62125695688721) (lf 62125695688721)) (node (lf 7449731143) (lf 7822338317239982850094) (lf 7449731143) (lf 7449731143)) (node (lf 62129856946225) (lf 140754334040102) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 5704687637) (lf 12886237248) (lf 8560172056890246201400) (lf 5704687637)) (node (lf 135802102669491) (lf 8265042148516679974936) (lf 135802102669491) (lf 135802102669491)) (node (lf 135254830006422) (lf 1008911876090347584) (lf 135254830006422) (lf 135254830006422)) (node (lf 2056427) (lf 1130538759688732742) (lf 2056427) (lf 2056427))) (node (node (lf 84122707067016) (lf 1135012667535679552) (lf 9076897092324469669996) (lf 84122707067016)) (node (lf 8389140541) (lf 900806792127774750) (lf 8389140541) (lf 8389140541)) (node (lf 843843) (lf 698136016963354636) (lf 843843) (lf 843843)) (node (lf 3195173) (lf 7305793433487435923464) (lf 3195173) (lf 3195173)))) (node (node (node (lf 7305658333200028598407) (lf 3162479) (lf 1062930883168043028) (lf 7305658333200028598407)) (node (lf 26941055082509) (lf 8264916043329066860560) (lf 26941055082509) (lf 26941055082509)) (node (lf 5973286983) (lf 9297969755648862617644) (lf 5973286983) (lf 5973286983)) (node (lf 9224444023324234301610) (lf 1071941933532561430) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 96217938911367) (lf 819744752580083736) (lf 8781713118765142343716) (lf 96217938911367)) (node (lf 16308953267) (lf 10201186328) (lf 16308953267) (lf 16308953267)) (node (lf 5167980561) (lf 864790089736650804) (lf 5167980561) (lf 5167980561)) (node (lf 140753663525096) (lf 138005084799024) (lf 140753663525096) (lf 140753663525096))) (node (node (lf 30238650327059) (lf 16913031292) (lf 9003056044246666379320) (lf 30238650327059)) (node (lf 9076653868811560468630) (lf 9298239960631389061144) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 2056413) (lf 8855446071655795523656) (lf 2056413) (lf 2056413)) (node (lf 210014103650366) (lf 1130534363923857512) (lf 210014103650366) (lf 210014103650366))) (node (node (lf 999903581552459926) (lf 112161125417036) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 4362592303) (lf 95669054717996) (lf 4362592303) (lf 4362592303)) (node (lf 1990819) (lf 85221547114508) (lf 1990819) (lf 1990819)) (node (lf 3522863) (lf 639588116121894924) (lf 3522863) (lf 3522863)))))) (node (node (node (node (node (lf 548871) (lf 3375413) (lf 6789140486433576091660) (lf 548871)) (node (lf 532511) (lf 1080976068271767619) (lf 532511) (lf 532511)) (node (lf 4228243487) (lf 123156845821996) (lf 4228243487) (lf 4228243487)) (node (lf 7852597349) (lf 1130533258238197772) (lf 7852597349) (lf 7852597349))) (node (node (lf 9740205143286557491204) (lf 3482023) (lf 9002839851673342902292) (lf 9740205143286557491204)) (node (lf 90671650296583557193433100) (lf 7379481334988652527632) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 57729259986953) (lf 7379562415175108132908) (lf 57729259986953) (lf 57729259986953)) (node (lf 62129722466349) (lf 747687708499165220) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 783713206245908614) (lf 900803493190197272) (lf 7305793449980110340134) (lf 783713206245908614)) (node (lf 31339638579221) (lf 6420241640352802766872) (lf 31339638579221) (lf 31339638579221)) (node (lf 7583899665) (lf 7527172400960118521908) (lf 7583899665) (lf 7583899665)) (node (lf 16577880275) (lf 882806692436803640) (lf 16577880275) (lf 16577880275))) (node (node (lf 10256632915856673923078) (lf 918841537910636588) (lf 9076861034940148318264) (lf 10256632915856673923078)) (node (lf 35737953558553) (lf 105563719991326) (lf 35737953558553) (lf 35737953558553)) (node (lf 1826971) (lf 8265096220299510841420) (lf 1826971) (lf 1826971)) (node (lf 141303419248833) (lf 140753058881640) (lf 141303419248833) (lf 141303419248833)))) (node (node (node (lf 7158066364012550996100) (lf 3408193) (lf 882782498684698636) (lf 7158066364012550996100)) (node (lf 1351843) (lf 6346364587667236257808) (lf 1351843) (lf 1351843)) (node (lf 1153027620231151800) (lf 105565330604086) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 16443547845) (lf 882790748645785614) (lf 16443547845) (lf 16443547845))) (node (node (lf 1138699) (lf 3383707) (lf 738672805482364950) (lf 1138699)) (node (lf 26941189316623) (lf 7379562399781945344016) (lf 26941189316623) (lf 26941189316623)) (node (lf 110514207752328) (lf 1008900880974069804) (lf 110514207752328) (lf 110514207752328)) (node (lf 139104127393965) (lf 1130534359360454692) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 3288473613) (lf 783713201077731358) (lf 1107986671322202160) (lf 3288473613)) (node (lf 101716973625493) (lf 7822203197156533583896) (lf 101716973625493) (lf 101716973625493)) (node (lf 51133264076821) (lf 864791189248278582) (lf 51133264076821) (lf 51133264076821)) (node (lf 1135041812513849524) (lf 891820488761327684) (lf 1135041812513849524) (lf 1135041812513849524))) (node (node (lf 12282224791) (lf 954858784151855150) (lf 1062958370959065158) (lf 12282224791)) (node (lf 105565532881048) (lf 9297933719155262193694) (lf 105565532881048) (lf 105565532881048)) (node (lf 1024093) (lf 698140414741495816) (lf 1024093) (lf 1024093)) (node (lf 3383707) (lf 140753998405750) (lf 3383707) (lf 3383707)))) (node (node (node (lf 11074117765) (lf 3408207) (lf 738668407435853838) (lf 11074117765)) (node (lf 8412526040113556504708) (lf 7084261372214724771856) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 97926681079912863791333380) (lf 131954818023496) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 15638257863) (lf 1130493676355878932) (lf 15638257863) (lf 15638257863))) (node (node (lf 112709673787531) (lf 819744752043212816) (lf 1098960780235833366) (lf 112709673787531)) (node (lf 855780147877691534) (lf 954842291477528592) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 100344827939107644646129676) (lf 7527136368864564609070) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 132507192090799) (lf 1044926383417786406) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 10134659219) (lf 1008895937332641822) (lf 140753058463792) (lf 10134659219)) (node (lf 65424767508519) (lf 8264961083723387158552) (lf 65424767508519) (lf 65424767508519)) (node (lf 1098999269653364884) (lf 7527172407557188288576) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 7986683961) (lf 108862053744710) (lf 7986683961) (lf 7986683961))) (node (node (lf 31337759285257) (lf 918839882200670272) (lf 9003074085033454960744) (lf 31337759285257)) (node (lf 1466539) (lf 9297969747952281223198) (lf 1466539) (lf 1466539)) (node (lf 794719) (lf 1130531058946473992) (lf 794719) (lf 794719)) (node (lf 3391773) (lf 7231862342004387381256) (lf 3391773) (lf 3391773)))) (node (node (node (lf 4765048839) (lf 3318163) (lf 8707908115977032499214) (lf 4765048839)) (node (lf 11745468587) (lf 123154966773776) (lf 11745468587) (lf 11745468587)) (node (lf 12027628456416746422278) (lf 138554572243056) (lf 12027628456416746422278) (lf 12027628456416746422278)) (node (lf 1080992019110461640) (lf 1098963531162615828) (lf 1080992019110461640) (lf 1080992019110461640))) (node (node (lf 25840603750411) (lf 1134986279256612880) (lf 8707691955289546227748) (lf 25840603750411)) (node (lf 11215908654132681342992) (lf 7822131139562495524888) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 5302231113) (lf 1008901980485697582) (lf 5302231113) (lf 5302231113)) (node (lf 62129722695729) (lf 108862053597232) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 117108257235077) (lf 13691805772) (lf 1153029269094957112) (lf 117108257235077)) (node (lf 135802102669463) (lf 8265060162915189489688) (lf 135802102669463) (lf 135802102669463)) (node (lf 6510288969) (lf 8855446067257749012544) (lf 6510288969) (lf 6510288969)) (node (lf 1711436585126035516) (lf 129752774836312) (lf 1711436585126035516) (lf 1711436585126035516))) (node (node (lf 1302683) (lf 918844288233209928) (lf 1302683) (lf 1302683)) (node (lf 8389107757) (lf 9298077834343338311710) (lf 8389107757) (lf 8389107757)) (node (lf 1990885) (lf 1130493675819008012) (lf 1990885) (lf 1990885)) (node (lf 3211559) (lf 1153029265873731592) (lf 3211559) (lf 3211559))))) (node (node (node (node (lf 1138821) (lf 3359031) (lf 882782497342357516) (lf 1138821)) (node (lf 6510092319) (lf 123156241842254) (lf 6510092319) (lf 6510092319)) (node (lf 12953575599) (lf 105564793733166) (lf 12953575599) (lf 12953575599)) (node (lf 7315693637) (lf 1130537656284774412) (lf 7315693637) (lf 7315693637))) (node (node (lf 110510650499207) (lf 3424633) (lf 8560181044298291658772) (lf 110510650499207)) (node (lf 130303739125901) (lf 8855220860888101011472) (lf 130303739125901) (lf 130303739125901)) (node (lf 57730333745221) (lf 8265006130714777223212) (lf 57730333745221) (lf 57730333745221)) (node (lf 139104396091627) (lf 828752501791981604) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 1140973581) (lf 107212584894488) (lf 891803991590617126) (lf 1140973581)) (node (lf 64324987297813) (lf 7379472332187444281368) (lf 64324987297813) (lf 64324987297813)) (node (lf 12396716463577138528272) (lf 8265060178308352278580) (lf 12396716463577138528272) (lf 12396716463577138528272)) (node (lf 2007157) (lf 101165472350264) (lf 2007157) (lf 2007157))) (node (node (lf 10268893331) (lf 1008900885470511148) (lf 8560181070686570725444) (lf 10268893331)) (node (lf 4362543157) (lf 116558836432926) (lf 4362543157) (lf 4362543157)) (node (lf 2056395) (lf 9298239989218691383372) (lf 2056395) (lf 2056395)) (node (lf 1157563658807279808) (lf 1099008061853302892) (lf 1157563658807279808) (lf 1157563658807279808)))) (node (node (node (lf 2483101701) (lf 3195205) (lf 1062926485121859596) (lf 2483101701)) (node (lf 1351717) (lf 7084234350616960499728) (lf 1351717) (lf 1351717)) (node (lf 565315) (lf 123157516910646) (lf 565315) (lf 565315)) (node (lf 1892455) (lf 85221681332238) (lf 1892455) (lf 1892455))) (node (node (lf 13624254603) (lf 3506559) (lf 1062931982679670806) (lf 13624254603)) (node (lf 61026049810471) (lf 8265006115321614434320) (lf 61026049810471) (lf 61026049810471)) (node (lf 127556839309448) (lf 9298167914032467279916) (lf 127556839309448) (lf 127556839309448)) (node (lf 9298240007368015970476) (lf 1130538757407031332) (lf 9298240007368015970476) (lf 9298240007368015970476))) (node (node (lf 139273) (lf 819741998096760862) (lf 1062957271447273520) (lf 139273)) (node (lf 134702859460757) (lf 7084360455804573614104) (lf 134702859460757) (lf 134702859460757)) (node (lf 64327672045589) (lf 7527172402059630149686) (lf 64327672045589) (lf 64327672045589)) (node (lf 2023543) (lf 1044942876092203076) (lf 2023543) (lf 2023543))) (node (node (lf 1677910037) (lf 864790095440904244) (lf 9076861042636729712710) (lf 1677910037)) (node (lf 516139) (lf 7379481342685233922078) (lf 516139) (lf 516139)) (node (lf 14832804045) (lf 1130494775062216712) (lf 14832804045) (lf 14832804045)) (node (lf 3260681) (lf 639585917098639368) (lf 3260681) (lf 3260681)))) (node (node (node (lf 13221798021) (lf 3244369) (lf 1098956382188994574) (lf 13221798021)) (node (lf 10847144907794593103878) (lf 8264852992934283558928) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 125908377215173) (lf 123158993305676) (lf 125908377215173) (lf 125908377215173)) (node (lf 16040911015) (lf 882790749048438804) (lf 16040911015) (lf 16040911015))) (node (node (lf 112711552868493) (lf 878307490117713936) (lf 7231871364596804927524) (lf 112711552868493)) (node (lf 1071961176664227982) (lf 9298113855443775946768) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 990904631520952460) (lf 8855301942174068244526) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 1080995317913796782) (lf 1071947981182058534) (lf 1080995317913796782) (lf 1080995317913796782))) (node (node (lf 7748434236364146507923) (lf 1134993975838007326) (lf 140753326932016) (lf 7748434236364146507923)) (node (lf 65424633159703) (lf 7527136356769936703512) (lf 65424633159703) (lf 65424633159703)) (node (lf 16577618071) (lf 8855337980866691924032) (lf 16577618071) (lf 16577618071)) (node (lf 7047159865) (lf 1062958374113345606) (lf 7047159865) (lf 7047159865))) (node (node (lf 5973155865) (lf 107215269249088) (lf 1153052362060709992) (lf 5973155865)) (node (lf 2056363) (lf 8855256897381701435422) (lf 2056363) (lf 2056363)) (node (lf 140752589668572) (lf 1130534357481406472) (lf 140752589668572) (lf 140752589668572)) (node (lf 3522845) (lf 891787497708060680) (lf 3522845) (lf 3522845)))) (node (node (node (lf 13355786375) (lf 3211625) (lf 675621313871790100) (lf 13355786375)) (node (lf 15772016811) (lf 6641602564839673528336) (lf 15772016811) (lf 15772016811)) (node (lf 13490512007) (lf 783720898397323308) (lf 13490512007) (lf 13490512007)) (node (lf 7449976939) (lf 747682760361295894) (lf 7449976939) (lf 7449976939))) (node (node (lf 81605370723245044590043142) (lf 878288798956634136) (lf 8560181053094384680996) (lf 81605370723245044590043142)) (node (lf 1466419) (lf 94568200896536) (lf 1466419) (lf 1466419)) (node (lf 6510207049) (lf 8855392014166615818286) (lf 6510207049) (lf 6510207049)) (node (lf 132507192107241) (lf 127553751547952) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 954846693886673028) (lf 15033172003) (lf 1153030368606601272) (lf 954846693886673028)) (node (lf 135802505322663) (lf 1008889885857792024) (lf 135802505322663) (lf 135802505322663)) (node (lf 778333) (lf 7822338331533634011208) (lf 778333) (lf 778333)) (node (lf 9445872513900345131196) (lf 138005084799064) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 1279072875734794252) (lf 954873085252239432) (lf 1279072875734794252) (lf 1279072875734794252)) (node (lf 16980123837) (lf 1134993975838097438) (lf 16980123837) (lf 16980123837)) (node (lf 1990887) (lf 137998104920076) (lf 1990887) (lf 1990887)) (node (lf 3326247) (lf 1044909887320686600) (lf 3326247) (lf 3326247))))) (node (node (node (node (lf 1138823) (lf 3359035) (lf 1098955282677366796) (lf 1138823)) (node (lf 532497) (lf 1008922875703066708) (lf 532497) (lf 532497)) (node (lf 12819226783) (lf 123156980039726) (lf 12819226783) (lf 12819226783)) (node (lf 6778560549) (lf 140754333827084) (lf 6778560549) (lf 6778560549))) (node (node (lf 110511187370117) (lf 3375485) (lf 8707908119275567382548) (lf 110511187370117)) (node (lf 846771849111306380) (lf 7822230214356251344912) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 5973286921) (lf 7822320301741961707564) (lf 5973286921) (lf 5973286921)) (node (lf 139104396091621) (lf 1130512369127571492) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 26939175854089) (lf 1008895936929988632) (lf 9003074048749571244070) (lf 26939175854089)) (node (lf 93091568025196665124454420) (lf 8264916047727113371672) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 1745107) (lf 1135006070466002996) (lf 1745107) (lf 1745107)) (node (lf 68727329169461) (lf 1062950677531951160) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 100615582834823) (lf 819750794189783086) (lf 1062957271447437380) (lf 100615582834823)) (node (lf 106115288719541) (lf 6420241643651337650206) (lf 106115288719541) (lf 106115288719541)) (node (lf 6510321741) (lf 9298167936022699835476) (lf 6510321741) (lf 6510321741)) (node (lf 3195139) (lf 1099009161364930670) (lf 3195139) (lf 3195139)))) (node (node (node (lf 2483200005) (lf 3342661) (lf 8781713105571002810380) (lf 2483200005)) (node (lf 10773348923200854310916) (lf 7822104113566684741648) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 1614019) (lf 116561118134336) (lf 1614019) (lf 1614019)) (node (lf 7047274535) (lf 1062934733740933134) (lf 7047274535) (lf 7047274535))) (node (node (lf 7453250302387237781643) (lf 734173610343907344) (lf 828744800714293270) (lf 7453250302387237781643)) (node (lf 91277957943850287122169870) (lf 7822320286348798918672) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 13758980235) (lf 8264952088618760306734) (lf 13758980235) (lf 13758980235)) (node (lf 7584211047) (lf 137999849750566) (lf 7584211047) (lf 7584211047))) (node (node (lf 79724123619464) (lf 878307491057238046) (lf 127550328864816) (lf 79724123619464)) (node (lf 9002857885867424759956) (lf 7822230218754297856024) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 102762974726248130400632852) (lf 8855337975369133785142) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 16577880247) (lf 1071964473856475204) (lf 16577880247) (lf 16577880247))) (node (node (lf 1677910025) (lf 1135006073083625524) (lf 1108013059601662040) (lf 1677910025)) (node (lf 1548467) (lf 8855220868584682405918) (lf 1548467) (lf 1548467)) (node (lf 794719) (lf 1130504670667014152) (lf 794719) (lf 794719)) (node (lf 3244301) (lf 6789068426640514777096) (lf 3244301) (lf 3244301)))) (node (node (node (lf 1543577607) (lf 3211609) (lf 9002839848374808018958) (lf 1543577607)) (node (lf 1035927981531652258) (lf 95667175669776) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 117111747289221) (lf 15033172046) (lf 117111747289221) (lf 117111747289221)) (node (lf 9076870068535266164902) (lf 85222083985428) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 7527046280383705464964) (lf 89619861979152) (lf 891802890870849572) (lf 7527046280383705464964)) (node (lf 62125695688749) (lf 86871619387416) (lf 62125695688749) (lf 62125695688749)) (node (lf 1062970472097415308) (lf 8265042160611307880494) (lf 1062970472097415308) (lf 1062970472097415308)) (node (lf 1974385) (lf 1107976778201088038) (lf 1974385) (lf 1974385))) (node (node (lf 5704458261) (lf 11678277678) (lf 140753863868464) (lf 5704458261)) (node (lf 93696104730989123407757334) (lf 9298023787849274884120) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 122059885166742) (lf 8265060184905422045248) (lf 122059885166742) (lf 122059885166742)) (node (lf 1693417238545760312) (lf 1098987171132375110) (lf 1693417238545760312) (lf 1693417238545760312))) (node (node (lf 101715094462601) (lf 1080969474624847936) (lf 9003083094431732973676) (lf 101715094462601)) (node (lf 4362575925) (lf 864777995108745246) (lf 4362575925) (lf 4362575925)) (node (lf 843877) (lf 1130538755527983112) (lf 843877) (lf 843877)) (node (lf 3211553) (lf 1098953083654111240) (lf 3211553) (lf 3211553)))) (node (node (node (lf 11208417415) (lf 3195245) (lf 8560036929110215540756) (lf 11208417415)) (node (lf 26941055131685) (lf 7527046280379342618640) (lf 26941055131685) (lf 26941055131685)) (node (lf 48933166964805) (lf 810742496161595436) (lf 48933166964805) (lf 48933166964805)) (node (lf 16040943819) (lf 1130512368188047382) (lf 16040943819) (lf 16040943819))) (node (node (lf 96216999387271) (lf 783715955561054232) (lf 1071946878650351652) (lf 96216999387271)) (node (lf 12148170899) (lf 105563317338136) (lf 12148170899) (lf 12148170899)) (node (lf 7583948817) (lf 8264961099116549947444) (lf 7583948817) (lf 7583948817)) (node (lf 132507124990184) (lf 130852286480432) (lf 132507124990184) (lf 132507124990184))) (node (node (lf 954862087250813060) (lf 16107462768) (lf 1107986671322464312) (lf 954862087250813060)) (node (lf 9076653869361651925142) (lf 8855392002071987912728) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1827037) (lf 8265096218100487585864) (lf 1827037) (lf 1827037)) (node (lf 210014640652382) (lf 1062977065811017832) (lf 210014640652382) (lf 210014640652382))) (node (node (lf 105014031999119) (lf 1080973874818842696) (lf 105014031999119) (lf 105014031999119)) (node (lf 1135012671898681516) (lf 8855446048566051340318) (lf 1135012671898681516) (lf 1135012671898681516)) (node (lf 1925315) (lf 1130511268005314572) (lf 1925315) (lf 1925315)) (node (lf 3359023) (lf 1153049057083326472) (lf 3359023) (lf 3359023))))) (node (node (node (node (lf 1204363) (lf 3506491) (lf 828739303156154380) (lf 1204363)) (node (lf 10625756967207314849808) (lf 1135039058432458864) (lf 10625756967207314849808) (lf 10625756967207314849808)) (node (lf 141300197744825) (lf 12080234548) (lf 141300197744825) (lf 141300197744825)) (node (lf 15638241445) (lf 747682759824424974) (lf 15638241445) (lf 15638241445))) (node (node (lf 900799099506311300) (lf 3473789) (lf 9076861015148939018260) (lf 900799099506311300)) (node (lf 8707709974640019669132) (lf 7379517363785671557136) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 110514274869385) (lf 7822338316140471222316) (lf 110514274869385) (lf 110514274869385)) (node (lf 139104396091565) (lf 1130531060825522212) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 3288473615) (lf 1134990677303123992) (lf 1044936275599491120) (lf 3288473615)) (node (lf 134702322573477) (lf 7084333434206809341976) (lf 134702322573477) (lf 134702322573477)) (node (lf 1744981) (lf 9298167918430513791028) (lf 1744981) (lf 1744981)) (node (lf 139104664330421) (lf 1098979474550980664) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 10671546515) (lf 918829992434565166) (lf 9076843027138708570180) (lf 10671546515)) (node (lf 105565532897460) (lf 774706002561171486) (lf 105565532897460) (lf 105565532897460)) (node (lf 8389369941) (lf 698136016694919176) (lf 8389369941) (lf 8389369941)) (node (lf 3449251) (lf 140753461534830) (lf 3449251) (lf 3449251)))) (node (node (node (lf 10000343173) (lf 3260743) (lf 1153055654421626892) (lf 10000343173)) (node (lf 810742502000967812) (lf 86871082516496) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 1613893) (lf 112163608428616) (lf 1613893) (lf 1613893)) (node (lf 7986798631) (lf 1098963530759962638) (lf 7986798631) (lf 7986798631))) (node (node (lf 5167521805) (lf 13087408144) (lf 891795195497594902) (lf 5167521805)) (node (lf 131403384971431) (lf 918813494055895056) (lf 131403384971431) (lf 131403384971431)) (node (lf 7315497029) (lf 7527091332868290822190) (lf 7315497029) (lf 7315497029)) (node (lf 7449960495) (lf 891803996086911014) (lf 7449960495) (lf 7449960495))) (node (node (lf 9731948680) (lf 86866653634590) (lf 1062977062656868400) (lf 9731948680)) (node (lf 1499191) (lf 7084369463003828371480) (lf 1499191) (lf 1499191)) (node (lf 121510330671253) (lf 1008906378532208694) (lf 121510330671253) (lf 121510330671253)) (node (lf 7986913369) (lf 1107993270875504708) (lf 7986913369) (lf 7986913369))) (node (node (lf 48932092846103) (lf 1008906383028650038) (lf 1108019656671527000) (lf 48932092846103)) (node (lf 1564851) (lf 810734799580200990) (lf 1564851) (lf 1564851)) (node (lf 1843423) (lf 1130512367248523272) (lf 1843423) (lf 1843423)) (node (lf 3277077) (lf 675614716802023432) (lf 3277077) (lf 3277077)))) (node (node (node (lf 2617368583) (lf 3391835) (lf 891790797451083790) (lf 2617368583)) (node (lf 1400875) (lf 109960827043856) (lf 1400875) (lf 1400875)) (node (lf 8412670170696942895236) (lf 131955623329876) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 132506789404873) (lf 1062934734143586324) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 1171471) (lf 954870333050617872) (lf 1071946878650023972) (lf 1171471)) (node (lf 35737416605713) (lf 7084261376612771282968) (lf 35737416605713) (lf 35737416605713)) (node (lf 5302181903) (lf 8265060175009817395246) (lf 5302181903) (lf 5302181903)) (node (lf 7584211049) (lf 101165472088112) (lf 7584211049) (lf 7584211049))) (node (node (lf 83418980840614172431630340) (lf 13087801408) (lf 8707746009480191049784) (lf 83418980840614172431630340)) (node (lf 105015777091751) (lf 8855337958876459368472) (lf 105015777091751) (lf 105015777091751)) (node (lf 1108007568218308758) (lf 1080969471202017344) (lf 1108007568218308758) (lf 1108007568218308758)) (node (lf 2072701) (lf 140750777180230) (lf 2072701) (lf 2072701))) (node (node (lf 101165338640532) (lf 1135014321366990912) (lf 1153056760375722092) (lf 101165338640532)) (node (lf 4094074925) (lf 918821190637289502) (lf 4094074925) (lf 4094074925)) (node (lf 843811) (lf 698139315498287116) (lf 843811) (lf 843811)) (node (lf 3227941) (lf 882780299661443080) (lf 3227941) (lf 3227941)))) (node (node (node (lf 1122313) (lf 3244399) (lf 1071938082557001748) (lf 1122313)) (node (lf 59926672416805) (lf 8855211853688846254096) (lf 59926672416805) (lf 59926672416805)) (node (lf 7047028807) (lf 7084369473998944649260) (lf 7047028807) (lf 7047028807)) (node (lf 1941613) (lf 1098963531296833558) (lf 1941613) (lf 1941613))) (node (node (lf 6420178585566483398790) (lf 819738699561877528) (lf 9076861023945032040484) (lf 6420178585566483398790)) (node (lf 16308920467) (lf 116558433779736) (lf 16308920467) (lf 16308920467)) (node (lf 7584096333) (lf 7822284277342989189172) (lf 7584096333) (lf 7584096333)) (node (lf 7986913395) (lf 135250333057072) (lf 7986913395) (lf 7986913395))) (node (node (lf 84022336846697872777953286) (lf 783720904101576748) (lf 9076843020541638803512) (lf 84022336846697872777953286)) (node (lf 1515577) (lf 94568603549726) (lf 1515577) (lf 1515577)) (node (lf 1810587) (lf 9298167929425630068808) (lf 1810587) (lf 1810587)) (node (lf 1720439936224313406) (lf 1099005862830047336) (lf 1720439936224313406) (lf 1720439936224313406))) (node (node (lf 999903581552459918) (lf 112155421147203) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 532543) (lf 105564659515436) (lf 532543) (lf 532543)) (node (lf 1597603) (lf 137998105247756) (lf 1597603) (lf 1597603)) (node (lf 3178801) (lf 666609713886167052) (lf 3178801) (lf 3178801)))))))
set_option maxRecDepth 524288 in
private def p37301 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xde61bc83bf06f54c8601e813526414d2602e81f30301152628b8548a68f186c3344881844622029a2c7e9268722243dd5341802200340d548818c6e018c12847c391021f0a19ec07508e10ce619e83b706714cfe2d4933d8b7e1732424c07b10914cee0ca85c30ab14ce61138047047d4cde0a3816c8e5b404c36f90148e4f16a42e646b38e5a179c39346af8d66179435753358b5a1e042e847f5910e1fd26b2c7130e2a3592999c78b0ba5226631582468a7b14f42c947f9856e226444d87f8a66319c4366532f8156034a996c7010e494cae38086270e494c9e36a86f683ff0eec1da85c103fd41a62d6878a84bb105420b825ca0af104c1b95053a0d2414a82ad329203e4c9c8105053a0a641543a49056a0d341a43a7874b20c941a6831874d20d121d64118874a6534ca4818874b20594ca63a7874d20694c9e3a49024846f08840198285046d4c96380922ea647051c0b940ff815603fa990c0ab01ad4c7e3ac878ca63b1a9c3c452af88120fa490b82f107664abc44b521583ce48542c9531b8ca6097298cc211040a2baa98bc40f24c14c3e21b85a90b5611822eac219261d174e2ea85770ba54c564588821876620ac410531386a64c4645588139122204a987c211040a2ba2986c5e30d994c2e39d83710aad4c261b38556885b086421653078b821732982c2170422081456f530381560352980c1eb01a94bfe0558100a28b047409481331ff944f689e9144a5fb08ac1348026a5af016c96b52fb868e094297cc2a715094bde2078422a5eb0a8c36752f380361802978c64108d146fe32786ce88d310c42345177a37e1d2c3a49176a37f462c3a791bea5df0bd41e952ed8e821cfc8b852eb8452193c30052e98da21ea2973c48125714b962518662a5c7193c0368258a577193c95d4acf854e2a2a54dc2a3020d2a5e5678a9b0e222a5a567c7130e2a2b3a970c0850fbb1f7496fc8950f55200e4448802a5bb197412792db8da221b23ffc8930ffd4b4e0949016a5734ae49698084a5b34aac42552d7886211a496ac085107320e4969c8930f514b461048a3ea59f006400f8100a59b126423f8dbea597099c16352c989be2ad2963c7111cd14b1629992c3913a214e4488852a583010c22f52bf95624af61038a50a5771bc436547078c021d6c3838592a57310c495bc83908d54ad652e92b3840e28fa958c6430cc94abe4538816a55b0ff420e488f913a1d543cfc79f111d1d862cc8760888f10bc223446588621192955c89310714aa62bf8591099d4a9e1108236a54b084c55852a39446081c51752a183e628fa94fc2c70d9d4a7694e8da7035e368a94ec1c1036e390a94dc6430cc54a6621786090916111a94bc7b70fbd4a5638f8770a527051c0b7529183fa105c08340dd832a170c10040d981b2003c06e5203882a480a947c5af0896133a3b9c3e70d161d9a0fec1e703f910b6108821716a905de2d9877282e305c400881768857089c020862906520912052c42d076a10aa051c0a5001a028a3ccc04d08b51e5e00587990f2d451689b911f0e8e451289ed28f223a1d1489e528f8e9e1d0c893528d8c3a1162945c22906c6096a944c60b046d4a1e1bb855905ea145c0ba52858c361992941c2fd07a54a062d784d2a4ff10dc113804f004d49f624e92728993188c2648460a4f7099c14b47bd912a1ef243ec89310f949e671e8e3b0b2549de315804f08b920d64338834a4eb22543ee52738c8e49c23f1c14907a51e763ce87e2816f07ac05b485991022162938c43908e149be3268655059149ae21c926a863f0c7c31487050e5549b633886caa4d7195423852698ca6096a933c22904b949960a581aaa4c7051c0d5416782c6059c013526184ce0b3292fc5af0a894976114865504b9496e41887b791121eda92cc3ef08511efe44087be90f3222443c52578e021c8a92ac7590ee5494e44a882e9093195412d4007800e0004307868d088e21e444488308f431e8442447f391361fca928c83510ce1f82927c5b309a949361f6921ca49720bc44a8856a493202c44887c8a48f06540f15245905e2254437524383ce07ac08052418e260f8c3b2523f8ce21aaa91ec80b1122227291dc64b0d95229645288a7100d48e613382c88cdb178c39d466b8cd6178c33652378bde17d436552358bc6179436552338b7247e2918c7a3114148be325873aa41f0f94907522d8ef648ae8f58896a45322a4913d1ef242d48962dc86b90eed488e1f68422a42f0f8490b5221873a47a290fc22b045a0f4a90ec2670539486e3ac83f50d4e1dd290cc069013e003c08047a78f4e203c1a952178b4e1c4c3b247c791361f1a904d209083948560a681fc9013226c404521385e20c52908c457004d483e2d386850ecd483617a920b84ce0fc41e95209a3de209a903c5a70ec948160b481e4a407079c0c981fc9053186c33146d38c4e117a368c8930fc9041e36885ed0da504160828017020d1e963d288288ffb1e943fe486b8d761ccc3bc47958d7216e439987768bc31e5443585e0a4031df48ffc2b723fb22b43fdc8870ff547ee2de877ca3f31ae43be51f7881e1e2a3fbc8a70fed47d60a38026a3e7079c0ff51f18a2e151a8f7c89b11311f4645387d0a3db22bc3eac8690fa947ae45388a4a3d30fac21151e787e20a628f2c8a5114e20923d1c7a30f99) (ReplayFast.packedGroup 6 0x4b6428850fb8dd61b8c87d5369a6d24ddaa0cc4c125314bb697692f0a7e3188c22e53d3a6a619aa9dbc5c918894db6a138641054e4bb29a9c78701494d3e45491ef241d4d362e091f2a68b190c936504989be1374824530b81da4d1412752ed90861fbc12747bf8c9e0962005c7bf00154b9e5aa820715d14b7608e8133208d039e0738796a583019c9b85295836a4eda944c63f25cd229e329930a913701949a748958c6e4b72449c63926d9224603392c091130154a0248878dba4fc2434c05926e5219e21b935290cb019c9a6486380ce4f4a430c73d25d90886110928890571d6494a4235844208d2119c221046508e61108238888710bc2214445885e1112126c2230499093e111824e88cf10c42334823891e50623e7c82b0f9d2076434881c8f67208c3d9484190ce2102422c8871089202e448880a9037226c40d479b91361e6a42ec8a710b9203e453880e909f222442747d991121f623dac8950f691e4e44987928aeb21942ba485f90c215d242ec85d0ae9207643185749037217c2ba43b390360eca40cc81d07651e6e40c83b280171e6c00547938f26002a9aec76b0c424d72a13c64100ce509626f8468a7ab01849ea537780ce4dda1b7c48506dd0cf621c833c84bb08a412e4899844e226211bc611046d4bc603392f081bb079c06e41778eb205da3ccc4370f31508e2079222899310dc264528d886e4a320a7c1e9029d1c363ad870c84e708ac13942598452096212bc22904ad12ee21d84ba848f089c1234245844e0912120c2270481090e113824284ab08a412a445b886e116a230c43708c119f63ae867c8ee31d643b8476f8eb21dba180c22d060108fe113823e83f7079c0fd420183ce08020fcc1e703f11dd63ac8774a40f0fa4903445d886e117222cc43708b10dc603b8370a6eb01dc9ba525d80f6497293bc43724ed486e2d9921aa08b01840339044a8430b14083541f8316009a150c5d90d890a6e14d83b90541507624f92708a7f123c29f541b8ca249c2950c11b2541506601c853ea82f1934938539f80de49aa971c6710d514836311939e903f104c90647cd8f9a0ecc434881e84b701b411492e30c9e0afc161825aa82b0c0c0b9541380da4deaa08c1f315ad1fbe41187ee84b7096ca07c35907a54b7611182a90dc24b7295bd2db0cb949a621892b710d90dc6114837124d14d869b0865ca70f08a41b2865304ad4dee114938690a3226c42853518c4e4dec3b5851f26560c0c0af453f885e18249a8453d8a7e14f2224c42f089109461118250a76b088c31b93b4a6db088c9ea82b126d950360868084a63701dc11483712635502e310937aa8130134013484984522122a03c02d0392021a9afc22326bd21261b18848a80b18dc9b954038c1218c4370865ca8031c049c7c627271d4e1e32993868ce719cc2c953ff825a02129fec6710ed61aa243ac7b310ea19729fdc8750f654fe64178086a7d707649f5539da5d202022a8c55127391ec63d882e910ce20129fbc64708e649c29fac5af0a8d4fce3238471887201bc2384877912a21da3dcc8930f7121fe444887ea7e30a0c30784c50d194fbe3f282e8a7db042415182e88fff088c3ff53eb807e02829f4c283098a030a004c00902fd4f9e20d82ea902f229c40b83b2a713191c9c453e58446045c153808925d209329f1c64527c319a42f3873aa7bf05140da852b0072057a9eec3f106754dce1119372a7b704b404453d98c324f5e33886ef0d594f5631c84e308d14b0621892c0a7a70d149bb53d1867e4f3e380873aa79b10e432384a108e14f2e1148848a793074c05053c7807e026a9d8c06727614f161f682968f771eec41e53c38c361bcc95852b791264ada3ddc8890f7603aa22fc43708bd4f06234934381da4d0c41e53bf8c364ef63228664a583190496047ff849e0bac3f2c7ff0fc94b061a292c0a77710341b983b708454ee6324939189464e429dbc0390a5605142248185105a1f0644987c0a76b0d14128539f886e01249cf53b386560e9a9d8d36b26d24bee11192fa8d1b19bc34653af865605c29d6c61d094d4eae0a28184a75301148fa53a78be24e962f9802686b70d6c1e953a38546040a9a6c431069e4d349bb9369a6d221029d0c4390c32012424e939f899611729c4c61d27114e762a68592a5834b049bb539b8336078a1b7c05b26d50dae1b5836f07a54e663779330a72f073404453958452096a9c9c647093a4e4630e866891072104362886711054e3e2a0832b0e514e3600f80daa717088c02c92fb8c7e4bea045d1f707a50226044800101154e2624e8662a70f0d9412d5385885e00c422453838dde190c36753818dde49b29bfc6ef0d9d4df69ad86a8a6f71c043b58722a5bf09bc1e9482fa5be20ba9bcc03126b14dde111864104a14dd6324928a88d710c42355373854e093a9b8c4310c8211aa9b7c2a302114d5e2189356a6db21049b4824ea6d710c49a6536990ce1fb29b3c58309994d96325922f0bea1b329b1c5f50da94d86955886ca5834b043f7535f8552093a9aec6ab26b717d43915359885e184c2948448a6af1ecc960c823108611aa2aec439093e4b022adc55b0b0215729aac07b24d54d4e38086270c014d4629584488da710dc3694881869e22029a7c43108d606043e1883ea69b18f4235534b90ce1ec21bdc06b0141)) (q (ReplayFast.packedGroup 6 0x1f0c8d7889b252a472487f81730c2e4e7a0b9d295239243fc03593b9269205cc8d181470076427ca5194aca7734a548e490ff229a0c0ca5481d303ae427c19c80370c3608e43ed87e10da220d48ef94ad2346128c9dc87bb22324764033864126bd52b62958448a95301ac04d417380d64d248d1803b02e6528e41b879d0472026c97cc1d303ae4be29cfd349234505ce01d84490a3e14ac84f81d302e54d2603594aca5f3461c185909ea52b43fc97c914d0052010c01f803d2346427c81d852b04fa4a5244dc279237a010444d91c925f31d3ca5e91869137010413c87c3235e01ac8de914d1f2a3e4ca61861f013e52f488c8473230e106c97685c9026647645338a5d0c86174c3c386648f8709e403591bd229a1f0c0148043008200fc01e91a321fe427c81d852b04fa226c13e92a1252b123ca66489b88e653323e1c279237a226c835843900d6453494a91190f8611cc24f84a12346472430486370dd619740d9886f2076494c0559321104643fc84f822723e94a8693991c8a52b01ac32a92711092461c25094aa913709e48de80df0f8612848e492f910c7446442494a28f8701ac04e81d7230e1f0ca5547eb80be0a9c31b87fe8fcf1b849ef47c380d649ca13cc279207600f444d91af00de1f0ca5991c88f8746f443187c30c6e446431891d9294641ac865914d1f2a3e4c12d83b503f24a82148c291047d1f0e44d91af00de432c431906b00ba09e481d803d237a453494a9119054e093c3f387eb24a61f0c97c809d035a4e7c8d1934903b21b4c8bb539f904652a297cc47329754a5644d91af00de432c431906b00ba46f48a6939f08e6127c8d1842f0c12047c9e5833f252a427c97c94c0a73f226c9cf91aea6934d2484f489ba962432a431c279207600f48658069013e026c23981ad295e446403193b5235e190423588430fde218c8c381d9213e051444d81f101fe0a8c12753b588e601a424f84a123464ed48e454af80d209e481d803d0136027c05591bd229a08a43df91d9295e46bc21c849f094219549e580272346472437b825908260bec370837703b2427c0a781330a561464566545388fa11aa3ddc64328a509e68de827920d61eeca6554cd8c2e4a9c9288448a99701a405c914d013e010c02091a321fe0a6c13e8489024e29d23ddc0b90f7652bc8d7849f234613442608a608f77049c8a64279a1964534054811104f211cca6581f129921eec97cc03f25f2026a3ddc05d229a01bc03691af2232190415387bb08d54be606f914d01220764a2b81f9230e106c88c841708224be2a65d4c1219553260f6909ea987192430f939504b2091440f8242a9834a848a64a458c56091213cc0a3229a044406f80b9219607b484f803f03b2461c20d81f3298a291c13c834387da108c140c3c1053909e68a68111219607cc20d8a47298643fc06f94c1050209e41a19221047d0d0e1fc840f081a290c52282ab0686531e98a8778a98b170c0fd54c38222037c05c822f04fa0a6ca60ca7328aa2902a5fc62b0485520608e9480a97b01ac0eb809aa977127ca5254b9808208fa9efd41723b1002e01c842f028a002c9ef54b7a7e646baa5ac06f2967128404f53cd80de4f32a58c179295f118c2ad54a9a952427aa56c0430946027aa55c74f23914c8601d860b0cba21bc9299275088e4a9c25e8275264152a63a781d9230d529e3a791bca76b18dca5594a9026a026c9da94a728594ed6437886d24a61b448de8823213e07640e99187276a432aa55c03d295340ec0d994a78dd64532a52d1a320d64b6c8a654a38e9e461aa0ac03b089208e428f9414a5b718dc96d54a18e92477226bc7ab0f5249d43688239254e093c12883df06120984200879b10220d4a268c4d10af6135a976c64100ce0aa426e92eca8ef00e4a3b53a38c82019c36893a3049d527e35086f6a86f0b1432792668f7f0b143df41b3a86e50620bfc145036605faa4ec06508d5526e1cd8422a93310342125439806a1304a1c54978fea2062a1cc50f109a212c92992ab28714d0e03093d505564d0aa4ac6eb0dbe437aa49c2f5066552463298258a91f09bc300548d829e009aa37d2ab28dd522e15586c48edb1db435954898a821182a43c2ab151552162f686a8864b0c9421083a68cf319e4056827281df01740775483882210a2a40c5c90a2151fea219418a4b7183c05480350506030c92d8446a8fb48d4958547b8c864e02077c1f301dd4d260a29348a8f312fc94c450da5e24b6428654778a561112a3ac6190cc94ed603193b4a8e70cac2a154618b925182a38c5a90a894db602f936ca8df21b4a1652dba80a1bac96d546d8b561332a35c67110cd51a601e813ca83300d4a0c54678c261122a32c3b506f9518e021861d08b9518656b943f1601517e153930aa8bb01b4050545b8c8a19a2a2cc2091889515e0fc8415082e0952a2ac41103f1514e3798662a8a301b404f544f8c8a4e42a26c2290c9e4e5401382fb029d512e2eb8446a89335cca1f8bdca88f16ac26794458b061732a21c84f1061510622e845b0c4e151aa1fc5c103f51b4e2a086d2a87b3a5474b8592a87713042235439888e175c2345437a48a50b296dd2db285950d6a168609007221bca19d253089150a6a1492f0a86318d4234540580be5012a17c637049d50b6304865ca85718d437584692853) (q (ReplayFast.packedGroup 6 0x4ea487f94c3008e012c81d94ab213d4ea602e8ffb237a125c1148075087250eca72903b213e02ac9d454a181de01d49fb94a0a9cf09f417454a1a3b2453402e8ffb2942427c01694af01021ea4368935f22321eac92980ef00ea3e547c994e3234652ac81d94e521fe011ca6154e580ba3fec0168617295a46f2a71c07524f95286077807500ba3feca6e94a10062537e93e91a2a94345348ec80ef00ea01747fd80850f561ea43d692530da2200c427935f2232537ca50903aa9c3051c86554dfa9be012c02690ff2876468aa6fcf951f2649cc24e91a32876530c87f54a1a3b245349af911901de01d432394a104b14d7e31d935ea94301148a691d901de1b8c15182e904ea02ac06d84bd0a261ade2e491bc81df45348ec805d1ff641ac15581170d6e461ca6f86d10f72528488c93752196138407754df8d6e461ca6d805d1ff6453408b80550f520214a6ec05d1ff6125c8de54db80ba3fec014802f005a43fc84f94d98c3e534e19382448d6f01747fd914d022e476435b8031234646f40e894d30f52125c04454d380ba3fec36892ab2942534c88c91af00f649f235bc05d1ff6453408b91d900aa528c3d492ab29a61adc8d754d3a8564f52a50c63b10d1520618694d28d6f45348ec82ab00ba3fec08b805529461ea43d6880327ce520436886b726e6528488c548180ba3fec02a914d022e528c8ec94d90f5a213c23991bd0dc65202a6cc4e123b1528e02e8ffb29460202a6bc07924e5535625e94bb8c2e111a086c63b00560434a5d54d38c2a08e2a1dc6172875534631c802b024a533e26e92d6a99b0bd41bb54cb88e619aaa64c647093a4d1aa60c63b00b20464a5dc2b1296f0214974824ea9670c0c1cf54b1892246f2a57c05d1ff607248de54ab898251dc8de54a980ba3fec9ba94a5a30e528e0e891bca94301ec9395461893a1172a24c65504b14f7e31c805b0056137409293df08d150ae02e84811ff550a602e81b71ff54f7e41c808285230c8414853b98dd611fc32e53b788ea4db29dac041013d4d869b08468a747111c922865ca52b01a409a80ab2745218e019827d254d1eee3dd91de8fcf00e418582388faf018c1a2825084f318a4122417385ea104c1bb405d9f2a3e4c8de805d21fe01040b9806f252a472413c911927961f5c32a8259103e218a3ebd2952392017487f8041237a1f5c122427982e61f9c24f9295239209e49da94a4a73f15dc2ac47e7a29a05cc037929523921f9c13c8c4724e24d2632686f6a5430fc490e5295a79a05ca44dc0cf09a109e60b9806f08e609e4950439582d247c213cc495237906fe0c7814e82e706fc8d791bd08fa017487f889b0082187c12283f104f205cc8a6929520d601a409a80a1053a0f049108395230e106c6184395a07601741ca90fea64701ac0eb80a0a52b3e4c7ca805d21fe4a5488c861f04f246bc0b9810b237a453426f85c928521b5c37186670c86476294ac04100da530a577c61f0485226e02e90ff008246f4121861f0c5252848e4486384861f5e31494a0872b0c9ca644279a35e0e548d181730132023c239805d21fe01048de914d1f2a3e4c25294c30c3e44641228279230e4db48358135207613440e784c115f509e61ca91a302e611cc02e90ff237a10ac19391dd213e184c01c94ad105a4aaca13906b026a09e21cac4a3037f472402e90ff237a1d248ee874f0856461a02ec173237a453411781bf00ba04d481d829b006609f41ca91af08fa1f5c25191c90c161bac1108635102b49d4437865c8faf46f40b9805d037e04d4117829b229a40ec13e8395235e11f4600439580d2127ca0b9273229a476437191c90dee125464d405d80ba432c83581bf237a1724035839500be018488c91af0caa50721cac06b02e6042c3eb839509be13849ef91ae872b05cc08587d700d646f41ca91c924e646bc23e8c40872b05cc08591bd229a1254375942b0a2246bc42586d1280a218a02ed06b037e05cc08591bd00ba17243eb83952392205444d847d296d226e2e481f302f2512240ac4df296d0e560b9810b037e41ac02e91bd0b921f5c0f98179229a12541ca91af00de512427093de8faf4534239849f094646bc8e4839589be50aa004c05d0f721f0400480ea837f468c8de8489237a06fc0b9839501321f5c9db41bf872a07640df47d7a34646f484f852b188616a42a287c38b0217321cac395219646f40dc87c2837f0e5486591bd230e06fc8d18173229a12243e18099083617246188c4527a652aa3e1d1bd072a432c0b987c3026a41ac0f994608f87468c117914d20760a6c268827d09822c421cad1a302e6042c8de914d00d61f0c44d903b026a41ac24485c915de461c20d81cf252a1f5c40a821f03e24be484f81d307294be601d8617295a0c2c41b879d04710e5699b926306060cfc1ca52958076185c9299275295a112411c909f0a3e0c0c97c932295df075c8d191bd091201ac577911910924dd425280a095df453496d936d239246bc25080a0913745343e1803b0c2e46f413e92a70fc220d444d94ad0892427c28f81d32525226e24491bc8f8708bc0b991bd229a00fc01e8093213e40ec14d827d038a2bba0b9d1bd229a1f0c8d7889b21fe05cc0148043007e00f48d1909f207611dc295827d299905ce8de87c3235e11f40b9427983da40ea0b9d1bd04f2) (ReplayFast.packedGroup 6 0x43fc017906b00aa045ca5187ab24ea52048ee861b24a653e400480ef0c9e5094181830b213e051c331847329ea40ec14d827d0276289aa7ad4f5008a468ca0ac617282953ee2e191f2a9e353a48e4800929e203baa7cd4e923920024a7c94fb23450c3602e8ffb0c3a045c02a802f284a0c2ca51830d213e1ea48ee8541009a4aac22f8473093a46bc26f8466a9f7187495880eea9f306b402e8ffb20d6453408b8055006253e48ee80810f56494c8de849126b153e6a7491c9001253bc07754f780ba3fec018851f29621122a7ac0450a8205d2a12c05d1ff600bc08b805501021eac93a948123ba186c3d492ab0472175c30b91a30cc601747fd805508e61274a1291aea9e743fca78c61f256153be30d92b0a9db03bc38a92b10c364772a75c04502e953a6835800900ba3fec8a68117027e53963758a68a9c7096440f9394a51701dc94554a780960cb499b54a1809618a41988244a7572dc42748b789f2b012422d45df8c16218a1d3c62b009e1182175c40d24410026835914d01de00248e482bf8de6477a004d4a700110a463d5925328310a2e3d492ab2849002602e8ffb0dae045c077864f00aa3e547c991870012095c9e5939505860afc8d78019001a476487f94a107a60c6c18085e7048900268c3805d1ff61b5c08b80ef0c9e01547ca8f93067e0d8c1af835921960a2c15182bf04a60f4c0048029052243fc023804f009640ec8d1909f015210bc2498609028a02143d5934b0f2e21cc2ef865c852300a402e8ffb0c1647648d7927108e602143d587a90f5a49d43e0880310c608e4175903b0606106402283a7213e06b49d54009a30e01747fd811700aa52848d7927108e60a4487f802f0c1602143d587a90f5a49d4401823905d60c0c20c83a7035a07cc004429180ba3fec08b8291064240ec11f940d04ea1ec2a61c80305d1528602e8ffb00aa476487f8291294240ea8ecc635090e4762145c35906be03bc327805d1ff6015412c8017001a01ec8d784870c6a0a2c87f91d9805e182c35b428b9f2a3e4c8ec94a120760a4414554a18c6a01747fd84870056137c96b51d9847e090c19085e5031309cc1e941818bea179439440efa3b203bc8e48143207606240c090ff229a522e30586310dc22054431540d80560154a064181a37a52840c0934b10e606248ec80ef239218c4a16865d2346180c303874f009e4774a459186830306240a1903b00ba3fec0908181011152aea539186a9170ca4122542b809e117a43ac02b0c62049436f86b790ea02120c4c05d1ff603bc24c91c8828703bc8e4805d1ff612648ec80ef239218c402e8ffb028643fc3058189229a1b8432e887326964f6a2ecc4bd088d062602e8ffb030307348de41438d6e01747fd814320d601540c08115010906060a1906b23b203bc8e486310f524d2c43e8873229a1b8432e85d909c2522a0a1c189213e011c11386b7285646bc21c805d1ff602ac03a8027028652ac97f81f1295e530c04387a90f82067c0c090caa98701747fd8057033e432aa55c047285646bc21c822700ea02ac013818901de01747fd810b229a1bdca55805700b2432ca619118a957476407791c90dbe01747fd909f038202243d486d126be4464a5594c383424f2aa55d09f00ba3fec0e0851d237a07742ac85c90b7e2de20c4c047044e1adca1591af0872476407791c90c6201747fd94ab20d602ac03a8027028e432c02b94e1010a4d2c43981890dbe50b432e91a30c0e530c8ee418980ba3fec023942b235e10e411394ab20d601d40558027028e432c02b86b729c202143d487c10da2050c07791c925fe040c0f882a3285e062488c94cf867e4f2aa55c0470d6e453402e8ffb00aa476407791c90c621b841558117010a1eb49a5880310e60ba4a16865d04ea468c30388990662477235bc0ef2392476436f86b7299e52aca70c05d025e3feaa67d42b235e01747fd8031234600bc87f802d213e4764270906b015601d493f81472196538409794cea9c301747fd802d213e00c48d1802f21fe50ac8d7862b23b2138483580ab00ea49fc0a486b702064bfc20b80ef23921b7c01486311f2a3e4c32e860723ba150419886b3048e0fd4145c28b07a5533e02e8ffb10e64d2c04481bd23791ade8ec80ef239250ac8d7805d1ff600c48d1802f21fe1b7c016909f005218c408594c323ba181c35b865d09c221cc835934b015601d4044927f036e538235bc0ef239200a402e8ffb005e43fc01891a3005a427ca6191dd0c0e042c8ec86310dbe1974438884f0d6e1442a61c62b0a820cc423080cf048d50ae02e8ffb00b6476407791c90c6250ac02491a30c125284934865ca94303bc8e494a123b152ae37b8ac8a9531d248de54a18dc24532a15c05d1ff6016c8ec80ef239218c436f84dd26c250ac09784690c061824303802d107a468c8ee909f109e150428784bd08c150ae02e8ffb23b203bc8e4863109ba04bc96b53618c621b7c26e936081df01747fd914d025a03ba9d4c617295903be9d491af285647649d491af229a03bc976911881df52848d191d9275246bc31c805d1ff603bc7ca8f9300e652a487f802f299d52a602794c28da7013436954a1a3b24ea48d7863900ba3fec01894cea75303bc02e8ffb1f2a3e4c03a94a10002015c02c90cb223252a48de849701121eaca7192532346)))) (q (q (ReplayFast.packedGroup 6 0x46ba073c2c3213e52848ee805d1ff603bc00480d72232016407391af02be505c29794a9239114be025805d1ff61274a6c91a3237a461c01881d109b74fe49ac42c381ce46bc077864d0586468c26d91c923be1bcc30f866489b701747fd80ef0012035c88c8059237a0d360169407105e14fa161c15f01ce46bc0779417009e18ac24e8245239246f43a491dd065252aa0ddc14114c1039e07781bb2392187c073421f8a62519a0ddc21f213e52840dd421f843e03bc00480d72232190402e8ffb00b200b49ab808684cb4aac235421f80ba3feca52805d1ff6087c19381c1213d087e0d694292196087ca57909e843f057c11380090096051ca538245047e17a401392fd01560a720afc05d1ff6002403890cb036e00240388075235e01747fd821f2392121c16180ef01ae446432090cb00b20d34193909f005a021c3d486d1049e05149bb840100ba3fec2438059064e427c01680870f524aac97884db0f561ef419491dd0606057c2928264869b01747fd800900ea46bc10f91c9090e003407780d72232016412286030c5618a48d184a923ba00c460d80870f561c54a19426580ba3fec243864108620164111800901be03bc35a8303064e0ca484f91dd005a181c04387ab0f524d2c3de87970da24aac439815f049e4bc49dc852f04ca136415b87fd0ae90b0e077800901ae44648658891230d087e30f80ef01cf0afc95840d780e61efa004c21f272e01747fd906b00aa0b0c8d18031284a02143d486d101ce002488c80d721fe012ca6c87ba81af01747fd82c3234600c49cb906b00aa509404287ab24a6087c07380d7237a4d64a6f81d5219606b41bf927502a2002488c92a704720f7c8a6827727ca0d241a68817100e0c5206bd39700ba3fec83580550586468c0189425010a1ea436880092232536c10f939700ba3fec83580550586468c0189425010a1eac93a925301ce002488c85d70c6e111c8e484bd061a43fc9538275229a218c81d8045282a007c09f80d6843f461c9cb805d1ff641ac02a80092232072c10f90cb068a53a210fd4b100ba3fec8c381cb29e253bca7981f1272e41ac02a82c3234600c4a1280850f5a1f648de85c90712087aa79d39700ba3fec8358055001253a488c54f180ba3fec8c381cb272e41ac02a800922320cfca74d3e5229952c68c3939700ba3fec83580550586468c0189425010a1ea43e08009223252c48658345035a07cc0c354b1a72e01747fd906b00aa0b0c8d18031284a02143d5925301ce051c8de935923ba537ca5894f701ce53a40ba54ef81ce051c9cb805d1ff641ac02a82c3234600c4a1280850f524aac0049119035601e49b891aea963537c9cb805d1ff641ac02a82c3234600c4a1280850f5649d40738303296153a602e8ffb0586468c018939720d60154a1280850f56494c223927501ce012c02290ff2076030495354dfa72e01747fd906b00aa0b0c8d18031284a02143d486d1001244642eb94daa96308e419890fea72f01747fd82c32962468a161d1bd20d601747fd811929ba0b0c02e93971ff50b0e004911900ba3fec83587a90da20b0c3ddd1c911124532161c7a92556002488c906b01de1874a6e94270f7646ba0ddd4a923b905fe93980790ab1039e004911900ba3fec8358055213e00b40dd9187038e05fc08580810f56039c92990cb0586175c3208637235e472403c91bd29be1f5e016849129590b0e835805d1ff601540049119213e00b40dd9187038e53a20bfd09f00ba3fec0dd9187038e002488c802d20d6015408c80810f521b44a6d906b00ba3fec02a909f005a06ec8c381c7023202043d592530bae46f424b94ef0585039e3d487c10da21eac11187d7068a05142ee824d01ce05faa77d4ef239201747fd909f005a002488c81bb230e41ac02a81c7023202043d492ab284e46bc24e81e5146153be0dd94aaa9d3046404087a90da2536e9b9914ca9970c2c11941bba13e06ec8e494cb22995096a12906aa85718aca1554cb8012446402e8ffb005a41ac02a8117280a1fb49a594a3893202120ddd4af00ba3fec016906b00aa06ec08a80808377002488c805d1ff606ec87f802d20d601543d587a924a61b448a6811726e60c3c2eb864123ba46bc30d91bd092e01747fd802d01de52b48d187bb893a1eea0ddc1bb2299509602e81151ff506eea5781baa8231fb4239934b010906ee8358009223201747fd81170c3e00b402a80810f561ea492986d126e6175c2ee8641235e46f40dd8145219601e49398473093a0b0ea5691a283771ef402e8ffb005a002488c822320d601543cb80a92076011c12283030652057c29691dc801301747fd906b00aa03bc8a68117001253a48e481bb230e536c9ba94ef21964774161909f036253cc187c615061e02043ee8238858753a48e481bb230e0c3416190fe861b012ca6c42c3a9d247240dd918729b6002402e8ffb20d6453408b805505861f849a594cb01090b0e077800929d247240dd918729de477430a93752196536c02e8ffb254e06dca7c8009229a03bc58182d715e20b0ca7491c90376461c9ba90cb29f241ac0fc9410837753e4a7491c9001201747fd906b229a045c077864f00aa53c487f802f29461eac92994f5219606ec186942523460c0c1858617213e53dc0b854f580ba3fec0e594e9239201747fd914d29e2) (q (ReplayFast.packedGroup 6 0x321c99e85950b56351c2d68d510b52352c34580c107ca553c44b889f114221143d181ef2b763522adec261051156ee2dd84b30a47217429184c6ab731a74266554f8b4e0f9410387652482553c67d54598b5a4cf25afcb8916be5164ac98c46ab6f1c4c38a8d7aab3716b4acd55b58d8647fc3bf55b38d6a092420782c884af194c12b55b18b3249022bac575027d56be38b8314ab5b14740a755ab807e027aad4c3ef0f0a41aaad3c3ef24a956961f795a38f0a10a2614c5950b992d7e5af8b89152630a4600552780e60952614cc292b4a41aca7695a32a4e100c2038cbcab471fec45695a2aa4f53b4a9394ed1822310416b826101d20adaad2d4592b4a1e1445491ef241e3122ad2d5a5073616f48fc94dd1a61569661492f72b47549c8fd5067a19207cc83351fb881647ea614d5a307de0ed41db8c49241e102c2de889723d653743bd958b1851568ea2c84210ba556863c480a4ab3f1894121559d881e4882abcc3e529521c5c3e788a32af1566e3c29254ab33168c3b3559786561c92acac73305e24c543bd551b84ee0c425b0c36300ee498a5afcb5f17122a4ca8d8203161e56545b0920f112e47ac8fc8b58ab2b102c1f7878529da2d64a938b212466098416b80e923fd2d7e5c4959504062d7aacacb892a36564e3c385d2911f223c90354f18eaa53c43bd55918efe47b68f681f4ab1f1894120551b8406546aac6c8130765562e397819b06ed5626abc9587a46207baac2c64b0d99560e3c180a4ab030e74052557f820e473aabec5b729b555ee13082d7051155e634585a30ed155de8f592328ee7168c3b95575876209dc18955738ae214daab8c25320ad55be1ff841caadb1a6c3498600aad7024c0a055698e1e481aab3c3ff0ef5526e206949a95272a4c5c455658b6e5372ab1c7330ea948b691694f6aa3f0fd4a8f55618b561732aaec0cb2ab947e62dd840b23f1557e35d877caabb031401345838b06134aaa4c72f2a91556e311845ea41348243b2555985e2555e38b9538aaab225c8f595538b7a5372a19c59f0eaa50cc3b25551819e0502aa7d54f0e1e1c446a581690f86151aaa7c5a90b5a352c3888d50aa9b0bc4a9cc3e32a71547e2d6951eaa9701cc166554983361562549ca93040e30c2aa3c519029d551612980f7058d547e3c0951eaa871e042e95541912e4902a9fc5bb01d207d2a9ec2972a7718941225539862a202c44e8764aa6f0fa42d3867f0ecd54ae1f694ecaa47145c2ab4a93a8b22a4c2e9480d8b4e2032686c5ad29552a4e2de840b2a461e143c3952b07360e746868a930efa1dec35c87331a612a4e45491ef0b7a1e143c395232a560e6c1ce8d0d07da081462483e90b4e485c3b38a930cfe1a0c68380cf243a0a7409e814104d254d604681089a1b360469b8d0d24525372a95c7870f0a16f41f6952b1b02108c1df840d1a6e537445491ef240e485c38787111a1a0cdc0b48d78aa57508c2de840b2a56549c3be552da44205a41df8336aa571e1462488a923de54ac1f485a70ece19fc1a1552b817222a48f787c707da108c1df95332a5a033c1f48205240e485c2d381ef0e1e54ac54955338b461a0ca98c3e90ecd54be0b48336aa5b47bc3e39207242e0fa42d381ef0e1e341ca95c151066d54a60398026aa4f1aec35c8cd2aa4b179c8d74d098e221c4c684552384062be2152c2a506a154860348108aa3f1a7c92a551d8b5252aaa8dc20916b91d86a6e8711115247bc3b0551987161ccca6e87110aca53caa14c0692851545e3509515819e0a72a89c59f2481544619586b2aa1f01e49314ae1aa1e084c1038ae0aa1f2d341018bd2aa1b1704901550b8412081c6a6550987de53b2a52c4172949203617883e30e2e057418a880d10161e8c44e81ef0ed202e433f829caa0f1b0c3be550582ba4292a81c8a923de4902a80cc590d86306205ac0b50cf612eaa7fc0b903dd53f639987110b7210143bd922b240d53e62cf87110ec953de3889206a3c31ccc8f054f596ee080c5f954f38eaa53c63cf88aaa9df2074457453390a614caa76c40f085153a620782cca9c347aca6e54df8b72537620294db8e661deaa6cc27b062d52c62c08542a95f0bc440b54ab8b7e173aa54c3df0b3a0304a53c15d03dd529607c934ca8cf03e416654338f3e2272a14c041014150961018be4a82b080c5d253f98ca211c29f2c62904814e5e44e879f0ead430e83181f3218547d61018b7ca3bf0a5c13586a8a3bb151c2a191c9809a4fc28dec6210e4a46be2fa86a8a34710348c3c39723d14536025823ea233102c0fa877b02f21cbc1bb5039a04640bc3a69038a1ff187c12050cb995203046c2509f81d23062835c40d0736109a431c61710c540ee30f8ffb8082090a40cc055022e02023eec1c70fce1f7404447fd80e247d23ecc641049d1efe431812325c11eee05580da8aeb01cca1b453f81560502161c02f02464b842ef42bf8b8607f2077d437058a069c08440e782420222004c0092299017615b87fb10310026a6e805d1ff603bc00480d72232016407390ff005e5384042934b10e61eac93a92530586057c29791c9093a468c30b844904720afca76452f8c6e182c375865c858746bc077914d0012035c88c864100ba3fec02c94dd01ce43fc01781312571057e03a941681cf03bc02e8ffb02be039c23994170902) (ReplayFast.packedGroup 6 0x130c09595f090eb2064021803f10ea575e0f68e4e90eb15fc2c8804309aa21d240cc5910afe366c0218041007e1354ae995d71bbe37d42bf858d1bfa15142958c9e800f5754afc80071c02206401481e903d649fc0258ddf026237d42499479106e1ecc04481c91bf9001e00395f92baa16440f4857f03d6134c374881924fe012c6fa95d71bbe57146fe852b1c2a1bcc6c44819abf204c437495d50052574c6f286112c021f7c3f0880326960bb417482a32bca37741098818ac03574c9538de4abff016c0f581e702120b146f495fd8c82578aafdcf2f2bee3aeaafcc4c30b2215fc2698123050601fc1dd83cd053a57c2afbc0590c6e578aafac4730932057c7a555f38fc24d2c07355f1828229daaf5c481092e3d1aae8c82f010957360f581e727d30b14084525b898a496a70cc84910f74dec2ac487783da396a362c87b106a111a35bc58d0abd001e1e683c30d8a0b3415195d507760a740f581e7000e386401486b70dba21dc6cd8043008237d4ae98de50c1e0ba49538e73a4ea200243bc6dd05060ba4400887724ea221c11b8e73009e010c6d44e739b72010474846b78b2215fc7048dcd05065732003c3cd07861b1416482cd0546575401480072ba61adc30892a70fbe200c73986e905d139ce1e683c32ba20b32003c3cd07861b1416482cd2baa0eec14e859103d215fc0f581e724fe13540038e1982160402003c04b03d607a493f82a30052079c00393e90dba3864af5828305d2200440288772696221c0408e4f035a06c40e38e731e0e57be1b19340abd737d423d95ea9c331b740f581e924fe02143d587ad24a6200c70c53e99c123cdc43ac28310fd001e0f581e924fe000c43a800701121eac3d692530f6a200caf78e0927d23cdaaf7c6dd1c330ba41418df50c1e575c223400780ae016c0f581e924fe079c0d68e19000e06acaf783631ca6071c78555ef80ae001c42495ef038e074472b40078dba19bc6f180071ce557be36e866f1be23c1c003c283098a001a70cc05700b6398c7a98e7d038e212478d487580b611ccaf58e1910ea3d4aaf5c47310ea37e270cc6dd05060ba44008877110e3c9c43ac65506791ade01485910b0e15fc2c695d31bca3a9409186dd0d6e0ba4400880510ee4d2c4438e91009a391443a80e7010211cc02d95ee90eb07a40f381ad038e06c47478e6d06c606aa362c6c51c320eec1e6829d2baa21d4ae995eaabdf0cf4a1e46b78c5e19543248e951d3a016c30284870d6d57ae0f581e717fa0aac0848e1a9c3357ac1dd83cd053a575436288752ba61b7411b87df10f2200caf6888703d6079c70c81091c4d3866aea804d03d6079c08481ed1c3157ae1dd83cd053a575436288752ba60eec1e6829d03d6079caf58bfcabdb0aac08882e890eb574c43a55cd8086573243ace090b2215fc43a8e63009a573626a8f3710ff1314601487583da3822362d5d500961b1470481ed1cc51b162bf859103d607a493f84d52baa01041dd83cd053a19bc36e88751bea366c30786c51bd2096431786492b9a380243ac28310ea131463686c3193921d61418db910fe3aec12c86550c923c9c797805b090e181443a487f85522ff23f2c2a90c76016417487e5049d1b160f581e7055218ec02c824f0fd221fc362810909c23772af5c2ab02123772ae9d5eb2ba63812af5c27d05063a82af4d5e905560a9c76755e98b22161c2bf858d1c3e579e1549278abcb07ac0f38108abab0eec1e6829d0b2215fcaea8ef31bda57942698e8b050a130caef55e587760f3414e95daabc33aec1538e26abb707a40f595e0abab57541dd83cd053a07a40f595db04fe0a0caf08de4abc707ac0f3810924860a8c08594b6abb757541dd83cd053a16442bf95db09aa575caef55e18486089c2f48026abbf07a40f58985130e009aaeec1e903d6254c4aa8026abb70eec1e6829d03d207ac21b95d992a6009aaeac3bb079a0a740f481eb1c0a575401382271d4209f44a955d587760f3414e95d51d9638140f581e7086e10e47998f4f006a190403395db1d4209f430b92a72bb21f6aaedc5e9048557663689373049e4dbc71b55d58b2207a42bf81eb0452009c21b85e909aa575470295d904863a82aecc4371e6609f42608986abab15fc2c8843709aa5764aea4815902a0882aecc57f0b2210dc26a827f130e575e26184bf1be957562f495d50506130c4c355d584863792ae9c27f1bc957460859242ab9b07ac0f4927f1bea00a4020804b1b36377c24994350cba14c44398e0d269618a4ae881c72b9a37c2ae8c1eb03ce022440c810b02023772ae7c77f06960aca415c5b107e620aaae6c32904811a6636492708d231a4434c8600ab97188c31085428cef1d7433b8592ab93067c0d28026ab8f16dc2cd881aab8b145c2a242478662091a38ec26d05991a5e21b843b09991a3e34b868f0c011c6638c871d0c0155f613080e52af9570e20a85c3034e07f2ae0c5ef0bc61ca2adfc415032607e2adec5c3032a07eaaddc5c3032a07f2abec2d52a9f10243619200834710540d181f8aa1711b425251ed8412291a5afc21911952b862f185ed0d621bda549cb5f15262b825c4c40b23d92a4e5af8b891526542a91ec3d905a656f218cd23d06310c5e178957d114a0c5a123c629048d0b3e2748d4885970b3c1e082ca95272d7c5c48a93040e))) (q (ReplayFast.packedGroup 6 0x4d44a1e81450aa639b25b0ce091d4a398c2ef81c92be52456311843703d207ac35586af0bf2484226bc57f0b1a3c1c79d8f4309ae3cfa077c007087e1d3c3a4874301de15fc2c68db51ba237646ea84d78c42502c380876b2b2e1512077c00705221d0c3a4874f006224545b0882d24a61b44955886f2806135ca1686d71cfe03bc73e8e831ead3b6e76d864f0c963b5a76dcf9b0ca63b3a077c0ef0c9a19447cd4e7f80b2093c16e808489af0a44003874f122a2d84929886f28061d0c3a4843f0afe163431786350c6e135c2a195cb0a8a3a0c0778e7f1f363e7c78d87010ed6565a741c5870b1a3d6c75f8701114d135e0038edb09ae03bc73fc6f11f4e154c73f491580621d0c3a486090f564d2c92988730892500c28f8edb1d0618bc31a863709ae10e448a86f11f4e21ec7d2491580621824224851f09ae10e448a4e83a69621cca0180310c121eac92984490a3e3b6c3d492ab285a39f436b8e8309ad3b6e7cd8f9f28163e5a741c64d0ce210e49a5887328061ea436887ab24a6182448a805925ea093a73ec05b08d503be2c3858d03d639f476b85591f363844077940d1c8139f62a9926d1c12585473e4e7f9d06585470a4b6180621824411844926b2147c5b096071be12d8673f812301ce02140d68b6100b23b4c9d78e4896c32d8473fcddf1c1a0cac0b881ad03aa021c02b8de296c3079c09180e7010a06b40de805b1db62d840b8832b1cfd3b6e72988491c8524560189379088e112425e851f122a49b47cb49158c4221ec7cd93fd1f4d21ee310870128163e7c76d86678ce24baa26bcf5b1ebe502c7ab42918cce3bbc77582910e9e3b7a1a6c1e711de081c48242919bda21ec1a681d905210d363338eef1dd60d3424a81e7152637b443d84d71dfe245473881e903d636c402b8f031df6009a781c437087212aa77dc6671dde08a475a8637044e3a2c6f680331b620484af18137117924560d681d71b6200ac09085531dce18d402d93570105135e3a18eee869b21ec77586671dde001c1a68eb526f6584a1a6d3d7005206b41bf8ded0c6e3c0c73881d703aa36c4725849b00b2039c1a68ee3009e1d0c26b8e8a90f73bac3338eef03d2079c43d81ab06ce584a43dceeb1ce221ec77d81e90afe16340f58ee328e6392c2a2852b036a24544888026a8e707a42bf858d02de51cc0b64efb9ce2199c7778eeb10f607a40f58437004e1d0c77f88f1036a392ca0087491df521ee7388eeb0cce3bbc003887b1d6a3c0e781849b091e36c40218ee29e0718dc9eb8ded079a0eec2bf858d0e863bfcb01865d0dae1d2477d8f030c421c043b5940b0e4a05ac1948545052e115c357560390de21cc929934b2c0636c4b0ac1bd01cd584e3a18efe90f7161c2c6887aac230d9439d5603808600fc77188231c954f5e304860b1dc6013c745539184760a5a964c4c112cd281610485128ccf37b4003859103d215fc0f592c90cce009c21b8ee3099e130477584371dc617dc30c857f0b1a3c0c37a86a90ed63bec2a185291409199e77592c9274e001c30c93d71b624e4477384a10ccd57564a3820713a54e4623e93d71b6237b41138e8b00664b24aea882d272250ec7715391a74e4e42aeac2291d6a0996033864104c94f5e6f682271d1600cc1148eb507760f3414b92c9274e001c03f805912a6575406080bd08e6259445e813b25521274afe8ee6a74f07a40f593a6a593001c964887f8c3221fc33252c9ac064f5c323960d1dce129c964560fa8f63bdab06c3cd078607ac0f386430c920b24084560b8bda1ac2b01d6031bd958262a2852b1899581e0e680e6ac0b133c35653df800e186433453d7800e37b41e683bb009e0a5c9eb52c99b6212046f681251c4604ec96453d7809a392c0218db11dd60724b0280431b621864239844d093a3b9c9ef93d71ded58160218db11dd6125c43a55d58c32199e333887f8dea3c0a003d5d5000e3bcc6f6887f1dc6010c6d88eeb2c0e11cc242849b2c09581e0218db1009a392c77581c9009e3a2caf9823690ff001c6f68ef32baa21fc14296071d155816b028eeeac0f012c148487f8afe164421f84d5000e37b477983bb079a0a7443f5605a4e63b9ab01c03f052307b47254007abaa001c70282912bee3722b00c12b098229daafbc03f1f1f07b472f487583ce2a4a228c1eb03ce057c04a81008523001c1dd83cd053a57542288f331c0a00a443a8ea100963e3c7bb8493052257dcb008f8aabef579416295f71d95580637095f98c6206ca148c00707760f3414e95d508a23ccc0148e0510ea3a840258f8f1eee124c71b829128193e3e7998f8f08e611ec9398f4e9f1f397c7c787ab24a6397c7998f67098251da43ac12310c61f849a595f91eee21d47a7805b08f60212afcc8630fc24d2c0918493281a0214a458e3700b23e2caf282c51d9521d643187e1106a4fdca1d44519c0a00a40278043009a574c7508dc91cbe114443a8f8f9f1e3d9aa64c057036202027c7c1c9092e039a43ace050f5649d495385df0c2a3ddc7c78f6710ea53247a74875890a3002228c0431b92048c0278ea1009a397c014845308a221d43d587a924ea4aac95382330bbe18541818f771f1e12747a78f6706de1ca43808f9290eb11cc04481c91ecd206605481110185001e1dd83cd053a57540038819050616442bf887509a6) (q (ReplayFast.packedGroup 6 0x4f641238de9284e1904af18ddc817702ec0a983bb079a08bc14b81e903d6254c60189551802135c95441538522039c0d882c3000e16441e683bb0b0e15fc2c68445052e50f402d802b02621864a6880851d4a1ea437793d925564aa41238152888b06c42c881e90afe07ac93f84cf03d607a493f84a7187d071e79b8e2701ae3aea0ddc6e309ba143a0a9c05b088902ee0e387a925561eac148827d04ea00ac00380e703620b0c30c81bb02a6534405d8ea50dde4f649548247088b3a1ca1386412bc6386a123c4370c8607a40f58229004e113433140bba9a210c49298275005616440f4857f03d649fc26793d91e6e111c2ed86131f2e091c05d8e6282a7494c13e827503d207ac74a927f1e4e10bc22385db0c263d5c1238e53017702ec0a941bb852204c40d8859103d215fc0f5805b1d2a49fc26781ba838f0a4413e82750262039c0d882c3088a016c02c80571d7e3a5473a95db26ea012c7858e53038e0222222c29100564ffa161c59103d215fc0f58e011b8a3d2c0158131090210c402d82c31a0e09f474e822724fe133c2548f2f13c2279c05d80270096396c0a987ab0109054e929879702a61112683ce011b8a3d2c09882c300b61204015859103d215fc0f58e191d3a089c93f84cf09523cbc64a89e7004e012c11d8e5b1a0e05540ae8083105e111270cc2c300b6120401581eb03ce534404287bf1ef61eac2eb87b5103238ccaf18109058a3b1a161c05b090200ac0f481eb03ce1304797927f1d3a09f404287bf0f5a175c40192d709be13ac9f68e328363039c1618e19036238040f581e9087208a4013804d10ed06c614880e71c3237140988e0103d607a421c82c30452009c0148f2f091a39ac74e804b1cb63c8c73c94cf03613c8e0f581e9087208a401380291c0239ac74e804b1cb6130424688491e26071c9ed87ab24a651dc7b141b180ae05140d880830f521f040c24e6b891a3e6a70cc2c30b0e163470c93f71cd53a0e24b848d1e5539ae93e81eb03d210e41618229004e0a44003921124da1bd470a8f231ee607449ed87ab1d06494c7a18eb10982012ca3b8e6aa4db0b0c32a9475000d48460038619058619548eccc6b0cc93c6e14b86ae9e07066c0f04c6b8dea3762161c2c327ee3c6c6cd84390b2207a42bf858d03d631ac113927f004e133c6dc804b0982368cb048dc098d7001c1618c6b0dde19c430c8591079a0eec2bf82971e065812635cf1b1b5a366c1618291079a07a41dd83c303d60b246e682a923b249fc24e82971b5209f463551d99b3616442bf84cf1b7213046094f1b852204c416180071e3637a402c921123b23b7c04287a90da24d7ca3d8e08a3b3484478d8de900b20a4409881e903d649fc8ec8e7d1c120214974935ea4233c6c24b8dfc9e370b0c9fb8f1aa3b30b0c78180069f4f3a4437194e69e3f01649ce935e9e370a4409882c3000e3c6ca3d802b087207a40f58f1f044e009c0258fa700b202143d587a924a61b449af8f371cc61304a3b8f6a9f4f3c7c0f581e90872089c013804b1d7639242608fa50f56494ca3b8ec29f4b02240e48ec29e3f00ac78f8ebb1d0e3e6e431925128753c7e0158059010a1eac3d492750da24d7c75288631e6d3c6e93e82c29e071bbc9c442c388c6039c14883cd03d20eec0f58e011b8a3b1c015812300b23c0c7bd82c31e5e49fc14b8e9d04fa295409d95f50f7e175caf142c380b2048c01584c1091a02143d587a924a61b4422385d710d2093c1618e329e070164091802b03d207ac37182a926be1fa43f6880326960ba4042827d091a3a7493f8f2e9dff37a47678ebf10f6387a77dc2c92bc93b7e01580311be93b5e32486649da7323c1048b9a9d5b18e496b4e838f5649d44318f429cff4a5c0614e7d805e00ac6f242478096091a736c6d110d238ca721c05b25aa0dba720cdbd08f236e2073c0e71c8212546e04e418932039a71fc499091636e2040c7ab01011ef62548a9285870a8caf240e785221ef409886eb01ce050453440ef82be04ea073c2910f7a03bc0f581e70dae04c46fe802b01ce38fc161863500b62d8496b84dd09be3a9470d95e302120b1474342c38b22161c2bf858d287a0b0ca45805900aa3d4c75f80d71c5538fe01581310cb216440f4857f03d6079c93f84cf095238bc793863525ae534426f8f371c4e4fa4afd4e2f898230fa073c7bd052203bc6fe86590b2207a42bf858d03d610e47178e99044e49fc0138f2b099e12bc02594190982151472b88371ade055c3d980e69c5f0b0ca45805900aa3dac76195cd1c5d2d8602d91d8922b019c44a487b8152044427193428f7b03bc6e044d7889a009a077c291000e0f340f483bb03d603bc26b8d9b1b72188c93f82971b52522c6e686710e9237446ec876b0de21aaa26bc291000e0f340f483bb03d61d3c3a4874309ae49fc14b887b0f7a383478f8ea90586522c02c80551f2e3b4c71f8365286d21ee7088ead0586522c02c80551f363b5cae68e408f7b07ac0f4927f086e1ef4a058e151d620b0ca45805910f51ef60f581e924fe15043de8f231c2a3ac472195f30bbd1ef62a0870103d607a493f862307760f243b587250666245436b86f116c21ef49ed8e4383d2079c0d681bd0392390c1b381aa8f7b18c42c885870afe16343d5934b0f7a21cc32e860b1bca391401594d10392) (ReplayFast.packedGroup 6 0x1ec60f3893708a308244ea444d8c320eec1e1842905871bd4332415381ce19249ef40e7889a184c2269243089a0b0c1dd83cd02a60a5c05d829101ce1144426895e88a3127c0af40e7889a0a4405d815307760f3414b82c30b2215fc26780e703d207ac3d8884d08a2057c40280268f7f079c3df4955840623c2426c5910b0e15fc2c68df904fa50f23d8d5dd007e114472981ed1bf111361dd83cd02a60a5c05d8291000e0f0c16387b1089a57a4426891904fa25542ef87e1106a257ca0c95e092bf010caee49559c660a9c76349199d0e0a9c70d484d8ce24e0a226c2910f620f0c1e682c705860eec0a98297017611342f9897f04fa030474a899f283a4aa2226c2910f6204ac1e183cd058e0b0c05d859103d215fc0f5884b099e039c2268026909707a40f584370086009a3d8c3c3079a0b1c16180bb052237e46f48ddd023e0a9c21c81e903d611344ab8026889b16442bf8043099e295c04a8c151822139c60942c385220f341e1844d058e0b0c6f48ddd09be1bbe1538c1485870f0c1e6844d058e164416183bb02a60a5c05d8291000e15fc3d8884d099e1bbc260884b123209f464a80952c0124660958e87208a386c32084df01520a9c9e0484b83d207ac01395df109627f2426c3c3079a0b1c0f481eb00864e9c01385f912ae1b54af4484b84fa137c70d47b183d207ac23a86ef00864e9c01385f90f624dfcaf4897f134609f482446ef9d22389c75d827d09be0a9c637444d85860eec1e68153052e02ec14880070b2215fc22686130dde2134267884b08fe11d4797484b8256079c4258a9310fb025453080c114a9212e0f481eb1096009a426c1e903d6010c01387b1109721d4921880583ce02643dfc8f10f6b080c49147b188fe11f47b146ef800e0eec1e68153052e02ec30c960d27b21bbc97292a88c270f341e18efa889b37a46f286132552113470084a310ea11f46fe444d8c82019c0f581e708fe1134297461383d207ac3098df50c46010c22e802708e617e497686ad1c121bc470a46138c82019c0f581e708ea4bb470493d91c021baca16844d90da1b449b7824e85870eec1e68153052e0a4400385910b0e0f0c2bf84370bd217dc26786ad0dae0b0c6fa8de91bca11d4033864100764bb470493d90de23804a16886f10da494c93a86d125564a64110824f25e20b4c27484290ba22752161c3bb079a054c14b85910afe10dc26780150522577496482a184fa3a420a9c0bb0522001c2c883cd03d20f0c2bf81eb044e49fc02084cf274e009c0738153058e0a8409582c32bd24cc436b86ef089a3b1c70f8ebb08fe137c0309438889b19041538e2708ea06cc71942c39342269426084df1c4d0a866f48ddd048f137c15389a482a707ac0f4927f0b2215fc26782270176010401380e70522001c0f381531bea11d49218a930132249410188f284672464101894882a707ac0f482270082009c93f862502a601041198245064e575a119c3bb0786108c78381b18836257a0a9c12b03ce130423a88d51276279c04c82031215039e21c80bb07760f0c0f38df91e4e130449d81ed0406081c729890b1392076421140bb8542184c05d829101ce06c41618007089a139c0a98233098237e4123844484673c9c02d84dd09be3cdc71386710dde190c36782c52bfa3aea0a9c0bb0542184c22684eb09ce0a4409884bd01ce06c416180070b220f340f483bb0b0e0f0c2bf858d03d6079c21b927f052e4f6422287b1287a3d4c13e815309c220044028e2b24ea4d2c084823327b60b24114802702aa013472947b18b22161c2bf858d03d6079c02d84dd09be3a9493c827d0212021415187b0888b11146fc461383d207ac73e927f1dbd113615081b1089a37e424082910262001c07382c325ae18bc31c93811c11113614880e703620b0c05d84c1089a184c1508f27090204c400387b50dde534479b47b5800e0a4407381b105861864564813b2c1a1992309c00705221b5c37193451e6d1136150802b052204c405d84bd01ce06c41618007079a07a41dd81eb24fe0a5c9ec844d21961b8c27d8ea51ea6016c96b85d70f7d113637a81eb03d249fc602827d1d610a8605d84bd0522039c0d882c3000e0f340f483bb03d6366c6de84c11b7249fc14b8da927b209f46e686e309ba31ac65440bb800e0a4407381b1058607a40f580bb1b3611346d4927f1b7251ec15045db8f6a030a150cdbd08ea00d409581eb03ce373437184dd0c7221ec0dd8d9f109a212c084925310fa0a8c1508446889b0eec1e6822f052e02ec6cd829104fa001c07381b1058607a40f5844d1b46176c9ec92a9086e0134aec45db9b7a07a40f58dcd09ba32744c4898b28124aa2226c3bb079a08bc14b8d9b052209f40d88dbd089a373426e8c04889b0eec1e6822f052e366c148827d000e039c0d882c30c3216440f481eb0ce21bbc32193d90d564aa421b8663251e11346e08027131a14b46ec876b1ba1135e30c84d6817706c4af580ba89af1bbc94d415383d6079c37195ed05d24dbc71540bb852204c407381b1058602ec0a98df8888b1374704415380b60a440f481eb02a6379493f8edf1bea02143d587ad24a6213c22381bb0bae382496b824789be57fc6ee415380b6001c30c8291079a0eec117802f052e02143d587a90f5a494c955884f297637d40dd8e090dde))))) (q (q (q (ReplayFast.packedGroup 6 0x3e2c9ca84dd23461132003c0b9018638dc3c9887d08ba372409280c31c6e02e4003802b00b202143d492ab00ea212a43ececb00e602ea3c9c45d1b9202e43c94863893a212e9b88f4e88bb030c71b80b918d506ce31d86df01d7122c0d940c38b2215fc05c84d303d207ac054811301d6372443184e109be3e2c7a784390c9a01bc22e92711e66128401a84c11eee506441887b7018609d443e802711a632a43df445d80de010c425849f0bd61172431c0eb1b92161c2c68863131301bc035855690c703ac6e485910afe02e426981e903d6262479984c113fa218a4c4c0b9079a07a41dd81eb109649fc4fe829f01822622431ca012bee009a075c11301be16442bf80b909a60f341dd807f01d602ec14e813b00f6218c7a740eb817203ac3c9c5910afe134c2408499091a3d3c7bb8f330c3a5184006800681d702a408980551d961e4c73d802b281a1ea407582a71de5366e19385468f273b2c02a8d07281a1ea495594271e9e366c3688251067e1e4a6cdc63f0aa63e4a683c4971ecd1e4e3d492ab00aa07a40f394271e9e01e40d5855300124bec78b81d51f1d1776158863b09c24c2a075c2230f721b44127824d01d617740be87929953024c04c8c9da74e49c2637cc6f17ae080c5a84c6f8426081c572486389be218a635c069000d306e03a95e4980b1204afa4a0f801a04224f0d5d3050a3a2a4ead443088d27261048bd4934b181432e49a383ce268661c899f840e2e424c8c203149d26362d3953092ff079c0a08104909b21344afc4e109be3d4a49dc93d1396083c50748779202080c499486780f65122431ca7901822afa426c5910b0e15fc2c6927909ba38aa402c20714b91ade09081e7147e1adc37885870afe17423d8c1e7147e16441e68587078615fc2c682cd14c6295c0748e2324f257a426e807b1c551ade1048a668bbf177c34cce7305d10a861538bfc85231204a6841379b620eec1e68137053a04846e48d9b0506050452a4137852202ec09b8d9f00ea01c430c82a10c8a4762222c2a927de4d7a148c0bb026e367c03a8dbd00e636b432080711b4e366c6d8812100a6006c6e2829105523734375847f10ca06cc6ea8db90c96111433888671ba2181c93493b8888b36c46cd81210b220f341dd857f053a37242698283098657c2148cd9f1b620a446e242a18b0e1ada148c0731b5a014c03a8dbd0c82093c3f48803088a372400681e705420b9c14880f725650a460f38207170104de05d82911b7a01e46d38db100f636b415383c301be0f341638136888b0a0c37382e8854309d4150429181760a4403b8da701be04840f3813b09be07cc525413781be04840f3813703e6290a148c2911b590a8613e959f1b510a4605d8db10c82366c054812100a6137ca2f412181760a446f68121021e36c40348e22852304b4093811b1b3601a46ee41c79176081c46740e78076185c073886282a721347938f2f09063caa073d251088d02ee05d80e70452212c3d8869902a611fc2458f2682a71a643d880e702a6193c12c82a30522111409586b5017608a4425824905423c9c0e3863500c202a426f93c0854307ac0f480e704520a84013829102a6035c222812b0b2215fc05d884b099e130409e88d485431a6414887b10dd6039c2c8857f017608a442584cf02a6035c222812b079a0eec020829705421304a0c8831106e213c3ce850f0bbe386c26f8e948d330a443d880e70b2215fc05d82291096133c0a9864f04b2111409583cd03d20eec0f58439004e010401f82970d320a84a0c88370f3a177c0f68e4485430104150887d18011a66375847309161a641508c088f63001c07385910afe02ec114884b099e054ca3d80d70522111409581e903d63cbc26087b10872009c01f88768f6338cc4258f2f03d207ac7a5847509be28046b68abf012a009a222c153000e1114a3d8e00888b0a44073815301ae377408f80bb045207a40f584450082009c21c8df909be04f446d44458452212c6fa848b0dd6377408f81e903d6111401384391bf2137c4b544458452212c6fa803f1bbe11149bd8e110c6650d42958dfc888b00fc6ef8de507760f246f883330616306c04a8a58837700fc0ba41538176039c114884b000e07a40f581e702a618940208245274e009c9ca8439234606ec3d884c1088a11323d8c43903ce2014226c941040e273a0ddc5910afe133c0f3893b040e27220a9c2910176039c0a981bb0b2215fc114884b099e001c1e683bb052e1ec4014803f12be1954a2482a3089a04ac4bf9601012a49c24bfcf2f1d223cdc7d38e730bbd11367008df5091611324afc5910afe133c6028445100a1304b008095192a213623a848b1e95201679384dd1e6d1ec60f481eb004e577c2f485f70d621ab44c586fb09d21e044c841bb84ea06ec02095da837708a442582a10376122c700827d1d3906ee114884b054207a40f581bb109a10e40138029007e113413e8e9d21f657e4752444d9bca38047048ddf0c2e1bac3189435280621bc93a815d047106ee42582a103d207ac23181bb1bca380470484450c2e25ac6209361004e018404a92431bb906ee095827d09823a74752947f03750a861508df4869b2494104897482a70f341e180e70c9202ec12c82cd000e15fc11481e90b0e07ac0f3810102a6025404c80270b9a11343d882130699) (ReplayFast.packedGroup 6 0x1d435b4a0583d207ac0298059004e089c743452f80fa30146548881000e132c25e8a5f0872212c2978a049103001c0f5810b0262034c440925112bd281650280848a5f001c26584bd0f564d2c929887312be4a642978eba940b07a40f581e700a601640138eb51d76248c37592991062213c5024ca994be10e4602807d03d207ac06d930104ea042c65482210fc24d2c042808900a606b43df802699534c04085800703d6036c14a843910963a2c74386eb00b218dc04287a926961b444398889285e50b46544c0580fa001c0f58029006200bc0168c050c46132c23080db052a3a646838e4499531adc1518c1a980b2b3c7484a5f80fa1ef403f8007095a48323dec07f03ce1ef24bfc6eb16c1257e25e84cb25323b8a440c00704ea0a541108e8a8f7307ac3dc487b801a490a420c27501b51ade0f58e270d6e386a3dcc029006200bc7718e8b0d6f132c14a80da8517016400680292bc501f603e828b01db02ec1e683c300e60b24076428b8516001c33880bb00fa01c403986cf180a1ee435b8f4b1d8e39e443295851f051ade367807d180a02ec038805302421adc3f6934b108202140158df91bc618d4a4e46b78d9e01f41458c050f72001c33880bb00e201cc99895850d6e3afc73a88811eb51ade05d807d00e201cc02981210d6d1ee605d807100e6014c15180f710f63d2c75f87b9285d21ee05d8053024221ec7008ec700561904a5b487b8176014c09087b9285e539475a47b98176014c09087ed26960214044802b19510a2e00380bb00fa1b3c3788f5f051603dc24086cf00fe04842568a5e8d6f1adc01587b909023b1c73c88651f051ee624380850f524aac3dc8e6f25123a023dcc62f29391ade7008de31bd238442438864851701f4076c07f12fd01f636780bb00a6048403f807d1e963b9c7158df901521264a0687a90f720a2c07682ab0d6e3d4a145c07f05161ade7738121000e04ec37586b714d10a2e4af8e2a80fb02ec029812100fa121c43d8077051600ac04287a9255618d4029846a851718d42438ddd0516379243dc48710f600ac6f68ddd26da37a243dc0bb0c6a121c0298121257101f605d805302423bbc7008e330056120404287a90da201f473c80771d8e1904434407d800e3bbc7198e010176120443d8f7b02421b3c03f817900fa193c71b82a31f0e394e33886f10d9938de2408053005602143d487b90152137c0764e198bae11aa70ad46b1efd382670d93d51d49381627192d69beb18ec9af824f0562388a6f2c089281a32a2367c0bb00ea048403f813b0f620f0c05d8075079a01ec16380070ce21934367813b0d6d374677f8eb4959f011c56742c38c320b0a6e4c3cd07864e1caa5937a9a0f15043a48ea8995306dc6f14c9da4d636b2635c19b03bd2b3e3128295048511461038450929324dc10d894893fb392c2958ee2939f490c4a0c1350175234e006803d017521f698292a290c707a40f585f70bf2009a3c9d45b0abd11760eb95ef2979050e1e683bb03d6035406c80470531030e01e809e800f050c71b887d1e9e137c43180071c0a1e4c024843701860f340f483bb03d6079c14c844d08ba2a4c0478969004d117622e887d8f26001c702804910c6127c0378c9c90c7050c06180071c0a0f341dd8299027e1132425c1e903d608a403d80268f27030c2bf8591099a050c0038e050f2604fc1e683bb03d600f414c80da8f2715fc2c884cd1e66050c71b80c31d42001c702844d260209d401e8dc90232123402a86978c2e00ec123d2e1254d050e77980c3000e38142c883cd03d20eec2bf81eb0532091c22681351b92050c03a869701b6009c26682291d96341c02c80c31d4200bc0038e05079a0eec14c844d0216079c5498085093a4d2c7bb88730a5d1a5e0618ea1000e38141e683bb0532113409a8dc9021601240228f331cbe123430b81c101121eac92987d71ecd050e0618ea1000e38141e683bb0532113409a8dc9005e042c12381e903d63d3c240869700b6021476587a9045201cc9558027009201147998e5f0c2e1f7478b80d726f64dac0a14697800e38141e680c307760a6422681351b9212040f38a931d4200bc08585910afe07ac03386412bc6021400687a92696036c9558873099a218c2978f76889b16442bf81eb01b2034c02484cc848f15fc0f580150d2e036a061c0071c0a16440f4857f03d6089c02380c31d9611343c9927f004e3ccc266843926023d3c0338641048e04d46e480312bc5091e0038e0503d6011c0f487931de6089c01384391e9e030c76583cd078638dc16382468f271e4c73d887d1de51e4e3c98f4f089a030c76583cd078605e44698e3709be3bcc163811f10962b3a469cef300d23724226813111a606dc04448d381863b2c3c98f4f089a1904029935690fb1e4c7a7844d01863b2c038936d1c6d212e1e683c301be137c153807d058e023c669479380ea38dc22680c31d960f341e18ef3058e0a9c2378c10889b11346838dc8889b1134037845d9e9e11f47b3444d800e3814023822703d207ac93f802708723ccc23a8f4e8187030c039807b00ee38dc73d8f4f09be079c0f98b8c8187030c0f581e9044e001c7028047004e10e40f38f4f1c6e137c4a085e9274e09149ca82072346273a061c0071c0a07ac02381e9044e009c21c8f4f0bd24e9c0f380d7048a)) (q (ReplayFast.packedGroup 6 0xc346f8854109af1d34706430f800e01ec03e80ed005e00c40548619061e3a4409884cb1d32118428f81cd0b9202243d788590ad90c3e567800681db087c076805b08c602a403e800709ae2b3c2ee8131010a1ea49558e09109a016c04287ab24a6001c0f592d7061e18e413a80db097a132ca5d8f368bbb01cc0f581e90452009c21b846300fe079c0e844d780b60f341e181e70592135c2ee810502164ae22eec4d708c604c442692d6843f01ec321821e821b007497940ed800e01eca3d805b024202143d486d10152001c03d861901da043432485dd0c72199437a8f9e8bbb16442c3857f0b1a4b5c26e84df24f1135e31c86411d9d04362318dd12bd21f62054c0a902190a2e00381eb01aa034c25e8275052a3a2c30b8117888e494495340a9800e02a4773848100f601fc25381171bda5344b074117800e01f40548ee70902016c0f587b90996036c9808275052a042c74580850f561ea493a92ab1c324a9a086c0a91dce120443a40a9821a11cc08b80751c4610e403e884b1d6a016403d800709ae3bdc14581211bda02a42ee428ba7421234771410d9dd6045c03a8e23078610e403e884b079a0b1c75a805900f6191c00386131bda04341454613822e01e473881bd078610e403e884b079a01d41638eb500b201ec32380070f72021c3d486d11bea0a2e9cc8ef6822f10e403e884b1d6a016403d800703d207ac05d80270f724e841138ee31d16185c2468eeb022e39c40de80870f56494c93a94bb254e072625e8840822f3bac1dd8587078615fc08b84230b9a17244d141179dd6161c2bf858d022e07542a289fd0b9a172450b41179dd615fca3995c51c9627f40e4891080fb003405d804900fa3b8c246807d00f6001c08b807d05163b9c00680bb00923b8c0238e8b0c2e0114725802900f6001c75a80590c263bdca608e232486042c04287ab24a61f5c77546138c8e4e02145c00d00fa001c03d805b022e51ec75a8ef70c26224c71141178c9221fa03ec00d00f60f341e181170c920a2c03e8614861f1eac3d49275255611a42eb8639254e3a920e8c4a7152501f6003807b00fa045c14581d1001a490c085830f0dea3d7c0148f9f0a5f1374756430f8c9251d4003428b80f6045c324821fa702001a08bc21f00fa001c03d947b001a02ec0248ebb1d7e11ec0148ecf0c2618e470f81171c09087e03e800700f60744a3d824900520034309821f1c564bb471d421f80b2045c04287a90da24aac9af94271ea5074600680bb009212342408f2680fb003405d807b00fa01643238047008a01240148013001a005400386191d06074410f8e450262021434b87ab0f5209d492986d129764d7c25e93d91cc5087e0248e8300b2011c014800727fe1eac3d492530da24d7c098821f0fae111c74c8f6b097a1a5c13a93d8843f011c00385d70c2e093c75282a3273107467418059000e393c7488f2b051604c4a038f1f061e1ea479b8f3b0da219c430087011e7e18fc43495e31c4d01f6098807b001a02ec023807d0a5e012401481d10bb21f740e480890f56494c93a821f1e0e4ea4747421f801a02ec0248045008e0eec1e483330b1a15fc2a28029000e1f9c748821f28ee3aa425e8eb10dea1dac8de47e7800e1ab4a65948104ea3cec7a186f526b91f767958e991e1e185c3ee46ad8c2e1f9a2ecc58d000e161c2ec41d180f6003405d807d0a5e001c02286470b0e163472b81d11c9a17669ba947b1b9215620e8c00d0176011c0228e450092393c30b802900f6001c0e880890f561eb49299275100652ec95384bd04ea4f6400680bb008a398c37183cd0786176430ac2cd04b117660f581e702120a8c9f3452f80fa003405d8047008a01240148ebb1c923a1c30b81311f4a1eac92994ad1d850a2e0e48f2a80fb00349fb807b80fe001c03e807b08e6483471f807b00fa001c239920d091a3cba03dc07d0a5e3bbc30a8f2f006201ec76386ad1e961764096864100b202141458e6d0f511766297807b1d8e016403e8eef000e17645678e9c8d5b14bc03d8ec700b201f477786151e5e00c400381eb0d5a003403a81310bb238cc0428e9d0f561ea414a92530da2036c9b984bd28951ab621c852f00fa07a40f586ad1d3a1ef61138047004d1ab603e807b0a5e3b1c77780590c2a3cbc0188881010a1eac93a92530c2e17642248239008a057472d407b8a5e01f477786151e5e079c3de8439109601ec02280471cb63a7430b88810fba1ab478980571cf257bc0d680891ec61eac92987d69103042c08b92431c651ab6297807d1dde185479787bd0872212c0238e9d0c2e011472d8031000e021434b87ab04ea494c93a84470892087c11c84bd0a3e3dfc18180d90c421ca435985f50ed61ab403d807f0df6573409f47bd8c2a1ef22ecc6151e5e185c01881eb0262021434b87ab04ea494c2ec80da8c2b001c0f481eb086e0124265920d01b64c0413a829502163a7401788811d8e08a442580271e96014c03980851c661eac3d4927525564a9c9ea936b0c2a3dec7c18edb1c292206017810b00fe016404287ab0f5249d436892a70bae21a41278e330546306c25646b780b22252297c52f00fa012403f81e7095e2a4a297cc0514be10e403e800703d207ac4258ca9097a132c440852f140a02143d587a924a61b444af92991d223aec1138889004e) (q (ReplayFast.packedGroup 6 0x129214fc29f067521fe1f8887e91a707f48f98071020523160248460917f0b6460b489980da0952449c44b099922260588272910308ec14d487f85320c6e18d83d290eb0c9c14d4869882a0f4a432c7f52479218e3419598909b18fc1218041095d0a7e1e3829e9097099c14c46c78d8e1b24300411788fe045a420c63713491fbe2428e428fdb0f7caba47618b6e1d823f4c47f26c11f9e31a93b88fbb122c96d47d98812557a3ebc5b92af91efe01694c88223044492d41b1836239023dec06528a51ee601c94ac8a8316f42a047b1807652ea377c0670fb11b3e24893788d4b187c122469588224d32331d1770e7a1d143a19174843f189c10f463f809e52fa30ac3ef2b35184e25194628bbb013c44c45d9882256ea2ebc5c10b9d1506205877a8a1f16ac2e544d79bfe37f42c9434ba3d61de41a5881689270f041da829888d30b6c95643ad8f0649621abc193082a0dca1aad1f315250d3616482cd015654a2187c3dd29f10b9e350829c85171a9c0bb425d86ae0eb41aa424f84ba07f210fc04d291107460f481eb0f790726310937c8363121c2498f26826f0c0c359411780ce4d8203ed2b7049d01ee038810880c3081c6ab4007800e0f341e1807b00fa045c6cf8061036236f43238137058e072427093991b99072603d807d0786045c1e68137058e36c46cf86ef1b5904de03d807d1b82018409b8007036236f49d08db9091210e44258acf008a36a46d192f90bb236d20d8c07d00f6045c6cf8dc11b6204dc0f485870b1a07ac231847d26da36b411481b11b7210dc024802700ee155a0d8cdc108fa118c0f3843f03a1018603e807b022e367c6e08db1026e001c6e286eb092a06c46de84ad09be018431a920d08d251bc6dc41b180f601f46e08dc5092a36c437581171b3e047c09b800703d610e40d8884b1b5a0a9c96d94051b721fa4265880301b609d417441b19b82371424a8db1026e00340248db9095e4b6c64e411780f601f408b80751b7a37040388da700e636b432080531b62001c23e92ed28a621946e688431baa1fbc32587d90546394c6ec411780f601f46e081370b0e15fc0f385cd0b92045c6dc84891526129c2578647000e0eec1e189a3058610a208bc1e903d610dc0248971004d03b6034894080fb001c03e830f08e6234c05d93a7241a49c40768f4709123c9a076c47508fa3caa03ec07d0b0e15fc0f3830f0b9a2a4c46981e903d6079c04c87bf069a009a03ec8d3000e07a40f5807d08e60c3c05d930101a60b9c25e84cb04ea087c0768229004e273c0d888be81db0c3c05d81e725fe0c3c05d88d3000e0b9c03e84732602132c10f81eb01a609d425e83cd03d20f0c16381b101da246446188c5004d03b603e8473000e234c18780bb05ce4c0425e84cb03d6034c13a821f036203b40f4828b022e10e42508f2f004e1bac47141b18392045c0d8430f8b0e16344c4407d8b0e163403e8989017501f646985870b1a01f44c493a6851707ac0698275260212f400382e7043e045c145407d800e234c906830f00fa027a08bc617022d01f64699301000e07ac069869504ea0b9c076805300de01b4034815309ae01f410f430f800e234c076930103d6034c3528662861b033c35442e783d60a54069428b9e4e3aec9b68e26822f00ec08b421f9d163b8c01d828a80fb087c00381eb01a60a5403e421f8b22161c2bf858d1d9e3cdc7a993b724f101f6af483cd07860b2403e81b1039204ec3ed86d126be047c70f41c9823e389a0d8c11f1c3504ee01d8617254d03b60f580d301531a8406a407b815201ecaf5407d83ce04144268a8a80f701f403d807f000e0f341e18439109603b405d812100ea0b1c287813b0f6103b60548473000e483474140a981da02a403e807b000e07a41dd81eb03ce0c341738131061e08a45678e95005e087c7a986e30a823c9c0e4805300aa015c0138e2b1cea04249ba92f703623c2a2a0c229000e07a40f584370996009c06d805300e609d40428e2b0f5a0aaca61430f861a001c56782e701da3afc02c80a90262001c03d8e95005e02143d486d1061d135e1e683c3253d072601780850f56494c0f58697039252ea173c30d015201f403d800703d2161c2bf81eb0872212c9d085dd004e135c921810b0c2a0b9c3098f2a85cf10e442581eb03d2009c11385410b0e15fc0f38031010a1eac3d692531006578c60d85d70546173422384bd01b609d417382e9083213ac49d45418a823aea30ac5870afe016476186138b9a17244b844d7887201f442584d700b2015470f44d7878610e403e884b079a0b1c05481eb03d21774013822710c60c3403d80072742191c9bf84d68a8307ac743854103921a5a2eec30d00f6001c9d0843900fa212c05483cd0786014c03a82c70a1e2b3c26b450f8c8e4e6226bc13109ae07ac7528f37005e1a5c04282750f56036c92994d489af07ac37184d704ea036c25e854126be1fa43f6884f2696143c04284e10062389a2a0ce871d7600bcae894ba89af111474386971d750c3636780a901da02ec0908053000e01ec03f8df9005602143d486d1061a01cc75f830fa6be51ec7a9430d82420f341e18e2b027651ec7a9884d059a521a076c07d00f607a4076802b005a0c3c73e8ddf061a37f46f8854102ea0cc426b454180f60c3c076802b005a377c76f8dfd1cfa) (ReplayFast.packedGroup 6 0x80c58b52a98fb248ac4314f338e263cca951c3532622390a94dd22b0ecd4a6617891bca4d70f4c1ac82c6a44f18a43924d97a44e365c68f52278e26489a1b6c36d24d54a5e10b89d29c47003c711527d83ae07f293cc00f001a0402935c14b24871c2418051ff87c21684a5351fd8e6630ba60dd24324b6490c60d84172b7610b260dd24323fa49ac9218ccd183647fa8ecd1d92a81177620e85dd104949b610b8d68a4d70b948ff525f882e56ea92dc217040a2f6a8fec2171acd0ad68fe82b4a487490c92d525daaaa544a92dc20517211bb63a286eca4b308145da52438bb2490a928c39b0149490e1088b00a463225c9074ca9833201a40f143078b8632a2182c305060e07ba428c07724c917768f5885089ab4f94ac793390bba453426a52278e2234623b1c6850ec548461eb8314a3ff041c7049154a3d30f743b351d987c6060a7e9cfd11fa6120c7e747078ca21c1a7cfc5e31f3d46f613083df0f353b8e2d192408ec71c4c3b14df185e20e0c6f84d998bde4d8a4fec9fd1b1a32bc3438d9893fb3b8c34189fc9dc73b8c656428b87ea0a2a8bbc3f507a545d631286a8a1f7007c00c81029b2f1c546cb43b3880252ba188c3b306211c1638287248e171c2c28e83009cdb43ec7368d00a1f70e3c1c28d2aa1970bc41895049882e17cc2fc86cb1d8d0bfe3ad82ff07a541162f985f90d953ff600f801101a93ebe00f80d49f4f1e24a9541879a7e060e17882ae800b061c00281829f4b48c4a894f9f8bca1b527cdc10722a9306e60d82dd1acd3cde0ae8f369c1338246788f978d72339a704c6bb1c113e4e01e80d49f1f0bec1bb42518c6e09427c5c4111f0f0fb421442af8e660aba7c1c15d0e2a0c527bfc6470c010ae638782b89cdb0e2467b47f5882a39b2183c30b060e525c143430587be0c123e5c41107590ece40583b286130c2414343058f8a1f2c40b87f506093dee1dc8422860b0ec418282869c3356fc0c98e1906ad3d8e3128f629eef094c1634f7385f60f4a7b5c267243a3d9e14c80470d493d8e0208244875f225c90b42b9845e0c4a15ac2b9075e0ad27afc61f05353d6e91387d29eaf0574ad749418c9225027a9c5a702ba555a7a7c72f0ab13d2e01f816c9e8f178c3924f438b4e3cfea819552948b013c5224f3b8c361c9279bd24906293cce2d395389e5f0a7414c8f2b808e09e2793ce7b0f213c8e023804506653c5e20783ac9e270ffc9194f0fa3d6559a785cd631aba34ac2b294df0e6653ca783c2cd059201cc97f4eff804600540694efb87e61c7c2d887749def115c0b5925e89ab16bc26a85890a953afe75f804106653bce779856b0aca35da779cb750ac62d72775c61b0e4617bc3324ee787d64bda771c68b1b153b7e23684ac9db7187c30d83389d9f145c765c44b24bd3b1e115822905913b0e89090d3050a403275fc3331cfa090a75dc75d25bd3ad615e90569d63145c2d7844b0a853ab630c86650bda1aaa754cea100ee0b1a752c8970b72538249dc75b12753a8616682c71d33193c9ca4e23801a040a70fce1f0232388a74ac7010cda1c8a748d1a30f193a3e44b94f89cfb0ccc314833690d30bd44344989931239f46664e87866a18945024e838b7256d2139c27307a53a0601f816e9cf716cc73d4e7d85b20b546474e7b8d3a1dd21a5c4090fee0d2a73cc07103550abe20091eb101e0abc40b4e758d7610248ff87d89ce7168473942b788121aec15b4e7382ae159429d47c98f8a1f248f588532ae61df2738c41123e539be2d784cc9c2b38541434e6d8b86069c1004e6b882247a2731c6510e75397e329873a9caf10449104e199c320dda729c58b0afa1512428cdd91b2515c62dc8d5c8a6f15c442885369b5336a461c4e15845e3852726c06900da0b1a722c1972ae1341e6838c38917f22fc61c4e43880221aa720c461074e012414b4e3f8be217dc3654e0187e208ec7004e0d8c8a383439d4e3b8d72357271bc4052aed38ce17a8372815302a414b4e2b83fa01c48f94e27807a026a711cfaf024a3ff270fcfaf02263eb270dc72306690d0603581aa855b0d041564e198ca601cc12c4e1582a20cca708c6450e7538362f386649c131b0c6c942ad88020d1c15694c69c0b1dfc3618d5c9c0300f414b4dff80da52426fec2cd058e193c6fcc06d272937d689d91370db244e26f8c17b06a5095e2d184c30ecd095612b925d04aa01dc2ad41a5834a07ea6f4c3dd0ec937963998c84855f0abc3bc4de3832a077a6efc39918d53776350829a82ef1a740bb4dd98b72541a6eac06900e207722c1c5770b0537463ae826b07a50d2e1a582b29b9b0644a0f4dc980d2027a6e2c18b2a8d37060f281df00d6027a157c3b1055e0d4250bc1e905ee482a07ec0fd142d36f63888565286536e691892069b6b47cc05588d29b631c8c19b4dad8e460ce26d4c39307122d1a6d3c389185d224e2d788929b3f112c2684d0787262c02654d5c903f93276338829898370b641728cf0980b0f1c1dc83cd1345297e1e383b90669285e07d80268e1b058401342f985f21c32502c335066e012c12149fd8d0a32824e7c2f7004d164605980ab099d12d61648941059909ce25a84b704e511362bf8591089a134a4d2c049095d268e90f948f07a5262616c82df18e1257e0238aee928301cc9ca493b85f20f4a48cc4370872)))) (q (q (ReplayFast.packedGroup 6 0x366ea5384730afa162ca46930b285610ac6cd4f4988ea3cc2796c4730082027ca5383cf077a3cb431f92772a2e19ac7a4849508fa3d327a4cf4908fe3d92796cf2d091211d47a44f2d9e5211f47965507879e0ef411f82450c4a0a72a53c4732aae55d4a8394c9293a11ccaab95752a0e53241908463079e0ef41e282270c7e18aca39927727321934a8b9239092a54e477694a71d8a55de1548c18a993010403780a106423dfc798863f0c5629142ae927702d2033ca645575aaae3dfc24c8f3129873dfc113862b27323b24a61863eaae71d1439e8f09244e3cf2a83cf7f2a0e371aab8c73d1ba5555e2459556981b373c6d783cf078a0b246068db2aabf1b8402f8444aaaf3dfcaaac4891ec93dfe113861f1efd30361548c0ca913194c78694891e99552e0189478a7331d743ad8439273155067848f310e963cf2a9cc6eb28fd54a676284390eba163c1e885850afa089c3a18ed90e0e18a4a9455318b0a10dc113862b0afa1d742c783d10e0e3b64913873d1da954a63a48ed49cc71d6c7315507892a370aa73d4730c5610dc3ae858f07a216142be822728ee181c7ac8f6f0e0e1d0c7d154e59e7a1d247965477893219743759476a9c33d6439e8f5ca9ab1d74a4052278eb61d6491347e9a8e601643ad87591dd21fa49138efc8fd3181c39e8f010c961fa477c53fb8cba4fec36254d184ca1ea2913c329244d4db67648ef10eba0f3c1e282c71c6a1b549b694cf8c9a3d32a65c4811e99532672e81ed1c05530e13a947300b23bc43268f7d2986380c14a8f79298f1b740988444a98751cc3268f7d04ea01647788123285d4da63ad873b067e4b025c4c5bd17114b069b492c09eff1d743ad84391efd53063ae858f07a216142be8f411e5210e438354bf805600b46f054bb8e9e3d2236cd4730c5610dc3ae858f07a216142be82270e0e19343a28f9d0db20022a56c6b919b1529e7a48f2d1eda1934a394e118eb63842a4ec49509163cb2985cf1109063c3292dd1ed24b6293c1038aaea5cf4c2c97394978406084c5ed548f9e42517ea2f8f10a91b523423c84831e5952367a4848f1e511fae20d87eaa917138466054898e8a3d72a43c5cd263d520632686d4a8ff1b7c77c54778dbe3ba43268ef8a8e71d743ad8227086e18ac300460d8c1a14a425f8442a8df0a8c36a546b8e963e42a31c6350c6e3b02a30c7451db13c863a787431e41517e3a28f70a8a74bb475c874f1d89512e30486071e79275625f860f13aa144aa04c3ef28115126033807ca87709fc953543980be0a9c03e500984fe40229dac06d27692b0ea1c8ad50d162b0aa1cc6870d0a2b1203ec63700f950de0fe8a92a867170420881fc9e570ca479553c980d600fc9e4542f8dc611121e4c3c907860dca296c52d1841221e01780848d8b016404244c5898a00d436288868ddf0a8c377541f9fb63ef60dc8fbca83b22a48f7898c9f9f48acab34fcd9f9a11dc7e740c3a73a030aa06c0cf0535302e3438c0a860f104418354098f0a1dc2a03c5a923e119ceae586a90eba19caa02c39d2b414ffe17a83992a5d4ff61f6949a8e370b8420e417787de1e0c0bb46a38d461c6c3ba53f78b8a4fbe3c8828aa62b098498a87d8a7db102c0fa538387b64e0a6e2c1631b8937662048dd8a7d316a42eb5119879a001c33f83bb05393b1e2de9118869b3b1c1a64317880a0c5a9f3c4052b294a260339288a7cb101465d42ff83d20bfa9efc209042a23ba9edc209042a2b5a9ead3d501b51a4621c82290d214f667ef848b1fdd4f5e19a86d306654f5600f816ea75f17149d753c1876a0dda9c1c3e527054d0e10d9342a77308ec02853b7802e003406d41bf82c206fa9d7c451043624da9d4c62708c14e8608f8e1e9f5704c40958faaa73b005c00680d2a733195430048c5899623129c4c3710aa909c6138867c9f63047c0988fb0853f0a7c22d5387877e0ed419a537b844e4dea9c1c3e919254e0624c948a90d3079c434537f8d3e3bea21ec43d0bf617c439d85548c770aa431d537d887a17ec2f8873b0abd4dee1158298a6f318943585373a85613429b8c67f000d06fe28e81bea6df0b6463652d184324b42348c6550d2138ce0cd8e32a6b718849ad86b0940b28142f78722a6d7186c30f83348fff05e42ab463b8c761ffa14fc04f053d4d8e10485c50baa08545114fad825e04a40998faca6c30334013535d8bd617e435841bf85ee06fa9abc5e32c154d4610d821914b94d1631186f6a663086c9985343841224ca998c209170d1c36022870c9393086c4e4530b8412086c10a8adea60b188c22c48c58c462312980c2f7067501460b28050a5f707640eb948ca5f32ab43888ab2864301bc9da431b86420c6a97ac21915392bd657a838915ed4bce0e981fc9487171410d842d042a28ba14fc3f10092013414f42d594860b52974c3c707720cea972c1950aad4b8603880731c6547b610c821b23d94b7e54482d314ed4b2652b92c8939f487c4e783d2a5af01bc09f42d597362eb416a8a46a593303c9648bfe94af4b5c52b4e1b8bde178c3914b97844e08b42fe85eb1c35290e5218b9705b22902521c2d305be290a96dd011050a4362964c2d514b936c673e8db094af4b2452b52d785be0b645fe52d587b20f7454052c985a6295295cc019001a05d295bc63f2b1e4ce426852b39746) (q (ReplayFast.packedGroup 6 0x2a1e3c98baf0c521b6c35a867f0afa162c77286f71dfa12fc5438eec975f010436d86b50cfe1e4c1e282272732090c77286f7247212fc67086c31b09213636d867f1e6212fc7788f310d6a1e4c2be858b0dee3d9442686291f022a1e2a185291b11213608f87931ae21ad41e282272732213476492390552338237fc62f0c8619143248f551eba3b0433786ff044617824bec05900f90b4602086b5023e0f3c2c283c5276a372404f8ec11c5a0b4403582b119a62a1c10080e3175d25e662086b50d864d541648c1092db504c21594e0905f20bc362412382460164a5b496baae653024b3c75d0eb24de24b1c75d079e0f1436581070c9e0b1a4b0c0410e6b04d49814681826a389a176c75d0eb245d211ecd851ada280432f860080a71e4c08f875d0d0208f472894a10e6a3cc431a944b12c237dc5678f350dca197443688712556200c772813305da28e419385e3229a09d417482a300a6137436a8f3880a74bc4a188ebd00a60962176cee5077a0f143ac82ed1e11258605c87350d0208f472894a10096541c19395408e6b1a043c9811f0eba1d64113861f12c625ac79a87350d5108f6340823d1e6a2b3c0f68df6847b05443408793023e1d743ad87590cfe258c79886350c0a1b9432e886d12ce25846248c3f188e1a2c60086f7047a4bac1328ebc847b047c2be87590b1618a411e854b185a3cf24b3c463094a258e3408793023e1d743ad8759044e187c4b5873512c63d04322860112fa259c341897892d71d743ad89610c02190c79c84dd1881258e113811f0d02187c39a8ed70e664b0475e47358eba1d6c32f8f450c021bcc79c873189ba25aa340c7930862047c3ae875b0eb2089c60e803912da183c39a861f097e30fc629896712c6111c300882d0c5e190c322865f18a21b6c3408f9d0e62178239ac96d183a00e40a88793023e15f42c587350c52152c6219479248a39f2621cf81097e14c4626473592da183c60e80390f2610c408f875d0eb61d641138c431b4a12fc629896712c6111c62886810c0220b436d862f0da23df42f092eb0c963b247c2873526ed3696621896d0f2612fc3728c50988725b43078c1d0072047c36b8c430c6a1974437925328f1310e36b896d0c1e19fc60e80390f26118c08f875d079e1d6c1de84bf187e259c22384a9105a20c40208879048609d43468f7d25d60a749b692951d9125b61558c1d02a2394c231811f12da19642528c430a5614c47b7496d983a0544729879308c6047c6d28e210a62310c4b684a51c621d743ad8759044e2b3c3128e030c02197c3544da5898231342988f911bc251ec7c04c1d8afa162c60e94a10a86369273ec6350dca50b2710cf91159e383a70bc32703b205c2176c423083630f4619868b05d9369660e94a10f261d743ac8da5097e1304710861f1c622b3c35486f51c2d38c630f811f0eba1d6c1138f911dea38c430086490c863b34732d2ed1f1938c64b685291ed1388626084bf2942388471894a1159e3c64a358f789c6337cc707874b1c053886a508463023e1d6451c83270c4a3e442528c2c9bc33e6426e8c4a9b4b1e4c4b3811f187e118c3ae875b0b0a162c11384a50c3e18046cdc6450aa930763c98d9b1ca63074626875918a6489c9634d9b897e13047308acf1bc130763c98c1d0eb61d643918463023e1d743ad83bd0eb20f2c1138e69066e30b412280150082011c3008da50952378414886431cc930761de857d0eb20f2c2c586250c5239f47308e690a9612fc6268c530e2e3072684c75b0ca65842616cd0918910aae31482aa9473012ca6942ab8eb61d64a5082aa89c71b0c35d8d7485cf0aa460842ab9ca61c8a08fc4730556047c93b82e7090211d46dd42e7855611cc08f9277294e36fc2468f28823f138c15594a708e60f3c1de8585078a1e4c31f947304ea1924321866b05ce545c35082c91b6a041408f8a391d81047e1e783c5059212046e78db31b5e3684154811e947336fc7aa8ee91ea2264602c94c68f27163c2be84cf159e1332173c58f0afa0b9c31f84ce85cf0f3c1de82e689c7138c15594a72996371a2eac1ed1cb9138ea5382ab259910b62ea9363132228e21a7c42d148628e41098aae8557529c02082ab0d4a29141a7948d1e990d3e1558a4500821a94a53948d1e910aae7968069294e01ac036801d08e61d741e7875b078a0f2c11382c7055652342718e2d1d8239dc7748f4d054e187ca2d860106fa3d74321834f29163d52271cf2d294e0aaca46806b003a11cc3ae875b0b0a162c1138f490c3e18042f187928557138c155847d1dd90aae796806d09c6366c03482ab1859366e23e8ec4985b11f471842ab89c611cca538f2d0c7e51cc93b82ab078a0f3c034806d058e0a9c08fc4df023e2a2a271c473294e3cb431f947324ee0aac05183c5079e01a403682c71c5a3b046168ee9054e3d3408f8a8b0c8613847aa42ab878a0f3c034806d058e01ac1de9517020e0aac7168ec11dd23d5427084e2855711fc15544e38dc60a9c67442ab8b0a0f141e782c70b160aac6cd8ef08557041c2718e211da2137c37182ab19d1138e08384e31c7a1b8c15484dd19d1138e08385850b16138c7be8d9b8c8a157a271c2a709c61b8c6744c2d9e5a01aca538e7700da3b040348e2d011a16141e283cb1b3608041bf834506e6296c5c280e31859) (ReplayFast.packedGroup 6 0x4bb47c68f7d098b2b3c32284c51f3a00ac9444531879e0f146d98daf1b8e190c1648dcf09ba0aa4669865f19d1014e08f80530a6236cc6d792ed1b9d14c601a811f00b60994a688125010a00ac2628acf1cca3bd2092c0350262049477a8acf1bdd13166f792ed1c15099601a8ecd1da22b3c1488dea80a7196401a800128e6192c02982651d9a3adc76c8acf026203243f78ec484cb0004a39864b08c600d419082651e021d143f48ee084cb047c09882650d890c8632c80010c5600b40648acf001239843a28a391e31099608f94d081930004315802b297e28e42544053800251cc3258a451bae1d146db83292ae100d600094730c56089c33f80c9006a014c6e386e5064209946df43219b660f3c1e293990c9a36bc37b8dcf059255da132c001023e51cc064803500a6371c37286050c5e0c846d7865d04ca21b2190c0350192014c6e386e5000219fc31584370eba1d6c97586f71b9e137462c4053800251cc029864b0c7e19fc1e783bd053a0c84168c5850b161552029c0010c7e19fc1e783bd053a00d402986f705a213143378c58898b0004522804f086e0f2c2c5822709890b46000863f0cfe0f3c1de829d06420b447aa4321800218fc24f8321019e49da168c0350cfe1bdc02980010c7e0f3c1de829d18b20004168849f148a013c21b83cb0b16089c2708e2d098b01a409a80ab25fe026c93f8dcd0e1a053a168c0010c7e49dc067832105a100d6000863f0cfe0f3c1de829d019251cc317811f0b0a0f1432c8f7f0c86192426282c90a62128c01a86128cdf137c26e8e3c8a6336fc6d98dcf1b5e19bc26e82a911064bc206bc5850afa521a064c67f0192035a254ce031c261d146f940c9800251cc0648f7f2691032600094730b0a162c6cd80010c7e0f3c1de829d00fe51cc08f8585078a12b437b92770d9200d606780c90069035e03f800128e6035ca6184c50a6212b425445318b0a162c6cd44c58dd21b6c77886431df1035e2c2857d0b9a035a254c11f188d035e37280010c7e035c6318c5909d213d462880cf14d1035e000867f01ae18fa223ca390a8d035e1e783bd0539014e37286db1ef900d64698a92800300d40298f7f000201fc257935480a7014c01a8f7f0002047c06b86e50c0a111c7728ebd00b225f444a82a329aa3ce2223c053023e000401a8f7f01ae1b94aa5925310de2104a9440d79e623bc476480310c1e12fc098882f088d014e01a8f7f0002047c0298f351ef200c430480d71d9a3bd4155c63702621bac9fd40d780a6089c3ad875d006a10e41558f8d0c9a18043148f9100023cd4018811f01ae3bd471c813100aa02143d592530d9e3da2155c053006a3dfc7bc822705563b349cc86291f221d247b442ab80a63cd401a8f7f1ef21824000811f00b2225477a4053855600d47bf843900021e4c08f875b044e2b3c31282ed12ce55b49cc864d00a613047018e0b1bde37ac30486b680a7089c01a86251efe014c4b58f30859b0aa409142ab800201fc01a8f7f095e1e4c08f8c3e82234d547664035800201fc3c98053023e3ca401a84a902223d445678e2f1bf504460298f29006a000403f84a90f26047c25f8c3e806b00040298f2900621e4c08f82270c3e04447a8860f097e111c4188879006a09d41668f5505561b5c95842cd8db61a3201ac0531e5204447a884bf000200c408f860f088e20b4368861f085e1d743ad822721fe2bbc00a86010c8a192437f8f5d1d823d649c583291e1900063c98053023e1d741e7875b077a089c000861f1efe3ca46df903b006a04447a8829d097e0aac7aa823d12c20b32155c75d0eb6190c3008a090de63d82088c0531efe1e4c17686f51ec100d602980011efe3ba43c986d70dd20bb47a8400180a600046df80531e523d3401a8f5100821e4c08f8ee9022237ec1558ec10fba1cd471642cd89c238b2155c0531e523d3401a8f511dd212fc3c983bd078a0aac4268f0c8557014c4b641118dca1824262811105563d5406b8e2c806b014c7948793023e2b3c17689671bf63ba436b8275006a1304a0c883124a61edc43788191c5a0aac06b94031ea90aaea3180ea8003000416684390f261d6c11382ab0a621d243a18f911f460bb44b386512ad914c621c875d0b1e0f442c2857d044e3da47b786250e7a1c1c7b842cd800210e43c9811f0eba0f3c3ad83c5044e3de47988acf0c4a380c9cc86011de21304764864d1efa0b24154846d19a1000621c87930eba1d6c2be858b044e0b345d780011e623df425f864d0c0218a47c08f650a8614a47b285850afa17342e48d86800300042988f38983b057c1aa4531844e1d6c3ae84390c9a180431494e48003000425f8531044e4e643148f6f0f2616142be85cd0b92313a298c22700024e64314858b0afa150c25f8793189a14c42948e591c2e3bb41de83c51e222136211841b1865000625f86e50cfe10e43c9811f0eba1d6c113884d0c9a180431480011daa1d2476240018c6e193437286050eba1974437925328f20004a37807c975f0b3421c875d0eb6089c6e38dcf0c9a18043148dd3150f1d246e142cd859a36ec25f86db0d6a19fc3c9884d8dee3142166c6db0d6a19fc3c9811f0082213454386f7059a12fc62842cd8c0a1b6c35a83cf078a2ebc39a82cd1c52219ca1c8ebc975f19fc1e783bd053a37dc26182831945))) (q (ReplayFast.packedGroup 6 0x233e10c821b119d2676000829884b71d1412d942292db00041e783bd053125ae2fb85e9087610dc77f84cf09a216cc35548bb841222ea485c8b5121613b448748bb843222ea4b3c099027d25862d7854a92930e5c21349378872170c0ca95c326f91dbe1fa869f0edd10f62d9843c90eb21d41a1484b8d3e212a48cc7890851242625f8fd491df0e5ca4c48d18e2221b244ac7911835220e914854090e310ec21b86a7019e493a436c3dd241121362e192e4908302640f24831881a0dca40cc909042a27c23f7c21911691eae21c84370d9d10f621d84372b71071e40c8439086e1fbc25385d30f0e4cf40e385772b8610f20e3c7ab040a20c404c81c69063081c10189048f5724dc3d58213013223ba40cc70710621c1c2d489ef0b5a27ec38883e90b2a1fbc2e987870eca2064549889713d652948f58dd913391fbe3f785e90be21992417c5bf0aa91fbe41787ef087210dc25293330b5a1c1c418d307152520be3f787070ba61e0448c89c513f620645499307294a16a44f5899d13de3764915830e90331c1c468821713891fbe38385f70bd210e42fd8437094a174c3c2878713f627dc54993070b5216ac4f7872313ce1aa4388868322961bac8e347e98b7e155a3dfc41129f51d1620792ca8e1b4ff493347078f7e11cc38687070e891efe244870c8f6f07b484747ab842e081c45d47938c2250ea3a2c439086e11f424a918e84674f7c119470d88e617c42f484390e1a1d1433491a48e8b10e4386843709164632386c4730be217a433484370e191cd613e902e8e1b11fc23a91948e0f17c42f4866888f744ac23d91328dff105c8f946ef873238ca36cd1eb1bb11b3e04c84a68d8b0fac21446b789ea13a446a85690132242a337c90b09d2243a32bc657140213fc508465789d213cc504463f807a2692303c6e1088917565f2855d840e35621afc35f281d14c6610815715e5143603693ea8233015408c94a2898b468c973424780b600bc12344a98c161972228c6210ed64cb2223c20704262b5a073c4c101cd0f4637b829b19350c8609a81d7013201b4a2b8a9285db0bb41908495218207cc8304321a17e07cc82f42ed88fa11fc86142cda6622682132c0a508460fbc3c4412588a2252208fc671261a1aa2064cc630cb63112029c03b089100d62d6940880030004a3980c90ca6192c3288053006a047c0928ee11d723c349768f1c824b1d3ca5d8eed28a63db2064c03500a63c8401a945f00a7032402980010c5615f42c5842b088d0326029800128e618ac2c2858b0aba03243298554819300041d3862b00a6157401a865928e618fc1e783c5019254e41648657293e1d6462c8c190d863db492b87491f310326000862b00a61574a3985850b16192c2aa403580a600d4000862b024a128c7bc8acf1c06032451c85d48193014c000812509463bc47b280c91e9a51cc08f82651e29049602980c9006a0004a39863f023e0f141e59277024a0b347a88f4d1dd23c3435086430c8a19247aa8f5d06ea3b0437183471a6d0b362c2858b1b363c547788f6504cb099476486530e8e3e12132d3b125da3e143258f7c824b0004a15927700a618ac2c5842b14724fd2064c001087e127ca644053806a00043158053019228e4132812529860004a39862f023e3d447a68e55159e190c324802d1bf63ba47aa82cd1d81049613280010c56032451c8a450652014c01a94730c5e18fc13a8437023e1d743ad82ed1ea23d6472a8acf0c0e00b46fd81251dd21bac15594771d8221c443992eb10064d2c7aa82e92bda1efc1518e2d1cee0d8ca9342ed844e00043159399019254c40009473148a0994113862b024a161421b857d0eba163c1e8870701920ca402980350c5e047c02c8321010a4d2c43994e684cb000452280c90652014c6df8dd31efe2a1c6e340c980a60004a39862b086e1d742c783d10b0a0f142be83cb044e03246df8db727321c1c3268daf06ea375c1a38c0c8193014c00094730192192432a94888193049402980010c7e09d4a3980c929863d347748ec10c860164a178f54819304940298035000251cc317811f04ca2b3c0648dfb1dd23c34760802b02461d141548f5d0c963d52064c659024a0004a39862f0c7e09d43158437023e1d742c783d10b0a15f411387070c9a54e425480c905da3b8478e82cd1d710bb6a3080590e8a3c042228f9c84cb000431f827528e63d4477a8f191d9a193436c8059088a3e32029c463000251cc31584370eba1d6c029864925d6099425680010c7e49dca4f811f05da54e462342ed806a3de47be8acf0522380a132c4630eba000421b875b0c56014c97594730c9200d431f8dcb1b66371c6e78acf2a7213746ce812b04ca1a84256927684cb05045644053800251cc02982651b661bac3718dc70c86373a132c0530dae00d40009473023e049413286eb0dc60bb47be8f8d098a3b42176c00128e618bc08f86431ef23b245678e0300562a6c0914265824a016c02986d7006a0004a39811f1dea3adc56782ed1bde12f401582651de254e404287a90da21bbc08342659d6e1b5c3ac86431df21374782850d0b8a1e22029c035000251cc08f80530a62099477a8ef1159e190c6f782911df1099608f800128e6014c2988125006a0994321864b1ef23b247c28acf01924a22132c265024a00d40009473023e) (q (ReplayFast.packedGroup 6 0x3254651898508ea1bdca6786008c5f00542be858f099a00041e783bd05321d743ad862f0c0218cc74f827f097e2612319c48b097e278a221c251001215f42c784cd00020f3c1de82990d9e110c3198637091612fc64a827f1d5e342474446cf8e1e00041e783bd053209441bf8585078a3a7c13f84bf0dd23254651847509121bdc3ab8f4d0d6a057c44591f323d647ec5ce444389161b9c3078137097e00043ac865d274621bc01c92531c8e110c195851f0d6504de373860f007609fc40a400980021d647518f790dd600ec30b848b0d9e0024a16886f24a649d402982390a3e04da004c6330c6e00246848ecc8d9f00547bc80010eba1d6c3168f910d9e18bc31b860104523b32367c0011d46185c01d942d10de494c93a80530e2a08e2173d3551e510b461418de684a309449aa86ce84a306f43ae83cf078a0944168864702be1bcc94f42d18c8e163c2be858b27260b0c9a38543099a0b447768ef51dca3bf425f84890a5235ba168d39327e60f3c1e282c900020ef414c82d10e620b9c244848d1b850b9e600876104fe0b9c76647618b1615f42a180011d1226741548cd48e6300041e783bd0532373c7b68425092e3002168c0011d7a3cd46dd8e931e7209fc4c8425184a20b42271c4e3295a334a212c0011d4e09fc7c642518b0a162c3b041bd84a23e240de84250b0a162c3988761a6123842398c1bd05a11b3e2c2858b26ea34242af42519eea09442128d091dba06f47b086cf1f423dd424180011d66182c39846cf837a3d847ba875b0b0a162c3678edd114e09447ba46cf84a2120c3674731922a3c120dec1bd1ee91c3699083548e0f0aa409385de837b06f42c2858b0ab206f47d4874329ae3e22128c7431f5106f62c283c50aa650dc0de8f891eea1944a0d875d0eb601bc0868ddb0c3a12447a241bd8ca206f42388dda837b154c74284251eea0004759802f00ae06f424d80870f521b446848e631dba0cfc1284425884a3b749aa875b0b0a162c4538554884b3dd479284251d0a1c1c7b0847d11211c1e1e283cb04920dcc73185850b161562212cf751e4a10942a9870c884b3c947828f7504920ef41e28425079e3d8439887071f420b24154847d08363312398cf751e4a1c363a38fa88e0f192c23e93688d9f192c9b44667897e30aa32bc0150826099c17a881f142e07ac88c8f23004e4b847bb45ff87d20304ac445fb878e0ee419945df84fa177a119c2331da6081c5d145f7802a031c9b0453182aa14c221ccad7040e2bda21bc0150c4a199a0e8c01503a202ea12dc25b098612fc813425ba05e13048cb4061939201845f142338412086c5cd41c78412085456c4173873205ca00ac25b002a195c49b93ae824b03e4adf401d882e519a00ac437087200540e38125262e19bc07c801d046510de0e38975124a176421c8015038e25d421b85ff115247bc2fb8871113654dc2fd46b787d207ba21cc1c712ea1adc21c423d881a08f22f8c5b70fb1007600a81250be200742078267125612d200ec0150be2007438646b7838e25d42ec88ba8cdf103c91c45f792ea0854337443b8846570c1d14439842a1fba11ec3972999008e2049314802b10e421b85f70cae1b3c11e896b038e25d40928437047a3bfc268867f0876133c2bb85f7251e195c0bb85f1002a008c45d84112406234c0fe86b7096a3eb41dc94bd08451ade47488df0ec2232232bc1c712ea085447945ff842a243c6ec88f88bf7085449045f78e0e071c40c85e98bb22a4a11ec1c712ea1eac23981c712ea10e400a8437004612942f483ef0cae08f43c180db027a007401194ed0852104408445e98bee17a435884370872129c252903b08e6071c4ba8125047a1adc2fd898b09d2261c2ff84dd226609fc87645ffa27609fc87b45fb824a10e48dd8731234d08f632b86d70bfe17dc2f485fb11aa08f428088da933b000474d8e930a523aaa46ac4e909ea23524c5ca1514021a2c4c54951879e2672485c0cf099d2416915877291df16aca5548cf898240ca092c12504b7071c4ba412584b6233c12d88bb0bb2096c09282151215096e09288ef0bee17c400a8023043624149ef81e708221b544f880f90b0a04f409f80db07da096a482c8ef042a24124a2c0f90fe923be2f885f70daa23bc07c892491df17c42fb86d5024a04f44778945081e4eba4a2c1250be217dc36a813d002a008c06d813d11de00741338ea1275e24ae1cd942291df007400a8023082e56fc750826701b51eae3d58a0109f227aa3d5c4e909de279a35bc439086e129c3d586b70ad2243a45ac3eb2905171e1f588ee887b182401d93a2824b38fc21d8437087a171c2668e6f09a222d42bb85f70be2086c10a812527be27bc48241258aee082405c85c50bee17c436a892b024a1bfe07c86fe9257103cace89f112a225144958fa523fd27c607c91f293df10448f980f90da922d610c82151176233c2ec88b4934b0f9c498d29b23f5171e71f86f10cfe10f435a8931134a26342e38219042a225c8f589ef119e22d43be80a5080a0e6c46449ef926217dc2f886d513bf03e420b94fa938b0ee41b182c6934b17dc2f8801d0436086410a89df11d2248420880a5073610a436a83b901f23a82498ce3f0de219fc21e893104122542498c5c5131a08249d78233112e02941cd91eb2aca24c2492c2091249) (ReplayFast.packedGroup 6 0x3fc0888085058e039c2ac922f29364c7a088c4951d8903fe2c2858b28261562077c57d0b0a17347bc8f6504fe172460340e78dee54e40738c7319d2109413f84e11c71039e2c785850afa162c15395e6810b0f3c1e2815f0dee0b2407395390109039e2c283c5026a03fa042c58f0afa134c0758ca318e60aa47c684c31c1500be02180011d3e00bc02ac4951d3500be2c283c5264650da015c00900a609440de8001005600bc04280551d3e36ac24c8c0080ab01547bc8dc71e9a04c43088481048d021601780530eba1d64311920d0d561bc402a8dc71c063d341488f7c80ab4b34600402f80a600043ae8759005e188c90686ab0dae1bc402a8dab1d2e379c1488ea680ab09f47018d9d1bf604c45b0402f80020214098802f1d463de44bf8f50805f0214000827f1d3e3a5c24c86050fce18d402d92688057002412881bd000200ac02a8085005e3a7c13f8f78810b00046d5827f1b9500be0de8251001200ac02a800109320214751860b005e0aac088408589321bac000860504fe4d547448c4728721bdc0af8e1c80ab0154029802b0dd602140af86f71811021602a8053005602149aa8da1079e0f1416382a11b5d021637584990262326c53a86f702be04fa02ac0e7005600043ae8e9f1ef2371c3748611026200bc95387df0fc221e4401934b05d20a8c02a84bd0d1a52047be40558092014c02a87bb1c6901560008e9f005e04c402a8085092e3d92073c02b00a6163c2be84d301d6039c7bc8dc71c061ba42618131194629dc07786f681cf00ac075857d0b1e134c029800101ce372c6ce84c31805039e37584990262039a075c00101d60b4475140eb84fe09f470340e787a203bc53a402b80a61d743ad87590c46483435586b10dae1bc434880e7079e0f14164802b000236bc7448ed1270237aa015c0010c6e03ac08c8dab1d4e379c24c82a90056048a08cc60b04fa0c846ce40eb98022ff424c82a91b9d039e0008e9f1b8e380c7be8ec9026209f43f2405380020f3c1de8297241a2542004c2510002014c74f8f310c2e002413a80e71b8e12340988697048e01647a693551d91039e1e783bd00020a5c13a8e9f0c2e00ec2218ec9254e1f6c3f0883501d63d3407381d91eca397424487b881d74aac23a9427252a38d2073c03d0b0a0f14037809d026a55541aa400984a2014c798955504a2014c79880011d3e185c01d80090eba1d6c2be87590b163d9407386b1097a1ec441b879d04720c0c3928f810a8614a4181875b0eb21cac6bd87131f01039e1288f6500023a7c30b803b0afa1d642c586212b963e049ac88370f3a56dc11c4053801206f400083cf0b1e0ef42be87590dd604dc24580eb00a61bc44f980e7099e3c6a073c0e712c6005401e83cb0b1604d405592fb0139039e034896280a7122c02982211eda16141e2857d0b9a04cc1aa85c9026a2ae2029c0530c62122c375800101ce3aac3a48e9a81cf00043ad87590c421c8c392851f065650d472340538c62122c375875d0b0a0f143ac80e7087a12a425e886f24ea04ec13a86b10c421c34304803b24ea08e492980530e2a383a075c1bd001204dc24586090dd600041e7858f077a15f43ac8119099e0a5c35786f102b200c409882ab044218c429780eb1bf64d546f5422180023a9c0738e0a82b305646e74119837a002409b848b0dd61d74110811902b24aec6e74159800236ac01d86090eba1d643189403087a21bc25e925324ea014c09d823904ea1ac431087151ba504660de8009026e0884114848b0c121bac000858f0b0a15f42c58031026204640ac86f11d4e500c297886f287a494c9cc93850c4226720acc48b00021d742c28abb15261bfc8df84e31d4d046609881bd0442122c375875d16c2046455d8159237e0b1409f4159a6aa35d47aa84e109c638b407c8a9282330054375813116c200c4114848b0c121bc4173940310de21cc92992752696014c11c8119011202140ac805726aa38b473b8e55015601143fe42e7a6aa3d52110c48b0dd600041e783c504423a246d78131188e2d843788ec112f23b42110c48b0c121bac00083cf078a311c37882c918220aa47538dcf00760aaa09bc6eb00023a4c305813704ea09f46fb82211d7a0b9c6dd8321893200bc15542e79d7a0004749860b007a5274a1c8e29026a4cba110c0011d2604dc13e8df7044236ec01e806d28a20284a4e83208443000474986eb02622d84173413780023a4c30586eb026e36ec24c8131005e0aac5b082e71d7904de1e783bd000204dc14b8e930c161bac01e82211e72110c75e81171e5201bc04f810b026a557c7144443802a00f41e5858b0452143403694512646053caae4221802a0f3c1de8001052e00f42c586f1020e0884327928b0a1a01b4a2880c5289903fe04e927d01fd088675e80011d26182c1e783c505460b1c0af8f29291a512209bc6eb026e36ec600948d026608843788c0884434d5479c80011d260f3c1e28ebd05920aa4aaf8a6d0bbe38a409a8df6826f00047498499005e326c11086f124ea3ce443786310951002612880091e6252740008e931e6a09fc1e783bd05323002004c57d0b1e133412880010012110c316862f002a18cc37380010eba1d6c25f848b1ae204dc4f186f71d561804325873d1d5d18ce00a8001079e0ef414c875d0eb63a7c13f84bf0dd2)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x104421e89228e630e0c40b88070e6110f61ab840f087a255a398c155062910f621e8357081a0fe43ab87690e6217f42f587608ed317ac2fe89b70ec300d43c2951d0e511d5e3ab820913691d5e1ab840d07f2256c17891bd12a51cc64ca9299138110f62de8357081a0fe4454843d135a1ccc3bf86c3136110f61ab840d087a0d5c2068731115216f41ab83f929b51cc64e087198f0a174a21ec5bd0412263c21e89be8c6f1f34a5444cb87be4f9a011c2f1004510f61ef83bd84c24f9a1abc3570e3217ac2fe87590e4a254c1de84290e621e2436b843d0eb2143221ec00308e61d642fc8229044e3aac76a8efd04fa09fc7078f9126ba014c25e84cb1f023cf431b843c8e630d5c2c2857d0b991c661ab83bd08461c642f985eb0cca0d5c1cb87308e330d5c38c91a30be617f439d895b0e661cc4a478f848e63256c2fe85f30e761ccc1ce88f11f521e1c10a89708e330d5c1de822d044e1c6419a833b073a0d5c3ac83bd0b0a004c01284290f121c9c0b7471986ae0ef421485850eb217ac2fe87230e4e1e221abc357045608b41f783d3000e19fc30a81e70e1b248c10489708a87086460d4509843222f2270d01703da42021abc50906ae13841f5850d0bd617f4113872512a6455c13f910089c310a41abc509045608b41ab83d303ce248c4bd895304121a144b8878712ed1366270871309b10d5e21083eb045208b44ac897b12a61a144bb935312e2485c2db8897042a47ac47894dd12b608241ab89228a13001c90f83eb0a1210842a1450987d60f5438689590a1202941cd897b12b6169c3b4889723d6537c4b4470d8e1a0fac4ac897b12a61c64478472b81f20b1a386c70d12e11c6610181550b4e1c4c49185ff067e2592386c21511e11aae873912104fa408a2a1c543014a17e42f58229045617f44ac897b0e4a1c4c8829125230a1aac37882c923120aa44ab454392b20e441c288f112b6066c2a14707845608b41f6937b26e20f4a36cc6a707ea4dea367c41107de487a363d3432ba91ac60ae88fa8d2f085410989d28397072c0e281cd039e3eda0e5c1cb1fb6070c7dc41cb8396070484146918d221a5c0db81c120dd1a5e3488fb9035e3efa348c1c5039a06e47da468f839606dc85b40a987da004c1158227004202a49bd468d9bb219768f292ac8c67084c4ed46318426232a317c5c100360084a1f81fd082e040a304c211042e2402302c10b0a5e085c499460185be0b944c945db840a252a2e4c2f107023d4a2a1c229045a20c2297c207040a232a1c3c38707060e04480438791f60e1c4d7450d92b21426389897a89c326dc38a8a1a86e70ed41b944d98e2226ca1cac71f0729135e70f93a11f55133e5618a7714fe1a0c54044a9800e19fc4f04445888a14242798a34888b28ec27a8b708887171422193ab16d1110e27984ff16c510de07381bd0c861292212c001079e254414b86f102610f4600b800d01a90f2e20895a485cf005c00682e6869b05a4a03433f8b82143a190c41726990c1e04c814085db105c07c81f885d30b4c95642e78b82056407a81fa85a3186c92b42ab89b2137440d88a90eed0a4e13382928543099c9308293858e487421b829685234dd442484a4851b0d8c44c4251851a0a4c1e94247812e0244013422188fe142c96c9430802b02ac0228014838f1c7c8f841bd8ce219340734015802a1ff20d9c015060d059e00a89ce82b300546e640fd802a03f209dc015134504de00a8c04826300541a6412b802a55b2091c0150d8d046600a95c8822f00540b34111802a1a3a07fc0150e3103be00a955c81d7005497e40e7802a1802013c015004d035e1098af8810b010c22d407d8db2225a02fd22b0a8101569fc8556800706f400183c5077a108c06b40538c321bd4355402f840628ea015c1c7256500260008e8c8007000400180530012182c746400980aa000c0048251005600bc0298eb700be21cc9a5805900023a34097888680bf18dca3f865c80ab01540018db280ab014c017825100060024015805500023adc7468ef91c4a54e430582b100be01f202ac3c50b0a50dc034800100aa04d475b8e8d1df237bc30581b3022e3b9477480431526005403480f124e2067c9d2405583ae027475b8ef9008600f477281b31bdd014e12880031de100be12880031de2000c017402b9de200ac017c4951dd900ae75b802b1dd24b043ad833f245e1ccc780402b8b0a0f1460e4009800609447788eed0e863424780400384a206f43ae875b0b0a0f142be87590b160024029802b008600bc311920d2ab64fc435584bd0dae1bc4042800300da143405085cd0a8e1c94910931e8007163c2c2857d0b16000c701849509ad000e00080e70006015474f4003806609f40758ec902560aa422282e90006176c40040eb8e0e0442073cf7d092a3db2042c02b0b0a0f1404280090056010c05083c50b0a075ca1b402f801200ac01780e701de010c2c283c524fa02748f980150086014c2c283c5026a03c407581fd13065722077c02f1525039e017802b0b0a0f14042c06b286d00be015802f00de1614035858b0aad00be0de8251001200ac01780430b1e16141e2857d0796162c99193eb0142027c0a7927d010a134c2fb813505da248a042c57d0b165102017c02f0086014c1e7875b077a16141e2857d0b164c8c05085cd01de) (ReplayFast.packedGroup 6 0x2572009c20f0bf217cc00d827507da0084208860508521e1c009904912ee1b344ab86bb1df100864918021040a22f2010c20f003600841f695930779083e10789710a12089c00d80cf12d213a44b242278456089c9e2801a8bd71054add45db84c20ada2d9d3cb271114be37d86710df9136e3b581c889b31e4c13f8698895300c424884da888f07a407791188873291426844258872080c2238b868543104c13382c704a61d641fa82a101de07a47b942a187ea1d64209826722324a0c1504251800209420e3c5b1038d0e362d285fe870f1224306433580b24d7a18dc0b909510c162d986a285c716f49f64137878204da158c3e506090ab615882ac85b3104c935429fa60a0a7a154c3df0ec508b61f48f5684531024741421d80020c6a106c4031be104de1e7813681ab10341d640a985f6063482b402587ea1a9ca8a401392a6004c010c21d0459004e0548953045208ac19a8013076a0fb41f882d905c60b2435a8021004a0e1c363817b13b624cc2d3950323f50096add820c804318cc1c68609070e05ec4654013a6f61a8433f822b044e0a5c009802101aa009416c83870d8e18cc0bd89db12662634154805e804b004c012895729da103c21284d887ef1e1c7c543358152254c19a83bd07ee18044ab43f787ee0b6219ac22904560ed41f6833505b10fde824820c85b3266410d817b135108b61fa8777045902a64a980a905b2083a10ec3f504390b960678ddc85b3254c2e980a907ee0b9429782d904362384a8f817a8a5f02a41fb813311950b96151869713ae0b94465420d841a14bc0bd893287ef02a4115822707ee1b1c2f5951f02f6276c2ed88a923de263490b867f23ce26ba2f5c5eb26f60ef433f8007045917ae1fa878a87ef02a40f383f70f1608b6115822d03ee19721fbc0a907ee0fd41f882e30f1a05ec4ed89cb0a1b01f490b43f781524dec10e867f0f1a05ec4ed898d112e47ac2ed420f92ba086c4b840a987da4dec05486a1041e1e1c4b4896509d225c2107c3ed26f602a434f867f1f1610a44bd941d081a083c49682090ba626fa107c40d014a083c1ce87b507ed083e2f585fd0e4a10342f9873b014a0dfc286875681530fb49bd867f041e0ef4054898d112e47ac36782dd12ed1b3e6ec88d6815302a447282dd143d1a5e16c82db11c519763ac91768c0308a433780a920890ef62fc85eb0456089c14b830d26f500ce0198e7f254d07de300820f077a07da300c20f03ee18041c394590d8d18064ab820f0bf217cc36685f30bfa25dc31786bb082a1cec300895a8c671eec43b463192ba084c478462f8f9a25721dec95d12ee0b6c1038957070e248a1c6c38d0d2e2402107c20f0f0a0ef438646058e0e006a107c3ef085225dca8485f90be61b3420685fd12ae256c35d860483ef07dc31788cb041e238c31883ff07b607dc3d58417082a230c46383890cba21aa318c1f70c5e232c31887ab2b7622ca317c1f7077a22dc38c820911c1181639d91e08c031ccc8a945db9bb2272a1d0c38105e2484210ec69f26f507de0fb83a1252e042c10e8b5e8baf0fd442544d9881e1c1a172c2e505ba26621fbc8eb0ed21502154c229045a1cbc39983f71371083e009802109b2083c15443f78336104c1be41f78b5a07dc3c083a10bae18121d0c3a107ed1366115822707ee0aa41fa829687ef08ac11383ef052e006a0fbc1f70bb6081427b893c83ef0e840858759045608b40f3862f07ee0f4c0fb914487ef042c2e08021076a412446943bd83ce1d6436743a18216004c01080d3041f1b6406a420d841a24cc45b821d128d08361d0820f041a232a1d0c9d304162382199c5ad260d0b8e4d783bd02f71f941d0817b0c0217ac00980250bfa089c0b78dac82f70ccc1d087e5083217ac00980250bfa1c940b683f70c66501c0bd84d905c6399c734921f082a1eea199c7e508320ccc3d8817b2b861eea3d8c3a10fca0fc45cb86018d621eea199c60107421f9419986338bd6004c01285fd0e4a05b4a0384d90f7118063f284190c6624721d0c37f0fca10642f58013004a17f410982170f76570c48e88fd1166169c1fd89df11ee1ac41d0816f0e4624443d887110c020b4c43647e58b7e17cc2fe87cd2a1a065439d85590fb315e498347cd840e248a35ec2610d7a1fe490747bb8426081c47547b985c6421a3d8c22d044e4f723d5c207042e22da3bbd37126f50cd682282c88667169c1ed822b045a089c1f8833506661c3c0a8876511421e8ca7f82968ed31ccc47e47618b564c1a358c5a9260d180610988f4887b1c9c2d494b0877b086c4da438d8d2e086c48b4387845208ac20b872a86af098435d834a85c70b8c358891085c7055c0aa89b285530aa430088c105c2238a154c8cb13ae0b8c4c0417b870e26b44dc838d11f9006e2fe8357081a17cc39d843d077a103c20883f90452006c0128761073a06ac3b489230b7a255c478873302f642ac15382a92b211da649188f10e6605ec85947618bfa0d5c20685f30e760ef420883b5045a089c19a83330ed217cc2f5913d014a19943c1876112451da61138357076a0ef41168333066a103c208892312ae254c16b89772b061d862f585fd0e4605a44aa443d86ae10344ad43bd86ae10344ad843d06ae103c20889571246254c4ac85bd07ce0ef23abc7332316107c8f1443d86ae)) (q (ReplayFast.packedGroup 6 0x9a128c2510bc1182612887968c0b037c0bc943e86b7103c1f6826706b6508a2f9c5650e224e5ca7b443585ea3862190c417064207f40c580fc8867030491e442fa9f248acab244278c4e1162128c2510b3610d4219821b0432109c30288cd2b8e277c2f988a913361054ab2842f1379181621384110be7109cadd8251086a10ccae388a92aca109c10a95c311fd109e1288215043608242cd8435086624d447685b72b8e207445488a12aca24bc213894f07d2485c90394f912521c3c4a183eb27fd109e1288209042a23b410d8935086a10ccae388a92aca24bc1cd840d07de109c97b8783124e17c44a645cf882e0bb407c812504ce0644750425184a225ca17cc51b05f1160e0aa8391242510c620885c308621efa29cc0ab03ba375401e80268a6b09840bd4431802a07f21aacdc504ba05640fc425d81ea03c401341a381ea068a128c5bf0d8e10c4128843508660d5412e89cd13b216e499a885d13ba4cfc44b865684bb0d5412e85d3267e1e143c38a19144218c436743558b7e1b1c1aa86c704ba14e44ff44f18b5a1e142e74355886209741aa44318b2a17cc2e743558d7216e421884330b0614d442383f909ca037c27883548be709442f987850b4a271a2f9c5a70b4a282a128c6c70c0a18241288a070b7e4cd450585f3267e280a302d4590c12097431785f30c0918be36b84190f161824a8e84f1141917ce2b185f28c13097412889e50ec22a4a302c9f909e2284a128d33f04a117e62ab86510679094630485c10bf2094450c9335143a168c10b88dd294a269c506842f886a10cc34b42518c120ccc3049307085e18bc30485c104ba15e42f98251042e239a217c6090c5e17e4302801b085d18be304862f0b8217e412e856313ea006c4fc86a324060c3c4dd889723d6537c4f4462f8c12170412e89ed0c5e237498385790ad6244c128c25126760654a0d85568c5f097427e89ec8c1318bc31989430bf228642de9543267a28742ca86088d47158c2b289068c6709742b18a928c63158c4fa462f8bf218bc103894c8c5f18bc10389428c5f17ccaa18207129d10be2f9842e8c0b084c48d409d808601bc04e45f98b4a09741ff85350a7313ec4f44535886a10cc2dc85f88a674cf483485d2885f084c48f425d8a66097449f825d0a7214d421784350b8251643938a13141a167c2f9830f0e22159444e862f12190976a2c825d0c0918be42980990c5d097629c85c10dfe14d4218843307fe16e431889ab1bb21b0c45588ad1162204c3d087a509ca037c9a6943f082a05e44e1873307120d4c12e83a9054e1072318c5b90a72170437f95c30b4e160c4548dd929be265a302d4590a66253c2dc85350a6610d421985a7103a2284187933f128514e629c85330c0a22e419988e68a7314e4302c2170a6914e629988b90b8214e439388dc8a73169c29a843508660c3c44b885d0b72236229ac5390b8214d439386310c0a16e450685650bb22432302c5350a720f2c2e095610ba61e1c31983e90c0918c629c85c10a6a0f2c2e995610f0e18c4319ca13141613ac51046318a72170439386310b721b3c506463187d214d42e987870a721704ab083cb0c0b1c9c30284350866217431888970c651a5e6ec85b929dd18162d385a1143914e62999459129e169c29a8605117210bc21a933f12861c44a7b86cf113a159442988ed0a7202640a8815d03ca0e7449445358a6a51644ee45358c0a233429989350b821c9c4e885a1085e10d429a890301321c44a7b889d10a618be29c8151032a077229ac533126a170439389d102ae168421784350aca53dc96185348c0b1b1c30286970c5e564c5058503144118be1f486a30b821b342e995610f0e18bc2dc86d90a0627fa36cc6cf0bb2159448d46cf8b4e10bc21a94f70e224b12366c6a30b821c9c3638a030a06564c50c46c78b564cf2351c5a70a6610d4219933f128653dc44b885d0b7224fa34cc7871f0d1a5e4e6869709da271a34bc5330ec224d232bd4f713a1181630289cd0c0a195c27b89d88caf14cc00d89348c0b14cc1e5893f0c0a05dc27689388c0b0f2c299893f09ee2532299d4590a6517f644587548a6714cc2fe85bd086a10cc2d3885d1036225c4548605240d18ce3178863143118c650183e90c5f10d4219859f10ba3a3a306c09903b9182621a843310ba206c44b88a91bd2181639f85408c03037c09f45ff86fe0792299c5330bfb16fc614820713ba174c50985bb086a10cc3c38a21081617e6a7792328bef0d148874533840e4cfc2e98435086614cc4e88787267a28642ca85ab0b7a207450188a12a6514ce2de85328be710bc21a87110b3e4b1418745338b3e10bc21a84330e2214cc42f459987d64bba100c0fd0401160e2198435103514260228faf02dd111e1ec871a886f1664a819564877b0bb427142a1819e160a009c01305410b9e0098446802b004c00a425180260b9a123c013048d06f600981bc8487004c21b422b8026195a113c0130bed06ce00981b282b3004c0ac40fd802603f2095c0130255048e00981228233004c08c41178026045a088c013022103fe00980fe81df004c07740e78026039a013c013004d083e128824283ef2aa41038a4882f710249004021a70e4bcc19c401b8b824cd2009c0130c5e004c10785c100364cd40fb95bb0c61006e107801302f6) (q (ReplayFast.packedGroup 6 0x1b0c6ec826105a605ec45688b101be1fec3d2934d05660ba420a82ad169511a6589846916e518162de897888d31a2c3b980c110ca227a15bc3891c8622c43d288ad0ff622ac409873308d20eac1d482b70c0a0d4a4c3c217145926162998b009307085c51b4981842e28f24bfc217146925ee1038ae292f31b0c074817a92ef13ac572434986920b8a4bac15129fd25ceae192e691c7170c47142a58b72376498882a492e34f9c178951a92d7277c97349699c2a07ba152c733070a255c17882a492932de44a48b6692cb28f42768b7292c703bc14d495d9e1e1f124adc183104925663848e5e92af0f849f349558e6641024a9c7852a111dd61fa87751df63cba4a8d271067a4b5a3d5c26708261eaa4a7c4eb0a0628d24a6c4af0c8e129a38dc71b163d252e88d84c1201925262758b6e928f02fc0608a26918f1aec46341a795ca50cc0d38e431689250e2758b24924f249c5a7493f998e37646a9493d87d6252249cc26d004d24de02293d4926b09b448a42b985320ae43ba4933872e524a48fc26d123d24be2088267125303e475482ec8d930bb437f858501f2105c0f3874524c20d6c03b86c92729243e1ec83d718e9110e10a89010886243c4ef8928925b0f9c2174929843228ca149d26101de0fd491b8292924f249c5a84901920218ba493c4ed145d249621f84a6920324042e186ff0885248e07787b092432e943458bfa923f104c977491d8182290248bc4e9122d246e07980f7004d245e27f8bec922b04f409f803d01b5244e133927b2232211c0008188921f0854487491185ae05ea221c443042a2bea487c20915c5243644b91eb1bb22d8a2cbc21504122b6a221c597042a110a483cb7116e60fa495449058f123e2a2cbc597042a13a459248e9843228aa2cbc8e90b2e1f2c48049038432289a480c21512011dbe3c183ef0ede1a7c14e8f2b053123fe27c8a928b2f23fc10a859709d22c4c5b9890511ad23fe10a862f11d2240420885c31c5607f43df819f04ba03bc0a0809511fd240610484e915c9165e47495c32346165c1048add15da490444b91eb1bb22b9247fc4f909d22d6247ec261295d23ee204929891f30f041d648f797ca13cc5ef48f5812a0502479c21515c923c658c877316f9233634186871635229e3418687174d214657f815d15e51b4e45385548ad31ae45d844f58ad2159c2b08b5a897313d425c46a3809a1b4a008c00d0021189620286a2841f1894107458387c2160a2edc2d70bb51666206859886d30da442847b187ea1ec204ec49f01391a0603486809193042c46646bda846099c207911907da2322338c2d70d790aae2dc82aa848719c4121487f92da21fa298c1ad0a6108ae1f8822a91db037c0bd48eb87ea1a7c3ba48e9843623a2167c2cf1aa613bc6a342cf89f20b3a474c215169e13a45a848e78d0647a225dc26904d612ea31bc2610c6d239659695331655238e08c81fc8d1b0f7434642e987b20ba2470c0ef027918de1f282f10c6d237e56486bb1515237635d8d5e8e370e2458e44b98e362aa2138c4b904e1114e229862c8cbb099c32e84b48287001c0a191188bf701042fd48db8cc646d22fdc03f0bf638022afc3630abd2366021846088ab16bc22a854490631cdc39c88308a37146c2ad48d7aaca2d1246ac26b1939197612286f105310c0698b874506b21972008c0110601197620782670cba2354364878891ab103c13383ed1d760f4c36586f112d9234e350931c919b001c09081438cfe050a465c71517e903960728b8c9193087414b48c78d722c92418c35d1061230e58294f715fd230630c8f5e917b11b4322855a917715dc9b348b99f3e0912075c3c7029e03aa45bc5790aee155a21dc4110bb210ea459c3a3084519b62f3866c8a37146c39d46d3a7e21b4c3ba48a7a636155a448d35527f20de2443cf670539162e1e9858b2486156243cc4a5095a21de02193a890e7099c1f6953d249921c62f1948490df16342c547e383d21f8a435d1df0535217e37d852f0da9212e2bc87cd2a1e1552423c29d0c4a0a5a2c5c58b0e160f4a418cdd101cd0e562d88394903b20c440e8bd69063038c0728bac8447129402184ac8017088c031800a903f194432284ac853f1164313829e903b038466445f9832a170c2fc933a9033010c9f84815808601340ee41bb83c606ec0ef4803a3de1eea400c4ad094e187423047fd816612ea3fcccbb070a32c20d4c1a90342009a3f7cd651a0a1c4467f47e78716309a180c3010bde4e523f2caad1566544c54847cd8af24e7a3ddca4d148e0c3c529410d8e721cdc08644ab8d4a291425547b987fe10249f24201882e08023dad35502be48e23bbd5651a4d05ce0cd8172833306643bb47b18d3e48723d5c2fb0cb914062e1841723e607f40cf80fc89eb13d42808d528c5f082410c862f147d1e5e9b291228f270eb434f87830ede0f0414c80a506523cba2fec7330bf91dde0c780268ed31c543b1d5650e660e14a79475780fa544a38dc4e915551c366ec8aaa8e0f13b45b846d98be237645b846cf80ea009a366c55727f21562351c7332626559215ac6c3056a3762317d3510bb2086410a8a2483130d7c31781230591052600f814903110c263f983d707fa098418491bc8d2f1acc81f4657a45647e2319c38908d118c691595128c5f1d6c94145e1829e) (ReplayFast.packedGroup 6 0xa92143c809050e1e6a0adc5b111d61c3c1818e6d0d3e1b5c085815b0eea0f1c1e0826906aa032cab5415b87ae09d45e68bb505e21ccc0c1880711160c4c90882b90eaa1d4c305815b04be4a9c9f387df0b72213c24a8510854b0c0c73682a52b760f0414e88870532032c157c8b90ded0a961eb8bcd176a2fc40c18293900e0e82143c25f0571094610386ec806f00dc10381a124be2e42112d25f1785061e40888130f3622ac12f877f0d6a007201bcc17180e0a4c0c382a507120b4c060826107b616941748825104e0abc1a587c70fe6089417986c10d7e07bc91e82870d1200dc12887db04710a9667b83f30182098416983db0b4a0ff4158837f1a7e376445487c70fe60a943cd42b185d220948f58dd91a7d0a961778968830f0a4c0c38c8507020bc41eb83fd055e209495682a5194d061e14983d7071e0ba441291eb1bb2061a149c1a105620c24103826105a60a4c1cc843485272f0c14986c31a250ac61588309840e570c5d142b18b4a0ff4169826101820ac4184882705d110ce20a8e1886130b4c1ed87c7061207ba08fc11f189d0a4e90195bf0b6a23b208fc1a10526047c6b38d6907d210cc5ed85712552497c66644338526047c6b48d6707d21a0c2d18e3b1261047e149878f0342081c08f84470866173c5fc85a311ce1a5c44b44338d5e27f421985a311ce225c8f58f13229e0b84653443389d6365208fcc6305261e3c21985a30d06239c44b91eb1e26339c16d8671023e453a219c5dd19e50a4e61c81a118c610cc3838293133d10d65c8843518451c1e10386ed182e30bc1ed8e430c67479431946edab862e42223d25f17ed10ce2198c62886b105421a44338866081c1ed84471b4e04945c84447a4be111c1ff87070839111e1708c068867081c22383690f221bb46d384328ddb480cadf85b501be041c42e8f9722a91776083867088d30ffc2348d4307121772234d2032b7e364c2da80df2a9d10ce1ed83ff08d220948f58f1319ce209c3f9882523d60ffc35d87791bca1a1c219444787b60ffc5da8ba305b61aec34380c12af61fc43f991eb104e22143bc86ed088d217616d86bb02f613ac1308ca68e0f209434bd1eb1e262faa338c6bb05b64552304c3e11f0516761f091ff0e2a3cda291d5c125091456046802688d3111c20e82db18e10a4e176841701f2062c0c8829287ef0e8492491fe85730fd415c43a182ba0e82040c60901010f9e0b08165004d0e8638a83a086d30b6c60b43598182323a0d0cb01034201f41ac95c306d21e1ca8e83e716862d945b1871929fa2daa1f3c35906d20fdc06c87872a3a570c4a3871912ca0f9c3c3813320350f9e4a38a370e220f9c74a903e87cf2554516436995f60da4281870686d3253c51d435987ce148c1ac87872a3a16fc51a84f108d2288c1b4871129ee225c8f58dd92aa628a4516952b234603644a3869686b30f9c1ac871908d21a0c2d18523144628d41f485148abf0e148ec4523840a13b457245158d7224c2234ca3d040a2bb21f3ca33040a2b8a1b4cae7040a28da1acd3191475090e512820515ad01f60d08b012b2601f20d3c523028101f60d08b010b7e069c99f8b7709e22df412194a516562dc403e94f6848716fc2788b7d16d24cfc5bb859d15d616f45b884b306b253dc44b91eb10ba37648fd854129be145459586b50e5e2d2420794230cde4c5c12187b50abd0d665be8b1911e2225c8f594df1692468cabc8b3a834f068458083590d2a52941e580df118e069c5918b6316d610242dc877d0ce222a458887c723de0f9a0d3d4a5079607c447a890707d216e44318b25112e47ac0d3435983422c041ac8ae30e322dac5b191f911521f1c8f7836916220f9e4c6867f240e1c3c1f485a70e2249045b28b33280e25d443a43698e322dac8fc88a923de1a141f387670b3e223a1accb01034211a438c88e5048613ec5494243a67e099ca11840f07da16fc99e85790afa15fc1e983590cde48d491b8e410486487443f8299019609121acc35906d225642ac44698e32233499f88f50b4611a41f48863112e22848f587a312ee47e42a08b130e6652a45a291a3166911a65738b6d08d22c52483c8f507d24aa44a148e591ca2bb45728adb07d216e495448e5918e16f48fd88a923de2394275890691eb13ac5b9487d8b4624c2291d3b701560422234c6b91349068623481a1124d094e29281ee834311a45a789851602550c5ab83e9267e2d4c29194f9161a225c8f58b5129be376459f8b1f2b86104c56f91fb0a821ad4397923924c2094c07981a090cb08ec01345238d16030499f8b530b4a1c443b9838d112e227c4228b51096616e42914469930a2c04234933f10fa21944c1830f112e47acae1898729be25fa432c981003621f2234c985160211a44bd8865111f4cfc5b2486580362daca528b23121a0c3a38dc26105a6553a234cb01267e2c044c2846915fe1094ae1871b294a0c3c44b91eb10ca2c94a6f8b1c90cb0c3c44b91eb1bb22bf238dd51f160906862df85cd0f9a15e40d0855501de009c47a935488d32614580842500360f6ca528469160e2cb42d280c10d16263444b889f114247ac42287a303de570c99f8b1d0e362c9c39994dd0e2215cc447852b098d11a6212801b08d221944bc8dd9115247bc187933f162925e603e877290cb0ff41ed8b1b0b72)))) (q (q (ReplayFast.packedGroup 6 0xa1e14388a885132f6c1448be2832f065c0c680ee8513056c5e1411f823e083401b82778d4e033c14d921b0686098e21581408483178c91a84b4844b16c43ba420d855a318a08fc03727de047a0c3c783014a23e43b740d59a56358c73683fb1a010206ade81bf04b900de0c381ad010203541f980371cf61c3c34e8efb02ee08946d4820d1e150896ae18224841b084c0c3c0d5010200dc0bb820d191e2c5c0df8207030e2e8a106c0d5010200dc0bb8225048208345aa4241844a0354120824b832a06fcade80f101ea09741f3809303b909061ff83d9044a00dc04081772b86277c5a38da91652098416982e916de0bcc41242298816098436180e90f360d2415d4225810200dc0bb82cc841b06fc0c3d5bd04ba024c0668140806f02040c38037035a08343e5802a841b061c6478213006f061c65080d5010201f40e38037191d071e3c19580830f02040c387cb01aa1e0cac084690341061e11280d5041a355c0c38d2b080a1ccc1f28241045205440ab81c71ac509063e291eb0ae21dea0c3d5c3030d0896109818701aa0fcc03e8037044a09041c4824b24be337a125c3ff07b2098416982e9104a0bcc6c1422585ea56fc0c981a3073203c41f381da830f061c1128d2b17b64b9c39984030b7a1dec455879f11521f1c6ab80d506b20f942d281ef04960e546b1424b82a2355c2d28d5d0966139c40d8d4d0a42149404c85ff0ea908960c38bdb292e355c1f280d507e601f41128ccd07320bd40b9819b0e5e076c2a0815111521f1c114422580fa03541f283f307320bd46ab819b03b6054413b822883b73afc0ed418784c64b9a06acc07184608942d880d501021b5c0c384190f961e0c1f780a502ee0eb4a7695a729360dfc1fc8c2f0cfe042c60b873305e20f7c13088fb102e22a44088b91189e1fc41a885bd01820a24125863b0efd061e1ab8e6d13420ac469582f107be10142b8873309a633341768179030e0d4a269c7330ae2101447d88a91c09132e079871c84c706b41314373876e0dca21ac2fb062b058caa3422581aa0204112878307de02940bb83ad29da526c1bf83f918460c5466f8cc319da03041fdc2f10b390c5613083df185e0bc440b88070c123172112c0d506ae0c5468083fb196e081c11243fb9a0233dc1fd83d91cda098416982e9104a0bcc689431586ae39b406a83df13420ac46b18d2b0e2a05741788315100e56ec4ef83f9199a098440b42b181aa2684158925f182d0ac61ab8e6d07520ac21abd5c3134109de3e291eb1bb23572131c03700c1090669580371a75083661c8037189d035604082410f9600ac06a8081048205dc1f787830f9608342d887710e1e134c0d083df05e21014a7685a304c21cc2106c17707de1e0c3e584d3080a06841ef838305e253b439985a304c2205c10688070c122fc206ac081048205dc0d087cb01aa098a120c24106ae323a120c2770482340213bc27716aa035469592e7010210d44ef8ccc886b1ccc202815505e20e0c1ef826111f6205c40887c5100e0d4c114858302f2355c38785c303fa0ed473d4277a5ce0354109827687530f7c4ad82e884ef277c31940d5810203544b9424184262ce2119c2d3182d08c61138434833b10540d1819d03f108a61ac85a503dd02060408c62841b0bc4ac6820c81030204603417d8c8a0b0a040c23304520fbc97b837f0462526c207959d035a308c61782b307be1ccc202817d115222ac404881306a602040bc82ed17220ea42de825f0fda25c4437870f0e2a054462e85b10a8d05f62a085d91721020661784050e660acc4b78c2306a20d4c124817900c60bb45c883a902fa097c16382c9246a48dc91782410102438a114cc07182e08cc1188229073a0bac1f7842308220fe416b86bb04c230bc5c887331c860f942de82768453301c60b82330462132c1cd826104520ea2265c23104660fbca4d84230822301c60b826107532e446118c2f0b7a132a159cc2305e230ba118c5b513be08cc2da82310453301c60b8c2f0452315a156cc4f09d6315a13bc17b115a1fec15982ad0f2e449a131c203179908c611991a30b6a08cc2ee83ef25ee0e8c2ee82ed01f20ea40d1819d833a089c09e408184c6042c118827704f6020480c81351fb1177611985dd162e31ec638802b08221024ae18c8505e20e0c2e181fd02f21ccc95145dd84660fbc2ee860b082222ca114c2d704c21ccc22382288c672ca45a3830916dd182e26985dd0c16080c5da8beb179a0c2613083088c170f7c5748b29168e16f401145ddab8616d62348b0089a7134c59c45a384062ed2269c203178511a61018b9087530ea4ae18233075210441f788b2888f037c3df43a99722080c4a44233846630e2184c5b912ad0ae61d487a6846708cc15c820713be2fda179c5b90d8647ac3fb95cf102d0ae61198cad19e2098415c83d9040e2fdc234821316f108ce17983090466497c1ab423385e608ca184c2f307b631c41fe8309190a329c319923286130bcc184435784262c5a119c419046509be137923a85e70bcc4ef844685e7115c1ed8da705c255bc41291eb05e647ac17083571e2634fa22bd5c3088f1064166443589a2134c22b84b7004d020e239808286270e3c61142f39e26339a15cc2db05a632b2152c09903c509462fc95bc82b709440d0803707ea047c34f820702b6) (q (ReplayFast.packedGroup 6 0x18143ab8c8a832309ec07f4139824a086cae181390b6e03fc1f08369032256ec1da8e7b0e1e09ec63f82f3070a060c2fe427b84c209ec4ab8d2684f7376445488fb06b213bc69141918b6e03fc1f08369197631a466582f102ba56ec1da8e7b0e1e1fe418b859d04f6255a09cd5c30b6e03fc09c95bd2b76037c1fc83190efa22a445687fb032232442798c8a832323ec2ed8d2c8317323447d8d28827333242798cce824b049417680f90322062c09c436986d2165c25c8a428b2f0c0c25c81c706d217144b54139844e04e225cc3030b2e03fc25c80f9024a04fa302c21b192513e627c84ef17bd17fe10d8bd6826f04dc33e459786d24cc225cc30306d247b4222d25f01fd10be10d84b886d30c0c0e3836913be18121b4c5ff088a181410a8303038e110c28085c51e2e165c1b4890304320f945168a37085e28f2222c5ff042a1112302d3db0bff0c0cace81c68bc348aca7b45dd970a10bc5c745d7816e0f7c07b82272ad6009a2cbc40f072e165c49e40bf817e02f45ce45a3a7964e5432484ac8b2f3b9c3c645618ac22e3a2c7c2f51c8a151c1f34589a6d619a22a3c1eb123d049617681910316049407c84170126151a0f0c09703c10bce2b08c8c818f05dc17940b784da03cc25b80c7016d160e9e58df90ca6156a2b8ceb106563b3a2a5c4812349151e49c8ea0813701b404d451b9bea146c36e86e12361146e8dd86e72365111e28d8556872b099c1f8939086d3145c77b41c7872a03fc1b48447041212f4480839d01fe18bc0e38169108223fa0e3c4bd1202071c1758525171e0fa4274842f179514962748bee888f082448b436984120da21efc13f027a02341134369872a0fac07f8447073a18bc1b488f7038e2f9c8d1842317920efcab288a923de481ca7b870f2a5e2f821b4c39d07d60da40e391a30846134c1df83c11526545c1ef85470a490f7e0b483de8a8f13bc5cf8bcb125a2fa2292c4ef17dd0da62928a9306d210aa292c39d09a51456049851489a7210404c8307027e11a600a81e2888f03fc9ed4439842a2bb2215c4ef17d9101e36186bb17d908a66ec88a9115a22bc3fd87d504510c4606783070621100e09e952102810fee4548dd887ef13fc47b439581fe4cc21b4c4f30a0a2f721abc35701fe08245d4435786d203fc1ab839504120e741f5949b175648841df83e9085e55945d988a902d247bcab4833687bf3afc90243d98b5e47c21abc36901fe0e541ab820917710d5e0e3820906ad0e5607f820904362eb21b4c0ff0b2d0d5e5db84f317610d2640e8a8481ff086c07f83570692092c2ec8cb0869303fc10d83570692086454143499cae0d221abc0ff042a2bc21a4c2191509098e2f78f4681ff0da42ec844306d203fc1a48357072a0fb420884231f161714067878911a6486c131940c872b16dc3df80df072a13cc10a8b3a872b345463b86bb04c224421b4c0ff04360d5c68184f319f90d5e1b485d906ad0da61a4835701fe086c67e84ef19f60d6604c81952b860e7c0f1435786920d5c3e5841101fe170c22187bf03fa38ac078819f0232089c0a08043087613441ea859b0cfe307c6ec88a923de1d9c612435781fe086c10a8b2e869308641a480ff04361764548434981fe085447440ff81fe092c31743198d862372139c38b2ac503fe10d834901fe085457b87cb09e62c0a07fc3490632086c10a859b01fe2d5c1f48dd911521f1c8f794f70ece1d945a9867f0e1e13bc5a684430b5e224c2258d9f0b1225d42a540ff88862c146ec88b1115247bc1ab859b07d21d9c3b2867f0e1e230c27783eb082210240f380ff04e63ac4587427384c22084177827311262be2139c58f04e50d5e20883eb0b8a24621a4c21515f90c6610d831908860d2410a8a4302ee11121a4c4430b3608646ec88a923de085451e8a2f07d21d9c208867f29ee28dc2778a311b3e112c45d8db48633086410a8a348623033c350937305c9035606783f10d42035207fc3f10d42545c08f83c101fd0bce1f9871f1e4e20aa174c0cf0d4210e417242bb880e54fa158c2f108020c42156c09303b21782144c2610c090a1ea89871702ba0c6213bc18d1f1d08960fc93d8841b0edca3241f98912125424b8fe0809f003c5074037812a023c0134013806e013c13b801282f7033c353829b148a226a027c013009e1f2c106415b888e05ea08fc0cb110103fe13488e28027004c1098c38810330e41b48c6280fb3d8c0a0404f88d2004e01b83f5023e1a7c009921b05ca545c135889b009e4dfc07f942b0cbe527c3268b01013212b2027c11f006e004c172869f1136013c13c921a802700dc08f83f50f2630e401b811f00fa004c34f83f5040e2e4406a80cb0101035614d829d04760f04134815903fa07e42c080f507ce03aa009c03700fa047c34f815b0bae08bc0098e6d0b9e03542d882251a0234ac5ed873307c2101417882870a81089608f803711d61c3c1038bcd17d62f0c2dc83d70e66432c452956681ab00dc03e815b0b9e047c00987b1017203541038bc3179a0fdc5f84013802603dc49182e70f55056e61c8037023e1a7c0ad822504d20f041e3807d07ea081c1448dc506aa0aec00680ee82b730e401b811f00fa0ab414482b10d3e0fd415d80b902b6308a15dc29d078256ea158d5c305120ab61038c3882b7056c69d83f71b0d) (ReplayFast.packedGroup 6 0xa2e31885408437008c61c42159a9213b46a342098412447c3a6913684131d2c3a4911c838f1c9434d8f2e830f1f0c9fa41838b820c820bdc2db056d05de1c2818282b7008c44a408788e6021a07fc023185d03ee6ae8023843618bc07d89df00464f6a07dc023042a03ec31780ff02b60fa42cd817702f6061c3df840701e2067c08c82270282010c268867f0ece225c8f5846915e105ee011815b042a10da0bbc023042a03ec0ad875f0412166c56d84e909dd056e011862f01fe056c0bd89df004618bc07f815b02f608540e380fb05160ba40bb844316590a2e011821501f60f840e3862f01fe056c0bd8b57163e10245a895c31bb22cfc45482f10f360c4412f83f52a2d05ee2e292e702ee0fda0adc0230c5e056c4ef93da82b7008c31793db0516570c0bd821502b60bcc5a4415b842a231c0ad82f3842a03ec1798179080d056e2db8b1d1616098416b815a82f7071c07f85c51f1605ec3c4428b842a008c31793db038e03fc2e28b57163e1e4420486d90516570c4548311167d008e011862e89d3225c8f58dd911e510deae18437167d0c6618c84e886b70bb437f858503ce0d6c49744efa4822bb2274cccf0d72332225bd2730ded11a66ec95c311ad110e5b98b1b1bb2570c45488fb169510e61f883990a8e12e417a94931c8a219221ac3a30149101e20882be87ef082421c4343876e4f020acc15903f50c4658f8b2f25322c3211dc0f9033903ee10480fa832f161449a82d8830f03d4a2a806b027d03fe011844281f7071c07f8adc81ab47bc3e383e9131a07bc33f80b90685031e2038469176d008e104802301aa026406381870476173c07d41878046031c10d85cf170d03760678306818f082401180dd018e035404c85d901f72e4caa883f681bb082406e40c78412008c06380fb01ba035404c813f028210d41ce8b82818f0f8401180dd01aa026409f8141018a032c06780b9018e166c21585d9096e042490b801911421e8c0f781510a7103760118187038e03720c3c02301aa02640a080cf032e04fa063c0230b8a061c063831101f613d2188c02301aa02640a085c5018e04fc0c381978046031406580b90436035404c819708560c443e291eb127e13a43bb442b82b201ea0cbc0b904360264011819706221f148f5893f09d2570c2ff431187c2166c167c1ef043305440ee40d58856008c188842b1526176406a842b09de2a4c01180fb0856035410d8cc50be222a48f7921704320b3a277c21b1a9d10ae27780d50bb20824282842a89df035410d84ef0a0a357a188c5cf1525035606a831115250356011831101aa082427c43118436008c07d830305d2176416740c78622031c17444f584362f5c2748bd4896f14945f3423b92ce03dc17380990282032c48d826707da4ff4a76840f04761bc44b682e587a6052e3f1814b03b908ee20782670cde12d49e5865f095908ae1cc822a81ab1a84172823b0622033c27a928101aa04f40a084b72a6914ee2f184ff8bca4c9a27ac6a105ca08ec06792a089e7118c3ff44b98732163a118c5af04610a1e1f0828687534f6c2da438f871e0ea21cac59f2ab108ee17492b6802308ec008436989ea3bca1b0c0cb07290d5e1ab8cb6838f0c0c0e341898826062218bc36110610c162bb884a829307a40a44219843608646b584f31ac108669fb802281bb037407dc5cf01fd008e10480fb0046086451f40fb81f6008c1b48305062e02644b38141086a0e6c25c8b82862f008c549802309de2e32182c0fb060a0c5c011836907de1e0c0bb85b11e2e526c3b8870f09fe159c0d38a9289ff164429d430580464b4418285c50f1203ec9288561004612e65ca843717090c160118b93062e03ec01183ef097213fc04c83050896253433284ae89ff13fc5c5456186d2008c5c143178412008c18b8b7e88d3101c2b44317862e008c9684445888a4b6c1419008888b43d439a9138886b02642348840834f02640d38966862f082418b80230ac110be03985a2862f008c22280fb085e10340cd839b054a526c1db83770e5e08242cd836917062a4c5ca87132b6222743cf8b8f0ea205742458316885f008c222820906d210bc1f285dd0869111607d802306d20fbca4d853b041211145c745918ec62e1229dc209170512e62828a92888b1da45c2443597ea1da45e8442f978e2f044968bba86b3188439243178e2e544c961853a831b063421a40fb80464cc206ec21b04122ef2011c5d900460c5c217402380460c5cade80dd0a2e170c0ca85570b5e17e403a81030896164206ec5170b8606542ab841701ba17e403a80fb06b104963c1812486b3045c7654317804609eeade80f501e2045c0ca860d04f50bce1c282f10c4909ee28b82508323237c36186b9151d04961f7906a8047008c092821b0bb235542748d5a824b008c10d85d90249062e71b8896824b497c22295c30f7204942748c8b1a4e18dc66441259aa634946448309198d008e01181250316176410d821906d21f945398a912706225cae1925f153a1ee447e8a848317086c10c836902ee29cc548925f150a1c3445488fb2b864bd2011c1250bb2086c10c836914e62a4455885b707ca570c92f8a9d00462a12092c5d9024904e6208839b29360edc70c4125824a04e410d8c0f2b86086c07f81911ab6062c1fd419181fe086c2db83690322))) (q (ReplayFast.packedGroup 6 0x45420d9c1b30ba5091e362843483671d8415c933f294a1a541e59433048617640d080f10366067c36b81070cd603d406f83bb0d024f2402082470d5e136c1f6886b108e4ba421d42478dae041c14d851b0ad6138c12343bb8dae050407783ba848f1b5c357851b0aca35bc1238c9685730ae4a5286d7020e1ac434a80df0796090c2ec933d0b5606841ddc6af077613ac6ec88a9115a47bc3fd85db193e53dc65243bb98aa159435d91bb0dd244ea1d6c04902810ae634a80f128660ae418dc19f006d0ae634a80f5286605040cf80ee848f1a1c16b914884874cfca5282b90d8e090c0d0831b048e570c2758cbe848f091c199c5b92a310c6e12186c703420ae4a528ce50aca53dc388889d2b861e7c1398cc085730ae41e594a519d613ac3b08ce28573090c15c83158ec2068215cc213294a33242758761198d089e1c5822684ff176429942438d8e09fca5285d90486331a13fd50d294a09fc2758cc084ff529413f84eb0bb233241258cb507020bc47a9833319d509fea52827b19ca529413d8761048f13ac66e4243a94a090c1998ce28487570ca528cbf0426068413d824b19ba172465942278e66101438882731b7a0ae444541d18e5e00fc13b92868363063c18a416d8e261c4463c415f840a197a0a9c4b92925050e1028312824308142c840ed8aca09ca068c1d9276502ee4538b9d0d0a2f9a039c92117c901c60a981e90776079c20780710216246c07b80ed005202ec21180450092089c0d0929d00e639e41cb85310afe16342a24073800e392c6d18e4f0dd212ca038c3bb081e108c003867f02a60f341dd81210286446414c86811e560744038807300ea034419381e7253a090a068d11901a2001c33f83cd07760a640f4858d05463dac522824502da2584301815f0a6221420afc0071c92392c72d8da30dce06c44be412183d6079c0808153000e19fc1dd939d02be18542ce8121000e19fc22684ce82bf079c216415386360e6c12383cd03ce103c0af82c9096a01cc9e593a70c9202ec02481531525057e1dd80070cfe12ac18d839d048e0f340f3815f15260eb433580c902a63bbc52282991d3a09fc30543ad863612ac207839b073a0eb4279c1e709e516763c394ec8957161c2bf85cc8637103c1dd8422848f0eec207842303d20dfc1ce839b048e246c07b80bb01720114024857f267a571431282b30b3a1812123c0070cfe07a40f583cd077621ec0138075048e0a64997812114aa574c18d8dec848f0e740f481eb048e12aa3d3c6e30be10b8610d860b05c217f2371c21704351a7670d93468a0b1ba437186eb238903ae28e95ad01d60edc14c44f589124672279c3130c1218947a180fe855b075c1564259811a096222fc4a30086117a259c48d0f4d0f762478823249615b212bc20317d9094e34e825328b23482129c253167614145e2869d2b8633e468a933f0b72546468d425384a62a643d584f484a7094c2798d1a84a7167c3d58d0307ba1a742828bc5294a32e468a87610b7234446ec84b311521f1c8f7881b04ae094c90347ab8a0a17645e24505840e340c34e85050ba5008e0118e088567008c159408180460202119c0230465004e01180128343008c0d0422180460882064c02301911e9e01189d48f43008c6cb479b804622fa3cbc0231a0d1e4e0118c708eff008c5da477d80462ca23bbc02319e51dd60118ad08ee3008c6c6476f8046360a2b6c0230ad9144e01185128a23008c28847698046330a3b1c02319ed1d6e0118d3a8eaf008c69a4755804635123a9c0231aed1d460118d868e6b008c5ba47318046350238fc0231ac51c760118cec8e1b008c5f1470780462f32376c02317851b860118bda8dbb008c52746d9804635a2360c0231aad1afe0118d4c8d73008c63d46ab8046343a353c02316711a7e0118d188d3b008c68e46978046347a344c023168d19f60118b7a8ce3008c5ae466f80463212331c023195d197e0118ba28c77008c653463780463282319c023191d18c60118caa8c5f008c58046258046308a306c023182d182e0118c068c13008c6324605804631722ffc023189d17f60118c628be3008c53345dd80463112285c0230a1517160118d948b77008c6c845b7804634fa2dac02318ad16c60118ad28b5f008c67345a3804633322cdc0231b15165e0118b6e8b23008c5f5458f80462fe22b4c0231afd159e0118d7c8ac3008c6b9454780462ae229cc0231a1514960118cd68a1f008c64c4505804634742de87851a4216fc1018b3b09e64cf468d857929ee225c8f594dd0a82552467c44f984ee05d227ac2171a0513ce011933f1a39061e2d48117030d13be05581351f251396011821303410aee45787d5115a1e842dd80e90d860aec27984e489d31d6c3ae80e685030ed4140411b804649b208ac11b022911a601192588887008c5da8bcd1786157c5fc44378d5609fc141900687ef16ac48542a18542143a1fac0ef02810f8686381f320c9082e3f78a9704160c861908bc10e222f1a190c713119504567eb8115209d089611288db0cc645f43a391d0844b1c3c4308663236e1d348bf41f9844a07e424c848d23290b4e169802313110c4e0118b908623008c1898c3885a7008c5578a7d05a62a32096c12d18c21c4c610412d8e221c54612411b825a046c7d942f3804647f215bc6f5110d) (q (ReplayFast.packedGroup 6 0xdfc1ba837704062e3a21bc20317810ddea528ae7166e490432b8b6c86eb5294a7b889723d60dd456b91f915f90dd638885f302ae1bac840423f847e4ce402081408603098c9a342c585ce0c0200ec2c525ee0ee420983b706ee00741f780a5086e0dd426a858f0336080c33e44d58f0e2fec0cd91f486eb10dc1ba82c525ee0ee4a7480df08260edc1bb8179003a029426a8787242e225c3e882e31725135616292f70772007420983b706ee53a406f8375099705e490b88970fa20b8c189443786ea0b1497b83b929d2037c20983b706ee05e400e83ef086e132c7ad82e289972e3418984eb0d8e2e2a21bcc5b09962e521bac2c525ee0ee4a7480df08260edc1bb8179003a0fbc05291a306ea1e1c1298437178e132c68b4437a3460b1497b83b9003a2e0c8d180a506ea1e1c12982c525ee0ee4a7480df08260edc1bb8179284610dc63b84cb971247e221bd1a3014a0dd43c38253058a4bdc1dc94e901be104c1db920f112e1f448f58ec686eb0b1497b83b929d2037c20983b706ee05e400e83ef2846132c8d186970dda1ae417187d30faa47bc4579207131a1dcc2a087410f4219fc35584d506ea03340d442c5858a02921bac4371d850b1620992f7076e0dd41bb82c50af602dc2e445cf84061bb22e4c13f027a00f40d4459b8bfa09941d4457ba5ee0fb41f783d50d6a15ec3c3859b0b3b16742e48c0b18a5172634286831805167601a8c090d16319a2cdd4a50b3600d4633887d1725166ea52859b171613ac5c6459ba3f622a48f7898d0b1b314c2758c5a8af74bdc1f783ed2346182430586250bfe1c4c1c6815102aa31ac0d04567882655122b0c2d70b1d157626094192886144a2a5c15504a50eee1dd86db0dbe472a113cabd153e089c55b43dd842219f21a5c2110c5d0cfe29583dc82b71b5c0ad42d784ca004c36b89df0046041c19f42658026182436b8265020e008c2a580130f12455416b860c84cb0d2c20880130dae09922a5c55d0a960d2e4ef834a8a971b5c00984110a961e4c132c0f904ca0bb22aec2a32b860d2a2a5c01312090d2e36b875f0f123e2c36b810700460d2c31d87931bb222a48f7898d0dd245521a5c34b241e225c8f58dd90f2a1da21a5c34b2b8616da1a5c9df0b5e098416b83e90dae008c1a592308a6b19944a6866a8a4b14948c186e522f5149636d86df22f1143e62c909f172513c624c847f1fdd1266086849508fa3faa086c499092e152a03cc079021a0df2271c0250acd133e101821317a912ce2bc87c287270e4c3f3449ba2be130481144918426086a243c0232afd0eee8ed83bb239d11ee1038b8a886b0e64781441d8af651121fec7cd26790ef60b48c6a869b159411341d18bc6281201ac0350342166c1a68d8f03a234f41f4838b0e6636f499f8d8884ff080c0d041d183a23564206918704fd0d360e88d590e32166a13fc25303a235642cd827f0f0a363c389803503420e440aa85a72a9a080c69e95c317c909fe01a81a1284a094c0e88d59006a06842cd85c102aa0f2c6c7827f005e52942e88d85020e33842d486c31b1205c438b86b3214109fe01a821103410746272803584fe094c01a834d0496175201ac27f04a600d40e8434d805e085c6ac427f869a2f9413f859a869b0d3420c855c869b166c6ac87191b1e17645f285bf267a15e490b8f43081616f444b8d3d23d6066c7a7877a83a3166c69e834d1b12074438c8d8e869b4cfc2cd41d1a9ee225c8f595530bb22f9201ac59b2a1a468c2ea402f8eea00bca2c8ad4805f074401a8ab10eea00bc52883bd159a0c3c44b91eb07fa28eca86834d15490ff601a92a4877b1dd401793e914a1074601a875f0f1500d60e882530e2600d451d839102aa169c1de954d15490ef601795c314a107460e88acd005e294401a8a3b0eea50cc0bc91a30aca089c552434da9be2b220e8d33f0ee900d601785d914a100be1018a3b0eea00d401785bf0e322b547a19217154a225c206839b033631ac8f581e303a2150201ac1f1257d00be0f892bd15620ef401788a923de1dd401a8ad504a6080ca7b8a3b069a2b32017c02f04a50ef65588253077a00be2a0872f0e662a9411e819b005d0ef63ba85bf0e1e22a48f784f1240e2b52132c78904ca271421443ab8db2084c33e433f8f1e02048aa42b59d7e07920c5c18b1f9a3f420c5c47b09221214894417b9fa605ec899849b226905ee2428487226d0096ae1818b04860ad41fe8025032a0cfc0bd8b40867f084c15ac18b036630c2012c4b3086a062c2e081fb01be07f420a83f904860ad42758f130b7222c473a87a50756107401283891a5d00960c582430b8207f41fc841509660ad421a81fb07821b5c1de929103660cfc012878a856b05ec698402581be3c4c2dc82b511621c6c73a87a5075610748588025068a3202259c435031617040fd80df03fa0f0436b83bd0366090c6a485b909d614d46a384b3190d10d60c585c103fa0f040d982430dae0b6c21a8d4909d6351c259c33f004a1e2a226c5d320d217321adc7d904a1062e22685250316143c2e7867106b612ae10986be83171134292818b128a1d5a0c5c0130ad215840c5920e889b004c2b486d7089a15846ec88a923de483c482850e889b1afc16d80130dae1e3c35d82a31f3510ee1fe817a886b0b6c16b8c8687771b9c8aa42b98dd6) (ReplayFast.packedGroup 6 0x32c0de80c5027e10ac9fe80b90dae03cc2d380a500260fa420f83ed05320f1c0ee815103de1f143e791eb11461d943d08355022e110c03a85410e5e156a0f4c0ff04be18320dec2950d4a0aba03ec3ed037a0a7403e8296837b0ba425d8269079e0f1c052841f037a050409e808d0a2a07a40848581242906f613483c70af207a40a040a5837a17c41f6906b00263e2ca7680a5073a09bc1ab877f0ed23d0c3bb426f814a0e7400983ed20d609bc120875484df02941ce80130c12169c12f4265aa7a0a0212fc55f0c4909063b1850d0b6d06f67c58142834b1ccc202838505e247ac4078177102e1de41a8877f04be56ca0d1d58b0a81046e1f5893281e705b42fe80f30dc60fbc3c19483028503ce0b680f30cfa046c2ec82050b1d05b63048167802617c2079c0f302ce004c0d6834e81eb170c07a81a482cf03cc0d683aa81e717f407987830c1103ce10180f30b1e1d540d688b50d2e10441ee8f8b0b62198ca4185c507720c24494877681e7080c1f780130422520c36e40a1878e3ad202fc0f300be05040b380a101e64cfc2e9814100be05c40d0840f2b4a03743c394a5008619ac0b68a9282cf00742078e4d077222ca079d33f081e56942e9805f0d661e1c0a0801d060e025409e83a302e2246c21183b7077212cc0a785bf0b660b24a3e9237245e089202fd59d07d63b9c06e840f2b4a174c3c38141267e529400e813d034603cc07b81bd006e02542df84b30b9a15f40b382c100be155c93185550cda3a547fd92e880bf0684357849f279a017c93182410a0a146c0e2907b0dca41f202fc2f7029e0c9c0d086af00be090601a825b040615945f9405f8342141428d872d00be09042b282031741090614281b9215d06f625980a1268216fc36640dda846099c2e98787081e569400e824101ba0e8c13286bd0eba0c344b640dd84de103c00e82670ba61e1c12083ed267e5674183809901ba032c09f8e411236091421784a705fe0a640de82c884df099c00e840f00060994ace826f045b08b46fe426f8ba6000c132959d081e007413387870482508c1f6933f027e01c43da83d30e1609bc0ee836d105d09be3f18a3929d60a5a132c40f003a099c2e987870482508c99f95a50746285c1b086bd02de246c06781311bfa3aa40d092e3253a21fa116c093026a21ca0f4c08d0559043624c810d09e23fa20b6c6af0a621674846848b212d04ee207801d048d03e60db8fba80bf525486d401d881e017c09d816d01f25694a52801d26a61cbc99f81879726317c1458c668277017c00e840f06ca04ec1f6869924721d1491a8071062d04ee1cd805f02da529409d85d30f0e505458c413b80be07a40c385ab2b2600741ae836500be103c09d418781f207a4389839b02da06841168187006908b6ac9805e83d3017c1cd840f2b4a529416c416d83d2103c02f816d2b4a16320b6c1e902d904ee132807102760b241dc8429267e08b209dc40f0c9648d491b94ab09d2108409d4265858e09bc16541e98d8e017a0b6c6d7003a103c0b683ed04ce508c2b3836505ce0b2491a831682db017c00e872f294a05b407c418782aa0e320b6c16d0a8248945c6416d87c622a48f788630552300a07cd1a302da017ca5280f907362b741bf840f2b4a2f1c00e872f07d236f499f8bc082db03e41cd91a304062bca07cc05f081e5694a52801d0e5e468ca11842326a60f541dc82530ace03e40f4826518fa150445491ef10c6481c63a870f02da02dc0c3426584a61cbc2a0934f184903e68d1805f26a6094c20794232b4a529400e872f01f207a65e38b99241e225c8f59225177d03e68d1805f26a6094ca11840f2b4a00743978203167a0d7c584405f80be468c312405f86d2017c00e840f01f23dec17683710e55067635c87730d55017e02f81e90339017e0ce801d0e5e182c2fe83e90b4e0994342876700be0c4a1b4c19d003a1cbc441831286bf017c90742fb8c4a0e44317419d8026182200ec01d03390626101858e803b062420795a5294a00741cd82d9960a080c5ca42c5a27e1b6c8a04189a67e0622143c5ad0025067600e828701f20e6c1d440f981f20b14364819d12690a1e1cd859a83d31d7c7d341898ebe00741cd91a302e21acc0c481e9050e1e8417d82d90d3d0bee8d1875f0f421acc1cd817102ae4292162c41301f251541b1872a850f07a40c491a30ebe0074359839b02e2529414382c505b3055485242c58ebe1acc8528157086d0a1ea5281e923461d7c11dc203064107a60c491a3003a0e6c0d088ef0ebe1acc0b887a10d4e541439a4189803a0e6c143862f050e062411d819784060c4a0c4c18903d20f3403881a30ace23820c4c01d0ebe0a1c3c491a3073605c435987a1032e0b1421084130312099c489856707a60bec07742c59cd205542e741a383d601c448a4189a3460074143823f0ebe1e241cd86b30f4210841b4841303460b641af83d303120b2417d86610de2114c48d41a3a3460074143819708260f1c136891501be0af41be84cb0c49065e21081e701f21bfc0d182c5032d0da60b883690a624252143c01d045b1e1ca52842123461d7c359839b02e2169c1bf84130546042c1ba82530e26490444e88a110161e8ca7a8287045a05748ff82ef210239a473383d30bbe09f413385f316310dd6a5291a30ebe1acc1cd81710b4e))))) (q (q (q (ReplayFast.packedGroup 6 0x11cc2b6431588e6144a186c4730a210c26239844885ff11cc235408988e6022217dc47308c90bde239846685db11cc285401b891e006a173c4fd00350b96273801a85bf158c00d42db8a0e006a16cc48d00350b5e245801a859f125c00d42c7890a006a162c48300350b06240801a857b11fc00d42b788fa006a15ac47900350abe23b801a855b11d400d42a9892a006a0a9c39902a5097e12f92de852b122c2ae4293aa86004a148c61d08bd06ce0d982d68487090c16b418b92a6004a0bdc01b03164a340bd42338912006a0b7c2330c150066027801902dd0a3e1038aac851b081c54e428b840e2aaa143c20517a909ce2a185f082b748841f58169073a03961df82b481c71e443c686d702b503861f485a704061c1c3769241034a225a05dc0bb01ca2e0205dc0e101c63052039c0bb00e509be37b802f039714140e582c484d34c3c99e41cb8dbe1b948a44015802a072a12fc2df26dd09560f281cb034105360ee814c836f06dc0e681b91f8506de86281b71fe503be077825d027908be32d801a845b128c3354227917a542a111c535038d085600982872679031e10180c6803f4ef41bc4019803e006408441f985b6304c2758c1483d31c6400941c783f212bc00d41bd89f6006a050c0130141064e14385ad014103ae0758776831f505c25b413b8f0e04ea0afc6b30a6204b4843415b8ebe03ca090c39315e904361098a7281af12b4086801a81ab126c25f901c814317c41a583f30eb2035406b8399082a21a4adf819301624b84050810281af1d7c07980d702b617c206bce5701ab17c492d80d5073a035c3eb81208273110400d411b81661b3a07ec51702d24fd206bcee708d102f60a1813906fe08bc07e82fb045e0dfc07e80010c1602f4a4d83ef01ad03f608d82f5069605840b2843301fa56fa09cc0ff070a189472b834a81af0f9430485a70c4a0c2cac39216813715ac00d4025880a06f200dc02501ae1afc0c78bd30b82006c55395610429006e0e3809b0216035c01286bf031e2f4c0af801b267e35446a594f7112e47aca6f8d48804b177454985c32ac2564c99f85e903422a4c1e595c3013604e401294a51af2360466c81570e22159420081bc82734cfc2f481a104222a4c1e584110b8650dc0bc95c30272089a08cc5170ce5035e0f48a9301ae543404d9459023107a60f48a930446570c04d4223802604620e3d5c31525046608c81c703d3085c2a341c782322a4c2e083db042e2af40e38727156d071ea7c889723d6071a08cc38915260464a5281e90426088c17885a71ea6157c66a827b1641088e1eb94a519b61ac40bb82931af504665498119042619c208cc5690712092c29c827b0ea604641ca41e99526084c0f4835b166107a6549824b062a2a4a0e3d4df156906f61c5873304e653c4446856f0a6d068e0de91d30346478a0dec1bd0e7a1d248e141bda3aa1cfc8dc41a38e8647020c7c1f11525057e6a78025154d02fe05f891d1491053634881a0823314e40ae8752819b50ac9eb40b782f20d3204dc09b0eae2a4ca528cbd016e376469840b7816e348c0668d390eae2a4c45491ef061e1ac469940cd81361d5c5498025003634da05bc7572b26026c69b80251525026e54f809b1a462a4c10885d91681026e10b8a9e80ef01dc9ba809b016e06540c780cd028204fc0558119004d03361b180cd016e065404d937506c601dc2f8814d1f5a066405680ab02623a64a748254829b17c47d681198c7e01240fc8a92819b16fc25985b2816f0d8c03b80b72729032e2598554816f026c9ba8edf0caa194c327810d1526170c0cf85550af202dc08c8e71096617c412e81410026138c06580cd15c1046625982110ce102de2e185cd095619c204dc36300ee075c146928b013616cc2c285870b7e170c1a0845d26824994931932305220e8c1d28013003e178c20783eb142e0f4c7fd82bd25d2386c225891481370d8c03b828d03ae05340d5815f03ae0d8c03b814d0356145c94585e3051a21249ba82230522046404d80b708c1057e4ef80a2829715945604139956e15945184131827e496a08bc0130f1903ae90b889723d6045c3b480eb0efa080cae1877e81d703ac90b889723d6045c3b4840d0736526c1db813903461dfa08bd4df0b5d03ae90b889723d6168c103877f2b8616bca6f876881ab042c0af842d00030004052c5f10bb2050a03ec1a5075d00462c88dd90efd000600980a50f12000491083c107da545c9fe86d701e6169cace839d0c1a16d42ff801102a2210427385dc802316d406a83fa8003004c052878900020fb497b93fd0dae03cc2d381e8800f3d0c1894001802602943c480a5083e4ff41f6807d04ce0adc0088001052e0a64065869b0cba49bc00384ad0005001e052841f00fa099c1f6801100020a5c06582990de219fc00382e50261004613393fd04590006000807d014a107c9fe80eb0aea000413383ed29d212d403885e307a6004412240eb80fa099c9fe80a5083e004c1f6874509e603dc1e9814b07e901f603e80cb037a01f406280cb27fa1b5c07982e90b4e0294009841f07da045c046851503b2075c277809928aa110c0e386f501d5071e075828f27e20bfc54981c70a921e841f0849509e9045e03e80c5019602e49fe86d701e6169c1f4813f0856045c33f898d11421e8c167411780fa) (ReplayFast.packedGroup 6 0x1fc0d083fd00ef01947e2803121b20024871874721a6075483a852b00ed01fe01690db093a191c2d590e505861074266401f80ca01fc7e2400980ca3f1400490d70196068401690db003e1874225807f069e1cd487087110e2a19f405086a6803f01942538009805a436c32280651f8a43640048e8b093a435401884a9010e43843d7861b0e02216407383170a3e14ac168834f0e5241d42d683f306564f3c2a995430aa2007c33d836a80ef0c5c42d87b3010d00b686c874921c21d0c871874f21a601dc2a990a70ca21c0432c80651f8a071c9c79075005a051404387a90f824f440c240778cb2019406b40678aa6438a032c06521b20dd403382f701a2128c86d90d90e921d0c870940121c5019e03290d9039e434a032c2f701a2128c86d90d901c6019485382f701a2127c86b84a321b6436405280770342433425e806704ca1d24870874321c60d9c992406585ee034424f90d70946436c31a804321b201943de874921ca20fc8708859062e1d3c3a1851f21a6438ca0593a92802437425e90750dca088429085270555034686c82f702fa128486d874921c243943a190e30e9e434c86a8553214e06d483a832b08a202940378009064a03449e381e9083e0e8c996801d0bca06e47a581a1281a05220dac1b5067d05f686a82f721b2435c252839505fe437c26e82fb1076494c13d90e10e7e0e1c87190e502fa437213dd0d705ee12941ca82ff21be137417d883f10b220f442790d50c360e4c86980a504f61b5c36d928521ca43742f785ed0ed61aa479d85710e4509ee17b82ed061a130413d92dc8727186c17b90d9039e1d1c18b90e321ca147c38093bf0e461e041a742ffa1ae0bdc252839521aa4364a3d90dd072643843a6873f070e434c871882d28264aac866806705fd0e4e17b839309490e5686c863d0c72190487190df219a504c869874d21c20e4e9e190e4872314ac0da8316871b02ac97f850102050e2627583858516292a1bac1c520e90bde86c82f7056e435a17bc47121b2191c32890db0e86438a065d0d901960b1a03fc05b08c601fc06b85d3025e0bdc41c8088819706b4097808900fe118c06b87a92556016c06582f70ba5038e3a790d28197032c1ba90d500b601fc0d680e321a6439423190d901ae187417b883f10b20c5c3a6851f069e438217bc2ff05ee18e432084df21be433482386f32841038e87280cb06ea435402d81ad070a43841c4837d00261e841cc839d01c50e2686c851f089e0c5c42a92ab05fe18d431c864121b6437c86686f31dad0e1686c8627069e147c18b885525560bfc31a863921b64f0c86f434f8e020d3c92b40cb80b606b486c90e306de20fc42187470e7e21643d990d321c20c5c28f80cb06ef0ddc1bec12f0be10dde085801301061acc016832b20e9032e23185bf01950dd6231807f12490d3e050872884f71a048024265a92a437c26e822080c311ec03086b104260684030950d042e09945508ac1061e225c8f594df157d0996109824b034101861a783750eb61dbc03082650ea1018610981a10832018410b827b0be10dd620c95c300c10d3e3b88215069d05de0bb821714ed05de272863706ea31b41be8c75121e0ddc6418177100e0e8499f8c9e86fb081c1258b9c86ef0ddc31b437593be0dd21bbd50d06eb081c5ce436182aa18ba1afc0130ac203ca0ebc2150f150296052800b0632564c0ec81d728660dd41b0871906be0ff4397818686eb002c052839d2b26094c1b0c3190132025c00581d7014a0e6c36b836106ea174c33687850d8e0d44113873b0bea48dc35481ca86eb075c1fe80a486c352d41b0431983ae0c62117c22f005d0dc61ff886c86db52ac1b4c5790f9a4fe43f4435f8b5257141a8c49f06c10a3e2de840b040e48b461e400b86a20a3c005835e851f0d441b141f983f20a3c52641f9840a07e2143c1f7042e0a1a1b2c35f06c70814402435f86be28fa1b0c4b30fd10d7e10b8b8686bb081410392f886b70d6c15b82ad23310d6e8d4823323210d568ce823323690d460eb80990633029402ac5bf096601541fe42dd842e2f5a0fec22f172507e610b8bd8829f44b489a82af226d024e89582c52251002e0ec81d7014a024c2e081fd082e5434ab0800b029e07e410b802f0e4e4cd45318a6b14ca296c132cea5061d053e005821703ae02940ec80930b825584a8685c103fa0fe41bf839f04ca1c9c0a742658b82064c2e6414f94c229ac53285a511a1049e61984ed1869002e0ec81d7014a024c2e081fd082e50fc034814f06a2040c05395612606543444c83c1076a0d54140829704ca0ca400583191876297416e8c0e8017558436b8727266a174c1d386f10dea002c61b835b024e30f45428aab0e2207b436190a086b704cc61e8a8515561c44361903c80170d6c805901120023ffc005900e86b707b483d907902520a521aac35103ae0294a1f81d901261704ab093032a1a07f420b83b5077e4b2418c8727266a0e7c1aa833b20763fecacf853a86ab3a541fe431983fa105c948831920fe07b480a435183b2075c05280930b8207f420b8e23287d053e052950d2965024e2e081fd077e50fc049825d0966053a132c3c1076a0992052c0a50736115c10d40a5814a0e7c10d834f04960b32052c0a5002618242d3839d0c4a03fc2ec8f3f06250d3e20c87a6862f)) (q (ReplayFast.packedGroup 6 0x44409280130d66000c0b781110322049400986b305ea386c0cd818702e60de41a1825926aa03341184187869e0b4431086fc824b09cc3d3840d0d8a049435941118322570c0cd818726aa156ca9187370e7215dc0fb809302220fbc92d41f78336548c2c285770ab61ce439b851724a207dc0b48721047a10d42a280e7289e14ba0fbc01326563cec18882b4830f06440cd837906e61cdc39c81872a4615dc2c2811103ee17f411e8f3b0e4a0d6491a83ba847b570c0b741f78322066c1b983790e6e1ce40c395230aee04440dd82f520ae162442f41bb9e760d6437e40938e6e17c403b83bd26563cec0494111802649540888272830f066c0c34191aa3a06441cc8d0d0d6506469cd819b06d905f60be933c82ab061405f410d8be2021cac9802e810f018427583e910c6225c8f586830dae16942f880870322103c0868a4b0a82554c101872f154606842df839b04ee066c63581e3007e4a1a086c5f1286605e42ec95c303422a8c1a686b1158d021e4988a4b2b862a8c39984050ef101860188a490b7a055456281bb1542537445491ef240e53dc3878ac100c22a540868aa90062292410181a1073a05a404385488377018454a810d23462aa20aac10d05fe2aa2086c419006207da030c031149201841038aa880c301840d0803104062922030c5f100c24cfc56040618be2018455095a9158a0f8c1cd94f9112e47ac206851f060600c4524819b18d6078c2a0803f0e5e13e2030c03114920bfc92e8ac4806300c4ae18aa08063043454a806103420e0c1788031155205542f883cb1e662b12086c031155217c48d18aa100c206841e58ac5286605e41a686b11581018601885d9155100c60308a950be217040f395c315420e040868ac504260684add95bd032a497c0dd83b507820f1471190fb00622034560410dab862a840308a95021a2a2492f84e480c317c42e0821303425434550806124be4cd411e8a8880c3018456241bba4be097c155410d8be210ec1c7802f2a3e29da05bc0b714e606ec0868a2705b629ec2f882071482543492f8a7914e229b421d8dd9005e22a43c091ef061e2a0211ec43b005d043605b810c837717c40dd951d14f506ee05b8a7303762a0496a94f9112e47ac1038a412b8629c4a6f8a78837734342f840b7816e2a0415d83ef2b4617c205bc2db14f602dc520830d14e2102c2de859f064a225c8f5877b0e5e06ec11e82030336289a0ddca7b016e29041868a71081616f42cf8325112e47ac3bd872f0576080c513819b073609dc0dd4325a482468c537430d8bc2554a05bc5f12b861764a198a71016e289a15dc5f10b7e0f0c1e283f9081e10442068a6d148229c42de8733061a1e143bd8a81115247bca7b8a7b0b52145c2c984b1057629e2186c5d30be10bfe38c85f08517296c52c8f4314d503a614581f101d2081c1a442fb8cbe030438642b5a302459c15a916e85ef08cc154912c85db1c445c742e7840e2e3a16ec613268a2362043c2dd05b60b9c10f804d08c218748d1808685cf0ce443b825485bb0e9c16dd33f0be10b5643386d285a71c445294113a01a044c825424393be090c60c42ab957e2b143468a888543233c8cd405980b2504419a428f8dee072c2fe427b85b60b9c01a426594be1662039c20300e5094e16f8b8e8047008c8aa417782ee3222110c221187908c611882ad05823f9a118cfed05b2464a0f7c1ef040e16845c7422b8ed64772110c68b17fd07062df93cb0b661fa20d7c5530449035624d84c301a903e607c81c1035e3f0207cc0f920e107f62fc87f483d336e435b417d82fa16ac0c681a12346570c0e7c4cf05ca31ba0e1c64712a106d67ca80850281005609a80148327070c0e281af216d06360be819b07320da40f140bf81b20b5405f900d20261d3c8084185851e07e20bec17d03360e640c281879122078a0c2c17d033622da0afc5770af2057a0bec17d03263a420bec5c712e505be2e3816f0cd603248c091470f2e020411582e082df0e5c1cc92e682bf4c242aa414f82de086a0a4c0130db22634a7b87730cfe1c7c360818d04610516000815a804b1594012412f8406165a093c6a10f0e0a8208dd029055e40b2049c14f01260ad400d913281d705c40af40e3986e1c4461e40d1830e094a065c0cb20b6417c15a90628197032c82c801b20c1032e15782c520b90286052803d1b81021e336822481070814190407f9c36089203bc01f0285019e10281fc80cb081416e401f803e1704ab085d9042e049a02dd329203d015e81290310e9e40d2018c5a90a2e548c08d8592803f497c00f80010f3500b60758356803f497c08585d905a5002686c80651f8a0b3c00f80651f8a43640e68008803f01947e290d900ae016402d90a7219a435c00f90d326ea436c3a18066803f01947e2805b21ae015c85390d90e8e019a004c0651f8a436401690db0012438c3a3873f21a6438400f80770062435424e844b21ae0dbc42187b306ed00c603b84bd005a436c86c800921c61cfc870861b00ca3f1421f803100fe042c04187ad109e0c5436b822280ff007c2f88065025e3f1203bc01f00ca3f140d0837d005a436c0328fc50196435c24e90d500ee429c018801f21b20024871873f21c21d1c869810b0026020c3d78859062e0e4428f951120e9007e01690db0012007c86b849d21aa) (q (ReplayFast.packedGroup 6 0x18bc00880c302ce0324a0286250192000406185f1003a03fc016805d000d00b6061816c8003032406680010c16030c0b3802d04c2030c0b3862501fe4abc30440cd81f60322060c941027d01f61f5833a805719d416440118dae004407980c9018200ac03e8203019a1d6c0d09553000222a40ad91ef29ee1d42066c02b019203340a2805d0751033603e82030dae004407980cd0e6a0c3434440cd802201f420580c900560fac36b80f30b4e0fa406185f102ce0004ace9581073a48840df84d3077e0f7c06680df0b7a0384a7b889711421f443d181f502f2076c0a886b7017213440e88e87281625442ad40e18c621c7439882290b7501f6008802b01821b5c079805d0e1a01f402e920705da1c3c07e83a880fb01740088707024a225a015c6d7002203cc1f480c900ba00ac383807d0dd900ae02e86d7002203cc06480e101ca00ac000866f1e861ae2015c05d018617c40d082e90055039602e86d7002203cc06480e101da054407b80e51e861a22072c6d7002203cc076815101ee485c44b91eb02ba030406185f102ce554c3ad873101ca09042eb802c81ef1b5c00880f30182030c0b386ab0ec6554c45491ef240e1c3c1ec87a081db09d420586d701e6169c06185f101da1d8caa988a90f8e47bc35b898d050a0a0c11f800881db169c1f48713242e227445088a310161e8c35b80ed05662082076c3b129b1039628c81b127ea115438240c1897a0044064805d01ee225c8f580c10002068410181130e0d030607b88a10f46225c8f586d7002203cc2d383e90192017406086b702a203940768707034a1bb2076c01101ee225c8f5955301fd030625e805d05f60304aa9866e81cb004406483eb01ee22843d1889f108a22743cf889723d612f436b80f3025603b40d0839d01ca4882076c05d04061c1c17680ed171d04ae25e86d701e6169c064805d02b60684015820301821a2c38386b729ba0e2c0e285732ac6131c387843f0a9103de25e801101921b5c079805d242e481ca7b87730e1e03dc015819d0c620fac1ce952c824b47ac089d4df0b2103de0648001034201740cb401181ee468c00840fb8736030c07d85f08023189402e80c302ce03dc2f8801d0226163c008921682271894061816701ee17c400e802d02260e6c07d41138186059c0978dd91152080c8f792170cf903ee095800281ef044c09881250c6603ec0a180c302ce30f42d3805d0dc217c40a780b9027e037c07b8149112e22843e887a305c61adc0bc82188287030c0a185f0829f030c2f881410287026400140fb824a168c098863300ba1b8407d814f051104c60a1813100ba13120a1c131018617c40a182e900ba00740aa816b0e1a1bb40088ee282d7030c2f882e904fd055606185f105d206840b3805d0311050e0898131824a4ff410d412b83360a92008d22b0021049620c80c8823f02640cc81178a7e259a064c2cd00bb030c2f889df0c1a570c20481170f7e037c20895bb0192047c06185f103e20d7c2d383e901fe16d431282b30c160d8431782610d860e0c1d9805d05621f1413e86b68193047c08b80010191047e06185f12b8607c41af811713be183407f84010b6a1b0c1798779115247bc4c6867f240e1c3c45588131cd60dfc1f48e570c5e36f430283eb080e1efc0bc819f06a60974177816b023e0cec06185f1022e39ac20889df03ce0874092813d028222242f28ffa824b030c2f889df159e257c33c828e822f030c2f895c303e20d7c4ef860d01fe169c2af86250226030c12585f082271244317411180860eb2064d5c308220e8c91140c382861b8c2ec834a817f073434740bd8c462362040c51d0fd1012e0cd80030f02012cac983790e721cdca8686c7054a020409586f68127564c0c2408186c602fa025c19b06f21ce41e480230006564ca8684d30102012c37783f90d6a1cbc36a85e524ae0414829811d0ef203a440188a8810316fc28b85a90cee1b52025c0230006564c02584d303360de439c872f06e6543436a88d50d8e0552025c0230006066c040804b03c10206522819b0006089ca9d86a509fe091202dc74900b5008e011808101261e2c0cd81e307fa37fc9dd409387361e2a040c7890047174c9288081020e008a046c1bd04f600ba009c44504b605da001c0030ba6570c16692510007066c001801303c60e6c0af933d022e1e9a03cc2cf056e08cc7ee4077a2d60a448ac40138336000c2ad80930026029403b808d003a52449dd4077814a0004ae185f12432030c03c8077022652e405e80088027024cae1878d0026496a049c19b00a9000e0cd8003014a2242001c19b26aa024c1bc839b041a1f34ae183fd03ba000c0e386470191000e001878d0f2239ec35140938a9a07f439c92710336024c064c33d03c60e6c098409383364cf499f81dd031a4ae2005c2cf04663f92001c0030b7e1c9c00185bf00161acc2d685cc801705f4001c0030016004c0cd878d05d600741cd93bb03c6098c12c400b80f2002cae1819b24b60e6ca4d93bb07de0d0c9aa809280f3570c8d1925a8017000c35981812b821dac3d387830bfa20a436581ca80070644ae180030736496c001839b00160e640c880130602098c06486fb0376217c29780d7282e179c17e841326aa01e2064c0c92372451c7fb848705c20b1c13391ad0ace49c2001c1912b86) (ReplayFast.packedGroup 6 0x27e0f981be80ef04ac03f8165052201dc87790ed02da21dc3a490f080ef04ac03f8165087e029404f916900ee05b443b874922d9027e148812b00fe059402181e7034e000c00b8dc9013e06640ac906100da43040f99111037f0d145c241a783ce06fc148812b00fe0594052816d03c221dc0e983392356069c84741e78e9e06fe095807f02ca0a448d2816d10ee1d2c8d441a7861614b20b2c04300de127c04f40d98dd61ba48d840138536004a069c0d301b202bc0dd40cd8ab61914095844681130aa415b8233231d005e0078017013d014602882af0036423a028d08b058a4222023c12b0012060a013c52b03f1002607b815d01ca1654095823102da0594250849d08de06fc1818045003e1bcc0ff83e7004e377c0ee825500524f2c0ca837f00a2011c10e8963034e0a8c08586d7035a033400481fd03ce08f430b82390fc24d2c41a808906123fc42958fba847b3f248688f1f21f9079e0f384bf08f507f611e81e709b207f423d90cf1f8e43ac3458990847b3f8c8868f1f23410026004823d225e079c1b881fc847b185c11c87df0fc2213c9a583150112242210ec1af256901461f3814100a24ee47d6810106520b2c964820109c107fe07b86f304621984095816d02ca1284323801f022e09c4073821d02c207740ca855305f20ca40ff421d82ca191c1188661003e03dc379827101ce128408b812b02da491c0f281e30aa60be419881ff83fe0872118c1650c8e19a40b2812b046202940378edb00fe56aa118c66b0c36187400581b1008a063412880cc82cb0114095818d0aae06540b28291047a0444024821c82cb04ac0c68555046219b4022812b031a15540ae80e505a219140b282310e761c2433484a7014a0ce419b83f11ff50596118812b02ca06342ab855503a6191411e84a727c108f630e81908463066c114c18d03a1086e33b8270841b13dc01a41c98392018401a84f71aa507260e48209805e13ac55541c98a0613b46af409982560262076c4db0392039407641fb86aa0aa416b919883ef0a2c51f41d98d661fbc005c00b1fea0b648cc4119917a3b7a04cc1250231007e07b815d01ca0384106815d008a02640fb80e101ee063409581c7007e01fc0ec81d3034a155ca05865100de086c04992030a0207ec12780210e763664277959f04ea007c0308209044208a4260932920421d2480f4229844e440c8ae9161216a018c30342278e9a1d2c8ca422180ae13048ce91990e9e458a104c94b04124ca42609130803f007c10492d284370634095809903a6155c0d2865103b2057407080e502921abca1180230cda46bc39d40938256071c03f815d01c206bc09581c700fe05740708061034a1cbc0728045070a13ac01780930f76291c44b85b91e1d08660d7802f071201820d7c28709da0192010c1d303b204ac03f803f0a0207ec01090fb02e902660ae80e101ca03dc106809901ee011410c80a51bc631ac0ae80e1025601fc072940b09b603f489e8133147e0614399828c8133086405281df02ba038402280bd01ca03dc10681af094a0262019c4c10065026604c81f50e9a0d6a10cc15d008a07740f281950336086446284c90222086c1ce821d9f5a4ad210dc15d01c2039407b821d04361aba10ec0fd073d086e3118045118a0e9c0b783ed10d5086607b815d01c203940e3820d8dea21c416141f7809a13220b0c399031a0754095855708de0f9c193816102ca0c8c1ce81d9034a207c0b6837f0e7619b40c881c70586045c0fb420186ba0b4c0fc41ff81b202b48f341f782ba03942ca857f008a04ac0fb83f9092603647d68a65256a2974535820114ae23420fbd5bb12764ad405880ad09ad038e16f81f8819b038c0fe871105cd026604c81f6819304ac03f4099856e033203fc099019207fc07980e5025e02944a8865100fd07fe9e680c883fb081c5ca41e7844230ca0dad1b10466466a0a7c2f7226d0326064816d014a026409780f3036a03940fa81f7029e079a0fbd169055a456a0f3c1b503ce44cc156912a83cf07d420d81e683eb07d48c682bd232907d615682d72349079e34e80e306b5032604c82b70191012e3db902a8003012c0004093812600020e0c1c1000107861a8800083b7564c00041d18fd200020e6d4710001049e0938000837b1b1c000413b8276000202ac055000106eea36800081bb037400041b1aa86000202fc05f000106a61e58000834b0ff4000419d8e3200020cbd447000106461348000831b12cc0004189883a00020c3c6b10001060e22680008303060c000417d87ee00020bcc699000105ce99a800082df14cc000416daac200020b5c43d0001059ea03800082bb4cf4000415baa3a00020aad3330001053e9e9800082934d4c0004145a61e00020a1c1ff000104c69838000825f1c9c000412b8b7e0002092c5a90001044e3c0800081ff170400040fd8f0e000207dc785000103de2e9800081e7173400040ed8b960002072c5ad000103862d58000819300040649561014a02643938233000206d489482a90836463c9e980e105ca0b7c6aa40e185be356a064c0012ac2029404c80c90e4e06d4066c23322b1032604c82b6818708544384081800206a4040408d80021b1c0d0405d905e0002022d33f000100b60008045267e4a4a008c4eb14c5001e13d808d00c1000602e83130406)))) (q (q (ReplayFast.packedGroup 6 0x6ec00581a10136004c0e18038801703dc07e8293031a032401d813f008a010c11885f900160764028c2070641012e0ae80f7038e010403780e1000e063a009c189037603dc07e818d035a4f340258013285204f2025c1ad007a0dec0e8404383620114168861b02561c8c381817e8013026c04640078086001c07e80fb10e219ac0048471038d002600380fd0cd6012a003c0090cd6007c00380430146071a025c0430081002600380430dea002402084630002028a003c043000e1bd4089800901920684020806f008a06344a893f926ae04ac2ac81cf0192067cae180ef074a17ec09080ea800f010c061800712a20102021d2770c46483440c80430012012c07d842110d61aba025c81900124c140928155031a08aa004c6f50011010e8e4881904a900260e380452609001e37a866a800b010401d812b031a03cc097825101ca001c07e80090009010604481f4807701e401cc0391fbe0ab47f4403985820b648c6403183b6005c04b800108c604ac0c685570336008609580f3031a12940a2866d0aa9005e0008463025606342ab855503363832003c001025601fc01080170bb20c6402a81d308c619ac0508007023607b40289092802f0c64095807f002e0d9492f95bd1952040a013c065070900860de8084803705b40424005850e07e409c86b301c6082c8cc40018086006c002800105ae04ac07980e50312007c0dd818d008a029403f8021004e05240188061052a12fc95a8097025601fc901933b2b7a3a541c690388063025c32c812b00fe04a40d79203267656f474a838d00b6015a013c12b00fe027c017803509da008e1028bec80431b5c008c06d0a060042000c0050036010c01080270cb2129423680970256029403f8001023a04a40188023071a1d3c82d4031a03a0e3482840018cb204ac07980e50afe15f40c4801f037603dc02280a500fe018401880d522b6457c06986e5005e0524100874322c6459492b86b3279e154c31494e3000231aa018c12b0312007c0dd80a500fe00e4018838d01a600ec3a7919720b61b942878a3f029203a201dc1890376508c10c874f0dae442489587eb20b500e609580f30afa062400f81bb031a0114052807f1bf20b5463580391ffa53ac21c80d2807301843a7825a804f025c0c4801f03760294095807f2b7a0e3401381290063018412d874f01a9009e80e80238e9e409a010c005031a0294095807f04a2001e1b2814900ce08ba002c1890086007c0dd818d008a0294095807f0042008c8c79195000a0944003814901c5001600f919b004e43a430880a522ba04ac07980e50afa03dc022807f035a025c018855303be42f4113919d0d660564181803922160d1400287db046a08dc13a80d32051001603186d10f82093400282a303e207cc082905c807302940ef8583097237fa018d195014a00c48ae4027a32a02948ae80270aa600c63a3919e804f02948ae81df2942089c8ce4023831a04ac0138041279a008c2aa4027a79a04ac07980e5031a010c02280a50aaa155c16881d323220ce409640218256006c07980e50086063402280a500fe012c04b802109421554426855705a2074c0cd8023067238340a481f90416424429591a880471a9430f804703b64ef2010c0970312007c0dd8045014a04ac03f8021004605240138de32b7a52841c68031097e0a82018c031025240b481a85291899009e0958189003e06ec03f8287025601fc022801f004e074c04940238042129404b812b01e603942bf857d003e03dc02280a500fe008c6f181df0aa600e4112862904f20c7c7fd91f7241500e60828039020e09ba01cc0bb0075008e010812b003e029403f94a10046041c01c403b8266413201cc26f026644dc88f874d2285008e01080970312007c0dd80a5025601fc0c080232972508c10c4023825603cc072857f0afa03dc1f3832d063a09b40454021812e04ac07980e50afe15f400f8045014a01fc01080390bd631ac01181831256034c01d8265065e12e201dc189037605d435992cf228a2a5c11080608073007c0358021094a025c095818903760634052807f035a070401c8553013e024403b8529062e215c9298309070e00ec87c4077831206ec0c681c100ee45c204fc12b0bb2060a048c07722f245f425f93250a4a00d203bc06d097e0a84864838d20ce2e141a2911480db018401a84f7189500e60c681c1003e01ac09580f3014a01fc0d687cd2676074c03680770a5600e203bc165210901b68b89113236e46c41a38666807300e41848833106e21643ce831722e21ab4879406b8c2e183c87c402181ee02940a484a508da025c09580f301ca15f40c4801f0376011403581d3034a008439b80011bfe01b4316815902a61aca036c0e7024604da000c3730002054c05481748043074c0528149025603cc07280451d2a0084049406b814a04ac03f8de3050e009e25f9097004e46c2025c01b0312010c00f81bb031a04ac052807f0006005cad582511f26012c9e681b5000e12fc0a4828680970634095855527c6012a00dc043008a02940358ca900de024403695bd0006006c06680cb218246940f9825280371964065819100ee006c85d809f220d01de85f807703e62e120c8d159003645a20b2d09b20ee0d1c52d820517090566197876c80ef17dc85f4043808a010c03b862b0321) (q (ReplayFast.packedGroup 6 0x342009c6190016002407b813b0316004c207923f0056014a005c1bd0015003e83f81c52275002e4ef800b001e076c083400f8016104409880e5001206840c38015001e0504218802101fa015c7c386c526b604b429890a08043002c09880e5001e050405c80150366165400481a1030e090c62f8c670aca055c38884090f921ada00ac00b0366277c0ed9500801f1efc07884070636001a005c0090342570c00a800b004202fc090941e801703fc00a81830dae531415f95c301ee04c400481a1000e061c0858095026a04841d2800f203e002c26486f522b60a548b8400ba03e4474140800b22e50056ae1813101ca00240d08007030e067c07a80210242005404a8e8104ba03bca7d8143077e3afc0754015827e00540a0402180120e9200fc18d000e057402e815f1c1a008200bc007012a002400b81872525005e0a38007012a00241a093372346075a002c2030009004607e800908490016149812b02da076c0028c3d0b4e000c56f8bd50022227445088530f4601145c7871102ae39cc26086b68023076c002812b187a53dc0978bd8800b04ac109800480130004001816e8003000c000866b008a00040018017037a06742ec80090216134c08b813f003e0e741cd842f28fa383429181a500360664014812d0b3a475c8a5911700b23fe2004c003037a0042000c009008a008c004800108c600c40204023837a00c40424009804600241ce839b033a17640fb80d7038e06f42ec8007022e0c1c09f811108de036c06e81088047071c0de8009073a0674095810b004604bc7d686b307a201241c6811480471c3c0de88c900120e6c1ce81c7033a17640118421083e020c013812b02ce058c29e81d5016a162a011c15b010500260e381bd03c6066c0f28023004e06742ec812b0006087c02682250332153c01a81eb024a05a404c853d04361ff4057905320aa043c1458008806b01343368460804f15f40ae402389a6001a007c0bf1f7a06e40c9906d007e008c007811d0252410c80180690719003e0c681b9032641b40118045037a02fc0d6814b0256155c00785090982400a011c045037a02fc7de809b035a042c047818d025605742ab93cd0afa15fc236849f032606e483690ad216a42e40b886eb052a400c09a89372086538c3ee90a8801f3ef404e81b9216900369db9341271a06aa002c00302da0682001c12b02da008c002804508b2109c94680030cda068c11280fd001a0a7c1cf400d8046000c002804508b219b40028023008a109c94684590bc6116c006800f260a3e543cc808524ee07740ca81a301fa001c080927102f6038c7d88445016d00160118027000a00eca6b802300064f8c0d240058046009c003812b279a03dc0b68004804f071c01380408047008c0c6803503b6134c1b24035a48e2134013c4630001008e0de8045014a00d40d280270bd6008c33681c7102a1182013c035037a076c01b8027050e13b401c403783b606c402280f7006a02940ee8161007a00dc0a0403d80a21fba01cc1a50e5e01140d881db004e16e40c28a471f9e1eea01bc0f7014a00d40ee816102a20694397815d0b2a01140d881db017200dc5c78039187a2ef46dc91fe80732e3c01c83e91bd222843d181ee80732fbc5e391ff0b72257201bc595040e07a461e40358336008c0ca81db006a18fc08f8364806b02940a0819503b60d92011c1db008e0e7a008c011006e008c0d082570046068401a81a9007900de01b820d00c100d601a821100da00dc0178039007b084c0e440358342008e01180ff03061764011c0f7043203ec0118061006a13dc1028bde8047086401b8039004600ba01cc503010e2b2a01bc4eb09da00ba016c21704222bda00dc013027e006c30f80f7279a03f49de818d00b9006e009813f027a033c062803d042a0fb401c80a501ee03f4335801b006e0a641e38043005a04fc9e682288087063430981cd00863bac03e4043814a4f3404083a28037186407e801a80730fb40a484230926186400d4013808600e40828013015604d4084807503b6012a021c039020a004c02780ab00f604d408480750086033c2f1864300aa015c0a6822308c205a404680c7036d015e07e86f880ab033c02b4043819e0fb40218055110e015e0ed80c280ab010c1e08179023219aa021c0cf00860f040bc804b8cd64eb43324043808608541f688870c32076c354404387da09ac443869328e900e600983ed01ba103c03882671e0e00e4a3d8f6a8073099c2078ee728f621fa009c3ed002603741339279052e1af4352401387da041420188c1028202cc058829d0026076c00dc0c30cc9004e093822d02f9002e261828302ed00260868a52800f0024003812b008a006a004c0070282057409280e11f29001e01c80070012071a003c1c70086002c009804b026a03dc0cb80068097418c16b905a800f001c06c80548087015c09580430492037c01c80410c9a0b2c0258013054e002c0ae816d008a03940618e1b0a3607ec677871119e9015e01c860108e2010202ac25b0069012e06f813f00130324004404381be010c025805504660aa415b910b279a441a02ac233059e3f2a025c13f019251a4a2e40438086012c16b805526aa444a02ac0df00864f3409f404b80864d548844043808200e6005866a8027053c16b912a8017012c0c480f70dea) (ReplayFast.packedGroup 4 0x2ac00580130212001c0de93b6800f003c0a080cf008a003c09f81410156002c009810900ea013c40080068027008400780dd002604fc0a080ab000e06f431f80da8027037400e804501ee003c09f80170026002407e808d01f6003c0a0800b002a06f4039893701f100560048014802f00740604015837a0032007c007002a12840c6800f0c8a0172007c009003e023400580150042006c00384a3031203dc07d8ead037601cc04a928502d6003c09a80db126e02b4a7480c72376071484e400f800e0054251801f00424a140b586650c060024046800b0036062407b80fb1d5a06ec039809515de023c085813d00be00640638109001e40dc87e91a1014e09f40194015800e00540058009037a0574022846d0342039400b801f0042468c01181cb04062fb45fd8b8f06662f3a011d1a307d6001c07b80e50afe04ac04a808f00125494076873b0f9a0c140d592651b624c0420f820e804305bc00fc009037a06840058004802f00240de81a100160014004801500161094004804502e2057407281bd0342002c11d86b3003e152c00b90950aa606e4839401f8012068400581cb0d5e037406382b92399005e2a59099212a1d0c8514015800e03dc04a800b037a0574022818d094a02f443c80e505ba074402e83a70396007c00b872f0672))) (q (ReplayFast.packedGroup 2 0x3f420895c3048d00260048003005900260028009000e03fc0b9800b04260022005cc3d030e2ab40ab8711004a570c54e4009800a000c5124007802203da002c009011a002c0028007001200340108107037a017a006c021000e041c00e9237245e03740058009031a04ac0de800d0ab1001e007813f0282) (q (ReplayFast.packedGroup 1 0x3ec00580091595002e0028003000e06f4043802e801306f403084eb005d001e0018005000e06f41048060800f04ac00184190305000e00380030012) (ReplayFast.packedGroup 0 0x60014000808c8007000c0b740058422000c002800701ee)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok37301 : (runProg 6 (evenMask 217) (s37301,get4 s37301 0) p37301).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1.H1 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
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
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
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
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z325 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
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
  have Z355 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z358 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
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
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z535 := (m.lowC 10 0 [11, 8, 14, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z537 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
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
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z572 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z578 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z583 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z584 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z802 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1050 := (m.upC 20 0 [21, 28, 4] (by decide))
  have Z1056 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1088 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1109 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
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
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1171 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1174 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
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
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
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
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1332 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1346 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1363 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1377 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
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
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1429 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1434 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1461 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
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
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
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
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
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
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1982 := (m.upC 38 0 [39, 34, 46] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2155 := (m.upC 41 0 [45, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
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
  have Z2382 := (m.sepC 46 (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2397 := (m.upC 46 0 [44, 38, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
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
  have Z2574 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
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
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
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
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2753 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2792 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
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
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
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
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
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
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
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
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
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
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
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
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3983 := (m.poolC true [7, 14] [32] 0 0 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4004 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4019 := (m.poolC true [7, 38] [32] 0 0 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4023 := (m.poolC true [7, 41] [32] 0 0 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4034 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4043 := (m.poolC true [7, 61] [32] 0 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4055 := (m.poolC true [11, 14] [32] 0 0 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4058 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4066 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4075 := (m.poolC true [11, 26] [32] 0 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4079 := (m.poolC true [11, 31] [32] 0 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4083 := (m.poolC true [11, 35] [32] 0 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4091 := (m.poolC true [11, 38] [32] 0 0 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4095 := (m.poolC true [11, 41] [32] 0 0 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4102 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4107 := (m.poolC true [11, 55] [32] 0 0 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4115 := (m.poolC true [11, 61] [32] 0 0 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4199 := (m.poolC true [14, 22] [32] 0 0 (by decide))
  have Z4203 := (m.poolC true [14, 25] [32] 0 0 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4207 := (m.poolC true [14, 26] [32] 0 0 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4220 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4222 := (m.poolC true [14, 38] [16] 1 0 (by decide))
  have Z4223 := (m.poolC true [14, 38] [32] 0 0 (by decide))
  have Z4224 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4228 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4239 := (m.poolC true [14, 55] [32] 0 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4277 := (m.poolC true [19, 37] [16] 0 0 (by decide))
  have Z4278 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4280 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4282 := (m.poolC true [19, 38] [16] 1 0 (by decide))
  have Z4284 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4293 := (m.poolC true [19, 47] [16] 0 0 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4295 := (m.poolC true [19, 47] [32] 0 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4298 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4330 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4340 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4342 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4375 := (m.poolC true [22, 26] [32] 0 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4379 := (m.poolC true [22, 31] [32] 0 0 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4388 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4390 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4392 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4395 := (m.poolC true [22, 41] [32] 0 0 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4415 := (m.poolC true [22, 61] [32] 0 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4438 := (m.poolC true [25, 38] [16] 1 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4475 := (m.poolC true [26, 35] [32] 0 0 (by decide))
  have Z4483 := (m.poolC true [26, 38] [32] 0 0 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4507 := (m.poolC true [26, 61] [32] 0 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4523 := (m.poolC true [31, 38] [32] 0 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4539 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4553 := (m.poolC true [35, 37] [16] 0 0 (by decide))
  have Z4554 := (m.poolC true [35, 37] [16] 1 0 (by decide))
  have Z4555 := (m.poolC true [35, 37] [32] 0 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4559 := (m.poolC true [35, 38] [32] 0 0 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4563 := (m.poolC true [35, 41] [32] 0 0 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4575 := (m.poolC true [35, 55] [32] 0 0 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4583 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4590 := (m.poolC true [37, 38] [16] 1 0 (by decide))
  have Z4591 := (m.poolC true [37, 38] [32] 0 0 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4607 := (m.poolC true [37, 55] [32] 0 0 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4623 := (m.poolC true [38, 41] [32] 0 0 (by decide))
  have Z4630 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4643 := (m.poolC true [38, 61] [32] 0 0 (by decide))
  have Z4644 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4654 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4659 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4667 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4715 := (m.poolC true [55, 61] [32] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 26, 38] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [60] 0 1 (by decide))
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
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 10] [12] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 43] [12] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 43] [60] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 57] [12] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 58] [12] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 58] [60] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 63] [12] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [12] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6116 := (m.poolC false [6, 17] [60] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 23] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6142 := (m.poolC false [6, 43] [12] 1 0 (by decide))
  have Z6144 := (m.poolC false [6, 43] [60] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6152 := (m.poolC false [6, 53] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 57] [12] 1 0 (by decide))
  have Z6162 := (m.poolC false [6, 58] [12] 1 0 (by decide))
  have Z6170 := (m.poolC false [9, 10] [12] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6180 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6190 := (m.poolC false [9, 27] [12] 1 0 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6206 := (m.poolC false [9, 43] [12] 1 0 (by decide))
  have Z6208 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [9, 53] [12] 1 0 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6220 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6222 := (m.poolC false [9, 57] [12] 1 0 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6230 := (m.poolC false [9, 63] [12] 1 0 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6254 := (m.poolC false [10, 33] [12] 1 0 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6274 := (m.poolC false [10, 53] [12] 1 0 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6282 := (m.poolC false [10, 57] [12] 1 0 (by decide))
  have Z6286 := (m.poolC false [10, 58] [12] 1 0 (by decide))
  have Z6290 := (m.poolC false [10, 63] [12] 1 0 (by decide))
  have Z6292 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 43] [12] 1 0 (by decide))
  have Z6376 := (m.poolC false [17, 43] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 53] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6388 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6390 := (m.poolC false [17, 57] [12] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 58] [12] 1 0 (by decide))
  have Z6396 := (m.poolC false [17, 58] [60] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 63] [12] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 43] [12] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 53] [12] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6438 := (m.poolC false [18, 57] [12] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 58] [12] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 63] [12] 1 0 (by decide))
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
  have Z6476 := (m.poolC false [23, 53] [60] 0 1 (by decide))
  have Z6478 := (m.poolC false [23, 54] [12] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6482 := (m.poolC false [23, 57] [12] 1 0 (by decide))
  have Z6484 := (m.poolC false [23, 57] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 58] [12] 1 0 (by decide))
  have Z6488 := (m.poolC false [23, 58] [60] 0 1 (by decide))
  have Z6490 := (m.poolC false [23, 63] [12] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [27, 34] [12] 1 0 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6506 := (m.poolC false [27, 43] [12] 1 0 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [27, 53] [12] 1 0 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6522 := (m.poolC false [27, 57] [12] 1 0 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6530 := (m.poolC false [27, 63] [12] 1 0 (by decide))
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
  have Z6558 := (m.poolC false [33, 57] [12] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 58] [12] 1 0 (by decide))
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
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 57] [12] 1 0 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 58] [12] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 63] [12] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [43, 53] [12] 1 0 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [43, 54] [12] 1 0 (by decide))
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6650 := (m.poolC false [43, 63] [12] 1 0 (by decide))
  have Z6652 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6662 := (m.poolC false [51, 57] [12] 1 0 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [51, 58] [12] 1 0 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6670 := (m.poolC false [51, 63] [12] 1 0 (by decide))
  have Z6672 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [53, 54] [12] 1 0 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6678 := (m.poolC false [53, 57] [12] 1 0 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [53, 58] [12] 1 0 (by decide))
  have Z6684 := (m.poolC false [53, 58] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [54, 57] [12] 1 0 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [54, 58] [12] 1 0 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6698 := (m.poolC false [54, 63] [12] 1 0 (by decide))
  have Z6700 := (m.poolC false [54, 63] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6706 := (m.poolC false [57, 63] [12] 1 0 (by decide))
  have Z6710 := (m.poolC false [58, 63] [12] 1 0 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 57] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 58] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 58] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 54, 57] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 57, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 58, 63] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 27, 33] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 27, 43] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 27, 57] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 43] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 43, 57] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 51, 57] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 10, 53] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 10, 57] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 51, 58] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [9, 53, 54] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [9, 54, 57] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 57, 58] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [10, 18, 58] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [10, 23, 53] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 23, 58] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [10, 43, 57] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [10, 51, 53] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 58] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 58] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 43, 58] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 51, 58] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 53, 58] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 54, 57] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 54, 58] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 33, 58] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [27, 43, 58] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [27, 51, 58] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [27, 53, 54] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [27, 54, 57] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 57, 58] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [43, 51, 58] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [43, 53, 54] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 53, 58] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [43, 57, 58] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [43, 57, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [43, 58, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [51, 54, 57] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [51, 57, 58] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [51, 58, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [53, 54, 57] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [53, 58, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [54, 58, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [57, 58, 63] [] 0 0 (by decide))
  intro h14 h16 h20 h40 h60 h63 h64 h78 h80 h84 h88 h103 h104 h107 h108 h124 h127
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u40 := posOk (f:=f) (i:=40) ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mpr h40)
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u29 := Z1466
  have u93 := Z1467
  have u43 := (R u107 Z2189 107)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u61 := (R u63 (R u45 (R u29 Z3121 29) 45) 63)
  have u13 := (R u45 (R u29 (R u14 Z628 14) 29) 45)
  have good : Claims4 f s37301 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3546,(R Z6920 u88 88),(R u1 Z3 1)⟩,⟨Z776,(R Z4592 u103 103),Z776,Z776⟩,⟨(R u29 Z1564 29),(R (R Z5317 u20 20) u84 84),(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u113 Z2521 113),Z6078,(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨(R Z162 u20 20),Z3823,(R Z7235 u88 88),(R Z162 u20 20)⟩,⟨Z1109,Z4811,Z1109,Z1109⟩,⟨(R u40 Z1825 40),Z5444,(R u40 Z1825 40),(R u40 Z1825 40)⟩,⟨Z2736,Z6286,Z2736,Z2736⟩⟩,⟨⟨(R Z348 u103 103),Z4078,(R Z7565 u64 64),(R Z348 u103 103)⟩,⟨Z1304,(R (R Z4947 u20 20) u84 84),Z1304,Z1304⟩,⟨(R u40 Z2045 40),Z5603,(R u40 Z2045 40),(R u40 Z2045 40)⟩,⟨(R u113 Z2921 113),(R Z6488 u88 88),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R Z534 u43 43),Z4326,(R Z7722 u64 64),(R Z534 u43 43)⟩,⟨Z1414,(R (R Z5194 u20 20) u84 84),Z1414,Z1414⟩,⟨(R u109 Z2318 109),Z5784,(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨Z3304,Z6664,Z3304,Z3304⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3596,Z6986,(R u65 Z29 65)⟩,⟨(R u49 (R u1 Z840 1) 49),Z4715,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1645,(R (R Z5345 u20 20) u84 84),Z1645,Z1645⟩,⟨(R u113 Z2553 113),Z6120,(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨(R Z191 u84 84),Z3878,Z7287,(R Z191 u84 84)⟩,⟨(R Z1147 u88 88),Z4840,(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨Z1854,Z5476,Z1854,Z1854⟩,⟨Z2776,Z6382,Z2776,Z2776⟩⟩,⟨⟨(R u16 Z364 16),Z4116,(R Z7638 u88 88),(R u16 Z364 16)⟩,⟨Z1344,Z4969,Z1344,Z1344⟩,⟨Z2140,Z5648,Z2140,Z2140⟩,⟨Z2992,Z6528,Z2992,Z2992⟩⟩,⟨⟨(R u107 Z554 107),Z4388,Z7759,(R u107 Z554 107)⟩,⟨(R Z1462 u124 124),Z5215,(R Z1462 u124 124),(R Z1462 u124 124)⟩,⟨(R u45 (R u14 Z2336 14) 45),Z5960,(R u45 (R u14 Z2336 14) 45),(R u45 (R u14 Z2336 14) 45)⟩,⟨Z3335,(R Z6700 u64 64),Z3335,Z3335⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3649,(R Z7036 u64 64),(R u65 Z64 65)⟩,⟨(R Z931 u84 84),Z4769,(R Z931 u84 84),(R Z931 u84 84)⟩,⟨Z1723,(R (R (R Z5374 u20 20) u84 84) u103 103),Z1723,Z1723⟩,⟨(R u49 Z2591 49),Z6162,(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨(R u14 Z267 14),Z3990,Z7364,(R u14 Z267 14)⟩,⟨Z1190,Z4869,Z1190,Z1190⟩,⟨(R u40 Z1937 40),(R Z5524 u103 103),(R u40 Z1937 40),(R u40 Z1937 40)⟩,⟨(R u63 Z2805 63),Z6416,(R u63 Z2805 63),(R u63 Z2805 63)⟩⟩,⟨⟨(R (R (R Z405 u80 80) u88 88) u104 104),(R Z4224 u103 103),(R Z7674 u88 88),(R (R (R Z405 u80 80) u88 88) u104 104)⟩,⟨Z1362,Z4992,Z1362,Z1362⟩,⟨Z2182,Z5688,Z2182,Z2182⟩,⟨(R u60 Z3056 60),Z6564,(R u60 Z3056 60),(R u60 Z3056 60)⟩⟩,⟨⟨(R u16 Z576 16),Z4506,(R (R Z7831 u64 64) u108 108),(R u16 Z576 16)⟩,⟨(R u93 Z1490 93),Z5240,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u109 Z2412 109),(R Z6002 u108 108),(R u109 Z2412 109),(R u109 Z2412 109)⟩,⟨Z3422,Z6774,Z3422,Z3422⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3737,Z7139,(R u1 Z101 1)⟩,⟨(R u29 Z1044 29),(R (R Z4790 u20 20) u84 84),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1763,(R (R Z5401 u20 20) u84 84),Z1763,Z1763⟩,⟨Z2666,Z6216,Z2666,Z2666⟩⟩,⟨⟨Z308,Z4030,(R Z7509 u88 88),Z308⟩,⟨Z1216,Z4927,Z1216,Z1216⟩,⟨(R u40 Z1987 40),Z5555,(R u40 Z1987 40),(R u40 Z1987 40)⟩,⟨Z2847,(R Z6452 u88 88),Z2847,Z2847⟩⟩,⟨⟨Z488,(R (R Z4276 u20 20) u84 84),Z7693,Z488⟩,⟨Z1393,Z5019,Z1393,Z1393⟩,⟨(R u60 Z2254 60),(R Z5730 u103 103),(R u60 Z2254 60),(R u60 Z2254 60)⟩,⟨(R (R Z3179 u61 61) u64 64),(R Z6600 u64 64),(R (R Z3179 u61 61) u64 64),(R (R Z3179 u61 61) u64 64)⟩⟩,⟨⟨(R Z615 u108 108),Z4553,(R Z7851 u64 64),(R Z615 u108 108)⟩,⟨(R u29 (R u14 Z1506 14) 29),Z5278,(R u29 (R u14 Z1506 14) 29),(R u29 (R u14 Z1506 14) 29)⟩,⟨(R u49 Z2505 49),Z6036,(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3495,Z6842,Z3495,Z3495⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3564,(R Z6952 u108 108),(R u1 Z12 1)⟩,⟨(R u16 (R u14 Z781 14) 16),Z4608,(R u16 (R u14 Z781 14) 16),(R u16 (R u14 Z781 14) 16)⟩,⟨(R u63 (R u29 Z1568 29) 63),(R (R Z5323 u20 20) u84 84),(R u63 (R u29 Z1568 29) 63),(R u63 (R u29 Z1568 29) 63)⟩,⟨(R u49 Z2525 49),Z6086,(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨(R Z166 u20 20),Z3854,Z7248,(R Z166 u20 20)⟩,⟨Z1119,Z4817,Z1119,Z1119⟩,⟨(R u40 Z1829 40),Z5455,(R u40 Z1829 40),(R u40 Z1829 40)⟩,⟨Z2753,Z6352,Z2753,Z2753⟩⟩,⟨⟨(R Z352 u103 103),Z4084,(R Z7590 u108 108),(R Z352 u103 103)⟩,⟨Z1315,Z4953,Z1315,Z1315⟩,⟨(R u40 Z2050 40),Z5610,(R u40 Z2050 40),(R u40 Z2050 40)⟩,⟨(R u113 Z2934 113),Z6496,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R Z538 u43 43),(R Z4338 u103 103),Z7727,(R Z538 u43 43)⟩,⟨(R u60 Z1420 60),(R (R Z5198 u20 20) u84 84),(R u60 Z1420 60),(R u60 Z1420 60)⟩,⟨(R u109 Z2322 109),Z5798,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨(R (R Z3311 u124 124) u127 127),(R Z6672 u64 64),(R (R Z3311 u124 124) u127 127),(R (R Z3311 u124 124) u127 127)⟩⟩⟩,⟨⟨⟨Z35,Z3619,Z6995,Z35⟩,⟨(R u113 (R u65 Z872 65) 113),Z4737,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R (R Z1656 u80 80) u88 88),(R (R Z5353 u20 20) u84 84),(R (R Z1656 u80 80) u88 88),(R (R Z1656 u80 80) u88 88)⟩,⟨(R u113 Z2557 113),Z6132,(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨(R u1 Z195 1),Z3882,Z7321,(R u1 Z195 1)⟩,⟨Z1155,Z4850,Z1155,Z1155⟩,⟨(R Z1867 u104 104),(R Z5484 u103 103),(R Z1867 u104 104),(R Z1867 u104 104)⟩,⟨Z2781,Z6390,Z2781,Z2781⟩⟩,⟨⟨(R u40 (R u16 Z368 16) 40),Z4203,(R Z7643 u88 88),(R u40 (R u16 Z368 16) 40)⟩,⟨Z1348,Z4974,Z1348,Z1348⟩,⟨Z2150,Z5656,Z2150,Z2150⟩,⟨(R Z2996 u124 124),Z6536,(R Z2996 u124 124),(R Z2996 u124 124)⟩⟩,⟨⟨(R u107 Z558 107),Z4402,(R Z7779 u108 108),(R u107 Z558 107)⟩,⟨(R u29 Z1469 29),Z5222,(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R u109 Z2356 109),Z5974,(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨Z3351,(R Z6712 u64 64),Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3684,Z7091,(R u65 Z68 65)⟩,⟨Z936,Z4775,Z936,Z936⟩,⟨Z1736,(R (R Z5380 u20 20) u84 84),Z1736,Z1736⟩,⟨(R u113 Z2605 113),Z6182,(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨Z283,Z4004,Z7383,Z283⟩,⟨(R Z1196 u88 88),(R Z4879 u103 103),(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨Z1967,(R Z5534 u103 103),Z1967,Z1967⟩,⟨Z2820,Z6428,Z2820,Z2820⟩⟩,⟨⟨(R u65 Z440 65),Z4236,(R Z7678 u88 88),(R u65 Z440 65)⟩,⟨Z1374,Z4998,Z1374,Z1374⟩,⟨(R Z2186 u108 108),(R Z5709 u103 103),(R Z2186 u108 108),(R Z2186 u108 108)⟩,⟨(R u60 Z3066 60),(R Z6576 u108 108),(R u60 Z3066 60),(R u60 Z3066 60)⟩⟩,⟨⟨Z580,Z4520,Z7835,Z580⟩,⟨(R u93 Z1494 93),Z5249,(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u40 (R u16 Z2453 16) 40),Z6010,(R u40 (R u16 Z2453 16) 40),(R u40 (R u16 Z2453 16) 40)⟩,⟨Z3454,Z6801,Z3454,Z3454⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3763,Z7160,(R u65 Z115 65)⟩,⟨(R u93 Z1076 93),(R (R Z4795 u20 20) u84 84),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1788,Z5420,Z1788,Z1788⟩,⟨(R (R Z2678 u84 84) u124 124),Z6224,(R (R Z2678 u84 84) u124 124),(R (R Z2678 u84 84) u124 124)⟩⟩,⟨⟨Z320,Z4044,Z7525,Z320⟩,⟨(R Z1224 u20 20),Z4932,(R Z1224 u20 20),(R Z1224 u20 20)⟩,⟨(R u40 Z2032 40),(R Z5562 u103 103),(R u40 Z2032 40),(R u40 Z2032 40)⟩,⟨(R u40 Z2856 40),(R Z6460 u88 88),(R u40 Z2856 40),(R u40 Z2856 40)⟩⟩,⟨⟨Z501,(R (R (R Z4282 u20 20) u84 84) u103 103),(R Z7698 u108 108),Z501⟩,⟨Z1400,Z5025,Z1400,Z1400⟩,⟨(R u60 Z2261 60),Z5745,(R u60 Z2261 60),(R u60 Z2261 60)⟩,⟨(R Z3183 u61 61),(R Z6636 u108 108),(R Z3183 u61 61),(R Z3183 u61 61)⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),(R Z4559 u103 103),(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u29 (R u14 Z1510 14) 29),(R Z5285 u103 103),(R u29 (R u14 Z1510 14) 29),(R u29 (R u14 Z1510 14) 29)⟩,⟨(R u113 Z2509 113),Z6050,(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3501,(R Z6849 u108 108),Z3501,Z3501⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3574,(R (R Z6975 u88 88) u108 108),(R u65 Z21 65)⟩,⟨(R u16 (R u14 Z788 14) 16),(R Z4636 u103 103),(R u16 (R u14 Z788 14) 16),(R u16 (R u14 Z788 14) 16)⟩,⟨(R u93 Z1582 93),(R (R Z5330 u20 20) u84 84),(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u49 Z2529 49),Z6094,(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨Z176,Z3861,Z7262,Z176⟩,⟨Z1138,Z4827,Z1138,Z1138⟩,⟨Z1833,Z5460,Z1833,Z1833⟩,⟨Z2763,Z6362,Z2763,Z2763⟩⟩,⟨⟨Z356,Z4094,Z7599,Z356⟩,⟨Z1328,Z4957,Z1328,Z1328⟩,⟨(R u40 Z2055 40),Z5621,(R u40 Z2055 40),(R u40 Z2055 40)⟩,⟨(R u60 Z2958 60),(R Z6508 u108 108),(R u60 Z2958 60),(R u60 Z2958 60)⟩⟩,⟨⟨Z543,Z4352,Z7738,Z543⟩,⟨(R u60 Z1429 60),(R (R Z5203 u20 20) u84 84),(R u60 Z1429 60),(R u60 Z1429 60)⟩,⟨(R u109 Z2326 109),(R Z5818 u103 103),(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨(R (R Z3315 u124 124) u127 127),Z6680,(R (R Z3315 u124 124) u127 127),(R (R Z3315 u124 124) u127 127)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3635,(R Z7019 u108 108),(R u1 Z39 1)⟩,⟨Z900,Z4741,Z900,Z900⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R Z5363 u20 20) u84 84),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u49 Z2576 49),(R Z6144 u108 108),(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨(R u65 Z232 65),Z3886,(R Z7339 u88 88),(R u65 Z232 65)⟩,⟨Z1167,Z4855,Z1167,Z1167⟩,⟨Z1871,Z5510,Z1871,Z1871⟩,⟨Z2785,(R Z6398 u64 64),Z2785,Z2785⟩⟩,⟨⟨(R u40 Z372 40),Z4208,(R Z7649 u88 88),(R u40 Z372 40)⟩,⟨Z1353,Z4981,Z1353,Z1353⟩,⟨Z2156,(R Z5664 u103 103),Z2156,Z2156⟩,⟨(R u63 (R u60 Z3000 60) 63),Z6548,(R u63 (R u60 Z3000 60) 63),(R u63 (R u60 Z3000 60) 63)⟩⟩,⟨⟨Z567,(R Z4438 u103 103),(R Z7818 u108 108),Z567⟩,⟨(R u29 Z1477 29),(R Z5227 u103 103),(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u109 Z2361 109),(R Z5982 u88 88),(R u109 Z2361 109),(R u109 Z2361 109)⟩,⟨Z3357,(R Z6741 u108 108),Z3357,Z3357⟩⟩⟩,⟨⟨⟨Z87,Z3708,Z7118,Z87⟩,⟨(R Z960 u20 20),Z4780,(R Z960 u20 20),(R Z960 u20 20)⟩,⟨Z1753,(R (R Z5386 u20 20) u84 84),Z1753,Z1753⟩,⟨(R u113 Z2615 113),Z6196,(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨Z292,Z4012,Z7496,Z292⟩,⟨Z1200,Z4894,Z1200,Z1200⟩,⟨(R Z1973 u104 104),Z5542,(R Z1973 u104 104),(R Z1973 u104 104)⟩,⟨(R (R Z2837 u103 103) u127 127),Z6436,(R (R Z2837 u103 103) u127 127),(R (R Z2837 u103 103) u127 127)⟩⟩,⟨⟨Z459,Z4248,(R Z7682 u88 88),Z459⟩,⟨Z1382,(R Z5004 u103 103),Z1382,Z1382⟩,⟨(R u107 Z2232 107),Z5715,(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨(R (R u60 Z3073 60) u64 64),Z6584,(R (R u60 Z3073 60) u64 64),(R (R u60 Z3073 60) u64 64)⟩⟩,⟨⟨Z585,Z4527,Z7840,Z585⟩,⟨(R u93 Z1498 93),Z5256,(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R (R Z2485 u80 80) u104 104),Z6018,(R (R Z2485 u80 80) u104 104),(R (R Z2485 u80 80) u104 104)⟩,⟨Z3460,(R (R Z6822 u88 88) u108 108),Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3795,Z7183,(R u65 Z125 65)⟩,⟨(R u93 Z1088 93),Z4801,(R u93 Z1088 93),(R u93 Z1088 93)⟩,⟨(R Z1814 u103 103),Z5426,(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨(R u113 Z2708 113),(R Z6246 u88 88),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z328,(R (R Z4058 u20 20) u84 84),Z7536,Z328⟩,⟨(R u29 Z1255 29),(R (R Z4938 u20 20) u84 84),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R u40 Z2036 40),Z5577,(R u40 Z2036 40),(R u40 Z2036 40)⟩,⟨Z2868,(R Z6472 u88 88),Z2868,Z2868⟩⟩,⟨⟨(R Z508 u78 78),(R (R Z4294 u20 20) u84 84),(R Z7712 u108 108),(R Z508 u78 78)⟩,⟨Z1406,(R Z5032 u103 103),Z1406,Z1406⟩,⟨(R u45 Z2302 45),Z5757,(R u45 Z2302 45),(R u45 Z2302 45)⟩,⟨Z3207,(R Z6648 u108 108),Z3207,Z3207⟩⟩,⟨⟨Z724,Z4572,Z724,Z724⟩,⟨(R u93 Z1531 93),Z5293,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u113 Z2513 113),Z6058,(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3527,(R Z6864 u108 108),Z3527,Z3527⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3591,(R Z6980 u88 88),(R u65 Z25 65)⟩,⟨(R u16 (R u14 Z792 14) 16),Z4659,(R u16 (R u14 Z792 14) 16),(R u16 (R u14 Z792 14) 16)⟩,⟨Z1606,(R (R Z5336 u20 20) u84 84),Z1606,Z1606⟩,⟨(R u113 Z2549 113),Z6102,(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨Z185,Z3874,Z7280,Z185⟩,⟨(R Z1143 u88 88),Z4834,(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨(R u40 Z1837 40),Z5468,(R u40 Z1837 40),(R u40 Z1837 40)⟩,⟨Z2772,(R Z6374 u108 108),Z2772,Z2772⟩⟩,⟨⟨(R u40 Z360 40),Z4104,Z7625,(R u40 Z360 40)⟩,⟨Z1333,Z4962,Z1333,Z1333⟩,⟨(R u109 Z2116 109),Z5633,(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨Z2979,Z6516,Z2979,Z2979⟩⟩,⟨⟨(R u107 Z547 107),Z4378,(R Z7751 u108 108),(R u107 Z547 107)⟩,⟨Z1442,Z5209,Z1442,Z1442⟩,⟨(R u45 Z2332 45),Z5864,(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨Z3320,Z6692,Z3320,Z3320⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3642,Z7028,(R u1 Z44 1)⟩,⟨(R Z907 u20 20),Z4746,(R Z907 u20 20),(R Z907 u20 20)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R Z5368 u20 20) u84 84),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u49 Z2587 49),Z6152,(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨Z247,Z3983,Z7347,Z247⟩,⟨Z1173,Z4863,Z1173,Z1173⟩,⟨(R u109 Z1917 109),Z5517,(R u109 Z1917 109),(R u109 Z1917 109)⟩,⟨(R u63 Z2795 63),Z6408,(R u63 Z2795 63),(R u63 Z2795 63)⟩⟩,⟨⟨(R (R Z401 u80 80) u104 104),Z4219,(R (R Z7668 u88 88) u108 108),(R (R Z401 u80 80) u104 104)⟩,⟨Z1357,Z4986,Z1357,Z1357⟩,⟨Z2161,Z5670,Z2161,Z2161⟩,⟨(R u107 Z3045 107),Z6556,(R u107 Z3045 107),(R u107 Z3045 107)⟩⟩,⟨⟨(R u16 Z572 16),Z4470,(R (R Z7822 u64 64) u108 108),(R u16 Z572 16)⟩,⟨(R u93 Z1486 93),Z5233,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u63 (R u45 Z2396 45) 63),Z5990,(R u63 (R u45 Z2396 45) 63),(R u63 (R u45 Z2396 45) 63)⟩,⟨Z3382,(R Z6757 u108 108),Z3382,Z3382⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3729,Z7128,(R u1 Z91 1)⟩,⟨(R Z985 u84 84),(R (R Z4786 u20 20) u84 84),(R Z985 u84 84),(R Z985 u84 84)⟩,⟨Z1759,(R (R (R Z5393 u20 20) u84 84) u103 103),Z1759,Z1759⟩,⟨Z2628,(R Z6208 u108 108),Z2628,Z2628⟩⟩,⟨⟨(R Z297 u78 78),(R Z4019 u103 103),(R (R Z7505 u88 88) u108 108),(R Z297 u78 78)⟩,⟨Z1209,Z4922,Z1209,Z1209⟩,⟨(R u40 Z1978 40),Z5547,(R u40 Z1978 40),(R u40 Z1978 40)⟩,⟨Z2841,Z6444,Z2841,Z2841⟩⟩,⟨⟨Z475,(R (R Z4262 u20 20) u84 84),Z7688,Z475⟩,⟨Z1388,(R Z5013 u103 103),Z1388,Z1388⟩,⟨(R (R u107 Z2238 107) u108 108),Z5721,(R (R u107 Z2238 107) u108 108),(R (R u107 Z2238 107) u108 108)⟩,⟨(R u109 (R u93 Z3141 93) 109),Z6592,(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩,⟨⟨Z605,Z4539,Z7844,Z605⟩,⟨(R u29 Z1502 29),Z5261,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u49 Z2491 49),(R Z6026 u64 64),(R u49 Z2491 49),(R u49 Z2491 49)⟩,⟨Z3471,(R Z6827 u88 88),Z3471,Z3471⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3813,(R Z7228 u88 88),(R u65 Z129 65)⟩,⟨Z1098,(R Z4805 u103 103),Z1098,Z1098⟩,⟨Z1821,Z5436,Z1821,Z1821⟩,⟨(R u113 Z2720 113),Z6270,(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨Z334,Z4068,Z7552,Z334⟩,⟨(R u93 Z1287 93),(R (R Z4942 u20 20) u84 84),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R u40 Z2041 40),Z5594,(R u40 Z2041 40),(R u40 Z2041 40)⟩,⟨(R (R Z2890 u88 88) u104 104),(R Z6480 u88 88),(R (R Z2890 u88 88) u104 104),(R (R Z2890 u88 88) u104 104)⟩⟩,⟨⟨Z512,(R (R Z4300 u20 20) u84 84),Z7718,Z512⟩,⟨Z1410,Z5047,Z1410,Z1410⟩,⟨(R u109 Z2314 109),Z5770,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨(R (R u63 (R Z3233 u61 61) 63) u64 64),Z6656,(R (R u63 (R Z3233 u61 61) 63) u64 64),(R (R u63 (R Z3233 u61 61) 63) u64 64)⟩⟩,⟨⟨(R Z771 u80 80),Z4583,(R Z771 u80 80),(R Z771 u80 80)⟩,⟨Z1553,Z5305,Z1553,Z1553⟩,⟨(R u113 Z2517 113),Z6066,(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3538,Z6875,Z3538,Z3538⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3547,Z6921,(R u1 Z8 1)⟩,⟨(R u16 (R u14 Z778 14) 16),Z4595,(R u16 (R u14 Z778 14) 16),(R u16 (R u14 Z778 14) 16)⟩,⟨(R u29 Z1565 29),(R (R Z5318 u20 20) u84 84),(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨Z2522,Z6080,Z2522,Z2522⟩⟩,⟨⟨Z163,Z3824,(R Z7241 u108 108),Z163⟩,⟨Z1111,Z4813,Z1111,Z1111⟩,⟨Z1826,Z5445,Z1826,Z1826⟩,⟨Z2748,(R Z6290 u64 64),Z2748,Z2748⟩⟩,⟨⟨(R Z349 u103 103),Z4079,Z7578,(R Z349 u103 103)⟩,⟨Z1307,(R (R Z4948 u20 20) u84 84),Z1307,Z1307⟩,⟨(R u40 Z2046 40),Z5604,(R u40 Z2046 40),(R u40 Z2046 40)⟩,⟨(R u113 Z2927 113),(R (R Z6490 u64 64) u88 88),(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨(R Z535 u43 43),Z4330,Z7723,(R Z535 u43 43)⟩,⟨Z1416,(R (R Z5195 u20 20) u84 84),Z1416,Z1416⟩,⟨(R u109 Z2319 109),(R Z5791 u103 103),(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3305,Z6666,Z3305,Z3305⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3613,Z6987,(R u65 Z30 65)⟩,⟨(R u49 (R u1 Z846 1) 49),Z4734,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R (R Z1653 u80 80) u88 88),(R (R Z5347 u20 20) u84 84),(R (R Z1653 u80 80) u88 88),(R (R Z1653 u80 80) u88 88)⟩,⟨(R u113 Z2554 113),(R Z6122 u88 88),(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨(R Z192 u84 84),Z3879,Z7290,(R Z192 u84 84)⟩,⟨Z1148,(R Z4841 u103 103),Z1148,Z1148⟩,⟨Z1860,Z5477,Z1860,Z1860⟩,⟨Z2777,Z6384,Z2777,Z2777⟩⟩,⟨⟨Z365,(R (R Z4190 u20 20) u84 84),(R Z7639 u88 88),Z365⟩,⟨Z1345,Z4970,Z1345,Z1345⟩,⟨Z2145,Z5653,Z2145,Z2145⟩,⟨(R Z2993 u124 124),(R Z6530 u64 64),(R Z2993 u124 124),(R Z2993 u124 124)⟩⟩,⟨⟨Z555,(R Z4390 u103 103),Z7761,Z555⟩,⟨(R (R Z1463 u84 84) u124 124),Z5217,(R (R Z1463 u84 84) u124 124),(R (R Z1463 u84 84) u124 124)⟩,⟨(R u45 Z2337 45),Z5962,(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨Z3337,Z6704,Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3651,Z7057,(R u65 Z65 65)⟩,⟨(R Z932 u84 84),Z4770,(R Z932 u84 84),(R Z932 u84 84)⟩,⟨Z1733,(R (R Z5375 u20 20) u84 84),Z1733,Z1733⟩,⟨(R u113 Z2602 113),Z6170,(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨Z270,Z3994,(R Z7377 u108 108),Z270⟩,⟨Z1192,Z4872,Z1192,Z1192⟩,⟨(R u40 Z1940 40),Z5527,(R u40 Z1940 40),(R u40 Z1940 40)⟩,⟨(R u63 Z2807 63),(R Z6422 u108 108),(R u63 Z2807 63),(R u63 Z2807 63)⟩⟩,⟨⟨Z406,Z4227,(R Z7675 u88 88),Z406⟩,⟨Z1363,Z4993,Z1363,Z1363⟩,⟨(R Z2183 u108 108),Z5698,(R Z2183 u108 108),(R Z2183 u108 108)⟩,⟨(R u60 Z3060 60),(R Z6566 u64 64),(R u60 Z3060 60),(R u60 Z3060 60)⟩⟩,⟨⟨(R u16 Z577 16),Z4507,(R (R Z7832 u64 64) u108 108),(R u16 Z577 16)⟩,⟨(R u93 Z1491 93),Z5242,(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u109 (R u107 Z2421 107) 109),(R Z6004 u108 108),(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩,⟨Z3427,Z6775,Z3427,Z3427⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3739,(R Z7152 u108 108),(R u1 Z102 1)⟩,⟨(R u29 Z1050 29),(R (R (R Z4791 u20 20) u84 84) u103 103),(R u29 Z1050 29),(R u29 Z1050 29)⟩,⟨Z1765,(R (R Z5408 u20 20) u84 84),Z1765,Z1765⟩,⟨(R Z2675 u124 124),Z6218,(R Z2675 u124 124),(R Z2675 u124 124)⟩⟩,⟨⟨Z309,Z4034,(R Z7510 u88 88),Z309⟩,⟨Z1217,Z4928,Z1217,Z1217⟩,⟨Z1996,Z5557,Z1996,Z1996⟩,⟨(R u40 Z2850 40),(R Z6454 u88 88),(R u40 Z2850 40),(R u40 Z2850 40)⟩⟩,⟨⟨Z489,(R (R Z4277 u20 20) u84 84),Z7694,Z489⟩,⟨Z1394,(R Z5021 u103 103),Z1394,Z1394⟩,⟨(R u60 Z2256 60),Z5733,(R u60 Z2256 60),(R u60 Z2256 60)⟩,⟨(R (R Z3180 u61 61) u64 64),(R Z6630 u108 108),(R (R Z3180 u61 61) u64 64),(R (R Z3180 u61 61) u64 64)⟩⟩,⟨⟨(R (R Z616 u80 80) u108 108),Z4554,(R Z7852 u64 64),(R (R Z616 u80 80) u108 108)⟩,⟨(R u29 Z1507 29),Z5280,(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u113 Z2506 113),Z6038,(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3496,Z6843,Z3496,Z3496⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3566,(R Z6959 u88 88),(R u1 Z18 1)⟩,⟨(R u16 Z785 16),Z4615,(R u16 Z785 16),(R u16 Z785 16)⟩,⟨(R u63 (R u29 Z1569 29) 63),(R (R Z5325 u20 20) u84 84),(R u63 (R u29 Z1569 29) 63),(R u63 (R u29 Z1569 29) 63)⟩,⟨(R u49 Z2526 49),Z6088,(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨(R Z167 u20 20),Z3858,Z7251,(R Z167 u20 20)⟩,⟨Z1127,(R Z4818 u103 103),Z1127,Z1127⟩,⟨(R u40 Z1830 40),(R Z5456 u103 103),(R u40 Z1830 40),(R u40 Z1830 40)⟩,⟨Z2754,(R Z6354 u88 88),Z2754,Z2754⟩⟩,⟨⟨Z353,Z4088,Z7591,Z353⟩,⟨Z1321,Z4954,Z1321,Z1321⟩,⟨(R u40 Z2051 40),Z5612,(R u40 Z2051 40),(R u40 Z2051 40)⟩,⟨(R u113 Z2939 113),Z6498,(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨Z539,(R Z4340 u103 103),Z7730,Z539⟩,⟨(R u60 Z1423 60),(R (R Z5199 u20 20) u84 84),(R u60 Z1423 60),(R u60 Z1423 60)⟩,⟨(R u109 Z2323 109),Z5807,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨(R (R Z3312 u124 124) u127 127),Z6674,(R (R Z3312 u124 124) u127 127),(R (R Z3312 u124 124) u127 127)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3620,Z7003,(R u1 Z36 1)⟩,⟨(R u113 (R u65 Z875 65) 113),Z4738,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R (R Z1657 u80 80) u88 88),(R (R Z5354 u20 20) u84 84),(R (R Z1657 u80 80) u88 88),(R (R Z1657 u80 80) u88 88)⟩,⟨(R u113 Z2558 113),Z6134,(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨(R u65 Z221 65),Z3883,Z7330,(R u65 Z221 65)⟩,⟨Z1158,(R Z4851 u103 103),Z1158,Z1158⟩,⟨(R Z1868 u108 108),Z5489,(R Z1868 u108 108),(R Z1868 u108 108)⟩,⟨Z2782,Z6392,Z2782,Z2782⟩⟩,⟨⟨(R u40 Z369 40),Z4204,(R (R Z7645 u88 88) u108 108),(R u40 Z369 40)⟩,⟨Z1349,Z4975,Z1349,Z1349⟩,⟨Z2151,Z5658,Z2151,Z2151⟩,⟨Z2997,(R Z6542 u108 108),Z2997,Z2997⟩⟩,⟨⟨Z559,Z4415,Z7784,Z559⟩,⟨(R u29 Z1470 29),Z5223,(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u109 Z2357 109),Z5976,(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨Z3352,Z6713,Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3689,(R Z7107 u88 88),(R u65 Z69 65)⟩,⟨Z953,(R Z4776 u103 103),Z953,Z953⟩,⟨Z1749,(R (R (R Z5382 u20 20) u84 84) u103 103),Z1749,Z1749⟩,⟨(R u113 Z2612 113),(R Z6186 u88 88),(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨Z285,Z4006,Z7390,Z285⟩,⟨(R Z1197 u88 88),(R Z4881 u103 103),(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨Z1969,Z5535,Z1969,Z1969⟩,⟨(R (R Z2834 u103 103) u127 127),Z6430,(R (R Z2834 u103 103) u127 127),(R (R Z2834 u103 103) u127 127)⟩⟩,⟨⟨(R u65 Z446 65),Z4238,(R Z7679 u88 88),(R u65 Z446 65)⟩,⟨Z1375,Z5000,Z1375,Z1375⟩,⟨Z2187,Z5710,Z2187,Z2187⟩,⟨(R u60 Z3067 60),Z6578,(R u60 Z3067 60),(R u60 Z3067 60)⟩⟩,⟨⟨(R u16 Z582 16),(R Z4522 u103 103),(R Z7836 u64 64),(R u16 Z582 16)⟩,⟨(R u93 Z1495 93),(R Z5250 u103 103),(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R (R Z2482 u104 104) u108 108),Z6012,(R (R Z2482 u104 104) u108 108),(R (R Z2482 u104 104) u108 108)⟩,⟨Z3455,Z6808,Z3455,Z3455⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3765,Z7165,(R u65 Z116 65)⟩,⟨(R u93 Z1077 93),(R (R Z4797 u20 20) u84 84),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨(R Z1789 u43 43),Z5421,(R Z1789 u43 43),(R Z1789 u43 43)⟩,⟨(R (R Z2679 u84 84) u124 124),(R Z6230 u64 64),(R (R Z2679 u84 84) u124 124),(R (R Z2679 u84 84) u124 124)⟩⟩,⟨⟨Z321,Z4054,Z7527,Z321⟩,⟨(R Z1226 u20 20),Z4933,(R Z1226 u20 20),(R Z1226 u20 20)⟩,⟨(R u40 Z2033 40),(R Z5564 u103 103),(R u40 Z2033 40),(R u40 Z2033 40)⟩,⟨(R u40 Z2859 40),(R (R Z6466 u88 88) u108 108),(R u40 Z2859 40),(R u40 Z2859 40)⟩⟩,⟨⟨Z505,(R (R (R Z4284 u20 20) u84 84) u103 103),Z7699,Z505⟩,⟨Z1401,Z5027,Z1401,Z1401⟩,⟨(R u60 Z2262 60),Z5748,(R u60 Z2262 60),(R u60 Z2262 60)⟩,⟨Z3195,(R Z6638 u108 108),Z3195,Z3195⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(R Z4560 u103 103),(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u93 Z1527 93),(R Z5287 u103 103),(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u113 Z2510 113),Z6052,(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3503,Z6850,Z3503,Z3503⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3575,(R Z6976 u88 88),(R u65 Z22 65)⟩,⟨(R u16 (R u14 Z789 14) 16),(R Z4643 u103 103),(R u16 (R u14 Z789 14) 16),(R u16 (R u14 Z789 14) 16)⟩,⟨(R u93 Z1590 93),(R (R Z5331 u20 20) u84 84),(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u49 Z2530 49),Z6096,(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨Z178,Z3866,(R Z7272 u108 108),Z178⟩,⟨Z1139,Z4828,Z1139,Z1139⟩,⟨Z1834,Z5462,Z1834,Z1834⟩,⟨Z2764,Z6364,Z2764,Z2764⟩⟩,⟨⟨(R u40 Z357 40),Z4095,(R Z7612 u108 108),(R u40 Z357 40)⟩,⟨Z1329,(R Z4958 u103 103),Z1329,Z1329⟩,⟨(R u40 Z2056 40),(R Z5627 u103 103),(R u40 Z2056 40),(R u40 Z2056 40)⟩,⟨(R u60 Z2959 60),Z6510,(R u60 Z2959 60),(R u60 Z2959 60)⟩⟩,⟨⟨Z544,Z4354,(R Z7740 u64 64),Z544⟩,⟨(R u60 Z1432 60),(R (R Z5204 u20 20) u84 84),(R u60 Z1432 60),(R u60 Z1432 60)⟩,⟨(R u109 Z2328 109),(R Z5828 u103 103),(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z3317,Z6682,Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3637,Z7022,(R u1 Z41 1)⟩,⟨(R Z904 u20 20),Z4742,(R Z904 u20 20),(R Z904 u20 20)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R Z5364 u20 20) u84 84),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u49 Z2577 49),Z6146,(R u49 Z2577 49),(R u49 Z2577 49)⟩⟩,⟨⟨(R u65 Z233 65),Z3974,(R Z7341 u88 88),(R u65 Z233 65)⟩,⟨Z1170,Z4857,Z1170,Z1170⟩,⟨(R u45 Z1873 45),Z5512,(R u45 Z1873 45),(R u45 Z1873 45)⟩,⟨Z2786,(R Z6400 u64 64),Z2786,Z2786⟩⟩,⟨⟨(R u40 (R u16 Z373 16) 40),Z4210,(R (R Z7653 u88 88) u108 108),(R u40 (R u16 Z373 16) 40)⟩,⟨Z1354,Z4982,Z1354,Z1354⟩,⟨Z2157,Z5665,Z2157,Z2157⟩,⟨(R u63 (R u60 Z3006 60) 63),Z6550,(R u63 (R u60 Z3006 60) 63),(R u63 (R u60 Z3006 60) 63)⟩⟩,⟨⟨Z568,Z4442,(R Z7819 u108 108),Z568⟩,⟨(R (R u29 (R Z1483 u13 13) 29) u61 61),Z5228,(R (R u29 (R Z1483 u13 13) 29) u61 61),(R (R u29 (R Z1483 u13 13) 29) u61 61)⟩,⟨(R u109 Z2363 109),(R Z5984 u88 88),(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨Z3359,Z6745,Z3359,Z3359⟩⟩⟩,⟨⟨⟨Z88,Z3710,(R Z7121 u108 108),Z88⟩,⟨Z979,Z4782,Z979,Z979⟩,⟨Z1754,(R (R Z5388 u20 20) u84 84),Z1754,Z1754⟩,⟨(R u113 Z2616 113),Z6198,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨(R Z294 u78 78),Z4014,(R Z7501 u88 88),(R Z294 u78 78)⟩,⟨Z1203,Z4896,Z1203,Z1203⟩,⟨(R Z1974 u104 104),(R Z5543 u103 103),(R Z1974 u104 104),(R Z1974 u104 104)⟩,⟨(R (R Z2838 u103 103) u127 127),Z6438,(R (R Z2838 u103 103) u127 127),(R (R Z2838 u103 103) u127 127)⟩⟩,⟨⟨(R u14 Z466 14),(R (R Z4254 u20 20) u84 84),(R Z7683 u88 88),(R u14 Z466 14)⟩,⟨Z1383,Z5005,Z1383,Z1383⟩,⟨(R u107 Z2235 107),(R Z5717 u103 103),(R u107 Z2235 107),(R u107 Z2235 107)⟩,⟨(R (R u60 Z3074 60) u64 64),Z6586,(R (R u60 Z3074 60) u64 64),(R (R u60 Z3074 60) u64 64)⟩⟩,⟨⟨Z593,Z4534,(R Z7841 u64 64),Z593⟩,⟨(R u93 Z1499 93),Z5258,(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R (R (R Z2486 u80 80) u104 104) u108 108),Z6020,(R (R (R Z2486 u80 80) u104 104) u108 108),(R (R (R Z2486 u80 80) u104 104) u108 108)⟩,⟨Z3462,(R Z6823 u88 88),Z3462,Z3462⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3799,Z7185,(R u65 Z126 65)⟩,⟨Z1091,Z4802,Z1091,Z1091⟩,⟨Z1818,Z5427,Z1818,Z1818⟩,⟨(R u113 Z2713 113),Z6254,(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨Z329,(R (R Z4060 u20 20) u84 84),(R Z7546 u108 108),Z329⟩,⟨(R u29 Z1267 29),(R (R Z4939 u20 20) u84 84),(R u29 Z1267 29),(R u29 Z1267 29)⟩,⟨(R u40 Z2038 40),Z5579,(R u40 Z2038 40),(R u40 Z2038 40)⟩,⟨Z2871,(R Z6474 u88 88),Z2871,Z2871⟩⟩,⟨⟨Z509,(R (R Z4295 u20 20) u84 84),(R Z7713 u108 108),Z509⟩,⟨Z1407,(R Z5034 u103 103),Z1407,Z1407⟩,⟨(R u45 Z2303 45),(R Z5763 u103 103),(R u45 Z2303 45),(R u45 Z2303 45)⟩,⟨Z3208,(R (R Z6650 u64 64) u108 108),Z3208,Z3208⟩⟩,⟨⟨(R u16 Z729 16),Z4574,(R u16 Z729 16),(R u16 Z729 16)⟩,⟨(R u93 Z1533 93),Z5294,(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u113 Z2514 113),Z6060,(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨Z3528,(R Z6865 u108 108),Z3528,Z3528⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3593,(R (R Z6981 u64 64) u88 88),(R u65 Z26 65)⟩,⟨(R u16 (R u14 Z793 14) 16),Z4666,(R u16 (R u14 Z793 14) 16),(R u16 (R u14 Z793 14) 16)⟩,⟨(R u16 Z1623 16),(R (R Z5342 u20 20) u84 84),(R u16 Z1623 16),(R u16 Z1623 16)⟩,⟨(R u113 Z2550 113),Z6114,(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨(R Z188 u84 84),Z3875,Z7281,(R Z188 u84 84)⟩,⟨(R Z1144 u88 88),Z4836,(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨Z1838,Z5469,Z1838,Z1838⟩,⟨Z2773,(R Z6376 u108 108),Z2773,Z2773⟩⟩,⟨⟨(R u16 Z361 16),Z4107,(R Z7633 u88 88),(R u16 Z361 16)⟩,⟨Z1335,Z4964,Z1335,Z1335⟩,⟨(R u109 (R u107 Z2121 107) 109),Z5634,(R u109 (R u107 Z2121 107) 109),(R u109 (R u107 Z2121 107) 109)⟩,⟨Z2989,Z6518,Z2989,Z2989⟩⟩,⟨⟨(R u107 Z548 107),Z4379,Z7754,(R u107 Z548 107)⟩,⟨Z1445,Z5211,Z1445,Z1445⟩,⟨(R u45 (R u14 Z2333 14) 45),Z5954,(R u45 (R u14 Z2333 14) 45),(R u45 (R u14 Z2333 14) 45)⟩,⟨Z3323,Z6694,Z3323,Z3323⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3644,Z7029,(R u1 Z45 1)⟩,⟨Z926,Z4747,Z926,Z926⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R Z5369 u20 20) u84 84),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u49 Z2588 49),Z6154,(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨(R u14 Z255 14),Z3984,Z7353,(R u14 Z255 14)⟩,⟨Z1174,Z4864,Z1174,Z1174⟩,⟨(R Z1920 u103 103),Z5521,(R Z1920 u103 103),(R Z1920 u103 103)⟩,⟨(R u63 Z2796 63),Z6410,(R u63 Z2796 63),(R u63 Z2796 63)⟩⟩,⟨⟨(R (R Z402 u88 88) u104 104),Z4220,(R (R Z7669 u88 88) u108 108),(R (R Z402 u88 88) u104 104)⟩,⟨Z1358,Z4987,Z1358,Z1358⟩,⟨Z2162,Z5675,Z2162,Z2162⟩,⟨(R (R Z3047 u124 124) u127 127),Z6558,(R (R Z3047 u124 124) u127 127),(R (R Z3047 u124 124) u127 127)⟩⟩,⟨⟨Z573,Z4475,(R Z7823 u108 108),Z573⟩,⟨(R u93 Z1487 93),Z5235,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u45 Z2397 45),Z5992,(R u45 Z2397 45),(R u45 Z2397 45)⟩,⟨Z3385,Z6759,Z3385,Z3385⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3732,(R Z7130 u108 108),(R u1 Z92 1)⟩,⟨(R Z986 u84 84),(R (R Z4787 u20 20) u84 84),(R Z986 u84 84),(R Z986 u84 84)⟩,⟨Z1760,(R (R (R Z5395 u20 20) u84 84) u103 103),Z1760,Z1760⟩,⟨(R u60 Z2645 60),Z6210,(R u60 Z2645 60),(R u60 Z2645 60)⟩⟩,⟨⟨(R Z298 u78 78),(R Z4020 u103 103),(R Z7506 u88 88),(R Z298 u78 78)⟩,⟨Z1210,Z4923,Z1210,Z1210⟩,⟨(R u40 Z1982 40),Z5549,(R u40 Z1982 40),(R u40 Z1982 40)⟩,⟨(R u40 Z2843 40),(R Z6446 u64 64),(R u40 Z2843 40),(R u40 Z2843 40)⟩⟩,⟨⟨(R u14 Z476 14),(R (R Z4266 u20 20) u84 84),(R Z7690 u108 108),(R u14 Z476 14)⟩,⟨Z1389,Z5014,Z1389,Z1389⟩,⟨(R (R u107 Z2239 107) u108 108),(R Z5725 u103 103),(R (R u107 Z2239 107) u108 108),(R (R u107 Z2239 107) u108 108)⟩,⟨(R u109 (R u93 Z3150 93) 109),Z6594,(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨(R Z612 u80 80),Z4546,(R Z7845 u64 64),(R Z612 u80 80)⟩,⟨(R u29 (R u14 Z1503 14) 29),Z5263,(R u29 (R u14 Z1503 14) 29),(R u29 (R u14 Z1503 14) 29)⟩,⟨(R u49 Z2494 49),(R Z6028 u64 64),(R u49 Z2494 49),(R u49 Z2494 49)⟩,⟨Z3488,(R Z6832 u108 108),Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3816,(R Z7232 u88 88),(R u65 Z130 65)⟩,⟨Z1101,Z4806,Z1101,Z1101⟩,⟨Z1822,Z5438,Z1822,Z1822⟩,⟨(R u113 Z2726 113),Z6274,(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨Z340,Z4070,Z7553,Z340⟩,⟨(R u93 Z1292 93),(R (R Z4943 u20 20) u84 84),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R u40 Z2042 40),Z5598,(R u40 Z2042 40),(R u40 Z2042 40)⟩,⟨(R (R Z2891 u88 88) u104 104),(R Z6482 u88 88),(R (R Z2891 u88 88) u104 104),(R (R Z2891 u88 88) u104 104)⟩⟩,⟨⟨Z518,(R (R Z4306 u20 20) u84 84),Z7719,Z518⟩,⟨Z1411,Z5049,Z1411,Z1411⟩,⟨(R u109 Z2315 109),Z5772,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨(R (R u63 (R Z3234 u61 61) 63) u64 64),Z6658,(R (R u63 (R Z3234 u61 61) 63) u64 64),(R (R u63 (R Z3234 u61 61) 63) u64 64)⟩⟩,⟨⟨(R Z772 u80 80),Z4584,(R Z772 u80 80),(R Z772 u80 80)⟩,⟨(R u29 Z1554 29),Z5308,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u113 Z2518 113),Z6068,(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3540,Z6876,Z3540,Z3540⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3550,(R Z6947 u88 88),(R u1 Z9 1)⟩,⟨(R u16 (R u14 Z779 14) 16),Z4596,(R u16 (R u14 Z779 14) 16),(R u16 (R u14 Z779 14) 16)⟩,⟨(R u63 (R u29 Z1566 29) 63),(R (R (R Z5319 u20 20) u84 84) u103 103),(R u63 (R u29 Z1566 29) 63),(R u63 (R u29 Z1566 29) 63)⟩,⟨(R u49 Z2523 49),Z6082,(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨(R Z164 u20 20),Z3827,Z7242,(R Z164 u20 20)⟩,⟨Z1114,Z4815,Z1114,Z1114⟩,⟨Z1827,Z5449,Z1827,Z1827⟩,⟨Z2749,(R Z6292 u64 64),Z2749,Z2749⟩⟩,⟨⟨(R Z350 u103 103),Z4080,Z7585,(R Z350 u103 103)⟩,⟨Z1309,(R (R Z4950 u20 20) u84 84),Z1309,Z1309⟩,⟨(R u40 Z2047 40),Z5606,(R u40 Z2047 40),(R u40 Z2047 40)⟩,⟨(R u113 Z2928 113),(R (R Z6492 u64 64) u88 88),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R Z536 u43 43),Z4334,Z7724,(R Z536 u43 43)⟩,⟨(R u60 Z1417 60),(R (R Z5196 u20 20) u84 84),(R u60 Z1417 60),(R u60 Z1417 60)⟩,⟨(R u109 Z2320 109),(R Z5792 u103 103),(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3306,Z6668,Z3306,Z3306⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3614,Z6989,(R u65 Z31 65)⟩,⟨(R u49 (R u1 Z850 1) 49),(R (R Z4735 u20 20) u84 84),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R Z1654 u88 88),(R (R Z5350 u20 20) u84 84),(R Z1654 u88 88),(R Z1654 u88 88)⟩,⟨(R u113 Z2555 113),(R Z6124 u88 88),(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨(R Z193 u84 84),Z3880,(R Z7291 u64 64),(R Z193 u84 84)⟩,⟨Z1149,Z4845,Z1149,Z1149⟩,⟨(R (R Z1865 u104 104) u108 108),Z5479,(R (R Z1865 u104 104) u108 108),(R (R Z1865 u104 104) u108 108)⟩,⟨Z2779,Z6386,Z2779,Z2779⟩⟩,⟨⟨(R u40 Z366 40),(R (R Z4192 u20 20) u84 84),(R Z7640 u88 88),(R u40 Z366 40)⟩,⟨Z1346,(R Z4971 u103 103),Z1346,Z1346⟩,⟨Z2146,Z5654,Z2146,Z2146⟩,⟨(R Z2994 u124 124),(R Z6532 u64 64),(R Z2994 u124 124),(R Z2994 u124 124)⟩⟩,⟨⟨(R u107 Z556 107),(R Z4392 u103 103),(R Z7776 u108 108),(R u107 Z556 107)⟩,⟨(R (R Z1464 u84 84) u124 124),Z5218,(R (R Z1464 u84 84) u124 124),(R (R Z1464 u84 84) u124 124)⟩,⟨(R u45 (R u14 Z2338 14) 45),Z5964,(R u45 (R u14 Z2338 14) 45),(R u45 (R u14 Z2338 14) 45)⟩,⟨Z3339,(R Z6706 u64 64),Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3675,Z7082,(R u65 Z66 65)⟩,⟨(R Z933 u84 84),Z4772,(R Z933 u84 84),(R Z933 u84 84)⟩,⟨Z1734,(R (R Z5377 u20 20) u84 84),Z1734,Z1734⟩,⟨(R u113 Z2603 113),Z6178,(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨Z276,Z3996,(R Z7379 u108 108),Z276⟩,⟨Z1193,Z4874,Z1193,Z1193⟩,⟨Z1943,Z5532,Z1943,Z1943⟩,⟨Z2810,(R Z6424 u108 108),Z2810,Z2810⟩⟩,⟨⟨(R u1 Z408 1),Z4228,(R Z7676 u88 88),(R u1 Z408 1)⟩,⟨Z1368,(R Z4994 u103 103),Z1368,Z1368⟩,⟨(R Z2184 u108 108),Z5700,(R Z2184 u108 108),(R Z2184 u108 108)⟩,⟨(R u60 Z3061 60),(R Z6568 u64 64),(R u60 Z3061 60),(R u60 Z3061 60)⟩⟩,⟨⟨(R u16 Z578 16),Z4516,Z7833,(R u16 Z578 16)⟩,⟨(R u93 Z1492 93),Z5243,(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨Z2435,Z6006,Z2435,Z2435⟩,⟨Z3451,(R Z6794 u88 88),Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3741,(R Z7155 u108 108),(R u1 Z103 1)⟩,⟨(R u29 Z1056 29),(R (R Z4792 u20 20) u84 84),(R u29 Z1056 29),(R u29 Z1056 29)⟩,⟨(R Z1786 u43 43),(R (R Z5410 u20 20) u84 84),(R Z1786 u43 43),(R Z1786 u43 43)⟩,⟨(R (R Z2676 u84 84) u124 124),Z6220,(R (R Z2676 u84 84) u124 124),(R (R Z2676 u84 84) u124 124)⟩⟩,⟨⟨Z310,Z4042,(R (R Z7511 u64 64) u88 88),Z310⟩,⟨Z1221,(R Z4929 u103 103),Z1221,Z1221⟩,⟨Z2003,(R Z5559 u103 103),Z2003,Z2003⟩,⟨(R u40 Z2852 40),(R Z6456 u88 88),(R u40 Z2852 40),(R u40 Z2852 40)⟩⟩,⟨⟨Z499,(R (R Z4278 u20 20) u84 84),Z7695,Z499⟩,⟨Z1395,Z5022,Z1395,Z1395⟩,⟨(R u60 Z2258 60),Z5736,(R u60 Z2258 60),(R u60 Z2258 60)⟩,⟨(R (R Z3181 u61 61) u64 64),(R Z6632 u108 108),(R (R Z3181 u61 61) u64 64),(R (R Z3181 u61 61) u64 64)⟩⟩,⟨⟨(R (R Z617 u80 80) u108 108),Z4555,(R (R Z617 u80 80) u108 108),(R (R Z617 u80 80) u108 108)⟩,⟨(R u29 (R u14 Z1508 14) 29),Z5281,(R u29 (R u14 Z1508 14) 29),(R u29 (R u14 Z1508 14) 29)⟩,⟨(R u113 Z2507 113),Z6046,(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3498,Z6845,Z3498,Z3498⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3569,(R Z6971 u88 88),(R u65 Z19 65)⟩,⟨(R u16 Z786 16),(R Z4623 u103 103),(R u16 Z786 16),(R u16 Z786 16)⟩,⟨(R u93 Z1580 93),(R (R Z5328 u20 20) u84 84),(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u49 Z2527 49),Z6090,(R u49 Z2527 49),(R u49 Z2527 49)⟩⟩,⟨⟨Z172,Z3859,Z7252,Z172⟩,⟨Z1128,Z4821,Z1128,Z1128⟩,⟨(R u40 Z1831 40),Z5457,(R u40 Z1831 40),(R u40 Z1831 40)⟩,⟨Z2757,(R Z6356 u88 88),Z2757,Z2757⟩⟩,⟨⟨Z354,(R Z4091 u103 103),Z7592,Z354⟩,⟨Z1322,Z4955,Z1322,Z1322⟩,⟨(R u40 Z2052 40),Z5613,(R u40 Z2052 40),(R u40 Z2052 40)⟩,⟨Z2942,Z6500,Z2942,Z2942⟩⟩,⟨⟨Z541,Z4342,(R Z7734 u108 108),Z541⟩,⟨Z1425,(R (R (R Z5200 u20 20) u84 84) u103 103),Z1425,Z1425⟩,⟨(R u109 Z2324 109),Z5809,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨(R (R Z3313 u124 124) u127 127),Z6676,(R (R Z3313 u124 124) u127 127),(R (R Z3313 u124 124) u127 127)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3632,(R Z7016 u108 108),(R u1 Z37 1)⟩,⟨(R u113 (R u65 Z876 65) 113),Z4739,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R (R Z1658 u80 80) u88 88),(R (R (R Z5355 u20 20) u84 84) u103 103),(R (R Z1658 u80 80) u88 88),(R (R Z1658 u80 80) u88 88)⟩,⟨Z2574,Z6136,Z2574,Z2574⟩⟩,⟨⟨(R u65 Z226 65),Z3884,(R Z7332 u88 88),(R u65 Z226 65)⟩,⟨Z1160,Z4852,Z1160,Z1160⟩,⟨(R (R Z1869 u104 104) u108 108),Z5499,(R (R Z1869 u104 104) u108 108),(R (R Z1869 u104 104) u108 108)⟩,⟨Z2783,Z6394,Z2783,Z2783⟩⟩,⟨⟨(R u16 Z370 16),Z4206,(R Z7646 u88 88),(R u16 Z370 16)⟩,⟨Z1350,Z4977,Z1350,Z1350⟩,⟨Z2152,Z5659,Z2152,Z2152⟩,⟨(R Z2998 u124 124),(R Z6544 u108 108),(R Z2998 u124 124),(R Z2998 u124 124)⟩⟩,⟨⟨Z565,Z4422,(R Z7786 u64 64),Z565⟩,⟨(R u29 Z1473 29),Z5224,(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u109 Z2358 109),Z5978,(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨Z3353,(R Z6719 u88 88),Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3690,(R Z7112 u88 88),(R u65 Z70 65)⟩,⟨(R Z957 u20 20),Z4777,(R Z957 u20 20),(R Z957 u20 20)⟩,⟨Z1751,(R (R Z5383 u20 20) u84 84),Z1751,Z1751⟩,⟨(R u113 Z2613 113),Z6190,(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨Z286,Z4007,(R Z7489 u88 88),Z286⟩,⟨(R Z1198 u88 88),Z4885,(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨(R Z1971 u104 104),Z5537,(R Z1971 u104 104),(R Z1971 u104 104)⟩,⟨(R Z2835 u127 127),Z6432,(R Z2835 u127 127),(R Z2835 u127 127)⟩⟩,⟨⟨(R u65 Z447 65),Z4239,(R Z7680 u88 88),(R u65 Z447 65)⟩,⟨Z1377,Z5002,Z1377,Z1377⟩,⟨(R u107 Z2229 107),Z5712,(R u107 Z2229 107),(R u107 Z2229 107)⟩,⟨(R u60 Z3068 60),Z6580,(R u60 Z3068 60),(R u60 Z3068 60)⟩⟩,⟨⟨(R u16 Z583 16),(R Z4523 u103 103),Z7837,(R u16 Z583 16)⟩,⟨(R u93 Z1496 93),Z5253,(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R (R (R Z2483 u80 80) u104 104) u108 108),Z6014,(R (R (R Z2483 u80 80) u104 104) u108 108),(R (R (R Z2483 u80 80) u104 104) u108 108)⟩,⟨Z3456,(R Z6819 u88 88),Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3793,Z7177,(R u65 Z117 65)⟩,⟨(R u93 Z1082 93),Z4799,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨(R u107 Z1799 107),Z5422,(R u107 Z1799 107),(R u107 Z1799 107)⟩,⟨(R (R Z2680 u84 84) u124 124),Z6238,(R (R Z2680 u84 84) u124 124),(R (R Z2680 u84 84) u124 124)⟩⟩,⟨⟨Z323,Z4055,(R Z7532 u108 108),Z323⟩,⟨(R Z1227 u20 20),Z4935,(R Z1227 u20 20),(R Z1227 u20 20)⟩,⟨(R u40 Z2034 40),Z5567,(R u40 Z2034 40),(R u40 Z2034 40)⟩,⟨(R Z2862 u64 64),(R (R Z6468 u88 88) u108 108),(R Z2862 u64 64),(R Z2862 u64 64)⟩⟩,⟨⟨(R Z506 u78 78),(R (R Z4288 u20 20) u84 84),Z7702,(R Z506 u78 78)⟩,⟨Z1402,(R Z5029 u103 103),Z1402,Z1402⟩,⟨(R Z2264 u43 43),(R Z5753 u103 103),(R Z2264 u43 43),(R Z2264 u43 43)⟩,⟨Z3197,(R Z6640 u108 108),Z3197,Z3197⟩⟩,⟨⟨(R u16 (R u14 Z682 14) 16),Z4563,(R u16 (R u14 Z682 14) 16),(R u16 (R u14 Z682 14) 16)⟩,⟨(R u93 Z1528 93),(R Z5288 u103 103),(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u113 Z2511 113),(R Z6054 u88 88),(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3505,(R Z6855 u64 64),Z3505,Z3505⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3582,(R Z6978 u88 88),(R u65 Z23 65)⟩,⟨(R u16 (R u14 Z790 14) 16),(R Z4644 u103 103),(R u16 (R u14 Z790 14) 16),(R u16 (R u14 Z790 14) 16)⟩,⟨(R u93 Z1591 93),(R (R (R Z5332 u20 20) u84 84) u103 103),(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u49 Z2531 49),(R Z6098 u64 64),(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨Z180,Z3868,(R Z7275 u108 108),Z180⟩,⟨Z1140,Z4829,Z1140,Z1140⟩,⟨(R u40 Z1835 40),Z5464,(R u40 Z1835 40),(R u40 Z1835 40)⟩,⟨Z2770,Z6366,Z2770,Z2770⟩⟩,⟨⟨(R u16 Z358 16),Z4096,Z7618,(R u16 Z358 16)⟩,⟨Z1330,Z4959,Z1330,Z1330⟩,⟨Z2083,(R Z5628 u103 103),Z2083,Z2083⟩,⟨(R u60 Z2962 60),Z6512,(R u60 Z2962 60),(R u60 Z2962 60)⟩⟩,⟨⟨(R u107 Z545 107),Z4362,(R Z7748 u108 108),(R u107 Z545 107)⟩,⟨(R Z1434 u20 20),(R (R Z5206 u20 20) u84 84),(R Z1434 u20 20),(R Z1434 u20 20)⟩,⟨Z2329,(R Z5830 u103 103),Z2329,Z2329⟩,⟨Z3318,Z6684,Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3639,Z7024,(R u1 Z42 1)⟩,⟨(R Z905 u20 20),(R Z4743 u103 103),(R Z905 u20 20),(R Z905 u20 20)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R (R Z5365 u20 20) u84 84) u103 103),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u49 Z2578 49),Z6148,(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨(R u65 Z239 65),Z3976,Z7343,(R u65 Z239 65)⟩,⟨Z1171,(R Z4860 u103 103),Z1171,Z1171⟩,⟨(R u109 Z1905 109),(R Z5513 u103 103),(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨Z2787,(R Z6402 u88 88),Z2787,Z2787⟩⟩,⟨⟨Z380,Z4211,(R Z7654 u88 88),Z380⟩,⟨Z1355,(R Z4983 u103 103),Z1355,Z1355⟩,⟨Z2158,Z5667,Z2158,Z2158⟩,⟨(R u63 Z3012 63),Z6552,(R u63 Z3012 63),(R u63 Z3012 63)⟩⟩,⟨⟨Z569,Z4450,(R Z7820 u108 108),Z569⟩,⟨(R u93 Z1484 93),Z5230,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨Z2382,Z5986,Z2382,Z2382⟩,⟨Z3373,Z6748,Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3725,Z7122,(R u1 Z89 1)⟩,⟨(R Z983 u84 84),(R (R Z4784 u20 20) u84 84),(R Z983 u84 84),(R Z983 u84 84)⟩,⟨Z1755,(R (R (R Z5390 u20 20) u84 84) u103 103),Z1755,Z1755⟩,⟨(R u113 Z2617 113),Z6200,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨(R Z295 u78 78),Z4016,(R Z7502 u88 88),(R Z295 u78 78)⟩,⟨Z1204,Z4899,Z1204,Z1204⟩,⟨Z1975,Z5544,Z1975,Z1975⟩,⟨(R (R Z2839 u103 103) u127 127),Z6440,(R (R Z2839 u103 103) u127 127),(R (R Z2839 u103 103) u127 127)⟩⟩,⟨⟨(R u14 Z471 14),(R (R Z4256 u20 20) u84 84),(R (R Z7684 u64 64) u88 88),(R u14 Z471 14)⟩,⟨Z1384,Z5007,Z1384,Z1384⟩,⟨(R (R u107 Z2236 107) u108 108),Z5718,(R (R u107 Z2236 107) u108 108),(R (R u107 Z2236 107) u108 108)⟩,⟨(R (R u60 Z3075 60) u64 64),Z6588,(R (R u60 Z3075 60) u64 64),(R (R u60 Z3075 60) u64 64)⟩⟩,⟨⟨Z594,Z4536,(R Z7842 u64 64),Z594⟩,⟨Z1500,Z5259,Z1500,Z1500⟩,⟨(R (R (R Z2487 u80 80) u104 104) u108 108),Z6022,(R (R (R Z2487 u80 80) u104 104) u108 108),(R (R (R Z2487 u80 80) u104 104) u108 108)⟩,⟨Z3465,(R Z6824 u88 88),Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3800,(R Z7203 u88 88),(R u65 Z127 65)⟩,⟨Z1095,Z4803,Z1095,Z1095⟩,⟨(R u40 Z1819 40),Z5434,(R u40 Z1819 40),(R u40 Z1819 40)⟩,⟨(R u113 Z2714 113),Z6258,(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨Z331,Z4062,(R Z7547 u108 108),Z331⟩,⟨(R u93 Z1281 93),(R (R Z4940 u20 20) u84 84),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R u40 Z2039 40),Z5582,(R u40 Z2039 40),(R u40 Z2039 40)⟩,⟨Z2877,(R Z6476 u88 88),Z2877,Z2877⟩⟩,⟨⟨(R Z510 u78 78),(R (R Z4296 u20 20) u84 84),(R Z7715 u108 108),(R Z510 u78 78)⟩,⟨Z1408,Z5037,Z1408,Z1408⟩,⟨(R (R u45 (R Z2312 u13 13) 45) u61 61),(R Z5764 u103 103),(R (R u45 (R Z2312 u13 13) 45) u61 61),(R (R u45 (R Z2312 u13 13) 45) u61 61)⟩,⟨Z3209,(R (R Z6652 u64 64) u108 108),Z3209,Z3209⟩⟩,⟨⟨(R Z750 u13 13),Z4575,(R Z750 u13 13),(R Z750 u13 13)⟩,⟨(R u93 Z1535 93),Z5296,(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u113 Z2515 113),Z6062,(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3531,(R Z6866 u108 108),Z3531,Z3531⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3594,Z6982,(R u65 Z27 65)⟩,⟨(R u16 Z797 16),Z4667,(R u16 Z797 16),(R u16 Z797 16)⟩,⟨(R Z1628 u64 64),(R (R Z5343 u20 20) u84 84),(R Z1628 u64 64),(R Z1628 u64 64)⟩,⟨(R u113 Z2551 113),Z6116,(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨Z189,Z3876,Z7283,Z189⟩,⟨(R Z1145 u88 88),Z4838,(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨Z1847,(R Z5473 u103 103),Z1847,Z1847⟩,⟨Z2774,Z6378,Z2774,Z2774⟩⟩,⟨⟨(R u40 (R u16 Z362 16) 40),Z4114,(R (R Z7636 u88 88) u108 108),(R u40 (R u16 Z362 16) 40)⟩,⟨Z1341,Z4967,Z1341,Z1341⟩,⟨(R u109 (R u107 Z2122 107) 109),Z5643,(R u109 (R u107 Z2122 107) 109),(R u109 (R u107 Z2122 107) 109)⟩,⟨Z2990,Z6520,Z2990,Z2990⟩⟩,⟨⟨Z550,Z4384,Z7756,Z550⟩,⟨Z1451,Z5213,Z1451,Z1451⟩,⟨(R u45 Z2334 45),Z5956,(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨Z3328,Z6696,Z3328,Z3328⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3645,Z7031,(R u65 Z62 65)⟩,⟨Z927,Z4749,Z927,Z927⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R Z5371 u20 20) u84 84),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u49 Z2589 49),Z6156,(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨(R u14 Z261 14),(R (R Z3986 u20 20) u84 84),Z7356,(R u14 Z261 14)⟩,⟨Z1186,Z4866,Z1186,Z1186⟩,⟨Z1924,Z5522,Z1924,Z1924⟩,⟨Z2797,Z6412,Z2797,Z2797⟩⟩,⟨⟨(R (R (R Z403 u80 80) u88 88) u104 104),(R Z4222 u103 103),(R (R Z7671 u88 88) u108 108),(R (R (R Z403 u80 80) u88 88) u104 104)⟩,⟨Z1359,Z4989,Z1359,Z1359⟩,⟨Z2171,Z5676,Z2171,Z2171⟩,⟨(R u60 Z3054 60),Z6560,(R u60 Z3054 60),(R u60 Z3054 60)⟩⟩,⟨⟨Z574,(R Z4483 u103 103),(R Z7825 u108 108),Z574⟩,⟨(R u93 Z1488 93),Z5236,(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u63 (R u45 Z2398 45) 63),Z5994,(R u63 (R u45 Z2398 45) 63),(R u63 (R u45 Z2398 45) 63)⟩,⟨Z3413,Z6768,Z3413,Z3413⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3733,Z7131,(R u1 Z99 1)⟩,⟨Z988,(R (R Z4788 u20 20) u84 84),Z988,Z988⟩,⟨Z1761,(R (R Z5398 u20 20) u84 84),Z1761,Z1761⟩,⟨(R Z2651 u20 20),Z6212,(R Z2651 u20 20),(R Z2651 u20 20)⟩⟩,⟨⟨(R Z299 u78 78),Z4023,(R Z7507 u88 88),(R Z299 u78 78)⟩,⟨Z1211,Z4924,Z1211,Z1211⟩,⟨(R u40 Z1983 40),Z5552,(R u40 Z1983 40),(R u40 Z1983 40)⟩,⟨Z2844,(R Z6448 u64 64),Z2844,Z2844⟩⟩,⟨⟨(R u14 Z478 14),(R (R Z4270 u20 20) u84 84),Z7691,(R u14 Z478 14)⟩,⟨Z1390,Z5016,Z1390,Z1390⟩,⟨(R (R u107 Z2240 107) u108 108),(R Z5727 u103 103),(R (R u107 Z2240 107) u108 108),(R (R u107 Z2240 107) u108 108)⟩,⟨(R u109 (R u93 Z3151 93) 109),Z6596,(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨(R (R Z613 u80 80) u108 108),Z4547,Z7846,(R (R Z613 u80 80) u108 108)⟩,⟨(R u29 Z1504 29),(R Z5269 u103 103),(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u49 Z2497 49),Z6030,(R u49 Z2497 49),(R u49 Z2497 49)⟩,⟨Z3489,Z6839,Z3489,Z3489⟩⟩⟩,⟨⟨⟨Z139,Z3818,(R Z7233 u88 88),Z139⟩,⟨Z1107,Z4808,Z1107,Z1107⟩,⟨(R u40 Z1823 40),Z5441,(R u40 Z1823 40),(R u40 Z1823 40)⟩,⟨Z2731,Z6278,Z2731,Z2731⟩⟩,⟨⟨Z343,Z4074,Z7557,Z343⟩,⟨(R u93 Z1293 93),(R (R (R Z4944 u20 20) u84 84) u103 103),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R u40 Z2043 40),(R Z5600 u103 103),(R u40 Z2043 40),(R u40 Z2043 40)⟩,⟨(R (R Z2892 u88 88) u104 104),(R Z6484 u88 88),(R (R Z2892 u88 88) u104 104),(R (R Z2892 u88 88) u104 104)⟩⟩,⟨⟨Z524,(R (R Z4308 u20 20) u84 84),Z7720,Z524⟩,⟨Z1412,Z5052,Z1412,Z1412⟩,⟨(R u109 Z2316 109),Z5779,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨(R (R u63 (R Z3235 u61 61) 63) u64 64),Z6660,(R (R u63 (R Z3235 u61 61) 63) u64 64),(R (R u63 (R Z3235 u61 61) 63) u64 64)⟩⟩,⟨⟨(R Z773 u80 80),(R Z4590 u103 103),(R Z773 u80 80),(R Z773 u80 80)⟩,⟨(R u29 Z1555 29),(R (R Z5313 u20 20) u84 84),(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u113 Z2519 113),(R Z6074 u108 108),(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3543,(R Z6889 u88 88),Z3543,Z3543⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z3563,Z6948,(R u1 Z11 1)⟩,⟨(R u16 (R u14 Z780 14) 16),Z4607,(R u16 (R u14 Z780 14) 16),(R u16 (R u14 Z780 14) 16)⟩,⟨(R u29 Z1567 29),(R (R Z5322 u20 20) u84 84),(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u49 Z2524 49),Z6084,(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨(R Z165 u20 20),Z3830,Z7245,(R Z165 u20 20)⟩,⟨Z1116,Z4816,Z1116,Z1116⟩,⟨Z1828,Z5454,Z1828,Z1828⟩,⟨Z2750,Z6350,Z2750,Z2750⟩⟩,⟨⟨(R Z351 u103 103),Z4083,Z7588,(R Z351 u103 103)⟩,⟨Z1310,Z4952,Z1310,Z1310⟩,⟨(R u40 Z2049 40),Z5608,(R u40 Z2049 40),(R u40 Z2049 40)⟩,⟨(R u113 Z2933 113),Z6494,(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨(R Z537 u43 43),Z4336,Z7725,(R Z537 u43 43)⟩,⟨Z1419,(R (R Z5197 u20 20) u84 84),Z1419,Z1419⟩,⟨(R u109 Z2321 109),Z5797,(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3310,(R Z6670 u64 64),Z3310,Z3310⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3615,(R Z6994 u108 108),(R u65 Z34 65)⟩,⟨(R u113 (R u65 Z866 65) 113),Z4736,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R Z1655 u80 80),(R (R Z5352 u20 20) u84 84),(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨(R u113 Z2556 113),Z6130,(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨Z194,Z3881,(R Z7308 u88 88),Z194⟩,⟨Z1154,Z4849,Z1154,Z1154⟩,⟨(R (R Z1866 u104 104) u108 108),(R Z5483 u103 103),(R (R Z1866 u104 104) u108 108),(R (R Z1866 u104 104) u108 108)⟩,⟨Z2780,Z6388,Z2780,Z2780⟩⟩,⟨⟨(R u16 Z367 16),Z4199,(R Z7641 u88 88),(R u16 Z367 16)⟩,⟨Z1347,Z4972,Z1347,Z1347⟩,⟨Z2149,(R Z5655 u103 103),Z2149,Z2149⟩,⟨(R Z2995 u124 124),Z6534,(R Z2995 u124 124),(R Z2995 u124 124)⟩⟩,⟨⟨(R u107 Z557 107),Z4395,(R Z7777 u108 108),(R u107 Z557 107)⟩,⟨(R (R Z1465 u84 84) u124 124),Z5220,(R (R Z1465 u84 84) u124 124),(R (R Z1465 u84 84) u124 124)⟩,⟨(R u45 (R u14 Z2339 14) 45),Z5966,(R u45 (R u14 Z2339 14) 45),(R u45 (R u14 Z2339 14) 45)⟩,⟨Z3341,(R Z6710 u64 64),Z3341,Z3341⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3682,(R Z7083 u88 88),(R u65 Z67 65)⟩,⟨Z934,Z4773,Z934,Z934⟩,⟨Z1735,(R (R Z5378 u20 20) u84 84),Z1735,Z1735⟩,⟨(R u113 Z2604 113),Z6180,(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨Z277,Z4002,(R Z7380 u108 108),Z277⟩,⟨(R Z1195 u88 88),(R Z4876 u103 103),(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨Z1949,Z5533,Z1949,Z1949⟩,⟨Z2817,Z6426,Z2817,Z2817⟩⟩,⟨⟨(R u65 Z434 65),Z4234,(R (R Z7677 u64 64) u88 88),(R u65 Z434 65)⟩,⟨Z1369,Z4997,Z1369,Z1369⟩,⟨(R Z2185 u108 108),Z5708,(R Z2185 u108 108),(R Z2185 u108 108)⟩,⟨(R u60 Z3062 60),(R Z6574 u108 108),(R u60 Z3062 60),(R u60 Z3062 60)⟩⟩,⟨⟨Z579,Z4519,Z7834,Z579⟩,⟨(R u93 Z1493 93),Z5245,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u40 (R u16 Z2444 16) 40),Z6008,(R u40 (R u16 Z2444 16) 40),(R u40 (R u16 Z2444 16) 40)⟩,⟨Z3452,Z6796,Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3756,Z7158,(R u1 Z104 1)⟩,⟨(R u93 Z1070 93),(R (R Z4794 u20 20) u84 84),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨(R Z1787 u43 43),(R (R Z5413 u20 20) u84 84),(R Z1787 u43 43),(R Z1787 u43 43)⟩,⟨(R Z2677 u84 84),Z6222,(R Z2677 u84 84),(R Z2677 u84 84)⟩⟩,⟨⟨Z314,Z4043,Z7517,Z314⟩,⟨(R Z1222 u20 20),Z4930,(R Z1222 u20 20),(R Z1222 u20 20)⟩,⟨(R u40 Z2031 40),(R Z5561 u103 103),(R u40 Z2031 40),(R u40 Z2031 40)⟩,⟨Z2853,(R Z6458 u88 88),Z2853,Z2853⟩⟩,⟨⟨Z500,(R (R Z4280 u20 20) u84 84),(R Z7696 u64 64),Z500⟩,⟨Z1396,Z5024,Z1396,Z1396⟩,⟨(R u60 Z2259 60),Z5743,(R u60 Z2259 60),(R u60 Z2259 60)⟩,⟨(R (R Z3182 u61 61) u64 64),(R Z6634 u108 108),(R (R Z3182 u61 61) u64 64),(R (R Z3182 u61 61) u64 64)⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),Z4556,(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u29 Z1509 29),Z5283,(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u113 Z2508 113),Z6048,(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3500,(R Z6847 u64 64),Z3500,Z3500⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3572,(R Z6972 u88 88),(R u65 Z20 65)⟩,⟨(R u16 Z787 16),(R Z4630 u103 103),(R u16 Z787 16),(R u16 Z787 16)⟩,⟨(R u93 Z1581 93),(R (R Z5329 u20 20) u84 84),(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u49 Z2528 49),Z6092,(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨Z174,Z3860,Z7259,Z174⟩,⟨Z1131,Z4822,Z1131,Z1131⟩,⟨Z1832,Z5459,Z1832,Z1832⟩,⟨Z2762,Z6358,Z2762,Z2762⟩⟩,⟨⟨(R u16 Z355 16),(R Z4092 u103 103),(R Z7598 u108 108),(R u16 Z355 16)⟩,⟨Z1327,Z4956,Z1327,Z1327⟩,⟨(R u40 Z2053 40),Z5620,(R u40 Z2053 40),(R u40 Z2053 40)⟩,⟨Z2946,(R Z6506 u108 108),Z2946,Z2946⟩⟩,⟨⟨(R u107 Z542 107),Z4350,Z7735,(R u107 Z542 107)⟩,⟨(R u60 Z1426 60),(R (R Z5201 u20 20) u84 84),(R u60 Z1426 60),(R u60 Z1426 60)⟩,⟨(R u109 Z2325 109),Z5812,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨(R Z3314 u127 127),Z6678,(R Z3314 u127 127),(R Z3314 u127 127)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3633,(R Z7017 u108 108),(R u1 Z38 1)⟩,⟨Z883,Z4740,Z883,Z883⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R Z5358 u20 20) u84 84),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨Z2575,(R Z6142 u108 108),Z2575,Z2575⟩⟩,⟨⟨(R u65 Z227 65),Z3885,(R Z7338 u88 88),(R u65 Z227 65)⟩,⟨Z1161,Z4854,Z1161,Z1161⟩,⟨(R (R Z1870 u104 104) u108 108),Z5501,(R (R Z1870 u104 104) u108 108),(R (R Z1870 u104 104) u108 108)⟩,⟨Z2784,Z6396,Z2784,Z2784⟩⟩,⟨⟨(R u40 (R u16 Z371 16) 40),Z4207,(R Z7647 u88 88),(R u40 (R u16 Z371 16) 40)⟩,⟨Z1352,Z4980,Z1352,Z1352⟩,⟨Z2155,Z5663,Z2155,Z2155⟩,⟨Z2999,Z6546,Z2999,Z2999⟩⟩,⟨⟨(R u16 Z566 16),Z4426,Z7789,(R u16 Z566 16)⟩,⟨(R u29 Z1474 29),Z5225,(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u109 Z2360 109),Z5980,(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨Z3355,(R Z6736 u88 88),Z3355,Z3355⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3691,(R Z7115 u88 88),(R u65 Z71 65)⟩,⟨(R Z959 u20 20),Z4779,(R Z959 u20 20),(R Z959 u20 20)⟩,⟨Z1752,(R (R Z5385 u20 20) u84 84),Z1752,Z1752⟩,⟨(R u113 Z2614 113),Z6194,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨Z289,Z4008,Z7491,Z289⟩,⟨(R Z1199 u88 88),Z4887,(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨(R Z1972 u104 104),Z5538,(R Z1972 u104 104),(R Z1972 u104 104)⟩,⟨(R Z2836 u103 103),Z6434,(R Z2836 u103 103),(R Z2836 u103 103)⟩⟩,⟨⟨Z455,Z4247,(R (R Z7681 u64 64) u88 88),Z455⟩,⟨Z1380,Z5003,Z1380,Z1380⟩,⟨(R u107 Z2231 107),Z5713,(R u107 Z2231 107),(R u107 Z2231 107)⟩,⟨(R u60 Z3072 60),Z6582,(R u60 Z3072 60),(R u60 Z3072 60)⟩⟩,⟨⟨(R u16 Z584 16),(R Z4524 u103 103),(R Z7839 u64 64),(R u16 Z584 16)⟩,⟨(R u93 Z1497 93),Z5254,(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R (R Z2484 u80 80) u108 108),Z6016,(R (R Z2484 u80 80) u108 108),(R (R Z2484 u80 80) u108 108)⟩,⟨Z3458,(R Z6820 u88 88),Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3794,(R Z7181 u108 108),(R u65 Z118 65)⟩,⟨(R u93 Z1083 93),Z4800,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨(R u107 Z1800 107),(R Z5423 u103 103),(R u107 Z1800 107),(R u107 Z1800 107)⟩,⟨(R u49 Z2682 49),Z6242,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z325,Z4056,Z7533,Z325⟩,⟨Z1254,(R (R Z4937 u20 20) u84 84),Z1254,Z1254⟩,⟨(R u40 Z2035 40),Z5568,(R u40 Z2035 40),(R u40 Z2035 40)⟩,⟨Z2867,(R Z6470 u88 88),Z2867,Z2867⟩⟩,⟨⟨(R Z507 u78 78),(R (R Z4293 u20 20) u84 84),(R Z7704 u64 64),(R Z507 u78 78)⟩,⟨Z1404,(R Z5031 u103 103),Z1404,Z1404⟩,⟨(R u45 Z2297 45),Z5754,(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨Z3206,(R Z6644 u108 108),Z3206,Z3206⟩⟩,⟨⟨(R u14 (R Z696 u13 13) 14),Z4564,(R u14 (R Z696 u13 13) 14),(R u14 (R Z696 u13 13) 14)⟩,⟨(R u93 Z1530 93),(R Z5290 u103 103),(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R u113 Z2512 113),(R Z6056 u88 88),(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3506,(R Z6863 u108 108),Z3506,Z3506⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3589,(R Z6979 u88 88),(R u65 Z24 65)⟩,⟨(R u16 (R u14 Z791 14) 16),Z4654,(R u16 (R u14 Z791 14) 16),(R u16 (R u14 Z791 14) 16)⟩,⟨(R u93 Z1593 93),(R (R Z5335 u20 20) u84 84),(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u49 Z2532 49),(R Z6100 u64 64),(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨Z182,Z3873,Z7278,Z182⟩,⟨(R Z1142 u88 88),Z4831,(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨(R u40 Z1836 40),Z5466,(R u40 Z1836 40),(R u40 Z1836 40)⟩,⟨Z2771,Z6368,Z2771,Z2771⟩⟩,⟨⟨Z359,Z4102,Z7624,Z359⟩,⟨Z1332,Z4961,Z1332,Z1332⟩,⟨(R u109 (R u107 Z2110 107) 109),(R Z5630 u103 103),(R u109 (R u107 Z2110 107) 109),(R u109 (R u107 Z2110 107) 109)⟩,⟨Z2965,Z6514,Z2965,Z2965⟩⟩,⟨⟨Z546,Z4375,(R Z7749 u108 108),Z546⟩,⟨Z1440,Z5208,Z1440,Z1440⟩,⟨(R u45 Z2331 45),Z5845,(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z3319,Z6690,Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3641,Z7027,(R u1 Z43 1)⟩,⟨(R Z906 u20 20),Z4744,(R Z906 u20 20),(R Z906 u20 20)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R (R Z5366 u20 20) u84 84),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u49 Z2579 49),Z6150,(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨Z244,Z3982,(R Z7346 u108 108),Z244⟩,⟨Z1172,Z4861,Z1172,Z1172⟩,⟨(R u109 Z1906 109),Z5516,(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨(R u63 Z2792 63),(R Z6404 u88 88),(R u63 Z2792 63),(R u63 Z2792 63)⟩⟩,⟨⟨(R (R Z400 u80 80) u88 88),Z4212,(R (R Z7667 u88 88) u108 108),(R (R Z400 u80 80) u88 88)⟩,⟨Z1356,Z4984,Z1356,Z1356⟩,⟨Z2159,Z5668,Z2159,Z2159⟩,⟨(R u107 Z3041 107),Z6554,(R u107 Z3041 107),(R u107 Z3041 107)⟩⟩,⟨⟨(R u16 Z570 16),Z4462,(R Z7821 u108 108),(R u16 Z570 16)⟩,⟨(R u93 Z1485 93),Z5231,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u63 (R u45 Z2385 45) 63),Z5988,(R u63 (R u45 Z2385 45) 63),(R u63 (R u45 Z2385 45) 63)⟩,⟨Z3375,Z6753,Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3726,Z7125,(R u1 Z90 1)⟩,⟨(R Z984 u84 84),(R (R Z4785 u20 20) u84 84),(R Z984 u84 84),(R Z984 u84 84)⟩,⟨Z1756,(R (R (R Z5392 u20 20) u84 84) u103 103),Z1756,Z1756⟩,⟨Z2626,(R Z6206 u108 108),Z2626,Z2626⟩⟩,⟨⟨Z296,(R Z4018 u103 103),(R Z7503 u88 88),Z296⟩,⟨Z1205,(R (R Z4921 u20 20) u84 84),Z1205,Z1205⟩,⟨(R Z1976 u104 104),Z5546,(R Z1976 u104 104),(R Z1976 u104 104)⟩,⟨Z2840,Z6442,Z2840,Z2840⟩⟩,⟨⟨(R u14 Z472 14),(R (R Z4258 u20 20) u84 84),(R (R Z7686 u64 64) u88 88),(R u14 Z472 14)⟩,⟨Z1385,Z5010,Z1385,Z1385⟩,⟨(R (R u107 Z2237 107) u108 108),Z5720,(R (R u107 Z2237 107) u108 108),(R (R u107 Z2237 107) u108 108)⟩,⟨(R (R u60 Z3078 60) u64 64),Z6590,(R (R u60 Z3078 60) u64 64),(R (R u60 Z3078 60) u64 64)⟩⟩,⟨⟨Z599,Z4538,Z7843,Z599⟩,⟨(R u29 Z1501 29),(R Z5260 u103 103),(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u49 Z2490 49),Z6024,(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3470,(R Z6826 u88 88),Z3470,Z3470⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3811,Z7221,(R u65 Z128 65)⟩,⟨Z1096,Z4804,Z1096,Z1096⟩,⟨Z1820,(R Z5435 u103 103),Z1820,Z1820⟩,⟨(R u113 Z2719 113),Z6260,(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨Z332,Z4066,(R Z7548 u108 108),Z332⟩,⟨(R u93 Z1286 93),(R (R Z4941 u20 20) u84 84),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R u40 Z2040 40),Z5593,(R u40 Z2040 40),(R u40 Z2040 40)⟩,⟨(R (R Z2889 u88 88) u104 104),(R Z6478 u88 88),(R (R Z2889 u88 88) u104 104),(R (R Z2889 u88 88) u104 104)⟩⟩,⟨⟨(R Z511 u78 78),(R (R Z4298 u20 20) u84 84),(R Z7716 u108 108),(R Z511 u78 78)⟩,⟨Z1409,Z5038,Z1409,Z1409⟩,⟨(R u109 Z2313 109),Z5769,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨(R (R u63 (R Z3232 u61 61) 63) u64 64),Z6654,(R (R u63 (R Z3232 u61 61) 63) u64 64),(R (R u63 (R Z3232 u61 61) 63) u64 64)⟩⟩,⟨⟨Z767,Z4576,Z767,Z767⟩,⟨(R Z1552 u78 78),Z5303,(R Z1552 u78 78),(R Z1552 u78 78)⟩,⟨(R u113 Z2516 113),Z6064,(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3536,(R Z6873 u64 64),Z3536,Z3536⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3595,(R Z6985 u108 108),(R u65 Z28 65)⟩,⟨(R u16 Z802 16),Z4714,(R u16 Z802 16),(R u16 Z802 16)⟩,⟨Z1639,(R (R (R Z5344 u20 20) u84 84) u103 103),Z1639,Z1639⟩,⟨(R u113 Z2552 113),Z6118,(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨(R Z190 u84 84),Z3877,Z7285,(R Z190 u84 84)⟩,⟨Z1146,Z4839,Z1146,Z1146⟩,⟨Z1848,Z5474,Z1848,Z1848⟩,⟨Z2775,Z6380,Z2775,Z2775⟩⟩,⟨⟨(R u40 Z363 40),Z4115,(R Z7637 u88 88),(R u40 Z363 40)⟩,⟨Z1342,Z4968,Z1342,Z1342⟩,⟨Z2136,Z5645,Z2136,Z2136⟩,⟨Z2991,Z6522,Z2991,Z2991⟩⟩,⟨⟨(R u107 Z551 107),Z4386,Z7757,(R u107 Z551 107)⟩,⟨(R (R Z1461 u84 84) u124 124),(R Z5214 u103 103),(R (R Z1461 u84 84) u124 124),(R (R Z1461 u84 84) u124 124)⟩,⟨(R u45 Z2335 45),Z5958,(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨Z3333,(R Z6698 u64 64),Z3333,Z3333⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3647,(R Z7035 u64 64),(R u65 Z63 65)⟩,⟨(R Z930 u84 84),(R (R Z4768 u20 20) u84 84),(R Z930 u84 84),(R Z930 u84 84)⟩,⟨Z1712,(R (R Z5373 u20 20) u84 84),Z1712,Z1712⟩,⟨(R u49 Z2590 49),Z6158,(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨(R u14 Z262 14),(R (R Z3988 u20 20) u84 84),(R Z7363 u108 108),(R u14 Z262 14)⟩,⟨Z1187,(R Z4868 u103 103),Z1187,Z1187⟩,⟨(R u40 Z1936 40),Z5523,(R u40 Z1936 40),(R u40 Z1936 40)⟩,⟨(R u63 Z2802 63),Z6414,(R u63 Z2802 63),(R u63 Z2802 63)⟩⟩,⟨⟨(R (R (R Z404 u80 80) u88 88) u104 104),(R Z4223 u103 103),(R Z7673 u88 88),(R (R (R Z404 u80 80) u88 88) u104 104)⟩,⟨Z1360,Z4991,Z1360,Z1360⟩,⟨Z2180,(R Z5682 u103 103),Z2180,Z2180⟩,⟨(R u60 Z3055 60),Z6562,(R u60 Z3055 60),(R u60 Z3055 60)⟩⟩,⟨⟨Z575,Z4494,(R Z7830 u108 108),Z575⟩,⟨(R u93 Z1489 93),(R Z5239 u103 103),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u109 (R u107 Z2409 107) 109),Z5996,(R u109 (R u107 Z2409 107) 109),(R u109 (R u107 Z2409 107) 109)⟩,⟨Z3417,(R Z6772 u108 108),Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3735,(R Z7138 u108 108),(R u1 Z100 1)⟩,⟨Z1042,(R (R Z4789 u20 20) u84 84),Z1042,Z1042⟩,⟨Z1762,(R (R Z5399 u20 20) u84 84),Z1762,Z1762⟩,⟨Z2660,Z6214,Z2660,Z2660⟩⟩,⟨⟨Z300,Z4024,(R Z7508 u88 88),Z300⟩,⟨Z1215,Z4926,Z1215,Z1215⟩,⟨(R u40 Z1984 40),Z5554,(R u40 Z1984 40),(R u40 Z1984 40)⟩,⟨(R u40 Z2846 40),(R Z6450 u88 88),(R u40 Z2846 40),(R u40 Z2846 40)⟩⟩,⟨⟨Z483,(R (R Z4272 u20 20) u84 84),Z7692,Z483⟩,⟨Z1391,Z5017,Z1391,Z1391⟩,⟨(R u107 Z2241 107),(R Z5728 u103 103),(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨Z3158,(R Z6598 u64 64),Z3158,Z3158⟩⟩,⟨⟨(R (R Z614 u80 80) u108 108),Z4548,(R Z7848 u64 64),(R (R Z614 u80 80) u108 108)⟩,⟨(R u29 Z1505 29),(R Z5277 u103 103),(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u49 Z2498 49),Z6034,(R u49 Z2498 49),(R u49 Z2498 49)⟩,⟨Z3491,(R Z6841 u108 108),Z3491,Z3491⟩⟩⟩,⟨⟨⟨Z141,Z3821,(R Z7234 u88 88),Z141⟩,⟨Z1108,Z4809,Z1108,Z1108⟩,⟨(R u40 Z1824 40),Z5443,(R u40 Z1824 40),(R u40 Z1824 40)⟩,⟨Z2734,Z6282,Z2734,Z2734⟩⟩,⟨⟨Z347,Z4075,Z7559,Z347⟩,⟨(R u93 Z1299 93),(R (R Z4945 u20 20) u84 84),(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨(R u40 Z2044 40),Z5601,(R u40 Z2044 40),(R u40 Z2044 40)⟩,⟨(R u49 Z2895 49),(R Z6486 u88 88),(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨Z533,Z4314,Z7721,Z533⟩,⟨Z1413,(R (R Z5193 u20 20) u84 84),Z1413,Z1413⟩,⟨(R u109 Z2317 109),Z5781,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨(R u63 (R Z3237 u61 61) 63),Z6662,(R u63 (R Z3237 u61 61) 63),(R u63 (R Z3237 u61 61) 63)⟩⟩,⟨⟨(R Z774 u80 80),(R Z4591 u103 103),(R Z774 u80 80),(R Z774 u80 80)⟩,⟨(R u63 (R u29 Z1557 29) 63),(R (R Z5316 u20 20) u84 84),(R u63 (R u29 Z1557 29) 63),(R u63 (R u29 Z1557 29) 63)⟩,⟨(R u113 Z2520 113),(R Z6076 u108 108),(R u113 Z2520 113),(R u113 Z2520 113)⟩,⟨Z3545,(R Z6905 u88 88),Z3545,Z3545⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p37301 ok37301)
