import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1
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
private def s25732 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 13423108168) (lf 90117) (lf 90117)) (node (lf 1515687) (lf 94563771990060) (lf 1515687) (lf 1515687)) (node (lf 16309182611) (lf 1071939182068498454) (lf 16309182611) (lf 16309182611)) (lf 62129856946281)) (node (node (lf 1006739467) (lf 98965710602256) (lf 1006739467) (lf 1006739467)) (node (lf 7717969971) (lf 108862053597216) (lf 7717969971) (lf 7717969971)) (node (lf 119311240331416) (lf 140750776483872) (lf 119311240331416) (lf 119311240331416)) (lf 1693418338862825528)) (node (node (lf 10134659219) (lf 8855220865286147522584) (lf 10134659219) (lf 10134659219)) (node (lf 101717107974297) (lf 1130522267014070342) (lf 101717107974297) (lf 101717107974297)) (node (lf 106994141370981130044981282) (lf 972886377069330480) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3309861)) (node (node (lf 253979) (lf 112162266251316) (lf 253979) (lf 253979)) (node (lf 8412670170696942895236) (lf 118756651761676) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 15638257865) (lf 135254426697816) (lf 15638257865) (lf 15638257865)) (lf 3211625))) (node (node (node (lf 1597587) (lf 15033720928) (lf 1597587) (lf 1597587)) (node (lf 26941055131661) (lf 1008905279020646452) (lf 26941055131661) (lf 26941055131661)) (node (lf 134705007239381) (lf 127553416003606) (lf 134705007239381) (lf 134705007239381)) (lf 1990771)) (node (node (lf 112709673787531) (lf 6420241635954756255760) (lf 112709673787531) (lf 112709673787531)) (node (lf 134702322573477) (lf 140754334023716) (lf 134702322573477) (lf 134702322573477)) (node (lf 1827019) (lf 91270471270436) (lf 1827019) (lf 1827019)) (lf 139104664527037)) (node (node (lf 954846693886673028) (lf 918817892639277080) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 2056383) (lf 16846274670) (lf 2056383) (lf 2056383)) (node (lf 1876069) (lf 1099005860212703280) (lf 1876069) (lf 1876069)) (lf 3375413)) (node (node (lf 8191210140077751713934) (lf 13422411848) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 57730333745223) (lf 90169483231246) (lf 57730333745223) (lf 57730333745223)) (node (lf 1941613) (lf 9076843038133824847960) (lf 1941613) (lf 1941613)) (lf 3408249))) (node (node (node (lf 13221666949) (lf 94568939372588) (lf 13221666949) (lf 13221666949)) (node (lf 8707709974640019669132) (lf 9298240000213807661152) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 47834326425623) (lf 101158828245024) (lf 47834326425623) (lf 47834326425623)) (lf 139104664461525)) (node (node (lf 43433863553039) (lf 86871619387416) (lf 43433863553039) (lf 43433863553039)) (node (lf 65424633159703) (lf 2056240) (lf 65424633159703) (lf 65424633159703)) (node (lf 15101305045) (lf 134151425392676) (lf 15101305045) (lf 15101305045)) (lf 17248944352)) (node (node (lf 100615582834823) (lf 100066161770526) (lf 100615582834823) (lf 100615582834823)) (node (lf 16980091061) (lf 1130538762373087342) (lf 16980091061) (lf 16980091061)) (node (lf 15906676901) (lf 9076897063737167347768) (lf 15906676901) (lf 15906676901)) (lf 3293509)) (node (node (lf 1351843) (lf 16912449614) (lf 1351843) (lf 1351843)) (node (lf 1053954476615417994) (lf 9076770939857856561166) (lf 1053954476615417994) (lf 1053954476615417994)) (lf 139104396091597) (lf 3441023))) (node (node (node (lf 11208417415) (lf 131954482479190) (lf 11208417415) (lf 11208417415)) (node (lf 1071952929991475342) (lf 1130534357884059662) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 53332287348761) (lf 1071957873766367264) (lf 53332287348761) (lf 53332287348761)) (lf 16577872102)) (node (node (lf 783705509597364358) (lf 711652309242986520) (lf 783705509597364358) (lf 783705509597364358)) (node (lf 9076653869361651925142) (lf 140749837656120) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 778271) (lf 127554489745446) (lf 778271) (lf 778271)) (lf 3522833)) (node (node (lf 31338296188949) (lf 11543429164) (lf 31338296188949) (lf 31338296188949)) (node (lf 680003) (lf 7305649320498383061004) (lf 680003) (lf 680003)) (node (lf 15638257863) (lf 127556637229126) (lf 15638257863) (lf 15638257863)) (lf 3473751)) (node (node (lf 8412526040113556504708) (lf 8855220868584682405918) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 990904631520952460) (lf 9932505108) (lf 990904631520952460) (lf 990904631520952460)) (lf 62129856700463) (lf 810737553325326360)))) (node (node (node (node (lf 1138821) (lf 13690830915) (lf 1138821) (lf 1138821)) (node (lf 1908921) (lf 8855446056262632734764) (lf 1908921) (lf 1908921)) (node (lf 64327403610181) (lf 891795194289455126) (lf 64327403610181) (lf 64327403610181)) (lf 1657386792662171752)) (node (node (lf 11476787339) (lf 9664315408) (lf 11476787339) (lf 11476787339)) (node (lf 16308936883) (lf 118757658394656) (lf 16308936883) (lf 16308936883)) (node (lf 761931) (lf 15972810784) (lf 761931) (lf 761931)) (lf 2072827)) (node (node (lf 1220629) (lf 810731501045317656) (lf 1220629) (lf 1220629)) (node (lf 499763) (lf 1130537660177088582) (lf 499763) (lf 499763)) (node (lf 1876163) (lf 14496235568) (lf 1876163) (lf 1876163)) (lf 3227943)) (node (node (lf 1269899) (lf 123157382692916) (lf 1269899) (lf 1269899)) (node (lf 47833655336967) (lf 135249326424076) (lf 47833655336967) (lf 47833655336967)) (node (lf 16175145161) (lf 134155988795496) (lf 16175145161) (lf 16175145161)) (lf 3195245))) (node (node (node (lf 2483134469) (lf 16107044931) (lf 2483134469) (lf 2483134469)) (node (lf 59926672416781) (lf 1008906378532208694) (lf 59926672416781) (lf 59926672416781)) (node (lf 134704738771093) (lf 8781623039076013375510) (lf 134704738771093) (lf 134704738771093)) (lf 16577880275)) (node (node (lf 112711552868493) (lf 7379481334988652527632) (lf 112711552868493) (lf 112711552868493)) (node (lf 134702322458773) (lf 1130512369261789222) (lf 134702322458773) (lf 134702322458773)) (node (lf 2056403) (lf 972867685371478052) (lf 2056403) (lf 2056403)) (lf 9445872513899808129212)) (node (node (lf 1237015) (lf 954846689524039704) (lf 1237015) (lf 1237015)) (node (lf 1400987) (lf 2097403) (lf 1400987) (lf 1400987)) (node (lf 7047258149) (lf 107764488110136) (lf 7047258149) (lf 7047258149)) (lf 3391803)) (node (node (lf 2214846481) (lf 131954818023496) (lf 2214846481) (lf 2214846481)) (node (lf 14564270279) (lf 972855590743572494) (lf 14564270279) (lf 14564270279)) (lf 62129722466349) (lf 3187075))) (node (node (node (lf 2617368583) (lf 107214061355054) (lf 2617368583) (lf 2617368583)) (node (lf 26941189316623) (lf 1130493675819008012) (lf 26941189316623) (lf 26941189316623)) (node (lf 103367511432038939215151174) (lf 118753161773088) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (lf 1135041812513980596)) (node (node (lf 43433863536647) (lf 100065759117336) (lf 43433863536647) (lf 43433863536647)) (node (lf 11437512780695877238806) (lf 138005084799024) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 16980353237) (lf 11140464678) (lf 16980353237) (lf 16980353237)) (lf 3219847)) (node (node (lf 711652314142883974) (lf 116558836432926) (lf 711652314142883974) (lf 711652314142883974)) (node (lf 12819292319) (lf 78074720927756) (lf 12819292319) (lf 12819292319)) (node (lf 1892455) (lf 8560181070686570725444) (lf 1892455) (lf 1892455)) (lf 3260743)) (node (node (lf 1351717) (lf 138552693194836) (lf 1351717) (lf 1351717)) (node (lf 59928551661581) (lf 675621310113693716) (lf 59928551661581) (lf 59928551661581)) (lf 139104127590573) (lf 9663963152))) (node (node (node (lf 1253511) (lf 6346364587667236257808) (lf 1253511) (lf 1253511)) (node (lf 3288719405) (lf 140747891441684) (lf 3288719405) (lf 3288719405)) (node (lf 6510288981) (lf 891820483057057824) (lf 6510288981) (lf 6510288981)) (lf 16577773750)) (node (node (lf 1187857) (lf 7527046284777389129752) (lf 1187857) (lf 1187857)) (node (lf 1515577) (lf 13154607172) (lf 1515577) (lf 1515577)) (node (lf 12986944728738600517664) (lf 8781623047872106397734) (lf 12986944728738600517664) (lf 12986944728738600517664)) (lf 3277079)) (node (node (lf 10330573028832560988180) (lf 98967723868206) (lf 10330573028832560988180) (lf 10330573028832560988180)) (node (lf 1728707) (lf 891789696731316236) (lf 1728707) (lf 1728707)) (node (lf 16040911015) (lf 135253218738246) (lf 16040911015) (lf 16040911015)) (lf 3440987)) (node (node (lf 10847144907794593103878) (lf 1008893184392675358) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 1062970472097415308) (lf 107762072190996) (lf 1062970472097415308) (lf 1062970472097415308)) (lf 7449927727) (lf 1080971123154092056)))) (node (node (node (node (lf 1138823) (lf 639043) (lf 1138823) (lf 1138823)) (node (lf 11745468587) (lf 8264961095818015064110) (lf 11745468587) (lf 11745468587)) (node (lf 64327135043605) (lf 101165136543766) (lf 64327135043605) (lf 64327135043605)) (lf 132507192107241)) (node (node (lf 1155085) (lf 131951059927056) (lf 1155085) (lf 1155085)) (node (lf 1482805) (lf 138005219033120) (lf 1482805) (lf 1482805)) (node (lf 680011) (lf 1044953867785797664) (lf 680011) (lf 680011)) (lf 1711436585663037500)) (node (node (lf 99516071190675) (lf 7379517368183718068248) (lf 99516071190675) (lf 99516071190675)) (node (lf 1564861) (lf 14496784472) (lf 1564861) (lf 1564861)) (node (lf 1892547) (lf 16375513136) (lf 1892547) (lf 1892547)) (lf 3457325)) (node (node (lf 10551960966121102983190) (lf 112162400469046) (lf 10551960966121102983190) (lf 10551960966121102983190)) (node (lf 126457260597442) (lf 81373390077966) (lf 126457260597442) (lf 126457260597442)) (node (lf 7449960523) (lf 134156257230956) (lf 7449960523) (lf 7449960523)) (lf 3285391))) (node (node (node (lf 4630814725) (lf 16913031292) (lf 4630814725) (lf 4630814725)) (node (lf 90673421238059478307651596) (lf 116554004594766) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 9003002018649834406036) (lf 11006148640) (lf 9003002018649834406036) (lf 9003002018649834406036)) (lf 2007157)) (node (node (lf 7527046280383705464964) (lf 8855220860888101011472) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 9002839869819446395028) (lf 1071947981182058534) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 9224371956932425629850) (lf 107763145932836) (lf 9224371956932425629850) (lf 9224371956932425629850)) (lf 25636552798)) (node (node (lf 47832447000599) (lf 954846689658306584) (lf 47832447000599) (lf 47832447000599)) (node (lf 1548349) (lf 140751985139800) (lf 1548349) (lf 1548349)) (node (lf 7852564517) (lf 127555697705016) (lf 7852564517) (lf 7852564517)) (lf 3440961)) (node (node (lf 53328528744465) (lf 13690912844) (lf 53328528744465) (lf 53328528744465)) (node (lf 15638012101) (lf 108861181181966) (lf 15638012101) (lf 15638012101)) (lf 132507057873101) (lf 3416479))) (node (node (node (lf 4765048839) (lf 954870335466537012) (lf 4765048839) (lf 4765048839)) (node (lf 61026049777679) (lf 1130533258238197772) (lf 61026049777679) (lf 61026049777679)) (node (lf 103367511432038939215052822) (lf 134148203610144) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (lf 2023543)) (node (node (lf 87420906365067) (lf 116558433779736) (lf 87420906365067) (lf 87420906365067)) (node (lf 135802102669479) (lf 1130512370469748792) (lf 135802102669479) (lf 135802102669479)) (node (lf 6510338127) (lf 9076626837863919976486) (lf 6510338127) (lf 6510338127)) (lf 3449251)) (node (node (lf 819742003734659206) (lf 138549069316126) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 1441184869865881632) (lf 76969035431948) (lf 1441184869865881632) (lf 1441184869865881632)) (node (lf 7047274535) (lf 129755526299716) (lf 7047274535) (lf 7047274535)) (lf 3391821)) (node (node (lf 10773348923200854310916) (lf 131956428636256) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 12249124504285601103884) (lf 9932374036) (lf 12249124504285601103884) (lf 12249124504285601103884)) (lf 9298240007368016167084) (lf 783715955024183312))) (node (node (node (lf 1253509) (lf 7526956208386795044880) (lf 1253509) (lf 1253509)) (node (lf 3288702993) (lf 10403102742) (lf 3288702993) (lf 3288702993)) (node (lf 53332287234073) (lf 1098986069003108384) (lf 53332287234073) (lf 53332287234073)) (lf 7986913337)) (node (node (lf 26940249612301) (lf 9297933715856727310360) (lf 26940249612301) (lf 26940249612301)) (node (lf 3825655833) (lf 1130531062973005892) (lf 3825655833) (lf 3825655833)) (node (lf 141302345490649) (lf 972878680487821360) (lf 141302345490649) (lf 141302345490649)) (lf 3440927)) (node (node (lf 12416393367) (lf 11677581358) (lf 12416393367) (lf 12416393367)) (node (lf 97926681115943859833552900) (lf 101164465455116) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 9076870068535266164902) (lf 1153040265150922822) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 3375457)) (node (node (lf 11745419399) (lf 783720898397323308) (lf 11745419399) (lf 11745419399)) (node (lf 12322920488879339945998) (lf 129752305074196) (lf 12322920488879339945998) (lf 12322920488879339945998)) (lf 132507192058031) (lf 11544059948)))) (node (node (node (node (lf 1204363) (lf 14228676692) (lf 1204363) (lf 1204363)) (node (lf 15772016811) (lf 8855392014166615818286) (lf 15772016811) (lf 15772016811)) (node (lf 134704738771155) (lf 108861718052886) (lf 134704738771155) (lf 134704738771155)) (lf 132507124990184)) (node (node (lf 9887797121270329483274) (lf 7526983229984559317008) (lf 9887797121270329483274) (lf 9887797121270329483274)) (node (lf 64325255864341) (lf 11007123492) (lf 64325255864341) (lf 64325255864341)) (node (lf 1810635) (lf 1099005860212703264) (lf 1810635) (lf 1810635)) (lf 141304224719085)) (node (node (lf 117108257235077) (lf 7822320290746845429784) (lf 117108257235077) (lf 117108257235077)) (node (lf 2056381) (lf 16846225512) (lf 2056381) (lf 2056381)) (node (lf 1925283) (lf 1062968266563715120) (lf 1925283) (lf 1925283)) (lf 3178801)) (node (node (lf 855771350710796430) (lf 123157516910646) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 126457193447558) (lf 78068547059726) (lf 126457193447558) (lf 126457193447558)) (node (lf 15906726059) (lf 135255903092846) (lf 15906726059) (lf 15906726059)) (lf 3457393))) (node (node (node (lf 1613957) (lf 107212987547678) (lf 1613957) (lf 1613957)) (node (lf 846771849111306380) (lf 1135030259721961550) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 65426915254343) (lf 11140382752) (lf 65426915254343) (lf 65426915254343)) (lf 68727329169461)) (node (node (lf 1171471) (lf 900799095546380304) (lf 1171471) (lf 1171471)) (node (lf 31339772796951) (lf 138001863180336) (lf 31339772796951) (lf 31339772796951)) (node (lf 8389402717) (lf 118758262374436) (lf 8389402717) (lf 8389402717)) (lf 141304157569248)) (node (node (lf 87421443301523) (lf 1134990677303279640) (lf 87421443301523) (lf 87421443301523)) (node (lf 4094074925) (lf 1130537662458789992) (lf 4094074925) (lf 4094074925)) (node (lf 15638241477) (lf 135252279214136) (lf 15638241477) (lf 15638241477)) (lf 3547567)) (node (node (lf 303139) (lf 14227767374) (lf 303139) (lf 303139)) (node (lf 5302231115) (lf 129751902421006) (lf 5302231115) (lf 5302231115)) (lf 130307900154029) (lf 3539325))) (node (node (node (lf 1630343) (lf 13086933070) (lf 1630343) (lf 1630343)) (node (lf 96218744414351) (lf 85221681004558) (lf 96218744414351) (lf 96218744414351)) (node (lf 48934106603593) (lf 12348489760) (lf 48934106603593) (lf 48934106603593)) (lf 974903)) (node (node (lf 96217938927759) (lf 138548666662936) (lf 96217938927759) (lf 96217938927759)) (node (lf 135802505322663) (lf 1130531062167699512) (lf 135802505322663) (lf 135802505322663)) (node (lf 778327) (lf 108862791794726) (lf 778327) (lf 778327)) (lf 3244301)) (node (node (lf 48929945346069) (lf 109962706092076) (lf 48929945346069) (lf 48929945346069)) (node (lf 175925618933792) (lf 1044912086343483404) (lf 175925618933792) (lf 175925618933792)) (node (lf 7986798631) (lf 17181474884) (lf 7986798631) (lf 7986798631)) (lf 3375445)) (node (node (lf 15369347237) (lf 8264916051025648255006) (lf 15369347237) (lf 15369347237)) (node (lf 130306960629957) (lf 90169885884436) (lf 130306960629957) (lf 130306960629957)) (lf 9298240007367613317292) (lf 1080971122617221136))) (node (node (node (lf 1646737) (lf 9297843639466133225488) (lf 1646737) (lf 1646737)) (node (lf 1466419) (lf 137999849668640) (lf 1466419) (lf 1466419)) (node (lf 123709622493337) (lf 1044943972181000224) (lf 123709622493337) (lf 123709622493337)) (lf 7852597337)) (node (node (lf 9731948684) (lf 783709903281045528) (lf 9731948684) (lf 9731948684)) (node (lf 466997) (lf 13288128539) (lf 466997) (lf 466997)) (node (lf 140752589668572) (lf 140749836845104) (lf 140752589668572) (lf 140752589668572)) (lf 3178789)) (node (node (lf 14563877013) (lf 131953073193006) (lf 14563877013) (lf 14563877013)) (node (lf 117111747289221) (lf 9076680866765797359628) (lf 117111747289221) (lf 117111747289221)) (node (lf 7584161865) (lf 127557845188696) (lf 7584161865) (lf 7584161865)) (lf 3539297)) (node (node (lf 127005875364007) (lf 8264952087519248678956) (lf 127005875364007) (lf 127005875364007)) (node (lf 7718232147) (lf 828744798566613014) (lf 7718232147) (lf 7718232147)) (lf 131957436268718) (lf 12080930868))))) (node (node (node (node (node (lf 90119) (lf 13422362691) (lf 90119) (lf 90119)) (node (lf 1908903) (lf 1008900880974069804) (lf 1908903) (lf 1908903)) (node (lf 1089987672217763986) (lf 1107967979624333334) (lf 1089987672217763986) (lf 1089987672217763986)) (lf 62129856946225)) (node (node (lf 9597722763) (lf 100065222246416) (lf 9597722763) (lf 9597722763)) (node (lf 92487031301390908245950482) (lf 138001997414432) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 123159866572952) (lf 14496235552) (lf 123159866572952) (lf 123159866572952)) (lf 1693418338862694456)) (node (node (lf 12013723795) (lf 9297942723055982067736) (lf 12013723795) (lf 12013723795)) (node (lf 12416639129) (lf 1044943975603830854) (lf 12416639129) (lf 12416639129)) (node (lf 1892581) (lf 1062958370958917680) (lf 1892581) (lf 1892581)) (lf 3326245)) (node (node (lf 221203) (lf 12080234548) (lf 221203) (lf 221203)) (node (lf 8412670172895966150788) (lf 127552744914956) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 132506789388489) (lf 17181638744) (lf 132506789388489) (lf 132506789388489)) (lf 3309929))) (node (node (node (lf 7158066364012550996100) (lf 15033172035) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 59926672416811) (lf 900819986804178998) (lf 59926672416811) (lf 59926672416811)) (node (lf 121510599237781) (lf 129752439291926) (lf 121510599237781) (lf 121510599237781)) (lf 16577896691)) (node (node (lf 112711552835723) (lf 8264916043329066860560) (lf 112711552835723) (lf 112711552835723)) (node (lf 134702591025317) (lf 91269867372582) (lf 134702591025317) (lf 134702591025317)) (node (lf 2056415) (lf 828752495148138532) (lf 2056415) (lf 2056415)) (lf 9445872513900345131228)) (node (node (lf 954862087250813074) (lf 8265060162915189489688) (lf 954862087250813074) (lf 954862087250813074)) (node (lf 1466539) (lf 16846323828) (lf 1466539) (lf 1466539)) (node (lf 7315726437) (lf 1108016358136594480) (lf 7315726437) (lf 7315726437)) (lf 3359031)) (node (node (lf 18144022437905) (lf 116561655005256) (lf 18144022437905) (lf 18144022437905)) (node (lf 57730333745221) (lf 91268994875406) (lf 57730333745221) (lf 57730333745221)) (node (lf 62129722712141) (lf 1153056759033544792) (lf 62129722712141) (lf 62129722712141)) (lf 3424633))) (node (node (node (lf 13221798021) (lf 1080958479508570156) (lf 13221798021) (lf 13221798021)) (node (lf 1062952877763625100) (lf 698136016963354636) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 65427317907527) (lf 107756703318048) (lf 65427317907527) (lf 65427317907527)) (lf 139104664461493)) (node (node (lf 25840603750411) (lf 94568200896536) (lf 25840603750411) (lf 25840603750411)) (node (lf 11437512781245968695334) (lf 138003205521456) (lf 11437512781245968695334) (lf 11437512781245968695334)) (node (lf 15101305037) (lf 135250937036836) (lf 15101305037) (lf 15101305037)) (lf 141304157569248)) (node (node (lf 100615985488019) (lf 109961766567966) (lf 100615985488019) (lf 100615985488019)) (node (lf 16980091053) (lf 1130538762775740532) (lf 16980091053) (lf 16980091053)) (node (lf 16443547845) (lf 1153055657374416952) (lf 16443547845) (lf 16443547845)) (lf 3342661)) (node (node (lf 1368227) (lf 14227783764) (lf 1368227) (lf 1368227)) (node (lf 1679437) (lf 1153040261392826382) (lf 1679437) (lf 1679437)) (lf 139104396091565) (lf 3473791))) (node (node (node (lf 13355901063) (lf 138551552344150) (lf 13355901063) (lf 13355901063)) (node (lf 1071961176664260750) (lf 137998641790996) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 5973401673) (lf 1098979471933243424) (lf 5973401673) (lf 5973401673)) (lf 135805928259766)) (node (node (lf 783713206245908618) (lf 7822131139562495524888) (lf 783713206245908618) (lf 783713206245908618)) (node (lf 9076626847213796245654) (lf 140754334187576) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 15101321375) (lf 129753513033766) (lf 15101321375) (lf 15101321375)) (lf 3277077)) (node (node (lf 48932092846101) (lf 123156845821996) (lf 48932092846101) (lf 48932092846101)) (node (lf 1614019) (lf 7969732107153134878732) (lf 1614019) (lf 1614019)) (node (lf 15638257831) (lf 129755660517446) (lf 15638257831) (lf 15638257831)) (lf 3490135)) (node (node (lf 1368103) (lf 7822230222052832739358) (lf 1368103) (lf 1368103)) (node (lf 1062962225558880396) (lf 972858889278455828) (lf 1062962225558880396) (lf 1062962225558880396)) (lf 7449960527) (lf 878300893584719896)))) (node (node (node (node (lf 1204357) (lf 13691805772) (lf 1204357) (lf 1204357)) (node (lf 127555698213028) (lf 7379517380278345973806) (lf 127555698213028) (lf 127555698213028)) (node (lf 48933972254741) (lf 10066722838) (lf 48933972254741) (lf 48933972254741)) (lf 13577312605488510992432)) (node (node (lf 13624270987) (lf 116557896908816) (lf 13624270987) (lf 13624270987)) (node (lf 12282388627) (lf 127553751547936) (lf 12282388627) (lf 12282388627)) (node (lf 761883) (lf 16375513120) (lf 761883) (lf 761883)) (lf 2056435)) (node (node (lf 46732801155093) (lf 7822230218754297856024) (lf 46732801155093) (lf 46732801155093)) (node (lf 499755) (lf 1130538759688732742) (lf 499755) (lf 499755)) (node (lf 1876131) (lf 15570108464) (lf 1876131) (lf 1876131)) (lf 3260711)) (node (node (lf 1302559) (lf 131953475846196) (lf 1302559) (lf 1302559)) (node (lf 98531217785703672605851654) (lf 8707836057283482812428) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1080992019110461640) (lf 135255500439656) (lf 1080992019110461640) (lf 1080992019110461640)) (lf 3244397))) (node (node (node (lf 4630618117) (lf 16107724912) (lf 4630618117) (lf 4630618117)) (node (lf 59926403915789) (lf 1008906378532274230) (lf 59926403915789) (lf 59926403915789)) (node (lf 134704470204565) (lf 9076770944255903072278) (lf 134704470204565) (lf 134704470204565)) (lf 16577880243)) (node (node (lf 112711552835717) (lf 783705505234534416) (lf 112711552835717) (lf 112711552835717)) (node (lf 6936804533563976614036) (lf 11141341222) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 1728667) (lf 1098968476816900132) (lf 1728667) (lf 1728667)) (lf 9335178535360133824700)) (node (node (lf 17044108140563) (lf 83568655712280) (lf 17044108140563) (lf 17044108140563)) (node (lf 2056363) (lf 1044953871208480856) (lf 2056363) (lf 2056363)) (node (lf 7315693637) (lf 108863999754296) (lf 7315693637) (lf 7315693637)) (lf 3350935)) (node (node (lf 53328528793617) (lf 138551887888456) (lf 53328528793617) (lf 53328528793617)) (node (lf 15638012103) (lf 101164599672846) (lf 15638012103) (lf 15638012103)) (lf 68726792233005) (lf 3219847))) (node (node (node (lf 4764852231) (lf 1008913530592428078) (lf 4764852231) (lf 4764852231)) (node (lf 61026184060967) (lf 85221546786828) (lf 61026184060967) (lf 61026184060967)) (node (lf 103366625961301253300994070) (lf 127550328537120) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (lf 1135041812513849524)) (node (node (lf 43433863667727) (lf 109961363914776) (lf 43433863667727) (lf 43433863667727)) (node (lf 101717107957911) (lf 138005219033136) (lf 101717107957911) (lf 101717107957911)) (node (lf 16980353229) (lf 972868784883105830) (lf 16980353229) (lf 16980353229)) (lf 3227907)) (node (node (lf 819742003801809042) (lf 10603905054) (lf 819742003801809042) (lf 819742003801809042)) (node (lf 12819226783) (lf 666609712812425228) (lf 12819226783) (lf 12819226783)) (node (lf 7449944167) (lf 9002902928456405270596) (lf 7449944167) (lf 7449944167)) (lf 3293511)) (node (node (lf 29140078338053) (lf 15033172054) (lf 29140078338053) (lf 29140078338053)) (node (lf 12249124504285601153092) (lf 81367081943060) (lf 12249124504285601153092) (lf 12249124504285601153092)) (lf 130307497500845) (lf 10939924496))) (node (node (node (lf 1646727) (lf 6420151563962208682000) (lf 1646727) (lf 1646727)) (node (lf 26941189365777) (lf 140754333892628) (lf 26941189365777) (lf 26941189365777)) (node (lf 5973385289) (lf 13153894432) (lf 5973385289) (lf 5973385289)) (lf 135805928259766)) (node (node (lf 18143082831885) (lf 774702704563159064) (lf 18143082831885) (lf 18143082831885)) (node (lf 3825655861) (lf 16845930564) (lf 3825655861) (lf 3825655861)) (node (lf 1585320401457348640) (lf 9002983976757023670310) (lf 1585320401457348640) (lf 1585320401457348640)) (lf 3375385)) (node (node (lf 10330573028833030774806) (lf 100067235512366) (lf 10330573028833030774806) (lf 10330573028833030774806)) (node (lf 46734412161093) (lf 9395634188) (lf 46734412161093) (lf 46734412161093)) (node (lf 16577781959) (lf 17181491270) (lf 16577781959) (lf 16577781959)) (lf 3473755)) (node (node (lf 10847144912192639614982) (lf 1080950779504345118) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 61028197523471) (lf 108861583835156) (lf 61028197523471) (lf 61028197523471)) (lf 7449731119) (lf 10940039198)))) (node (node (node (node (lf 1204359) (lf 1597518) (lf 1204359) (lf 1204359)) (node (lf 11611234443) (lf 95663283617838) (lf 11611234443) (lf 11611234443)) (node (lf 102762974726248130400632900) (lf 8781478923887937257494) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (lf 141303419363565)) (node (node (lf 42334217707533) (lf 138548129792016) (lf 42334217707533) (lf 42334217707533)) (node (lf 64324987412517) (lf 17181138976) (lf 64324987412517) (lf 64324987412517)) (node (lf 12765570287955020955674) (lf 1071975465952673824) (lf 12765570287955020955674) (lf 12765570287955020955674)) (lf 1711436585662906428)) (node (node (lf 117108257235091) (lf 7527091320773662916632) (lf 117108257235091) (lf 117108257235091)) (node (lf 1548467) (lf 16846094424) (lf 1548467) (lf 1548467)) (node (lf 1892515) (lf 16509747248) (lf 1892515) (lf 1892515)) (lf 3359023)) (node (node (lf 10551960966121102983182) (lf 12214452278) (lf 10551960966121102983182) (lf 10551960966121102983182)) (node (lf 109964519030918) (lf 82472901722126) (lf 109964519030918) (lf 109964519030918)) (node (lf 13355938164705535279146) (lf 135255768875116) (lf 13355938164705535279146) (lf 13355938164705535279146)) (lf 3309935))) (node (node (node (lf 1155205) (lf 819744752982736926) (lf 1155205) (lf 1155205)) (node (lf 130303739125901) (lf 123151745466446) (lf 130303739125901) (lf 130303739125901)) (node (lf 9002984002601856041108) (lf 1062939679260966944) (lf 9002984002601856041108) (lf 9002984002601856041108)) (lf 8389566549)) (node (node (lf 918828891648401546) (lf 7822230214356251344912) (lf 918828891648401546) (lf 918828891648401546)) (node (lf 9002857884217955877012) (lf 1130537658029604902) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 1810525) (lf 108862657576996) (lf 1810525) (lf 1810525)) (lf 25636487262)) (node (node (lf 47832447049751) (lf 9298113859841822457880) (lf 47832447049751) (lf 47832447049751)) (node (lf 499765) (lf 140754334449752) (lf 499765) (lf 499765)) (node (lf 6778560549) (lf 129754720993336) (lf 6778560549) (lf 6778560549)) (lf 3473729)) (node (node (lf 6509830169) (lf 123158993305676) (lf 6509830169) (lf 6509830169)) (node (lf 15638143177) (lf 9076689875064563744782) (lf 15638143177) (lf 15638143177)) (lf 132507057873069) (lf 3441021))) (node (node (node (lf 1171591) (lf 98966985949236) (lf 1171591) (lf 1171591)) (node (lf 11142049619144025096206) (lf 1130537656284774412) (lf 11142049619144025096206) (lf 11142049619144025096206)) (node (lf 103367511432038389123694614) (lf 17180262432) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (lf 974963)) (node (node (lf 96216999387275) (lf 10201251864) (lf 96216999387275) (lf 96216999387275)) (node (lf 135802102669463) (lf 12349300792) (lf 135802102669463) (lf 135802102669463)) (node (lf 794719) (lf 7305793449980110340134) (lf 794719) (lf 794719)) (lf 3482023)) (node (node (lf 1253401) (lf 95669054717996) (lf 1253401) (lf 1253401)) (node (lf 175925887434800) (lf 828739301008474124) (lf 175925887434800) (lf 175925887434800)) (node (lf 7449927751) (lf 130855037943876) (lf 7449927751) (lf 7449927751)) (lf 3457357)) (node (node (lf 10773348927598900822020) (lf 138553498501216) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 130305886871749) (lf 972858889278324756) (lf 130305886871749) (lf 130305886871749)) (lf 8855504637150434525356) (lf 878297594512916496))) (node (node (node (lf 1646725) (lf 684626313432203280) (lf 1646725) (lf 1646725)) (node (lf 7583703085) (lf 16845553686) (lf 7583703085) (lf 7583703085)) (node (lf 6510288921) (lf 140750642249760) (lf 6510288921) (lf 6510288921)) (lf 7986815065)) (node (node (lf 10035244966473436872716) (lf 6715398552731947221016) (lf 10035244966473436872716) (lf 10035244966473436872716)) (node (lf 466999) (lf 1130538759554515012) (lf 466999) (lf 466999)) (node (lf 141302345474265) (lf 1044936275599491120) (lf 141302345474265) (lf 141302345474265)) (lf 3473695)) (node (node (lf 14563877015) (lf 116559910174766) (lf 14563877015) (lf 14563877015)) (node (lf 117111747322053) (lf 8707691942095406694412) (lf 117111747322053) (lf 117111747322053)) (node (lf 1908841) (lf 9003056051943247773766) (lf 1908841) (lf 1908841)) (lf 3408225)) (node (node (lf 15503581351) (lf 783720898934194220) (lf 15503581351) (lf 15503581351)) (node (lf 100949364644899552838074382) (lf 135249863294996) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (lf 131957436268774) (lf 13087637548)))) (node (node (node (node (lf 1335435) (lf 1335382) (lf 1335435) (lf 1335435)) (node (lf 8633859947400709554314) (lf 1080959575597432878) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 119311307530389) (lf 7969885235038023893014) (lf 119311307530389) (lf 119311307530389)) (lf 140753663541484)) (node (node (lf 9887797121270128132100) (lf 7822131135164449013776) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 64324987297813) (lf 16845668388) (lf 64324987297813) (lf 64324987297813)) (node (lf 2056413) (lf 140753058463776) (lf 2056413) (lf 2056413)) (lf 141304224719037)) (node (node (lf 117110136316053) (lf 900803494129762328) (lf 117110136316053) (lf 117110136316053)) (node (lf 1564851) (lf 15838961772) (lf 1564851) (lf 1564851)) (node (lf 1990851) (lf 1071975465952673840) (lf 1990851) (lf 1990851)) (lf 3211569)) (node (node (lf 999886538786652302) (lf 131953610063926) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 1646665) (lf 9529720846) (lf 1646665) (lf 1646665)) (node (lf 16040943819) (lf 135256305746036) (lf 16040943819) (lf 16040943819)) (lf 3482023))) (node (node (node (lf 10000375941) (lf 1080953531370700830) (lf 10000375941) (lf 10000375941)) (node (lf 1062952877763674276) (lf 1008922871206690900) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 48934106488855) (lf 1044926379994693664) (lf 48934106488855) (lf 48934106488855)) (lf 139104664576213)) (node (node (lf 17043571204107) (lf 1008885487811280912) (lf 17043571204107) (lf 17043571204107)) (node (lf 31339772698647) (lf 108862053597232) (lf 31339772698647) (lf 31339772698647)) (node (lf 6241820749) (lf 127554355527716) (lf 6241820749) (lf 6241820749)) (lf 17249042672)) (node (node (lf 100615582834835) (lf 94568603549726) (lf 100615582834835) (lf 100615582834835)) (node (lf 8389107765) (lf 1130538761970434152) (lf 8389107765) (lf 8389107765)) (node (lf 15638241445) (lf 17181376568) (lf 15638241445) (lf 15638241445)) (lf 3178821)) (node (node (lf 319523) (lf 704590) (lf 319523) (lf 319523)) (node (lf 99740291179273090748661770) (lf 130851414065166) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (lf 139104396091621) (lf 3359103))) (node (node (node (lf 10134610055) (lf 116554004594755) (lf 10134610055) (lf 10134610055)) (node (lf 131404458746023) (lf 10403037198) (lf 131404458746023) (lf 131404458746023)) (node (lf 5973401685) (lf 972878680487821344) (lf 5973401685) (lf 5973401685)) (lf 7986667575)) (node (node (lf 96217938911371) (lf 6346391613663047041048) (lf 96217938911371) (lf 96217938911371)) (node (lf 135801968320663) (lf 1130534360702631992) (lf 135801968320663) (lf 135801968320663)) (node (lf 6376054815) (lf 7969885243834116915238) (lf 6376054815) (lf 6376054815)) (lf 3211535)) (node (node (lf 31338296188951) (lf 112161729380396) (lf 31338296188951) (lf 31338296188951)) (node (lf 565315) (lf 1062926485121400844) (lf 565315) (lf 565315)) (node (lf 6912794663) (lf 9076770969544670511172) (lf 6912794663) (lf 6912794663)) (lf 3424597)) (node (node (lf 12148056197) (lf 8855211861385427648542) (lf 12148056197) (lf 12148056197)) (node (lf 121509793800333) (lf 8707601874500905631764) (lf 121509793800333) (lf 121509793800333)) (lf 1957999) (lf 10200834072))) (node (node (node (lf 1646745) (lf 86871082516496) (lf 1646745) (lf 1646745)) (node (lf 3691421747) (lf 10402267168) (lf 3691421747) (lf 3691421747)) (node (lf 123709622395033) (lf 1062958370958917664) (lf 123709622395033) (lf 123709622395033)) (lf 7852597305)) (node (node (lf 1204243) (lf 7822203197156533583896) (lf 1204243) (lf 1204243)) (node (lf 3825639449) (lf 13288824902) (lf 3825639449) (lf 3825639449)) (node (lf 140752589668568) (lf 13153894448) (lf 140752589668568) (lf 140752589668568)) (lf 3195173)) (node (node (lf 119309428007061) (lf 138550143057966) (lf 119309428007061) (lf 119309428007061)) (node (lf 8412670172896167502018) (lf 108861046964236) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 13282160193960349040712) (lf 129756868477016) (lf 13282160193960349040712) (lf 13282160193960349040712)) (lf 3195235)) (node (node (lf 12416508069) (lf 819749695953223724) (lf 12416508069) (lf 12416508069)) (node (lf 5839151123) (lf 891795194289324054) (lf 5839151123) (lf 5839151123)) (lf 131957436235950) (lf 13087703092))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 13423370312) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 1515685) (lf 8265096202707324796972) (lf 1515685) (lf 1515685)) (node (lf 1744981) (lf 140747554947094) (lf 1744981) (lf 1744981)) (lf 62129856913457)) (node (node (lf 11476770955) (lf 109960827043856) (lf 11476770955) (lf 11476770955)) (node (lf 12282405043) (lf 1269792) (lf 12282405043) (lf 12282405043)) (node (lf 778333) (lf 15570108448) (lf 778333) (lf 778333)) (lf 1693418338057388088)) (node (node (lf 14161207443) (lf 6715425574329711493144) (lf 14161207443) (lf 14161207443)) (node (lf 12416622745) (lf 1130531063107223622) (lf 12416622745) (lf 12416622745)) (node (lf 1925349) (lf 1107994367903711280) (lf 1925349) (lf 1925349)) (lf 3162407)) (node (node (lf 1302683) (lf 116560312827956) (lf 1302683) (lf 1302683)) (node (lf 1630279) (lf 129751768203276) (lf 1630279) (lf 1630279)) (node (lf 16175145189) (lf 129757942218856) (lf 16175145189) (lf 16175145189)) (lf 3342697))) (node (node (node (lf 1089541) (lf 15033983072) (lf 1089541) (lf 1089541)) (node (lf 26941055082509) (lf 8265060179407863906358) (lf 26941055082509) (lf 26941055082509)) (node (lf 134704738771141) (lf 130851950936086) (lf 134704738771141) (lf 134704738771141)) (lf 16443662547)) (node (node (lf 95117487743109) (lf 8855211853688846254096) (lf 95117487743109) (lf 95117487743109)) (node (lf 134702591025301) (lf 137999849750566) (lf 134702591025301) (lf 134702591025301)) (node (lf 1826971) (lf 891802890870849572) (lf 1826971) (lf 1826971)) (lf 9445872513900345131196)) (node (node (lf 7822230218758660702340) (lf 8855355973274968883224) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 1466523) (lf 16510050422) (lf 1466523) (lf 1466523)) (node (lf 7852597349) (lf 140753461166128) (lf 7852597349) (lf 7852597349)) (lf 3424567)) (node (node (lf 2214846489) (lf 13422477384) (lf 2214846489) (lf 2214846489)) (node (lf 119310502125765) (lf 7969741115451901263886) (lf 119310502125765) (lf 119310502125765)) (node (lf 68727060930637) (lf 1153056760107286632) (lf 68727060930637) (lf 68727060930637)) (lf 3449251))) (node (node (node (lf 1105927) (lf 95668451000366) (lf 1105927) (lf 1105927)) (node (lf 1433647) (lf 1130484879725854732) (lf 1433647) (lf 1433647)) (node (lf 52232641372183) (lf 108856349163552) (lf 52232641372183) (lf 52232641372183)) (lf 139104664330421)) (node (node (lf 43432789794827) (lf 95667712540696) (lf 43432789794827) (lf 43432789794827)) (node (lf 11437512781245968695318) (lf 138004279394352) (lf 11437512781245968695318) (lf 11437512781245968695318)) (node (lf 16980386013) (lf 17181212708) (lf 16980386013) (lf 16980386013)) (lf 3162371)) (node (node (lf 100615985488007) (lf 112160789856286) (lf 100615985488007) (lf 100615985488007)) (node (lf 138551150149804) (lf 140754334695542) (lf 138551150149804) (lf 138551150149804)) (node (lf 16443547813) (lf 1153056756886061112) (lf 16443547813) (lf 16443547813)) (lf 3162439)) (node (node (lf 1400995) (lf 123159530176596) (lf 1400995) (lf 1400995)) (node (lf 42336231399437) (lf 1153052356020912142) (lf 42336231399437) (lf 42336231399437)) (lf 132507057627309) (lf 3506559))) (node (node (node (lf 13356032135) (lf 83572547584016) (lf 13356032135) (lf 13356032135)) (node (lf 1071961176664227982) (lf 10403086356) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 48934106505241) (lf 1107986671322202144) (lf 48934106505241) (lf 48934106505241)) (lf 16577872054)) (node (node (lf 783713206245908614) (lf 711652309779857432) (lf 783713206245908614) (lf 783713206245908614)) (node (lf 9076653869361651826838) (lf 891820488761327684) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1843297) (lf 130853024677926) (lf 1843297) (lf 1843297)) (lf 3162391)) (node (node (lf 48932092911641) (lf 131952938975276) (lf 48932092911641) (lf 48932092911641)) (node (lf 1630403) (lf 9002749775282748817420) (lf 1630403) (lf 1630403)) (node (lf 16577847527) (lf 130855172161606) (lf 16577847527) (lf 16577847527)) (lf 3359067)) (node (node (lf 10846928735012479320070) (lf 9297969747952281223198) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 1062970472097464460) (lf 101165002326036) (lf 1062970472097464460) (lf 1062970472097464460)) (lf 7449960495) (lf 83568655622168)))) (node (node (node (node (lf 1335429) (lf 639011) (lf 1335429) (lf 1335429)) (node (lf 1400875) (lf 819750794927980590) (lf 1400875) (lf 1400875)) (node (lf 64327403610133) (lf 972859988790083606) (lf 64327403610133) (lf 64327403610133)) (lf 1657386792662171696)) (node (node (lf 13624500363) (lf 9664380944) (lf 13624500363) (lf 13624500363)) (node (lf 16308953267) (lf 138004279394336) (lf 16308953267) (lf 16308953267)) (node (lf 778323) (lf 16509747232) (lf 778323) (lf 778323)) (lf 2056427)) (node (node (lf 83418980840614172431630340) (lf 810731501582188568) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 417835) (lf 140750776483867) (lf 417835) (lf 417835)) (node (lf 1925351) (lf 15838576688) (lf 1925351) (lf 1925351)) (lf 3309863)) (node (node (lf 18144022421519) (lf 138550545711156) (lf 18144022421519) (lf 18144022421519)) (node (lf 98531217821732469624815622) (lf 9076770938758344933388) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 1925227) (lf 17181769832) (lf 1925227) (lf 1925227)) (lf 3309933))) (node (node (node (lf 2483200005) (lf 16912769148) (lf 2483200005) (lf 2483200005)) (node (lf 90671650296583557193433100) (lf 1080963973643943990) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 9003002018649834406084) (lf 90163174998048) (lf 9003002018649834406084) (lf 9003002018649834406084)) (lf 16309182643)) (node (node (lf 774698310208405636) (lf 783705505771405328) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 9002857885867424759972) (lf 16845684774) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 2056395) (lf 101166076067876) (lf 2056395) (lf 2056395)) (lf 210014640652382)) (node (node (lf 30238650343447) (lf 1008889885857792024) (lf 30238650343447) (lf 30238650343447)) (node (lf 2056347) (lf 1130531064315183192) (lf 2056347) (lf 2056347)) (node (lf 7315693605) (lf 1153030368606601272) (lf 7315693605) (lf 7315693605)) (lf 3375425)) (node (node (lf 6509830175) (lf 13690847308) (lf 6509830175) (lf 6509830175)) (node (lf 128107668906181) (lf 107761669537806) (lf 128107668906181) (lf 128107668906181)) (lf 110016382146554406048989228) (lf 3375485))) (node (node (node (lf 2617434119) (lf 1080959579020197934) (lf 2617434119) (lf 2617434119)) (node (lf 61026184060943) (lf 10403020812) (lf 61026184060943) (lf 61026184060943)) (node (lf 103367511432038939215151126) (lf 129749620228128) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 1103514964915290292)) (node (node (lf 81604190059559036492267526) (lf 112160387203096) (lf 81604190059559036492267526) (lf 81604190059559036492267526)) (node (lf 135802102669491) (lf 17181138992) (lf 135802102669491) (lf 135802102669491)) (node (lf 1826911) (lf 101166210285606) (lf 1826911) (lf 1826911)) (lf 3293443)) (node (node (lf 819738705199775878) (lf 123155906297886) (lf 819738705199775878) (lf 819738705199775878)) (node (lf 4094042145) (lf 82472767504396) (lf 4094042145) (lf 4094042145)) (node (lf 7986815079) (lf 118760409858116) (lf 7986815079) (lf 7986815079)) (lf 3342663)) (node (node (lf 55528894341157) (lf 16107044950) (lf 55528894341157) (lf 55528894341157)) (node (lf 12249124496039062568972) (lf 828743699054985236) (lf 12249124496039062568972) (lf 12249124496039062568972)) (lf 139104127393965) (lf 13087408144))) (node (node (node (lf 1187973) (lf 6641512492847125954576) (lf 1187973) (lf 1187973)) (node (lf 3288719377) (lf 85222217744406) (lf 3288719377) (lf 3288719377)) (node (lf 5973385241) (lf 972885277557686304) (lf 5973385241) (lf 5973385241)) (lf 7986913385)) (node (node (lf 26939175854093) (lf 8264916047727113371672) (lf 26939175854093) (lf 26939175854093)) (node (lf 31339772813337) (lf 972885282054144068) (lf 31339772813337) (lf 31339772813337)) (node (lf 1585320401457315872) (lf 9076770953051996094502) (lf 1585320401457315872) (lf 1585320401457315872)) (lf 3424537)) (node (node (lf 10268893333) (lf 109962840309806) (lf 10268893333) (lf 10268893333)) (node (lf 97926681079912863791333380) (lf 972854491231944716) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 16577781927) (lf 8560262136579375169606) (lf 16577781927) (lf 16577781927)) (lf 3490139)) (node (node (lf 88859811120685952352403462) (lf 954849988193189918) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 12322920488879339946054) (lf 7969885233938512265236) (lf 12322920488879339946054) (lf 12322920488879339946054)) (lf 110620845065368920025317422) (lf 10603749406)))) (node (node (node (node (lf 1335431) (lf 14228414548) (lf 1335431) (lf 1335431)) (node (lf 15772000427) (lf 1008901980485697582) (lf 15772000427) (lf 15772000427)) (node (lf 102762974726248130400632852) (lf 9076626829067826954262) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (lf 141303419363561)) (node (node (lf 42334217674757) (lf 6420178585559972954128) (lf 42334217674757) (lf 42334217674757)) (node (lf 31339638464533) (lf 17181925408) (lf 31339638464533) (lf 31339638464533)) (node (lf 1827037) (lf 1098997064119549984) (lf 1827037) (lf 1827037)) (lf 1711436585126035516)) (node (node (lf 117110136283283) (lf 819738700300075032) (lf 117110136283283) (lf 117110136283283)) (node (lf 1548459) (lf 15570108443) (lf 1548459) (lf 1548459)) (node (lf 1990891) (lf 2097200) (lf 1990891) (lf 1990891)) (lf 3457327)) (node (node (lf 10551960965571011592206) (lf 116560447045686) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 1035937878814244998) (lf 738668406630514702) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 16040960235) (lf 17181802604) (lf 16040960235) (lf 16040960235)) (lf 3375473))) (node (node (node (lf 1220741) (lf 89620801503262) (lf 1220741) (lf 1220741)) (node (lf 130304812884133) (lf 131948912230478) (lf 130304812884133) (lf 130304812884133)) (node (lf 9003002017000365523092) (lf 140748494503968) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 8389566517)) (node (node (lf 918828891447050372) (lf 9297969740255699828752) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 9002857885867424645268) (lf 1130538757541249062) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 6510321749) (lf 7969885242734605287460) (lf 6510321749) (lf 6510321749)) (lf 210014640652382)) (node (node (lf 84022336846697872777953286) (lf 1008889885857857560) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 499757) (lf 1130533264412213352) (lf 499757) (lf 499757)) (node (lf 15906709733) (lf 130854232637496) (lf 15906709733) (lf 15906709733)) (lf 3506497)) (node (node (lf 6509830161) (lf 131955086458956) (lf 6509830161) (lf 6509830161)) (node (lf 1044953874296258756) (lf 118756785979406) (lf 1044953874296258756) (lf 1044953874296258756)) (lf 139104127639757) (lf 3473789))) (node (node (node (lf 1237127) (lf 107214464008244) (lf 1237127) (lf 1237127)) (node (lf 11142328842871013457934) (lf 85221680873486) (lf 11142328842871013457934) (lf 11142328842871013457934)) (node (lf 1777753) (lf 882806686598234144) (lf 1777753) (lf 1777753)) (lf 7986896983)) (node (node (lf 87420906365063) (lf 123155503644696) (lf 87420906365063) (lf 87420906365063)) (node (lf 100617327796375) (lf 16845832248) (lf 100617327796375) (lf 100617327796375)) (node (lf 6510338079) (lf 107763280150566) (lf 6510338079) (lf 6510338079)) (lf 3547567)) (node (node (lf 18143619768341) (lf 98967589650476) (lf 18143619768341) (lf 18143619768341)) (node (lf 175925887434784) (lf 891789696731185164) (lf 175925887434784) (lf 175925887434784)) (node (lf 7449927719) (lf 134153572876356) (lf 7449927719) (lf 7449927719)) (lf 3457359)) (node (node (lf 12148121765) (lf 138554572243056) (lf 12148121765) (lf 12148121765)) (node (lf 112713566560397) (lf 1098959680723746836) (lf 112713566560397) (lf 112713566560397)) (lf 9298240007368015970476) (lf 107212048023568))) (node (node (node (lf 1253521) (lf 8264825971336519286800) (lf 1253521) (lf 1253521)) (node (lf 7583703057) (lf 972862741730230294) (lf 7583703057) (lf 7583703057)) (node (lf 5973286937) (lf 13288128544) (lf 5973286937) (lf 5973286937)) (lf 7986815033)) (node (node (lf 1225005489071464462) (lf 7379481339386699038744) (lf 1225005489071464462) (lf 1225005489071464462)) (node (lf 3825655833) (lf 140750642962500) (lf 3825655833) (lf 3825655833)) (node (lf 123709958095064) (lf 1062950674377408560) (lf 123709958095064) (lf 123709958095064)) (lf 3490079)) (node (node (lf 119309428007063) (lf 11677646894) (lf 119309428007063) (lf 119309428007063)) (node (lf 112713432342661) (lf 9076626823570268815372) (lf 112713432342661) (lf 112713432342661)) (node (lf 7584161895) (lf 1153049061244076102) (lf 7584161895) (lf 7584161895)) (lf 3490145)) (node (node (lf 15503646887) (lf 8855220876281263800364) (lf 15503646887) (lf 15503646887)) (node (lf 1728595) (lf 9003074038853966594068) (lf 1728595) (lf 1728595)) (lf 1080995317913796782) (lf 11678277678)))) (node (node (node (node (lf 1597579) (lf 704579) (lf 1597579) (lf 1597579)) (node (lf 1417261) (lf 8264961099116549947444) (lf 1417261) (lf 1417261)) (node (lf 134704470319301) (lf 1153030366324899862) (lf 134704470319301) (lf 134704470319301)) (lf 140753663541480)) (node (node (lf 9887797121270329483268) (lf 8264852992934283558928) (lf 9887797121270329483268) (lf 9887797121270329483268)) (node (lf 93091568025198314593337380) (lf 1044925283906158628) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 1810587) (lf 140753326932000) (lf 1810587) (lf 1810587)) (lf 141304224653533)) (node (node (lf 117110136283269) (lf 9298059816646293913624) (lf 117110136283269) (lf 117110136283269)) (node (lf 1564843) (lf 16846258284) (lf 1564843) (lf 1564843)) (node (lf 1990819) (lf 1098997064119550000) (lf 1990819) (lf 1990819)) (lf 3244337)) (node (node (lf 999903581552459926) (lf 138550679928886) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 48933166964805) (lf 1062927584633028622) (lf 48933166964805) (lf 48933166964805)) (node (lf 15772246187) (lf 17181868148) (lf 15772246187) (lf 15772246187)) (lf 3252619))) (node (node (node (lf 11074117765) (lf 1080950779504255006) (lf 11074117765) (lf 11074117765)) (node (lf 1062944631225090188) (lf 9298239993616737894484) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 65426915254295) (lf 1071947978161569824) (lf 65426915254295) (lf 65426915254295)) (lf 139104664576181)) (node (node (lf 25840603766799) (lf 1080943082922950672) (lf 25840603766799) (lf 25840603766799)) (node (lf 65424767508519) (lf 138001997414448) (lf 65424767508519) (lf 65424767508519)) (node (lf 8389369941) (lf 129753378816036) (lf 8389369941) (lf 8389369941)) (lf 17249042656)) (node (node (lf 87421443301511) (lf 95668115193886) (lf 87421443301511) (lf 87421443301511)) (node (lf 8389107757) (lf 140754334580840) (lf 8389107757) (lf 8389107757)) (node (lf 16443613413) (lf 8781623057767711047736) (lf 16443613413) (lf 16443613413)) (lf 3195205)) (node (node (lf 352291) (lf 15033172046) (lf 352291) (lf 352291)) (node (lf 15772262603) (lf 135249460641806) (lf 15772262603) (lf 15772262603)) (lf 132507057823949) (lf 3383707))) (node (node (node (lf 11208351879) (lf 116561319477332) (lf 11208351879) (lf 11208351879)) (node (lf 855780147877691534) (lf 16845488142) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 48934106603545) (lf 1044936275599491104) (lf 48934106603545) (lf 48934106603545)) (lf 7986798679)) (node (node (lf 96217938911367) (lf 6420178589958019465240) (lf 96217938911367) (lf 96217938911367)) (node (lf 7010591510958326464662) (lf 1130537659237564472) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 778319) (lf 1153030367398641702) (lf 778319) (lf 778319)) (lf 3244303)) (node (node (lf 48930482233367) (lf 11543363628) (lf 48930482233367) (lf 48930482233367)) (node (lf 581699) (lf 140746883858444) (lf 581699) (lf 581699)) (node (lf 16040927463) (lf 9076843027138708570180) (lf 16040927463) (lf 16040927463)) (lf 3359063)) (node (node (lf 99517413499013) (lf 783713201815928862) (lf 99517413499013) (lf 99517413499013)) (node (lf 130305886822541) (lf 91269397528596) (lf 130305886822541) (lf 130305886822541)) (lf 7584211023) (lf 10939990040))) (node (node (node (lf 900803498022584452) (lf 94567664025616) (lf 900803498022584452) (lf 900803498022584452)) (node (lf 3557187603) (lf 16844718112) (lf 3557187603) (lf 3557187603)) (node (lf 123159866671304) (lf 1098987168514752544) (lf 123159866671304) (lf 123159866671304)) (lf 7852466233)) (node (node (lf 1543675923) (lf 783709903817916440) (lf 1543675923) (lf 1543675923)) (node (lf 466969) (lf 16845946950) (lf 466969) (lf 466969)) (node (lf 140752589652184) (lf 1098986069003108400) (lf 140752589652184) (lf 140752589652184)) (lf 3227941)) (node (node (lf 14564139161) (lf 100067638165556) (lf 14564139161) (lf 14564139161)) (node (lf 7822338331541218279556) (lf 8707754992490189996044) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 132506789404873) (lf 130856380121176) (lf 132506789404873) (lf 132506789404873)) (lf 3309923)) (node (node (lf 1368229) (lf 8264961094718503436332) (lf 1368229) (lf 1368229)) (node (lf 16309199059) (lf 10066591766) (lf 16309199059) (lf 16309199059)) (lf 131407344877742) (lf 12215148598))))) (node (node (node (node (node (lf 1106053) (lf 13691543628) (lf 1106053) (lf 1106053)) (node (lf 1908901) (lf 1080958476085805100) (lf 1908901) (lf 1908901)) (node (lf 46734814781461) (lf 90170020102166) (lf 46734814781461) (lf 46734814781461)) (lf 62129722695729)) (node (node (lf 13624254603) (lf 112159850332176) (lf 13624254603) (lf 13624254603)) (node (lf 12148170899) (lf 2056224) (lf 12148170899) (lf 12148170899)) (node (lf 761939) (lf 15838576672) (lf 761939) (lf 761939)) (lf 1693417238545760312)) (node (node (lf 7748434236364146507923) (lf 7379508360984463310872) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 101717040857240) (lf 1130534361642156102) (lf 101717040857240) (lf 101717040857240)) (node (lf 1990885) (lf 140750776483888) (lf 1990885) (lf 1990885)) (lf 3211559)) (node (node (lf 1269907) (lf 12080300084) (lf 1269907) (lf 1269907)) (node (lf 47834058006599) (lf 134149814779916) (lf 47834058006599) (lf 47834058006599)) (node (lf 15638241481) (lf 130857453863016) (lf 15638241481) (lf 15638241481)) (lf 3391851))) (node (node (node (lf 1409392645) (lf 16107462768) (lf 1409392645) (lf 1409392645)) (node (lf 59926672416805) (lf 100061330128950) (lf 59926672416805) (lf 59926672416805)) (node (lf 119311307415701) (lf 135249997512726) (lf 119311307415701) (lf 119311307415701)) (lf 16443662515)) (node (node (lf 112709673787525) (lf 6641611572038928285712) (lf 112709673787525) (lf 112709673787525)) (node (lf 134702859460773) (lf 1130504672680280102) (lf 134702859460773) (lf 134702859460773)) (node (lf 1728715) (lf 11006246948) (lf 1728715) (lf 1728715)) (lf 9445872513900345000124)) (node (node (lf 954862087250813060) (lf 9298077831044803428376) (lf 954862087250813060) (lf 954862087250813060)) (node (lf 2056371) (lf 16846340214) (lf 2056371) (lf 2056371)) (node (lf 7047258181) (lf 140753998102576) (lf 7047258181) (lf 7047258181)) (lf 3359035)) (node (node (lf 53328528793625) (lf 123158724870216) (lf 53328528793625) (lf 53328528793625)) (node (lf 13490512069) (lf 9529851918) (lf 13490512069) (lf 13490512069)) (lf 68727060930605) (lf 3539321))) (node (node (node (lf 1543626759) (lf 107214061289518) (lf 1543626759) (lf 1543626759)) (node (lf 26941189349391) (lf 85221546655756) (lf 26941189349391) (lf 26941189349391)) (node (lf 65426780905495) (lf 393248) (lf 65426780905495) (lf 65426780905495)) (lf 1135041812513980628)) (node (node (lf 25840603750407) (lf 98966247473176) (lf 25840603750407) (lf 25840603750407)) (node (lf 11437512781245968597014) (lf 130852286480432) (lf 11437512781245968597014) (lf 11437512781245968597014)) (node (lf 14832804045) (lf 8707836070477622345764) (lf 14832804045) (lf 14832804045)) (lf 3195139)) (node (node (lf 6715326495144419672198) (lf 10603839518) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 12819292335) (lf 639588115048153100) (lf 12819292335) (lf 12819292335)) (node (lf 15369543845) (lf 108864805060676) (lf 15369543845) (lf 15369543845)) (lf 3211591)) (node (node (lf 1466531) (lf 131955623329876) (lf 1466531) (lf 1466531)) (node (lf 51132458639373) (lf 1153056754067488782) (lf 51132458639373) (lf 51132458639373)) (lf 139104127590605) (lf 3539327))) (node (node (node (lf 1187975) (lf 5829855753602429288464) (lf 1187975) (lf 1187975)) (node (lf 8781505959233624260750) (lf 1130531059751780372) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 5973401625) (lf 140749836845088) (lf 5973401625) (lf 5973401625)) (lf 135805928259766)) (node (node (lf 783713206178758790) (lf 9297870665461944008728) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 9076653868811560468630) (lf 1130512371275055172) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1585320401457348696) (lf 134151559610406) (lf 1585320401457348696) (lf 1585320401457348696)) (lf 3211543)) (node (node (lf 84628054252200188107210772) (lf 138550008840236) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 1663171) (lf 828739301008605196) (lf 1663171) (lf 1663171)) (node (lf 16040911047) (lf 134153707094086) (lf 16040911047) (lf 16040911047)) (lf 3391835)) (node (node (lf 10847144912193109418018) (lf 819741999371829278) (lf 10847144912193109418018) (lf 10847144912193109418018)) (node (lf 8707854107422429315212) (lf 8707691946493453205524) (lf 8707854107422429315212) (lf 8707854107422429315212)) (lf 7449927759) (lf 107212584960024)))) (node (node (node (node (lf 1597573) (lf 1335374) (lf 1597573) (lf 1597573)) (node (lf 3154485291) (lf 819750795464851502) (lf 3154485291) (lf 3154485291)) (node (lf 51132995510293) (lf 1107967979624464406) (lf 51132995510293) (lf 51132995510293)) (lf 1657386792662138928)) (node (node (lf 7453250302387237781643) (lf 123154966773776) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 16308920467) (lf 134150821412896) (lf 16308920467) (lf 16308920467)) (node (lf 778267) (lf 2097184) (lf 778267) (lf 778267)) (lf 2072701)) (node (node (lf 10182981059645083369476) (lf 8264952076524132401176) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 1414163271698956314) (lf 140754334302278) (lf 1414163271698956314) (lf 1414163271698956314)) (node (lf 1990887) (lf 15972810800) (lf 1990887) (lf 1990887)) (lf 3326247)) (node (node (lf 86441664234464075638292494) (lf 109963377180726) (lf 86441664234464075638292494) (lf 86441664234464075638292494)) (node (lf 98531217821735768159698950) (lf 1153040261258608652) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 7449976939) (lf 130857722298476) (lf 7449976939) (lf 7449976939)) (lf 3162479))) (node (node (node (lf 4630683653) (lf 16912449603) (lf 4630683653) (lf 4630683653)) (node (lf 90673421238059478307651620) (lf 9298113886230101524552) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 8117540287063797563540) (lf 828752495148040224) (lf 8117540287063797563540) (lf 8117540287063797563540)) (lf 9224480056519836713138)) (node (node (lf 918813498284261508) (lf 8264925050528321617936) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 9002857885867424759956) (lf 1130531060959739942) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 1663131) (lf 8707691955289546227748) (lf 1663131) (lf 1663131)) (lf 25636552814)) (node (node (lf 47830836387863) (lf 1134990677303214104) (lf 47830836387863) (lf 47830836387863)) (node (lf 9224227824150015983770) (lf 1130538760896692312) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 7852564549) (lf 118759604551736) (lf 7852564549) (lf 7852564549)) (lf 3408193)) (node (node (lf 2214797329) (lf 116561923440716) (lf 2214797329) (lf 2214797329)) (node (lf 14564270277) (lf 9076680867865308987406) (lf 14564270277) (lf 14564270277)) (lf 139104396091627) (lf 3391869))) (node (node (node (lf 4764917767) (lf 1080971124630487086) (lf 4764917767) (lf 4764917767)) (node (lf 61026049810471) (lf 16845471756) (lf 61026049810471) (lf 61026049810471)) (node (lf 103367511405016791359471638) (lf 130849266073632) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (lf 1135041811574325428)) (node (node (lf 81605370723237347941498886) (lf 10201186328) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (node (lf 135802505339063) (lf 1130511270958104632) (lf 135802505339063) (lf 135802505339063)) (node (lf 6510338135) (lf 7969822193439333613606) (lf 6510338135) (lf 6510338135)) (lf 3350935)) (node (node (lf 819742003801809030) (lf 131951999451166) (lf 819742003801809030) (lf 819742003801809030)) (node (lf 3825606689) (lf 738667307118886924) (lf 3825606689) (lf 3825606689)) (node (lf 7047274567) (lf 127556503011396) (lf 7047274567) (lf 7047274567)) (lf 3293515)) (node (node (lf 10773348927599370608674) (lf 16912449622) (lf 10773348927599370608674) (lf 10773348927599370608674)) (node (lf 12249124504285601153036) (lf 882786895388737556) (lf 12249124504285601153036) (lf 12249124504285601153036)) (lf 9298240007368016167116) (lf 774708755769425936))) (node (node (node (lf 13490069637) (lf 6715299469142098378768) (lf 13490069637) (lf 13490069637)) (node (lf 7583703087) (lf 85222217875478) (lf 7583703087) (lf 7583703087)) (node (lf 6510288969) (lf 1044942872669356064) (lf 6510288969) (lf 6510288969)) (lf 7986913369)) (node (node (lf 26940249612303) (lf 8855211858086892765208) (lf 26940249612303) (lf 26940249612303)) (node (lf 3825655861) (lf 1044942876092203076) (lf 3825655861) (lf 3825655861)) (node (lf 1585320401323098144) (lf 12348489776) (lf 1585320401323098144) (lf 1585320401323098144)) (lf 3359007)) (node (node (lf 101715094462613) (lf 112161863598126) (lf 101715094462613) (lf 101715094462613)) (node (lf 97926681115941660810297348) (lf 1098955282677366796) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 15503777959) (lf 9076770970644182138950) (lf 15503777959) (lf 15503777959)) (lf 3318163)) (node (node (lf 12282355879) (lf 9298113863140357341214) (lf 12282355879) (lf 12282355879)) (node (lf 12322848423038629232654) (lf 127553281785876) (lf 12322848423038629232654) (lf 12322848423038629232654)) (lf 132507192090799) (lf 13087522846)))) (node (node (node (node (lf 1597575) (lf 14227767363) (lf 1597575) (lf 1597575)) (node (lf 11745452171) (lf 1080959575597367342) (lf 11745452171) (lf 11745452171)) (node (lf 119311307530437) (lf 107762206408726) (lf 119311307530437) (lf 119311307530437)) (lf 141303419347177)) (node (node (lf 9887797105876965343236) (lf 7379409277394614468624) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 64325255864357) (lf 11006148635) (lf 64325255864357) (lf 64325255864357)) (node (lf 1810643) (lf 140751984590880) (lf 1810643) (lf 1810643)) (lf 14020088509751603462204)) (node (node (lf 99516071190661) (lf 8264961083723387158552) (lf 99516071190661) (lf 99516071190661)) (node (lf 1548443) (lf 15570526312) (lf 1548443) (lf 1548443)) (node (lf 1925315) (lf 1044953867785797680) (lf 1925315) (lf 1925315)) (lf 3522863)) (node (node (lf 105014031999119) (lf 12214517814) (lf 105014031999119) (lf 105014031999119)) (node (lf 1035937878814244998) (lf 747675606019473422) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 15906726091) (lf 134156391448686) (lf 15906726091) (lf 15906726091)) (lf 3408241))) (node (node (node (lf 1351813) (lf 86866653634590) (lf 1351813) (lf 1351813)) (node (lf 130303739076749) (lf 138546787303502) (lf 130303739076749) (lf 130303739076749)) (node (lf 9003002018649834291348) (lf 91262686642208) (lf 9003002018649834291348) (lf 9003002018649834291348)) (lf 7852433461)) (node (node (lf 918828891648401540) (lf 8264961079325340647440) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 1499191) (lf 138001057775664) (lf 1499191) (lf 1499191)) (node (lf 6510321741) (lf 8707755005684329529380) (lf 6510321741) (lf 6510321741)) (lf 141304224686305)) (node (node (lf 84023517546404981246148614) (lf 1080947480969527320) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 1024061) (lf 1130534363923857512) (lf 1024061) (lf 1024061)) (node (lf 16443580645) (lf 134152767569976) (lf 16443580645) (lf 16443580645)) (lf 3522881)) (node (node (lf 10625756950164884619280) (lf 138552156323916) (lf 10625756950164884619280) (lf 10625756950164884619280)) (node (lf 1663051) (lf 127552879132686) (lf 1663051) (lf 1663051)) (lf 139104127639725) (lf 3506557))) (node (node (node (lf 1368199) (lf 107214598225974) (lf 1368199) (lf 1368199)) (node (lf 11142328842871013425166) (lf 747682759824424974) (lf 11142328842871013425166) (lf 11142328842871013425166)) (node (lf 53332287348821) (lf 891813885987192864) (lf 53332287348821) (lf 53332287348821)) (lf 974935)) (node (node (lf 96216999387271) (lf 131951596797976) (lf 96216999387271) (lf 96216999387271)) (node (lf 135801968418983) (lf 1130522266074546232) (lf 135801968418983) (lf 135801968418983)) (node (lf 6376054863) (lf 7969876236634862157862) (lf 6376054863) (lf 6376054863)) (lf 3195149)) (node (node (lf 31337759301653) (lf 100067101294636) (lf 31337759301653) (lf 31337759301653)) (node (lf 175925887369248) (lf 9395503116) (lf 175925887369248) (lf 175925887369248)) (node (lf 7986798663) (lf 135253084520516) (lf 7986798663) (lf 7986798663)) (lf 3539279)) (node (node (lf 11611185285) (lf 6420241643651337650206) (lf 11611185285) (lf 11611185285)) (node (lf 130305886871693) (lf 140747420729364) (lf 130305886871693) (lf 130305886871693)) (lf 9298226494919463764140) (lf 1080953530431176720))) (node (node (node (lf 13490135185) (lf 8855121781696298680336) (lf 13490135185) (lf 13490135185)) (node (lf 11216124826914795126800) (lf 1130531059885998102) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 123709622493385) (lf 972886377069330464) (lf 123709622493385) (lf 123709622493385)) (lf 7986683961)) (node (node (lf 9731956877) (lf 7527055291976643887128) (lf 9731956877) (lf 9731956877)) (node (lf 3825639449) (lf 140754334285892) (lf 3825639449) (lf 3825639449)) (node (lf 1153045214564942040) (lf 1107986671322202160) (lf 1153045214564942040) (lf 1153045214564942040)) (lf 3178785)) (node (node (lf 12416393365) (lf 123156980039726) (lf 12416393365) (lf 12416393365)) (node (lf 125908377247941) (lf 107761535320076) (lf 125908377247941) (lf 125908377247941)) (node (lf 7047258185) (lf 1153056757825585222) (lf 7047258185) (lf 7047258185)) (lf 3514795)) (node (node (lf 100617059360903) (lf 810742496698466348) (lf 100617059360903) (lf 100617059360903)) (node (lf 5839167571) (lf 82466593570838) (lf 5839167571) (lf 5839167571)) (lf 1080995317913796782) (lf 13087653934)))) (node (node (node (node (lf 1335443) (lf 1597526) (lf 1335443) (lf 1335443)) (node (lf 26941055131685) (lf 1008905279020580916) (lf 26941055131685) (lf 26941055131685)) (node (lf 121510599237829) (lf 118757322850326) (lf 121510599237829) (lf 121510599237829)) (lf 140753663525096)) (node (node (lf 95117487743115) (lf 9297870661063897497616) (lf 95117487743115) (lf 95117487743115)) (node (lf 134702591025331) (lf 1130533259848810532) (lf 134702591025331) (lf 134702591025331)) (node (lf 1827027) (lf 140753461166112) (lf 1827027) (lf 1827027)) (lf 141304224653501)) (node (node (lf 810731505810817156) (lf 918817892102406168) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 1564827) (lf 15973179502) (lf 1564827) (lf 1564827)) (node (lf 8929278100447367282850) (lf 1108004263508508720) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3195187)) (node (node (lf 999903581552459918) (lf 112163608428616) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 57729259987013) (lf 1071934784021987342) (lf 57729259987013) (lf 57729259987013)) (node (lf 9224444023324234301610) (lf 17181884534) (lf 9224444023324234301610) (lf 9224444023324234301610)) (lf 3375481))) (node (node (node (lf 13221601413) (lf 783720904101576748) (lf 13221601413) (lf 13221601413)) (node (lf 1062952877763674252) (lf 1080987063388209238) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 65426781003847) (lf 140748628738080) (lf 65426781003847) (lf 65426781003847)) (lf 134706483601589)) (node (node (lf 43432789811215) (lf 9298113855443775946768) (lf 43432789811215) (lf 43432789811215)) (node (lf 65424767508503) (lf 1269808) (lf 65424767508503) (lf 65424767508503)) (node (lf 8389369933) (lf 130852890460196) (lf 8389369933) (lf 8389369933)) (lf 141304157569248)) (node (node (lf 100615985504407) (lf 98966650126366) (lf 100615985504407) (lf 100615985504407)) (node (lf 12685058221) (lf 1130537662727225452) (lf 12685058221) (lf 12685058221)) (node (lf 15906676933) (lf 9076770962947600744504) (lf 15906676933) (lf 15906676933)) (lf 3260741)) (node (node (lf 417827) (lf 16107044942) (lf 417827) (lf 417827)) (node (lf 13758980235) (lf 8781623034677966864398) (lf 13758980235) (lf 13758980235)) (lf 132507057823917) (lf 3408255))) (node (node (node (lf 13355835527) (lf 1008922877850550356) (lf 13355835527) (lf 13355835527)) (node (lf 1071961176664260774) (lf 1071941932995690510) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 6510288983) (lf 1062950674377408544) (lf 6510288983) (lf 6510288983)) (lf 7986667575)) (node (node (lf 711647915559436422) (lf 7526983234382605828120) (lf 711647915559436422) (lf 711647915559436422)) (node (lf 9076653869361651925158) (lf 1130538758749208632) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 6375989279) (lf 118758396592166) (lf 6375989279) (lf 6375989279)) (lf 3457297)) (node (node (lf 48932092846103) (lf 116559775957036) (lf 48932092846103) (lf 48932092846103)) (node (lf 614467) (lf 6789140486433576091660) (lf 614467) (lf 614467)) (node (lf 16577798375) (lf 118760544075846) (lf 16577798375) (lf 16577798375)) (lf 3424599)) (node (node (lf 125906229502117) (lf 8264925058224903012382) (lf 125906229502117) (lf 125906229502117)) (node (lf 1062970472097464516) (lf 7969741118750436147220) (lf 1062970472097464516) (lf 1062970472097464516)) (lf 7584210991) (lf 13087473688))) (node (node (node (lf 1138699) (lf 95667175669776) (lf 1138699) (lf 1138699)) (node (lf 7717953587) (lf 107762541953056) (lf 7717953587) (lf 7717953587)) (node (lf 123159866671256) (lf 1107994367903711264) (lf 123159866671256) (lf 123159866671256)) (lf 7047159865)) (node (node (lf 3422740499) (lf 8264925054926368129048) (lf 3422740499) (lf 3422740499)) (node (lf 12416639157) (lf 972886381565771846) (lf 12416639157) (lf 12416639157)) (node (lf 876647) (lf 13288128560) (lf 876647) (lf 876647)) (lf 3260709)) (node (node (lf 972878684850667668) (lf 109963242962996) (lf 972878684850667668) (lf 972878684850667668)) (node (lf 8412634141899923931268) (lf 9076689873965052117004) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 16175145191) (lf 134154915053656) (lf 16175145191) (lf 16175145191)) (lf 3178857)) (node (node (lf 15637733541) (lf 8265060173910305767468) (lf 15637733541) (lf 15637733541)) (node (lf 14295916691) (lf 972859988789952534) (lf 14295916691) (lf 14295916691)) (lf 1974385) (lf 13087719478))))))
set_option maxRecDepth 524288 in
private def p25732 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x492785c76f0e193c2625083de9e0f06ec1cf835b0af617fc3008cbf1e0a1c1c38787ab0e561dec39e874d06da0e5c2d18cc30a02159431086609e0b06ec0f58efb03d20adc66182450aca386c28a85f48cd715943358f038a2a17f2780c24b03d13bfe28a86469c9f01947274efd8a8610947524de186c6378277dc2c10f393be633f8679195a0a94660474985621d221cbc557088e0e32172c56b00b20e5a171c2e306360b9277bc03301ee02c277ac647051217623cec1bb07211b763ce86dc9d03001c0a443918aa201340f542b586ca0e42158c7910dd1053e15a83130561052e0a7801302952f4e26a8e8097932f245e98c5b02ae2ffa5e4cef5179a057c5e44ef582c605645fc464f8202047a325c4c108ee13d22ecc64f0a0e192a2eac5d90a0a1752779c4c51de31adc27c47118f361c42777c6bb09f53bb62a381e085b70b6c169820a9dd7020c0564ee98c461922773c4c50d753b9616782cd065d3b8e1a382dc9dc314740114edf8202052276ec5030a0a17d276dcd311a6a18046994ed988d2234276bc09313653b267648d891af219f46984ec99d9235fc33d8d2e9d9319fc33c8d3696933b245a480f1174d3b5604180e08163020c05846698d121af2332c6650a1e19a227ecd0d1a1e180468544fb89fa125427d4ed3858a3b463e087258f4a1c92767c23b0486084c0574e7d836a39f2766c4e309e93b2e0d781a911813b2607780eb16d53b1e04180ae9d8b06240574ec387fa18ba760c08301bd3afe0e2821300453af615e81ea9d77156c75cc35d07153ade2b385f29d6b0d74028838c9d670a141974eb1838615a428f4eaf820a100a45fc8bf116a18cc45948bf8c6a18dc45f471d8f3a1c72756c57b03d237743bf4eab8f521c625c3c0f1170d1eee3dd87bd0eb13aa6009801901bd3a9e20987b30eb71e943ad4ea586c60ebc01c83809d47147c345862909613a861ae81bb0e0a1d140f5865b07193a7e3d987a38d061b4636887a28d230cdc3484e9d86b60db274dc7a90e8907460dc81d09d33250c0d288ca9d2f015403e4e9584ba17da749c55d0b151896345862509613a465ab80ed17353a3e32286a6816f040409040b38166002405b4de586923792740ce8109d13a360c0812d03213a2e0c080cb03253a26320863b0a3d3a1e32b86ac9d0b0cf42d586949d0713ac740c35707a31dd43bb8734833b06140ce43cd879a12241e84e7f889a38dc37841a391ae068c4a74e7d835e2352354c4cb0d51049e34486a70d52188c29e851e8247048c00581268d93001436486c69cf7166c1e04e7980c6391a73bc4eb1ceb1acc739cdb50ee11bb63d286ec9ce314e41bd4e6f8a520742736c56b0c460b4c3334e6b851a0cba668c4c707c9333e667867319a133b633f867519d939a614282de9ccf0cdc1ab4e659cca34bc69886731a7139967328d790cee362a732c67f0cea3602731c019029139861a0834303c1397e080814c9cbb0d8c0e080430045298610882388f1f1ea43c74a5f94c2297c2584e5b8a8e010c1bf47418ede1d0237dc7ab0df51c0e31186668d9f1b3c381408f8312023a72cc08b01bd395e1b283929cab0d941ca4e538ace15bc12f4e4f86ca393a726c1d700451bbe72686ee9ba7176c13147559ba61d52728c5950be5393e2b783949c9b1ef43b84119822604640114e4b8422098a724c4c7085d391e2b5839986ca0e62722c56f07311b663ce86d88e7f1cfc371c7910dc51e2e3ce878a9c87188c3234e4189860f8271fc4c5068238f634486a89c771eac39e475d8f7a1d72369c6d30ea938e63d787728ec71ddc3b14e378da21d7a380c7410ede1c0271ac73d0f561e02719c1850312037a718c63506761a4a717c5950ba118363ca860c8e431eec3de87209c5b084412f4e2b8abe162a714c2110b96076411d4e278a06198a712ce250cf219ec62d4e2598ba19f46484e2398c6325433f8c989c43143c28a85f29c3f140c28285f29c3b13746e34e1b8aca198a70cc5dd1c2a183e30787958f761ef43ca47998da61e6270bcdb50f59385626e85dd0d59384e17382678646099a708c1c5038e0cba707ce0b06a93836108823e9c1736b43594db18bba36c2704c3bf0961381e18a825e9c0b1a241a185cd0d55380e337866d1921380602d80de9bff22e41aa4dfd8da61b7c0794dfb91720d4a6fcc1d5067e08e20cfc0dd033d37de1b38369096137d61fb844c9be7018c1ca4df1850a37b26f7c337135537b6108833f065d37ae17c863506a61a4445cc7af0e5d225e45c80cb112d37a646581af1109379e13d82c49bcb061409f819c9bc714dc2c54de18a860e026efc6f91bbb1ea43824dd9819637626edc6b10bf736b41ac45f98bf214342fd4dd98bc22e7a072c0bf1b71038e071801101c91cde3e383530dab1b5439b47178daa1c5a6ebc5df0cb21aba6eac4dd0d65374e3cd87c29ba31acc6e7c2551b9b1f0c38ac79b0e29372e2ef8dc989c21aca6e3c5dd0d651c4e3de87129b8b04040114dc3830a067a3cbc60d0d2a1e5c3d7c7b10f5d370602980de9b7f060413a8357032636f63968dbb8f7a1bba6dcc4df0302177435981931b6f1f1437ac7770de936d63de87ba9b670cfc11d4db189ba1acc6d7c3571b5b1eec3de872c9b5713442754da9830213540c844ef877a0f7a276c4ef090a13b26d3c2f106b1) (q (ReplayFast.packedGroup 6 0x90e1608057180e090c0278cb30ade395465d836f195a301c121804f19660ea43a6424386de0b0402b80c5059a15bc79f423d847a0c54121436f84020b066038ca1009a031465d8551037618041cd83a71962149c1608ca706de0e4465f870f0ace1cac1c542c1980e328402680c50b1a32e415b82c1198615ac7ab462180b20e62300c04d018a163465c80591caa32ec2b58f548b1b0134062841f8752101e02c8e56859b0b34780436d803202b2166c0c51976107c0f58cc30a9a0db465f82cd19420dbc653436d87520bd602c82e58ace3952166c3a91c9d07ae1d4815986ca0b92062ccbb1966056406283a1073e32e46588efd198219ec336858d195903160ac8cbb018a32b40f58cb90ce616320f5cca702b2031465682cd17b2107c65d8cb30a9e0d740f58cc30cda33146608efd196200bc17a8ca106de3a8465f87a90e761dfc1b68f410af60f0c65e85ff1e890e5e2ca85ce85eb031438241eb818a32b47a58158818b056409480c5197632cc2a78a970cfe19ec33a82f51972330420f8efd19621c0c65081eb1e2a101c5ec4159818a301c79a8ca7018a054c6598cbb02b20e6c1d0839f0d8e32e20accc07196632ec73b8ca1072e330c30085210a4a149c0ac8cc1196232e421586231df21932300ccb319760e5c66180c50a9e0d741b78cbf0aca1884395870f1e2a04c41c6874b0ede1e0c3004705840232b2374c53f1e411b961a38df0883f32ec292852719823bf465840c5996632ec0628cb9074219fc3398cad198608046508f1f0cc903160628cb3197605e420f839b073e1b1e65884270901107e0628159196639dc65081eb195a0b3460383971986107c3d4877f194e180665d854f06de15ec65f85ff0aca3c14310872b0e1d107e0f58cad059a301c1cb8cc30e0a3d6c65d42cd82f200d465d805502023c34660866d19860b4c0b741eb82b232ec2a7867b0cea33046618cc50852188c7ac8cbd03d6301c795870f0e561e142bd86010caa32fa0f5c15902f232ec2a78055020207ac32a87a9197e1dfc7a141eb83761c1479981ea83db0efc1f24159997614842938f1c818b32ec6598bd91e5a03143398cc30cca32ec1d0854f06ba0adc1698c07087605643a4838c818b39dc6508f2d196632ec65c80c507360e7c6588cbb1dfa3304662866d198600e41b1817d17b22a6c54c8f4b180e03f433282b7059a1e7438587910dd204d42408483083e105c27884b1020e30c40c68ba100a6022c011851d0a261982062cf2d197239dc6508bd9196607b40628c068cab159433040c59976153c1cb8ca719860314660852506de32fc2b286210e561c3c7ad46219976153c1c5c7851d7903161cb8cc301fa32ec2a78efd0c4632c4293802f018a0adc798836f83760e2a062ccbb0a4e0e5c661854f06ba1e7406287071e0e1eac65e873d0a7a33141b784051e3107b65ec8129197607b47a6458d9e96330a1c5c24b0c0a3ab20f6cca7197206ec65d854f06ba3bf46588527005e07b41c687470e961eac3b7877b0e7a1e0c1b7857b080a181c6628cbd0b1a14f434c86210c8d07b60dd81ed1e2a0adc32d8f0e83db32e477e8cb1005e32ec293854f152e1c1c38784070f561cac32a877b0e7a1e142c68cc4818b06ec65d854f06ba1e043bf87ab0f521b1c37287050e8a001409a81ed0716030c12280c500a62e8273bc2011e591d7e04580e08e9b19fc65c440f89a639da203c02f06ba1c1c38787ab0e561cf43a6836d06de0e341c5840f080e135c1dc84930ebe1132381ccbb1e9232ec2b982db0ada1c0a75ecebd0af53d0e300857a9e033c0465c4eaf8c4a3abc25845a3837609440f4458d99760d6c293836d0a0215ec1e1858d0bfe168c65e853d1e853d861ad836e9ebf06ec0f54f2b837615447954f5d86820cba7adc3ab0f391c0e65d867b0e053d6629e8f189eaf32ec33c87038e063302780cf0119753d563398cc29e0319fc65647a583763c023afc75f0f4a1da27a9c5511e213d4602f83989e9f149c2a586050af53d366608f4b0cda330a7a5c2d30cc93d2633a8cc29d7b32ec2ff86070c0a3af465e4f478ada1982722c36500ca39127a2c53d0b2a3d0e34c85ce9e83181c2bd415981fa056409b4f3f8736395279ec41b096137ce1b28df29e77131c21847898f561e2279cc2290a560f247934f299d5609da0bac1751e513cde21284808e4f1ef4393830e9e3b3c747528cb09e2306ec7884299853210440864eb98aa60fac75c4437806a01f21d5c2b70cc90e561b2856107560e52219c433092e10da2abc0510aad32ee65d82091e593cd65ec815518610e061b183809e670adc0a64eab9d561c12798ce1b197d3cbe2af8f169e5b30c4656834f194d3cae15d81ea9e430d8c01f8f209e3b109c2148f1d19613ca6169814a8aaf155c785855983761562793c58f0b593c961ff84b09e4714442898022872f0d7416083971e2a3c2e785874a9e430f741bf43db87b60f542584f1f8ab60d7415b82d31e2a301c387843b0e561d341c64f1d8a5e330216cc6990d750b5e16b82d9065d3af67288cbe9cbf1eac3bd85008ab3156475e416f82de397a78dceff0b9d3c6631186990c8d3c5e31186609e2b06ec2ad81ea818b04d4002818b00fe03140738ba09e2715742fe4f11849207a22abc35d0aae10e41c64f0f8cca330a786c429054a) (ReplayFast.packedGroup 6 0x3f862cb83c084cb1b1c2584231866a09a4118426184ca0c741304231841e08c27efc5a11c793f762e083de9fb7136c7bb4fd987ee1ca27ebc1ef05c53f561a381ef0486097a7e6c5a71f993dbe3588f1d1edd3f4e1398fd18b5218327b7c2f91edd1d6e32b875a9f9f1cb46da8e1d13413f36139860c9f9717ac12a4fc99b5a1ac2517c6350c6e28ba7e3c5eb1b9e1ad27e2c4b91c613f0e20a87b28e2f095438b83f09f8312fc34a4fbf8c52100a7decdb51b8e26827ddc6831f733c743584ed19da21ad27dbcdb70329374e05c8dd29f6b07bc12f4fb3896a11a42734e85897e3a127d8c3b9079d1d6e1fb845b089918362ee84dd0c1910563ad84149f5f07dc7714fad8b7e16cc28f4fab89b23dda74cce9912853ea63b1844c9f4f075414382aa9f4b36d47d1c4d31e151eee1fb845b0cae10543dd86b09f43136c6da8f769ebb0d0c7ae4f9f898613d27cbc0a51f2d371e26f8dc69f3b0a147b64f9b8ac6162a7ccc5df0d653e5e04f80229f2b01d44424f93815217347b24f9189420f927c7c26f06a53dfe29f83809d333dfc74c4f8d89c23c2a77cc4bd0d063be43494f8b86a63e26787872c9f0f0d4c45cc8b90d293dfe03a8f7e9f0b17743064f83894e0f923cac4c50c0118263ca86089f031c943784f5d898a3d727bfc1a911093df61ff81068f4f1b543d34f5d8d6e3d727bdc6b709f53de63d786929eef195c3584f758f5a38c27b9c1d51ee21a6411d4f7183aa0ab27b7c6370d053db60ea82aa9ed7075411d4a238cae19645114f698cb211543414f6787720fc27b2ca9707c93d8e08d82ae9ebb170c71e4f5b8f6e3d663a684e69eaf196478f8f0a9eab1714054823e9ea712f47184f4d8bba2682306c60d0d653d262718de49e0b0d2c7824f4588be13b27a1c6b11b6e064a7a0c75507d93cfe26e8f3d87723cca79cc5eb0d653cd6286858a9e573cac4df4f338d661d541f8408d847e02342ce83c09e630acc191823a9e5b12f431986929e5717ac4bc4f219c2e1a4a78fc6831e3b1b443e04419883212c278cc38708a13c5632f86b09e1f36d47854f0d89ba3c2e32c86b09e0f127c2164f0581b21dd2780c0d904c51c5e38b87569df31b443d947638ec61f12776c6510d613b7e1e084b0808310c421680410dad3b0e094865105c13af60f7825c80c7018c72b4ebb8a66398275cc16d1dbd3abe439886b0196219a6e2c05b1b893ab62ad81e89d43193432382851eb93a3e02f82e4980f10446034e778a8e39da745c03f06f93a1e2948e608d8f021c3634e7b8a52152c3028e051cc139de0218380821b04340e947ab80821eaa3a2c3cf0e921d123d2c5550f4939c614b853103a539be1de859e87d30a14170410d87d20432736c1731d2d38d674e8e350af53986014822503a1396e017829503a5389602682bb1ebd388e19f8e0c9c2702a41f14e058df61e042bd4df1898210bc6f3c49f09e936fe3a186cf03a52a6e2ae8a9a9b5300dc11e4ced863a08fa1cac05907290fa637186fe87c70f8c24c83e8999f171430c4cb9880218ac083442388463cf2119c2330b3232e2662c4e90d961dca661c2850555330610c851e997f041c0114cbd8cae24aa65dc50d0b9d32e6042821a996713142b742cb85960532658c567073132b6260842e994f130c1ef4ca1822a041a618c6230ca9301e2978f60819f0c441734005800a033a5ecc03917a714e41bf4ba1894213e254dc6150b151b761458106800b1b740024a9989860f8454bc4a109e91ef61398db08f63138c0cd46c981fa009c04086c88f5710ac6f047a9877e023a3cdc3471c251e46366870c8f0f021c1ea86c68f0b117c239891a8f0701247a947038a4e15ea36dc7031e161caa36bc53f06fd025e04b86d70db51df670f8e928ef7388432a477786921dd62718dc28edf37dc757476d835a2f4a3b5c1a91b7d148e2918f408ed333b466747679c4a388a3b2c6031e711d4e0dc8e6e8ea31a24747474f89b23a1a0c9c1810325073e0dc81ce83a706e40e9437186b60dc239cc2eb1bcd06560c08194832306040c8418f8302063a0f2c1bb03c90e361ae838c83d306ec0f441e78376079a0cfc34b033d0e3e1ae838e8dc31ce4370471f8eee1c7a3a6c7770ee90eee3b783ba8d9b1dbc366474b8ede1d2a3a4c79b0ea51b7e3cd86de8b271ec42c946cb8f621b2a187c7b1061d1d1e3d887508e531ef439447238f7a1c8a141c7ab05051b5e3d586d68d8b1ea436245938f0e164a280c77d0a01124e3b484928e8b1dac24947298eca124a38fc76d09251b2e3b3849287771d3c1dd430f8e520c3a141c71f0505001636580048d8b1b1400246cd8d9a001239ec04b1d711cae0288f148e1f070477647058d163b0a381c0511d751b1e1b38e7a8d531a2435446ab89be3a2a353c1c11cc11a961b18e70820f061c083462f8d1618ba10dc1c504350f061b383c08d4706b46d441e1838207821bec36306f90e0e1b183828b3f1a342cf46018d121a9a2c6c6890d4915be34486a288070da4201419b830a066a0d0c185034106660c2819887271a24355437f86c60dfa1bdc36306f50e462b58df287170d8c72d436f89963812121c323063a0b7a062c243196603140288e7719410b0609c80228487090c02a8365058232e41d48392859b17fc2f942c1848632ec33f86730cf232b46618e6d1981))) (q (q (ReplayFast.packedGroup 6 0x2a7626d812f03212a062748a7f9ce61ac253ac3471d7929c609f834905b9299619183131ed5296e19b8f2c94b30c7418885c5047d29362e686a887b30f4c1ec84b0915b0154080816d029922a60c3818920511f4629e8f1a8d930a6c0e945cb80b6039a032c0532041011658d86c9008a0194033839b203e1e3479186e91caa2bec574839d162103ae53f8a89073a2a02032c045030a01e4806404580ca1e3480f8b1b1d3a01141cd8ec507ba0624056821d07862ba453780c480cb01ac022c6c9008a1e34075831f00ae0ca4029825d14b201540c288a9115a22540348a7510d5011680f86c9163606240568e9d0dd208740328f23008a016402b80c50b961f442ae8ab08b970624056821d1d8a0f0c5378ae880cb2c6c80f8189015a3b142e586e91d3a40bc3648187094a127452d8a651dc201f4538836500ca008c105830509ea19245268a8f151619e45444a719d8a2c6c0c480ad043a0f0c74e86c90fa2301c54e8aef14df14cc5634a65a03e3b1458d8189015a16e410e8ae1008a015c0298e951561296e58d901f15c23b140c480ad0b96162a52bc53300622aea526cae510411b2636480590752407c7c6489780fa05f410546c994ae29bc58d81850d921e34374900d15f60e7c57446c995f6014c52d8a6f14ae2afc18f80570652014c12e8055008a407c58d8189030a1b2444b806701d61ba405680af1d3a2ba410e83c315991b261ae8b1b073e2ba45558a710a7e3a9437481bb0f06109c52687070d92299244bc067112e22a252bca57162d29be52b83af203e2c5c749807914dd3a760c48e9c94df2c6c0c48a6f1d3b08dc0564e9394de0e6c03c8c07831202bc1e180ad043a2ba4566c527018a2b1e0188e9c9577301c14d8dbe94df01ac3c64a59a04a2afa52bc3b3163614d45668f9b159a2c6c29a8e93159a2c6c29a8329063e097c52c8a6f00a6295c55d8ac700ce03ac194831711422c7e1038238958f03ac10e806720252aee537800703122aec10e806701592aee58d8a6f000e0114374806715632c6c0c480ad046e03145748aa3163e1be2551c0310a660742537c78d00662c6c566853514dd2966194831f04be2aec5518ab114b21e340198a6f9e46162a52ccabb00a22b1c0c2805300aa29648138a6f07d6094438689dd0e9601a41c7812f11f12b860c480ad0b8a02ba566cb1b0c2e08245708acc9d2b0ca418f8e94a05f062405785cd01592ac62a9855b15613a7674e870103a140b60d688c0963f377458f4e5b8a66396a815c88102162192814c1c1007a008a813c5550f4a07a41288a58a04b2aac1248a5aa04706b44124ae5836a2b92810c0f70f19407e00380330f1940767658864821b14c414d810ca0370ca418b8189015e02cc01e823aa00b00ec0564fff884a1932032c1870312070c0328022895f12bc24e8189016602b401f83de9f1b3c8c72a4e7b89c2064a595c0e901c52b960c28ae4963f2afc58f87a515552c966de835496071f740d9882095ff1cbc1a84aed8e221cca53ac465025e29d2572c87b035a223a569c4e11f1a36dc7464a559d0e292e8028276948f180c521c24b1e521e92076c2290c0e09da075c0ed0f1a290c52580eb00a62962521c0f101de014c52140ed8f1a29ec52380ed00a629523e8cad30fa20e7c1d18afe95a72b9457783a115d91f46581839d16551e363e8878d04062c5a3c6c7d1038639745748527149a1e345928595095e12741f08abf0652061c18b8189040207f411c901b018a398437d878115a6008c1b2850915f6174c1cf854f0bfe1c0a569c0c515a60c5c192803514ca0aac14a8954964b1f440e18e5d157e3ffc10081fd149a2ba458f8b1715a6031473d83a3073e2c4457d81eb0cea2c9280dca4d203308940624fff84061f42570cae1152539760c3818906c600e401147d380f23a623e8c18703121f4c57d83650fa2070401b80228fa33ffc5268abf1c66296c07687d08fa7293455f87d301e22a123e9ce5d0fa5405e21a8411103139760c38189150a3ffc72e8ae9030a405a7ffca4d157e0ca40c38317031208e4062822500da3ffa80bc20700f22c5c1cf8e988fa738cc3e8caab149a2afc1948187062e0c7c0c4825d14b609243e987d1004600dc11c80c5044a228280ac2390ba92b861a78ae0a027404c452c26904de2292809c8a104e622c279ac5351e6a174a808cddf0f49403e29a8e92a01b3a64542500b8c26159472850098b2a3ac2803c2d10cc53b860c381890a363b82800c2b70e553c8e0c381891e45297e28685d68f1b2afc1f3cb1b062e0ca411f9001149a08a401c83e714fe03c4036887c87cf1274257803907ce297a3a0c78d0e823a72802c6fb0e35400e3a587929fcf13547f34a5f84520f244ad4a5794ae09341248ab094af12bc252849d0956295c1258a5ea0032afc58d900104522932800c317065208fc0c381891fff1fc43f980229c0b38143a9475189920d043a845bd8b6216f428f4ffd83e615c27fdc68d0b3612c27fcc1c5038609727fbc1b310c93fd61b1836707bd3ec625b8fb08b5f16ec2d7851e9fe718f4321851e9fe3134c7d18e7309d109ae10780c104d53fbe28785030c993fb61a4813f03311d86369876084d709ac7f5c5eb1ba13fa61a4814503311b8637784ec81e713b407986e10ef13f9e0c98fe58dde13a27f1c1ef04c1) (ReplayFast.packedGroup 6 0x36d4391824f0e4d08b6107822c9f9703047e5507d8bbe373c7cc42558bbe09527b5c56d0cc51e8e7b587a30b42170c4e8827520fd412613a83588f4703a43d18f6b06de075419f8f71216641e23d1cf6b0f46170c34c89d104ea314a3d1c33f03aa3c5482482ff05d23dac3228631058223544e28977133211b41368da70cb21e8c39850499ed60cfc85b8a4d01d20b0436086430c7a19140ea833f20fa41e4155823b015641240e282150042004c7f990af0afe3ac466750b781d2075419f907900663b3a85ac2fd18b142ce01d8ece9563136c55850b18d8238f27d7c57d0c313cce26e8f32828305047d742a186460a8411d50af8416160403e50ad8a22145c2f950ab867e077484650a9867e190c2e4858ca0db1944094906ca14f17ac5cf50a58cb23512851c6571d7942861fb8ab0a13f0a1416e503ba07608e284ecdb515dd30de61b8b9904a2313a76aced50331051e02a8146a137196475e5099864608e2841c1d5067e00d40199082a12f00cc03e50959b6a1aba849c0531da9100e20184b0a1231bd43e28e9ca0d7136c577813320d5423e02a814ca11b00cc11c50878422097471680b90bb6421c73d508b806a053a844c5df20ca421e6db8dc8a10b09e415941df8b7e077a6fac45d1be904b609682c4a10737e419182aaa0df04a4173506789c23a327b5cae104ea27445708f6b20ce0d1c108833f03aa0bfc0f7823b1c5a18441054f6b93a641bc108833f058223547b583370b42171482286950f721b544cc907185e20d52837cae120cf09b44bb5055850e04041554eed86460aca67cc3370d252a563348a94958f08441a085c307260a8c11d49df8e5a0d62160c2c11ba60b044ef82e906022b1c83349df858233e47b983570e5a36ec6da89df050a3bb482a4cf9858233e27b9c33512c533e64bb884b92c609ac4de42c1860a33e413a89d119f20b041a080e920e203a483785c304da0d040ea907d20f208ec1558f730156028c0e28111109601a401150819c3a26f283fc60d137933e61828cf920b31b046294cf98582170c67c811702220d040ea80690476209475f4f9d89ba26f267cc2c106823e7483f821105820d040ea814f04761a6482c8cf8a0ff0b041a081d5055641f44cc82f306b21cb46da89771bae274283ec5c314c9093e12786aea0f719442ed86b4a0f3075411e42c18582274a83bc5c50479114e81880bf08a53dce10883411ee541d60ed82aaa0e707bc5385071a04241be1a081d50b863b3c53281170555419e1a88962a04317043544f3989ba3ce2160c30505812b8635e8c528b6740843e342c18b660b0419b8ae1050a0d1c833835704e207bc57d82df14e204a432889d909c241b674e906b9b6e0642833c3470e5a36ec6da9067129a1384761ce9d1d860642833c72d1b6a3bb2570c5b315c2374e138896295c30cdc1ab8ac78e5a36d44efc9991e1a26f22d9c5b320ce277a2d9c2c1067e16cc14281d515f605b41554a7d9b92374c73d45b384220cfc19b81d5047616842e285b30b7e011482286950f5a1ee436a899906aa20944108ae1158e0d2c4a649df858241ac53e89de9ddb0d1c09f89bd05c21374776506b93320bcc620506995262a54372506784ea27427c8c4951f2141362e28ec693bf29ec37242c192ee4134136833706ae1cb46dd8db520ce277c1605067850a0d2409f82e10ca21abc2f589bca0cb138481e50638bb61862826c9990d1e1af482650618f5a1ee482fcae120410b0673d894c827b04f41605043866e410c1ab4dfd8c623ae2229cdfd0de50fbe1f783870922114a82ec1391ef90fbe1c383eea0b70754105424f861a093c16150478f5e1a526f6c187050e37b206ec0dd208d3be6319846d1df141661798998a0af191c1575055929a40c44de505385fa0bcc48b5035898e40d2828cdbd06ad413e1b983e2a09b0bcc633504b877e40e2824c03b0241411e06d8022a08b12fc4d94cc19c22330419750438e5e1ebc52d4e919d22311a820c289065d40fe1b18365076940f605e81929c4f141c71349e9865e384410a851e93bf27a450a80bf13bd27a605e80c113d140ee10980e0a07306746e1805b01c140de00c814c8c5318a428f46218c420ed281ac37307bd40ce6ef81ce8437022410d5031817e137c0c94a0984ea09c4504502f95261b92814c26d1ccd409e1fe842ca04b085473750218daa0d5280fc4db032540366dd81929fef1b541ab4fc186920cba7cdc1d514ca0aaa7c9c2fd06a93e360998f8589b606427b8c33f03aa3cc27a1c4a707bd3c6e2d28fc083bf0cfc0ef8f15842208ea788c5ef0be2147a770c4c51f251b2629886c8914b09b4452426b89ba09aa762c1b51fed3af62708f429d730cfc7b842cb82060b2a3c2c46f0f093ab60248f10850706fc14143bb86be0eea74ec4e10d613a560288eac9bd7015475c458f866e37aa2a9c3eb0c06154c126858f0bd9067e0c2819e97b30ec45ec470f80861c3a749c4b709d539fe271847909ed301e2698f8496370e2c3748238962f13843d687b91b7636d436a81931b9209347334b118682046c32282ae95f707bc7714aef89b23c52572c4d90cae3f2455d4351866a09c41a84ae189c236ec6da8191057e1ac2566c4d309d12b1e55f851f0d160a246f64abf83e617c47164abb85fa0d62558ce7f03212aae18e83110475)) (q (ReplayFast.packedGroup 6 0x3e7282ec11320b9411625c90449cff130473f46c9805a1b22317c28f0c5d39d619480450b420c5c11f47bb89b21eea68dc18721ed33a63f781a70fbd332e2698e7509d12ea623990b2974b332c5d28bbf04962ea2665cce91a36332a8b0c33d0d25408e2729022a2bf0c44170515da0c23a12823c337208d456e33082e2a047408c3f7514b8a72452a8acc8190c6620c28abc011000e02b28aac341072529fe53f84eaa2a7134c3584e8389a63a0a8a8c4ed07a20d62862c1c12189453e25c8892850f0ffc1434421896e221a144c28908413f060c28fc0a29b170c86d514b807e0e02862c1c5047502c686280b0a2931684022514784e209b44a94b85844e08945c24eff8a7a3bfc2eb51458a720e024d7c4b7096a26ba8a1c659132d27b622f846913d90a8619f82a0a2830d047f983929503134c540513f89960f7a650c0a700450a1e1438ca094bf140c52f513d80720dfa382cc85191619ec62c463f897212dc4db44218c7e1c1220cc421083127a619f89e8a27712e425a89c89e630cfc798502d836640b289cc53f06f544de19a833712cd3b662398ed8997f05dc0b88cbe9fcb13547f2819093bf36ec4ef513580b6017484f5133836a06b443d505b860a416a61ec24d049230f2674c24d049233a268dc2511a3544c628785030c8d44be52d83371bfd32a63d78e8496db2db41158ca8a25b135427586ef032544ae5928192a167117c4755057a166415a894c2f310dd40de0089036a0ab075482a4a7d9b6a36ec108834714f9449e26d81330329449639b8faa889b1134718460b8c161f0a891c4c91d121802890cf991c2e3c6a88fc6310c01087e10f830ea23b1c0472d511b80b6052288cc54103c1445e38781e10a820f7a88acd391822111c69551138cf6363285fc009217d4446004800701bd18a66fb86290961442e26e80c122153dd688889d0891f123c7ba511184ea3452750c13b1d41443e0d4894c9e7b1cdc5774f1d89ba177479e4dcd9e3a1a1212bcdcd04ad44360998dd2940b0d1c50249f986660cd44fc5067866e1a52247c33b049f36d4127848f1e153a8e2b58ea2a0971284825412da0ce1bc4392865904f60bb4096510b8bd63d9a781c50f1e0541fe83f8faa8ae317e42b8506d868e07bc2708afb20da0b7a1cbce1f072d29361a18a4ca2130be417e890ea20f176c716510586860cba881c1d90479440611c85950a82173a87fc019002603821eac4c709620f5421a403b8076047a50ec2f91439421e14682de9da307bc1a39086853b09ec14e4e2d83de0d1c716462f880218ba164ced1059143f635f8c8ea1f70d2c28985190be61e6287cc2751b6143de345828f065d43d628985190be543ce00c800b015d43c66dd8db514f943be86189caa1db0ccc76950cb89b2432a127c27b049d43ae3968db51f56272a874c1c10386082a873c1d7015608f286fc57320c5434e01980aea18704c46e9424f8cb2093a504ca090e5942f62e0856ea1771cb4840cdb51f551e461ae8790943b0bcc50e479b83de1e6a3c8c0510f223a5282cc0b902523b5e76b8a749f03097c1818ed786462bea769c2f906a93a861458afa9c6702e453a4dd38cbe3b4c5774cc183ee097216ac2d504b92d4e145832e941336ec73d4a059b7636d4761832314f927f670b8faa909700d408f47a38a061922391c13309b60b147c08190858342bc360429f8f46212c14f82ff21761c8c14f8347050a0d0416090af0b8207bc16f8f2f18621862160c0e90f461c8c85d829f058227f476b8b5316a20bf486949fd868e0a141a08689016642bc322863d0c86437c86180071d4238cc53a49d981662d7214fc7a30582414c14f8a0906b236b44ec429f853e42ec1a087a313fa42bc76b8dd316a127f616090591982414c14f90bb0f461a6415189fd06b22d446268c2d0e6208ac3688a04a0b30b0482990bb06821e8c5a990af13fa3102660c29f217a42ea4ecd08113a10a7e3d1829f1097282482c429f8582414c07487a321c202cc391884b069642ec1a08689030a384485785c10c7a190c78889fd13b20a7c5018cc093b30b048298c4090970b0482987a313b20d444a690c110961cb2117c335045d280e2bf861893fb09c44fe8a030cb2281426e8fb8940b27f447686591409439632c8f1e9bb7196426e8ddaa0e70c1483950e38cca3512870c01d001e02b286fd0c3015a062419750dd89c2064286dc3410c8a43662648392a1af196470c50bba17609c45704b5381d202cc76b8b52889b121c22650d5840e053a7c4c4dd1f120d52869c27111d9370612f8261042e3702868c5db01720982724c3731c91433e29e85d08f3307140e1825e8c171e643054ca399ea328c1158b66a19b014c76049d991da276456989fc83e707cc13050cb8cbe1ad212cc2591dc5432626383730859431e28685d0828b05140a18022a0e70a1483950418d164102862c03b007a053a861c323042e02b483ac03b20e9430632c8998a17f001c07050bd86821e8c8108ed716b942ee3d189629daf3b5c4b14a3b93322b4c4a6446d88da28ea85cc7630891281631886450d0611b450250b7866a0d5a0b3c6f10dda059a761c4e11b7636d476150b3855615141574fc1850a3f02850c4db08ba42827e3c4dd1f8d42be26585c1072541fe3e286f51539212e6da8e9c8e4725dc3d1884a849f) (ReplayFast.packedGroup 6 0x3d8a53cc229148d14c6298822514963982539ca73190510362068bfb087a31fa206c43b0872300a205c40b179e10245ea440b881a102c6384a778a5a0742539cc85074231d2533c4c109e9298e0188f6094330e9c2034a0f8946126c533485788e606cc89f45698d1a0cac19085f30bf215a412e47918ad217f23b4c68b0ada401a3a0c8610bba216239dce7d1d8a223a0ddc1bb0f2119fe12689f48cd71a2c7a3457b8d1a17f22a7cb2115fa3a3c52e45478cae2d12291c4e11f6d0eae32b8a0e8753195c42b41e58d121aea0b1c1fd040a058c1d481e4865b0cb458943a9864e0c8416e8664865b0e8c57541e58af608140f242bda266443c44741e1a05a23540d2894c82c7058c1cd80630af6058c10281fd03c2079215dcafd073e2baa0f2cb270cea2b520f0c1e103ca0e8458941e595a219fc58041e183c22b4455e834f150507861cd868b073e198401b8e6d01d205cc18c83270a0615942408ac10efe2ab45908aeb0c0a3bf42138a43055e08740f04163840a07f41038321064e148c6ee83ab15b22abc56281e514ee0af458282bb03d60ea459d82df02c637ca15ec3ab040e148c6ee81fd155e2b140288e950e561e9412282b70e8219ac59b42bb840e07f410283ab158a151c1b285231bba2b64557868d065612b419684a30642126c0e08aa504be2cdc2aa824b03ce0aec15e8ea316750aee59b8af1165a2b1424d84a90a82151459a8b39085a1024301861914310796346804d1c4a0aec3d2854903ca153c59b43ab8a46377410281fd0d1a1cec1d58a630aa229cc0268e251df607a43d28adb15be091438143ab8756154453143ab83fa0814291873b1bba1da45318f5f0e8237741d58f5e8e83148c6ee87a51d36081453c8adf15b62a94568865f0e8129e62918ddd0ab20d3c5484a6383fa2ab23b4c7691cf207f410285230e76298c1a78a788ed307f4102876914c62b9c0288675161529e6541805114f1298e5688051154d1dfe556805115f91da60fe820514c6107c3bf8768954b107c1b282070d1a1a2c251849b0382159c2f9851f0a82187c533c4f50cd11dfe20f8a670efe2b7a533c41f057a19fc5974a6383fa148c6ee8a6303ce2ab2531c1fd040a148c39d868d048a298c55a824b1682159c2fe4a63840a107c3bfc6750ce62b5a39dcddd154a2adc33a8acb0cfe2b0c0f58abd20021992291c205040e1a2439d8523158a2adc33d8ac90a8a19d4565867f15863bf455c8e430a4e10147b08429005e298a291c20703fa08143bf85231631282e28186608e0715942fe457b840e2c622a7c2450bf9058e55782bd06560c842b3825f166e092c505807b0752283c4798b2d087a058c53b88ad14cd151e1b28aaf15b21a3419584ad0d160cb4251832109360c9c0e08547074e3a8c28f8b3b05be159c15e825f166e092c50545238d1a12b419684a3093607042a783650a46151c7518adc8a471a342918aa7159e15447a7870315b617fc75b452386ca1a34256868b065a128c24d81c10a463a8c28f85670af619d4579457b9e9e19d45a045238a82151429185510cf62aca291c5230cf62cfa2a7c57b160e153c56a868b155219d432a8af295531c0c33a85ff0ef62c9a2a7c54f0aa22aa2583c68d0d1607041b185470a3e159456e4ae78cea2ad256ecadd0cfe19cc56f4add95ce2b5c56f8efd0cda2b72573c67b15ce19d45974ae79dfa19d45a1457b8af62b445838f4f0cf619fc5738b091dfa2c022bdcb210a9e18147a7857b0a4a2bac56a867f16263bf45914ddf8ab63ab46ef8aa283a3089c0e84b63844e2d8a16ac32305a944fe25c913ea2e711a425a8acca2e3177c207516f8b8a186a8b6c19d1d31400e17983549d6b014c03e47418ab63ad2015c3c900561d043b2473d8e7a400c2a9516b9a560e74694470180621c0269bc2971aa92f960628d3705362f927e4c4d91f92399a53fc4d314fd45a6054823c8e031c041b8516788e613b2861c27b218528265048358a29f09cc85b513f866e2b3454087730ef21ebc36a8cf90ce20d527b1c28506023d8a802ce9f19f13a2619b82730b4e22e485b4e6f84e60d4a501c35507a213b2210c6571b01087e444821f1122453c2108a03149a21f41398d149407222410f84e50d81122e2b082b4843f12d4445914f0842170486d8881043e122c43e833905f239bc3e386d506a609a443f85f1140539be7d5888c8d4f13b41e88ed28917122c22f888c8917108410f848b0afe333a245d14f084212d444585c121b6220417c836f0c6212142ed86b30f821b442458682843f12d4445914f0842170486d88810f961f342598489200a0ddc1b98885043e18ec744842508de1a9c1a182151cde176c78882f91e6621fc11d8d091a5e09240fd8cde8d4f10848a785c1096a222c25987cd0f96401410f842506e622142378d7b21b621f438780c5044e342210fc4b511161084259914f0f9a1f2c2e0900506e622141bc837721b62204857836f06621a9c43e80c508de087c245c65711190a4e73984ec843f0be424584850d621efc3e087c70da21b5434183530526087a802d13f07c613bc25383bf1d1210d41b79004a2cb0be489245b58b6a39ba2e3c5c70c820e4a8b1c4e521ef1b045264fc3899e117c27446399ea618e47e14e918cae11425a4cb491d2142ce0d28a9c9d430c0c7504f9d89a6)))) (q (q (ReplayFast.packedGroup 6 0x68c35b84a5155e1cf440c88128e7b1adc0d184f109e60ecc2a385170a120d9c1b180f70c322cb472085d6805700740d18abd003a218c35d8557108d007659886c1104a2cc435e8b4500560ecc22a866914ca29ac2a3800f003a18642d0869d0b8601146fb80b5099a03e427480b90ee236ec6da8e7b0fde0364424402b87360d941b183b50c2e151c1b28363191231d46358c47190e14ac0158b5701ee1cf45cd4b31904a2a3464747e385fa0be43f14a6d8d82323a431c1a316621fa2252c021002e06140a487e90fbe12943f7886314d92d165468824966311dc2ab8b30967702e459d4b43888e31125a0c7c50e9a2cfe22f84e68dc32a7423086e0967b134c7cc4b3b987a30da59cc4d309d52cde7398fb290bb11a442e4b359c62117c7ad4b3387d62e6a597c22b044a343257ec5eb01823cca57ac163018a089c5604af386562bca541c0bf2145206640c8b2107d6297240cc36515f918e670b8e84821712f41fb810b0c71202e1a4819c8a8f42b44058af5104a2a0c2e2836306ce130c1f090e10b422cbc3098a650346176c41887ef226e138435987bf0f5e1a5425e881908f21fa42a34b318a12146c32391591b39202e57a88250346202c55e8b2f00ea1fa2597caf5104a145c2888f050bf92cb600b878d1bee0c64195816304712c2e69d834f1a29202e57a88250346142428d836316162bc42ab87cd035e1f7c405847908f645643238819100a0dac6aa4b1385e63d5a585caf5104a2af40d14af58bb62bd458587cd14d606d42074b0b80ea2bd42ed8a6b16152c3e6988d29073e34aa585ca8d081d2bd68568a6515ea176c41884b9081d2c2629380311c692bd641884b9215a134c1b2836315ea16842e286130c221fcc571833d100a1a541da87b708aa3d6257ac36706c60f7c1f18af501522bde0da87cc95eb125428b851121c217f4811874181b21d02545c045151629ea3f4c7e90fdd2a2e3038a8a875319641d44af382c608ea571c36506c635646b5839f1b192b760b1832b063208ea56dcc75190610ec5fe4ad1964a42ca431c12f10c52b3e1b28363156b31ac63a839f19090ab61b182ad18e52ace25a881895630e1c1f64aa185f218d4328900487a30f441aa484f8966213c5354a8d83661f7a41cc4d109aa20e2535c4b710151f9e239845f0fcd29a61a4813f07d116361a185c30b192996265884e86d3046c1b448618bbe313a42fc5c31e291e9e3d3868686d30d8c1b48645099210d242ac6571561214619990bb1da51c8e3608f74881309ec177865b0e4505ee5328eb8824b04940bd87df081206cc4124409898a4562156c365190207441cf8c9a82f70d8c6398021001e048440c841117ad04960928df7055a05ec2048a928a8f2b3c23b88048813061427c8ada855b0d8c57a8369085a2cc4204881882f704946fb817906c62bd41b4901714d10496193831902c6217c09282ad02f6058c550836315ee0da45358435156905ee0b18aa102f62b8c14b8546855b0acc0bd82ac824b04942028021001e0d8c57b8411024229aa092c16306320c9c010800f10aa04944288121056521561b18af702c62a84018852f06320c9c1b4843510aa0a441568861073636fc5314861900a0d94587836315ee0e7c1048b3c90ab0084007811e8a8f144428d86610a8e2152092c16315420084007829105360494535485f86c62bdc1b4842d1666102459981a310ba217a42cce7309cd213e1b383631fb921267d586b3109217ac42c48478fde06a43f480770f99068e0d18a8d15e51fa60d287de8fb3195c64641a383462c2428885090fab01e42c54557898a1a241b3836915b9068e28b85111dde17cc2628b090a12005c00e858b0412080c03d8ecd1566037c13085570fb2068c3f445578aae20e43ea8847035242222abcad106ca2c2c2ee8d651afa36642ab8ce48fd31f64430884f0fd209b45724b0b8bba34d256ec18515b92c2681f8af2960f3ce470b8a5a960b10345ff4b0184f64432552caa51a012bce568880495b3340c652822b16d12b465688af315b20d8c1b2820922d633ec1a781d095e72b441ce836515e631d41a78cfe95e72b441d1839d06ca35841048d2a95e31f340d487ee95b30d941b18d470742353a568cad906c62b441048d2f1a120d3c6414ae7844e2a8a56fc2271bbd2b7627184b095b733a44124ad986ca357a56bc22517152b466a6839f1af12ad6208829b10a11d061a58dc2894b129428b851106ca2af46418c750be632245598c8d08721d02547c5dd1911129664780eb100a1a3c07584a5150e2abc546c36506c616241da4a8389863fd2252c805094a142428d864b22b2191c54740eb86ca0d8c55a8a8315a22af40754a8386ca2a0c1cf81d115192b46567836706d22b4427884f309612b461b281d114e52b3e55a836519020e7455e8c9683a30d9463a8c8f156a0e6c28885090b162a6c30b8c89188e321c10382030a56031461c803100a240440e84acb867e07547768df895930a140dfc33f1ed906f60de81bf061d2b161378e66958736d479c4abd950a2a1c5578c8e95730d2c0ce4ab78bba363a55ac36318d52ace288851b0cc12abe27984f11bed2aa626884cf10b1217622f885c954f10441b84a438c0a290a552cd1f088e30322e9c02f0a6644741b845ad8a0614342e944ff9d5a13fc2d64a918c8a) (q (ReplayFast.packedGroup 6 0x1fd41348abb0e5a36d479c880e942711a42bd4a0f8f5e3f124f8c4d508e627a625c84e882cf119c0b349d784a2093466448a9838607141a588a8905711cc89f47d79c163b4a3e7c82b0f9e09cc3eb4843908620fc139884c908709a41378842917322e41158229195522e65b2822716dd22a606c825c914332bc67a822516e5225e5f38bf5052e2f6a431c7ff0fe1217606f8b48909f18d441648498b9a0d0c862484789c6005400d87b1033a0d2c070483981d220943f5483189863d92415c27104ea210a0b3c4db025e059a403c7f10126201a412c1a90f95207e1878afe9033089c5a848138a26070c28e915a900b1fc41388b508fff1fec619822518991fee115822918591fde3f580bf101d1fce18882dc8fdf07bc734451f84c6147c12e47e984c61e6406e47e78022001c05747e3964a06423efc26d20a240f22dac34b0ee9086610c85b48f9b04bc2308fe48f770d2c06c81988f0316ac33f477f866645923b4c26906a51d4e81886ef1b551cf623084e88dcf423c0058e6c8cff0cdc45c8356894b084425245d78422392c252c25d1c1a129411c45d189c6067a2e7c4e30eea003c0ce4167834a059c0c845bd868218022d7cdbb0d55165e31a82f920090a0e09790a0824f159471e8595024d04de02f8e5681ff03fc15c82830dce04da2bdc4b509d1151e0d285468ad3130c27c454f8a860e4a2a6c597010e0f02007c00f1b89152e00789e88a7f003c8a04529801e448a0a2c00f028904f6007813c81bb003c06e451f801e4022256c00f1f5912a60078f108233003c08c449b801e16ba196c00f0b790cae0078ff2864f003c7cb4321801e3afa18cc00f1d61049e0078126859b003c28f4023801e008a15dcc7918fa19ec62b400380062a1c560834f15a9026e01c837c80532b0c3d6400395820824594868d0d120aec18c8039059a14fc37486d70ba20f0c3098201149e058c59080c516322ab474386fd0db21be46ee822500521e94001809a859b0aec18c832b09460c84166805700aa014c55681a104ba019c52e8249065a27c445080bf13ad0b361048b191652082415d83190e7a0804507803902c6225c55684a906560c8429482cd04ba2974124832d12a50b360748efd00721a34256849b01ee0f94193837f06fa140c213854b0dfa1c742bd8245059a09da2a5ce61039e294c14d8a4489530cac190861904be2c642a6854b01ee12a22a6c6190a960cb4590867f14b9152e3038b1c89530c9c4fa824b16410cb657a8b1c864f058c193877f153d0c9e113822514a10c660b1832b063208e43748af28577082458c854d1652058c3468689018a2bac0188533064e2c842a58605065a0aec7a78b090f020f0c71d86fb0bae298c0e9853d080a28bc59142bb880e0aea196c60502c60314575803106560c6410e82390ea61bf437d871d0f023d3c15d832d006601640be820100fa2ab4074824b04ed0c9e5758163018a184c254868d06421a242fc83270a163fe471785cf1d1e08741e182bb14dd12a60b1832b095a0c6424d868907c24052193c54f0ad2003c0198327095203dc0418cbf00f9153e02985688a9b2bac58e87bb0a9e15342a88b270ed22ab23ddc2091631153e295849b095a0f7c0b1832b063208ec30387bb073e031457a80310ea61be437e8ddd0f16153c1e48a4f1dee297475682011559153e57a8f270402153c7568aac8f77058c06286070a5600c41138e048eff08a4524473d82c60312353c6a70bd6177450d46a79426177c51a45578abe19820b6c03500aa05b403e454785ee2b422a0c00f047e08ec0418e4c8a37003c1a38211050a1b946f681891cea41d401191351981145e1918315055514461128a548a13003c0508ca0894b003c2a090088767003c454878c8753002c74043698c46421a1b3cd7b17020f246a641d19e7236dc35541a386661a9a007c1a3104a003c41c81d106ce1ac43e2874d103e13b40d1845f10490d9e32b881e86cb111c63b42ad84e242da0d1c1a303a22af2007c00f055a0d94412847903450d961b282ad03a2003c89f8831103e21441b487fa86cb117c40f4363869204fc18083e8855b0ab44128ab303a2217456687711b6a2aa47bb881e86a3195c7b741d183a20d4457b882486a3074457882ad801e068c23c8f490aae115440f87ff22b2136458941d180f214441b2851b100a204c330881f070e195c6b441258c6612f43dd400f824a20940d1800f157a06bc3ef41258fce2a3400787df05fa0494415827522a104962a3913f106204943b887791b6a1b547d1835906a21ffc13687f31c5a1fda092c84f159903ae6448b3318e9003e00787cc805703641a58e4a80430ccc17b8354803b0d2c7804017866e1db2007c01d100a144400e8509001e162c5678017104a00ac0078511003a14242c586bb15c5005e00784e5002e2a3436082ac802f0074402400f803a20140078825151a0744567400f803a003c40286b7034613cc2a380e90a2e14241b3836301d61fa40c28aaf06420c6419581630eea03dc11c83e10bae1864101854706ca293c58e8ac116421dfc53c8aac801f151c30e82090406081c0d18abd0a120084007851b0056005c24a84c10c8e0484092814f0fc6350a00bc5110042005c28d84f909c619840a48d9f05c60ea2015c5570fd10076015801d03460ecc2a3861d0a8e) (ReplayFast.packedGroup 6 0x7e24a819c8037132c85e401588461202006c1970ed6003403b8821038a0acc3ee82fd06aa1cb46da801505661f7417e83550e5a36d426986b3145e176c3cc4015838a3e8c51783470ff90036006801f0382006c03b8689038a005405a8241038610546168a7b18a6384434d834118a2047c5e5829b10a62b943f04241898a142c28e86b71de63dec2e09021094215bc42783de802b01dc12080150f1a071434481c10386384420a8c5316a21a7c431476b8f9e01da120c6b7038a00340e0801b18a630d41208225044e2d7464e85c10169146632d8c8c8a2711e4533419780ee065c3b581c50fe2065c45487f504d2065c45487f50a32144c28e880f0bfa198440d85eb149f195c6914a4b8982120251ac4e31de5217e134820f10bd27f6561872c90bf3ce42f58dce8f2f169c3cb43f18bc2032c1f88756909b3a346de8da68f2f12e43cb476b80ea1daa424c4b91b55211632c8c8c908727f452d4841869617d20ecc1d91e2920ee26583928b2b18742ca861e9073195c7d584671b9900160238081000920d634c87d08dcf05cc37348338a060dfa415ca77044e292a413c00b000e0532412c9511ea62522409c187064e39d2403c179197219822ebc21114e907de1a3821104ba07dc34483430bae0c9c0c38b528baf0d0c3448347042239d473585d6900b2cbc5b547f989b23a422a3c3330a8d1fde2698f768fdf00bc55342d586360b52176c2ed21851fae1a08a908b8f132c2e347cb89c206522a6c3d70a9916e62dc902487df135c1f74757835a44b238bc1ad1fcd198e1798dda8bf706d488745f79f421dc21f8c48509120fc438b875706163fda1e8c3d109d116be2d7877084831fc403b81c584820d0c3f781c484830d0c12041c7815241da0e2c1c5038e070c2fac6892209065e0cb8076863f411c397415182a20d52159c3350fe1070e0e185f5069e17dc18f8311032e1a2428c800d003e071c0e0801b0bf6198c45483490d82210c2718849218a0f0434c8075060e0acc090842314cd198e2fd876b06060c1433187fd0ff22c0440d46638a32144c2f9851d0cc620ec41988350cb217746cc45f58bf60ba418885f5102643122fac7f1066a449440d41c3838614642898197115217d43fa882b104e09bc62741c38a32144c0e185f30f96098405c8827101e36e43f547d5967629423e5c0150036039c28c85130be620922fdc5fb032d17de3ea8c53038630fc0cb85190a2617dc45485f5193e092c3e545f78faa1464289801500361fdc2fb80e710491fde3ea87cf068e28d23eac7cf032e1f54454876a8fab146428985f7104e1fd4407826f0bc234923e7c075032d1f2e42685dd10891dae3f581a50fb917ee289850b0faa43a20cbc1970f95114e13785fb1b9509062e190c4832f065c0748689038a071c40282410f9e217c229818506960cbc19888271b62203a229c841032e201412088270fd613542298807149e1fdc3b54807812207140e08839100d293e19a88490fe1114e0748197100a09043e787eb08a6203a42fc197100a090428c85130bea20ac3608c9e9083065c4104805836a2082120c0e9001a070400d8241107e02b442088071009210612081c1107e03a4006801b015a17045ab81c110c520fe1a1885e848303a4006801b149e090440780c10fe9090612080e9002a006c41f880701c22d1a41fc24101d2146428980150382006c2e080e1173a2e545a3822b0bfa20fc8538840848307140e083430b860902528cb97173e092c5cc484f86823ffa423c3411f811f3e006801b108e213c3e742e7868e0b9a42ecdad1575065e0cb86b714a213140748015003613e4271885c908f07140e087cf10730d0c11c4197832e20e43f58827101e1fdc6dc419794a203a434481c5038e06144238a53065e065c5a44a5381d2138c00d831121f640e2528c0e9001a006c527c0ad109f2124057482d8af2435a415c7f50bbe209a412c8270fea1fac6ec880e902b131476648138b42209c306880e90033e9439647efa2924312333c2ff0fdd10560e181c5108643d412f416f89c6067203bc1c5002a071c0e0882d066e01dc3ee82fd082a206c7d5912508ce195c3e087c50f8e1b4437a86d50d0642cc1aa8631109e1fac0d787f90f963c143fa82690fe20cfc6fc8eb905660bfc07b816f0f61105641680770fba2c0c415882082a31cb46dd8db5148901de20a87fd05e60544289851d0cce206c32d8d45149e1af403b8c6482a320b420a87fd066e206c0a89003213a1cb20a8c82d082a1ff4179881b0cb6054440a8077104212e422f8597060a1fe20a8c4bd0c66116c8024077882a144c28e866708f204cc03b87ea826711e42608ecc80ef1ff440d865b002a007c0c58133104a0544615846300ee20023d9c33705f237fc7184415903620b40e181c7082a1fac5388f49027e0d24180882105ce1fe425c845f1541105618184148c8f06b425c8a491c723f0a20ac8130252136c4168337082a1fe417c87e300ea209220ac82d0a1614740e08a51102a191c25e83f714b618cc22d814f0f66042420a4a518a26070c28e81c70382046c15583110cc20b7a527c7fd1036205441685130a161474323866705e6196c3198d409033299c2608f068ff71ffc5ad87fb10322d3a524c4b919f1291673d90d11b9128d63ee87eb15a61ff2517c7f10fba))) (q (q (ReplayFast.packedGroup 6 0x176c2758ebc8a530dbc41f8545042206141a585f5157e189c19385b9038113ae4758ed12285098e4468263154214a2131c53f039a03d444683430b862a8459c840f0ee2176c6dd84eb107e0844706803d1d8e098c1a58a6a89d72a843ab8a7b09a613ac74187710ef214046da86d522a60d64328914305d229a2475ce2d13cd1d5e55087568a7f2484446853f0ee21de46da86d522a619445108a2d04e223ac4fd8021068e199c4fb4a21a16e0d6417e88ea9243073407a888d0686170c5508b39081e1dc42ed8dbb1b6a454c490883f0422383401e8ec704c6450c1a48a6a9243234c53d814c8a7f14fc2768473124107364468a91111a073451f8275053e28841998a32839b22340da89cd01ea223413a81cd155a25820e6d0f7039914061998986839b2a8442989ba8397072c0e685008eaf25d44a580bd0ead2ab619a8db113752a8625b89b0946736c4519468785361a1a366c5c90b6e070207ac9cf0d9a223407a8a9e951b0d1c7da4a0784e2281a516c2711519212632c8a2c81eb223455080f510922aa60d4894a9093252c76884e1106e265a07acaa1109203d4553c4e3069616d40ce80db00e204f2550c88d14f61b3216bc2d70c563daa424c6cd111a29ec4248a9f84e22582424ca91139612e44dd84d11092103c3b885db1b6a38b48a186b0952306d44e54a8d84da27ca53dc26d12e9281e13a8a068d9b1b344e74a638fce3b02515c47b1f3d1b3607a86cd111a298c4dd894b09ba02fc0d48a2b0325298e19b8f49132e26ec17987371e1928ae6de8e668d9b272c44681b51cce06d4515437586ea0f8a280c6cd0a0127ee32c89fa90b725d424489ba875719641d54733867a134c42d46df9362024c4b0435b817216d207ac9cf11a6298c1ad888d035e25841388a8d0e5a1ccc6da86df137629ec3318997035e2a4405c80f49523176c7f14a8d84e206bc55d4a8794d636dc53dcdd5137529e626e8e0e94ef38744dd4a6f8d1639aa535c94b206226ea532c1d51b65298e1ad888d035e0cdc4dd84dd05fa20dc7079107132d27f64fe902886b725d444681af20521cb46da835a8d8b1b1437c435b9e7226ea002c35b00091b161ad86c48a030d6c2804a5d86b6397a366c35b0d99289e32c8a2694ab02e409487b086db0db40a447e99d1a265a055c34b030a171419f821103be388c8208add01560c9c6f687e894a70cfc7b881d5023a3b3a528c2070c3d0ed61da856b0c41147613a851c945712e439a874d1b5626ea294c96104e214a2414c82914552086410910a949313444954797867a1e5a4f3c65913cd28be25f900482730d2c2da819d02720372509c3490cee020c3ba49e988fe325a3f0c26f1b5e3e620a6c2fd0fc1040e081814c91530bf41e84863866a3ce41348dae90b73cb471c8a12829b01840a648538bba103a1f8c26f07e1213e6dd88458e5a1dc43d6835513d219f4524483d850a0bfc8364837866e3c2c6d69002905f1dc474948298cca211228ec51d1ccd160e2c1861e904b085c0a2466f9036370a1b0c66f0d250d6e1b0835a904701c4750881d80d2008a18fc31f00410d861b0845f1039208636987c31e711d5674282691bf50fce3aa83f2903f04f40cc481b81aa0344011481781aa3fa240ac63106dd0d7632b835c86b70d6c411435d85f61a0a1adc35b06ba20723b0c76107e5204e322836e901f00fc6f0480389863b321aec46306b91fb626287ec86b70d6c40147ed8d6e13da25ec2b70a310d7e1bd91390a8615ba1adc4bd06b61fb4417880f106e0d7c7bd883c901f0d6c3f68815105d146633285188fdb11541b0c81d06bb0d841ae880e86b70d841ae87ed08aa11dc1ad885b101f195c7d584d921710d6e22a835a86bf38743aa835e8fdb203c2608ecd0fd920461368352901f207440b845b06b51fd6179912e8d971b2c3fa4809866e201617e8759a1760d52209c75908251fb625e87ec86bf13741ae835f0bba0fb23fec18d07e51f962ee8f32897b1f9427d84bd0d6e13841ae835f102220a46e385dd1e811fd63df8faa8e530cdc1aa469184ea12fc2d2867e897b138441787f50fca1ca425984bf097a13d424f87fd100a168434887ad1b6a3f6c40e48058942205c81a88088ffb18c440490c9102d1ca60c0836106be1ca436587ad0f7e33e43378e9c8feb1ff440e4119877e04621adc35b06c218cc25e8ea714b51f9622a847b0fea1f943fec4db06c20d7432b87fd08911fd640e845509b61fd43fece370f823f6a3fac36106ba04bc22547f18fe2030405e89ea8fe3285c05f89e08fc311cc8a847dd841e0cd440f47cf904a24fa377c6ef1e8912262a0848915f91e6662a8c5d073e315a3b5c4c507251a6e5c288048cef138c314c1450339182619a8e6e8b9f0cdc89f84b906aa19dc33e8f2122a515062f5840e8a7f12dc59c4529866a3a0a133c31b04cd147639a874d09a612e4275451b81b209820fbce1d0bba1822006c00d03ed142e0068812824f00340934509801a173a256c00d0a3512a60068540894f0034284400f801a003a24dc00d0a7d10560068628865b00342944145801a051209ec00d0279037600680dc865700342564327801a12a2166c00d1cb9046600681188567003424d4241801a0cb20e2c00d0655070e0068326838300341664023801a008a0cbc5a120c501de81a84a71c91) (ReplayFast.packedGroup 6 0x3cfa33fc2690f01173e3f088d711b219fc19b8acd0b9d19fe4668337097e169478d8e890cfe1eb43dc826f1b6a1b5470e887111822cbc76888c490e323e478280d90bae23b23f0c8df1226248c4928927066e1f842e7c5cf10e11f8619b8f0511ee1f8426e891e9227244c46b88d9159b1a44432491391b2235c46f84bf0b4a244a49ac9351e0a23f2489c8d51e0a19fc13788c491bf237c46088c911b2235c25f833720c22bd246fc9271226237c3f4c4e1106d0a4e25c9066816f06cc3f48825016e26d423089ad0cae0a4c70a4ac78bba2a8632b89d69403052c5e448a595de04c45b248458f8238dc6fa4825816e06cc4128aa10c7e26bc422914d16720bf42d987f6908b06cc4288980904b06cc05b884513611fa605b89b08e7b04c432f8df48e6b133c39e4541914a404a29fc26f12c9127619f8fc0881f139429f4315842e2ca205bc1b3096e02dc0748b6b00ed02de0d984b7108a02da157c323062a0aba173c8251f8102de05b82e7036612dc39a81b3096e2b540d989fb17522a02173cb6905ce11cc0d984b715021944333897485cf06cc25b85410e6a06cc5688a00816f2da40d984b7164e02dc42284b7111a0b9c26981b3096e2734749840f22e21dc42ed89751b7600ac3f4894a85cf06cc272914d05ce450c54040b7964e2da40d984b7108a223425b80b7096e11cc0d98acd19961dc42ed8db5093a38b44ba449d967a273205bc1b309ca45342e182e71502194405b43e98d121b94256849d158d02de0ea82ff20f21d2c55580a5016e0fa2593cb6f096e06cc42247358e6a1d345934b6f89a606cc57e89ce96d7195c53f4b69836612dc4228b6890a7214c4c14b6996d2261a422c46110892da60d984b706662cc200fc0b7003d2d9632f8fa896bb197c540485990b22bba5adc2d30fb12d4e81b8b20969f187430c85c30d792d1e8208326968b19943ec48458cae2a022e7d0f9123d0d8619b84d3227e173c422872f1b6a1ebc1b09152900320048014b3b8366280a59cc33512b51e6e32885db0f352cde50787729667070c2754b3189a622a2597d14f11852cb62f881f296530d1c759457d8be215f2593c4731599025606980d70045001604a8004964b0cdc4a84b23866a24ea590c0f9006602d20cad06f03292c768728fa288db11b446749d789a6216435647538ea6275c5d3824b17452c6e19d893e9633311c644824b18712c4e2ee89dc8ea7343c6728249177506ae0d5875287e306b41f8484d834a213214cc02f0531229607488a4924316fc49049f1867e3e9a0a6c1b3029919de1a486768f7b0cd43de410b88ba042a0d3c1a713e12c260d98020960706a481844eb868613aa333c3470ccd1fbe29787ee8f9b069c3e6410d805a04323efc1a90fbd12b619f84ac960345344c04aff8686170c1c94afd89722bf218fc4b915fd065e17b8197063d2bfe19b83d095fb0cdc454c47311512bde2398cca95eb1694833496f896e25ba579c4b712892bc610982150781280e23982fd14052b8e1ef8f3895ab0cd47c94ad184d242da2a0c4b70a812b3e1798fa31b5a1da619a87688eab0cdc3aa49f5838603e245ec5eb10b21aca455c8bd0bbe22aa479c2f311e5065e0cb8e0e914b09d4452827113e92b0e6b28d87073e354a557c045155e39d2560c87f03a222221c1c03907052af61c58b1b04752ace19082388ceb19d433d8d9a8d3b1a742db8ede955f168480d49ef8c6e27ba556c5dd11f12aa624a8f08953f0c8c083832095231814644423f847e186410a8702941b17e464442bf857e2832543c1d72119145e0ea85171bf129ee3018d7c89530c842544a7783ae2982536c503197513f627e8a6b94d636143028d8e94d7180c3038d8694d31f9c84b45958c3a16542fe4a3f817a030447049e793ce326a2d7c5af1b5515f62be861c9467125c7a1474b867e3e6a1c7c74b071d28b623489c8944313945364a0784da25e224dc4cb093527a623489b893cf0e7c6404997863a40e249bc4e521f9210610888409243161430c4905860e186c633490180721b5a475c6711b3d15be2b780a300452176815888a90b7393c66f483f860e186c62d482d8c360c1c62c475784da09d4480459b8b361b7e04583c08c4f09d413689e08c370bcc17e82f9120916e63b8905f0ef1167e2cf81c08adf008c19087a889d7170c706446f851617d2236cb371e71095e2f582571e710f7e739916686b724dc2ee892a85cf3b64236893483073b646414077911a060c55480f500ee13142718ef100ee22340c182e71e920d6c2718a0708de28ac4e6899707be26ea237ca07139a25844dd8fd113610d6e03b84e3030603d44468f5d05ce3d244e68997137609d41ad8a2b07bf20b44d2435b939a26c41dc88210fca0d6c4ba42e7835e234a13ec3270c35060e07a8077030609f426285c10d6e15bc27d84f909423bf41ef427d80ee223407a81831eba1b7c05986b716b9098e0fc82e6830727344468183137617745434183911a01dc13a89bb04c6198c0c1426390ba29da0e6c2fd05f224320c1c9971e92234a081c10304b901de03b89ca8233060c13e87dc80ef22340da84eb039a098c4468a9f01ea17044b090b70e6a1d348b989c3029a13b4469845508de2694827903500ee455c08c453f9db227a2275c1cd01ea098c446885b0a5226ec4a58a87017e)) (q (ReplayFast.packedGroup 6 0x23540648029026e15240ca893512622c1c49541959e0a3eac3df87c30f5e1b4c52d88fb125217ac2a58079123104de7ae88d9097e0cdc09b88c50422234c7d587bf0f5e1a5471885a114ca231a09bcf5d11b212fc19b88d31f561efc3e287af0dea1a543498e310b4218c4463817b05fe232446088cf0196449a014c0c911aa00f409b8f05118a04dc51a88cf11b2230c0148e84826f230c19a88cf026e236474287ad1b7636d40fb84dd1e1a231435986b11192176c328834703de3f8c12f80b9032a230209bc8cf07721adc7798f7b099a0a0446282c508ee3a6409b8d6b070e234a162c8c1030223442e488d28503083c13482550bd61f0c6e886d3019623942a587d2832b0c8c0ca42559e7208c665e86b083ef2304461818109c216ac10782690eaa3a142c787ad0f6a36ec6da87130e4e1c447ed86b10462194c04880f901721f2c129804d01fd0326466803d11aa163406488d703ee0a0412a834b1189095612a85dd119d0a060fb826f0bbe06dc12a834910de208448a42558f021dd20dbc2f31bae1f1c36a87c30e2a1f0439286591f1e0c2c184825514aa0b12064c8d70b1a235401e81f71e0a062c1e688c50bf2137c07485df04de0a0446781b711920c343e183b921ae1bdc26e80c90da615e42ba8e9b071a0fb226fc665118a09bc2ef8a4e879b3c141a4877501720c3646288cf0bbe3cfa163c4d71fb107de80e88d703ee233419b8f1b0f5a36d4140ce1d119d07de46c88cd0b02231410888c10fb6233c26f83b91c3a177479987bf0f821f0c3e380b9031a1d1c39286d30daa00341f688c905e6196416282c70e720c34184828103c6156c463835304ba3ab438381d51bf22aac04885a1079a07dc2c9852714b916062ef88c10b02233a2c6c8cd0b1a235a2e4c4bb0b91163646182730b5218344674581877216022a5c4d707722ac2150c58d030a170c34490a9054218f4532831d0a9615fc30f432f865e0b5481b458181963cca0f4c8c90cbe234a0cfc65711a500f646a803d033e07a42c088cc8ce7130421845818a9216041088e2d14ea176c3c045499eba23620f4c8cd03d2235401e819f1eba152446c88c10ce6029450986cb919212f4469467381f201b406886770b03233c2c088c88a933d7446c84bf09c220dc3d98337118a231c4648b1705fe0a146fe8692833f235401e8549119a067c461458189ba20da0cfc19f0b0219cc33fcfab00ed19ce3df87c70f5e1b5474290b704e221e20cfc6b70b02067a316c63d056517d685d90b68b0323342c088c2826f04dc15a45819e0a17d446c84bf0b56419c3d688c11b7636d42c08a4503de23222fac4c50bea18b41a086011c7a190c31e8327056619b62bf861c8c5b231c312c85111a517d619a8f050d6e236425f8e85118241843d988c9107a231a2e4c3f70d9515262a488e911ee218c48f45498a9217222e7c24f0e59152646285491185172646a803d0b9228d4478890310c624ba2e4c8c10b6723140e888ce8b030cd48ae4549897e19fa1c9c5b30d61040e08185f4807b235401e81ff11ad0d6e13988c283ff07fc46742cb84e609d443441ff8f7a230a0cfc7e113b100f646b803d033d07a646288cf104221920cfc5f9151e23e41378860807b235c2e78c8f03d207fc0cf821106861a242c08aaf0596138c01e42cb83d207fc0cf858104220b2c2db85f31c5a052c332882d191a37e41ad87e707310b2e1a182071e29067e10884c5155e1524271819f0696192c2fa819d07260b2c34c870487272abc2a2834307263c5470681d503ae193405780870c4915261a18549190a311c34c860519163224336900b191900f62da834b01b617d401e869d0c5a1b322b3cc8d1c0632543398c988a93084478a8e0d03aa298c476435b97fa31d4644844706b507fe03c81e8807b084478a8e0d007a07fc763825c84b708440f8825b1a36070a205c0b921350e3e1a185c90a6e0e4a0f4c21d0816232c623886b01d215e464285670ac615842a4855f0aba30e463a8c8d19122c6402881e9148e1c340fb8657071d159e1a1858b1bc617243b5440b8422102c4658579190a151454d858b1c5a158c41682611bf242ac763454586861512205c40b09e20d0c1088abd106a232c2b38137156a158c2ae80f704c1159e1a182b50ace2ad241ac21106861a2470682391cea03e406980d7006e1a74011879987fe12022b3c58b0a8b17240ec440b8a8a102c2b1855d04c203dc48d440b8a8a244420588cb01ee237c539440b95160d0c1088abd1c1a08e441a89131bf2075c2b38123124620fc30d830708161e6448c4923801a11bc04a45458a8a17242c588cb00ce3954539491383aa38b418387668a8b24441a18211098a0e4c11d8de30a8a07543268e210c4638b41838e6492230d0c1088abd1e0a244448985630aba38b4130814b01ae246c0e182871059246e1088343163d244e26289130d32379c2164137826e237a489c343098a436c70684f51516019c24f8e57038610bc539846f0202246c41f8665081924461a184c512260e4c6f18343098a244c1c9863b1c1a2a2c0338e570cc2070c5398c8d08de244432d891a92271a6481386cc91db29d4183861b1882317c3038c5c88df08441a3846e91bf159c727826090e30bcc48a486b84de1d5c43547e190ca024c46147b98bbe2ab23c0c8cf0172) (ReplayFast.packedGroup 6 0x2cf44df403d807a25a42848075007a260c46381b315c500f6284803d00ea179c05b88c48bcf01d42f345f58cca0eac64645e78bce23140d984e5058225cc25a8b31066a254c389858e8bcf23140d985f4807b00f4284453f88e611b622f88d2889b0bf4438425585e62c7210ac45f08d2270a01ec07509ca00f412a86c10ea2085405b8ed9135e067c46b85df13ad0a4e32b8848842b00f427282550d821d441a08a4d0d5216841ba82150ded095601e8255229a0a4c41288d111a6133c236429384aa1c4c01e42558526209426982550f8a1d341e6c8d3119a117c25b84e6852700f42e090db09a6085446188cf04d2083c56785eb1ba214fc464421589a606cc10a84b512be218c4dc4215836622a457b83350bd6257201ec03d042a02dc26988d9066e1a0a10ac03d042a02a41e688d911ae134c7cc87bf0f5e0a4c2d09078879b00f40d984d315fa179c4ea421586ea0f3489b83750366113201ec4e50d7a00f410a863f104a234c3aecfab09a62d0210ac33f0b8a45bc7aa861f042a3c4a01ec75d104a233446c88c3007a234a3aec75d04d2259c42b88c28ebb44dc22681b31186067c1078acf1192233c7e3853f81721aca226c4d306ae1cb46da8f3908990f3646c88c3119e0f3446b437584d214fa06ac0d51036129c1ba473d899e2922390c143050d1c4e2e180a920f108b619a826904591bde4678c0711ad1a0e46b91211199164e10987a88a1314242c9887e8beb11c44bd45e784de05322f1cfef1e2e1f622f0c4b9131914262c9850900ed173e3b885cb9b6a1fda2d5c45f00ed164e0da80770a37146c7a2458f899617342c9454580663baa160c3410c8a0b043a8451ba1021dc2284c45f1112087c2f58aa089db111c640447189720d82226c8cf15fa27021e6c5e10f2d0c6632f8a7e854311c4276425b8c6a1a0c3cf87a10eba1ebc22641f18bc6179c52e40cf8626033a02dc05b1cc6172a096c3431eaa084c05485cd1c1a007e07c806701cd007628d83430d1204b412d8185003e084400e80d906964104252825d1bda07c40e141a18b9e1d8c86540a5820e206c0d0401f8a3604b412d801f05420f3400fc51b025a096c28481530d821cf42e19079014a0754555914d15fe007c7b8425b929a142412d815303c217d212dc12d0a36096c06bc689001a1b9406b850a84b714240a981e10dee2532096c51b0b1e14240a987130b56266412d81e1025a262212dc4eb04220d0c00e80d9069617bc12e825b0a8a0c62389c58f0a12054c8848713060e1b044cc872103c22412390c51b042200747108e1b21491c4e28d8343001a034c06b850b08de070c53b8022811b12c434e808c8b932bc4258458f8a36163c2e18509068626244e584d908ce195c3898f6f0c6243644e2458f8d820f364e883cd12ed142628d858f0b86142405490790b1e146c28481c70b86384c02180a91f220d0c7aa8213063a0dbc0e486311c1a01d42e44629863a0c8c18182dc8b9324b447f9109121e13742f58333053a383c48b862903c10a761998659053a1c8435845ab801a035c599850b08dd163e28d90f70a11146e2c785c90a360d042d590af0e7b18c4389c9cb0cae119c7d582fd1e3d1c46857863d0c86170419382190c3215fc24d46f792ee07444de45ab8b56258a2e7c4d90e7916ae28481530b56173c82985cf02a61bdc3dd80d916a5173e17e87810ded0a0e32b82828b5716ac0a985088b5700a42d581e1147516ae01485ab03c225dc17e87128b5700a48758269066a16aa145c3130fe5044e14581131ef9146e03a851a825b04b44a6451b9312146c4cc827b20a643bc46a43398672173c3b4451b8e22146c0f0878181b2205c3dd8a750286085c03680228a373dcc38881ef22121e0428d85db1f3a383a3c0c71122121c4a39cc0910d9a1ffa389c1ef1ee605444a64711a2121bda386c4a70b011ace1a488170d66066237bcf7312ee258c4e5826922491b3638783e28d67050c25380f88ca7118c78c463988ce15222facad3133117264e889630b1e09cc7b989bd1c3a1f1c36a85ab85fa0d4a2c9c3412161163e03a88d48b1b09cc2fa458187c60f941bc83bf004515d60c88dbb0e5a453a0b3c2fd02cd08be1078ad115da08ba2adc069042604422a5c4c90c622bfa2a4c6571e3e3eaa07fc1811b6a1c9c74e865301fd142603a802889bf09ec175910c891f02e478e43cd8bf20c321c6c999097a20a2186c5df04de349208bc6d505f21822088c111022e008a162c11100450a06177848e83ef28fc47c80bf11b9065626c84dd125503260ee8022807b18e47d540298192235401e8029119a06540fb8077097e3eac3df87af1d0a38c467c90670c6216844618a53118d07de0ca88d1108601da0cac8d9146a4072014c029119904de10782691fd500a646a80c9005204dc7ae819503ee12fc19b8281126a24ac1dc8f390bd63ccc3df80b90f5e1dd434a8e31063a1684532890c8503138c3258a6708aa12fc19b8f050cae3eac2cb87bf0f821f0c3d786d10da61a5434985a10c620a0416288f911e623d434290df0a950b16271864b058a17ac2a5890720f207547b880a5013e2aac28442c5921207545328f711556084c08e85088503138c1a488170eea06740688143028a070c6d441f789c6192c7828903127224747d587c30da624bc2f5854a832b))))) (q (q (q (ReplayFast.packedGroup 6 0x11b4568872d1b761aac4e0420f8522011c2d784cf09d21de436a84711fce032c3f940c18522005c0c990db0b421fac3228341008e11c40c0811b0b5e03041078ad104d20cd4117872d0e4e072484240c18182255a0c9c291008e16bc01e87350522011c2388193096a257c568872d1b761aac4dc41938522011c2d7821508e2133c27487790daa2b441488047042a11c44128fe6831f2b44576822c830702f485140d78522011c5b585ae808f060c02380d712760cd40c787db06c225420c7c0170fd620044a04183802e01d410c8183031e36ec39680f5032611b4156821e83271dc47e1418f802e01ec26a84e50d46063c0c980b9165a01a472a80f50d7a19943418c80831f0c14142834703de3a840a082dd00e2008c09482171c66063a10cc183126d07162d0804507b1060e0c18f4500ed060e00b80470ee20c14322811b055e2c4418d90f081ff0a1457d4047808e257c25a8b6b12c1011e06b80470fa627b406b8335150220043288646808f0cd4023846901fd011e19a804701ff200410c404785720cd426a81830522005c0a984b50af61db438b83d11fca1dc43b980b905d2011c3a381c50b7228144c88b6b01fe08841118fb110510ae615c89c7229e1cb46da87f713850ae625a8469066a1354274876d0e2e0f447f2877904e602e417481290daa3b5c801899a830744ec1b0896701ae11cc23f913b0936135427487730f5e0cf434a91610ee236ec0c0876d0e2e0c7c3518223017204a4393818305720fc224dc4d509d21de436a87711b760cd438b86a3017204a40c19003133911fe89d8361145911ce4a88733129111b625c896687e318cc4ca4315882e0f62151c5cb0e590a661428141022207e60c4831481af005c03a801720e60aa2066c7ef0e7e0a6200bc1f90522005c15184e5019a035c35e8a95205d03365a280cd11a50a8e148801703f2139415182a9152a2abc37243e9991a2ff42238c74854707e4148801709ca2a5415486e515260a8c1f486bc854707e427286c30546204c76c8a8885532d1403b42a38d86204c23f40cd816e07e419f8291002e084406684e507e23d542e2807715ba0a8c35e846c854708442e28db3067e42bc40983e905460aa423f8a0087e302dc0fc833f0522005c10884e50b1e1ae41f88077152a11b65a28a9316510fc6148801703f202dc10880a91bf107e60fc83f1016e11b21f8c1f9019a15f20fcc3f103f211b21f8c47309ca0fc416081f909aa091c27487711b6a13ba239c0cd03f223021f8c1f907e2033414880170f4611cc26a84e90ee244dc1e885b905d228144644473897212d449943f194420a441f8801683f311cc2f98a210522005c27281f909360b0489b8a02893712d45698219907a26520fccad309aa3f9c66588a90172176c89b8335043217044ab826103f2126a323c667128117ce066864709ca0b043ed85f28c8f1f4c2f9c4d3164622a22c1d06b132915f605b825309a613a405b87711b6a2304277cfdb11a5023e10b80d3077e028404744a589de17ca230cea922350c3e24b8f8283b7076c84540cd819a323a0efc34b030a08440ef833f168e00aa13ec4e508fe3b646d142418afa09042c1827c819b03340c28291002e139418786690dca129406c80b708c112961488017030a0c3c27286690dca033405b86bd06822ca410b8b2108c302cc46687e116ad0c3e5a2830e8897307c2238d5e819b033427282c10d79103e06c81c50d790fc61a0871083070bfc76b40cd89ca11fc0c14097812e0332187c82d0522005c03b830f01b207143d487a0838b0d042e090af0c8618f4193821904c218642b181c4861f103c49b42a181b20d2c0c28211067e00ac0549041094909e601e902d002d07de0fb8eae848f12e446c40c18dde3e3200bc7970b5e030401e88c1002e236412384e516d60b04129c4b71199091e5b584b511a1005e19b84b90302133c22f86471f860c7c00b87170c621dcc1748269048e0c3c13c8eb9118503061f885af0f2e00f423080b7099e20d4424812f0f9a2a7424384b90de61bc46dd87151c6e1cb43b8844b15a2259c2e281d514ca41e40e3820d0122224c13682a1017a030442686db04a5212641a84cf15fa254241ac461016e0d0485786450e6a04bc3e6848710a91cd63e98b6a87e316bc3cb803d081e0fc446088d704de117c00b88d887e31cd43e684b913aa0fc44e047358fb61cd43bc86d5129e2b144a8440f89ca1b04207482d816e234a207c751081d20a64c989e91fe11ffe0e889be8f47236c473873311c5122624489468f3f17ac2ef89ea8b5f1e5c01e879f0b5e252a3d0c361139d16be0d684b70b5e26ea3cfc9b10f3e1e843cb803d0f4606b426a89cf066e213c35589ba8f47139403b82c1025a06b441487ff03a21e8a414c4b503a226e2412c0cb12b91ffe26a871709d2032c3bc86d50fe72b444ae47db897225423e9c4b512911ea625c89ce8f4327343cb87a10f3d1e8e2348a308f430fc44dd479f807a252a3cbc47112d117de2fb8fc288e300f43cf8471007a1e5c3cfc1ad12791e5e4bd84e50f3e25bc16087968f3f2dac4ba4797896a25ca389c4b716d51bde4a9827312f11aa61a09020802f12e400b4683888e32322f3c50f0f45142610281c6836342fc75a405d80ba3fa208ec11d198503ce79c8508818306c406080f28a13) (q (ReplayFast.packedGroup 6 0x26602580170186133c012806f068e0a1418080611d8620bc4db40618d12103c064404b816e02640258061130d012e04c898b0132012c2f088528097026405b8075118e012c037823112aa0cd459d40b7813202dc2f08361131902de04c80f3110202dc4aa8271029902de04c80f3118e02dc0c0806f00ee14a408140f38132060406180f30bc22daa079c0990186023c037845f16d612cc25a849b15fe2614079863104aa25f20c0c1810132220428e898a830302644c680991102262c13a814d0132262c0479163130212dc42941418676065a04cc0990a7e068a096c6650fb2030a079c34306de458c2e3863b064e38b2063cdb51c3a26e204ec5f7018501be037809d0a362314061c07500ed027604e806f80de00f48b387790daa2c2204ec06f007a02742698333119e17ac3eb409d80de00f404cc07510a201da037c06f127a01bc0a0807504f224fc04c84d300de0ccc17b8e0f0bd6251a04cc06f028201d4460406f80de0264370897480df026403781408133074404c814100ea09e418c81a7130502660a0807504f2074407988cf1382012c0e884d5030217040968983101a257419982f7035a383c04e8099018e030c2f485e504fe072c39c818e81e707440a082c107be03ca18cc1d1058301d44674141828224f40a0848910f50a2618c8940830727b45ae894082830a2403b8183028106ae37a87c51f5502ee26a8181096a115c1fb81ab15023f9c6658cc50cba02ec16042998dea1f1433f414180ee087c5b540c9867e0c040fc8299050a330c0a080c8829b053446342cb84e209d44ed4267859621dc13888ee834f251c59b81a681972224065887e82330464133435b8ac60b8a1a2c65722850cbe5de8b93088e2ec2164cbbd176a10e45d842a180aa05220ccc31322bd017e72b806300be0662129c49107d908fe2e68e1283bf01d40ef803d118e012c150802483bf01d40ef868f0972133c2634231815217341a18e0c83bf0184025807511b2235c27286c10efe29341ad4103a0fe24fa030c51b036601d40308017118e2144030c06100ea13940f0804b00ea00f406c80f9118e02a4012406f80ea2312030c07500c240b4148804b09ca1af405288c300de231406c86b3020502962e28a51038d0186148804b00ea1704265902d00c2230c05288c501b21d0407c84a10d6600cc88b86650cae186c18380c51b26089c67b40a580ea012c148902d00c201bc46140618b820d0c05481c721ce14241b78e131eaa03e47c88a5900f23bf473b842b083a0c8c40d8207014a1e1411f81430cae186c69f404b80ea012c00b80b7118e01d405b86248097018403a80b711a601d40254103860e186c32b90e28097133c129804b167d018603a84e503c208c43a084a30f7603641a5818500ea040c0308025068a03e45908085065d01863dd81290e82133406c834b016e01d410881df005609742ed81e300c227d40a188c7016e23240f4827b0591040e03a8185069603643dd81030f022d4a081c211001a040a263cb3511b108c603a80b7118a094c29f80b70e7a139c3b88db5117a08c21bac79f06ea2782088c019022106b626a81ac895b1d3413e41ad85f206b224dc4b70c7e2c044d741ad835a44aa088c305022227c223fc30109590d4622d835085330c0414c4473898e1602238c4c70e1911be26b865286730be419c446d89b22292234c5ff10d50466335811884fb12dc13e443389b21d6a156c1a90559094e05b8252881f061c23743f1830a210213cc29104f10f460518592816f054c05b423f9c1a08fa16bc6890d39046619182d6813b09a408c409984d21f72000c09d000202621e6c69b01890eee7d5896086eb1e7c589433d867a2db41148b62867b331c56b8d18863f14f432442eb8cae117c2cb42c18b2217b41dd879283733e84396402f805e06e43628e5a827736146a783c91705044e09d8112857310f403b42af83a22682144c2890f2d0a8e428897e851321444ba41179c3a045c3e3427d89a2139a123cee9227a10ca047c075011e01da107c27b05d6374a047c08f048e00941078954811f01d41238025011e21440da8246811f023c15182ac848f01d410f875c848321444c1422f90fa1ef4444422d843e2244444845f158d088e6058d09087633fa110cc271b0210ec6b442199a66089c67742159f56283c3df420f836a21420c9c8ab0bd6177445840c1968a223204bc3031fad023e0da888080df09a43bf404786ea1bda012c025096e01bc02380b71199011e023806f004a023c0d98246811f023c27282c0811f01bc0238025096a06cc468406f808e009403a81b5043d009601281931d8a011a012c025032602dc39e88d30b9e0f32025c0b70ee236d44678e1d11ad0096148819304f2011c27281e101b200943598665081e0854144824109061e141078da2804b0a440c9827909ca011c0f080d90f76023c1e180e9048a030410c8145004a029c03784830f0a018c3608bc3171e35c4040804b012d08660c9804709ca1b0410a82c10366230c46788d91f9a235a10ac66504fa083e0d981e8832701d40238291226600f4839804700ee133c2d58859036a220a06bce9f22c103060d680478522011c01e819301821f6c06b419381ae12dc0c980c10522011c01e84e505822512060c291008e16bc22f820f09720304148804708e2) (ReplayFast.packedGroup 6 0x1dba00ec68906823f041a484e3030a131414285150a1a16642ce866122aa436c3b782ff05c1005e00b801c8053005c0144319802e0e32175c01720a50a7e00b829e853b005c45b4289802e22ba140c017148109fe00b89ca84fb005c4a64279802e227212fc017121d095600b88d484a7005c451424f802e27fa123c01712c508d600b89a68463005c4d9422d802e271210fc017111d076600b8a3883af005c4de4177802e22ea0a8c01710e9050600b8a1e825b389c715411f8236191421840cf8bba0e1c2318176801f08b4716800f03b20c4c0f78347019e08143bd82de81e72fa4069cbef073e2faa067c22d1c5a003c1cb823c819306944a7400f845a39d41088e2d0bae07bc1a3824f064e29bc0078613046a184410583030192036406d8c8f0e7613ec33b84e300e6087a064c01703de0d1c1168e75042238b4127832714de003c11a861104160c0c01482e90c2616841988df90bae176c064800b1d52100403c86d7019e05444a38945127e254426e84bf0281033e00b800b00520cc40f081fb09f6115424084c101a603cc32780cf0ca205442cb893e81e7034c21a86310d2e1eb46da81510e9e252a069c4bf02a22512064c1ef04160c0c02980c901a601b404a40d3a22201f2064c01704160c0c014839b00f201cc08f80f309f60ebc06984770c4603d40968ecb04622174064412d818a31ac6458a5717a103ce15e8c8e801f08b411e8205001d034e0a480ce801f003c00c80110bae036c1a38e2d045a093c19381ef051a3b8c0a4807b042237e40698deb210e05cc123812901ea19442ed80b909b21ab43df87c50f5e1bd43e587ce801f08b411e8207002e08b411e81d7068e38b41278327051a17fc2eb81ef043a091415b8255210e0da47718e79028a003c129807501d201e4014861f07161af409684f301e504b61a3822d1cea38b41278327157e17bc30f86bd047a0e2c0f79087051a3b8c73c8369027a17fc2eb859b043a091415b841509e203ce0798e991da2250a079c47506ce097c13b80f30259097e38d87191c76377412f8ceb17be1fbc66b425f9d2a079c2a88d6c84ab08b4102823c84a70514700424f8b7e440a118c1a505ee226444f84670c6a195c517422d8106175a10fca4b09f1020e04180f721a505460d2815083f706944a841d98422440470641cb8bba195c0bbc4d70d6a1f043e18e370da6094c224413d8d161a340e040dd83aa0cfc6fc855b198502661888cec80bb005c10a818300ba077c06e813d0b42170c2e281b50666411431a86970f5a36d47868099142904f600b8215039601c406e813d00ba077c50e865902ee004404184a9047a0d0c35e8665040a35120bbc0710396037440e813d81d243fa06ec071039608441a580db01ba2afc09e819d093e087c0bb8d1b065607620bbc31302ee041a0ecc2111a363c540ec832703f6097a10fc017069601c40e580db027a0674250805d007a19940748077157e03741088215143a33dc078821f16ea41747638313051e171471483270b3d017603881cb00ba3a8406e405d827e0c0c02e8a7105c60a3433086550afe2d3a02ec0e900ee0d2409f8303042a060c02e8ed50efe0be40788b7083bf005c4cc41cb80e2005c7f6838d03963fb410a801701d201dc26c8a1d0cca00f40ef85c3068608ec0e4821f09922bfc3188999053a262210fc01709b227141a88988842b005c074829f0bf61c8c03881b71fda199486081cb14ca170c0efc6bd1a4e03bc5e341cb863a084c40f41b780e2068c108821321fe014c01141b5802e274a0d9c01713a1023e00b808f142106b600b8976834f005c4bb899913a60a044c441a394ca41346fc41979142089c1148b5e831f10341b28c8c814b02948224183802e26220c0ca7d0e5905361b990350d3210b200dc5c100362aa44078f9082730d444b0404b80960ab2096cd211a3a0e8c67e4125917e06a409289e30c662792092c63513dd040e00b89f881e703cc679867d1a2d03ce33d867919e1032645a81251165030e2718138817718ac2f88660816f07bc7c0409d84de06da04cc2ef049d023e00b8a2910422892037c0170e45012e3968dbb160500f68608017802e06cc01e88d3009600f400b81b309ca077c0f0404b807a3b1400b403d802e06d403a808f111a139415e803d04220d2c0258881013a220c57787c50e9a2224116845f015609f4443404b802e06d403a804b1126087c175888c8097005c0da8075007a222427282bd011e223411687f708be14a43e284ad110d00f600b81b500ea2234025803d042a01bc025803d002e06d403a808f111a133c449835108be0be4445854b0a9101be025803d002e06d403a888d10fe2244137877e8097005c03a9132804b3ee41ae40178096009400b806f042202641a5812d013b0cfc7e0813f06020d8c335909e813302640258017016e030c25e89408133026402580170972027205bc04b004a005c03784e5152a11fa04cc04b004a005c061806f013202dc4a88061229a1f4c0c140b78096009403785ff002e030c03a824520d602dc1e185c515ba11fc4ce8883102602ec2c140b78096005c06180250522126c5b540998096005c061802500de139404c895100c2163c57982888133012c012801700de1394061906b0132163c35f9069133902660258017018641ac04c87131321))) (q (q (ReplayFast.packedGroup 6 0x24c2fd808f0366103407480b3036a170c1a180930826081478a44138bf603a40a88c58812710340d980e90126126402e804704e2104a24cc0e902a2077c1998f8903ad023e07481d7011e198c244c26d0359024e049829f0305024e0c180e902a201741828047016609c40498b66881b12240da43b3836a12240a98e7d0631093e0598b51076610341274497853e087a244c017043d0966191825888df180c64340d381a62c3a22fc65713f505961d88a7302b6059460f445d8ff6011a1ddc3450775115e31a8637139110ce2838a0a885718d431b8a3c883b131400b44158a46371a0cbc1971945104e3bf8076881b087c049c093046110062aa85a287df44bc44943ed99de311c0b08be086f70dec89c854e87bf425c6d443bb9ad2362c1cf8d5682af08241018ccc81a7097c0698be902ae305a069c39f01a6055c60c43b38126011a19cc96d013a26a2037c21f030606b40ef806f00ba0ce402343b19a5234bc1d18d30875717fc037439b85fe2b221cbc1a512890e360d2894682bf3004649815f18c10dce1b18369834a0dd21b1c36302ca056c61443639a7a05746094361892e379a0eecefd06dd047619f81dd02390d762a1876a8653206c3d8430d86521722178cf7f06fa378441d42ef89322e82163c499152d0b16163841284b72734074813904b50a061ae8faa84b701d446b4139827206ac4a741399122096c0d98139069205bc140812908ce0ace7d587630ff104e644881b304b6266c0988657138e3eac09c87c1135238dc23789be850326fc4e38387027226a212dc45d1086195c17d825b0252266c1a4816f002e0a020bbc635066e1ca43f181770e5d09be26285bc81b3089c023402b802e17fc35f802b0bf20c340d6402b8bfe005c35f834b01b200ac70f8e2104de084412e851f0566365411885a503690ace0fe9168805700ac137c017036a011c7e681d6841b35dc6d183a11b4904de11a8137019e02744c741379342000c11a83490eea02e47a480cf04de387426e87c7026e41f436a820d06160d4c02388cb093a0bdc4bf429d85e2263a123c4fb1dce13d2085c657144d033e782810b12e6091c09c8f05053a23f447c80cf11e90a764ba82fd107215e44b6413989c6192a085c1390216138c159829d03390ace7828349056617740d0896a85673c1412388c4853b04a413dc65708661d8c70a425b87ee11b2123cf050bfe17e47a489710bba19941d58d9882733c144ba410b9e0a25c2023c13911860a74162893b048e0ccc17b810b12ca096c782804706a61cb46da8e1d12b9096e0858965053a04e4461833310fa06bc87c895c8217042c14e8247058a24ec27187ed1f3e259c4ad84bf1c620d8c3d6413992c20a74162893b048e3d244ab827b09c60bbc6e98129033a0d2c03a877f228e21f2085c139048e042c22a829d058a24ec271851308ee2584461895909b20bb4177865712ae0d240ce812904b6259c35b82b312c9042e14e8247058a24ec0858965027239fc23b88c312c2256417782b38af220e209cc95f12c2136409c829c8217115414e82c51276091c08588c31e9239fc4ab895f12c2197c26c8f6e8217091c162893b09c63bcc27c84c112be0a74148810b12c10a76159896712ba091c162893b09c60a7443e8f0512a63ce43df87c10f5e38dc52d895f0266192c461895912c2195c2378129026206741a48956853b2584162893b048e138c1b091470696067409485b501720acc4b3895d1f56195c42187c10f86257c71b86d30c960a721b0c961056644dc4b38247058a24ec271912510860bf44af851311850ace4ae82b312aa091c162893b09c6061426286b712ca0d84782834b0b6a21f40ce80b904ea18343f285a1076e0c721b0c9530566255412382c51276138c34483410d6e259404e895706923f0400e821b1b850ace4ae836912ce091c162893b056621f4782895309c63ce43df87af14b60d821b4c2c51276091c2718365898a13e2159c955048e0b1449d84e312ba137415981af11863d2473f895712be0bcc32c86b10f7e1f043d786d114b6259c26283410c0213dc3188f688567257426e82c51276091c1598967226e20dc4ab8f4911860bf41aa872d06c736d41dd42b3848e25741b1896512aa13141a086010d5238f4321863d12b60acc4108953064e19b21b1d0f904ea0cc489b860d098a3f7a1b0c95f098213e217dc4d9108a1ac2177c2c51276091c17d82ef11863d244ab42c592c23eac3e286f5058a0d8443e42c5858a01d44614361960625721aec7630865033e32b80ce858b069483f896081ff0bfc07f41ab835642ca14ec3ef12b1042e4b3810b12a90a26305874e84f3140c863425f984234c40ab8bee84af394425242538f1a0ecc1948317008a168411d84ae82ef12147bc408f811e0a7206ec0dd00e22b2404f8069058905460a882f303bd054617e817702a20be412f81f58e760a7a0bbc17705f2060a0bbc35d05d2095c0fa8279107a0a240e8817683eb0a141b18de51fda29c483984cd017207d41448177026e3c5c75c825284af0a14174834f057a3fb453890730172078c144825702ed0d7614282e900de0a7c2fd813f1bca3fb457d84cd017206dc0d681d7026e091a06dc13f1dae036c4114313862642621a8c3371f0d0cee05485c507c50cae1d8803907010c76344915521b6) (ReplayFast.packedGroup 6 0x5941b982071c56080c3ea85f5048608ea046c017001a0d8420e805b06860774036807906ba10bc40c86451096190427d840700420eec2078a9b060e186c1d8400d8686005c0ee806d00f20d7402d840700ce142c00680d303ea10d41dd840f02960a1c30d8d3b07fe107400b868909e2099404640d380b604840068343002e0774036807906ba019c7ae841d0bf203cc06984e309f21a6416b836b0386206c07c40d380f2003402d8121002e3d742fc80f306860774036835d080e00840338029083a084434c82d706d605240e18239040e034a079c01700b60774014840906861dac11d82071db6106c0b080f2842300345858c8e8243019c03681dd083a005c1a186890422084c19083ff061a13c42718e3d01ce08cc07c400d8686005c0ee806d00f20d742038021005210247ae8209001a084410985f90706106c33b8120801b080403c8067040a005c7ae820900b6101c28581dd083a0d0c344823b047216dc2a6808303860ffc25884f10ea20cb4183800d1dca15c202dc2e5002e10742098ecd03ba00a42048f5d068601e4010837b080e0eec02d841b02430da4561405b8686005c7ae81dd081200a420e841305ca01e41bd840707763b34036821d071e38ac104820302420b8c02d8079080e0eac010412182960dcc5e485f502420e4c3ea43bb804238b41c18207040629840418260870719941dd42e5802e3d740ee841300da13ec70f877b0bf20e0c033807905ca10d40108a9b081e0eea21ac1c3012a03e2215c5790041106e6428a91188d104e03c8480847f070c55941dd802e3b840ee823e85af005c27885a1008a1a2420d842305ae1534206c08b01f103ce23b8efd0852008420380f28813005c7ae825a876725e43ff894e875711d42bc8d091af2080c10383aa811b39d420e83430d1200641ff808c875703145da8d5f19be377c6a6437586ea04bc35343938032004c0734387990a181c623436b87fe10d21aec6d706ba0dfa044c01701110d9620e84c501110d4e01089e718e509767228f5104b90ce61c3802086130c2472b43318bfe01bc34786bd007b00f43328d9e861332c47d78398860309c422f42ed8be215fc7fe42eb95b20bac5b0822716f90bae1128229196d0b0e0cb8046855f1a3c03742a3904e3a5a141c2fd225108361ec86d683eb01d43dd8f05002e01e43c0802100c607d435e8209090600f4332820c83eb1af4175803d21c5036e18180da827f21440c14089811207d410f408986821a2414182a306020d247e08fed027e022489a825901c10a8e347806f053b0eac10f4283843e0af414f424f86d6008211ac451091a113a107c1ad03ae217c023416988ea00820a2c41714650096233865709b2009201dd0f3007504de32b8076825b36d47ed807681573e1482c901e804308d405589ab026e3a644a181450d6e26a4270802112fe0ccc17c8f4d1c1d00860108137128608d405589ab028a138435b8e9902d2263c1798659191a1ac41c9812d0f820c2419a8725058625640f1905a82d3008409b8943046a02ac4d581450d6e26a474c883d12da42247ca4021826e250c11a80ab1356051435b89a9119600847de872c804304dc4a18235015626ac0a286b713523a6417e845312da2b4c4c780210539051609b8e9902d205141274169826e3a644bf88511349051609b8e99028a319c4a180ab13561d4418089a311960a0c4d24145826e250c74c82f305f2263c4bf883d028904de11a820f1e92263c05589ab098a0a8c4d2865b09c613dc22a813705e6093c26c81691f760cc488f42a3846a02ac4d58137041e3d244c782f3110a138c35b833913520d2c13a89a5033a3cf409483091ba5083e11a80ab135604dc44288cb1bd2083c35b89a904ea3f3c55d420f846a138c0558365135504de05589ab046a04dc51a89a8828b0abc4b640ab828a22143478def134a083c26c82ed0156250c3ef906b12da3b444c740ab8156267c1768003134a13641078145110a2684410896d0422214441b897f093a263a055c35313520bb44d2820f028a22144d089fd12da02ac1514353934a083c0a288850d1e37bc87c89a085db26941078145110a011c13886571f91083e0a28de9046a3a642718de5131e1a3c6f782f302d337a411a8e9909c637944c78aef0f8e1b5444288111e7a25b413a8271069616d44d4895922da06dc094820f12fd051611a8169131e0bb474c84e306921dd40ce80d100da0512176c9a500ea232c3478def10090a7641e897e82d308d41a98e9902d2232c09989a3108626920b4c23506a63a64782896d09c60adc14e868f1bde08d432c8ef91346299c22a89a50a922bbc176846d02623cf431887bf0f8225fc24382690f5e1bb44ac869503aa1684798810902d10d4e11a868f1bde1fa44a18f0512da0d4c46590710e5a36d479c89a086a708d409987f5134509ae0d2887a849f19945118c8c816f0d1c05b41038306077c204827c811f10ac4c5406f876609540da840d01d206cc047824f02a201bc2948103060a077c32c8665093233da081c03d00de14a4081804701d2054413883530e5a36d47ce86b080df09ac10a806f0666060a037c0e902a2075c0ef806f1f1109ae0d681d704d6011a127c40d0bf60c62049c20304c1023e20681b3036a024c2fd80e90826023c275824f093309c40234413881a)) (q (ReplayFast.packedGroup 6 0x3564ef90b2814b10cc715409f82b21082047c52d0a663542044c2f31f1501be03784e31f3e0d2440b8f49033a12040a1847080df138c1a48775033a050c06a403d874a3952015c335008d009617f90d4802f00f4015808900de011c06e802b007a0a14012827d03ae078400b81d105d241b40d6403d8306009401e825503c20bdc00bc02b004a09f40eb8089002e06d4037804703a21ca40c081ac807b01d4044402b842200f2012c089002e06d4015818300ea009412a402b83ae02240fa81ad1e721efc3d78017036a0cdc796822d005601bc023833f0e42205c17f81d5023a08fa015c1d7011207d40d68f390f7e1ebc01581b3002e06d419b806f008e3cb4116808f03aa071c82286930d2a18c42d090791ee2027c08a80d2811f084404481f5002e06d401581b300de011c05281a68113087c044829f027e09fa044c21f0e7602240c1808f0441022610f873b00de0854023406f843a01bc0ef82170306022424b873b057a3fb405c80db041d022603a8217030602240da806f03be087411b81e103ea075c10781ad01723ce435987bf195208c211bc23703ea06b443181d6846f085c0c1806f03be09f411b8269107a06b211bc217030602245704217853a08dc10b827c853b08dc00b81b503ea06b403a81d704d2095479c82f7081d08de10f827104431dfc13f421784fe01d42a3825480df0adc10b806f036a005c14e4217842e06cc15b8330842f0bcc13985a70c121cb41a884851e1d07666988d29065634aa0d1c3bf003d009631a802504fd054631a8638828331d4635832b190904961958d8c82230ce46b0410d8c6a0be43d38358820711a43ab889080e701cc17340ef989210e462240df8442112c21e8439183102165da8bb7065a2ec2017c05d01d200bc23d8077057a0212057c1a9129d025e316826e811f017407485fb092e054462c8303020601da042c497027d00be02e80e9005e0af40a8817d02f22f340b98bf901fa00bc074849702a601dc042847d080a056462b8339011e31741038c2f021a3cbc631408f8656315477e8c63021a30bc1c5870f06de050431a81d8810b32342238407005e03a40be815118ad01fe0d48946805f025c0be802f01de0d3c5d5402f82e6025c5fe8b4901d201dc23c807100d205f40bc8e57011e021404d80af00fe31d41908c5917a231ac07e832b005e3214061c207018902de19c8c74810b2d2404280e900ee15bc05b8ed7168902de2e284310dba28cc75285030a0a17f4490408581d202b4042830114ea451a047c0e900d2094c04b8b4900ee11e40be817302f2000c05b854101be0064042808707a2023c1a182a90736178c262879509e212c47df87d8811f0444061808f0fa236ca088c20703aa176438240df81d215045a4807100d2008c869811101be39dc11b8a330dba10c206fc0c306861734178823b14662a7a061c5d9011d02de0be81731dae0aa2047c14f011e322a04bc17d02e6017459580c3012e01a402e80f101d23b041a78b70812f0aa405b877b012d030e02e817302fa01a40388479165603a406f8ec1042e030c05dc0b7012e02ec57d40c381d201dc332837d1eba068c2ec80c3024a1f621bec66505ca0c0407883451711030e5c38c8a80bb03a402e80c31e920df423d86e70cca1ec4218834501e2424c5c4437d80f6101c21a80f101de01ec06184e31f3e3d241be8133055e19941a2843b085e020c5d7832517810df621a80f101de01ec06184e31f3e3d241be8665068a10ec227832d064a3572227cda10656356a21dcb7f01062eca1bec07b00e2030c2718f9f14ce0df221ac0c31e920174218c26d0be90c6602e8275140d030e244805d80ba030c13a81b281873d2406182a8811f09d4047405d86323d2402e82a981d20aa2180c6650602323218cc05d01b60c6202ec0c304e2017402340c381e23d240618665068a00cc5c4442f971a0c945bc44219c9e0b8a20ec9450352221a20dc12d0e59102e2058ed10b65102e46480290152102c07c436d8752455c1b644139ac60c946a8440f866e1cda204c36507dd100619c8d5e87df0ce40e543bb874e37c21d8c42b11210eae2038665031d0e8e1d18c7919220c9463743a387460cb40108c68874731dc1958c6c874326b44df869113810e7e1f7888a873b25240d4888a871f06a4445863311250e261958d5486f70d941bd438389f63e7c24f84c3153220c434c84311efd0dee19c8d6e80430e8c010437388d600821b4c46500410d96231802086bb1164010432d87420082195c39f00410c961ce802086430e24010430d8aee008208cc32502310976729825c82ef0be40bb401d803a022206ec30301b9047e264811e85cb03dc2a2404980921002088c01302210b5e7798016855f14e4195426f84de0222067c0cf005509ae51a801684cb0d948aa423382e6201a109c15502c230420cbc21d0d9a065a108c6c10d7a17fc15741dd954a10ec21c8c0e831f063c5824165844e14b412482770e361c643c48ddd09fd04e66048aa5087a3412090c02108c61082079cecb04d5034e0368067004502563028f2a80ab015484787770291023604a826080b704e450d400d80ea005c02d81dd005210247ae841d068601b403c835d001a3b3427d8361085e20646f586410c8a1a64425808d0bf20e4c069820909f9034e2fc84070042) (ReplayFast.packedGroup 6 0xc07c819b0122070c52f82b50a9a12c41fa839701ba07ec1c684bf07720ce426b8af90e89070e0a984810006019c0e142778e0e1c2437d871d154609dc621448d9202005430b848d0967101c0a0448d80820d6c0a9841581e60d2e1d2819d069606c21b9cd0b018a05041b98201069e34c21c4ccff065633ea144c1410762342c5c18225008d07ce6c483891acd00560f980831202101c00a828902820ec46b08b831a1603c4444833900ed0ec620a832b19fe0ec45bd441596ee33ec1d8c0f107610cbe07181b1075a0d1433282bf9ad2362c1958d568513014c79a81b3040e29b4041869f14c240ea0f9c40705122ff448081410a6a38ac0ee81b30ac6082464687d501d607cc17182bf18b10a2600a804100ee0d6c0cd84070512044624484af02210a2600a804100ee0d6c0cd84070b4215cc29a8e2b03ba06cc2b1832f03e61d4c24384ad091a0a22206ccd9065633521b9cd4f1ac2342c6708ddf176d025620b80090829005602082130b4201141ad8003012a05e400a42138a9a10347f04095893a101c02084a502820a7418a83730baa1a6472884b300ea00a4240838d01ba0dac109833900da080467f8d611aca023404a44b3874a01d4068848106d6034a1b9c00d0d75070e2d080450a9a3c940e14041920212cc25b84bd0a6a38ac0d9856114da0d8417883010d3201041c5837300ed12f648084b4896f240425b44b9835e221a259c901096612de30b84b5880e0742259c901053a127415a81d086e7195c20e8373073a093c6ad44af885608c2256c27510fd084e12f821309532fac1958be8894b01b436b433f867e420c82a8022893b185c14e81b2893701dc24cc33906ca357a24bc6171c5512461b48400890b185c19341d1890a074223bc4771a1103ce079901c85e30bc4641448d89121774118448980fe2222243c7f1112108f611e8d490a5e35ca11ec5270a4a352a0d3c23d034d02b605680b3010e1192242c4851a9e0c946b0448583a20cb40108d468907032c43d447d847a117223dc02b06ad11e617b81891c1110567f084b0871f105444441db871e076c1ce447799fe0c9467d44759b0e35f41968d6486e70d941b989c283a335346af832b1af1005e0e8801680df01bc00b4471954e005a236ce3f002d11ae659801682b3056400b41df83be005a1ddc3bb002d11a6656801680ab015400b43838706005a232cca7002d118e339801688bf1e5400b43298652005a22cca99002d0bbe177801686c30d8400b42c7858e005a123c247002d05be0b7801688a3200c00b409d813a005a227ca2b002d112e5098016887b19dc00b443b8ed6005a21ccf9f002d04ce0998016886b20c400b442f8ba2005a210c569002d106e2da80168827299c00b440f9cfe005a205cf5d002d0fde3ba801687a33bbc00b43ad9e92005a1d2c7b1002d0e2e766801686fb3bcc00b43638c96005a1aece41002d0d6e278801686b311e400b435588ee005a1a8c4c1002d0d0e23d8016867b1adc00b433189c6005a193c4fb002d0c8627c8016863313d400b431589e6005a180c4c5002d0bde261801685e331d41928c6a85d307fc46b42c5990631d41968c84853b16b40068a6c83ff0b1414e81f503fe102c46041e18cae0782162c07908560b12173c3151efd0b1620382c5057a3584104834f1a550b1667f82bd91a60ce446742a9977236146b183eb03ba363a14fcba719fe342c1f581dd1a1d095e00b84c30aba095a14ec7b90bfe2832142c3270c3109fe60b8c190656308213ec059196109a6363859b01f109563e08e37046908fe036914482331dec08c423789b61ad43e087c31c6e1b4c224823509221ff2118c0af112108b61818049014a0d6c2c5422b80720bc2110c22b043f08f40234217883643b210ac3f706ba0b12108c0f30051083e1a78d2c83db33c41048d1683c313646d786b083bf11ec469847b005211dc0ef86b70b820bbc65383ad0c3d077e468884311b107760248a9a82bf0d8c0af41db8c66227a0ebce1d0bba183a09cc1dd027105263f390f30291074626181ec839f03dc1f1859a836b104c6bd41b38092162a0bdcd511b0a0cac6b1415794f63422058c2491055012610185870a060ad41048535009234cc29b8d910a76031429c8d51006239c437c8ddd19c616146b180511d2a02c43d281d0809301242c38503056a14ec06282090a7214d429b81570e0e1bec0d98cfa82af0824058ccef199233fc028872b0ab20adc7138d12809314ec06282090a7214d429b85850b0e140c29082b502ae03a470f8049048a1d4c07183190361012611381cf0df237740248ccd1d2a34aa024c0e9044e073c37e878b0df21e3c6ee81b51d2a351c6b38d65052e012430187651e4e2ec44c58b7b078605ec05841b581d233546738cd919ca0c9414b85530c06337c5d1898b005e076c75a41578a4214dc29a8539041214ec0628227039e1bf438e86f91bba140c2c382b50b0a387c0eb8b19069e06d40ab41d784ee180c6b28e9519c9073e0d981cf1a6e34a20e8c2451dba363a0dac24b1a6906ce0188aa3043239c468882271b2106b63808ae6834f0cf4023418382e60ea4736418180620dc20acc77d0d761dac1888e06827f1014240410f8dfe1b8c08740d79f76121406b411d85f20d543d9872d090a403206ec1a51295036e1cb85a9008d)))) (q (q (ReplayFast.packedGroup 6 0x11c0fa82d712e227043aa82fd0581025e04b846c84870ff4311846284732d0c5fb42379faa1b9a0ffc1ff0202070a109c41f03b2056c0a0420f8662202a0ffc28702c205020fdc4ed1809005e21e844b002d050e1a48143033907c622b89850c6626320f6c4d91f721a120f1c3550029037606e88d280031b6400041459a6a19c46cb403f807e2f4c8a2814507b505566438c2302b608246994059875e026a00ac0590072005207dc2bf02d2360407d81530901043e303816481f732342138bf3080a054c0aa81611dfa00e469c8d9b184e081473680c503860a6c01686c901f6043a0dec35b007906d669a900f1a65059e1c48d0a82af00f402dc4810043016c20382c502ae00840da809b06a20e2c03a8167005106d60da815780ea05a40ab41b5880e357c0da84510082320a0dac1b500421ba4203805b00ea0ba430c82bd0bb6114463b88cf11a6195c11b88c0836b101c64181b5040234bc0de81e3069e34020f1c075057906f62038451190606d41008d2f02c2056c0208bed1bd6306a0dac1bd036a320c20384510082037432b8d6e837b01d402d8c83080e2e0421a832705d207fc30981bd08e906d603a843500b6320c2038b81064e402c23a81b503fe06f615e840700b603a466d8d011ada092c2888cb5040a0d3c69741b5990611440b3c4070082357a0afced70e063b5c3c882e280b7016c0fd877c80b701d402d88d306ca016c03a802104062f640af81e304c20e545d2840111f1016e010820317b2057c0f1826100b604242288395036a0da42488ba502ce27720dac02104062f640af81e304c205a45d2897482bf00845ec845100b637ac03a803904060abc17480a504120b8c0af81b50d4e023406e811502d220fa0dac021014a2f64228805b1bd60e5406f405b83e2016c0108bd903c606d4107839500ea06f446241e381ee0c9c30b8434836b01d40108203174a2f6422887d5036a055a02dc1f100422f640f184a108a20bdc03a820305d2084c1f280f700b61f545d281b586d2037202dc02117b2078c10984a105ee0f94054807505d207c4107839502d207b403a82e901d2016c13981b483db01d4174857303da311c0b08be2842700841578bd903c6127c79d820907ba0c9c6f1869904f2145c2f3420f80422f6401c820304c203dc19384350706185c1e841f183e207ee30a832683e3157401082af17b2078c24f8de31e75078e010843917b106d60da89f283b7003486d870e820f0a3c0a58665020e1eac31741bd92ea06d6248897082eb061c1ff83da82af0d94469413586a20bdc7454021864e04d425a81bd004203dc22c800906ce26d40ba81b50efa055a0bac48b0969008609a8bb5026a00840f180b9037a35346848249096a05d428685610aba157c6af82611afa36041f58a1702ae360c6bd82070412031469786711bbe35fc10e8699219d05d60ba84b483ab1c1c37d8eba826b06f403a813482eb06f40d9402182ea075466a8021064a33841ca8cd883ab080c72781d082eb216c0e881bd02ea337a0dec4b5058e0c9c30b846500ea00a40b483270bfe18541ca81bd040e069a0dec20701ee11dc0da80e904062e94062882b006235320bac563036504d60b482e880c71e0c12487090e3a03b2026c397019216940fd403d864e0d5401e404181ba0ce41c6403d991e0d4419084cd064e0d6401e840708aa010415e88cf11a6341c586820f0cae3eac1a7834d1aee1efc3e0866502ea0b440de8e370da20adc60e8cdd08921a14026879d07f60fe418687070e1607c41588237026901061938359007a0e341938359007a101c6478d6b0672037201ec331064e0c841a88480802b20cc01e400980061684020831506b600540048063008a084c082c173096204140e14063801200547368040801300540318041002a07540488173000e002448081410a6a38ac79a81b30ac608245368c59067e1a7c30d8243150d075600a804102e60024048804106b600cc01b81d5093a3cd40d980f314da0c4c34f83f1132e08e20eac01500c600cc01a8037120200a4048801500821154413806d00ee12e41d880c505b6362c5f78d611706342c6a78b1505120584221843f01e20f1c1e2839b092622043688686812302442d08045002a01041ad83150006025403681c3020a084c25841c380aa206c15041bf9bd622b401a81438692050c3374095802a185c0df8041012a024403b82a31cda00dc16d8657057d0256020809109021684022835b062a000c04a86d6837f018c00a4091802a05cc02040158082005430b833d120202440148359038601dc0be8179037e07540a081f3005e0e94238832e805f0d6420e839d03b6093c0178cfa83ab0d640be8179037e393c15a81eb0416297c17181d507ea22fc01786571a250fd61a28d9a837f14f477a85d9037e3bfa1e7c7e71cad070e048807500510246203800300820d6c2d08015008a054c24083150bfe185c19e86131202123425980910386067406882130636108c7be80d2838703dc074839701ba07ec0e183cb84fe0554143c4a917dd070e02980450006108c01a8429076e022c0118287038609fc25f815b025e2c6c34a87b50f6e1d240f983cb079e34ac6b08d6519fe0814100840d018a092c29843cf865611142208b150e3d070e25f8b4d025e2c6c34a87b50e920f3a048c5a1008a) (q (ReplayFast.packedGroup 6 0x63a034c075003601a204ac1870f1a129c129408382d205aa038c0ef191901a6118839d04f61222011c1730045016603d8407004601d402c806900ee006c0528111023d01a603a802301be01da011c07500b2008c00d835906860d6c18a800300ee101c0418097036601c4034850f1e46025472c8ea90805025600d834300ea101c011805900ee020c04b8203014a07742b98261012a1224118829f0ea612b204ac3e900ed020e1a1840700ea01dc0be835900b2006c1578ea51dfa04445fe8407055e006c03b8111010610cc6464083888e0aea02cc075074a014c198819d06222ae4011801b00b2113c04182e5012a0d6435d822b0ebe0d7204ac3311572006c041854100b201dc22783ad080e199409c40838036016419883a500a6067455c802301c2028c04c85cd0d7501661988ab9074a06741d6802300b201dc00d80090106195c33280990a82344a02cc33100360d0c123402380460164049c3311571016603a807700360c9c1ac834302fa024c02c810b013e029404a410b883e0c9a04fc3270686025a049c32706860d6403a80770046006c20f8093055e3a9408884330215024e17b8327083e0d0c177807700360f84866809704ae024a04bc01b02220502011c075064e107c193817d012e01dc01183ad0cca195c6a2834f1a4d008e04b807b00ee008c00d84af00ee195c6bb80a51ae9025e03d81210606027c090801b00f608b404b830302fe0e8c3d587668243025c03b807b0755025e03d840700f6025c1ac812708663a941a9409780ee006c052822d012e10c4060411f880e0b1208dcf2b0bba177c4b8411380f602ee05d835906c2047a05dc0bb00361aea05dc35900421d4407a840f0226006c20380bb192e326c1968c8082270c1408d83590036081c0a7864507a102ee01084af09120ce41b28d6c810b04cc042813500ee04cc40280bb081600aa042c113010a270442189ba810b02144dc41138266102c135838d05fa00ac3ac89ba810b00f408989bb108604840998135010a26e209ac1af1111021609089bb02660e3419883630cae07d4203813501220bf441c85730c32021407d41358242044c4dd8133071a0cc420984670cae136417e821d1f76011c0a88631067602a44c18427159504ce00d88ce82430cf400d8121125e02ec51b4121866e006c4dd8805119d044e19e89c08177201419b89c080270cc475a807d0336004c02a40ad86722222042cf030ca9017600d802903be10e2021c8431135006e03d801a80470ce4244401b8046006c203802100ee0c0c0b8866501bd008e203801b004201dc02180ad05ee0e2c01182c50cae0dec24440238176006c0218039015a10cc1c080690cca044c011805d08e617142d883d3010a082c2b68f171d91021600d803907020bdc1c5802100ba058c0fe91170236090c0e0856502420a9c0fc80e3169202143a980cb1129048608d83611e7502b605d801b008600e41bf85431d91010e05d8121008602b2090c05d019a006c24240cd879a087a05dc01b080e0744103801b00ba0744010807706ca069c30b8d82815b006c163832700ba0abc5e9861719a1025e11c8c8c80bb006c010809700ba074409a838b00ee0b1424c848880bb00cc056914500ba0bdc2428aa90631017601980ad228a025c01080b3081603d423b80bb0932017444440ad812e04cc0568bd901770084178849b091102b609980210066080c04b90cd090a01dc06686650abe02ec08983030cc2046c0b6820700d23b5c28a815f018a15bc1118021228e011c10c834f01590336010812100ed02ee1218556815b1f5444a8217114d025e04b802122ae395a04bc09705ea122c667409780420f3a017c6650aca19841a38f02803700bc04b801b02fa05e40b9807506860d6406681eb0cca10cc1d68ea51c86066430b855f0176038c1f1807100d208cc2b780ac819b01d403b8173019a107c1f440cd805e025c00d807502fa01dc1ac86571a72033477e82af042903361a1817d00ee195c1ac841f1ad20ce40b98c2702f22fcc07e8d390786054c6ab82bf019a185c6cd848907c617641d281b7006602b2017c01b00ea05f403b834306b200bc0fd82b5072a44c432b8d39042b19d46c541fb80ee05cc0be809587d201dc32b8d39069e344a017c35900b2025c00d807502fa01dc0bc834303d6199421983ad1c86066404a833918ea00bc6b3419982820a1c0ec81f3073a19ec2088d4e812b19941d68343012a05f40b98203040e0a2c3148489047602cc23e412780ee042e0fd8c8c812f006c03a817d00ee05cc1a18359083e042c2ec81270cca0eb404b412785124452085c359068601d40be80770036107c0b98179012e0cc455c819d06360c4482b82ab0a1e081c2ca40979ad60ce42448c8e803701d403b834306b20c0419e8321083e0cc400d835f0216025c1378631024e1074244839d07720ce425d824f15f20852093c57f0281042e19e830106860d64190801b06be107c0be817300ea042c0cc828d0c3e187413c86a1024d0a3679782030516117a0ccc33d06020b8c0cc8e3d0c0216ec7f7864d051a0b841a382030b29042e03b83430cca2c2c0858c8c851323ac6ce427983b2444c0f9410b816e042a10ec21d01d226ec13c82890d660344036843c85133eac3e386d503ea01d4226876912e109e61988889135a) (ReplayFast.packedGroup 6 0x76c0ac8317007e007c104806f0c360b0a019c6bb006501060e2829c806b01e4019c07502ad004e0118f368023008c2408011037a000c003841700da004c0198045041a008c17480c908563612019c0110026008c17480c9008235843038cfe804f032406d800d0099004e008800700da008c24081bd0006105c542820d190e0e1c12d4011804603cc5428c8f06b6008c2408007000601dc0c1803900fa00440098bfd084e109420b83d507d23ad403e80570ef631d461c8bd117362d5c64480fd004e020412881ba8027008c2408351082e0dfc6478a850a0a0d6c76f400b8cae07b2004c34501f5001e0b3800103a20504011800700660142003c1d1004600d4000807700122d2400580070026013a028c01301e5013e00081d1028200de01180f2801700040e88023086e01f40058055013e2192004c14103a2008c029909701460ec407880ad1ac1000606b800303a20d6c011848106a203a40b3806d000200240bd80b103b20804102804f037e070c143836b030e10640628227006e00b46a38d4f19aa181c0288a471056354c124859b1759013e01a81d100460ba406b809f04fe02c40ec820504020004004817b02ce03a4001835b09020314113803715d2351c6a78cd50846013c52182691aa502c601a81d100460ba403680d9028100de0e880d7028203a40b38001001205ec011848106b6000c01a803701ee02c419581c9044e0dca058cbb11ac2181c07680c501620d3c10081d8806f05ec0b381d1006e2dec1e489b50c0e358201bc06707ce03e4295802305d201b41a88405065604ec4da81ad14d603142cd82050846041412f400183a2019c0b380d700060d6c0118481080a0f0c04a80cd040a03140008533035a00c41b8817b0e8601943678ebb014500060e880cd040a03141008067012a0f0c0b380e901ae000c1ad80230902353c20680010e0e1bec7438b7701ee01945d6810f02f500060008d4f019a08042068051006a059c74a87a5048a17e46a94001819a081406281d10046120406b835b0006019c04a803700ca2dec1e1816701d2089406f80010df900de0e8802302821204202803702f5037e75d8e871a91033601a81d100460ba403681d904260332032c351094e0f5c79240379a8e358429383c302ce06b4088403580ca00dc01a406581ae022c0e88141004600a4004817b00ca29a425c8b7b0792351a032c0d7001205ec0e880230052022c2ff814101d2059c06f806503b22ec41008205018a02c66a38cd9006202c206bcd6b024a3562051c0e716f500de04580a31762006c03380950786074424081bd02ce03a41a884050bfe000c07c84a707fe12c41de854d02f6186406b8429022a06fc11e803702be080410280c502ca06b466940d78282059c1a7801b03a212041a88067014603e4253836b0c6200f404a81bd00060ffc258854d0c32046422a854881470cec00d81d1090206f40b3835108aa022c07b814105ae0d7403283bf01a6028c1b58631008e067c46c834f01ad028e07b835d077e034c1f18b7b067601b40b380e903a217fc214811503e600dc88c80a280cb006c01a81d10902000c0458d6b00da019407b833b16f6059c0a080df03b2081407740a381c2028c1228531018903be80c804680cb01940e8835b06a2006c01480090c32073c2118105013d00d600d80350066004c07740378036186c18381d8806b03bc0458b7b003601dc0a08013006a00dc085886501e233fa085c1d1013e1b9c16d865701f503be00d80f30281039e5c1832b16ed022e012808b00ed0126280894b139e04744c340258036016c01081bd00da019c0128417084a109c16680e7009215fc5ec8209040e04f41ea814f038e0834042833901de011c062814f032e0a5414b88b9112d03be00d89f7039a065a073c01b00b600840338025059a105c03681bd01ce000c10640e78036016c0108067004a0b342138425082e0d440de86190bb6000c25883b701ce0f5404280f901723cca073c01b00b60d4401081bd00ce009416684170c3e000c08584b0812302443c380f8804b009404240df803601b406cc15b019b07fc13f402580da00940708665070a03341a282be819b036407b80ef0c2e081c06640d98036016c1a88021037a00940c2812101de000c03680df07fe12c41c280f907ee153430c8573040e0aa414f80c515560362012c0ef0672006c01280dd01cd048619c838501de046600d805b004201b41a881bd0c2a184c0018167028205ec06e818501be00641ff8ffb09620f0419d8047044e044606280ed840a0d3c0ec40e7870a050430a80eb0109009600d805b070a03dc01e802501ce050430b820708f9039e00d80dd01170ce404240258036021419c80dd0036016c010806706a206f40328003082e12c4045803d0122039c1c2837701a60ef408381ef056e09140428339038a03dc0748025190e311c5ab8c3901da3aac395409181222f642cd8618804b006c02d802106a206f40328003082e12c404580d3084e109407b806701d20e141bb81c5077a039c0838245056e07bc08880250412073462c41078036199408382ed038104462ff8c8718962d6461d82291e521caa085c09117b209a430c40ef8036055a015c02b08162c92070c3310285037e0e183288147068c1ae409f8796050204cc2e31dc60a2c08c409781e6))) (q (q (ReplayFast.packedGroup 6 0xcc4004800f005e021400c80bf005600447d587c50dea03cc000906b015621ba008c0010056003c0178085003202fc00a800900ee0cc409781a5153a1bd43e28011029619941418657182900ae000800f00560062008c4cd1fc641ec008402f800200bc33280770cae00e4646402f803200e40178031002a003c00484cd1d3a1f1437a8191025207bc04c402f8002003c015c077066206ac0fb4019801e00c48488001001e01dc19880f3203d005600080b9001e01dc01c90a2802300040f7834706623f5c16f846105a9003e000800900ee0cc432b80f3191a1994007801100320054015880503c209b446e4019800219941988655005e3c0c31581ef05ba11842eb836d16910046000800f00ee195c19880f3191a19943bd800101e6004457288c0802b00041988fe3151a118412c4011859638b4313400980020cc4079800906b6323a007c001066221ea004c001001e0cc40798009064e006400a833d0b1200d42b58010806b003c00a858900322864310403380020e7a00ac20900020cc400c800f01e600cc50c801480670004198832701e601dc16c8035155200ca01aca19003100ce014846719050066000833101e601dc00c8b5b02950066000833101e62b6c03b400f80020024240833101e601dc193840705e20b148a586a5228a14e421a83a9092e025a004c001001200cc2c480190c3e0cf40de806b061218642509035040a127c03b833101e600d404b86651862195417f84631e0600ec007845c806b0004198814908f900660008033001202140de8331093e00642308deb08d20e9c07983270c2603aa00cc001001200cc0358085037a080403b833101e60c9c19e86130032063c0758665059e37040714019892a127c50c83bb073210b428782a5063d00260008033092a127c0de820100ee0cc4250832707a20534014803521b601ac1048205060e00242308deb05420b6c1dd90f301e601c41648b4916ae321461c8063190d00260008077066200e456d8c8317fa09f400c8375001100e6000833101e500d6000849f092a06f4193803300ee0cc416c842d08c60e9c6f580f315b500ce00081bd04120cc4079811e8063000409b402d80020ae2013c02309010096000888a80430004140888a803f0f7c03e4019868e0e64723825d0646098a00ac3b50acd00468988566801b02144df4009984a0574644400180f2101c00f83010d120084008800103660064286803d00ea01b40338f230012003407c86df10361e64258400d807a01b400c801f0012050c00683010d1203dc05a8015074900260048001002206cc00c829d0efa01d4174838d0192009c55b4009804a004400081b300320a742b1877d001203a41038c4718722c646448c75018a3a54237822704ed009600880010366006414e8c86803f004435d80348033004401e84210d760044000800900320f8c00f803d0efa08240128421014a1a642ee81451b31007e00880010366002400c83e3003e082401285a10ac601d417482fd071a33bc0da8ccd0496033a012c01104b5007e00c8001002206cc2b1877d0012311c61c8b1918d631d45ab82071d2a0754062401980420044000877d05ee06cc2b1803d00ea028405380030032311c03380f701a63c8c13087d50f3212c41eb80eb191211bc50b40198042007c06280110002028400c80250006029c17b83c30366158c004803d00ea019c07b80d31e461e6425883d7005a04045f58be917ba2fc456f8b90805b0024047801100021df40d985630ea6098403a82e900b625e420281550c0606b46a940258002004403a82e90412034c67783ed02b604046054019800201d400882e90032311c0b0820919dd007e10380008033000410380c5014e02a4010801100021df417b81b30ac6002401e8075008e089c02280191aa62bac6a883d709621e64046811a80330114062802d02120f0c0008011036600f429980190302174c3a186cf03a600d4104806705222f940f28d3300ca3fba00cc02100ea04fa000c00900010056036803d004201d400c8189028e0414068808701f100460048001004a00d430b86150bfe358c6b28011018600246a38cff01d200c4415824d01ee2ec2008c0350c2e00946b18b7b040e08840614009802a0044010800900ea00a400f806d01360dfc21981e301f500560198009003e01b4252837f1c3e13f2008c0330042002400f8039002a0a4c070801080670024010801f007a00d404d8901062a105c30c800300ce0b3404884b08013008403a8009007a000c03684ab05ce0c3c3cc80a101a500260108075090200f400181c5080e007c004861909fa01d41748021002201bc332829301f5002601e800308f20084069817501f202e417b8067012a12c41de83b7084e0ddc0e28efd080e007c22a80750bb600240fa801105ae00940428285020e18bc36e86511e9604a401980dd188a31ec5aa804904521d2c023400981f202e41c9806f0bb617e43328025010a002403a81e9032a0fcc358403d804201d40de805a803f007c11f803f0c2e00f201fc01f007e2f6410381c6807f14e400f8021047e15fc09e8417037a01b45e98479007e122c00f8047004a081c17282ea807f03e40ba80d28067135c3b08234803f08fc00f806d17a5007e01081b3037a105c0018041084a158c03a847900660034235843b04ca) (ReplayFast.packedGroup 6 0x2504030893d0092251a005d0950e59001e02a801b0016001c0118065085600a46c680351a16018c02f842f0b9a003a005c01b00460194215800a800f006c01180650856001c005c01b001a0194470801303ad001e00d802300520bdc00280350022001c032842b08aa013c0058657002e36642ee844c8037007400f801a803b007417e804f004200cc04181290056024c02d402b80422b9200dc2fd0042006c01c8003018e1cb200dc01d009e006c32b802f05f500760068153002a0104009802c80370d143328021191900260c283410d120c041a4820f003600ac1fb8053001200742e6821a80674204375402d95ca013a015c07301fd0036015800d006e0132015c00d007a062c02b804b008e016484d8ed10075003601988cf00860034009803f066e0d5c39886d1208626e43478067005602ec2158983021a05dc17c8635005a1a02019c00d0066013a01fc9c1007e00340288043008900ce17e80130065014602389bb008641fc8358993119e01841204045808a25c201fc03f0087062c02e403f80a21cb46da8dbb007e0cd4270808921ba39ec02186b11b92264c09480b90f3625c202dc01300b50046008877c800741240014067800600441d0400180024072032c01111ad018e00080110205017e000801104cd017603f800280b70044503800280b300441d9405780060044057404b8096000a004c009063901560088009048d014e000904a80a30ab4001404f800201da026c0e5000501267e58002808b42240014043a0ca000a020cecb000500fe1388002807b02fc001403b8022266a01cc011138d00de0d48002804306bc00140158022253a009c2750005001600483208007000400280110002000c0098029112200541aa842b00422232019c1a501a90096008877a80430bf441c40158012104a002c88b002610140024013802200240118246800b00440008013000600a417e889104221f2443d8ad308a6220c43f80110002000c01482fd1122114c27088871da220f402380b3024621741398fd30aea2d2c504812b0009004e009800900020d240ce812905022232009c0110002000c44888870026106c24788888027004400088911106027443f400780220292001c0090872000c0038013000201dc012803d0022000444881350bba0684140802f1105004e0088001000e11544488355006622341f78134800f000444680070006030410781290041001e008800100060d544468015002600ec1a4805f000e02943ec401580220004448801506de011c139803315ca2232019c001111a0d5401188730672004400084550396224200ac0110002008c22a8891002a0d54446803307de21ca019c00100660cdc402888c8067000444940158002008c43282fd0065000e000802310ca004400080391122069411780010072069400a82fd006e22240088001000622442ee8db914f2120c1998883150a1b9444040378002008c4468037007e011c1aa804110ce010c17e889f102a18e2020c0010046223401b885120d6428c83f886d10de20f40fb403f802200042c68890806f000401b403d8002008c4324027801210e200bc009004e1a241a4820f1b86005c01e841f0022000401180070efa082411b81b0807b00440528391000d005e004818506f2105c1ec8016807700040604039800221ea01ac0110d7500ae004844e803f00241b1401b8d12211a00cc0230715004600080090036007c01581af005210e422a805d0032004407a808b000203cc159802f8252083a015c009005e0d8c0158412805f002400d802f005201740138438805f004401785d903e2322a017c01905fe42d2015c001002203d420f80b701090066004801f00320044015805d06c606bc4ce899505fa44ba015c0190036232400f81af0032006c17e8c59060e080410482050522311c61c8c85018a09b4138855103ce0c34819401f8002006444180010056006c079801f002203d440488648057002400080110692067409480f500420024000801101ea0d240ce812908260d8c22a808b0565007e00080111125006600082b70022006400f81af0a3203d200fc2b70cb20024000801b002200a421c845500ba03d4365808b1f561f0471b823502520024000801b082900660048001056e004400d80190052017421c84550cb203d4365808b01e63eac3e08e37046a04a41a540198002004407a81310cb60024000801101ea006418c846700420d547d5808b04a900661a88020802b0694569401180120df2007c001003d0026000800900360cc4007807710f6253c4a3865704ea386403d842a801f0004004801b001e17e419880e3004601dc26684a1092a127c0088891032637243e186d3002a122406584091ece2f145df88870d76116c0a6888a802b00040078ac100230004004801b001e17e419880e30022005405e85df03522e7a00ac1a90022003c072897080230004004801b066208c40078487053239ea007c0010012006c03b800f0022224483580150e5a453c0238ed111050056000812c802300040088275001e039403b906b0012264c0dc84a306ae11ec199847f13050046004801b137e00040078a8300ed003e0d4800100120cc400d8231001e0e3c0948058801f00040c680b900120cc4244801b046201dc03481131102137c08b88830bae011a004c00100ee)) (q (ReplayFast.packedGroup 2 0xd2401282f70032013c1aa8065119e00140b785dd006a04a4169827b001234d417c890a800700c4000801b05ee006403280131a250006018801b00060154011800080070034001800b0bba251a005c00d0029000e006800b0d5e1f0c38a801500360034460800d00260d5c185800305e643b423d8b25127e) (ReplayFast.packedGroup 0 0x1540118001003600a2000c0010036001c01380030cca))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok25732 : (runProg 6 (evenMask 217) (s25732,get4 s25732 0) p25732).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z4 := (m.upC 0 0 [1, 4] (by decide))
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
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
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
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z266 := (m.upC 5 0 [1, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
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
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z355 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z361 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z367 := (m.upC 7 0 [5, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z571 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z572 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z584 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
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
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1260 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1261 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1363 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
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
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1447 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1453 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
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
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
  have Z2305 := (m.upC 44 0 [46, 12] (by decide))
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
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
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
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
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
  have Z2523 := (m.upC 49 0 [48, 51, 53] (by decide))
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
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2633 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2642 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2693 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2705 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2737 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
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
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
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
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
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
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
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
  have Z3068 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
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
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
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
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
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
  have Z3977 := (m.poolC true [7, 13] [16] 0 0 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4049 := (m.poolC true [11, 13] [16] 0 0 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4099 := (m.poolC true [11, 42] [32] 0 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4150 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4151 := (m.poolC true [13, 35] [32] 0 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4157 := (m.poolC true [13, 38] [16] 0 0 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4159 := (m.poolC true [13, 38] [32] 0 0 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4163 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4171 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4175 := (m.poolC true [13, 55] [32] 0 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4222 := (m.poolC true [14, 38] [16] 1 0 (by decide))
  have Z4223 := (m.poolC true [14, 38] [32] 0 0 (by decide))
  have Z4224 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4239 := (m.poolC true [14, 55] [32] 0 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4338 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4390 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4392 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4446 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4448 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 15] [12] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6110 := (m.poolC false [6, 15] [12] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 39] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [9, 39] [12] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6230 := (m.poolC false [9, 63] [12] 1 0 (by decide))
  have Z6232 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6234 := (m.poolC false [10, 15] [12] 1 0 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6262 := (m.poolC false [10, 39] [12] 1 0 (by decide))
  have Z6264 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6266 := (m.poolC false [10, 43] [12] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6302 := (m.poolC false [15, 23] [12] 1 0 (by decide))
  have Z6304 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6310 := (m.poolC false [15, 33] [12] 1 0 (by decide))
  have Z6314 := (m.poolC false [15, 34] [12] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 39] [12] 1 0 (by decide))
  have Z6320 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6322 := (m.poolC false [15, 43] [12] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 51] [12] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6338 := (m.poolC false [15, 57] [12] 1 0 (by decide))
  have Z6344 := (m.poolC false [15, 58] [60] 0 1 (by decide))
  have Z6346 := (m.poolC false [15, 63] [12] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6369 := (m.poolC false [17, 39] [12] 0 0 (by decide))
  have Z6370 := (m.poolC false [17, 39] [12] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 53] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 39] [12] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 34] [12] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 39] [12] 1 0 (by decide))
  have Z6464 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6478 := (m.poolC false [23, 54] [12] 1 0 (by decide))
  have Z6484 := (m.poolC false [23, 57] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [23, 58] [60] 0 1 (by decide))
  have Z6490 := (m.poolC false [23, 63] [12] 1 0 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [27, 39] [12] 1 0 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6530 := (m.poolC false [27, 63] [12] 1 0 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6542 := (m.poolC false [33, 43] [12] 1 0 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 63] [12] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6569 := (m.poolC false [34, 39] [12] 0 0 (by decide))
  have Z6570 := (m.poolC false [34, 39] [12] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 43] [12] 1 0 (by decide))
  have Z6576 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6597 := (m.poolC false [34, 63] [12] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [39, 43] [12] 1 0 (by decide))
  have Z6604 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6605 := (m.poolC false [39, 51] [12] 0 0 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [39, 53] [12] 1 0 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [39, 54] [12] 1 0 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6622 := (m.poolC false [39, 58] [12] 1 0 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6650 := (m.poolC false [43, 63] [12] 1 0 (by decide))
  have Z6652 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 27, 58] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 58] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 58] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 39, 58] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 43, 58] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 43] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 58] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 39, 58] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 43, 54] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 43, 58] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 58, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 39, 58] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 15, 58] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 23, 58] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 27, 58] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [10, 39, 53] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [10, 39, 54] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 39, 58] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [10, 43, 58] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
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
  have Z7450 := (m.poolC false [15, 33, 57] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 34, 53] [] 0 0 (by decide))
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
  have Z7470 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 43, 57] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 51, 57] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 58] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 43, 57] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 43, 58] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 58] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 58] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 58] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 43, 57] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 43, 58] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 54, 58] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 58, 63] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [27, 39, 58] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [27, 43, 58] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 57, 58] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 58, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 58] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 43, 58] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 43, 58] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 58] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 51, 58] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [39, 54, 57] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [39, 54, 58] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [39, 57, 58] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 58, 63] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [43, 51, 58] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [43, 58, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [51, 58, 63] [] 0 0 (by decide))
  intro h14 h32 h40 h60 h63 h64 h68 h78 h80 h84 h88 h96 h103 h104 h107 h124 h127
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u40 := negOk (f:=f) (i:=40) (fun eq => h40 ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := posOk (f:=f) (i:=68) ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mpr h68)
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := (R u68 Z141 68)
  have u20 := (R u84 Z989 84)
  have u29 := Z1466
  have u93 := Z1467
  have u31 := (R u63 (R u32 (R u29 Z1557 29) 32) 63)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u61 := (R u63 (R u45 (R u29 Z3121 29) 45) 63)
  have good : Claims4 f s25732 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R (R Z4150 u14 14) u78 78),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u84 (R u68 Z1023 68) 84),(R (R Z5482 u103 103) u107 107),(R u84 (R u68 Z1023 68) 84),(R u84 (R u68 Z1023 68) 84)⟩,⟨(R u109 Z2128 109),(R Z7303 u80 80),(R u109 Z2128 109),(R u109 Z2128 109)⟩,Z2841⟩,⟨⟨(R u1 Z195 1),(R (R Z4755 u14 14) u78 78),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R u29 Z1267 29),(R Z6314 u80 80),(R u29 Z1267 29),(R u29 Z1267 29)⟩,⟨(R (R Z2292 u107 107) u124 124),(R (R Z7460 u64 64) u80 80),(R (R Z2292 u107 107) u124 124),(R (R Z2292 u107 107) u124 124)⟩,(R (R u60 Z3074 60) u64 64)⟩,⟨⟨(R u65 Z434 65),Z4975,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1442,Z6576,Z1442,Z1442⟩,⟨(R u49 Z2505 49),(R Z7653 u88 88),(R u49 Z2505 49),(R u49 Z2505 49)⟩,Z3495⟩,⟨⟨(R u45 (R u29 Z634 29) 45),(R (R Z5118 u14 14) u78 78),(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨Z1762,(R (R Z7009 u40 40) u104 104),Z1762,Z1762⟩,⟨(R u84 Z2664 84),(R (R Z7801 u40 40) u104 104),(R u84 Z2664 84),(R u84 Z2664 84)⟩,Z3794⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R Z4170 u14 14) u78 78),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1098,(R Z5638 u107 107),Z1098,Z1098⟩,⟨Z2174,(R (R Z7371 u40 40) u104 104),Z2174,Z2174⟩,Z2893⟩,⟨⟨Z277,Z4799,Z277,Z277⟩,⟨Z1342,(R Z6400 u64 64),Z1342,Z1342⟩,⟨(R u109 Z2319 109),(R (R Z7493 u40 40) u104 104),(R u109 Z2319 109),(R u109 Z2319 109)⟩,Z3202⟩,⟨⟨(R Z507 u78 78),(R Z5023 u107 107),(R Z507 u78 78),(R Z507 u78 78)⟩,⟨(R u93 Z1492 93),(R (R Z6616 u40 40) u104 104),(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨Z2522,(R Z7675 u88 88),Z2522,Z2522⟩,Z3563⟩,⟨⟨Z776,(R (R (R Z5149 u14 14) u78 78) u103 103),Z776,Z776⟩,⟨Z1826,(R (R Z7087 u40 40) u104 104),Z1826,Z1826⟩,⟨Z2734,Z7821,Z2734,Z2734⟩,Z3859⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4338 u103 103),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1146,Z5864,Z1146,Z1146⟩,⟨Z2204,(R (R Z7423 u80 80) u88 88),Z2204,Z2204⟩,Z2989⟩,⟨⟨Z310,(R (R Z4904 u14 14) u78 78),Z310,Z310⟩,⟨Z1380,(R (R (R Z6464 u40 40) u88 88) u104 104),Z1380,Z1380⟩,⟨(R u109 Z2356 109),(R (R Z7543 u40 40) u104 104),(R u109 Z2356 109),(R u109 Z2356 109)⟩,(R (R (R Z3315 u96 96) u124 124) u127 127)⟩,⟨⟨Z546,(R (R Z5061 u14 14) u78 78),Z546,Z546⟩,⟨(R u93 Z1533 93),Z6696,(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u113 Z2555 113),Z7730,(R u113 Z2555 113),(R u113 Z2555 113)⟩,Z3639⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R (R (R Z5170 u14 14) u78 78) u103 103),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R Z1920 u103 103),Z7156,(R Z1920 u103 103),(R Z1920 u103 103)⟩,Z2774,Z3883⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z4680 u107 107),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R Z1197 u88 88),Z6156,(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨Z2249,(R Z7440 u80 80),Z2249,Z2249⟩,(R (R (R Z3046 u107 107) u124 124) u127 127)⟩,⟨⟨(R Z349 u103 103),(R Z4929 u103 103),(R Z349 u103 103),(R Z349 u103 103)⟩,⟨Z1409,(R Z6530 u64 64),Z1409,Z1409⟩,⟨(R u63 (R u45 Z2398 45) 63),(R (R Z7606 u40 40) u104 104),(R u63 (R u45 Z2398 45) 63),(R u63 (R u45 Z2398 45) 63)⟩,Z3399⟩,⟨⟨Z577,(R (R (R Z5096 u14 14) u78 78) u107 107),Z577,Z577⟩,⟨(R u49 (R u1 Z1679 1) 49),Z6950,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2604 113),(R (R Z7770 u40 40) u104 104),(R u113 Z2604 113),(R u113 Z2604 113)⟩,Z3721⟩,⟨⟨Z934,Z5231,Z934,Z934⟩,⟨(R Z1972 u104 104),(R (R (R Z7230 u40 40) u88 88) u104 104),(R Z1972 u104 104),(R Z1972 u104 104)⟩,Z2797,Z4070⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R Z4155 u14 14) u78 78),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u84 (R u68 Z1035 68) 84),Z5499,(R u84 (R u68 Z1035 68) 84),(R u84 (R u68 Z1035 68) 84)⟩,⟨Z2150,(R Z7334 u88 88),Z2150,Z2150⟩,(R (R Z2861 u40 40) u64 64)⟩,⟨⟨(R u65 Z232 65),(R (R (R Z4760 u14 14) u78 78) u103 103),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u93 Z1287 93),(R Z6322 u80 80),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R u45 Z2299 45),(R (R (R Z7464 u40 40) u80 80) u104 104),(R u45 Z2299 45),(R u45 Z2299 45)⟩,(R u109 (R u93 Z3141 93) 109)⟩,⟨⟨Z459,(R Z4983 u103 103),Z459,Z459⟩,⟨(R u29 Z1469 29),Z6592,(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R u113 Z2509 113),(R (R (R Z7660 u40 40) u88 88) u104 104),(R u113 Z2509 113),(R u113 Z2509 113)⟩,Z3501⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(R (R Z5122 u14 14) u78 78),(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨Z1774,(R (R Z7014 u40 40) u104 104),Z1774,Z1774⟩,⟨(R u84 Z2673 84),(R (R Z7805 u40 40) u104 104),(R u84 Z2673 84),(R u84 Z2673 84)⟩,Z3811⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z4175 u14 14) u78 78),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1111,(R Z5682 u103 103),Z1111,Z1111⟩,⟨Z2178,Z7379,Z2178,Z2178⟩,(R u113 Z2933 113)⟩,⟨⟨Z289,Z4816,Z289,Z289⟩,⟨Z1353,Z6416,Z1353,Z1353⟩,⟨(R u109 Z2323 109),(R Z7505 u88 88),(R u109 Z2323 109),(R u109 Z2323 109)⟩,Z3208⟩,⟨⟨Z512,(R Z5029 u103 103),Z512,Z512⟩,⟨(R u93 Z1496 93),(R (R (R Z6628 u40 40) u64 64) u104 104),(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u49 Z2526 49),(R (R Z7689 u40 40) u104 104),(R u49 Z2526 49),(R u49 Z2526 49)⟩,Z3591⟩,⟨⟨(R u32 Z785 32),(R (R Z5153 u14 14) u78 78),(R u32 Z785 32),(R u32 Z785 32)⟩,⟨(R u68 Z1853 68),(R Z7111 u88 88),(R u68 Z1853 68),(R u68 Z1853 68)⟩,Z2750,Z3866⟩⟩,⟨⟨⟨(R u1 Z100 1),(R Z4400 u107 107),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1154,Z6048,Z1154,Z1154⟩,⟨Z2210,(R (R Z7427 u80 80) u88 88),Z2210,Z2210⟩,(R Z2994 u124 124)⟩,⟨⟨Z319,(R (R Z4909 u14 14) u78 78),Z319,Z319⟩,⟨(R Z1386 u31 31),(R Z6484 u88 88),(R Z1386 u31 31),(R Z1386 u31 31)⟩,⟨(R u109 Z2361 109),(R (R (R Z7570 u40 40) u88 88) u104 104),(R u109 Z2361 109),(R u109 Z2361 109)⟩,Z3320⟩,⟨⟨(R Z560 u107 107),(R (R Z5066 u14 14) u78 78),(R Z560 u107 107),(R Z560 u107 107)⟩,⟨(R u93 Z1591 93),(R (R Z6893 u40 40) u104 104),(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨Z2575,Z7735,Z2575,Z2575⟩,Z3647⟩,⟨⟨Z883,(R (R Z5176 u14 14) u78 78),Z883,Z883⟩,⟨Z1943,(R Z7173 u80 80),Z1943,Z1943⟩,Z2778,(R (R Z3977 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u84 (R u68 Z175 68) 84),Z4736,(R u84 (R u68 Z175 68) 84),(R u84 (R u68 Z175 68) 84)⟩,⟨(R u32 Z1203 32),(R Z6230 u64 64),(R u32 Z1203 32),(R u32 Z1203 32)⟩,⟨(R u60 Z2254 60),(R Z7444 u80 80),(R u60 Z2254 60),(R u60 Z2254 60)⟩,(R (R (R Z3050 u107 107) u124 124) u127 127)⟩,⟨⟨Z353,Z4957,Z353,Z353⟩,⟨Z1413,(R (R Z6538 u40 40) u104 104),Z1413,Z1413⟩,⟨(R Z2458 u64 64),Z7614,(R Z2458 u64 64),(R Z2458 u64 64)⟩,Z3427⟩,⟨⟨(R Z589 u4 4),(R (R Z5102 u14 14) u78 78),(R Z589 u4 4),(R Z589 u4 4)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z6973 u88 88),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2614 113),(R (R Z7774 u40 40) u104 104),(R u113 Z2614 113),(R u113 Z2614 113)⟩,Z3737⟩,⟨⟨(R Z959 u20 20),(R Z5287 u103 103),(R Z959 u20 20),(R Z959 u20 20)⟩,⟨(R Z1976 u104 104),(R (R Z7249 u40 40) u104 104),(R Z1976 u104 104),(R Z1976 u104 104)⟩,(R u63 Z2805 63),Z4108⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R (R Z4159 u14 14) u78 78) u103 103),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u93 Z1070 93),Z5527,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z2156,(R (R Z7345 u40 40) u104 104),Z2156,Z2156⟩,Z2867⟩,⟨⟨Z247,(R (R Z4764 u14 14) u78 78),Z247,Z247⟩,⟨Z1307,(R Z6344 u80 80),Z1307,Z1307⟩,⟨(R u45 Z2306 45),(R Z7468 u80 80),(R u45 Z2306 45),(R u45 Z2306 45)⟩,(R (R Z3180 u61 61) u64 64)⟩,⟨⟨Z488,Z4992,Z488,Z488⟩,⟨(R u93 Z1484 93),(R (R Z6602 u40 40) u104 104),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u113 Z2513 113),(R (R (R Z7664 u40 40) u88 88) u104 104),(R u113 Z2513 113),(R u113 Z2513 113)⟩,Z3531⟩,⟨⟨(R Z747 u31 31),(R (R Z5129 u14 14) u78 78),(R Z747 u31 31),(R Z747 u31 31)⟩,⟨(R (R Z1812 u103 103) u107 107),(R (R Z7045 u40 40) u104 104),(R (R Z1812 u103 103) u107 107),(R (R Z1812 u103 103) u107 107)⟩,⟨(R u49 Z2693 49),(R (R Z7809 u40 40) u104 104),(R u49 Z2693 49),(R u49 Z2693 49)⟩,Z3823⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z4184 u14 14) u78 78),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1119,(R (R Z5817 u103 103) u107 107),Z1119,Z1119⟩,⟨Z2185,(R (R (R Z7403 u40 40) u80 80) u104 104),Z2185,Z2185⟩,Z2946⟩,⟨⟨Z296,Z4822,Z296,Z296⟩,⟨Z1357,Z6434,Z1357,Z1357⟩,⟨(R u109 Z2328 109),(R (R Z7523 u40 40) u104 104),(R u109 Z2328 109),(R u109 Z2328 109)⟩,(R (R u63 (R (R Z3234 u31 31) u61 61) 63) u64 64)⟩,⟨⟨Z522,(R Z5036 u107 107),Z522,Z522⟩,⟨Z1500,(R Z6650 u64 64),Z1500,Z1500⟩,⟨(R u49 Z2531 49),(R (R Z7706 u40 40) u104 104),(R u49 Z2531 49),(R u49 Z2531 49)⟩,Z3616⟩,⟨⟨Z795,(R (R (R Z5159 u14 14) u78 78) u107 107),Z795,Z795⟩,⟨(R u68 Z1860 68),(R (R Z7137 u40 40) u104 104),(R u68 Z1860 68),(R u68 Z1860 68)⟩,Z2763,Z3875⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4444,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1167,Z6084,Z1167,Z1167⟩,⟨Z2214,(R (R Z7431 u80 80) u88 88),Z2214,Z2214⟩,Z2999⟩,⟨⟨Z328,(R (R Z4914 u14 14) u78 78),Z328,Z328⟩,⟨Z1395,Z6500,Z1395,Z1395⟩,⟨(R u45 Z2384 45),Z7586,(R u45 Z2384 45),(R u45 Z2384 45)⟩,Z3333⟩,⟨⟨(R Z564 u107 107),(R (R Z5071 u14 14) u78 78),(R Z564 u107 107),(R Z564 u107 107)⟩,⟨(R u32 (R Z1627 u31 31) 32),(R (R Z6934 u80 80) u88 88),(R u32 (R Z1627 u31 31) 32),(R u32 (R Z1627 u31 31) 32)⟩,⟨(R u49 Z2579 49),(R (R Z7743 u40 40) u104 104),(R u49 Z2579 49),(R u49 Z2579 49)⟩,Z3672⟩,⟨⟨(R Z906 u20 20),(R (R Z5183 u14 14) u78 78),(R Z906 u20 20),(R Z906 u20 20)⟩,⟨(R Z1950 u40 40),(R (R (R Z7194 u40 40) u80 80) u104 104),(R Z1950 u40 40),(R Z1950 u40 40)⟩,Z2782,Z3994⟩⟩,⟨⟨⟨(R u84 (R u68 Z181 68) 84),Z4742,(R u84 (R u68 Z181 68) 84),(R u84 (R u68 Z181 68) 84)⟩,⟨(R u32 Z1215 32),(R (R Z6262 u40 40) u104 104),(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨Z2260,(R Z7450 u80 80),Z2260,Z2260⟩,(R u60 Z3056 60)⟩,⟨⟨Z367,Z4964,Z367,Z367⟩,⟨(R u32 Z1419 32),Z6548,(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨Z2467,(R Z7636 u88 88),Z2467,Z2467⟩,Z3463⟩,⟨⟨(R u68 Z599 68),(R (R (R Z5107 u14 14) u78 78) u103 103),(R u68 Z599 68),(R u68 Z599 68)⟩,⟨Z1737,(R (R Z6984 u40 40) u104 104),Z1737,Z1737⟩,⟨Z2626,(R Z7781 u64 64),Z2626,Z2626⟩,Z3758⟩,⟨⟨(R u84 Z968 84),(R Z5423 u103 103),(R u84 Z968 84),(R u84 Z968 84)⟩,⟨(R Z2001 u40 40),(R (R Z7267 u40 40) u104 104),(R Z2001 u40 40),(R Z2001 u40 40)⟩,Z2820,(R (R Z4130 u14 14) u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R Z4164 u14 14) u78 78),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u93 Z1083 93),Z5568,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z2165,(R (R Z7362 u40 40) u104 104),Z2165,Z2165⟩,(R (R Z2889 u88 88) u104 104)⟩,⟨⟨(R Z271 u14 14),Z4775,(R Z271 u14 14),(R Z271 u14 14)⟩,⟨Z1323,(R (R Z6370 u40 40) u104 104),Z1323,Z1323⟩,⟨(R u109 Z2315 109),(R Z7476 u80 80),(R u109 Z2315 109),(R u109 Z2315 109)⟩,Z3195⟩,⟨⟨Z500,Z5014,Z500,Z500⟩,⟨(R u93 Z1488 93),(R (R Z6608 u40 40) u104 104),(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u113 Z2517 113),(R Z7668 u88 88),(R u113 Z2517 113),(R u113 Z2517 113)⟩,Z3545⟩,⟨⟨(R Z771 u80 80),(R (R Z5133 u14 14) u78 78),(R Z771 u80 80),(R Z771 u80 80)⟩,⟨(R (R Z1817 u103 103) u107 107),(R (R Z7070 u80 80) u88 88),(R (R Z1817 u103 103) u107 107),(R (R Z1817 u103 103) u107 107)⟩,⟨(R u113 Z2714 113),(R (R Z7813 u40 40) u104 104),(R u113 Z2714 113),(R u113 Z2714 113)⟩,Z3829⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),(R Z4224 u103 103),(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨(R Z1142 u88 88),(R Z5830 u103 103),(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨Z2197,(R (R (R Z7415 u40 40) u80 80) u104 104),Z2197,Z2197⟩,Z2965⟩,⟨⟨Z300,(R Z4860 u103 103),Z300,Z300⟩,⟨Z1363,(R Z6456 u88 88),Z1363,Z1363⟩,⟨(R u45 Z2332 45),(R (R Z7539 u40 40) u104 104),(R u45 Z2332 45),(R u45 Z2332 45)⟩,(R (R Z3311 u124 124) u127 127)⟩,⟨⟨Z539,(R Z5045 u107 107),Z539,Z539⟩,⟨(R u29 Z1505 29),Z6664,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u113 Z2551 113),(R (R Z7710 u40 40) u104 104),(R u113 Z2551 113),(R u113 Z2551 113)⟩,Z3620⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R (R (R Z5165 u14 14) u78 78) u103 103),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u45 Z1873 45),(R (R Z7147 u40 40) u104 104),(R u45 Z1873 45),(R u45 Z1873 45)⟩,Z2770,Z3879⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),(R (R Z4628 u103 103) u107 107),(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨Z1186,(R Z6122 u88 88),Z1186,Z1186⟩,⟨Z2244,(R (R (R Z7436 u40 40) u80 80) u104 104),Z2244,Z2244⟩,(R u63 (R u60 Z3006 60) 63)⟩,⟨⟨Z334,(R (R Z4919 u14 14) u78 78),Z334,Z334⟩,⟨Z1404,Z6512,Z1404,Z1404⟩,⟨(R u63 (R u45 Z2394 45) 63),(R (R Z7597 u40 40) u104 104),(R u63 (R u45 Z2394 45) 63),(R u63 (R u45 Z2394 45) 63)⟩,Z3375⟩,⟨⟨Z569,(R (R Z5092 u14 14) u78 78),Z569,Z569⟩,⟨(R (R u32 (R Z1631 u31 31) 32) u64 64),(R Z6940 u80 80),(R (R u32 (R Z1631 u31 31) 32) u64 64),(R (R u32 (R Z1631 u31 31) 32) u64 64)⟩,⟨(R u49 Z2590 49),(R (R (R Z7747 u40 40) u64 64) u104 104),(R u49 Z2590 49),(R u49 Z2590 49)⟩,Z3707⟩,⟨⟨(R u84 Z922 84),Z5217,(R u84 Z922 84),(R u84 Z922 84)⟩,⟨Z1967,(R (R Z7207 u40 40) u104 104),Z1967,Z1967⟩,Z2786,Z4036⟩⟩,⟨⟨⟨(R u84 (R u68 Z186 68) 84),Z4749,(R u84 (R u68 Z186 68) 84),(R u84 (R u68 Z186 68) 84)⟩,⟨Z1254,(R Z6300 u80 80),Z1254,Z1254⟩,⟨Z2281,(R Z7455 u80 80),Z2281,Z2281⟩,(R u60 Z3066 60)⟩,⟨⟨(R (R (R Z403 u80 80) u88 88) u104 104),(R Z4971 u103 103),(R (R (R Z403 u80 80) u88 88) u104 104),(R (R (R Z403 u80 80) u88 88) u104 104)⟩,⟨(R u60 (R u32 Z1426 32) 60),(R (R Z6569 u40 40) u104 104),(R u60 (R u32 Z1426 32) 60),(R u60 (R u32 Z1426 32) 60)⟩,⟨(R (R Z2485 u80 80) u104 104),(R (R Z7642 u64 64) u88 88),(R (R Z2485 u80 80) u104 104),(R (R Z2485 u80 80) u104 104)⟩,Z3488⟩,⟨⟨(R u68 Z606 68),(R (R Z5111 u14 14) u78 78),(R u68 Z606 68),(R u68 Z606 68)⟩,⟨Z1756,Z6999,Z1756,Z1756⟩,⟨(R u60 Z2645 60),(R (R Z7797 u40 40) u104 104),(R u60 Z2645 60),(R u60 Z2645 60)⟩,Z3764⟩,⟨⟨Z980,Z5438,Z980,Z980⟩,⟨(R u45 Z2095 45),(R Z7296 u80 80),(R u45 Z2095 45),(R u45 Z2095 45)⟩,(R (R Z2837 u103 103) u127 127),(R (R Z4138 u14 14) u78 78)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),(R (R Z4151 u14 14) u78 78),(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R u84 (R u68 Z1025 68) 84),(R Z5483 u103 103),(R u84 (R u68 Z1025 68) 84),(R u84 (R u68 Z1025 68) 84)⟩,⟨(R Z2133 u107 107),(R Z7305 u80 80),(R Z2133 u107 107),(R Z2133 u107 107)⟩,Z2844⟩,⟨⟨(R u65 Z221 65),(R (R Z4756 u14 14) u78 78),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1278,(R Z6316 u80 80),Z1278,Z1278⟩,⟨(R (R Z2293 u107 107) u124 124),(R (R (R Z7461 u40 40) u80 80) u104 104),(R (R Z2293 u107 107) u124 124),(R (R Z2293 u107 107) u124 124)⟩,(R (R u60 Z3075 60) u64 64)⟩,⟨⟨(R u65 Z446 65),Z4977,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u84 Z1447 84),Z6578,(R u84 Z1447 84),(R u84 Z1447 84)⟩,⟨(R u113 Z2506 113),(R Z7655 u88 88),(R u113 Z2506 113),(R u113 Z2506 113)⟩,Z3496⟩,⟨⟨(R u45 (R u29 Z637 29) 45),(R (R (R Z5119 u14 14) u78 78) u103 103),(R u45 (R u29 Z637 29) 45),(R u45 (R u29 Z637 29) 45)⟩,⟨Z1763,(R (R Z7010 u40 40) u104 104),Z1763,Z1763⟩,⟨Z2666,(R (R (R Z7802 u40 40) u64 64) u104 104),Z2666,Z2666⟩,Z3799⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R Z4171 u14 14) u78 78),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1099,(R Z5666 u107 107),Z1099,Z1099⟩,⟨Z2175,(R (R Z7372 u40 40) u104 104),Z2175,Z2175⟩,(R u113 Z2921 113)⟩,⟨⟨Z283,Z4808,Z283,Z283⟩,⟨Z1348,(R Z6402 u88 88),Z1348,Z1348⟩,⟨(R u109 Z2320 109),(R Z7501 u88 88),(R u109 Z2320 109),(R u109 Z2320 109)⟩,Z3205⟩,⟨⟨(R Z508 u78 78),Z5024,(R Z508 u78 78),(R Z508 u78 78)⟩,⟨(R u93 Z1493 93),(R (R Z6620 u40 40) u104 104),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u49 Z2523 49),(R Z7683 u88 88),(R u49 Z2523 49),(R u49 Z2523 49)⟩,Z3572⟩,⟨⟨Z782,(R (R Z5150 u14 14) u78 78),Z782,Z782⟩,⟨Z1832,(R (R Z7099 u40 40) u104 104),Z1832,Z1832⟩,⟨Z2737,(R Z7832 u64 64),Z2737,Z2737⟩,Z3860⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4354,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R Z1147 u88 88),Z6030,(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨Z2206,(R (R Z7424 u80 80) u88 88),Z2206,Z2206⟩,Z2990⟩,⟨⟨Z314,(R (R Z4906 u14 14) u78 78),Z314,Z314⟩,⟨(R Z1382 u31 31),(R Z6468 u88 88),(R Z1382 u31 31),(R Z1382 u31 31)⟩,⟨(R u109 Z2357 109),(R (R Z7544 u40 40) u104 104),(R u109 Z2357 109),(R u109 Z2357 109)⟩,(R (R Z3316 u96 96) u124 124)⟩,⟨⟨Z550,(R (R Z5063 u14 14) u78 78),Z550,Z550⟩,⟨(R u93 Z1535 93),Z6704,(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u113 Z2556 113),(R Z7731 u64 64),(R u113 Z2556 113),(R u113 Z2556 113)⟩,Z3641⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R (R (R Z5172 u14 14) u78 78) u107 107),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1924,(R Z7157 u64 64),Z1924,Z1924⟩,Z2775,Z3884⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z4688 u107 107),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R Z1198 u88 88),(R Z6188 u88 88),(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨(R u60 Z2250 60),(R Z7441 u80 80),(R u60 Z2250 60),(R u60 Z2250 60)⟩,(R (R Z3047 u124 124) u127 127)⟩,⟨⟨(R Z350 u103 103),Z4930,(R Z350 u103 103),(R Z350 u103 103)⟩,⟨Z1410,(R Z6532 u64 64),Z1410,Z1410⟩,⟨(R u109 Z2412 109),(R (R Z7607 u40 40) u104 104),(R u109 Z2412 109),(R u109 Z2412 109)⟩,Z3417⟩,⟨⟨Z581,(R (R Z5097 u14 14) u78 78),Z581,Z581⟩,⟨(R u113 (R u65 Z1695 65) 113),Z6952,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2605 113),(R (R Z7771 u40 40) u104 104),(R u113 Z2605 113),(R u113 Z2605 113)⟩,Z3722⟩,⟨⟨Z936,Z5240,Z936,Z936⟩,⟨(R Z1973 u104 104),(R Z7231 u88 88),(R Z1973 u104 104),(R Z1973 u104 104)⟩,(R u63 Z2801 63),Z4072⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z4156 u14 14) u78 78),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R (R u84 Z1037 84) u88 88),Z5522,(R (R u84 Z1037 84) u88 88),(R (R u84 Z1037 84) u88 88)⟩,⟨Z2151,(R (R (R Z7335 u40 40) u88 88) u104 104),Z2151,Z2151⟩,(R Z2862 u64 64)⟩,⟨⟨(R u65 Z233 65),(R (R Z4761 u14 14) u78 78),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u93 Z1292 93),(R Z6326 u80 80),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R u45 Z2301 45),(R (R (R Z7465 u40 40) u80 80) u104 104),(R u45 Z2301 45),(R u45 Z2301 45)⟩,(R u109 (R u93 Z3150 93) 109)⟩,⟨⟨Z475,Z4984,Z475,Z475⟩,⟨(R u29 Z1470 29),Z6596,(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u113 Z2510 113),(R (R (R Z7661 u40 40) u88 88) u104 104),(R u113 Z2510 113),(R u113 Z2510 113)⟩,Z3503⟩,⟨⟨Z724,(R (R Z5123 u14 14) u78 78),Z724,Z724⟩,⟨Z1788,Z7017,Z1788,Z1788⟩,⟨(R Z2675 u124 124),(R (R Z7806 u40 40) u104 104),(R Z2675 u124 124),(R Z2675 u124 124)⟩,Z3813⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z4176 u14 14) u78 78),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1114,(R Z5693 u107 107),Z1114,Z1114⟩,⟨Z2182,Z7381,Z2182,Z2182⟩,(R u113 Z2934 113)⟩,⟨⟨Z292,(R Z4818 u103 103),Z292,Z292⟩,⟨Z1354,(R (R Z6418 u40 40) u104 104),Z1354,Z1354⟩,⟨(R u109 Z2324 109),(R Z7509 u88 88),(R u109 Z2324 109),(R u109 Z2324 109)⟩,Z3209⟩,⟨⟨Z513,(R (R Z5030 u103 103) u107 107),Z513,Z513⟩,⟨(R u93 Z1497 93),Z6630,(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u49 Z2528 49),(R (R Z7697 u40 40) u104 104),(R u49 Z2528 49),(R u49 Z2528 49)⟩,Z3613⟩,⟨⟨Z786,(R (R Z5155 u14 14) u78 78),Z786,Z786⟩,⟨(R u68 Z1854 68),(R (R Z7120 u40 40) u104 104),(R u68 Z1854 68),(R u68 Z1854 68)⟩,Z2754,Z3868⟩⟩,⟨⟨⟨(R u1 Z101 1),Z4404,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z1155,(R Z6054 u88 88),Z1155,Z1155⟩,⟨Z2211,(R (R Z7428 u80 80) u88 88),Z2211,Z2211⟩,(R Z2995 u124 124)⟩,⟨⟨Z320,(R (R Z4911 u14 14) u78 78),Z320,Z320⟩,⟨Z1389,(R Z6488 u88 88),Z1389,Z1389⟩,⟨(R u109 Z2363 109),(R Z7571 u88 88),(R u109 Z2363 109),(R u109 Z2363 109)⟩,Z3321⟩,⟨⟨(R Z561 u107 107),(R (R (R Z5067 u14 14) u78 78) u107 107),(R Z561 u107 107),(R Z561 u107 107)⟩,⟨(R u93 Z1593 93),(R Z6902 u80 80),(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u49 Z2576 49),Z7738,(R u49 Z2576 49),(R u49 Z2576 49)⟩,Z3649⟩,⟨⟨Z900,(R (R (R Z5178 u14 14) u78 78) u107 107),Z900,Z900⟩,⟨(R Z1945 u40 40),(R (R Z7190 u80 80) u88 88),(R Z1945 u40 40),(R Z1945 u40 40)⟩,Z2779,(R (R Z3978 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u84 (R u68 Z177 68) 84),Z4737,(R u84 (R u68 Z177 68) 84),(R u84 (R u68 Z177 68) 84)⟩,⟨Z1204,(R Z6232 u64 64),Z1204,Z1204⟩,⟨(R u60 Z2256 60),(R (R (R Z7445 u40 40) u80 80) u104 104),(R u60 Z2256 60),(R u60 Z2256 60)⟩,(R (R Z3051 u107 107) u127 127)⟩,⟨⟨Z355,(R Z4960 u107 107),Z355,Z355⟩,⟨(R u32 Z1414 32),(R (R Z6540 u40 40) u104 104),(R u32 Z1414 32),(R u32 Z1414 32)⟩,⟨(R (R Z2459 u40 40) u64 64),Z7615,(R (R Z2459 u40 40) u64 64),(R (R Z2459 u40 40) u64 64)⟩,Z3432⟩,⟨⟨(R Z590 u4 4),(R (R Z5103 u14 14) u78 78),(R Z590 u4 4),(R Z590 u4 4)⟩,⟨Z1723,(R (R (R Z6974 u40 40) u88 88) u104 104),Z1723,Z1723⟩,⟨(R u113 Z2615 113),(R (R (R Z7775 u40 40) u64 64) u104 104),(R u113 Z2615 113),(R u113 Z2615 113)⟩,Z3738⟩,⟨⟨(R Z960 u20 20),(R Z5288 u103 103),(R Z960 u20 20),(R Z960 u20 20)⟩,⟨Z1996,(R (R Z7257 u40 40) u104 104),Z1996,Z1996⟩,(R u63 Z2807 63),(R (R Z4122 u14 14) u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R (R Z4160 u14 14) u78 78) u103 103),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u93 Z1076 93),(R (R Z5560 u103 103) u107 107),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z2157,Z7349,Z2157,Z2157⟩,Z2868⟩,⟨⟨Z263,(R (R Z4766 u14 14) u78 78),Z263,Z263⟩,⟨Z1316,(R (R Z6346 u64 64) u80 80),Z1316,Z1316⟩,⟨(R (R u45 Z2312 45) u61 61),(R Z7470 u80 80),(R (R u45 Z2312 45) u61 61),(R (R u45 Z2312 45) u61 61)⟩,(R (R Z3181 u61 61) u64 64)⟩,⟨⟨Z489,Z4993,Z489,Z489⟩,⟨(R u93 Z1485 93),(R (R Z6604 u40 40) u104 104),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u113 Z2514 113),(R (R (R Z7665 u40 40) u88 88) u104 104),(R u113 Z2514 113),(R u113 Z2514 113)⟩,Z3536⟩,⟨⟨(R Z748 u31 31),(R (R (R Z5130 u14 14) u78 78) u103 103),(R Z748 u31 31),(R Z748 u31 31)⟩,⟨(R (R Z1813 u103 103) u107 107),(R (R Z7060 u40 40) u104 104),(R (R Z1813 u103 103) u107 107),(R (R Z1813 u103 103) u107 107)⟩,⟨(R Z2705 u61 61),(R (R Z7810 u40 40) u104 104),(R Z2705 u61 61),(R Z2705 u61 61)⟩,Z3824⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z4206,(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨Z1131,(R (R Z5823 u103 103) u107 107),Z1131,Z1131⟩,⟨Z2186,(R Z7406 u80 80),Z2186,Z2186⟩,(R u60 Z2958 60)⟩,⟨⟨(R Z297 u78 78),Z4831,(R Z297 u78 78),(R Z297 u78 78)⟩,⟨Z1358,Z6440,Z1358,Z1358⟩,⟨Z2329,(R (R Z7531 u40 40) u104 104),Z2329,Z2329⟩,(R (R u63 (R (R Z3235 u31 31) u61 61) 63) u64 64)⟩,⟨⟨Z531,Z5040,Z531,Z531⟩,⟨(R u32 (R u29 Z1501 29) 32),(R Z6652 u64 64),(R u32 (R u29 Z1501 29) 32),(R u32 (R u29 Z1501 29) 32)⟩,⟨(R u49 Z2532 49),(R (R Z7707 u40 40) u104 104),(R u49 Z2532 49),(R u49 Z2532 49)⟩,Z3617⟩,⟨⟨(R u32 Z796 32),(R (R Z5160 u14 14) u78 78),(R u32 Z796 32),(R u32 Z796 32)⟩,⟨(R u68 Z1864 68),Z7143,(R u68 Z1864 68),(R u68 Z1864 68)⟩,Z2764,Z3876⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),(R Z4446 u107 107),(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨(R Z1169 u31 31),Z6092,(R Z1169 u31 31),(R Z1169 u31 31)⟩,⟨Z2215,(R (R (R Z7433 u64 64) u80 80) u88 88),Z2215,Z2215⟩,(R u63 (R u60 Z3000 60) 63)⟩,⟨⟨Z329,(R (R (R Z4915 u14 14) u78 78) u107 107),Z329,Z329⟩,⟨Z1396,(R (R Z6502 u40 40) u104 104),Z1396,Z1396⟩,⟨(R u63 (R u45 Z2385 45) 63),Z7588,(R u63 (R u45 Z2385 45) 63),(R u63 (R u45 Z2385 45) 63)⟩,Z3335⟩,⟨⟨Z565,(R (R Z5088 u14 14) u78 78),Z565,Z565⟩,⟨(R (R u32 (R Z1628 u31 31) 32) u64 64),(R Z6935 u80 80),(R (R u32 (R Z1628 u31 31) 32) u64 64),(R (R u32 (R Z1628 u31 31) 32) u64 64)⟩,⟨(R u49 Z2587 49),(R (R Z7744 u40 40) u104 104),(R u49 Z2587 49),(R u49 Z2587 49)⟩,Z3675⟩,⟨⟨(R Z907 u20 20),(R (R Z5185 u14 14) u78 78),(R Z907 u20 20),(R Z907 u20 20)⟩,⟨Z1956,(R Z7195 u80 80),Z1956,Z1956⟩,Z2783,Z3996⟩⟩,⟨⟨⟨(R u84 (R u68 Z183 68) 84),(R Z4743 u103 103),(R u84 (R u68 Z183 68) 84),(R u84 (R u68 Z183 68) 84)⟩,⟨(R u32 Z1216 32),(R (R Z6264 u40 40) u104 104),(R u32 Z1216 32),(R u32 Z1216 32)⟩,⟨(R u60 Z2261 60),(R (R Z7452 u64 64) u80 80),(R u60 Z2261 60),(R u60 Z2261 60)⟩,(R u60 Z3060 60)⟩,⟨⟨(R Z377 u40 40),Z4967,(R Z377 u40 40),(R Z377 u40 40)⟩,⟨(R u60 (R u32 Z1420 32) 60),Z6564,(R u60 (R u32 Z1420 32) 60),(R u60 (R u32 Z1420 32) 60)⟩,⟨Z2473,(R Z7637 u88 88),Z2473,Z2473⟩,Z3464⟩,⟨⟨(R u68 Z600 68),(R (R Z5108 u14 14) u78 78),(R u68 Z600 68),(R u68 Z600 68)⟩,⟨Z1749,Z6987,Z1749,Z1749⟩,⟨Z2628,Z7784,Z2628,Z2628⟩,Z3759⟩,⟨⟨(R u84 Z969 84),(R Z5425 u107 107),(R u84 Z969 84),(R u84 Z969 84)⟩,⟨Z2003,(R (R Z7270 u40 40) u104 104),Z2003,Z2003⟩,(R (R Z2834 u103 103) u127 127),(R (R Z4132 u14 14) u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R (R (R Z4166 u14 14) u78 78) u107 107),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1091,(R Z5573 u107 107),Z1091,Z1091⟩,⟨Z2166,Z7363,Z2166,Z2166⟩,(R (R Z2890 u88 88) u104 104)⟩,⟨⟨(R Z272 u14 14),Z4777,(R Z272 u14 14),(R Z272 u14 14)⟩,⟨Z1327,(R (R Z6372 u40 40) u104 104),Z1327,Z1327⟩,⟨(R u109 Z2316 109),(R (R Z7478 u64 64) u80 80),(R u109 Z2316 109),(R u109 Z2316 109)⟩,Z3197⟩,⟨⟨Z501,(R Z5015 u107 107),Z501,Z501⟩,⟨(R u93 Z1489 93),(R (R Z6610 u40 40) u104 104),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u113 Z2518 113),(R Z7669 u88 88),(R u113 Z2518 113),(R u113 Z2518 113)⟩,Z3546⟩,⟨⟨(R Z772 u80 80),(R (R Z5134 u14 14) u78 78),(R Z772 u80 80),(R Z772 u80 80)⟩,⟨Z1818,(R (R (R Z7074 u40 40) u80 80) u104 104),Z1818,Z1818⟩,⟨(R u113 Z2719 113),(R (R Z7815 u40 40) u104 104),(R u113 Z2719 113),(R u113 Z2719 113)⟩,Z3830⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4238,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R Z1143 u88 88),(R Z5838 u107 107),(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨Z2198,(R Z7417 u80 80),Z2198,Z2198⟩,Z2978⟩,⟨⟨Z302,(R Z4878 u103 103),Z302,Z302⟩,⟨Z1368,(R Z6458 u88 88),Z1368,Z1368⟩,⟨(R u45 Z2334 45),(R (R Z7540 u40 40) u104 104),(R u45 Z2334 45),(R u45 Z2334 45)⟩,(R (R (R Z3312 u96 96) u124 124) u127 127)⟩,⟨⟨Z541,(R (R Z5058 u14 14) u78 78),Z541,Z541⟩,⟨(R u29 Z1507 29),Z6668,(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u113 Z2552 113),(R (R (R Z7711 u40 40) u64 64) u104 104),(R u113 Z2552 113),(R u113 Z2552 113)⟩,Z3632⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R (R (R (R Z5166 u14 14) u78 78) u103 103) u107 107),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1894,(R (R Z7148 u40 40) u104 104),Z1894,Z1894⟩,Z2771,Z3880⟩⟩,⟨⟨⟨(R u65 Z125 65),(R Z4651 u107 107),(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1192,(R (R Z6138 u40 40) u104 104),Z1192,Z1192⟩,⟨(R u60 Z2245 60),(R Z7437 u80 80),(R u60 Z2245 60),(R u60 Z2245 60)⟩,(R u60 Z3009 60)⟩,⟨⟨Z340,Z4922,Z340,Z340⟩,⟨Z1406,Z6520,Z1406,Z1406⟩,⟨(R u45 Z2395 45),Z7598,(R u45 Z2395 45),(R u45 Z2395 45)⟩,Z3384⟩,⟨⟨Z571,(R (R Z5093 u14 14) u78 78),Z571,Z571⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z6941 u80 80),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u49 Z2591 49),Z7752,(R u49 Z2591 49),(R u49 Z2591 49)⟩,Z3710⟩,⟨⟨(R u84 Z923 84),Z5218,(R u84 Z923 84),(R u84 Z923 84)⟩,⟨Z1968,Z7210,Z1968,Z1968⟩,Z2787,(R (R Z4049 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u84 (R u68 Z187 68) 84),(R (R Z4751 u14 14) u78 78),(R u84 (R u68 Z187 68) 84),(R u84 (R u68 Z187 68) 84)⟩,⟨(R u29 Z1255 29),(R (R Z6302 u80 80) u88 88),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z2286,(R Z7456 u80 80),Z2286,Z2286⟩,(R u60 Z3067 60)⟩,⟨⟨Z406,Z4972,Z406,Z406⟩,⟨(R u60 Z1429 60),(R (R Z6570 u40 40) u104 104),(R u60 Z1429 60),(R u60 Z1429 60)⟩,⟨(R (R Z2486 u80 80) u104 104),(R (R (R Z7644 u40 40) u88 88) u104 104),(R (R Z2486 u80 80) u104 104),(R (R Z2486 u80 80) u104 104)⟩,Z3489⟩,⟨⟨Z607,(R (R Z5113 u14 14) u78 78),Z607,Z607⟩,⟨Z1759,(R (R Z7001 u40 40) u104 104),Z1759,Z1759⟩,⟨(R Z2651 u20 20),(R (R Z7798 u40 40) u104 104),(R Z2651 u20 20),(R Z2651 u20 20)⟩,Z3767⟩,⟨⟨(R u84 Z1017 84),(R Z5448 u107 107),(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨(R u45 Z2096 45),(R Z7298 u80 80),(R u45 Z2096 45),(R u45 Z2096 45)⟩,(R (R Z2838 u103 103) u127 127),(R (R Z4140 u14 14) u78 78)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),(R (R Z4152 u14 14) u78 78),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u84 (R u68 Z1029 68) 84),Z5489,(R u84 (R u68 Z1029 68) 84),(R u84 (R u68 Z1029 68) 84)⟩,⟨Z2136,(R (R Z7306 u64 64) u80 80),Z2136,Z2136⟩,Z2847⟩,⟨⟨(R u65 Z226 65),(R (R Z4758 u14 14) u78 78),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R u93 Z1281 93),(R (R (R Z6318 u40 40) u80 80) u104 104),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R u45 Z2297 45),(R (R (R Z7462 u40 40) u80 80) u104 104),(R u45 Z2297 45),(R u45 Z2297 45)⟩,(R (R u60 Z3077 60) u64 64)⟩,⟨⟨(R u65 Z447 65),Z4979,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u84 Z1453 84),Z6580,(R u84 Z1453 84),(R u84 Z1453 84)⟩,⟨(R u113 Z2507 113),(R Z7658 u88 88),(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z3498⟩,⟨⟨(R u109 (R u93 Z660 93) 109),(R (R Z5120 u14 14) u78 78),(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨Z1765,(R (R Z7011 u40 40) u104 104),Z1765,Z1765⟩,⟨(R u84 Z2667 84),(R (R Z7803 u40 40) u104 104),(R u84 Z2667 84),(R u84 Z2667 84)⟩,Z3800⟩⟩,⟨⟨⟨Z35,(R (R Z4172 u14 14) u78 78),Z35,Z35⟩,⟨Z1107,Z5675,Z1107,Z1107⟩,⟨Z2176,(R (R Z7373 u40 40) u104 104),Z2176,Z2176⟩,(R u113 Z2927 113)⟩,⟨⟨Z285,Z4809,Z285,Z285⟩,⟨Z1349,(R Z6404 u88 88),Z1349,Z1349⟩,⟨(R u109 Z2321 109),(R Z7503 u88 88),(R u109 Z2321 109),(R u109 Z2321 109)⟩,Z3206⟩,⟨⟨Z509,Z5025,Z509,Z509⟩,⟨(R u93 Z1494 93),(R (R Z6622 u40 40) u104 104),(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u49 Z2524 49),(R (R Z7684 u64 64) u88 88),(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3575⟩,⟨⟨(R u32 Z783 32),(R (R (R Z5151 u14 14) u78 78) u107 107),(R u32 Z783 32),(R u32 Z783 32)⟩,⟨Z1846,Z7100,Z1846,Z1846⟩,⟨Z2748,(R Z7842 u64 64),Z2748,Z2748⟩,Z3861⟩⟩,⟨⟨⟨Z88,(R Z4390 u103 103),Z88,Z88⟩,⟨Z1148,Z6036,Z1148,Z1148⟩,⟨Z2207,(R (R Z7425 u80 80) u88 88),Z2207,Z2207⟩,Z2991⟩,⟨⟨Z315,(R (R Z4907 u14 14) u78 78),Z315,Z315⟩,⟨(R Z1383 u31 31),(R Z6472 u88 88),(R Z1383 u31 31),(R Z1383 u31 31)⟩,⟨(R u109 Z2358 109),(R (R (R Z7545 u40 40) u64 64) u104 104),(R u109 Z2358 109),(R u109 Z2358 109)⟩,Z3317⟩,⟨⟨Z555,(R (R Z5064 u14 14) u78 78),Z555,Z555⟩,⟨(R (R Z1552 u78 78) u96 96),(R Z6712 u64 64),(R (R Z1552 u78 78) u96 96),(R (R Z1552 u78 78) u96 96)⟩,⟨(R u113 Z2557 113),(R Z7732 u64 64),(R u113 Z2557 113),(R u113 Z2557 113)⟩,Z3642⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R (R Z5173 u14 14) u78 78),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1931,(R Z7169 u64 64),Z1931,Z1931⟩,Z2776,Z3885⟩⟩,⟨⟨⟨(R u65 Z130 65),(R (R Z4733 u14 14) u78 78),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R Z1199 u88 88),(R (R Z6202 u40 40) u104 104),(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨Z2251,(R Z7442 u80 80),Z2251,Z2251⟩,(R (R (R Z3048 u107 107) u124 124) u127 127)⟩,⟨⟨(R Z351 u103 103),(R Z4931 u107 107),(R Z351 u103 103),(R Z351 u103 103)⟩,⟨Z1411,Z6534,Z1411,Z1411⟩,⟨Z2435,(R (R Z7608 u40 40) u104 104),Z2435,Z2435⟩,Z3422⟩,⟨⟨Z584,(R (R Z5098 u14 14) u78 78),Z584,Z584⟩,⟨(R u113 (R u65 Z1701 65) 113),Z6956,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2612 113),(R (R Z7772 u40 40) u104 104),(R u113 Z2612 113),(R u113 Z2612 113)⟩,Z3733⟩,⟨⟨(R Z957 u20 20),Z5245,(R Z957 u20 20),(R Z957 u20 20)⟩,⟨(R Z1974 u104 104),(R (R Z7240 u40 40) u104 104),(R Z1974 u104 104),(R Z1974 u104 104)⟩,(R u63 Z2802 63),(R Z4099 u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R (R Z4157 u14 14) u78 78) u103 103),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1042,(R Z5524 u103 103),Z1042,Z1042⟩,⟨Z2152,(R Z7336 u88 88),Z2152,Z2152⟩,(R (R Z2864 u40 40) u64 64)⟩,⟨⟨(R u65 Z239 65),(R (R (R Z4762 u14 14) u78 78) u107 107),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R u93 Z1293 93),(R Z6328 u80 80),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R u45 Z2302 45),(R (R (R Z7466 u40 40) u80 80) u104 104),(R u45 Z2302 45),(R u45 Z2302 45)⟩,(R u109 (R u93 Z3151 93) 109)⟩,⟨⟨Z483,(R Z4985 u107 107),Z483,Z483⟩,⟨(R u29 Z1477 29),(R Z6597 u64 64),(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u113 Z2511 113),(R (R (R Z7662 u40 40) u88 88) u104 104),(R u113 Z2511 113),(R u113 Z2511 113)⟩,Z3505⟩,⟨⟨Z729,(R (R Z5125 u14 14) u78 78),Z729,Z729⟩,⟨Z1789,Z7020,Z1789,Z1789⟩,⟨Z2681,(R (R (R Z7807 u40 40) u64 64) u104 104),Z2681,Z2681⟩,Z3816⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R Z4182 u14 14) u78 78),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1116,(R Z5694 u107 107),Z1116,Z1116⟩,⟨Z2183,(R (R Z7399 u80 80) u88 88),Z2183,Z2183⟩,(R u113 Z2939 113)⟩,⟨⟨(R Z294 u78 78),(R Z4820 u107 107),(R Z294 u78 78),(R Z294 u78 78)⟩,⟨Z1355,(R (R Z6420 u40 40) u104 104),Z1355,Z1355⟩,⟨(R u109 Z2325 109),(R (R Z7514 u40 40) u104 104),(R u109 Z2325 109),(R u109 Z2325 109)⟩,(R (R u63 (R Z3232 u61 61) 63) u64 64)⟩,⟨⟨Z518,(R Z5031 u103 103),Z518,Z518⟩,⟨(R u93 Z1498 93),Z6632,(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u49 Z2529 49),(R Z7704 u64 64),(R u49 Z2529 49),(R u49 Z2529 49)⟩,Z3614⟩,⟨⟨(R u32 Z787 32),(R (R (R Z5157 u14 14) u78 78) u103 103),(R u32 Z787 32),(R u32 Z787 32)⟩,⟨Z1858,(R (R Z7129 u40 40) u104 104),Z1858,Z1858⟩,Z2757,Z3873⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4406,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z1158,(R (R Z6070 u40 40) u104 104),Z1158,Z1158⟩,⟨Z2212,(R (R Z7429 u80 80) u88 88),Z2212,Z2212⟩,(R Z2996 u124 124)⟩,⟨⟨Z321,(R (R Z4912 u14 14) u78 78),Z321,Z321⟩,⟨Z1390,(R (R Z6490 u64 64) u88 88),Z1390,Z1390⟩,⟨Z2382,(R (R Z7580 u40 40) u104 104),Z2382,Z2382⟩,Z3325⟩,⟨⟨(R Z562 u107 107),(R (R Z5068 u14 14) u78 78),(R Z562 u107 107),(R Z562 u107 107)⟩,⟨(R u32 Z1620 32),(R (R Z6924 u40 40) u104 104),(R u32 Z1620 32),(R u32 Z1620 32)⟩,⟨(R u49 Z2577 49),(R (R Z7741 u40 40) u104 104),(R u49 Z2577 49),(R u49 Z2577 49)⟩,Z3651⟩,⟨⟨Z901,(R (R (R Z5179 u14 14) u78 78) u107 107),Z901,Z901⟩,⟨(R Z1947 u40 40),(R Z7191 u80 80),(R Z1947 u40 40),(R Z1947 u40 40)⟩,Z2780,(R (R Z3980 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u84 (R u68 Z179 68) 84),Z4738,(R u84 (R u68 Z179 68) 84),(R u84 (R u68 Z179 68) 84)⟩,⟨(R u32 Z1209 32),(R Z6234 u80 80),(R u32 Z1209 32),(R u32 Z1209 32)⟩,⟨(R u60 Z2258 60),(R Z7446 u80 80),(R u60 Z2258 60),(R u60 Z2258 60)⟩,(R u60 Z3054 60)⟩,⟨⟨Z356,Z4961,Z356,Z356⟩,⟨Z1416,Z6542,Z1416,Z1416⟩,⟨(R (R Z2460 u40 40) u64 64),Z7616,(R (R Z2460 u40 40) u64 64),(R (R Z2460 u40 40) u64 64)⟩,Z3434⟩,⟨⟨(R u68 Z593 68),(R (R Z5105 u14 14) u78 78),(R u68 Z593 68),(R u68 Z593 68)⟩,⟨Z1735,(R Z6975 u88 88),Z1735,Z1735⟩,⟨(R u113 Z2616 113),Z7776,(R u113 Z2616 113),(R u113 Z2616 113)⟩,Z3739⟩,⟨⟨Z962,(R Z5292 u107 107),Z962,Z962⟩,⟨(R Z1998 u40 40),Z7258,(R Z1998 u40 40),(R Z1998 u40 40)⟩,Z2810,(R (R Z4123 u14 14) u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R (R Z4162 u14 14) u78 78),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u93 Z1077 93),(R Z5561 u103 103),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z2159,Z7351,Z2159,Z2159⟩,Z2871⟩,⟨⟨Z266,Z4770,Z266,Z266⟩,⟨Z1321,(R (R Z6348 u64 64) u80 80),Z1321,Z1321⟩,⟨(R u109 Z2313 109),(R Z7471 u80 80),(R u109 Z2313 109),(R u109 Z2313 109)⟩,(R (R Z3182 u61 61) u64 64)⟩,⟨⟨Z495,(R Z4994 u103 103),Z495,Z495⟩,⟨(R u93 Z1486 93),(R (R Z6605 u40 40) u104 104),(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u113 Z2515 113),(R (R (R (R Z7666 u40 40) u64 64) u88 88) u104 104),(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3540⟩,⟨⟨(R Z750 u31 31),(R (R Z5131 u14 14) u78 78),(R Z750 u31 31),(R Z750 u31 31)⟩,⟨(R Z1814 u103 103),(R Z7068 u80 80),(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨(R u113 Z2708 113),(R (R (R Z7811 u40 40) u64 64) u104 104),(R u113 Z2708 113),(R u113 Z2708 113)⟩,Z3826⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),(R Z4222 u103 103),(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,⟨Z1139,(R (R Z5824 u103 103) u107 107),Z1139,Z1139⟩,⟨Z2187,(R (R Z7410 u64 64) u80 80),Z2187,Z2187⟩,(R u60 Z2959 60)⟩,⟨⟨(R Z298 u78 78),Z4836,(R Z298 u78 78),(R Z298 u78 78)⟩,⟨Z1359,Z6444,Z1359,Z1359⟩,⟨(R u45 Z2330 45),Z7532,(R u45 Z2330 45),(R u45 Z2330 45)⟩,(R u63 (R (R Z3237 u31 31) u61 61) 63)⟩,⟨⟨Z533,(R Z5042 u107 107),Z533,Z533⟩,⟨(R u32 (R u29 Z1502 29) 32),Z6656,(R u32 (R u29 Z1502 29) 32),(R u32 (R u29 Z1502 29) 32)⟩,⟨(R u113 Z2549 113),(R (R Z7708 u40 40) u104 104),(R u113 Z2549 113),(R u113 Z2549 113)⟩,Z3618⟩,⟨⟨(R u32 Z797 32),(R (R Z5161 u14 14) u78 78),(R u32 Z797 32),(R u32 Z797 32)⟩,⟨(R Z1865 u104 104),(R (R Z7145 u40 40) u104 104),(R Z1865 u104 104),(R Z1865 u104 104)⟩,Z2768,Z3877⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),(R Z4448 u107 107),(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨(R Z1172 u31 31),(R Z6110 u80 80),(R Z1172 u31 31),(R Z1172 u31 31)⟩,⟨Z2242,(R Z7434 u80 80),Z2242,Z2242⟩,(R u60 Z3002 60)⟩,⟨⟨Z331,(R (R Z4916 u14 14) u78 78),Z331,Z331⟩,⟨Z1400,(R (R Z6504 u40 40) u104 104),Z1400,Z1400⟩,⟨(R u45 Z2386 45),(R (R Z7589 u40 40) u104 104),(R u45 Z2386 45),(R u45 Z2386 45)⟩,Z3339⟩,⟨⟨Z566,(R (R Z5089 u14 14) u78 78),Z566,Z566⟩,⟨(R (R u32 (R Z1629 u31 31) 32) u64 64),(R Z6937 u80 80),(R (R u32 (R Z1629 u31 31) 32) u64 64),(R (R u32 (R Z1629 u31 31) 32) u64 64)⟩,⟨(R u49 Z2588 49),(R (R Z7745 u40 40) u104 104),(R u49 Z2588 49),(R u49 Z2588 49)⟩,Z3684⟩,⟨⟨(R u84 Z920 84),(R (R Z5188 u14 14) u78 78),(R u84 Z920 84),(R u84 Z920 84)⟩,⟨Z1957,(R Z7199 u80 80),Z1957,Z1957⟩,Z2784,(R Z4020 u103 103)⟩⟩,⟨⟨⟨(R u84 (R u68 Z184 68) 84),Z4746,(R u84 (R u68 Z184 68) 84),(R u84 (R u68 Z184 68) 84)⟩,⟨(R u32 Z1221 32),Z6266,(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨(R u60 Z2262 60),(R (R (R Z7453 u40 40) u80 80) u104 104),(R u60 Z2262 60),(R u60 Z2262 60)⟩,(R u60 Z3061 60)⟩,⟨⟨(R (R Z378 u4 4) u40 40),Z4969,(R (R Z378 u4 4) u40 40),(R (R Z378 u4 4) u40 40)⟩,⟨(R u60 Z1423 60),(R Z6566 u64 64),(R u60 Z1423 60),(R u60 Z1423 60)⟩,⟨(R (R Z2483 u80 80) u104 104),(R Z7638 u88 88),(R (R Z2483 u80 80) u104 104),(R (R Z2483 u80 80) u104 104)⟩,Z3465⟩,⟨⟨Z601,(R (R (R Z5109 u14 14) u78 78) u107 107),Z601,Z601⟩,⟨Z1751,Z6990,Z1751,Z1751⟩,⟨(R u60 Z2633 60),(R Z7786 u64 64),(R u60 Z2633 60),(R u60 Z2633 60)⟩,Z3762⟩,⟨⟨(R u84 Z971 84),Z5427,(R u84 Z971 84),(R u84 Z971 84)⟩,⟨Z2083,Z7284,Z2083,Z2083⟩,(R Z2835 u127 127),(R (R Z4134 u14 14) u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R (R (R Z4167 u14 14) u78 78) u107 107),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1095,Z5593,Z1095,Z1095⟩,⟨Z2170,(R Z7369 u64 64),Z2170,Z2170⟩,(R (R Z2891 u88 88) u104 104)⟩,⟨⟨(R Z273 u14 14),Z4779,(R Z273 u14 14),(R Z273 u14 14)⟩,⟨Z1329,Z6378,Z1329,Z1329⟩,⟨(R u109 Z2317 109),(R (R Z7482 u64 64) u80 80),(R u109 Z2317 109),(R u109 Z2317 109)⟩,Z3198⟩,⟨⟨Z505,Z5019,Z505,Z505⟩,⟨(R u93 Z1490 93),(R (R Z6612 u40 40) u104 104),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u113 Z2519 113),(R Z7670 u88 88),(R u113 Z2519 113),(R u113 Z2519 113)⟩,Z3547⟩,⟨⟨(R Z773 u80 80),(R (R Z5136 u14 14) u78 78),(R Z773 u80 80),(R Z773 u80 80)⟩,⟨Z1820,(R Z7077 u80 80),Z1820,Z1820⟩,⟨(R u113 Z2726 113),(R (R (R Z7816 u40 40) u64 64) u104 104),(R u113 Z2726 113),(R u113 Z2726 113)⟩,Z3854⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4239,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R Z1144 u88 88),Z5848,(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨Z2199,(R Z7419 u80 80),Z2199,Z2199⟩,Z2979⟩,⟨⟨Z308,(R Z4879 u103 103),Z308,Z308⟩,⟨Z1369,(R Z6460 u88 88),Z1369,Z1369⟩,⟨(R u45 Z2335 45),(R (R Z7541 u40 40) u104 104),(R u45 Z2335 45),(R u45 Z2335 45)⟩,(R (R (R Z3313 u96 96) u124 124) u127 127)⟩,⟨⟨Z543,(R (R Z5059 u14 14) u78 78),Z543,Z543⟩,⟨(R u29 Z1509 29),(R Z6672 u64 64),(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u113 Z2553 113),Z7714,(R u113 Z2553 113),(R u113 Z2553 113)⟩,Z3633⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R (R (R Z5167 u14 14) u78 78) u103 103),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u109 Z1905 109),(R (R Z7150 u40 40) u104 104),(R u109 Z1905 109),(R u109 Z1905 109)⟩,Z2772,Z3881⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z4652 u107 107),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R Z1195 u88 88),(R (R Z6140 u40 40) u104 104),(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨Z2246,(R Z7438 u80 80),Z2246,Z2246⟩,(R u63 Z3016 63)⟩,⟨⟨Z343,Z4923,Z343,Z343⟩,⟨Z1407,Z6524,Z1407,Z1407⟩,⟨(R u63 (R u45 Z2396 45) 63),(R Z7604 u64 64),(R u63 (R u45 Z2396 45) 63),(R u63 (R u45 Z2396 45) 63)⟩,Z3385⟩,⟨⟨Z572,(R (R (R Z5094 u14 14) u78 78) u103 103),Z572,Z572⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R Z6945 u64 64) u80 80),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2602 113),Z7757,(R u113 Z2602 113),(R u113 Z2602 113)⟩,Z3716⟩,⟨⟨Z926,(R Z5227 u103 103),Z926,Z926⟩,⟨Z1969,(R (R Z7219 u40 40) u104 104),Z1969,Z1969⟩,(R u63 Z2795 63),(R (R Z4050 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u68 Z189 68),(R (R Z4753 u14 14) u78 78),(R u68 Z189 68),(R u68 Z189 68)⟩,⟨(R u29 Z1260 29),(R (R Z6304 u80 80) u88 88),(R u29 Z1260 29),(R u29 Z1260 29)⟩,⟨(R (R Z2289 u107 107) u124 124),(R Z7458 u80 80),(R (R Z2289 u107 107) u124 124),(R (R Z2289 u107 107) u124 124)⟩,(R u60 Z3068 60)⟩,⟨⟨(R u1 Z408 1),(R Z4973 u107 107),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R u60 (R u32 Z1432 32) 60),(R (R Z6572 u40 40) u104 104),(R u60 (R u32 Z1432 32) 60),(R u60 (R u32 Z1432 32) 60)⟩,⟨(R (R Z2487 u80 80) u104 104),(R Z7649 u88 88),(R (R Z2487 u80 80) u104 104),(R (R Z2487 u80 80) u104 104)⟩,Z3491⟩,⟨⟨(R u68 Z611 68),(R (R Z5115 u14 14) u78 78),(R u68 Z611 68),(R u68 Z611 68)⟩,⟨Z1760,Z7004,Z1760,Z1760⟩,⟨Z2660,(R (R Z7799 u40 40) u104 104),Z2660,Z2660⟩,Z3773⟩,⟨⟨(R u84 (R u68 Z1018 68) 84),Z5449,(R u84 (R u68 Z1018 68) 84),(R u84 (R u68 Z1018 68) 84)⟩,⟨(R u109 Z2115 109),(R (R (R Z7299 u40 40) u80 80) u104 104),(R u109 Z2115 109),(R u109 Z2115 109)⟩,(R (R Z2839 u103 103) u127 127),(R (R Z4142 u14 14) u78 78)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),(R (R Z4154 u14 14) u78 78),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u84 (R u68 Z1031 68) 84),(R Z5495 u107 107),(R u84 (R u68 Z1031 68) 84),(R u84 (R u68 Z1031 68) 84)⟩,⟨Z2145,(R (R Z7312 u40 40) u104 104),Z2145,Z2145⟩,Z2853⟩,⟨⟨(R u65 Z227 65),(R (R Z4759 u14 14) u78 78),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u93 Z1286 93),(R (R (R Z6320 u40 40) u80 80) u104 104),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R u45 Z2298 45),(R (R (R Z7463 u40 40) u80 80) u104 104),(R u45 Z2298 45),(R u45 Z2298 45)⟩,(R (R u60 Z3078 60) u64 64)⟩,⟨⟨Z455,Z4981,Z455,Z455⟩,⟨(R (R Z1462 u96 96) u124 124),Z6588,(R (R Z1462 u96 96) u124 124),(R (R Z1462 u96 96) u124 124)⟩,⟨(R u113 Z2508 113),(R (R Z7659 u64 64) u88 88),(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z3500⟩,⟨⟨(R u109 (R u93 Z663 93) 109),(R (R (R Z5121 u14 14) u78 78) u107 107),(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨Z1770,(R (R Z7013 u40 40) u104 104),Z1770,Z1770⟩,⟨(R u84 Z2670 84),(R (R Z7804 u40 40) u104 104),(R u84 Z2670 84),(R u84 Z2670 84)⟩,Z3803⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R Z4174 u14 14) u78 78),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1108,(R (R Z5681 u103 103) u107 107),Z1108,Z1108⟩,⟨Z2177,(R (R Z7375 u40 40) u104 104),Z2177,Z2177⟩,(R u113 Z2928 113)⟩,⟨⟨Z286,Z4813,Z286,Z286⟩,⟨Z1351,Z6408,Z1351,Z1351⟩,⟨(R u109 Z2322 109),(R (R (R Z7504 u40 40) u88 88) u104 104),(R u109 Z2322 109),(R u109 Z2322 109)⟩,Z3207⟩,⟨⟨(R Z511 u78 78),Z5027,(R Z511 u78 78),(R Z511 u78 78)⟩,⟨(R u93 Z1495 93),(R (R Z6624 u40 40) u104 104),(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u49 Z2525 49),(R (R Z7687 u64 64) u88 88),(R u49 Z2525 49),(R u49 Z2525 49)⟩,Z3589⟩,⟨⟨Z784,(R (R Z5152 u14 14) u78 78),Z784,Z784⟩,⟨(R u68 Z1848 68),(R (R (R Z7110 u40 40) u88 88) u104 104),(R u68 Z1848 68),(R u68 Z1848 68)⟩,Z2749,Z3864⟩⟩,⟨⟨⟨(R u1 Z99 1),(R Z4392 u103 103),(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z1151,(R Z6042 u80 80),Z1151,Z1151⟩,⟨Z2209,(R (R (R (R Z7426 u40 40) u80 80) u88 88) u104 104),Z2209,Z2209⟩,(R Z2993 u124 124)⟩,⟨⟨Z317,(R (R Z4908 u14 14) u78 78),Z317,Z317⟩,⟨(R Z1385 u31 31),(R Z6478 u88 88),(R Z1385 u31 31),(R Z1385 u31 31)⟩,⟨(R u109 Z2360 109),Z7547,(R u109 Z2360 109),(R u109 Z2360 109)⟩,Z3319⟩,⟨⟨Z559,(R (R (R Z5065 u14 14) u78 78) u103 103),Z559,Z559⟩,⟨(R u93 Z1590 93),(R Z6886 u80 80),(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u113 Z2558 113),(R (R Z7733 u40 40) u104 104),(R u113 Z2558 113),(R u113 Z2558 113)⟩,Z3644⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R (R Z5174 u14 14) u78 78),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1942,(R Z7172 u64 64),Z1942,Z1942⟩,Z2777,Z3886⟩⟩,⟨⟨⟨(R u84 (R u68 Z173 68) 84),Z4734,(R u84 (R u68 Z173 68) 84),(R u84 (R u68 Z173 68) 84)⟩,⟨Z1200,Z6212,Z1200,Z1200⟩,⟨(R u60 Z2252 60),(R (R Z7443 u64 64) u80 80),(R u60 Z2252 60),(R u60 Z2252 60)⟩,(R (R Z3049 u107 107) u124 124)⟩,⟨⟨(R Z352 u103 103),Z4935,(R Z352 u103 103),(R Z352 u103 103)⟩,⟨Z1412,Z6536,Z1412,Z1412⟩,⟨(R (R Z2456 u40 40) u64 64),(R (R Z7609 u40 40) u104 104),(R (R Z2456 u40 40) u64 64),(R (R Z2456 u40 40) u64 64)⟩,Z3424⟩,⟨⟨Z588,(R (R Z5100 u14 14) u78 78),Z588,Z588⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z6971 u88 88),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2613 113),(R (R Z7773 u40 40) u104 104),(R u113 Z2613 113),(R u113 Z2613 113)⟩,Z3735⟩,⟨⟨(R Z958 u20 20),(R Z5252 u107 107),(R Z958 u20 20),(R Z958 u20 20)⟩,⟨Z1975,Z7243,Z1975,Z1975⟩,(R u63 Z2804 63),(R Z4100 u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R (R Z4158 u14 14) u78 78) u103 103),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u29 Z1044 29),(R Z5526 u107 107),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z2154,(R Z7341 u88 88),Z2154,Z2154⟩,(R (R Z2865 u40 40) u64 64)⟩,⟨⟨Z244,(R (R Z4763 u14 14) u78 78),Z244,Z244⟩,⟨(R u93 Z1299 93),(R Z6338 u80 80),(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨(R u45 Z2305 45),(R (R (R (R Z7467 u40 40) u64 64) u80 80) u104 104),(R u45 Z2305 45),(R u45 Z2305 45)⟩,Z3158⟩,⟨⟨(R Z484 u14 14),Z4986,(R Z484 u14 14),(R Z484 u14 14)⟩,⟨(R (R (R u29 Z1483 29) u31 31) u61 61),(R Z6600 u64 64),(R (R (R u29 Z1483 29) u31 31) u61 61),(R (R (R u29 Z1483 29) u31 31) u61 61)⟩,⟨(R u113 Z2512 113),(R (R (R Z7663 u40 40) u88 88) u104 104),(R u113 Z2512 113),(R u113 Z2512 113)⟩,Z3506⟩,⟨⟨Z746,(R (R Z5128 u14 14) u78 78),Z746,Z746⟩,⟨Z1791,(R Z7021 u64 64),Z1791,Z1791⟩,⟨(R u49 Z2682 49),(R (R Z7808 u40 40) u104 104),(R u49 Z2682 49),(R u49 Z2682 49)⟩,Z3818⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z4183 u14 14) u78 78),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1117,Z5772,Z1117,Z1117⟩,⟨Z2184,(R Z7400 u80 80),Z2184,Z2184⟩,Z2942⟩,⟨⟨(R Z295 u78 78),Z4821,(R Z295 u78 78),(R Z295 u78 78)⟩,⟨Z1356,Z6428,Z1356,Z1356⟩,⟨(R u109 Z2326 109),Z7517,(R u109 Z2326 109),(R u109 Z2326 109)⟩,(R (R u63 (R (R Z3233 u31 31) u61 61) 63) u64 64)⟩,⟨⟨Z519,(R Z5034 u103 103),Z519,Z519⟩,⟨(R u93 Z1499 93),Z6648,(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u49 Z2530 49),(R (R Z7705 u40 40) u104 104),(R u49 Z2530 49),(R u49 Z2530 49)⟩,Z3615⟩,⟨⟨(R u32 Z794 32),(R (R Z5158 u14 14) u78 78),(R u32 Z794 32),(R u32 Z794 32)⟩,⟨(R u68 Z1859 68),Z7135,(R u68 Z1859 68),(R u68 Z1859 68)⟩,Z2762,Z3874⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4408,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z1161,(R (R Z6072 u40 40) u104 104),Z1161,Z1161⟩,⟨Z2213,(R (R Z7430 u80 80) u88 88),Z2213,Z2213⟩,(R Z2998 u124 124)⟩,⟨⟨Z323,(R (R (R Z4913 u14 14) u78 78) u103 103),Z323,Z323⟩,⟨Z1393,Z6496,Z1393,Z1393⟩,⟨(R u45 Z2383 45),Z7581,(R u45 Z2383 45),(R u45 Z2383 45)⟩,Z3328⟩,⟨⟨(R Z563 u107 107),(R (R Z5069 u14 14) u78 78),(R Z563 u107 107),(R Z563 u107 107)⟩,⟨(R u32 Z1623 32),(R Z6932 u80 80),(R u32 Z1623 32),(R u32 Z1623 32)⟩,⟨(R u49 Z2578 49),(R (R Z7742 u40 40) u104 104),(R u49 Z2578 49),(R u49 Z2578 49)⟩,Z3668⟩,⟨⟨(R Z905 u20 20),(R (R (R Z5181 u14 14) u78 78) u107 107),(R Z905 u20 20),(R Z905 u20 20)⟩,⟨(R Z1948 u40 40),(R Z7192 u80 80),(R Z1948 u40 40),(R Z1948 u40 40)⟩,Z2781,Z3990⟩⟩,⟨⟨⟨(R u68 Z180 68),Z4739,(R u68 Z180 68),(R u68 Z180 68)⟩,⟨(R u32 Z1210 32),(R Z6246 u88 88),(R u32 Z1210 32),(R u32 Z1210 32)⟩,⟨(R u60 Z2259 60),(R Z7447 u80 80),(R u60 Z2259 60),(R u60 Z2259 60)⟩,(R u60 Z3055 60)⟩,⟨⟨Z361,Z4962,Z361,Z361⟩,⟨(R u60 Z1417 60),Z6546,(R u60 Z1417 60),(R u60 Z1417 60)⟩,⟨(R (R Z2461 u40 40) u64 64),(R (R (R Z7635 u40 40) u88 88) u104 104),(R (R Z2461 u40 40) u64 64),(R (R Z2461 u40 40) u64 64)⟩,Z3460⟩,⟨⟨Z594,(R (R Z5106 u14 14) u78 78),Z594,Z594⟩,⟨Z1736,(R Z6979 u88 88),Z1736,Z1736⟩,⟨(R u113 Z2617 113),Z7780,(R u113 Z2617 113),(R u113 Z2617 113)⟩,Z3756⟩,⟨⟨(R u84 Z967 84),Z5296,(R u84 Z967 84),(R u84 Z967 84)⟩,⟨(R Z1999 u40 40),(R (R Z7266 u40 40) u104 104),(R Z1999 u40 40),(R Z1999 u40 40)⟩,Z2817,(R (R Z4124 u14 14) u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R (R Z4163 u14 14) u78 78),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u93 Z1082 93),(R Z5562 u103 103),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z2164,(R (R Z7354 u40 40) u104 104),Z2164,Z2164⟩,Z2877⟩,⟨⟨(R Z269 u14 14),Z4774,(R Z269 u14 14),(R Z269 u14 14)⟩,⟨Z1322,(R (R Z6369 u40 40) u104 104),Z1322,Z1322⟩,⟨(R u109 Z2314 109),(R (R Z7473 u64 64) u80 80),(R u109 Z2314 109),(R u109 Z2314 109)⟩,(R Z3183 u61 61)⟩,⟨⟨Z499,Z4997,Z499,Z499⟩,⟨(R u93 Z1487 93),(R (R Z6606 u40 40) u104 104),(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u113 Z2516 113),(R Z7667 u88 88),(R u113 Z2516 113),(R u113 Z2516 113)⟩,Z3543⟩,⟨⟨Z767,(R (R (R Z5132 u14 14) u78 78) u107 107),Z767,Z767⟩,⟨(R Z1815 u107 107),(R Z7069 u80 80),(R Z1815 u107 107),(R Z1815 u107 107)⟩,⟨(R u113 Z2713 113),(R (R Z7812 u40 40) u104 104),(R u113 Z2713 113),(R u113 Z2713 113)⟩,Z3827⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),(R Z4223 u103 103),(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,⟨Z1140,(R (R Z5826 u103 103) u107 107),Z1140,Z1140⟩,⟨Z2188,(R (R Z7411 u80 80) u88 88),Z2188,Z2188⟩,(R u60 Z2962 60)⟩,⟨⟨(R Z299 u78 78),Z4844,(R Z299 u78 78),(R Z299 u78 78)⟩,⟨Z1360,(R Z6452 u88 88),Z1360,Z1360⟩,⟨(R u45 Z2331 45),Z7534,(R u45 Z2331 45),(R u45 Z2331 45)⟩,Z3304⟩,⟨⟨Z536,(R Z5043 u107 107),Z536,Z536⟩,⟨(R u32 (R u29 Z1504 29) 32),Z6660,(R u32 (R u29 Z1504 29) 32),(R u32 (R u29 Z1504 29) 32)⟩,⟨(R u113 Z2550 113),(R (R Z7709 u40 40) u104 104),(R u113 Z2550 113),(R u113 Z2550 113)⟩,Z3619⟩,⟨⟨(R Z799 u14 14),(R (R Z5163 u14 14) u78 78),(R Z799 u14 14),(R Z799 u14 14)⟩,⟨Z1871,(R (R Z7146 u40 40) u104 104),Z1871,Z1871⟩,Z2769,Z3878⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),(R Z4492 u107 107),(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨(R Z1173 u31 31),Z6118,(R Z1173 u31 31),(R Z1173 u31 31)⟩,⟨Z2243,(R Z7435 u80 80),Z2243,Z2243⟩,(R u63 (R u60 Z3005 60) 63)⟩,⟨⟨Z332,(R (R Z4917 u14 14) u78 78),Z332,Z332⟩,⟨Z1401,Z6508,Z1401,Z1401⟩,⟨(R u45 Z2393 45),Z7590,(R u45 Z2393 45),(R u45 Z2393 45)⟩,Z3373⟩,⟨⟨Z568,(R (R Z5090 u14 14) u78 78),Z568,Z568⟩,⟨(R (R u32 (R Z1630 u31 31) 32) u64 64),(R (R (R Z6938 u40 40) u80 80) u104 104),(R (R u32 (R Z1630 u31 31) 32) u64 64),(R (R u32 (R Z1630 u31 31) 32) u64 64)⟩,⟨(R u49 Z2589 49),(R (R Z7746 u40 40) u104 104),(R u49 Z2589 49),(R u49 Z2589 49)⟩,Z3688⟩,⟨⟨(R u84 Z921 84),Z5208,(R u84 Z921 84),(R u84 Z921 84)⟩,⟨Z1960,(R (R Z7201 u64 64) u80 80),Z1960,Z1960⟩,Z2785,Z4034⟩⟩,⟨⟨⟨(R u68 Z185 68),Z4747,(R u68 Z185 68),(R u68 Z185 68)⟩,⟨(R Z1224 u20 20),Z6272,(R Z1224 u20 20),(R Z1224 u20 20)⟩,⟨Z2279,(R Z7454 u80 80),Z2279,Z2279⟩,(R u60 Z3062 60)⟩,⟨⟨(R u68 Z380 68),Z4970,(R u68 Z380 68),(R u68 Z380 68)⟩,⟨(R u32 Z1425 32),(R Z6568 u64 64),(R u32 Z1425 32),(R u32 Z1425 32)⟩,⟨(R Z2484 u80 80),(R Z7641 u88 88),(R Z2484 u80 80),(R Z2484 u80 80)⟩,Z3469⟩,⟨⟨(R u68 Z605 68),(R (R Z5110 u14 14) u78 78),(R u68 Z605 68),(R u68 Z605 68)⟩,⟨Z1755,(R (R Z6993 u40 40) u104 104),Z1755,Z1755⟩,⟨(R u60 Z2642 60),(R Z7796 u64 64),(R u60 Z2642 60),(R u60 Z2642 60)⟩,Z3763⟩,⟨⟨Z979,(R Z5437 u107 107),Z979,Z979⟩,⟨(R u45 Z2084 45),(R (R Z7295 u80 80) u88 88),(R u45 Z2084 45),(R u45 Z2084 45)⟩,(R Z2836 u103 103),(R (R Z4136 u14 14) u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R (R (R Z4168 u14 14) u78 78) u107 107),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1096,(R Z5627 u103 103),Z1096,Z1096⟩,⟨Z2173,(R (R Z7370 u40 40) u104 104),Z2173,Z2173⟩,(R (R Z2892 u88 88) u104 104)⟩,⟨⟨Z276,Z4782,Z276,Z276⟩,⟨Z1337,Z6384,Z1337,Z1337⟩,⟨(R u109 Z2318 109),(R (R Z7485 u64 64) u80 80),(R u109 Z2318 109),(R u109 Z2318 109)⟩,Z3199⟩,⟨⟨(R Z506 u78 78),(R Z5021 u103 103),(R Z506 u78 78),(R Z506 u78 78)⟩,⟨(R u93 Z1491 93),(R (R Z6614 u40 40) u104 104),(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u113 Z2521 113),(R Z7671 u88 88),(R u113 Z2521 113),(R u113 Z2521 113)⟩,Z3555⟩,⟨⟨(R Z774 u80 80),(R (R Z5148 u14 14) u78 78),(R Z774 u80 80),(R Z774 u80 80)⟩,⟨Z1821,(R Z7078 u80 80),Z1821,Z1821⟩,⟨Z2731,(R (R (R Z7817 u40 40) u64 64) u104 104),Z2731,Z2731⟩,Z3858⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4314,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R Z1145 u88 88),(R Z5853 u107 107),(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨Z2203,(R (R Z7422 u64 64) u80 80),Z2203,Z2203⟩,Z2982⟩,⟨⟨Z309,Z4887,Z309,Z309⟩,⟨Z1370,(R (R (R Z6462 u40 40) u88 88) u104 104),Z1370,Z1370⟩,⟨(R u45 Z2337 45),(R (R Z7542 u40 40) u104 104),(R u45 Z2337 45),(R u45 Z2337 45)⟩,(R (R Z3314 u96 96) u127 127)⟩,⟨⟨Z544,(R (R Z5060 u14 14) u78 78),Z544,Z544⟩,⟨(R u93 Z1531 93),Z6680,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u113 Z2554 113),Z7716,(R u113 Z2554 113),(R u113 Z2554 113)⟩,Z3637⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R (R (R Z5168 u14 14) u78 78) u103 103),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u109 Z1906 109),Z7154,(R u109 Z1906 109),(R u109 Z1906 109)⟩,Z2773,Z3882⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4656,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R Z1196 u88 88),Z6154,(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨(R u60 Z2248 60),(R Z7439 u80 80),(R u60 Z2248 60),(R u60 Z2248 60)⟩,(R u63 Z3018 63)⟩,⟨⟨(R Z348 u103 103),Z4928,(R Z348 u103 103),(R Z348 u103 103)⟩,⟨Z1408,Z6528,Z1408,Z1408⟩,⟨(R u45 Z2397 45),(R (R Z7605 u40 40) u104 104),(R u45 Z2397 45),(R u45 Z2397 45)⟩,Z3395⟩,⟨⟨Z575,(R (R Z5095 u14 14) u78 78),Z575,Z575⟩,⟨(R u49 (R u1 Z1678 1) 49),Z6948,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2603 113),(R (R Z7769 u40 40) u104 104),(R u113 Z2603 113),(R u113 Z2603 113)⟩,Z3719⟩,⟨⟨Z927,Z5230,Z927,Z927⟩,⟨(R Z1971 u104 104),Z7220,(R Z1971 u104 104),(R Z1971 u104 104)⟩,(R u63 Z2796 63),(R (R Z4052 u14 14) u78 78)⟩⟩,⟨⟨⟨Z194,(R (R Z4754 u14 14) u78 78),Z194,Z194⟩,⟨(R u29 Z1261 29),(R Z6310 u80 80),(R u29 Z1261 29),(R u29 Z1261 29)⟩,⟨(R (R Z2291 u107 107) u124 124),(R Z7459 u80 80),(R (R Z2291 u107 107) u124 124),(R (R Z2291 u107 107) u124 124)⟩,(R u60 Z3072 60)⟩,⟨⟨(R u1 Z420 1),Z4974,(R u1 Z420 1),(R u1 Z420 1)⟩,⟨(R u84 Z1441 84),Z6574,(R u84 Z1441 84),(R u84 Z1441 84)⟩,⟨(R u49 Z2495 49),(R (R (R Z7652 u40 40) u88 88) u104 104),(R u49 Z2495 49),(R u49 Z2495 49)⟩,Z3493⟩,⟨⟨(R Z614 u80 80),(R (R Z5117 u14 14) u78 78),(R Z614 u80 80),(R Z614 u80 80)⟩,⟨Z1761,Z7007,Z1761,Z1761⟩,⟨(R u84 Z2661 84),(R (R Z7800 u40 40) u104 104),(R u84 Z2661 84),(R u84 Z2661 84)⟩,Z3793⟩,⟨⟨(R u84 Z1019 84),Z5476,(R u84 Z1019 84),(R u84 Z1019 84)⟩,⟨(R u109 Z2116 109),(R Z7300 u80 80),(R u109 Z2116 109),(R u109 Z2116 109)⟩,Z2840,(R (R Z4144 u14 14) u78 78)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p25732 ok25732)
