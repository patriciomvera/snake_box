import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1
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
private def s39829 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3473693) (lf 8781478922788425629716) (lf 57349)) (node (lf 119307280507029) (lf 15033172035) (lf 119307280507029) (lf 119307280507029)) (node (lf 9076653869361651925158) (lf 8264925063722461151272) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1827037) (lf 10403037198) (lf 1827037) (lf 1827037))) (node (node (lf 22541666230281) (lf 3539277) (lf 129754720993336) (lf 22541666230281)) (node (lf 8412526040113757855906) (lf 7822284257551779889168) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 4094009373) (lf 105564659515436) (lf 4094009373) (lf 4094009373)) (node (lf 1990885) (lf 1062939682415673380) (lf 1990885) (lf 1990885))) (node (node (lf 43433863553039) (lf 3383707) (lf 972886382303821862) (lf 43433863553039)) (node (lf 11745468587) (lf 711654508132024348) (lf 11745468587) (lf 11745468587)) (node (lf 59928820162629) (lf 116560312827956) (lf 59928820162629) (lf 59928820162629)) (node (lf 15906726059) (lf 82472499068936) (lf 15906726059) (lf 15906726059))) (node (node (lf 117108525670547) (lf 95668450983982) (lf 8707800060372300988486) (lf 117108525670547)) (node (lf 11216124835161132302352) (lf 7822176178857304195102) (lf 11216124835161132302352) (lf 11216124835161132302352)) (node (lf 12544308438262509879364) (lf 14362001484) (lf 12544308438262509879364) (lf 12544308438262509879364)) (node (lf 7986913337) (lf 9395798028) (lf 7986913337) (lf 7986913337)))) (node (node (node (lf 1335435) (lf 3309863) (lf 10066886678) (lf 1335435)) (node (lf 221195) (lf 6346382602065745772560) (lf 221195) (lf 221195)) (node (lf 35737953542185) (lf 864783492264230952) (lf 35737953542185) (lf 35737953542185)) (node (lf 6241820701) (lf 747682760227078164) (lf 6241820701) (lf 6241820701))) (node (node (lf 92919001391241) (lf 3424599) (lf 130855172161606) (lf 92919001391241)) (node (lf 127004935774343) (lf 116557896908816) (lf 127004935774343) (lf 127004935774343)) (node (lf 1441187619047702584) (lf 11543642156) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 7047258149) (lf 891813891691561016) (lf 7047258149) (lf 7047258149))) (node (node (lf 783705509597364358) (lf 878296495806578716) (lf 1044936275599589432) (lf 783705509597364358)) (node (lf 130303739125901) (lf 774704902915325980) (lf 130303739125901) (lf 130303739125901)) (node (lf 52232104501263) (lf 963870381587415094) (lf 52232104501263) (lf 52232104501263)) (node (lf 62129856700463) (lf 17180983304) (lf 62129856700463) (lf 62129856700463))) (node (node (lf 7822230220957885309060) (lf 12080144436) (lf 1044953874765250640) (lf 7822230220957885309060)) (node (lf 93089501971846011145191444) (lf 810734799580200990) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 1098999269854716052) (lf 123159664394326) (lf 1098999269854716052) (lf 1098999269854716052)) (node (lf 17248821441) (lf 81373390077966) (lf 17248821441) (lf 17248821441)))) (node (node (node (lf 9463472261) (lf 3522871) (lf 1044917583901917206) (lf 9463472261)) (node (lf 10551816850382935736334) (lf 756683907067609104) (lf 10551816850382935736334) (lf 10551816850382935736334)) (node (lf 106115288703145) (lf 1008898681950814248) (lf 106115288703145) (lf 106115288703145)) (node (lf 15101321375) (lf 936833944711200790) (lf 15101321375) (lf 15101321375))) (node (node (lf 13624500363) (lf 3514795) (lf 129757942218856) (lf 13624500363)) (node (lf 7046766631) (lf 92369177608216) (lf 7046766631) (lf 7046766631)) (node (lf 97926090784102505085681668) (lf 954858784151928878) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 7047274535) (lf 1062958374113345606) (lf 7047274535) (lf 7047274535))) (node (node (lf 114908697059469) (lf 13087522846) (lf 1108004267937939512) (lf 114908697059469)) (node (lf 131404458746023) (lf 7084369465202851627036) (lf 131404458746023) (lf 131404458746023)) (node (lf 53331750395977) (lf 954868679756595264) (lf 53331750395977) (lf 53331750395977)) (node (lf 13577312605488510992464) (lf 1044909887320522760) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 118207768879251) (lf 5100863523) (lf 1071984269159415912) (lf 118207768879251)) (node (lf 1098979476296319140) (lf 86866653708318) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 135804250415303) (lf 9127813128) (lf 135804250415303) (lf 135804250415303)) (node (lf 3227913) (lf 7674593210272011567118) (lf 3227913) (lf 3227913)))) (node (node (node (lf 4764917767) (lf 3260741) (lf 135250937036836) (lf 4764917767)) (node (lf 1400995) (lf 783705505100316688) (lf 1400995) (lf 1400995)) (node (lf 516123) (lf 95669054717996) (lf 516123) (lf 516123)) (node (lf 141302345441489) (lf 1769595) (lf 141302345441489) (lf 141302345441489))) (node (node (lf 95118293049483) (lf 3342703) (lf 1153012775078117412) (lf 95118293049483)) (node (lf 128104447402149) (lf 7896071238244798824472) (lf 128104447402149) (lf 128104447402149)) (node (lf 57729259987013) (lf 819754093462863924) (lf 57729259987013) (lf 57729259987013)) (node (lf 15503777959) (lf 1071986464089030764) (lf 15503777959) (lf 15503777959))) (node (node (lf 7748434236364146507923) (lf 819749693805658147) (lf 1098992666072973380) (lf 7748434236364146507923)) (node (lf 4362461201) (lf 85769423781916) (lf 4362461201) (lf 4362461201)) (node (lf 15034097808) (lf 622664) (lf 15034097808) (lf 15034097808)) (node (lf 16443547829) (lf 9002947931467330224136) (lf 16443547829) (lf 16443547829))) (node (node (lf 7896026205551489900690) (lf 1597516) (lf 1153052362329145452) (lf 7896026205551489900690)) (node (lf 101717107957927) (lf 6420241649148895789096) (lf 101717107957927) (lf 101717107957927)) (node (lf 123709622493337) (lf 698140415009931276) (lf 123709622493337) (lf 123709622493337)) (node (lf 3408145) (lf 972859992816402452) (lf 3408145) (lf 3408145))))) (node (node (node (node (lf 548883) (lf 3440927) (lf 1044916484390289428) (lf 548883)) (node (lf 101715094446217) (lf 917571) (lf 101715094446217) (lf 101715094446217)) (node (lf 9076653868811560468630) (lf 7084360464600666636328) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1827027) (lf 85221681168398) (lf 1827027) (lf 1827027))) (node (node (lf 79790579942186610048679940) (lf 3539279) (lf 13288128580) (lf 79790579942186610048679940)) (node (lf 1368103) (lf 79169938063376) (lf 1368103) (lf 1368103)) (node (lf 4362592287) (lf 954857684640301100) (lf 4362592287) (lf 4362592287)) (node (lf 1990887) (lf 828753601303609382) (lf 1990887) (lf 1990887))) (node (node (lf 43433863667727) (lf 107212048023568) (lf 8560226090190170095654) (lf 43433863667727)) (node (lf 15772016811) (lf 6420223628153316507676) (lf 15772016811) (lf 15772016811)) (node (lf 59928551661581) (lf 864791188845625398) (lf 59928551661581) (lf 59928551661581)) (node (lf 1941613) (lf 90169080578056) (lf 1941613) (lf 1941613))) (node (node (lf 117108525703317) (lf 95665028186147) (lf 1153035867104346182) (lf 117108525703317)) (node (lf 12282405043) (lf 6420241643651337650206) (lf 12282405043) (lf 12282405043)) (node (lf 12544308438262509764628) (lf 116555749425230) (lf 12544308438262509764628) (lf 12544308438262509764628)) (node (lf 206716105818168) (lf 127552744914956) (lf 206716105818168) (lf 206716105818168)))) (node (node (node (lf 7158066364012550996100) (lf 3244337) (lf 127553416003606) (lf 7158066364012550996100)) (node (lf 1269899) (lf 7822122127965194256400) (lf 1269899) (lf 1269899)) (node (lf 3825639465) (lf 864783494948585512) (lf 3825639465) (lf 3825639465)) (node (lf 15101304989) (lf 936833944576983060) (lf 15101304989) (lf 15101304989))) (node (node (lf 756688309476966532) (lf 3359067) (lf 14497218640) (lf 756688309476966532)) (node (lf 6715398561535624495238) (lf 9664593936) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 140750441922744) (lf 819750794927980590) (lf 140750441922744) (lf 140750441922744)) (node (lf 7852564517) (lf 108862053597252) (lf 7852564517) (lf 7852564517))) (node (node (lf 1187857) (lf 107212853313564) (lf 972886383511781432) (lf 1187857)) (node (lf 129753983303820) (lf 7084333436405832597532) (lf 129753983303820) (lf 129753983303820)) (node (lf 100949364644900102929465358) (lf 116560447045686) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 131407344877742) (lf 7674593206973476683784) (lf 131407344877742) (lf 131407344877742))) (node (node (lf 30238650343447) (lf 963870381587324982) (lf 1108004269548552272) (lf 30238650343447)) (node (lf 93091568025198314593222676) (lf 8264961087021922041886) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 65426781003799) (lf 85221547401228) (lf 65426781003799) (lf 65426781003799)) (node (lf 3195139) (lf 91268994875406) (lf 3195139) (lf 3195139)))) (node (node (node (lf 11074117765) (lf 3473723) (lf 8560226081394077073430) (lf 11074117765)) (node (lf 86441664369572064459407374) (lf 756683909751963664) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 7084382990303170461848) (lf 116559507521576) (lf 7084382990303170461848) (lf 7084382990303170461848)) (node (lf 1585320401457348688) (lf 11007123492) (lf 1585320401457348688) (lf 1585320401457348688))) (node (node (lf 24740957888523) (lf 3178857) (lf 130857722298476) (lf 24740957888523)) (node (lf 3825541157) (lf 94568200896536) (lf 3825541157) (lf 3825541157)) (node (lf 1630279) (lf 95665028448302) (lf 1630279) (lf 1630279)) (node (lf 7986798663) (lf 118761215713360) (lf 7986798663) (lf 7986798663))) (node (node (lf 936828446616682632) (lf 783718705078321192) (lf 936857579513495620) (lf 936828446616682632)) (node (lf 1071961176664260774) (lf 100066027552796) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 53331750395921) (lf 7896161332227578953792) (lf 53331750395921) (lf 53331750395921)) (node (lf 16443662515) (lf 140746615717896) (lf 16443662515) (lf 16443662515))) (node (node (lf 100615582834823) (lf 13086867528) (lf 1099009165458571374) (lf 100615582834823)) (node (lf 1499191) (lf 954849988058923038) (lf 1499191) (lf 1499191)) (node (lf 118211661586583) (lf 85221278515208) (lf 118211661586583) (lf 118211661586583)) (node (lf 3391755) (lf 1071934784022282254) (lf 3391755) (lf 3391755)))) (node (node (node (lf 11208302727) (lf 3211591) (lf 108862791794726) (lf 11208302727)) (node (lf 88255274414894044227608610) (lf 783705507516235792) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 1564851) (lf 7896017206044386557996) (lf 1564851) (lf 1564851)) (node (lf 1153045214564942032) (lf 15973179502) (lf 1153045214564942032) (lf 1153045214564942032))) (node (node (lf 95118293049477) (lf 3252619) (lf 1044925280483311652) (lf 95118293049477)) (node (lf 101716168319113) (lf 963853888912949272) (lf 101716168319113) (lf 101716168319113)) (node (lf 57729259986953) (lf 100067638165556) (lf 57729259986953) (lf 57729259986953)) (node (lf 7584161833) (lf 140753998405750) (lf 7584161833) (lf 7584161833))) (node (node (lf 46731190509587) (lf 94563100622883) (lf 129756868476996) (lf 46731190509587)) (node (lf 3020234769) (lf 8265096193911231774748) (lf 3020234769) (lf 3020234769)) (node (lf 5839167571) (lf 14362001480) (lf 5839167571) (lf 5839167571)) (node (lf 7986798679) (lf 1062968268442927112) (lf 7986798679) (lf 7986798679))) (node (node (lf 1253401) (lf 13087146062) (lf 1253401) (lf 1253401)) (node (lf 105015777091735) (lf 774711500119310376) (lf 105015777091735) (lf 105015777091735)) (node (lf 123159866687640) (lf 828747552983023628) (lf 123159866687640) (lf 123159866687640)) (node (lf 3162391) (lf 108861583835156) (lf 3162391) (lf 3162391))))) (node (node (node (node (lf 1204357) (lf 3195173) (lf 8560226080294565445652) (lf 1204357)) (node (lf 828746454143238280) (lf 6420151563962208682000) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 31339772813337) (lf 7822230227550390878248) (lf 31339772813337) (lf 31339772813337)) (node (lf 1728667) (lf 1044920335231418382) (lf 1728667) (lf 1728667))) (node (node (lf 79791760605869320014209030) (lf 3375445) (lf 15838576708) (lf 79791760605869320014209030)) (node (lf 88859811084653856798556166) (lf 79170072313872) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 12953575607) (lf 94565516820524) (lf 12953575607) (lf 12953575607)) (node (lf 1925315) (lf 118758397141030) (lf 1925315) (lf 1925315))) (node (node (lf 96216999387275) (lf 13087408144) (lf 1153035864956862502) (lf 96216999387275)) (node (lf 24741897609229) (lf 756690504405811228) (lf 24741897609229) (lf 24741897609229)) (node (lf 100344827939109294114947084) (lf 864791191529979958) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 13429734148749317144620) (lf 108860778528776) (lf 13429734148749317144620) (lf 13429734148749317144620))) (node (node (lf 99516339626117) (lf 11677491246) (lf 1108004268877463622) (lf 99516339626117)) (node (lf 16308953267) (lf 94568603549726) (lf 16308953267) (lf 16308953267)) (node (lf 134705007239381) (lf 123152819290190) (lf 134705007239381) (lf 134705007239381)) (node (lf 1007723) (lf 6789140486433576091660) (lf 1007723) (lf 1007723)))) (node (node (node (lf 2483101701) (lf 3391797) (lf 6789140491931134230550) (lf 2483101701)) (node (lf 10478164998020038606860) (lf 6715326490739862650896) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 4362543129) (lf 954855485617012776) (lf 4362543129) (lf 4362543129)) (node (lf 1826911) (lf 10403102742) (lf 1826911) (lf 1826911))) (node (node (lf 1006739467) (lf 3490139) (lf 135253889826896) (lf 1006739467)) (node (lf 8486322024707295297670) (lf 85772107743256) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 581699) (lf 864786791067549742) (lf 581699) (lf 581699)) (node (lf 15638241445) (lf 129752774836292) (lf 15638241445) (lf 15638241445))) (node (node (lf 44531361898505) (lf 10469531676) (lf 8560226100085774745656) (lf 44531361898505)) (node (lf 3154436111) (lf 8264925057125391384604) (lf 3154436111) (lf 3154436111)) (node (lf 62127843434573) (lf 12214730806) (lf 62127843434573) (lf 62127843434573)) (node (lf 62129856946281) (lf 7305739390291907379208) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 47830836371475) (lf 107215269199936) (lf 9003056057440805912656) (lf 47830836371475)) (node (lf 99517816152213) (lf 864777994974527518) (lf 99517816152213) (lf 99517816152213)) (node (lf 12617996332616565440534) (lf 108862054031430) (lf 12617996332616565440534) (lf 12617996332616565440534)) (node (lf 3326211) (lf 114358739402766) (lf 3326211) (lf 3326211)))) (node (node (node (lf 1006706695) (lf 3408193) (lf 1153052356557783062) (lf 1006706695)) (node (lf 999903581552459926) (lf 7084324422609508073488) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 864792845495894168) (lf 123156577386536) (lf 864792845495894168) (lf 864792845495894168)) (node (lf 193520556818512) (lf 12349038648) (lf 193520556818512) (lf 193520556818512))) (node (node (lf 42334217707533) (lf 3178861) (lf 17181818990) (lf 42334217707533)) (node (lf 57728185999397) (lf 6715425574329711493144) (lf 57728185999397) (lf 57728185999397)) (node (lf 98531217821732469624815622) (lf 116559910174766) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 16577798375) (lf 1098992668690514000) (lf 16577798375) (lf 16577798375))) (node (node (lf 1204243) (lf 92369916067880) (lf 1071965570347876420) (lf 1204243)) (node (lf 8781505959233624260750) (lf 864776897878818844) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 62127843385361) (lf 963875880890449984) (lf 62127843385361) (lf 62127843385361)) (node (lf 1108019665060905138) (lf 8707754990291166740488) (lf 1108019665060905138) (lf 1108019665060905138))) (node (node (lf 118208171532435) (lf 1597512) (lf 140753864687732) (lf 118208171532435)) (node (lf 30239992635415) (lf 10603839518) (lf 30239992635415) (lf 30239992635415)) (node (lf 8191327264458147414166) (lf 1044920334828765192) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 3195149) (lf 8707800029585975410702) (lf 3195149) (lf 3195149)))) (node (node (node (lf 13355835527) (lf 3375433) (lf 130853024677926) (lf 13355835527)) (node (lf 99517413531813) (lf 7822230214356251344912) (lf 99517413531813) (lf 99517413531813)) (node (lf 1466523) (lf 819749695282135084) (lf 1466523) (lf 1466523)) (node (lf 876645) (lf 16509788278) (lf 876645) (lf 876645))) (node (node (lf 774704907479523466) (lf 3408249) (lf 8560181053094384680996) (lf 774704907479523466)) (node (lf 828755251310133384) (lf 963853888912998424) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 57729796874249) (lf 98961147363380) (lf 57729796874249) (lf 57729796874249)) (node (lf 128108541542568) (lf 6124958618387998687240) (lf 128108541542568) (lf 128108541542568))) (node (node (lf 46732801155093) (lf 94568939651116) (lf 1062977062656868420) (lf 46732801155093)) (node (lf 7583670289) (lf 117658213859356) (lf 7583670289) (lf 7583670289)) (node (lf 16309215443) (lf 116553870327884) (lf 16309215443) (lf 16309215443)) (node (lf 135805189939383) (lf 9076842994153359736840) (lf 135805189939383) (lf 135805189939383))) (node (node (lf 31337759285257) (lf 963886874261880899) (lf 31337759285257) (lf 31337759285257)) (node (lf 135802102669463) (lf 774711502401011752) (lf 135802102669463) (lf 135802102669463)) (node (lf 761931) (lf 118757658820620) (lf 761931) (lf 761931)) (node (lf 3326231) (lf 135249863294996) (lf 3326231) (lf 3326231))))) (node (node (node (node (lf 1204359) (lf 3162407) (lf 9076870022348193775636) (lf 1204359)) (node (lf 972878684850651272) (lf 684626313432203280) (lf 972878684850651272) (lf 972878684850651272)) (node (lf 4362543159) (lf 819747495990444072) (lf 4362543159) (lf 4362543159)) (node (lf 6510321749) (lf 140747018821646) (lf 6510321749) (lf 6510321749))) (node (node (lf 92919001325703) (lf 3490133) (lf 114362497499206) (lf 92919001325703)) (node (lf 96218610196615) (lf 9664299024) (lf 96218610196615) (lf 96218610196615)) (node (lf 12819292319) (lf 963864885774172204) (lf 12819292319) (lf 12819292319)) (node (lf 8929278100447367282850) (lf 1098969578946330662) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 96217938911371) (lf 10939990040) (lf 1153052357631524902) (lf 96217938911371)) (node (lf 7315234829) (lf 92369446043676) (lf 7315234829) (lf 7315234829)) (node (lf 61028331806735) (lf 963870381587398710) (lf 61028331806735) (lf 61028331806735)) (node (lf 130307833233580) (lf 129751499767816) (lf 130307833233580) (lf 130307833233580))) (node (node (lf 7822122132367603810436) (lf 107214463926324) (lf 9076843028238220197958) (lf 7822122132367603810436)) (node (lf 31339638464533) (lf 8264925058224903012382) (lf 31339638464533) (lf 31339638464533)) (node (lf 990910679573217428) (lf 1008922872280514644) (lf 990910679573217428) (lf 990910679573217428)) (node (lf 17181868268) (lf 1062926485121695756) (lf 17181868268) (lf 17181868268)))) (node (node (node (lf 4630618117) (lf 3359031) (lf 9076626829067826954262) (lf 4630618117)) (node (lf 120956816408724) (lf 86871082516496) (lf 120956816408724) (lf 120956816408724)) (node (lf 101717107974297) (lf 11274879016) (lf 101717107974297) (lf 101717107974297)) (node (lf 6376054863) (lf 828747553654112278) (lf 6376054863) (lf 6376054863))) (node (node (lf 11476770955) (lf 3408225) (lf 15973679214) (lf 11476770955)) (node (lf 22542605918217) (lf 6715371531134182948888) (lf 22542605918217) (lf 22542605918217)) (node (lf 1663171) (lf 105564793733166) (lf 1663171) (lf 1663171)) (node (lf 1892455) (lf 17180876868) (lf 1892455) (lf 1892455))) (node (node (lf 5435957261) (lf 819744752982736926) (lf 1044953873154637880) (lf 5435957261)) (node (lf 61026049777679) (lf 810733699934355484) (lf 61026049777679) (lf 61026049777679)) (node (lf 44535523123217) (lf 954868679756578880) (lf 44535523123217) (lf 44535523123217)) (node (lf 7584211025) (lf 1153022668803866632) (lf 7584211025) (lf 7584211025))) (node (node (lf 47832447049751) (lf 105564055928896) (lf 9003074071839315427408) (lf 47832447049751)) (node (lf 134702591025317) (lf 864777997390446622) (lf 134702591025317) (lf 134702591025317)) (node (lf 119311441748167) (lf 698134917183275016) (lf 119311441748167) (lf 119311441748167)) (node (lf 3547567) (lf 135249460641806) (lf 3547567) (lf 3547567)))) (node (node (node (lf 1543626759) (lf 3547567) (lf 114360215797796) (lf 1543626759)) (node (lf 319523) (lf 774698308261478416) (lf 319523) (lf 319523)) (node (lf 499739) (lf 783720898397323308) (lf 499739) (lf 499739)) (node (lf 141302345490641) (lf 13288562758) (lf 141302345490641) (lf 141302345490641))) (node (node (lf 81000834017446539126980612) (lf 3342701) (lf 6789149506826970382372) (lf 81000834017446539126980612)) (node (lf 7046766601) (lf 819738699897421848) (lf 7046766601) (lf 7046766601)) (node (lf 126457193447558) (lf 123156980039726) (lf 126457193447558) (lf 126457193447558)) (node (lf 16040911047) (lf 130856380489838) (lf 16040911047) (lf 16040911047))) (node (node (lf 14161191059) (lf 11275624488) (lf 118761215098948) (lf 14161191059)) (node (lf 7583686701) (lf 85767142080540) (lf 7583686701) (lf 7583686701)) (node (lf 101553901350691461164236816) (lf 12885819456) (lf 101553901350691461164236816) (lf 101553901350691461164236816)) (node (lf 7852433461) (lf 972891877848776712) (lf 7852433461) (lf 7852433461))) (node (node (lf 118209782210711) (lf 10939662412) (lf 9076870068527682142312) (lf 118209782210711)) (node (lf 93694038668630720082395158) (lf 963857189192777758) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 9076798001593970114710) (lf 1107970729612066824) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 3211535) (lf 1071975468100337678) (lf 3211535) (lf 3211535)))) (node (node (node (lf 7305658333200028598407) (lf 3375437) (lf 108863999754296) (lf 7305658333200028598407)) (node (lf 99517413499013) (lf 819734302119346192) (lf 99517413499013) (lf 99517413499013)) (node (lf 4362575917) (lf 864785691555921964) (lf 4362575917) (lf 4362575917)) (node (lf 942147) (lf 828752501791981604) (lf 942147) (lf 942147))) (node (node (lf 25839664226315) (lf 3539321) (lf 8560118003799113007142) (lf 25839664226315)) (node (lf 1044936279962468488) (lf 117657945423896) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 5302231115) (lf 98963563315252) (lf 5302231115) (lf 5302231115)) (node (lf 15638233256) (lf 7305577260705321746440) (lf 15638233256) (lf 15638233256))) (node (node (lf 86321931657363) (lf 11543273516) (lf 1108016358136594500) (lf 86321931657363)) (node (lf 7583834129) (lf 6346436652957855711262) (lf 7583834129) (lf 7583834129)) (node (lf 1744981) (lf 1008922871206674508) (lf 1744981) (lf 1744981)) (node (lf 1112522164304265398) (lf 78074720927756) (lf 1112522164304265398) (lf 1112522164304265398))) (node (node (lf 1261038683667218440) (lf 14227767363) (lf 1261038683667218440) (lf 1261038683667218440)) (node (lf 135802505322663) (lf 783718699239850024) (lf 135802505322663) (lf 135802505322663)) (node (lf 680011) (lf 1098963530625744908) (lf 680011) (lf 680011)) (node (lf 3490073) (lf 7305739396888977145876) (lf 3490073) (lf 3490073)))))) (node (node (node (node (node (lf 90117) (lf 3522845) (lf 891794094777991188) (lf 90117)) (node (lf 101715094462601) (lf 15033983072) (lf 101715094462601) (lf 101715094462601)) (node (lf 9076653869361651925142) (lf 783718701655769128) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1810643) (lf 738675560569667598) (lf 1810643) (lf 1810643))) (node (node (lf 40133852274697) (lf 3359055) (lf 134152767569976) (lf 40133852274697)) (node (lf 8412490009117514285188) (lf 8265006115321614434320) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 1564735) (lf 94563100852268) (lf 1564735) (lf 1564735)) (node (lf 1876163) (lf 1071946881670430756) (lf 1876163) (lf 1876163))) (node (node (lf 25840603750411) (lf 878296495001272336) (lf 8560181054193896308774) (lf 25840603750411)) (node (lf 11611234443) (lf 7822131141761518780444) (lf 11611234443) (lf 11611234443)) (node (lf 44535388872717) (lf 117659824472116) (lf 44535388872717) (lf 44535388872717)) (node (lf 16040943819) (lf 6124994647185017716744) (lf 16040943819) (lf 16040943819))) (node (node (lf 117110136283283) (lf 107214061273134) (lf 8781587036667273412678) (lf 117110136283283)) (node (lf 1466419) (lf 8264898036627138740254) (lf 1466419) (lf 1466419)) (node (lf 12544200348022960848916) (lf 123152819290188) (lf 12544200348022960848916) (lf 12544200348022960848916)) (node (lf 7986815033) (lf 108861046964236) (lf 7986815033) (lf 7986815033)))) (node (node (node (lf 1597579) (lf 3326247) (lf 108861718052886) (lf 1597579)) (node (lf 1286299) (lf 6641530507245635469328) (lf 1286299) (lf 1286299)) (node (lf 35737953542169) (lf 864783492532666408) (lf 35737953542169) (lf 35737953542169)) (node (lf 6241755165) (lf 828747553519894548) (lf 6241755165) (lf 6241755165))) (node (node (lf 6198790635083801870468) (lf 3473751) (lf 134153707094086) (lf 6198790635083801870468)) (node (lf 100617059360903) (lf 117657408552976) (lf 100617059360903) (lf 100617059360903)) (node (lf 141300197744825) (lf 7084360467899201519662) (lf 141300197744825) (lf 141300197744825)) (node (lf 7315693637) (lf 936849887965347896) (lf 7315693637) (lf 7315693637))) (node (node (lf 783713206245908618) (lf 783715955829489692) (lf 1071957873766465592) (lf 783713206245908618)) (node (lf 130303739076749) (lf 7895981168451274506268) (lf 130303739076749) (lf 130303739076749)) (node (lf 61028197523471) (lf 100063074959414) (lf 61028197523471) (lf 61028197523471)) (node (lf 13503521126143666995246) (lf 9002749773083725561864) (lf 13503521126143666995246) (lf 13503521126143666995246))) (node (node (lf 1237015) (lf 13087703092) (lf 1062968273274765392) (lf 1237015)) (node (lf 93091568025198314593337380) (lf 810734801861902366) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 1761367) (lf 14362214486) (lf 1761367) (lf 1761367)) (node (lf 17248813248) (lf 82472901722126) (lf 17248813248) (lf 17248813248)))) (node (node (node (lf 10000343173) (lf 3359035) (lf 7674737329858134196246) (lf 10000343173)) (node (lf 10551960965571011592206) (lf 756683907336044560) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 106115288703129) (lf 92366493564968) (lf 106115288703129) (lf 106115288703129)) (node (lf 14967038111) (lf 1044920335768289302) (lf 14967038111) (lf 14967038111))) (node (node (lf 7453250302387237781643) (lf 3539297) (lf 130857453863016) (lf 7453250302387237781643)) (node (lf 31338833174537) (lf 774702703892070424) (lf 31338833174537) (lf 31338833174537)) (node (lf 97926681079912863791333380) (lf 11677564974) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 7986864231) (lf 1071965573368102982) (lf 7986864231) (lf 7986864231))) (node (node (lf 114908697059465) (lf 774711505823563816) (lf 1153049060304551992) (lf 114908697059465)) (node (lf 131403384938639) (lf 7822239228152575868956) (lf 131403384938639) (lf 131403384938639)) (node (lf 62127843418185) (lf 1008911876090347584) (lf 62127843418185) (lf 62127843418185)) (node (lf 1990771) (lf 1062924286098440200) (lf 1990771) (lf 1990771))) (node (node (lf 87421443301511) (lf 13086851144) (lf 1099005866923688040) (lf 87421443301511)) (node (lf 1098979476296319124) (lf 954849988058906654) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 119311441649815) (lf 738675560167014408) (lf 119311441649815) (lf 119311441649815)) (node (lf 3260681) (lf 972868788506902542) (lf 3260681) (lf 3260681)))) (node (node (node (lf 4765048839) (lf 3293509) (lf 17181212708) (lf 4765048839)) (node (lf 1466531) (lf 783705505234534416) (lf 1466531) (lf 1466531)) (node (lf 1007679) (lf 810742495758942252) (lf 1007679) (lf 1007679)) (node (lf 9445746397716005191888) (lf 15570526312) (lf 9445746397716005191888) (lf 9445746397716005191888))) (node (node (lf 86321394720901) (lf 3441009) (lf 8560118002699601379364) (lf 86321394720901)) (node (lf 101716168335497) (lf 8265006119719660945432) (lf 101716168335497) (lf 101716168335497)) (node (lf 40136939708425) (lf 7822239241346715402292) (lf 40136939708425) (lf 40136939708425)) (node (lf 9076870068535266164902) (lf 1099009161364930670) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 1220629) (lf 864785697394393132) (lf 1107999865461932100) (lf 1220629)) (node (lf 7583834159) (lf 10469605404) (lf 7583834159) (lf 7583834159)) (node (lf 15034097808) (lf 7516831816) (lf 15034097808) (lf 15034097808)) (node (lf 16443416757) (lf 9076734907762302648328) (lf 16443416757) (lf 16443416757))) (node (node (lf 7896026202252887867526) (lf 116553870327875) (lf 1153056760509939822) (lf 7896026202252887867526)) (node (lf 101717107957911) (lf 7084324435803647606824) (lf 101717107957911) (lf 101717107957911)) (node (lf 123159866687700) (lf 10403020812) (lf 123159866687700) (lf 123159866687700)) (node (lf 3457297) (lf 91269397528596) (lf 3457297) (lf 3457297))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3473695) (lf 7674737328758622568468) (lf 77978150488493595035746308)) (node (lf 119307280490633) (lf 1597552) (lf 119307280490633) (lf 119307280490633)) (node (lf 1515577) (lf 810740296735686696) (lf 1515577) (lf 1515577)) (node (lf 1827019) (lf 891797947900542990) (lf 1827019) (lf 1827019))) (node (node (lf 79791760533807327459983364) (lf 3178833) (lf 13959299140) (lf 79791760533807327459983364)) (node (lf 30239724216359) (lf 79170072281104) (lf 30239724216359) (lf 30239724216359)) (node (lf 4228309039) (lf 963864884029259820) (lf 4228309039) (lf 4228309039)) (node (lf 1892547) (lf 91269867536422) (lf 1892547) (lf 1892547))) (node (node (lf 81604190059559036492267526) (lf 107212048302096) (lf 8707800042780114944038) (lf 81604190059559036492267526)) (node (lf 8633859947400709554314) (lf 6641584557038233780252) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 100344827939109294114947140) (lf 864791189114060854) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 62129722712141) (lf 91268592222216) (lf 62129722712141) (lf 62129722712141))) (node (node (lf 99516071190661) (lf 95668451278894) (lf 1044953874094161990) (lf 99516071190661)) (node (lf 12148170899) (lf 774706002426953758) (lf 12148170899) (lf 12148170899)) (node (lf 134704738771155) (lf 14227767374) (lf 134704738771155) (lf 134704738771155)) (node (lf 206716105719864) (lf 129751768203276) (lf 206716105719864) (lf 206716105719864)))) (node (node (node (lf 1089541) (lf 3309873) (lf 129752439291926) (lf 1089541)) (node (lf 1286173) (lf 702640714223419408) (lf 1286173) (lf 1286173)) (node (lf 3825639449) (lf 105564391079976) (lf 3825639449) (lf 3825639449)) (node (lf 1810645) (lf 118757658886164) (lf 1810645) (lf 1810645))) (node (node (lf 756688309946753158) (lf 3391835) (lf 127557308317776) (lf 756688309946753158)) (node (lf 8486322024707362447522) (lf 6346382606463792283672) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 17181450430) (lf 7896026214343152943150) (lf 17181450430) (lf 17181450430)) (node (lf 6778560549) (lf 114359611818052) (lf 6778560549) (lf 6778560549))) (node (node (lf 9346855575561) (lf 89620667285532) (lf 9076689898154307928120) (lf 9346855575561)) (node (lf 1062944631225090188) (lf 783712102170083356) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 1712209) (lf 8265105215404137693238) (lf 1712209) (lf 1712209)) (node (lf 131407344877742) (lf 9002758780282980319240) (lf 131407344877742) (lf 131407344877742))) (node (node (lf 47830836387863) (lf 12215148598) (lf 140751985573968) (lf 47830836387863)) (node (lf 101716973740197) (lf 819742001116659742) (lf 101716973740197) (lf 101716973740197)) (node (lf 52232641372183) (lf 85221681618958) (lf 52232641372183) (lf 52232641372183)) (node (lf 3219847) (lf 101164599672846) (lf 3219847) (lf 3219847)))) (node (node (node (lf 11074183301) (lf 3506491) (lf 1153035863883120662) (lf 11074183301)) (node (lf 105014031999119) (lf 92368640737296) (lf 105014031999119) (lf 105014031999119)) (node (lf 864792845495992488) (lf 963862686750916648) (lf 864792845495992488) (lf 864792845495992488)) (node (lf 1585320401457348688) (lf 11141341222) (lf 1585320401457348688) (lf 1585320401457348688))) (node (node (lf 42333143932939) (lf 3211625) (lf 135255768875116) (lf 42333143932939)) (node (lf 2751766537) (lf 7084333434206809341976) (lf 2751766537) (lf 2751766537)) (node (lf 47834058006599) (lf 11677581358) (lf 47834058006599) (lf 47834058006599)) (node (lf 7986798631) (lf 1044949473161969744) (lf 7986798631) (lf 7986798631))) (node (node (lf 114358941237388) (lf 819747494782369827) (lf 118760543928388) (lf 114358941237388)) (node (lf 1071952929991475342) (lf 864776895462899740) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 62127843418129) (lf 8265096213702441074752) (lf 62127843418129) (lf 62127843418129)) (node (lf 16577880275) (lf 7674737322161552801800) (lf 16577880275) (lf 16577880275))) (node (node (lf 118207768879239) (lf 116561319460936) (lf 1108016364713328750) (lf 118207768879239)) (node (lf 31339772698647) (lf 963857187447881758) (lf 31339772698647) (lf 31339772698647)) (node (lf 135804653068487) (lf 891797947497889800) (lf 135804653068487) (lf 135804653068487)) (node (lf 3457291) (lf 140747018371086) (lf 3457291) (lf 3457291)))) (node (node (node (lf 13355786375) (lf 3227975) (lf 114360350015526) (lf 13355786375)) (node (lf 88255274378863047984037892) (lf 95667175669776) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 1564843) (lf 810742498443296812) (lf 1564843) (lf 1564843)) (node (lf 1153045214564909264) (lf 15972917358) (lf 1153045214564909264) (lf 1153045214564909264))) (node (node (lf 6346382602072256233604) (lf 3309943) (lf 1062939679261229092) (lf 6346382602072256233604)) (node (lf 128105521160357) (lf 10201137176) (lf 128105521160357) (lf 128105521160357)) (node (lf 57729796874309) (lf 864790089333997620) (lf 57729796874309) (lf 57729796874309)) (node (lf 7047028777) (lf 76974940848136) (lf 7047028777) (lf 7047028777))) (node (node (lf 29139004497941) (lf 94568939356204) (lf 130856380121156) (lf 29139004497941)) (node (lf 7583670313) (lf 954848890426392604) (lf 7583670313) (lf 7583670313)) (node (lf 14430150867) (lf 123152819290184) (lf 14430150867) (lf 14430150867)) (node (lf 7986667575) (lf 1071975467697684488) (lf 7986667575) (lf 7986667575))) (node (node (lf 13745439023113) (lf 1335374) (lf 13745439023113) (lf 13745439023113)) (node (lf 135802505339063) (lf 7822194198753371848744) (lf 135802505339063) (lf 135802505339063)) (node (lf 123159866671256) (lf 85221546950668) (lf 123159866671256) (lf 123159866671256)) (node (lf 3211543) (lf 114359142055956) (lf 3211543) (lf 3211543))))) (node (node (node (node (lf 1335429) (lf 3227941) (lf 1153035863748902932) (lf 1335429)) (node (lf 972861642219094152) (lf 6641512492847125954576) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 3825655861) (lf 810740299420041256) (lf 3825655861) (lf 3825655861)) (node (lf 1663131) (lf 1071941932995690510) (lf 1663131) (lf 1663131))) (node (node (lf 79791760605869320014209028) (lf 3391829) (lf 15972810820) (lf 79791760605869320014209028)) (node (lf 88859811120682653817520134) (lf 954842291477512208) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 12953575599) (lf 11543363628) (lf 12953575599) (lf 12953575599)) (node (lf 1925283) (lf 1044926383417786406) (lf 1925283) (lf 1925283))) (node (node (lf 87420906365063) (lf 783715955561054232) (lf 1071975469710950438) (lf 87420906365063)) (node (lf 4094009381) (lf 7822176177757792567324) (lf 4094009381) (lf 4094009381)) (node (lf 100344827939109294114897932) (lf 105565330604086) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 110016382146554406048989228) (lf 114358336749576) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 117108525670533) (lf 13087653934) (lf 140751985492038) (lf 117108525670533)) (node (lf 16308920467) (lf 7084333437505344225310) (lf 16308920467) (lf 16308920467)) (node (lf 121510599237781) (lf 15033172046) (lf 121510599237781) (lf 121510599237781)) (node (lf 17248985325) (lf 738667309266403340) (lf 17248985325) (lf 17248985325)))) (node (node (node (lf 4630585349) (lf 3424565) (lf 6789149499130388987926) (lf 4630585349)) (node (lf 85837127663780156267462668) (lf 711647910793822224) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 3825541145) (lf 963862685005971496) (lf 3825541145) (lf 3825541145)) (node (lf 6510338135) (lf 10067337238) (lf 6510338135) (lf 6510338135))) (node (node (lf 5033271307) (lf 3539291) (lf 17181573200) (lf 5033271307)) (node (lf 1384489) (lf 6641539518842936737816) (lf 1384489) (lf 1384489)) (node (lf 614467) (lf 7822284274044454305838) (lf 614467) (lf 614467)) (node (lf 16443613413) (lf 130852286480452) (lf 16443613413) (lf 16443613413))) (node (node (lf 5435957263) (lf 13087506460) (lf 8707800052675719594040) (lf 5435957263)) (node (lf 7449468967) (lf 783712104586002460) (lf 7449468967) (lf 7449468967)) (node (lf 44535523155985) (lf 105560633049152) (lf 44535523155985) (lf 44535523155985)) (node (lf 7584211053) (lf 7674674271766769500168) (lf 7584211053) (lf 7584211053))) (node (node (lf 47832446984211) (lf 107215269232704) (lf 9076843033735778336848) (lf 47832446984211)) (node (lf 134702322573477) (lf 7822284265248361283614) (lf 134702322573477) (lf 134702322573477)) (node (lf 12618104422856248672278) (lf 114359612170320) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 3350935) (lf 14496677902) (lf 3350935) (lf 3350935)))) (node (node (node (lf 1543577607) (lf 3440961) (lf 91270471270436) (lf 1543577607)) (node (lf 999903581552459918) (lf 774698305577123856) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 864792845361676440) (lf 11275206696) (lf 864792845361676440) (lf 864792845361676440)) (node (lf 193520556802128) (lf 1269828) (lf 193520556802128) (lf 193520556802128))) (node (node (lf 24740957888517) (lf 3195245) (lf 135256305746036) (lf 24740957888517)) (node (lf 57727112224777) (lf 7084360455804573614104) (lf 57727112224777) (lf 57727112224777)) (node (lf 127008023044231) (lf 963865985285799982) (lf 127008023044231) (lf 127008023044231)) (node (lf 15638257863) (lf 1107999867945271376) (lf 15638257863) (lf 15638257863))) (node (node (lf 1543675923) (lf 107213658587176) (lf 1098987168514752580) (lf 1543675923)) (node (lf 3154485289) (lf 105563585773596) (lf 3154485289) (lf 3154485289)) (node (lf 62128917192721) (lf 117660629778496) (lf 62128917192721) (lf 62128917192721)) (node (lf 2007157) (lf 9002902895471056437256) (lf 2007157) (lf 2007157))) (node (node (lf 118209782145171) (lf 13086867532) (lf 140753998905462) (lf 118209782145171)) (node (lf 65424633258023) (lf 8265096195010743402526) (lf 65424633258023) (lf 65424633258023)) (node (lf 9076798002144061571222) (lf 1062934733338279944) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 3244301) (lf 8781587005880947834894) (lf 3244301) (lf 3244301)))) (node (node (node (lf 11208417415) (lf 3408201) (lf 135251071254566) (lf 11208417415)) (node (lf 95119098552453) (lf 98965710602256) (lf 95119098552453) (lf 95119098552453)) (node (lf 1400987) (lf 819749695416352812) (lf 1400987) (lf 1400987)) (node (lf 827427) (lf 2097307) (lf 827427) (lf 827427))) (node (node (lf 774704907278172292) (lf 3424633) (lf 7305739406784581795878) (lf 774704907278172292)) (node (lf 1044936279962468516) (lf 10201186328) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 12101532530700077023300) (lf 98963563282484) (lf 12101532530700077023300) (lf 12101532530700077023300)) (node (lf 128108541542568) (lf 8559928836122088685576) (lf 128108541542568) (lf 128108541542568))) (node (node (lf 29139004465157) (lf 107213927350316) (lf 1099005860212703300) (lf 29139004465157)) (node (lf 4362412049) (lf 1008892085954936860) (lf 4362412049) (lf 4362412049)) (node (lf 14430134419) (lf 123151745400908) (lf 14430134419) (lf 14430134419)) (node (lf 135805928259798) (lf 1153049057083326472) (lf 135805928259798) (lf 135805928259798))) (node (node (lf 10330428896601853558792) (lf 1008922871206674499) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 100617327796375) (lf 94569274638376) (lf 100617327796375) (lf 100617327796375)) (node (lf 778323) (lf 1044920335097200652) (lf 778323) (lf 778323)) (node (lf 3375385) (lf 17181081620) (lf 3375385) (lf 3375385))))) (node (node (node (node (lf 1335431) (lf 3211559) (lf 90170020102166) (lf 1335431)) (node (lf 1269787) (lf 7822104113566684741648) (lf 1269787) (lf 1269787)) (node (lf 31339772715033) (lf 819747496393097256) (lf 31339772715033) (lf 31339772715033)) (node (lf 6510321741) (lf 698140415546802196) (lf 6510321741) (lf 6510321741))) (node (node (lf 84122371432581) (lf 3539285) (lf 14497136710) (lf 84122371432581)) (node (lf 127005338443943) (lf 1008885487811280912) (lf 127005338443943) (lf 127005338443943)) (node (lf 12819226783) (lf 117659287601196) (lf 12819226783) (lf 12819226783)) (node (lf 1876069) (lf 1107976778201088038) (lf 1876069) (lf 1876069))) (node (node (lf 96217938911367) (lf 10201096216) (lf 891813885987291192) (lf 96217938911367)) (node (lf 59926403915789) (lf 6641602571436743295004) (lf 59926403915789) (lf 59926403915789)) (node (lf 61028197556295) (lf 1008906378532192310) (lf 61028197556295) (lf 61028197556295)) (node (lf 1957999) (lf 130851011411976) (lf 1957999) (lf 1957999))) (node (node (lf 7822230220957885309074) (lf 963869282075697204) (lf 1153049061244076102) (lf 7822230220957885309074)) (node (lf 64325255864357) (lf 783713204097630238) (lf 64325255864357) (lf 64325255864357)) (node (lf 9003002018649834406036) (lf 123159530176596) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 17181868252) (lf 1071933684510654476) (lf 17181868252) (lf 17181868252)))) (node (node (node (lf 2483200005) (lf 3408183) (lf 1153022669743390742) (lf 2483200005)) (node (lf 120956816408716) (lf 6346436645261274316816) (lf 120956816408716) (lf 120956816408716)) (node (lf 106115288719529) (lf 1008898681950797864) (lf 106115288719529) (lf 106115288719529)) (node (lf 6376054815) (lf 828744803063103510) (lf 6376054815) (lf 6376054815))) (node (node (lf 13624254603) (lf 3440993) (lf 16376332404) (lf 13624254603)) (node (lf 57727112241189) (lf 7084306412609045069848) (lf 57727112241189) (lf 57727112241189)) (node (lf 1728707) (lf 95662746697774) (lf 1728707) (lf 1728707)) (node (lf 7449944167) (lf 936857584546742342) (lf 7449944167) (lf 7449944167))) (node (node (lf 5435957257) (lf 107212987547678) (lf 1062968271664152632) (lf 5435957257)) (node (lf 96218744414351) (lf 7896017197248293535772) (lf 96218744414351) (lf 96218744414351)) (node (lf 62128917192783) (lf 1008911876090331200) (lf 62128917192783) (lf 62128917192783)) (node (lf 7584194665) (lf 891787497708224520) (lf 7584194665) (lf 7584194665))) (node (node (lf 84023517546404981246148614) (lf 12886237248) (lf 9076870055333542608976) (lf 84023517546404981246148614)) (node (lf 134702591025301) (lf 105563719991326) (lf 134702591025301) (lf 134702591025301)) (node (lf 119311441748119) (lf 698136016694919176) (lf 119311441748119) (lf 119311441748119)) (node (lf 3383707) (lf 17181032462) (lf 3383707) (lf 3383707)))) (node (node (node (lf 2617368583) (lf 3178821) (lf 14496858148) (lf 2617368583)) (node (lf 417827) (lf 94567664025616) (lf 417827) (lf 417827)) (node (lf 1007677) (lf 7822203208151649861676) (lf 1007677) (lf 1007677)) (node (lf 123709890961617) (lf 13959913552) (lf 123709890961617) (lf 123709890961617))) (node (node (lf 81000834017453136398098436) (lf 3162479) (lf 8560036937906308562980) (lf 81000834017453136398098436)) (node (lf 57728185999369) (lf 8264961083723387158552) (lf 57728185999369) (lf 57728185999369)) (node (lf 1035945575395639430) (lf 11677859886) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 16040911015) (lf 1062977065811017832) (lf 16040911015) (lf 16040911015))) (node (node (lf 12013723795) (lf 13087604776) (lf 1044949469739221060) (lf 12013723795)) (node (lf 4362461225) (lf 954848888547278876) (lf 4362461225) (lf 4362461225)) (node (lf 1835217) (lf 5235114056) (lf 1835217) (lf 1835217)) (node (lf 16443662549) (lf 8560226073697495678984) (lf 16443662549) (lf 16443662549))) (node (node (lf 118209782145159) (lf 13087146060) (lf 1153052362060709992) (lf 118209782145159)) (node (lf 93696104730989123407855638) (lf 117658348077086) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 123709622509781) (lf 140747891343368) (lf 123709622509781) (lf 123709622509781)) (node (lf 3244303) (lf 1153049057485979662) (lf 3244303) (lf 3244303)))) (node (node (node (lf 1122313) (lf 3391821) (lf 114361557975096) (lf 1122313)) (node (lf 125906229502117) (lf 100065222246416) (lf 125906229502117) (lf 125906229502117)) (node (lf 4362575901) (lf 7896071249239915102252) (lf 4362575901) (lf 4362575901)) (node (lf 106994141370981130044981282) (lf 90170355908644) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 43431850270731) (lf 3187075) (lf 936839987327434790) (lf 43431850270731)) (node (lf 1044936279962452104) (lf 123155503644696) (lf 1044936279962452104) (lf 1044936279962452104)) (node (lf 5302214667) (lf 12080218164) (lf 5302214667) (lf 5302214667)) (node (lf 7449976939) (lf 7674512142180183867400) (lf 7449976939) (lf 7449976939))) (node (node (lf 99516071190675) (lf 819750800632234030) (lf 140753461166148) (lf 99516071190675)) (node (lf 11215908652483279650832) (lf 6420223629252828135454) (lf 11215908652483279650832) (lf 11215908652483279650832)) (node (lf 64327135158341) (lf 14227767372) (lf 64327135158341) (lf 64327135158341)) (node (lf 135805122822326) (lf 82472767504396) (lf 135805122822326) (lf 135805122822326))) (node (node (lf 1261038683667202056) (lf 14228676692) (lf 1261038683667202056) (lf 1261038683667202056)) (node (lf 135802505322647) (lf 783718699374067752) (lf 135802505322647) (lf 135802505322647)) (node (lf 1007699) (lf 1107970729880502284) (lf 1007699) (lf 1007699)) (node (lf 3375389) (lf 7674674278363839266836) (lf 3375389) (lf 3375389)))))) (node (node (node (node (node (lf 90119) (lf 3359007) (lf 936830091722784788) (lf 90119)) (node (lf 119307280507017) (lf 917539) (lf 119307280507017) (lf 119307280507017)) (node (lf 9076626847213796245654) (lf 95668786282536) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 1810635) (lf 747682759824424974) (lf 1810635) (lf 1810635))) (node (node (lf 40134926016521) (lf 3408207) (lf 135252279214136) (lf 40134926016521)) (node (lf 8412526037914533249156) (lf 864770300809052176) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 4362592311) (lf 11543314476) (lf 4362592311) (lf 4362592311)) (node (lf 1876131) (lf 1098968479434702884) (lf 1876131) (lf 1876131))) (node (node (lf 43432789794827) (lf 79169937760272) (lf 9076689888258703278118) (lf 43432789794827)) (node (lf 15772000427) (lf 8264852999531353325596) (lf 15772000427) (lf 15772000427)) (node (lf 59928820162573) (lf 123157382692916) (lf 59928820162573) (lf 59928820162573)) (node (lf 15772246187) (lf 7305586267904576503816) (lf 15772246187) (lf 15772246187))) (node (node (lf 86321931657349) (lf 95668451000366) (lf 9002947965552190685254) (lf 86321931657349)) (node (lf 3691421747) (lf 756691606333358110) (lf 3691421747) (lf 3691421747)) (node (lf 12544308438262509879316) (lf 15033172044) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 7852597305) (lf 114358605185036) (lf 7852597305) (lf 7852597305)))) (node (node (node (lf 1335443) (lf 3178801) (lf 114359276273686) (lf 1335443)) (node (lf 1302683) (lf 702640711539064848) (lf 1302683) (lf 1302683)) (node (lf 4362543157) (lf 7822284270745919422504) (lf 4362543157) (lf 4362543157)) (node (lf 15101305045) (lf 85222083821588) (lf 15101305045) (lf 15101305045))) (node (node (lf 684626317392527492) (lf 3490135) (lf 135253218738246) (lf 684626317392527492)) (node (lf 127005875364007) (lf 1008885488885170192) (lf 127005875364007) (lf 127005875364007)) (node (lf 12953567416) (lf 810743597954924590) (lf 12953567416) (lf 12953567416)) (node (lf 7315693605) (lf 1044936279022436408) (lf 7315693605) (lf 7315693605))) (node (node (lf 783713206245908614) (lf 878297595318222876) (lf 140749836943416) (lf 783713206245908614)) (node (lf 95119165653132) (lf 94568469331996) (lf 95119165653132) (lf 95119165653132)) (node (lf 100949364644900102929465414) (lf 12214452278) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 110620845065368920025317422) (lf 1153011673687425032) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 17044108140563) (lf 864791188308672547) (lf 1071975472529522768) (lf 17044108140563)) (node (lf 93091568025198314593337364) (lf 98966650126366) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 65426781003847) (lf 15033303136) (lf 65426781003847) (lf 65426781003847)) (node (lf 3162371) (lf 972859992413749262) (lf 3162371) (lf 3162371)))) (node (node (node (lf 11074084997) (lf 3391803) (lf 8560181045397803286550) (lf 11074084997)) (node (lf 10551960982613777399830) (lf 756683907470262288) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 101716973658265) (lf 11274928168) (lf 101716973658265) (lf 101716973658265)) (node (lf 123160269340830) (lf 1071941933532561430) (lf 123160269340830) (lf 123160269340830))) (node (node (lf 1155085) (lf 3162467) (lf 135255500439656) (lf 1155085)) (node (lf 57728185999399) (lf 774702704026288152) (lf 57728185999399) (lf 57728185999399)) (node (lf 97926681115941660810297348) (lf 963865983540903982) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 7449927751) (lf 1098987171132375110) (lf 7449927751) (lf 7449927751))) (node (node (lf 114908697043081) (lf 878296496611885096) (lf 8781713129760258621496) (lf 114908697043081)) (node (lf 131404458745999) (lf 7896026204447548293148) (lf 131404458745999) (lf 131404458745999)) (node (lf 44535388905489) (lf 105560633098304) (lf 44535388905489) (lf 44535388905489)) (node (lf 16577896691) (lf 1098953083654275080) (lf 16577896691) (lf 16577896691))) (node (node (lf 100615985504407) (lf 10939383880) (lf 1108013066178445416) (lf 100615985504407)) (node (lf 1098977826827436180) (lf 86868935409694) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 135804250415255) (lf 747682759421771784) (lf 135804250415255) (lf 135804250415255)) (node (lf 3293449) (lf 8560036925811680657422) (lf 3293449) (lf 3293449)))) (node (node (node (lf 9597689991) (lf 3342661) (lf 101166210285606) (lf 9597689991)) (node (lf 1351717) (lf 7822203192758487072784) (lf 1351717) (lf 1351717)) (node (lf 1007667) (lf 810742496027377708) (lf 1007667) (lf 1007667)) (node (lf 1013431976714764496) (lf 15570264168) (lf 1013431976714764496) (lf 1013431976714764496))) (node (node (lf 95117487743109) (lf 3457393) (lf 8707691955289546227748) (lf 95117487743109)) (node (lf 128105521160359) (lf 105563317338136) (lf 128105521160359) (lf 128105521160359)) (node (lf 57729796874311) (lf 7896026217641687826484) (lf 57729796874311) (lf 57729796874311)) (node (lf 1908841) (lf 1108016360619688046) (lf 1908841) (lf 1908841))) (node (node (lf 29138736029715) (lf 94568939323436) (lf 140751447654468) (lf 29138736029715)) (node (lf 7583686673) (lf 85769423798300) (lf 7583686673) (lf 7583686673)) (node (lf 15034097808) (lf 639048) (lf 15034097808) (lf 15034097808)) (node (lf 1103514964915290292) (lf 1153035862943596552) (lf 1103514964915290292) (lf 1103514964915290292))) (node (node (lf 7896026205551489900678) (lf 117653516173379) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 135802102669491) (lf 774711499716657192) (lf 135802102669491) (lf 135802102669491)) (node (lf 1008925627905638552) (lf 738675560435449868) (lf 1008925627905638552) (lf 1008925627905638552)) (node (lf 3178773) (lf 101165002326036) (lf 3178773) (lf 3178773))))) (node (node (node (node (lf 1106053) (lf 3522847) (lf 972886381095862292) (lf 1106053)) (node (lf 119309428007061) (lf 5756068777307456864272) (lf 119309428007061) (lf 119309428007061)) (node (lf 35737953558581) (lf 810740297004122152) (lf 35737953558581) (lf 35737953558581)) (node (lf 1826971) (lf 936833944174329870) (lf 1826971) (lf 1826971))) (node (node (lf 79791760605864921497911300) (lf 3211601) (lf 1769540) (lf 79791760605864921497911300)) (node (lf 88858040197222780681601030) (lf 79172353982480) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 4228309023) (lf 94565516804140) (lf 4228309023) (lf 4228309023)) (node (lf 1892515) (lf 891803996086911014) (lf 1892515) (lf 1892515))) (node (node (lf 81605370723237347941498886) (lf 10939924496) (lf 8781587019075087368230) (lf 81605370723237347941498886)) (node (lf 1417261) (lf 7084306414808068325404) (lf 1417261) (lf 1417261)) (node (lf 100344237589254090412032012) (lf 7822284278442500816950) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 62129722662989) (lf 101164197019656) (lf 62129722662989) (lf 62129722662989))) (node (node (lf 117108257235077) (lf 95665028358190) (lf 1062968272603676742) (lf 117108257235077)) (node (lf 16308936883) (lf 774706002561171486) (lf 16308936883) (lf 16308936883)) (node (lf 119311307530389) (lf 117655261069390) (lf 119311307530389) (lf 119311307530389)) (node (lf 206715971502136) (lf 135249326424076) (lf 206715971502136) (lf 206715971502136)))) (node (node (node (lf 872488965) (lf 3326257) (lf 135249997512726) (lf 872488965)) (node (lf 10478164980977407000588) (lf 85771570872336) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 35737953443865) (lf 92364077596712) (lf 35737953443865) (lf 35737953443865)) (node (lf 14832803997) (lf 1044920335634071572) (lf 14832803997) (lf 14832803997))) (node (node (lf 756688309946753156) (lf 3440987) (lf 129756331606096) (lf 756688309946753156)) (node (lf 8486285992611741450374) (lf 702645109854011416) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 17181450424) (lf 8264961095818015064110) (lf 17181450424) (lf 17181450424)) (node (lf 15906709733) (lf 14496784452) (lf 15906709733) (lf 15906709733))) (node (node (lf 1140973581) (lf 89620667564060) (lf 1153030368606601272) (lf 1140973581)) (node (lf 129753983254668) (lf 7822203199355556839452) (lf 129753983254668) (lf 129753983254668)) (node (lf 44535523156041) (lf 117659958689846) (lf 44535523156041) (lf 44535523156041)) (node (lf 16040935598) (lf 1153012773199069192) (lf 16040935598) (lf 16040935598))) (node (node (lf 47832447000599) (lf 12214362166) (lf 8707908152260916215888) (lf 47832447000599)) (node (lf 101716973740181) (lf 100066161770526) (lf 101716973740181) (lf 101716973740181)) (node (lf 65426780905495) (lf 90170356359204) (lf 65426780905495) (lf 65426780905495)) (node (lf 3227907) (lf 9530015758) (lf 3227907) (lf 3227907)))) (node (node (node (lf 738671712145571973) (lf 3350935) (lf 140751985098774) (lf 738671712145571973)) (node (lf 855771350710796430) (lf 6420241635954756255760) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 864792845495992472) (lf 117659019165736) (lf 864792845495992472) (lf 864792845495992472)) (node (lf 193520556818524) (lf 11141079078) (lf 193520556818524) (lf 193520556818524))) (node (node (lf 24740957921293) (lf 3309929) (lf 17181802604) (lf 24740957921293)) (node (lf 7046766629) (lf 783709905562746904) (lf 7046766629) (lf 7046766629)) (node (lf 47833655336967) (lf 8265096203806836424750) (lf 47833655336967) (lf 47833655336967)) (node (lf 6912794663) (lf 1062963871671484496) (lf 6912794663) (lf 6912794663))) (node (node (lf 114358941237384) (lf 819747502097350696) (lf 1044943972181000260) (lf 114358941237384)) (node (lf 1071961176664260750) (lf 7896071240443822080028) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 62128917192777) (lf 954868681635692608) (lf 62128917192777) (lf 62128917192777)) (node (lf 16577880243) (lf 972886380290555912) (lf 16577880243) (lf 16577880243))) (node (node (lf 118209782161559) (lf 13087146056) (lf 140753462034542) (lf 118209782161559)) (node (lf 65424767508519) (lf 1008893184392675358) (lf 65424767508519) (lf 65424767508519)) (node (lf 135804116066455) (lf 936833943771676680) (lf 135804116066455) (lf 135804116066455)) (node (lf 3522827) (lf 7674737325460087685134) (lf 3522827) (lf 3522827)))) (node (node (node (lf 10134610055) (lf 3293511) (lf 14496874534) (lf 10134610055)) (node (lf 88255274414891845003001860) (lf 7084360451406527102992) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 1564827) (lf 98967589650476) (lf 1564827) (lf 1564827)) (node (lf 1153045214430691536) (lf 16509747227) (lf 1153045214430691536) (lf 1153045214430691536))) (node (node (lf 702640716170477700) (lf 3342711) (lf 1071946878650187812) (lf 702640716170477700)) (node (lf 128104447385737) (lf 1008889885857775640) (lf 128104447385737) (lf 128104447385737)) (node (lf 44535120437257) (lf 864790089602433076) (lf 44535120437257) (lf 44535120437257)) (node (lf 108807456308923179341512744) (lf 78074452492296) (lf 108807456308923179341512744) (lf 108807456308923179341512744))) (node (node (lf 46731190542357) (lf 107213927055404) (lf 134154915053636) (lf 46731190542357)) (node (lf 4362444817) (lf 116558702215196) (lf 4362444817) (lf 4362444817)) (node (lf 16309199059) (lf 15033172040) (lf 16309199059) (lf 16309199059)) (node (lf 13798700558169410289718) (lf 140751984984072) (lf 13798700558169410289718) (lf 13798700558169410289718))) (node (node (lf 31337759301653) (lf 639043) (lf 31337759301653) (lf 31337759301653)) (node (lf 101717107859607) (lf 7895981175048344272936) (lf 101717107859607) (lf 101717107859607)) (node (lf 778333) (lf 891797947766325260) (lf 778333) (lf 778333)) (node (lf 3277079) (lf 14496727060) (lf 3277079) (lf 3277079))))) (node (node (node (node (lf 1597573) (lf 3309861) (lf 1044953870738718740) (lf 1597573)) (node (lf 972878684850667668) (lf 6715299469142098378768) (lf 972878684850667668) (lf 972878684850667668)) (node (lf 35737953558569) (lf 98967321215016) (lf 35737953558569) (lf 35737953558569)) (node (lf 999920077649821850) (lf 1071934784895041550) (lf 999920077649821850) (lf 999920077649821850))) (node (node (lf 84122371432583) (lf 3424597) (lf 16509747268) (lf 84122371432583)) (node (lf 88859811120685952352403462) (lf 1008885487811264528) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 12953575583) (lf 954857686519414828) (lf 12953575583) (lf 12953575583)) (node (lf 1990851) (lf 1062940781927301158) (lf 1990851) (lf 1990851))) (node (node (lf 96216999387271) (lf 107212584845336) (lf 1108004266729979942) (lf 96216999387271)) (node (lf 3020201997) (lf 8264898035527627112476) (lf 3020201997) (lf 3020201997)) (node (lf 61028331806791) (lf 12214403126) (lf 61028331806791) (lf 61028331806791)) (node (lf 15906726061) (lf 14496628744) (lf 15906726061) (lf 15906726061))) (node (node (lf 117110136348821) (lf 819754091852234787) (lf 8707908146763358076998) (lf 117110136348821)) (node (lf 8929043885775664726162) (lf 7822203200455068467230) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 134704738771093) (lf 917582) (lf 134704738771093) (lf 134704738771093)) (node (lf 17248919773) (lf 8707691942095406694412) (lf 17248919773) (lf 17248919773)))) (node (node (node (lf 1409392645) (lf 3506485) (lf 7305658333195195957270) (lf 1409392645)) (node (lf 86321998758028) (lf 711647911062257680) (lf 86321998758028) (lf 86321998758028)) (node (lf 106115288719541) (lf 1008898681950765096) (lf 106115288719541) (lf 106115288719541)) (node (lf 6510338127) (lf 738675561106538518) (lf 6510338127) (lf 6510338127))) (node (node (lf 80396297311661228071944203) (lf 3318163) (lf 15571026024) (lf 80396297311661228071944203)) (node (lf 2751782949) (lf 86871619387416) (lf 2751782949) (lf 2751782949)) (node (lf 680003) (lf 8265006131814288850990) (lf 680003) (lf 680003)) (node (lf 15906676901) (lf 134150821412932) (lf 15906676901) (lf 15906676901))) (node (node (lf 1140957193) (lf 878296495940796446) (lf 8781587028970692018232) (lf 1140957193)) (node (lf 7449468943) (lf 95667980976156) (lf 7449468943) (lf 7449468943)) (node (lf 53331750412361) (lf 12885491776) (lf 53331750412361) (lf 53331750412361)) (node (lf 62129856913489) (lf 972878683709046792) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 30238650327047) (lf 963875879145439267) (lf 1153049061915164752) (lf 30238650327047)) (node (lf 134702322573461) (lf 7896071241543333707806) (lf 134702322573461) (lf 134702322573461)) (node (lf 12618104419007622332438) (lf 130852286586990) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 3449251) (lf 127552879132686) (lf 3449251) (lf 3449251)))) (node (node (node (lf 2617319431) (lf 3506497) (lf 101166076067876) (lf 2617319431)) (node (lf 8191210140077751713934) (lf 774698305845559312) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 516157) (lf 7084333445201925619756) (lf 516157) (lf 516157)) (node (lf 123710025179345) (lf 1007684) (lf 123710025179345) (lf 123710025179345))) (node (node (lf 42334217805837) (lf 3244397) (lf 17181868148) (lf 42334217805837)) (node (lf 3825541129) (lf 98966247473176) (lf 3825541129) (lf 3825541129)) (node (lf 126458200121538) (lf 117659421818926) (lf 126458200121538) (lf 126458200121538)) (node (lf 15638257831) (lf 140751448268880) (lf 15638257831) (lf 15638257831))) (node (node (lf 10134659219) (lf 107213658619944) (lf 1107994367903711300) (lf 10134659219)) (node (lf 4362461229) (lf 85767007830044) (lf 4362461229) (lf 4362461229)) (node (lf 101553901283135817486237712) (lf 1008911877164236864) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 7852679221) (lf 9076689871766028861448) (lf 7852679221) (lf 7852679221))) (node (node (lf 100615985488007) (lf 116553870311491) (lf 8781713156148537688168) (lf 100615985488007)) (node (lf 34638307581975) (lf 954849989938020382) (lf 34638307581975) (lf 34638307581975)) (node (lf 9076770979996205891734) (lf 1071941932593037320) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 3293453) (lf 1153035863346249742) (lf 3293453) (lf 3293453)))) (node (node (node (lf 13355901063) (lf 3457353) (lf 17181229094) (lf 13355901063)) (node (lf 125905692598437) (lf 7084369458605781860368) (lf 125905692598437) (lf 125905692598437)) (node (lf 104465551409306) (lf 7896026213243641315372) (lf 104465551409306) (lf 104465551409306)) (node (lf 843843) (lf 2097275) (lf 843843) (lf 843843))) (node (node (lf 774704907479523460) (lf 3449251) (lf 7674674288259443916838) (lf 774704907479523460)) (node (lf 1044928033423917192) (lf 116558433779736) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 12101532530700077023240) (lf 12080185396) (lf 12101532530700077023240) (lf 12101532530700077023240)) (node (lf 128108541542568) (lf 81372987424776) (lf 128108541542568) (lf 128108541542568))) (node (node (lf 46732801187861) (lf 11543085091) (lf 1108013059601662020) (lf 46732801187861)) (node (lf 7583834153) (lf 123155772080156) (lf 7583834153) (lf 7583834153)) (node (lf 16309182611) (lf 7516831820) (lf 16309182611) (lf 16309182611)) (node (lf 135805928259766) (lf 9076870015751124008968) (lf 135805928259766) (lf 135805928259766))) (node (node (lf 1261038683667218452) (lf 116561319690324) (lf 1261038683667218452) (lf 1261038683667218452)) (node (lf 135801968418983) (lf 7084333443002902364200) (lf 135801968418983) (lf 135801968418983)) (node (lf 778315) (lf 1062934733606715404) (lf 778315) (lf 778315)) (node (lf 3408153) (lf 6789149498030877360148) (lf 3408153) (lf 3408153))))) (node (node (node (node (lf 1597575) (lf 3227943) (lf 91269531746326) (lf 1597575)) (node (lf 237595) (lf 684626315713904656) (lf 237595) (lf 237595)) (node (lf 3825655849) (lf 8264961092519480180776) (lf 3825655849) (lf 3825655849)) (node (lf 6510321693) (lf 10403086356) (lf 6510321693) (lf 6510321693))) (node (node (lf 92918464454789) (lf 3359063) (lf 127556637229126) (lf 92918464454789)) (node (lf 100616656707719) (lf 79172354031632) (lf 100616656707719) (lf 100616656707719)) (node (lf 864796144030826654) (lf 1008900882047959084) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 7315726437) (lf 140748629696550) (lf 7315726437) (lf 7315726437))) (node (node (lf 6420178585566483398790) (lf 13087473688) (lf 936849882932084792) (lf 6420178585566483398790)) (node (lf 95119232770189) (lf 6715389547731715719196) (lf 95119232770189) (lf 95119232770189)) (node (lf 43435743043599) (lf 12214435894) (lf 43435743043599) (lf 43435743043599)) (node (lf 62129856929871) (lf 134149546344456) (lf 62129856929871) (lf 62129856929871))) (node (node (lf 7822230218758660702340) (lf 12080021539) (lf 9076870049835984470086) (lf 7822230218758660702340)) (node (lf 64325255864341) (lf 95668115193886) (lf 64325255864341) (lf 64325255864341)) (node (lf 1098997070630109332) (lf 14227996756) (lf 1098997070630109332) (lf 1098997070630109332)) (node (lf 17181802716) (lf 7674737324360576057356) (lf 17181802716) (lf 17181802716)))) (node (node (node (lf 4630683653) (lf 3424567) (lf 891795194289618966) (lf 4630683653)) (node (lf 990878240020267148) (lf 6420223621556246741008) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 106115288719513) (lf 11274911784) (lf 106115288719513) (lf 106115288719513)) (node (lf 6375989279) (lf 85222218039318) (lf 6375989279) (lf 6375989279))) (node (node (lf 11476787339) (lf 3473761) (lf 16510550134) (lf 11476787339)) (node (lf 3825541159) (lf 756688305114120216) (lf 3825541159) (lf 3825541159)) (node (lf 46734412161093) (lf 95665028399150) (lf 46734412161093) (lf 46734412161093)) (node (lf 7986815079) (lf 118760544624710) (lf 7986815079) (lf 7986815079))) (node (node (lf 10035389073414974177288) (lf 10940039198) (lf 1071975470918910008) (lf 10035389073414974177288)) (node (lf 131403384971431) (lf 810733702350274588) (lf 131403384971431) (lf 131403384971431)) (node (lf 53331750412305) (lf 105560633081920) (lf 53331750412305) (lf 53331750412305)) (node (lf 7584194641) (lf 936823494653018120) (lf 7584194641) (lf 7584194641))) (node (node (lf 87421443301523) (lf 12885450816) (lf 1153056758496673872) (lf 87421443301523)) (node (lf 134702322458773) (lf 86866519457822) (lf 134702322458773) (lf 134702322458773)) (node (lf 122610110881991) (lf 698139315229851656) (lf 122610110881991) (lf 122610110881991)) (node (lf 3178761) (lf 6125057700878335901710) (lf 3178761) (lf 3178761)))) (node (node (node (lf 4764852231) (lf 3195205) (lf 127554355527716) (lf 4764852231)) (node (lf 1351843) (lf 7084333429808762830864) (lf 1351843) (lf 1351843)) (node (lf 516147) (lf 8264925065921484406828) (lf 516147) (lf 516147)) (node (lf 141302345474265) (lf 1769499) (lf 141302345474265) (lf 141302345474265))) (node (node (lf 86321394720907) (lf 3244399) (lf 9002758795676143108132) (lf 86321394720907)) (node (lf 101716168335525) (lf 100065759117336) (lf 101716168335525) (lf 101716168335525)) (node (lf 1035945575395639430) (lf 7084369478396991160372) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 16577781959) (lf 1071984265065775208) (lf 16577781959) (lf 16577781959))) (node (node (lf 14161207443) (lf 783720904101576748) (lf 1062963868517138500) (lf 14161207443)) (node (lf 3154452497) (lf 963856087936237596) (lf 3154452497) (lf 3154452497)) (node (lf 15034097808) (lf 116553870311496) (lf 15034097808) (lf 15034097808)) (node (lf 16443662517) (lf 8707800026287440527368) (lf 16443662517) (lf 16443662517))) (node (node (lf 6715326495144419672198) (lf 1335372) (lf 1153056760107286632) (lf 6715326495144419672198)) (node (lf 93696104703966975552176150) (lf 123155906297886) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 119311441764505) (lf 698136016963354636) (lf 119311441764505) (lf 119311441764505)) (node (lf 3326223) (lf 1153052356020912142) (lf 3326223) (lf 3326223)))) (node (node (node (lf 40133852209159) (lf 3440973) (lf 14497022008) (lf 40133852209159)) (node (lf 125905692565637) (lf 864770298124697616) (lf 125905692565637) (lf 125905692565637)) (node (lf 4094074925) (lf 8265006130714777223212) (lf 4094074925) (lf 4094074925)) (node (lf 1892581) (lf 891802896575283236) (lf 1892581) (lf 1892581))) (node (node (lf 25840603766799) (lf 3219847) (lf 1071947978161815590) (lf 25840603766799)) (node (lf 1400875) (lf 10201464856) (lf 1400875) (lf 1400875)) (node (lf 128656485138570) (lf 963869282075787316) (lf 128656485138570) (lf 128656485138570)) (node (lf 16040960235) (lf 972858892499451912) (lf 16040960235) (lf 16040960235))) (node (node (lf 117108257235091) (lf 864786796906020910) (lf 972891882009526342) (lf 117108257235091)) (node (lf 11216124825265393434640) (lf 756691603649003550) (lf 11216124825265393434640) (lf 11216124825265393434640)) (node (lf 46734814781461) (lf 1008923970718318668) (lf 46734814781461) (lf 46734814781461)) (node (lf 1112522164304265398) (lf 90169349013516) (lf 1112522164304265398) (lf 1112522164304265398))) (node (node (lf 84122774184073) (lf 14362001475) (lf 84122774184073) (lf 84122774184073)) (node (lf 135801968320663) (lf 7822203205952626606120) (lf 135801968320663) (lf 135801968320663)) (node (lf 679963) (lf 698139315632504846) (lf 679963) (lf 679963)) (node (lf 3391773) (lf 972878684514353172) (lf 3391773) (lf 3391773)))))) (node (node (node (node (node (lf 548871) (lf 3408159) (lf 118757188468756) (lf 548871)) (node (lf 119309428007063) (lf 1335408) (lf 119309428007063) (lf 119309428007063)) (node (lf 9076653869361651826838) (lf 6715425583125804515368) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1810587) (lf 828747553117241358) (lf 1810587) (lf 1810587))) (node (node (lf 40134926082057) (lf 3457359) (lf 17181376568) (lf 40134926082057)) (node (lf 8412526040113556504708) (lf 105562780467216) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 4362592303) (lf 94563235102764) (lf 4362592303) (lf 4362592303)) (node (lf 1925351) (lf 1107975678689460260) (lf 1925351) (lf 1925351))) (node (node (lf 43432789794823) (lf 107212048007184) (lf 972891879862042662) (lf 43432789794823)) (node (lf 11745452171) (lf 86871887822876) (lf 11745452171) (lf 11745452171)) (node (lf 51132458639373) (lf 12080513076) (lf 51132458639373) (lf 51132458639373)) (node (lf 1071986469458493610) (lf 972859992011096072) (lf 1071986469458493610) (lf 1071986469458493610))) (node (node (lf 99516339658901) (lf 107214061289518) (lf 9076734941847163109446) (lf 99516339658901)) (node (lf 7717969971) (lf 92369580261406) (lf 7717969971) (lf 7717969971)) (node (lf 12544308434414017740820) (lf 917580) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 206716105818216) (lf 14496661516) (lf 206716105818216) (lf 206716105818216)))) (node (node (node (lf 1597587) (lf 3211569) (lf 14496743446) (lf 1597587)) (node (lf 1269907) (lf 702640711807500304) (lf 1269907) (lf 1269907)) (node (lf 31339638497305) (lf 8265006128515753967656) (lf 31339638497305) (lf 31339638497305)) (node (lf 1843421) (lf 891797948303196180) (lf 1843421) (lf 1843421))) (node (node (lf 756683911430455428) (lf 3539287) (lf 17181491270) (lf 756683911430455428)) (node (lf 127005338427527) (lf 123154966773776) (lf 127005338427527) (lf 127005338427527)) (node (lf 140750441922744) (lf 98967723868206) (lf 140750441922744) (lf 140750441922744)) (node (lf 7852564549) (lf 1071957876786708536) (lf 7852564549) (lf 7852564549))) (node (node (lf 783713206178758790) (lf 107212853280796) (lf 7674737348549831868472) (lf 783713206178758790)) (node (lf 129753983303844) (lf 6715398554930970476572) (lf 129753983303844) (lf 129753983303844)) (node (lf 100948774286038799349235726) (lf 8265096208204882935862) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 16040935654) (lf 7305658325498614562824) (lf 16040935654) (lf 16040935654))) (node (node (lf 17044108140551) (lf 864791194952532022) (lf 1098997070293794896) (lf 17044108140551)) (node (lf 93091568007182266614972436) (lf 7084369466302363254814) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (node (lf 47834326425623) (lf 85221278965768) (lf 47834326425623) (lf 47834326425623)) (node (lf 3187075) (lf 90169483231246) (lf 3187075) (lf 3187075)))) (node (node (node (lf 10000375941) (lf 3440955) (lf 972891878788300822) (lf 10000375941)) (node (lf 10551960982613777399822) (lf 8264898028930557345808) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 106115288604825) (lf 954855487496159272) (lf 106115288604825) (lf 106115288604825)) (node (lf 1843297) (lf 1107970730551590934) (lf 1843297) (lf 1843297))) (node (node (lf 42332338626571) (lf 3342691) (lf 17181769832) (lf 42332338626571)) (node (lf 57727112241161) (lf 7895981166252251250712) (lf 57727112241161) (lf 57727112241161)) (node (lf 97926681115943859833552900) (lf 1008901980485697582) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 7449927719) (lf 1107994370387132486) (lf 7449927719) (lf 7449927719))) (node (node (lf 79724123619464) (lf 783718697226534947) (lf 1153056756886061112) (lf 79724123619464)) (node (lf 855780147877691534) (lf 8264961085922410414108) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 62128917192781) (lf 12885540928) (lf 62128917192781) (lf 62128917192781)) (node (lf 16443662547) (lf 1107960283043233800) (lf 16443662547) (lf 16443662547))) (node (node (lf 118208171548823) (lf 5235081283) (lf 140753059381352) (lf 118208171548823)) (node (lf 1098979476296204436) (lf 10603823134) (lf 1098979476296204436) (lf 1098979476296204436)) (node (lf 135804116164807) (lf 828747552714588168) (lf 135804116164807) (lf 135804116164807)) (node (lf 3326217) (lf 1153012773601722382) (lf 3326217) (lf 3326217)))) (node (node (node (lf 10134560903) (lf 3162439) (lf 11140628518) (lf 10134560903)) (node (lf 29140078370853) (lf 8264925050528321617936) (lf 29140078370853) (lf 29140078370853)) (node (lf 94905178124558540946620442) (lf 7822230229749414133804) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 1153045214564942040) (lf 15838961772) (lf 1153045214564942040) (lf 1153045214564942040))) (node (node (lf 95118293082253) (lf 3482023) (lf 891802890871013412) (lf 95118293082253)) (node (lf 128104447402121) (lf 83568118792216) (lf 128104447402121) (lf 128104447402121)) (node (lf 44535120453641) (lf 8264961099116549947444) (lf 44535120453641) (lf 44535120453641)) (node (lf 7584161865) (lf 140753461534830) (lf 7584161865) (lf 7584161865))) (node (node (lf 29139004465171) (lf 107213927022636) (lf 127557845188676) (lf 29139004465171)) (node (lf 4362444841) (lf 10469621788) (lf 4362444841) (lf 4362444841)) (node (lf 1728595) (lf 14227767368) (lf 1728595) (lf 1728595)) (node (lf 2023543) (lf 1044953869933412360) (lf 2023543) (lf 2023543))) (node (node (lf 7896026205551422750854) (lf 117660831105102) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 105015777091751) (lf 774711499985092648) (lf 105015777091751) (lf 105015777091751)) (node (lf 119311374647448) (lf 747682759690207244) (lf 119311374647448) (lf 119311374647448)) (node (lf 3277077) (lf 9932668948) (lf 3277077) (lf 3277077))))) (node (node (node (node (lf 1138821) (lf 3178789) (lf 8560181044298291658772) (lf 1138821)) (node (lf 119309428007049) (lf 6346364587667236257808) (lf 119309428007049) (lf 119309428007049)) (node (lf 31339772813353) (lf 810740297138339880) (lf 31339772813353) (lf 31339772813353)) (node (lf 1728715) (lf 118757658837006) (lf 1728715) (lf 1728715))) (node (node (lf 79791760605869319544422404) (lf 3244369) (lf 15570108484) (lf 79791760605869319544422404)) (node (lf 88859811120685952419553314) (lf 9664266256) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 4228243487) (lf 11543347244) (lf 4228243487) (lf 4228243487)) (node (lf 1990891) (lf 936839992360697894) (lf 1990891) (lf 1990891))) (node (node (lf 87420906365067) (lf 9664225296) (lf 9002947947960004640806) (lf 87420906365067)) (node (lf 3020251173) (lf 756690504137375772) (lf 3020251173) (lf 3020251173)) (node (lf 100344827885064449117683724) (lf 8265006136212335362102) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 62129722466349) (lf 9127362568) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 117110136316053) (lf 11678277678) (lf 1071975471858434118) (lf 117110136316053)) (node (lf 12282388627) (lf 774706004842872862) (lf 12282388627) (lf 12282388627)) (node (lf 134704470319253) (lf 14362001486) (lf 134704470319253) (lf 134704470319253)) (node (lf 1007731) (lf 17181016076) (lf 1007731) (lf 1007731)))) (node (node (node (lf 1409359877) (lf 3375413) (lf 17181098006) (lf 1409359877)) (node (lf 10478164998020038606868) (lf 6198817656675055681552) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 4362543145) (lf 92364211814440) (lf 4362543145) (lf 4362543145)) (node (lf 1810589) (lf 1071941933398343700) (lf 1810589) (lf 1810589))) (node (node (lf 1138699) (lf 3473755) (lf 130855843250256) (lf 1138699)) (node (lf 8486322021408760414342) (lf 702645112269930520) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 565315) (lf 100067235512366) (lf 565315) (lf 565315)) (node (lf 16443580645) (lf 127553751547972) (lf 16443580645) (lf 16443580645))) (node (node (lf 1140973577) (lf 10940022812) (lf 972891881070002232) (lf 1140973577)) (node (lf 1433647) (lf 7895990175650529263644) (lf 1433647) (lf 1433647)) (node (lf 53331750412365) (lf 123157516910646) (lf 53331750412365) (lf 53331750412365)) (node (lf 16040902830) (lf 828737102790721544) (lf 16040902830) (lf 16040902830))) (node (node (lf 30238650327059) (lf 13087719478) (lf 8781695128555888640080) (lf 30238650327059)) (node (lf 134702591025331) (lf 864777994706092062) (lf 134702591025331) (lf 134702591025331)) (node (lf 12618104422856248672326) (lf 91269867986982) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 3293443) (lf 108861181181966) (lf 3293443) (lf 3293443)))) (node (node (node (lf 1105927) (lf 3375425) (lf 9076870023447705403414) (lf 1105927)) (node (lf 999886538786652302) (lf 6641602564839673528336) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 833265998702641304) (lf 1008898683024703528) (lf 833265998702641304) (lf 833265998702641304)) (node (lf 1585320401457348688) (lf 12349300792) (lf 1585320401457348688) (lf 1585320401457348688))) (node (node (lf 42333143965709) (lf 3342697) (lf 135255903092846) (lf 42333143965709)) (node (lf 31338833158153) (lf 95667712540696) (lf 31338833158153) (lf 31338833158153)) (node (lf 98531217785703672605851654) (lf 954858786031042606) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 16040927463) (lf 1071971070926241872) (lf 16040927463) (lf 16040927463))) (node (node (lf 114358941221000) (lf 92363808899107) (lf 1062958370958917700) (lf 114358941221000)) (node (lf 1071961176664227982) (lf 8265006121918684200988) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 53331750363153) (lf 116561118134336) (lf 53331750363153) (lf 53331750363153)) (node (lf 16309182643) (lf 8560181037701221892104) (lf 16309182643) (lf 16309182643))) (node (node (lf 100615985488019) (lf 589891) (lf 1108019663248212084) (lf 100615985488019)) (node (lf 65424767508503) (lf 86868935426078) (lf 65424767508503) (lf 65424767508503)) (node (lf 9076798002144061571270) (lf 118757658787848) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 3178765) (lf 972891878251429902) (lf 3178765) (lf 3178765)))) (node (node (node (lf 11208351879) (lf 3342663) (lf 127554489745446) (lf 11208351879)) (node (lf 88255274414894044026257412) (lf 810727102596153360) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 1466539) (lf 7084369473998944649260) (lf 1466539) (lf 1466539)) (node (lf 843877) (lf 16510050422) (lf 843877) (lf 843877))) (node (node (lf 774698310208405636) (lf 3375481) (lf 972886382169604132) (lf 774698310208405636)) (node (lf 128105521160329) (lf 10201169944) (lf 128105521160329) (lf 128105521160329)) (node (lf 57729259970569) (lf 105565196386356) (lf 57729259970569) (lf 57729259970569)) (node (lf 15638249700) (lf 6051171642093026263048) (lf 15638249700) (lf 15638249700))) (node (node (lf 29138736029701) (lf 107213927071788) (lf 17181638724) (lf 29138736029701)) (node (lf 7583834157) (lf 963856089681149980) (lf 7583834157) (lf 7583834157)) (node (lf 14295916691) (lf 917576) (lf 14295916691) (lf 14295916691)) (node (lf 135805995245751) (lf 8707908112678497615880) (lf 135805995245751) (lf 135805995245751))) (node (node (lf 31337759301641) (lf 1597518) (lf 31337759301641) (lf 31337759301641)) (node (lf 135802102669479) (lf 8264916056523206393896) (lf 135802102669479) (lf 135802102669479)) (node (lf 761939) (lf 936833944040112140) (lf 761939) (lf 761939)) (node (lf 3293463) (lf 129752305074196) (lf 3293463) (lf 3293463))))) (node (node (node (node (lf 1138823) (lf 3326245) (lf 1071975468502990868) (lf 1138823)) (node (lf 972878684850667656) (lf 7084234350616960499728) (lf 972878684850667656) (lf 972878684850667656)) (node (lf 35737953558553) (lf 7084369471799921393704) (lf 35737953558553) (lf 35737953558553)) (node (lf 1810525) (lf 1107970730014720014) (lf 1810525) (lf 1810525))) (node (node (lf 92918464454791) (lf 3473749) (lf 2097220) (lf 92918464454791)) (node (lf 100617059377319) (lf 79172354015248) (lf 100617059377319) (lf 100617059377319)) (node (lf 12819292335) (lf 116559775957036) (lf 12819292335) (lf 12819292335)) (node (lf 1990819) (lf 1071947981182058534) (lf 1990819) (lf 1990819))) (node (node (lf 96217938927759) (lf 10200834072) (lf 9076870032243798425638) (lf 96217938927759)) (node (lf 7315234853) (lf 756690506821730332) (lf 7315234853) (lf 7315234853)) (node (lf 44535523106831) (lf 100060793241654) (lf 44535523106831) (lf 44535523106831)) (node (lf 15906676909) (lf 127552476479496) (lf 15906676909) (lf 15906676909))) (node (node (lf 6641530511650192507012) (lf 107214463893556) (lf 9003056051943247773766) (lf 6641530511650192507012)) (node (lf 1482805) (lf 7895990176750040891422) (lf 1482805) (lf 1482805)) (node (lf 1098999269854716114) (lf 117661971955796) (lf 1098999269854716114) (lf 1098999269854716114)) (node (lf 16443613405) (lf 936825693676273676) (lf 16443613405) (lf 16443613405)))) (node (node (node (lf 2483134469) (lf 3522869) (lf 972878684648570902) (lf 2483134469)) (node (lf 990878240020267148) (lf 8264852992934283558928) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 101717107974313) (lf 92366493515816) (lf 101717107974313) (lf 101717107974313)) (node (lf 6510338079) (lf 747682760361295894) (lf 6510338079) (lf 6510338079))) (node (node (lf 9597722763) (lf 3375457) (lf 15839461484) (lf 9597722763)) (node (lf 31338833174565) (lf 6641584554839210524696) (lf 31338833174565) (lf 31338833174565)) (node (lf 1630403) (lf 864786793483468846) (lf 1630403) (lf 1630403)) (node (lf 16443547813) (lf 135250333057092) (lf 16443547813) (lf 16443547813))) (node (node (lf 44531361882121) (lf 783715955963707422) (lf 1153035866164822072) (lf 44531361882121)) (node (lf 25841409253391) (lf 810733699665920028) (lf 25841409253391) (lf 25841409253391)) (node (lf 62127843434569) (lf 105558351380544) (lf 62127843434569) (lf 62127843434569)) (node (lf 7584211049) (lf 8560117987306438590472) (lf 7584211049) (lf 7584211049))) (node (node (lf 47830836371463) (lf 963875879145463872) (lf 8781713142954398154832) (lf 47830836371463)) (node (lf 101716973625493) (lf 8265006123018195828766) (lf 101716973625493) (lf 101716973625493)) (node (lf 12618104422856248573974) (lf 135250333098102) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 3482023) (lf 130851414065166) (lf 3482023) (lf 3482023)))) (node (node (node (lf 4764803079) (lf 3522881) (lf 11006410788) (lf 4764803079)) (node (lf 303139) (lf 774698305979777040) (lf 303139) (lf 303139)) (node (lf 499763) (lf 783720898263105580) (lf 499763) (lf 499763)) (node (lf 141302345490649) (lf 13288824902) (lf 141302345490649) (lf 141302345490649))) (node (node (lf 80999653353768227677749252) (lf 3309933) (lf 17181884534) (lf 80999653353768227677749252)) (node (lf 7046897705) (lf 7084369463003828371480) (lf 7046897705) (lf 7046897705)) (node (lf 117661100425350) (lf 1008901981559586862) (lf 117661100425350) (lf 117661100425350)) (node (lf 16577847527) (lf 127557845606504) (lf 16577847527) (lf 16577847527))) (node (node (lf 12013707411) (lf 92369916395560) (lf 140750776483908) (lf 12013707411)) (node (lf 3154485265) (lf 10469572636) (lf 3154485265) (lf 3154485265)) (node (lf 101553901350691461298454544) (lf 123158187999296) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 7852564533) (lf 1153030365385375752) (lf 7852564533) (lf 7852564533))) (node (node (lf 118208171532423) (lf 123151745384515) (lf 1153051262549065832) (lf 118208171532423)) (node (lf 65424633159703) (lf 116558836432926) (lf 65424633159703) (lf 65424633159703)) (node (lf 9076798002144061472918) (lf 1098963530357309448) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 3162383) (lf 1044953870336065550) (lf 3162383) (lf 3162383)))) (node (node (node (lf 13356032135) (lf 3490121) (lf 12348588088) (lf 13356032135)) (node (lf 99517145063557) (lf 819734301850910736) (lf 99517145063557) (lf 99517145063557)) (node (lf 4362575925) (lf 100067101294636) (lf 4362575925) (lf 4362575925)) (node (lf 843811) (lf 747687708499165220) (lf 843811) (lf 843811))) (node (node (lf 1171471) (lf 3506553) (lf 972878685722312742) (lf 1171471)) (node (lf 8560118005452542083208) (lf 963853890657894424) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 1663051) (lf 954862082686812212) (lf 1663051) (lf 1663051)) (node (lf 15638249640) (lf 666607516205088776) (lf 15638249640) (lf 15638249640))) (node (node (lf 83418980840614172431630340) (lf 11544059948) (lf 140753058463812) (lf 83418980840614172431630340)) (node (lf 7583637521) (lf 10469900316) (lf 7583637521) (lf 7583637521)) (node (lf 8929188018558074372242) (lf 639052) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 135805928128694) (lf 1153052355618258952) (lf 135805928128694) (lf 135805928128694))) (node (node (lf 10330428896601853558792) (lf 14228414548) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 135801968418967) (lf 783718698971414568) (lf 135801968418967) (lf 135801968418967)) (node (lf 1007711) (lf 1071941932861472780) (lf 1007711) (lf 1007711)) (node (lf 3424537) (lf 828743699860488212) (lf 3424537) (lf 3424537))))) (node (node (node (node (lf 1204363) (lf 3260711) (lf 101165136543766) (lf 1204363)) (node (lf 253979) (lf 83572547584016) (lf 253979) (lf 253979)) (node (lf 3825655833) (lf 100066832859176) (lf 3825655833) (lf 3825655833)) (node (lf 6241820749) (lf 738675560972320788) (lf 6241820749) (lf 6241820749))) (node (node (lf 92919001325701) (lf 3408215) (lf 129755660517446) (lf 92919001325701)) (node (lf 127005875314855) (lf 9664315408) (lf 127005875314855) (lf 127005875314855)) (node (lf 1581121) (lf 123156845821996) (lf 1581121) (lf 1581121)) (node (lf 7047258181) (lf 101165472186424) (lf 7047258181) (lf 7047258181))) (node (node (lf 711647915559436422) (lf 734173611149213724) (lf 118759604387896) (lf 711647915559436422)) (node (lf 130303739125925) (lf 7084324429206577840156) (lf 130303739125925) (lf 130303739125925)) (node (lf 61029271330887) (lf 954863182198456374) (lf 61029271330887) (lf 61029271330887)) (node (lf 62129856897103) (lf 135249057988616) (lf 62129856897103) (lf 62129856897103))) (node (node (lf 7822230220957683957892) (lf 12080930868) (lf 1153052359779008582) (lf 7822230220957683957892)) (node (lf 64324987297813) (lf 810734799177547806) (lf 64324987297813) (lf 64324987297813)) (node (lf 1098999269653364884) (lf 1008923971792142422) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 16376496348) (lf 972891878117212172) (lf 16376496348) (lf 16376496348)))) (node (node (node (lf 4630814725) (lf 3506487) (lf 936831191234412566) (lf 4630814725)) (node (lf 1302559) (lf 7084306408210998558736) (lf 1302559) (lf 1302559)) (node (lf 101717107875993) (lf 954855485617061928) (lf 101717107875993) (lf 101717107875993)) (node (lf 15101321431) (lf 891797948437413910) (lf 15101321431) (lf 15101321431))) (node (node (lf 13624270987) (lf 3490145) (lf 2097368) (lf 13624270987)) (node (lf 2751782921) (lf 8264898033328603856920) (lf 2751782921) (lf 2751782921)) (node (lf 55531042086981) (lf 11677532206) (lf 55531042086981) (lf 55531042086981)) (node (lf 7047274567) (lf 1044943975603830854) (lf 7047274567) (lf 7047274567))) (node (node (lf 79724190736521) (lf 10603749406) (lf 1098997068683182136) (lf 79724190736521)) (node (lf 105015105872015) (lf 98966515908636) (lf 105015105872015) (lf 105015105872015)) (node (lf 62127843434513) (lf 12885524544) (lf 62127843434513) (lf 62127843434513)) (node (lf 7584161873) (lf 118756383162376) (lf 7584161873) (lf 7584161873))) (node (node (lf 100615582834835) (lf 13087801408) (lf 1062977069904658536) (lf 100615582834835)) (node (lf 828761849185206420) (lf 10603790366) (lf 828761849185206420) (lf 828761849185206420)) (node (lf 122610110881943) (lf 10402988040) (lf 122610110881943) (lf 122610110881943)) (node (lf 3211529) (lf 8560027918612425900046) (lf 3211529) (lf 3211529)))) (node (node (node (lf 2617434119) (lf 3227973) (lf 129753378816036) (lf 2617434119)) (node (lf 1368227) (lf 783705504831881232) (lf 1368227) (lf 1368227)) (node (lf 516139) (lf 783720900679024684) (lf 516139) (lf 516139)) (node (lf 141302345474257) (lf 1769627) (lf 141302345474257) (lf 141302345474257))) (node (node (lf 95117487743115) (lf 3285391) (lf 9076545771971115532324) (lf 95117487743115)) (node (lf 92919941079177) (lf 7822284261949826400280) (lf 92919941079177) (lf 92919941079177)) (node (lf 44535120453701) (lf 819754093060210740) (lf 44535120453701) (lf 44535120453701)) (node (lf 16577781927) (lf 1108013062084804712) (lf 16577781927) (lf 16577781927))) (node (node (lf 14161436819) (lf 878297596391964716) (lf 1071971067906097220) (lf 14161436819)) (node (lf 7583686697) (lf 1008892084881031196) (lf 7583686697) (lf 7583686697)) (node (lf 1712272) (lf 7516815432) (lf 1712272) (lf 1712272)) (node (lf 16443547861) (lf 8781587002582412951560) (lf 16443547861) (lf 16443547861))) (node (node (lf 7895918115861830975622) (lf 622659) (lf 9003083094431732973676) (lf 7895918115861830975622)) (node (lf 93696104730989123407757334) (lf 10604118046) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 123709622509721) (lf 698139315498287116) (lf 123709622509721) (lf 123709622509721)) (node (lf 3375377) (lf 82473304375316) (lf 3375377) (lf 3375377)))) (node (node (node (lf 13745036271621) (lf 3457357) (lf 127555697705016) (lf 13745036271621)) (node (lf 6641602578041397330052) (lf 864770298393133072) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 4094074909) (lf 864785693971841068) (lf 4094074909) (lf 4094074909)) (node (lf 1925349) (lf 1044925283906158628) (lf 1925349) (lf 1925349))) (node (node (lf 43432789811215) (lf 3416479) (lf 7674737338654227218470) (lf 43432789811215)) (node (lf 3154485291) (lf 6420178592157042720796) (lf 3154485291) (lf 3154485291)) (node (lf 42336231399437) (lf 12080234548) (lf 42336231399437) (lf 42336231399437)) (node (lf 15906726091) (lf 8559955857719852957704) (lf 15906726091) (lf 15906726091))) (node (node (lf 99516339626131) (lf 107214061240366) (lf 8560226107782356140102) (lf 99516339626131)) (node (lf 11216124835161132335120) (lf 756691604051656734) (lf 11216124835161132335120) (lf 11216124835161132335120)) (node (lf 64327135043605) (lf 117655261069388) (lf 64327135043605) (lf 64327135043605)) (node (lf 7986913385) (lf 91268860657676) (lf 7986913385) (lf 7986913385))) (node (node (lf 101715094462613) (lf 14362894422) (lf 101715094462613) (lf 101715094462613)) (node (lf 7010591510958326464662) (lf 7895990182247599030312) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 104576584825608356753915930) (lf 698140415144149006) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 3440925) (lf 8560117993903508357140) (lf 3440925) (lf 3440925)))))))
set_option maxRecDepth 524288 in
private def p39829 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x4d561f782aea6a712bc01984c4a4ff07fc93f53518d9e1caa9a7c6d50ddd4d363fe8806a59f0c2423a485da59e21729a5c2590d960f5c14953498e8a1dca9a3c2590d9a0a4a948c6d525211f263e480b4a68b0cc41485343808e4a729a0c00d00324cfe2ca83bb03394cf645a88208b7f16fc2dd86148baf0ccc14845d58baa18242eb533b80ee496299cc56b0ba5237e1eb88de8f8b1b242d684d089b722d43e244078dba01ac26d4405880a11a42035337808204fc3bd53358d5e1bd2950c2572541237e12c88dea6670964198829102164cc640e87db91d21f6a997c011001a0772996c00d03bd237e360805f0525135625b84d4903f06ec40f87ed91be1fb2995c2ef01554ca603884d8a64f1894992c63f0cc9490603b9240a647071c32185d2a6430624316859aa63f170426a41e5a0fa07c47f641e183ca00640f0531da63a4c7c82e82cf20fd4c7e16982db20a94c7678b8f0d05a23c2298dc25d009209fa98cc427081e108456b5317886610bc56953159fda41f40f69026a62705540cb43eb8dfa1ca21f2c3eb07ca11d2988c49707fd4c3e0aa81dea61b19f433f8728a61714fc08087211fa535ce29f85530a9635ca467c84d119d0c6e35f86c121fd09ae12b8037063609aa984c15503394c1e0ca83c28ef702dc07747778eee1a243bd5211844a484430a530183024c02982c25f05631b7c158466d89264932335c66d0c0219aa41ec8f510794c0e3b58adca60318b48f452ff864e0cb418180eca5fb190433252fb816e03b297cc229044603b297bc0b7023d4bd6130830300514bce3bf8ed0a58f015c96352f1879a0a4a977c49309494bb6197872aa5d71b34267c4b1099d473e8e7878522814ba6258806309a14b9e1c48474a5cb081c0ef52e38f0244e2970c47306494b7e12f86db0d314b7602a805722054b6e39787bca5b305742dd8576a57b139c95e52d7829602aa96ac2e30db601a415652d3865e1cb2968c08d10232044967c8fd0f7d20a64748828a59b1bb414892cb8e5e2322961c8fb10494af695e92c301194b2695a888aa58f12c426792c5811a219e43392c391f61ef2960c019003e047a95fc301068d225647a8894a57b12c412c881910ce0a4c3b584d0a5771b3c3784d118862107c68852b99172193295bc6eb185123ce23d84a08f6b1ed447944c3895e130a95ac8fb10cd4ace959906f056a4172959c2cd0582414a958c25704d54abe03380a4a55b0d1c39552ab85321caa954c6cf0ddd4a9e12f86db0d32007415752a5895e1a7c27584c2a5471d1c30a52a187321a8401d826c9ef33de409c812d1f613de67bc81331f094a7e3b1879aa53b05540cc40f589f2186c28640f181e2003c07a51fb893247ea94dc21f091a06a41225299843e123c0848246a52f1d7c3ad86988a2722fc460885484a30894128450f8a1e17c428952958b661eae91e880883431e6c3ce87450d661a620cdc19b00220682056c25d008a1adc1dc82e9050902ae056800d01551ea600587ab0f514a4e38184fc89bb01d426e47f791ea1fda26ec4b70b9a1b7426e46f385c21bca948c25f07da0b94157528f8d4209aa937c4b724dd4a362ca85e4a517170426d5289872211d2943c4b70da6136a942c38908014a0e89791a10f0646a2940c01f03bd49fe0aa81e289af12dc26b527d86020c9246dc8fb11b549ee7098614a4f349dc4654863916a218a93bc8fd10211de63a28778a4eb0e5c2265273881a2ada26bc5c309ad49c63699266a4df170c26d526d82ae11d240bc04b077a06723d9c7b3102d030e11480c2a4d702fc08f5269896e135a933c4b709b1499636c92638dc20d2292cc4b724b1494e13980288f73203432787b9118520169298804a4c3149c92fc7b71015497635a8718a4b71bf439352598dc2136292bc25f056149560aa81dc847718a411d5253920222da928c193030200a2927c17d031a00a2926c301069908e63168238a49712dc26e5249896e1b8426e524784be1b84158524590be1f4e47487d29107088c11d48619202220a3f3c86111be1f9a46ac8e911a920de3dc8836a48723f442e52418dc20aba91fc8b7113b240444e48878ffa22e23dbc7b7110d48f63da88a0914b2294460883ea46f088c91b523b90c622d440a5239906623d43ff52378c5e08ea91ac85d11fa232a919c2250452047a918c301069148be36886eea45b19f43ba46f9a16a1e1483e46f78dee19f437c522b8d1248a63478726a44f19f433f8726a44b1b5c3ba48e58f6e2392911c4470949488622184a4a43f10242378350a43b09841318474a4370c0419452198efe42d290bc065014e003c08f521590a21ff647f87fca42709c4192521182ba0942418c8ff1061483e25c84bb0c294836209920b870a0e92904c5690b09481e2b485b2a40b0eac90052038712480618084749517061c8f44a339516042451947bb8f7622742d951ff870a0f6a8fec43f042d47ee11281c504a147e635786ee918b203c397c8fb1031049608481248e5b1cb4343872e824b1c847db41238246005c09248578f72215a3d3c7a7118a19ea8fbc1550051094e1128252a3eb15ac2cd51f3909e47c64808804a3df110425251ed8a7647ae31a864e8473088c0c48238a3d3088c11c51e7843a187423d822e8ca7087c31b84890489194632985ed0ca1479638384730c29) (ReplayFast.packedGroup 6 0x43c49af53918b264e42a01c43d09494fd6190870127e9500624884a6a46b00e42819234a7ff193442388b8a46b1554446888b24864ad491a537780ba4e1419a9376a7fb0e241df53fb8dbe0ab29fcc3090d314fde19a8a62a7eb02e418553f3857a22ba9f8c49509554fbe9e5935ea48b1a8c05880390632036492284c2a7db18242cc53eb8d9e4fa2952c50125494fa635686f0a7cf0cf422853e587c6078a9b7c05f26dd4cce02d9332a1d34e4c39f90e8a7c70f240f14183830605829afc03926bd4f8635384c4a7bf06b426853dd8d3e239a9edc33105214f6617380a8a7af182c33448ff866223fa9eac49504994f4e24c824ca6d30f2c9b453d1871605829e7c2e700d2029a871c6d1269143661c7816091f723ec87182c121b14f3633784c2a797223c42f53c98e7e30da9e3c641049d4f160359268a78701ac94353c19cfa185290fc497243d1ebe3d78820a597140c2615235898619bc26750f1a46a4e0a874d2cb2705439e87490f109d6439a949c0bb25254e7e9c1869f007a232c92184c4a727016c19886c105214e0e34f86eca5931b6492545578d7e1cfc26792c90aad4da6950933da67a4ca29afc503254943a627284df21d14d1602e86cd066223f647e92a0a67f03740145333a77e1b3419888fca663489c95452e3a4564b3295ec499251f190412950db8d9e496a480c629047923fe0869331052123f64378823052123ee16b82bd21b523d636d82ac91db1b2c95e48e980b64cca473c6c111d9231e34e93928df31be485d48c1841a4cfa45fc051273d22d63999368916701549a248b180c64d7a3e2c4b10f8922be0319382915b1dfc971485984ae4a3a07ac52f01e908be10e822e8483087c1204247843e091a134c25704d109be12b826e84db095c1364231843a08c2119c21d046508b610e822c898312bc26044c7895e131a124c21f0491091610f82448487087c121429584b20a52146c2590519134625884d085230964148428f84b20a3a05ac8590169210642c8840901b2164406480390b2200a424c8c11091226646088be90ef230444c484d918221da3fcc8c10ff11ec642687b0905b213441647dd909a1f723e3c84d0f8d1ebe45a87ae90db22d443647ef916a1fba3eac8b50fa91eb647387ac90ff239c43f487591ce21d23f1c8e70fc520ce47a8832908f23fc42347cb91fe1f2a3e4c8ff0f9121ee47f887a909724044254839920220e2447c8e9111d1f4647e87d08f4b23ec3d2467b918e19ea2ffc8b30bfd22ae45685fe915322bc2ff484b915217fa424c8b10bfd211e45585fe88cf212c2334845908e119a3e6c84908cd1f2e4228466816b1f3405a47ad8f9602d2005c7ad00151e963d2800a8f5f1ebc00547b18f62002a9dfc6cd00c6145c2674237844608da9dec6d909a94e1602e9384a68308349a053bb8c524bf2993c5db264d4d1e107932aa653018c9a352eb896e4ca2135c6a504d54b6625d92d8a543018c975529389724a4a94cc63d25310b4616892a089af01d426b526f80ea49ba11dc2230475058611381608617098418542ad84be0ab2155c25f055513f625c84fc846b088c11a423d844608f2143c25d050d0a1612e828485030974140428384ba0a0a154c25f05510e5613183948aef12ec2bb427f84ba09fa127c225049d09561128254849b0894126529180e64a42923c077248d4ee602e80631f794ede237846b08014ed62b585cea5ab06f401446718ce21c92476c2c111d9480e03584078db2499a1a0c4b70b82101a19ec49724050abe171806904be4b5436d833d06820aba9d9c3970339208e4268822a7270b5c9c9536f858a4dba157c2af27630f8423a52cd8dae1dca476c25906661cdc96647f191da1fc2450c5ff114216ca9d7c0a3275b003c09053ab84be0fbc36f82aaa6ab097c9aa531f8dba4c7a9d4c8b9112723fc44947798dbe0fbc3bc53a780ee49229d2c1590c29131625784c485270964149536f84b21b049b753a382560232158c07304be0ff4158524184be49022ebc2590bad4e862ff88a1914223d4456524187da49029cfc6c126894e7605d8614a73701c492553998d3e1aec39b86eca72f04d404653558dbe4d52467c7c7119e1bb29cac8cf0f8d4e4e39d86ec8b974b6c04445c78b96171a9b3c07526cd4e462c68614a71f1b4c26cc4b700d613629c6c4b700ee1362469c8fd11a51f5e47d87d691bb23a446e536986321a8c2849368903f015c0f58153103d4e2e40c837ca6db081c9b6481f87ae16b440f9346a587096496153898416010c05448439202210c233534584b20afc9a247118df61c429c3c6ad01210e761ce857f02ed4e163628523099d4e0e1e59346a703082c9bfc04301494df63a28774a6f7097c92045a18b2a17aa2cec59d0c0616829bcc4cf26ef04343ed886a846f18b411b53758da21bc29b9c46f068d4b0e148838110334b0c40c5371892212923f4c8fb0fd14dbe1e58292a6db17141f881e0a6d70eec2ca8764875b0eb423a409384b2024a9b4c6fb0e254d9e369926ea6cb1a2c3468028a6c70f8c23a5361865e04829afc4b107ae1f149a3933da67a21b22e3c5c70c294a2e25b86d125154d7636a86f4a6b71d2423a53598da61bba1fac3f507f211d2476c84d11d94d5e12f82aea5e3096402a80938d964bc2048c6fd0e31000604880010125)) (q (ReplayFast.packedGroup 6 0x71c12755a18a4e1edc451559f8c86071c128559d89320754126559b8c3a562c443864cab3314f431a95978c3a562cacac8870c9d564e4028650ab23183c30585d2ab1f091cac6c8050c9955a62ee9568ab1712040668230ab1318dc5dd5587a2b63d6c271917eab0b1a24345868d0eca4c040144f3189be13b47985583853a1012ac0c6ff09f955fe04b814caafb4a4c30a557b8c5e1e72abcc62f23d155de35b8286aaeb18bc545557385320bc21a7c43f053a0bc21a5c34f08d60d2aab8c189046d55be2b4884aaadb0a5c202556ba54615da66fc4250832337aab4c1890b31559e14b9565a76e0d22ab1c6291515558643f880aaabf18fc2ef8664aa8f189caa3555d8eb25532aadc493244555663d08f02aaaf01bc154555589ba492420055538dd21e32aa8d5330f19553e21e92eeaa9b11f413384290751552e0c38234aa93124c91054838d66520c38c55478f421e72aa2c2990546113a3a5c74b0aed550e0849514aa83115c1ec54c18c4a5302a9fc6d70e5154f630c864890ef0a04417c6b70d6a1e7a2fec3a5105e20d442188770bfa1612a9dc1630b0554e627c8510aa6f179ca9ac63f0cd154ce41b88f8aa630a8c988552f8922500aa96c43b094954ae32488f7913223daa94c27107160efaa92c0e52a49549e13883beaa4b037c014552384e20bc2a90c3890785547e41b889aaa3b0a741ff551b8c4e1e6aa8cc4f90a15545e314823b23d2011c070817900515456246863b03721dac12483db2a2720f440455118bbe19aaa87c6db05555436037834caa1715bc0b05509854604541a355079006226aa82c85711f1540e31494aeaa030c94a7fc6b5050953f62238099042d53ee13894f729f31e4c19354f784e20f02a7ac56b0ba153ce0739236a9e318fc2ef8666a9df13e429454ed831e0f0aa75c06f005153a62af866aa9730ba4a5c54e7a4be14a2a72c64123f5531e24d94c6a9b31b7426a54aba95634c4a6c8d9d0c4e1e8429594d527e212ac2418d872982365427c8bdf29ca042466d54e59ade49846d154d9a9b2538e3d084aaa9b315e4313852b0906124c24a8d871ade36545ef8cdb09f21e843cd879d02121d4c384926129b2368aa70d2a30ec9498631e81b90996498412454df82d608ba382c6870ddd030619480c10e0a13f2a6ec46f064d536e0ca91e8997b333c25e8cbca9b318fc33385df1ade36546c38d9d15fa13e430f84bd0a1621f444a858902c605b48f48b76a9af132c8ce54d5892612aa2c5c58b0c29534e31491e8a9a306b41ed54cf8c12165aa60c63f29815336a5d850ca99711f430f80d5299305d411954c7822e4a3aa62c5e10c4a199aa61c447095953062ed8666a97f045c1a654bd8daa0aaaa5dc87f100152e602280a8a96f10ac68354b58142051aa59c6dd09b152c627e8614a95f039c44154ad8ffa1fd2a55c7a1294d52560259494a953124421a84a4a94f124425554a5809609faa51c7a1095952860d18767080540d614b83469e4f04246014f0580ea49a2781c491087a12a2030d0351e0a018c0308f029e0b40d4793805f1e0940d6029805500ae40d2a4fc6ab2869503e0fe930e8f9b011414147ad859250d227dc051025e02221eac1f12866204400043d182aa0804023940e861f095c25887bf0f7a49dc39792b525624ca426784d106260c3c1ea83d103661f343d484fb0f5947de03691f6a93b1b34148549ba86a04d4968549982ae0e52a4bc06f280d205e2ca8816a92b05640cb5493806204d4968946ea92304d4000548f8d821a8439f86eca91b01c4203548b829e290a9f0c57f27c15226921805504b200cc34f87a9098a130c27d861f0a52521e3db88a891eb01bc47a5485808e067c90e933ea9071a3c3b25481835e1ea2a3fc7bd0e5e22faa3ec0750ba5229645285b2a8af012ca2b53b38d564ecaa3dc64304a551e60068284a8ef1d241ca547580e60fb49ab547380961adc1de8284a8e319840a38560a8df1a84a1a538d8db64e32a36c6bf09d200c43509462a8d70c2c23a54698066023aa33c68f0cfe1d92a32c6a10d761cdca0e9434a74700b402893a2a4830b749205463919e0232a30c5bd0b721852a2fc69f28b5517635592b1061a1deaa2dc4c50986187c2b494598a2221fc45445d78d8e175aa2bc2eb0d6251561db8284a8a71b1c459544d87365132a28c07524e1513e35584c2a89b1aa413652cb8d564b2a09bc6c5005a04dc28a92c6a8970e2420154498da64baaa23c08d25b60a42a22c6d30de9510e37082aca8831b1402b802d0a2a04dc267943f90ce022aa1ec73f09ca1bb2a1dc205255d50e626f9332a86f140c616536180ca04fc05b9360a86b00dc18a92b0a86700f41cc826ca863017c1e58292a85f170c9e248ab912a22aaa16c6b7050950ae36a9334a8530e2424b8402a84f18042e954258cfa0a0aa11c18f23e950860e08160a83f0b041988bf6a83b49dc46586ec8aaf145c2ab541b862a140c64154198c121992a0bc0630d9a175aa0ad357055a0a1419e8282a82711ac1945411808a09faa07c59503394cde01f86a10dda232c93b92b1061a4cda9d9c03f098a09b42bc93b2a1d31b04874540d8d820b1c148540b90760f6a9f1c72f26c24ca400f93e2a8131b3403183330a2a23f29b0c6cd00c61cbc9b08290a80f0d0ca02c6db24ad23d61a188f4a1e3) (q (ReplayFast.packedGroup 6 0x375418c8eb30a122f9c04e8a54905711cc2368713069a0cbc481802b1056574c62b86a52562204c4148dd306fa1cec3998edd1bee512476180572936138c7594dd388e611b4ae7834c905711cc236871306920d344818329045208944158c6b8252047a415c04b065e00ac1128c6b1ba61ccc7408df506320df4413882b11a6136c45a80891c4a07a40f581f11c7a3a7c74ac3ed265d37d66f584e31be93a06399808d0f7e1ef43e09243256a20a41be83191bd6377c35193e11bf257446f982e12855374e6fb8eb3063214245f38277052e0b746328c7108263a9a635c0571bea374c6358ec29beb31ac6f64dd38e660c641be882711a622d47548c6b8dc24baa62bd5d31bca3a0c09a873306fa209c46988b51cf5231e113822503d207c40f58e791c6a0fb40ee4713918e1c4c72449838c6e563a49ad39501191c4e38988c7126a0accaf482cb059a0ab436a8dd0926b24d44638e692ba61ccc13588131052257c1148225024e38024b5d5f9028d24d638984730652240c4638e692ba6181c30686130c2247940158de51b721a9416592b1101e1cbc49a896b1bce01542eb496b8df61ccc6f286a500560b2c95892771196203c12b8013002a11c44b58df30daa0b946f48deb095e260c3d387430d321abc6fc83c1073631aa4c1c6c30d8a37ec6f6928b1be125ae35d86ed09de37aa49ac473065208a411295fd17c11c4e3898de2924308a411295e28e27240c2398329118e39a439986fb2ba608a41128921126a1a94135881311aa20a445a871312de257caf18e0892bf0cd4096837c926b08a41128e7b0a12315c5f38335013a04747014921924224d473d492185660b3415a8c8f0a123abc4908e8a924b049c93d48c7918e39a2490c6d50559231e481804b008a00ac23983290df61ccc46389251bd636e46ef86a31242379c15686b90daa37cc16c95cc92430afc49049258632249449ac509191d249618c8dc9124a3a2c15686e10daa3aa475784e905b22f92492c333057e2f82463c7330096011401582b304ee249418c89351b92389409a88c71d160ccc363805506fa206414848c785660b741708e9f1d5e07c435d895f118e4e54a48495f88da11c42748ea91d5a491c92486e124de170420149358632088c28486a3116a315c5908c6511ae0ccc43184c3098e05d47108dbd05c213bc716492585661ccc37d804b008a00ac6f58db91bbe1a8c4908de705c237cc35d95cc924308a411283330d8e0154148881d1042237426d87251be2049c6ee852309f637b40f584d71bc1240e2398329044e11b411495ed1206097413295ef005212dc49089250632575c6fb8deb1bda379caea8349066637cc1768db909c625fa492c4b708e6088c2368df51dc23ac4760893506923a54199898301aa249249ac6c500720acc16f82e11ba63b6c09a84e300ae023439b9395270524867338473065208a4113890304ba00a413295ed08da575c1a48934920757b42398329044e11b411495d312d6257c1a6834904be00a448189211bee1ccc4b949218a12394a481d5d3044624846fa8e811d62033c28189032b923b3476d81432bb60b2c6e9495faba6089c114895f2bfe24d47708e8106663a5412f80290d1657241568edb0566576a49ac95f045208940938227045257ec12f8935005157fe4af8229044a37dcafec335024e3772ae9d5fd2ba637d2afec31506323a02afdd5fb066a0cc474b55fb8c26183430386111c0a0ccc93d55f98452089409355f79d160cc470455ef844e08a4af755f589be270aaf9c229044a049c919832f0252511aaf8d2db011957be141825d0d0600a2af6c227045257ac01495e18d165782af5c68d0d261c9a4b6c489094125ae113822912d625b4014496f92de14142808dea92df37bc2848eaa926b08944b7896d126a042470485091bb957a6af482b505963712af4ce77057e370aaf3d5e7059a0b0473b55e79cfe0ad474955e5828648caaf1c143023957863488726abb73ac43558315007212dc760894505ce374c27195daab9312dc76095c91d61577e16695dda83a2162aedc0572935576618b873b12e5575e34184b72bae0c644b685091cf63aa414182df05c2372475784e912cd575e11382231bd637b46f286a305060acc16e82df05c237a46dc8df3006613bc02b873b0d7e1bb446588cd2486136c262808f0af207a40f881991bbd57566fb8df50d3a11cc194822708da08a46f383490666257c18b8de504ba00a46f584b71bda018c27088e692bf089c114895f12ba00a2ae9c3171bc9574612f82270452574415982d91b72011401486830505574611482271bd61aec12f95cd005212dc3418ded050613849c282df0dda37746dc88cd0066015c26d808d2b9f04a491955cd9bd600ac022804b1b72377c277939f0dda15fc4668df909b61adcae581f11bd20b7414055cb8452089400084fb0252047c6ee55c989c2259aae3c1ab04854a7e315929e85030ee414055c581aa08c2ae1c297087e0be2429c52f0c36035411894bb2b5d20f624283d9094220f442955c18e061852adfc26104be0d1aadec62d2b7702fc30a55b98c3a537aadbd237008e55e2adac1d103ae00a2ad9c3bd2aed56c6183834cab5f186ca9c55ad8eba1d8434c55ab8932190c0ec8250ab5318cc6a955a78d1219f43b255a58932071412655a38c86) (ReplayFast.packedGroup 6 0x576c16c84b7005220b437e8719061a09cc9b295ed0f7e1f0492188292bea292439f8eab1daa4f843c98ed0949329241be8149065e57e29b2d3c91d9120b65208dbf2bb64d9439f882d1d5a140c6af482d9b7e576c52093650e7e20b2aaacedb1c794d967648ecf1d561cdc9b24a419b7e576c16c9555280e3924a37946514822054af184db0e7e57b47675555805a0b6411482250d7e015c963949320b204dc28b8e831c0657cc09383431ced501e16c86e50c26183430386112782524ca32805500a2014c7618e8d1c1638fc47a940707da0bea4b4cea928da39ea389c02d2bb60b643728229044a55547548eab0d7e4b1c09b85171d6638243898968aaab00b4aaa8ebb0d7e015c49a555584ba089c111822926be140c8788865138630b45aa86bf0f8e00a413b9491009633c40b58e2694830b64a49946500aa014476c8e910e86383a416c4b7005a0b64113822904ba00a402593651d663894aaa8e3d00a620ac3de872f0bae3a2c6df95db05b220b475b87831d3e0b740a78a40aaab089c2368471044a3b6c10385c32aaa079a9b2c4b7005a0b649b288cb119a490c26d95f526be524441581e91db639029b2d39927061ae435e93651dc957d6113822904ba00a40258e2926be3892af6c02d29224e8c04681e900aa014c76d8e370e8637faaf1c2d9062a51bca498813102a0144029882909b60df4a48832f03d23b6cafc8dfea5db578c6fc8de50d4200c4ae584db119a1bb435d86bd1bee4bb42e092c8ab97572c04681e900a657b26fcc2d92bc612dc113822904ba1ad40148deb0056012c6ef8df92b9620ac0f495ed9db637826fcc7bf09b6490c46693e127324e0c6fc8df70d7a1b0437e8dfb1bce1d1496f55e39bda1afc02b8deb006624d649a9382abb704ec09a8deeabaf04d46f155d59bca37b4a36c05728d9574604680571cad573e919847308da11c41a695cd1482297cafd86e124ae492493785c108060b7421d832514fa0d5452955cd825e04d46ee55c9829e48caa1fc06311cd4dde058812d0a464ddaa15c6d724b54d962e0924aa66b0b34a3747798b821de2976c2d91bf63a1ca49946500aa01447728e9b0e86385a945d28b0db61b5c74d528b9dca1b7c74b5245a5da0a42774c05709a13b9e11382230096066274ece9d24b63b8a74ece9d0f263ba274ec6b30e8a1e4c7738e9d23cb1bf496f4ee18f8a07aca1f4edb844e08942e181de9d9b09e41924ec18a0657d2758c22704524d92740c47308da08a411286cf0daa0d240934d5d8c0e18446ae8cf11beb1d8c2cf4db18d5a1bba52ac22708da11c411281df03ce081c20049038272140c52a40b38166399a416c5c1249120ae02981eb01111f56058812d01b10dfe33084aa816711cc194890301660dfc6df87d51ca6010c18c8509105614242038c831c4e13844168e2c9b4f0bbc37b482b880e320c4158c8d9cae13847314ac39586315e04e8a550272396a561c82b190601141118b2100562f9caf388f518ae2b0c0b5816d098e21943d986eb04de39fa62bc09b1ef22952415c0450086315c367882b2669315e1118b210c0e11c430883c50b3e31940ba8c889057088c5908043008a11c404f82ef15860efc0b58c648fab00ac6dc8045008637acae98de518ae37cc3ea8ddf1bca37ac30384710c2237e41e2859f1055315e351873b059a216493b88cb080e37b427086bf0dd90dfe1bf8de291a3015c1148225024e0d0c6f3869d857e1b34af9437f8166240c0158473065204d44688c5700ae0dfc34e8e112bf20d0c74982bf0d9a57cc467c4e31d5d1a7602b873b0d3a0b6427486bf28c50dfe4678eaf026a138c1bf48cf8e761a7416c84e90d7e233c9d14c57880e0c6462b8ebe98d70fb47504c579d5214242778c8292d33abc74582d900aa1b04af948d989e2523475f48d78cc2156a468c0b3105b181c3cf87d58d5e4aa23a1c229044a1c4e1a1812686ff1424922426b88e218449aa8c6a8167240c009801508e60ca4309860d08da181c238861123ca1c4c1a4826b05660dfc16582d905aa1f540598e831dba1d0c75347d588e218446f28df31bd21d0e35886d526aa3232059c6070c26240c306861123ca11cc2368713069209ac159837f05960b6416a834d0056004c00a8329026a1d0c73180b30a12512475440b38daa0c6452a80b31cf63aa4358944481670c641128b8b04462c84399821b0d4622d446b88d90faa218c41684c70166499c6d847438e863abc35188b50a12138c46b886309851d0e36284b106321bec36a8c571cf23a7c35886a3116a142434c88d112d21d0c3d34c578daa11c4308929126aa315c3588c8d8d3231ae140875098af183426486110bb239ec71a8e870a1225be2d68c8a86ff25bc6dc83191b4e11cc194890308da1c4c1a68e690e6600ac10d8223045208946e486a3116a142446b88d916422e2c3ea8863105a131c08f80b38c4203dc197812901b20dfc64380b3091211ec31e8247100e1ff4423857d045d25be2398329120611b4389834d1cd21ccc02295d318ae050c4b78c8c98af08a4112847308da1c4c08f834c905715fc1cf8c6684d711cc2368713069a0cbc4818329045208944158c6b0056315c399826b1b7201146f595d31bca1a8c1be92b11ba749dc413426b8e660c641be882711a649dc45a826b1b92011473d4c579bee)))) (q (q (ReplayFast.packedGroup 6 0x33c26edc2d506fe576c389936510ba015c02a8e8d1cfa0b84a4549c1862a0c341bf95db0e264d9442e89c100ae01540298e8d1cfa38fc17095ef2522012c7508e2705aa07c400049c1862a00b41bf95db0e264d9442e808d01160afc16a89c11d1a39f4750929128ae38fc0f58e2693830dac16a837f2bb6376c2aa888b256a133c36289c09bb70b5428a89c1862a0c34389837f26ca21740599387138235767418ea728ae38ba4e0c16304462d540b6816b1ab921761138223045208946f98dd11d963afc01695db09ce12c402b93c910ba0c5473f825d1d5e2d544e089c3019200a40258e2d19e21efc046808b057e0b540f481eb1d26376c7524cf1a4861ea40b484c090bb37cc6e88ecb1d7e576c9e4805709ce00b411382230452501c73f825d1d5e2d5464189c30052012c13c8e2d19e205ac0ba808b10ba1302a03d3c900ae139c0168229044a0b2c09b808d29363b743df866f0fa21f5470895f3024e0d0c74953c98a063aba9b2c71324e2398a976c08d25b6175a2e5c0550b96175a965c02d25da3a3c7458e77293e48ec96552ed805a015404687bf0f7a49dc39785d71d06527c75952e59d1e3a2ca0d8e76a5bb0c546415263828e28f21bfc71306fe398a76cc2270446012c1db820d032d3b5616a8ea49bb73a54721437f816611cc356837f064a1bbc75882730ded37666f38e971d1a4ddc7024bfd869257e252ac02d006637aa1bfcbfd2bae09ac05986ad08e611b41bf934f069125ae72984e31cad0dfe13580b317fa1ab46ec896b2bf211b46ed8a5f26b211b452a837f0ac53b4617586f69bb357e40a38a6994d237645288359150937661aa836314b129a65268dd914d1376eafd86d5055a0b942524dd986de29726ebcde51d0639f409a8dcf8d8a4b1a6e3c2cb05aa39e26e1c6ad0e0a1c625fec26b1b722ff40594c5b918a175a5fecdc91baa1ab4239846d0c0e18446e186f31b8a0d241998dc705d60a04a2b8dd71b7a167c2bf8c5b199e0dac5fe4dc79b8e376c3c98dd71b621b443c08dd88de71b543794dc39baa36c46e186b90daa1b4c6e295e91b960ccc031949f194b2314148426b994a09aa52acebd09c63ab2416c031005a379240fc2cb293d09ae059881f0e2637cc6e88eaf005a04d4135882d1cfe527c355881509b62954a4d93a300aa38443a18e9294ab138c2038ebe905b374413586b5105a496c35c86d90db64b74749808d0f7a57cc52a4c6b809656ca52ac72f11663842135c6fd05660afc16582d51d2639fc752825f0db61ad4af7826b002a1a6240fc0b30e2611cc19286b5105a31ac6528df31dae04d401684071d7e015c92d86b91d621b5c36d804b1dbe3a4c71682bf103e023472187bd14aa4ad42d18ee8994b436c0594c6b8e2602cc86d8dd0959b09cc378482d880e20b49548dd0905b20b427192a91d7d20b69548eae8e271c4c416898d880e263427784e9186d290652084ef09e23aaa520cdcd09d63722416c713105a290427784e91bd63aa4734898905b21cdc73d8e09062a51bc6e9895e94933b445844a41905a1c4c6dc8dd51b861cdc18a82cd28de204c414895f1b7626244c6cdcb09c23722416c71308e611b44168dd51b921cdc2708dcb1b9e26246dd834d066a263415982c1288637124c6c229044e097425b8029009636f41118c03166609dc652817502d6333c56685dd24d120b6114822704ba0b6427784e91bd63acc7548737096e00a4416898988e611b41148225024e498c975482d8096389409a802d1d6611cc111846d069a38240588051066a26346018b33131209dc652816702d61ea43df80888e2736fc16c8713105a2904016813514923b546358057011a136c4668ed8a58b4e649c28e089db339a49cc8e529dab29246df82d91cbe11cc2368229044a573c93386e10692049c0a34df99c2638bc72288bf02a607ac74b81bb0792495a6f8ced927323ab26d7c05100a6383c9378dfe98d704d4016822705b208947618ea927321a7c46588cd2486136c2629491011a15e40f4805500a63b9c7468e3f1c4e07740f88c6a94931c4c4168a491b7e290409a802d01660b64203925b0d721b6c74680552be60234a3f8e0a986f101c7544a499b7e1c4c4168a41026a00b416c86bf00ae02343de92b51dd2168c5248ead044e08949718eb70f061f1474f92e51c7929266df8713105a290409a82d9005a1afc9638057011a1ef495a8ee90c721efc921852b0d3e1314261861f0ad213fc5248e5f28e239ca524c71b043608a411280f7024e57cc2948343110a36bc4234a4185b202cc3848df11bd600cc61b8df7080e29045248ded0d7e015c9628ee8986f02cc39b8a411bf12926019852b080e290461b8dec905b1c4c2958dbf05b202cc384882d0e6e29246f28df70062101c6f686bf00ae290404687bd256a3ba46f58c3780ae1afc6d482d904364b1c04686390f7e23449218ddd0a3a517a524c82d0e6e36fc16c8a49280e015ca498e489493101c734482d9b7e0b64372882d005a04d45249407186e3b4692c82f494931afc02b946d011a136c46693831cf520b616c8df11bca1a84018882d2baa290609492332b9920b616c84071bee573c35d81290dda4e54ae547139b7e0b6405995db0e2637c46f7873f25d91c4e6df8a41105a1c4c39f8e5a905b08a41138a4101661ad412e8dbf005a) (q (ReplayFast.packedGroup 6 0x183430386111bda0c549e0426b88e60a0472d80b308da0d1c42e826b2bf61c4c445888d266a2054431935f2bed223670883311d25222e73b83311c051c4e37e935084d721742368473068e19cc140832504d61a344ae831524ce39f2135ce5b10ba04e42368473068e19cc14083250116089c114888b04d600a438995e7111a0c5473d84eb1cfd2236526809d17c11c4e309860d0c0e184438992711119222e72d885d027211b423983470ce60a04192808b044e088c114826b00522344445488d911a3a32468d5e70c261834303861124e24b94446c2b52781222e3e8809d17ed21762368473068e19cc1408e5b011637b46f38ddd1bca0ad409983310e261f5675892668e271c4c3e0ca6114c614b452f4713813a2fec5fb852d17f119ce1408e5b011611cc113846d045219cc38983470f82379c6ee8de5056a04cc28b833117f62614531809d00511f0623684730e260d1c14083251cb61f543e0850325ba04e473b93b91c061b3428b80b106624de23eac4df0f8339ec7048e8b062a145c1988c588e2719cc2398281064a396c0458de30e261f0427287d389be3aba3e0d5e70272088c3e087d1013a50dc72947d19512289406a8a528f83089c114802912ca0c54724471381661ab474086ee8d3b11cc2368bfc8ce711cc1408325016619c634186910e310dfe18a8e7a8503396c114822704ba022c022802904d6378c114822704ba01140148ec11ca509ae25b8e5681b7089c1148943128a00a206cc3250e31022e239846d045208941bf93650116373475d95db04d63b3c06c83491d1e049c19981491c1a148c53140d986fe022c6e693651d76015c52a95db1bde1c4c42e80d901b6416414084e31d550a06a4d86ab1d55036e1bf871326ca217436a826b08e611b417082ad2b920d3206cc05705660b2c16a90591d46515c94893551d5638a47208ed309c63b82045c0db14aa0364389837f26ca2174059808b0a5a19c42818ded050204da338cea900ae145428b8eb31c121bf4367872b06861a7474541378ce637b2045c0db26ca04dc6f684e706fe576c059871310ba022c35c86c524b637da045c057258e133c15f82cb05aa21bc6f38de51bd21f1ca2b92910116377c0f58de0826f036c06c871306fe4d9442e80b30a063aa42738671270e3acc09b82bf05960b5474587d11cf519c6389837f26ca217406c85030ce2036caed87c08fa33a7ca2b929116211f06239832504ba02cc389837f26ca2174356822704522a744f4814900523a04566467181661ce486d8eb281b703646dc85031b910366059871306fe4d9442e80db1b72372486d8670800b137c01c8555246a223400287d101b119c66e584df007204e411482251baa1ce428a86c526ee33c46dd888d1116049c92188db065e19c426144c1888a0bc206dd36501b6139c2768ea881b70dfcaed80b30e264d9442e86ad01b637b426082b3057e4d746f346738a2a37da260c05714aa37ac04687bf0f82490c44784c319e219bc6fb92c70503145c4688ddc81b70a0406d847304ca0c9464140db85020dfc389936510ba02cc30984730c1a181c30880db064a4f0426082b32bd2371c94893551c6a17644b78e8689831ab409b93c881b70a04016837f2bb602cc389936510ba1ab406d84c105660b841758e8d1d42015404687bf0f7a1f043e8872f10521f542eb8924898330b415f935d1d19036e1bf8281005a576c389936510ba015c339886910de490c3e887c70faa036c046808b05660afc16a81e91ab6145436484c10af205b477387d28d933acc3648e088fa7357471088f51bf919ce02b837f050200b4aed871326ca2174059867305aa023409b87bf0f821f4441487d50fa62496170825d044e08a449286fd0d9e4e1c395827304e20cbc0148999084a0dea3e9c37f01661c4c9b2885d0d5a290c0a48e810de11b2647a8e8a8ce7015c01686730fa61b244e08c0d2542133c9e68e8a981b145428b93eb124b184c239860d08da181c3088229044a0d244924b119d66389471e81eb28811b26a2b805710ca1f1c046808b057e2c440f48227044a38840f58e371d224db40ef8e9b0b461b247744b118ce62706356935c8fa7015c0168e9f13820afc7448b110f7e22340458c0d10be1f4c3ea8e0711ea3a9c678c7390a2a1552606c1e9044e3a7c11284c3098219bc2bc8ee91dce168c71181df03d638e2588d2430fa2130c3ea866f1c0e133c47a85151d4d270611482271d3e0974111808d17ce2c444aa87bf0052490c02582790982388c0ba8c0c8ce7015c15982e105d63a249df86cd2be6381a140c02d06fe576c059871326ca2174356830d062a27043df87bd0f82490c95a888f1bb633c49c3828105660bac75080570ce50a06af7804b1cf21ce42aa85151d423aa4713828127c23b1273cceb31aba3a9c9f082811dc533c6309860d0c0e18449e08e7900ae33c4172929126aa38d43e28e8699e3015caf48cf09bb727043de872f0f7e0c54016837f2bb602cc389936510ba1ab416a8ddb1d4a04dc33993c9a5523a0a678ce77277e1b34af98e028ce704dc2589243061a00b430982230c1a181c30893871d66130c33786730d4e4b1c771851718d649ec71795f31d2e0b846784ea5a4860c5418682231cfa3aa49c384af09863b0c33986a70bae3b147468c6b05c2389c678cb110192) (ReplayFast.packedGroup 6 0xaf47274beb97d6083c72f4c2fa46630b609f8004981b0104054496f864625ba3e9c7d31d7d2fae5f58bfd801a01040024bf9844e08a4348869300512fae5f582b317f201a437b95e697f30acc0544bf78b5a33125f5cbeb05661ad41418323000a019415992d697d72fac0a2800500d20acc37b88fe97d70acc0554be5865e2f925f3c0570066023496387bf0f7a148428e9243256a516c7744be58e5e0a4258dc1af0f792c461759444959b0afc19881ef079613ec96d828c958723149584a9d88e6088c11480ed01e201241934a5789c6133a529c145149f01040534a45844e08a412f80770051290e02380f2945f1aac01f92d12561289615c808c835f09643eb872f05220a340858675035e1e92510c5df09a9283e1988a60938304a409149b380e257e246cc4e711b126660068126930b4f2c261497f80de049a49aca41126a3aaa4aacecf0bae3a3a4a9d29912a347cc250494589de3ab2492cc2f17ee04245be45199206146428b8ec2924301dca2149078a3237da481c6130c1a181c3088e0d24f61454705455789ca155a47fce630582392a468c2bf05b23a4a447c225145e184c239860d08da181c308834d148a28f40848e0d24f657ec28a80771c152176aea8df29033374c1be47d196f204245f4426b86664e2c2eb40db800a378c09681351c0201946df40b3807e1aac42e949e811712945344005811602cc00280db013a157a06ccead1dae138475e40b3844e08a405986830d0a00a2059c0b30116036c2398227045209ac01486910fa20bb406c47d18452089c13580290d2202cc38c8de30452089c1358029096e3ac4059808b000a036c159847308da0c3419282df0fa220647548e8b111e0d2475989210666234470447d188e611b43e884b71d7e3a4c239846d06923b7449083331c2223462918986903312dc239846d11a20d2449095fb12fe13847468e0b1d864e4c39b881912bd2346758888f88e611b43e8d5e5068e0faa2aac05b11fd09ae059847304ba1a4c06c40db81b61bdc002808b08e609ac12e825f064a579c4a1837f0aaa0c54af2825f1bce11b4adf8ddd066225222aac68d04ba499c3e8895084d71554239808b04d6011419280db0dee223c6f18e53062a4cd4409882917ca323420389891cd2380439b895e911f01147244555811609ac02280db059a3922135c0db0452089c014826b0d06022c16082cd05ae155405447d189c239f22aaceb11c92392c727828508724d5a135c4b70dee254c09bcc8d1ca5036e37b8e62800b022c059826b000a04dc06d8ecb05ce4faa06dc08b04d6097c09b8eab044e08a42aa80db008a00a425b8ebb09c2254c16b8ea326aa02b49798ed281b704dc002855501163aac05986fd0c0e11cc308832511a2416416680db17ce010c5f284bd0e322fac359859e8aab022c135825f026e37bc05980050dfa11cc113822905c60b7c19288d10aaa00a434187188aab4164751822308e2010c04e8e29077e315c1cc8b1b019e293a09bc08b04d6097c2398227044611c41148de3027204dc15982e705c60b7c1928555096e00a4021809d013e0efc3e8888f09d60dfc7128a21141e05ac527488f9d5e39fc18a89028aab15547578e7f1d7e140c01c83150d564ac426f885da476130a2aac6130c1a181c308873f0d9215549af90f110ca1afc3d99335278115567548e7b0d7e0d0699a86a1283904de09b83410aaa1b2627284eb1d5115561a0813704d6001436d82ad065e378c09c871b0512155475486c90d7e0174058851726f11556114822704d6097c2aa8029000a23d46f181390a06052c4834555868204dc39f80b304d6022c00293eb11ea378c09c8473008a0c9442e850326be217c432888f0f66155499a8e030a2e39f21a0c137016609ac045825f000a4fac6f18473044e08a425b8029008a0c941a0885d26be21943d993351c912176022837f13322f921a0c73f09d60dfc4cc8bf0826f02cc135808b04be00149f588f51bc611cc11382291d5e140c09b84b70052011402183251cfe38b418a86ab158504de7088eaf1d7e137c28b8d5a800b022c13582270446217400282b305c60b7c1a081371bca37cc6fb8deb1bd200fc35084eb2732232c9219277098a09b41688579072e377c021819e826f022c135885d000a0acc17182df068211cc1929259128a04dc1bf828109d6249209bc08b04d6097c42e800508e60b7c19282b305c60d0492c81390166261404e813714ad251675f8e7f1dba3abc28a83150a06321a1a0cdef1d563b3c7658ea320b251942708ec91d760d043c18ed2800b396c045826b10ba251412f80b308e6089c2368229044a270435a8045050a3ac401482ad26ae0d3408f81292952001472985031bc5001625b895513660dd400249c1811609ac42e894508e60c9492c8137190e2fa44cc85031bca0b346f949999d5e0b3473d4137826e26642818c8309be13ac75f49999d5214547594985844e08a43388028928b0c344b7894511a125be02295ee928b0dfc4a284eb12cb37cc18a8e7e928b251492c8280928b0dfc26489251bca37cc09b82cd185d249609c83150a0639fc74193ef19e123466f7831520b10dfe1bf8dea800b396c6f18e571cd2394c28a85030009217613586d501160b9c9f480b28ce739241648e4e84d709ac34e826b0ce6523472b42818c26))) (q (ReplayFast.packedGroup 6 0x6cc6f3802d011a136c4668b1a836719cc002809300de042c19c888d06fe2954002804f01b619cc04687bd0e5e50341998005009e19cc36080db011a1ef43978293256a1efc239846d00de0d2403680f700f6086c1128ec31c8a36d425892c709a218e42d381b30246053c29594891d650dfe002804f01b637cc7498edd005a4bb2085c339111a024c73386fd000a01b40378339009e036c33986d7021637b47468e3f005a02343de872f281a237c197953f1d8d042e33980db000a013c19c809300de01b473386fd06fe1b5c3a8942b02151d4635f80f70ce600b404692c70f7e1ef439792b50ea238dc969940c8ea31afc2688639096214ac73386fd0e3619cc10d87c50b4e1d44a069329065e06cca9f8db729123ada3a8c71b1cce4a2c92d46d79d7e37cc7498e43005a1b34458808d1dbe1ef45f2953e86ff399c37e8005012601b403783390ce61b5c3a8837f1d7e3a4c72188b12a7e3b7a1bfc33901261b5c002804f01b619cc3e886730672024c36b87511cce1bf4002806d00de0faca9f837f1d1a38fc46f8ec686ff0014049806d00de013c06d867306fe1cfc7478e4111623b4a3a8c00500de013c19781150ea23afc746885d28191d46002804f01b61d446f98e93005a1b34a234751800a013c06d87510e7e2a3242ec005009e036c3e8c82109b6295404647519bde3a3c01695f128191b5e46c8ecb09d23aea1bfc673021600b41bf885d1d26390c4588ede86ff1ae4274808d0f7a136c95a88cd27060dfc71b8e4111da391a1bfc7c51d6d042e6f98de11bce37ec27488b081270ce40498ebf1c1619cc6f68e670fa24e8c3de872f27263a343ed8ded1c163b0c3e886732746136c46693991d51024e0858339000a013c06d867306fe13a435f80930dae00b404692c70f7a136c95a88cd10d61d449628e128ea301cc6ff871b0ea121ae00280731cce148c3a887db1c891d4635f804f09a2168c3e282892516399c35a800d003a11c4308894b10d60b7414283b917ce1d448f28ee497cf4b8c62b494ba516399c3c28e9c90d7496c75346d78d7e13a4339821b1b52377443587bf0f7a490c95a84cf09a21474290851714aa517c6f5409394aa11b4239834700f6001403c86bf09d2013c06d86731cce184c30686070c22089404687bd0e5e4ad426885a3129638142eb932924f60f240f080931c2e1b5c1f54093811a1ef439780931c1e081c703494b89d2001402780db0ce602343de872f08da11cc1a3867309d24e4c3968dd8919f1a7c261437f800a013c06d86731be63844016885d011a1ef4397837f1c8601cc749882d8d9a22ca1bfce111be6001419c807b03460dfc03c47d7865e0faa1bfc85d26ee3b7436d8281a4b6399a085c339000a013c06d867308e611b411292e1105a223404687bf0f7a49dc95a828109620dfc1978347054601cc14c810b1cfe37cc7088e4304ae526c18a80b10f5219bc5bc81b109a1042e25880db000a013c339882d011a1ef43eb92b50d7e13444678e031bca38d4058810b036206e44a587a4919f036c002804f0d4219cca3686bf0436524c39f8da91bba2f9c6f542819d7e0a0442c8e7c86ff00141bf807b05ea0a8406d804f0ce620b419c888d011a1ef495a88cf17d22594a3694930e6e37da5f4c3eb1ccd233e00280db009e19cc4168339111a02343df92771cfe37cca4f8eae911b217475f87d189de3aa21bfd2e1067219cc112837f10ba0a0470587d117c1217627488ce86ff19cc06d8339105a0dfc309860d00f64b84002804f0c0e184404687bd256a2234931885d12ca4f0242ec0db000a013c416808d0f7e49dc42e872106b2216476e485da5c2001402780db044a2174a4983150fa238424b2ce03270a3a0a446c82d17d22fec6eb831506b221723ecc523258d0dfe9708e670dfa1cac33e8090867301ec00280770fb20bd4236807108e60d1c02786731cce19dc19c8e931cee379c1bf8e8a8673001402783391dba3a0c6fb8eb306ff13bca494339905a4b84002804f01b6175c41084db011a2fdc19c8be106fe13bc4b247d988da0014038847300ee0d1c03a804f01b601ec73387d905f219dc339888d18b2384c7088e0527ba382262cc86b0f7a136c39788cd163622fca298edc96373a4c74b93991d1522363398a5517ee223427789451d1638f476c88bf1c4a208426d882a911b2fdc52a8df31c863a4c44680b116352fde70884ef1c112c6e0d78ed70f7a3b644158e2c94af38347208def1d1e21ac01680b106622c6a435d3a31bc51f66002846d00e211cc03b834701b601ec33987d92bf6498a3ecc46d000a01c42398077068e399c33bc6fd0db21caa339ce670566316433988d10fb225bc00280770566316433987d912de001464188d100de01cc239860d08da184416c8ebf1c863844435867718ae0d3476e85d91dbe0cd45fb486b9d7e148c76e87db8db6496a3ecc2d9059639fa339c6731b7d19de37e8c59056611c430888d10db6320ca3a82d905963afc7088e431cfe12c402b812f0d6a25bc0028df3003a003401680b125be0a141db83b91c5a1d440a993ab065e04343ec87db0f5221ac33b8a571d5d320e16c8ed498b30acc37b496f809225ba62bc47308da4eaca8693548fa71f4c7654beb839a08524b7c6b506460a0a339cc571c9601a45f582b3000a25bc3394c5797d6) (q (ReplayFast.packedGroup 6 0x49dc3f486e12492491c136926f0b460f240b381bb1c790dfe0f481eb2aa90d0e25b86731cce088c1148a4525f203cc7458141061a0c8c3608e091cf622cc01888c510b10ce612e80490051042e731809300f6399c08584b70686042c049833906fe0e042648c3686ff024c0858339070212dc339837f148a011c0248eb30e6e1f44094812f246638221bfc09302160dfc19c83810ce63a2c1fe80551c1204bc04695fb0ea10e06339800d009e01dc03892f902520234745947f1c110ce608580930ce6399c239822308da08a41ea8339001a013c03883470cee4be40798129061a0c8c0468a2f11161d4219cc3d506fe042c0498e6707020ce474780550f4d0ce6239846d0cee0ce41a347a78d8219cc733847308da19dcaf9834687030f5434f837f012619cc1fe95fb070201443a88779825e02323a8c7bd09b61cbc466940d16350e06702838100aa239a1fec07b01ee48cc1c0812902821aec39b8e8f00aa24d21eac37f021612dc0498077148a011c1fe8129025e0f549198dfc87ab4e3409484b7148a012437080770d3e19cc097838107aa1aec39b88cb119a4e7c93b84db1022023c9198dae8e8704bc70643fd8ce6042c25b8a450126011c024869f111a01dc1bf83fd0f7a1cbc3f4840700ee12dc5228049008e01ec239846d0e860d34490924705f60fb43708daf00ee4e646fc85a324911d0e07b83d487fb12dc522804700921a7c44686e100ee02340288daf0e860f569cc83818c261834303861124f60ce4767437f8216024c339875106fe003402380490f4e04ec39f83fd0e861f4434f888d27324e0c7418e2f0d7a0f547728ea707de4c14197877910be219441487c70f660e04000826d093e07a493a4779a7324f8477187791be1223600688cb119a490c93b84db098a0234000805303d2204470d8edb1c55204642e88c68fa3089473d8e250d423acc35d86ed1196233493b84db05a200044158e9f03d23a5471e43fd8e7e04ec0248047096e19cc73383fd1cf6389470486a100a202343df84db24ee233413686ed073e1af435d8eb51d6e1f4475943fd8e7e04ec02480470a5612dc03d86731cce088c1fe814d01e20c3444687bf09b649dc466885927324e0c70f86bd27c22042446c08d00a238021fec22510ca490c3e388cb011a00049c1805100a607a435e8dff1c2e0ff4997485d82e209b2408ce831d0e3a143e8c6fd0e8a1acc96f47a782760dfc0068751021619cc3d3808d0002015402981e91c6e3b6c74847a781260dfc024804700261d44085867309b623343d387d109b623343df9243096e19cc7338e8b1636388439f86fd0db24f849c18e990d7a1acc74d87450d311f4633984db119a523a3d3ce7b1cee1a7c39f86c10dd90dfe08584b7148a1d440498673044608a407992f9061a04a41bf8859102a136c046879180aa392a1bfd2f90252399c114822301e60c8c25b8a450ce639dc02a808d0f7a1cbc45f837f28191d4608584b7012601ec7338343805600cc018802f148a0d0a1bfc37f065e26ca1a1ce7b1c4a1ad44b78323050e0edc17c410b8126399c0858343005600cc018822304521b5e07983231cf50d0e111822906861b5c09480ec8daf1d441a187910ce6015c04687bf24ee490c73380c5044608a4079830d0646216436b8e7a8f2319cc733822304523aec97c814101e6382c186832300a239f4046881110b11d461a1867302761d443df95d08ea304ec06286731cce184c111860d0c0e1844114924324ee394c079830d0646216436b93c08687399c37e87510092011c0068673061a03941a1927710b239221a1c343044e08943df8869011a023c09781e91cae1afc26885a32466077c6fe81eb1bfd0d0e114822500ae01540288e8d1c160d0c08e47518092011c06286730446089407881290ea21efc046800100ae015402981e91d52389c73e8e8d1c7e1a7c1ea8e951d411d463398e6724ee1d447128e7b0d4209b438c839f0d663ad23a8d2431cce1b5c71393e11d8a1acc38c46d78d3e12bc339821b00ae1afc04692c70f7a136c95a88cd09a21f443c787911b5a095c3d3410b8126042c09486130c1a181c308812f02761b5c3a8927b0f8b4be400692328ea31afc33982230e6e1d4497c80f1005601241868e7b0d4257723a8c6bf00ae0314339821b044a00cc9cc88cb1192490c95a84cf09a2147c28d92f928be003497b8daa8daf19cc1118ec325f203c401580491d520c3473e939924f22162085c0930ce6089c111822502161d4436b8ec31d524e6434f88cb119a490c26d84c5011a00042bc804f00a607a471f81dd07da3a840f893431c4d1b5e3398e67044608a402b86bf258e02343df87bd09b6490c93b92b5119a13443e2885d0dae2164435c30d01e51f4631c86bf0d3e50f43e884c290bb36d431c86bf018a19cc10d80491d663a0c34f944f287a1f4627c945a8f8b19cc73387370a4614549cc946d0f8a01244b447c5844608a41bf80ed01e6050419190588ea319cc7338223045200ac01980310dae1cdc0d989688daf088c11481b31d050dfe11182290366380a19cc141246506ce19180f28217042c0498e6900aa19cc11182290e6e175c1358821061a136c046802b01e5042e04986731cce088c1148e8d1d2e1cdca368e770646012407940938ce6001406d804f0672024c037810b111a) (ReplayFast.packedGroup 6 0x1c8e3118722903f039caa548118352194a3f4c6330c3a19323ecd29504891f5631d81ab04891f4624b90348f67071424c83fe8f4f11bc3c8c271064d1d461a4834d016e53aa3a1d4dd07811c8e067823087bf0124191828687bb0f7c22e83dc8de71bec39146d78c7215a4ad085b08d93055ca3b469d80aa5032337d24324ee4eca309c03f0d56131228fc06702aa07f40f14339844e08a419c45198b821dda28bc06d024d0ff622382f087ab0194616408b87aa022c0358bfd0fa90fae0d48e3081270294053820f05e5022e0498dbf07fa2ff404583eb08e2395c72d85190a2e30bc7004519844e08a44e289c9005111c63648ebb09c23aaa1f5c08b07fa19cc239846d044a01a4032834708e23aec70581330d920faa238c0651c0219cc1fe808b08da01a42398065068e2ff41118229044a11c449283eb012e03b406d447189c2139475543eb924a025c0d9ca3314bd022e5fe83fd011611cc23683eb036600140348065068e11c40328e0088e301a409b8e4b283e0cc404b8a5e87fb022c731421b80c61eca085c6cd00c61cbc922408b9cce1ab49a78e670d5a4aa4339847308da0d2410d83d500ca57ec085808b07fa036c2398a4d147a0bb4192408b81b611b418686f7012e0bbc045410b843600341ea82230452042c18683fd01d5042e10d800d009e0f541f5806502160ff604b86f6821719cc1fe8e67044608a4075832302150ff6309860d0c0e184474b8eb31d9e3b0ca1c927a821757ec239846d0692042c1fe84710502203c39785d712aa04cc70244719d5604cc70443fda0b204cc70143eb828a4be21eac0931b7d0a0601f86ab2561086e33980931cce0014140804107fa086a140ce670d5a3ac4377421b9b9637346ea8dc91b8a137ca04410b844a048c53185191206148c75d40938216024c4b541b382524be406d41498666263a049ce670686024a085ce6701261ab49ac8e670126042c0a48281043619cc75481b3000a036c027808d0f7a1cbc337860d0436181c30986111cce024c08581491d5206cc6f6828101b619cc002804f011a1efc93b881f27821ef439786ad0fb23b0c2eb86f31d1906ce3398e67044608a497c814101e604a4705832300a206cc73e41498436052472b41b3844608a423841498292042c33984b7148a06cc1ea923302521e4472984b7148a08a4113802904ba0fac019808d0f7a1cbc2eb948d0a3d0fae1f58e8a87ab12dc0858a4507aa01540288e0487ab11b425b810b148a11cc1a38229044e06cc014825d17f2052404986d30ce61cac1ea43eb844608a42388e76836705240498e67096e042c522867308e6088c2368229009e01c41a383eb03660f521f5c6d307d50f563a1851f07aa3aac4aa80332be1147e11182291d063acc238c86b145d0f5611182290e7221ac1358e77145e3a2a0a4c21b0216399c049807b0ce611cc236800501b600741ea851f148a01c4238834702924b849c395fb2596298c4838ddc8a3f19cc085821b000a036c1ea804f1cce024c03d8ded005a02343de872f0a3e19be0378e8d0bae436c761451f81b611cc2368e0b02921f647618519069a4fda238c6730216086c00280db07aa013c00e809300f611cc2368a4500ea01c41a3814914aa02343df86d708e2379c6f08ddd159a37a2238c47108da0ffc112851f1d1638dc70284af0a0602c44828a35290229e228fc69d0a3e38f43378dfe8daf001406d86731cce0bac9f5888e8d3b3a7c703866f8a06283a28fc46d08e2102c1e58acd07fe38242818a7887ab013c00e8ebb148a01d40388a568437086c52a821b006200cc73d8e670216088c11481b2850300c4019822304521b5c52a421b80ae042c3398e67044608a43d3828104364be40a080f302520c34191808d0f7a4ad44b28a2f1c124e14759421b85021e9c02b84c90216024c3398e670cde1d4410d8743011a1ef495a83d5120614649c28ece87ab015c339808d044608a443583d48437399c3a880c50ce6089403792f702521a7402b8673011a1ef495a87bf2486086c7678db31d564164362944f0d564b1c26884f90a3e516a3a8c2e112dd19be02b847308da08941a48751024604a404687bd0e5e19ba3a8c7d109921d0c96389030a321d44747474382761d0a140c0930d9e0a023ecc6cf0dfa11cc23692ad27d61b3c37e92ab00091f4636286cd1d2d1e9e733809321b6015c33980db011a1ef439786ad0f4e4d3c2648dd92bf652723d3c05701b602343de872f000a01bc337ce690bae392a267c6c50f4d0f563df87bd24ee4ad4267866f0d8a4ac4741410b9cce024c1ea810a8d3b39a428ac5151b9d0f5636a8db082170f540858e67012619cc86d800d1d163a34271802b1d2e1a743628e050f4f04bc3ec43d58216399c049867307aa0ff486d87a68f671b3447e47a7851200ac006869d0ea2382c70694091c251d4602a8289025e02343de872f256a175c4aa93bf1d850ff600680050d5a0ff21eac00d000a1ab41ea83fd9b621a1c38c80e50abd0f561ea84e309da3aea1eacea909ce3aaa1c0c6ab28650dfe1bf8a1302da288a1bfc17502e228321a1c6d31b61042e0069271012701ec3398473044611b4049810b1cc613a42778a41128a3aa41a1800d0056011c024898d1c4a39ec7598989069a1a847048051025e0cd4524837f0112172c3df87bd1d16))))) (q (q (q (ReplayFast.packedGroup 6 0x2b8c74c8aed100221fc1bc8d830c46386a5a7cddf15c7298c384827b1d3234ec31180cf169e3a745718b5f8f464a7a5a7cd431001298e09480a3169e09c45318e8b1c2d2d3e13d8b5f169e0de45b94b5f96be30b4384808b067a1e4c3b1875304f63a647558de7210e0ebc90084831d512d7e616879302522d7c61687090ec61d4c74c827b1bbe3aae6a58ae31a7635543108e9d019e152c40087ff10fe225428885f90b0930b6051827114aa30b2754c47b15da3a9e90a84a0985b30b413d8cb506ca3552745c04725fd3a063b58e238ad21f6631d87d895c72b8c7118b4e9c9f1e8c3ce4b69a95a07ea524c62114912bb623d8aed0c422da2051ce8b1d32028c13d8e4f0e12022c9f34e4f9d160c0474c80a304f630dc24b84509c4f18bcabc83bb0f3d388e0b68d4a95db11ec5b4822f0e4605b45764adb9c462b6c6134de18c4211ec524c16d045d0b562be8846814709ec0948e8b1c4e3a640518a49067a393c6df82d51bc2309a524c1291d16389c74c80a304f629246138ae31d02343a051c30101463a960328069068d3a8e13d8d569c4f3a2c234849b092e3a64524827b0252309c5718d0f1c4e2eda74cc27b18ae355a74bc1c92a613a2e13d8672876711bc1d983269b5b3784613843315c519ce6d68c2706ba32d21d5c3bd064608f213dc27b08821294220846908d653ec256427b98a23a8c74c8493060230dc38a87170e1210d4339920107560e3413d92bb254e4aca13dcea31d32124c1808c370e1219cc6788435088604a41a4866d04f601bc7458e96986f30dc193860707721e7a1d5c3ab063d3a8e9778e9884f70c0436a827b1b8d3a8613c8e6684f74aec9f5827b064d2b6e20e843315b51e663b087170f313a7e00b82a89d3b033c1164e27810206a420d901f1c4e3c3274dc60b01c2030a747ce8f10113a66628835d19b13a5e74b808115f53a5e78b9201059a0eac78440a39d16028a74ac4e11e95028e76680a29d270e241ff4e91810607e2747c7f703f10c7e18f84749d1b094403682529b6b36d41924e8b8082028a744c06703b93a1e23783249d0b01040524db18da236c2741c6df00de0ab2740c08108363c3273fc065014e003c08e4e7d8aee185215bc2b7059e0b0c82942b79e160adc78442c59cfa0b141618f169cfb41bc16d8f0a8e6342dc85c8731216939ee3908d929cf301949d74e2780ce028c13c8e269cef09e40c883be9cd3019c0f14e6780820c923a1c27b0e85392600881e29c8f0a941a44e4580d24d5a721c49323dd390603494049c7f010c1e34e3d83aa547271cc49b240138de07483249c6b068c1284bfd8c5a2ff2717c00d055138b62428417094138ae22890869c4f010c1df4e239c4610b420b8c1c9c472b6c20a8abe9c430e2c0aa83be9c3f11bc1e24e1b97f23642195c32b077d385e138832c9c2710e45f54dab97f2364a6bec54b1af9315e6d58ddf0f46315c6414e0ba69a1c8a6d5ce0b088a29220d0d20f03412d7e5b98dab16bd382e7058e118f46421a707c277077d38361bc8da49c1710646974e0983160efa703c47b0e45329602f8ca49c0b019403682129c0712246464e01a67617526ffc807048137f61318dd29bf71c2490d4df9860a11d26fbc1c325a937ce03280a69be309c41794def8bba15ac9904ded891e091a6f5c227071648026ecc11b1bb12f9e07e848f17cd36ce12980b71b6537a60bf81910051379e218841915b5379623783489bc7122421889510fa937862178431157d377e1b0837919ad37760d681f49bb711bc1e04dd9823200a26ebc17b005137561e083c300960a0a3fcc1f50ff221526e9c38b0051350e43f8bf91a85373e4b783c49b9b0dcc1b68bee9b8f0d246e3834c9b9742ac82c82bb20d5372690e93f908e92ea62448485175132b62438cac9b8f01bc9ab4dbb910647a4023877a995b12146564d79871a11d25b4cb690e4635e26dcc38d078936de23a921d060a1a626dac303024136ce128825300da04826d7c01f03c536b61b98361180136ae2a58da98ac242ca6aec069055133c6180808b240a0c92646c0ff0c7a091a641c37906da327262cc2790659315e739833c986f0c9c617c3ab08e930b61b083791492335c1388a5497fb065411e488d8c5a22325fcc5332a712fde2b6859697d3215c2504be78c76091a5f2c49908e92c6e1828706959b06e431d824494c709c43d383c4865711bc1954a5784e20bea52ac301064d29261b98c50948b12349304a418596526a2e5c2bf0b9528ce02a8acc8aaf04cc2ab4a2f844656f2429c48110a5288e30c8584941f1afca1e4a0d89d643c24e2c4eb21d11f4e319920688e311c43e9434f81320d3a4d9c56b2ad1263608a957e931314bcad7496b8c76571a415c02f105525a623f94de92cb056c9f2422180b64f6a05ac22101691f2611087c8917f120445f495580d6294a4a5c03f289d2516031949c926b01d476d4925807a4f82483c067281d241631694da92070b049c948fd896e4c7a392c495251d1bee29187330d8a0cd437d87248d93473c3bf8783227d0f7e35a83de876b0ed436448ed8c5e1e6a46cc4952b3d231e30d85470c9d22fe31195c49167188c25092152b8922c630e847f0c9a221cadc488f910656dc077488da3d2220c05b92508327064c11e488b831e1d8c1e1486b852e4c4242fc6212b15) (q (ReplayFast.packedGroup 6 0x522691d80f283070e2c0c1542187165082a40c6372b1a090aa3fd23b01d9164609781331e25162e2c8858aa8ef224c2c04dd7808e375aa38c25f05e151be3fe88bea8db45f48d084e91eb1519602183c4a8bf001430a545b80d601140534805900a0912a29c6372b1a0912a27cab908322aea775ceeb1f0a04d47894eeb827204ec7755445a496510e3448576a8830e2c0bd816094a301b40378e92949b29345284dd3a43a374c23a543d80d60532a0fc5c30bc537c62228df0a8370cd4198907094a3506c528941f17c5506e62a8bf506d22972889c3350662444a526d41b1499130613884c0a87318dc24494378c9e20141235433816e0104077542b891e260aa0fc35306ae28faa0ec60302c1503e31b84892b1d2936a078a4d06ce28f2a0dc36d06c20dcc5f045af8c6616ba53ac41f14e936be00b8daea81f0d541ad8a3a9c4309c47104a5186ba0d4c528540d803200340cf4241891e087c12042498c7606e4124540789122f7219bc1ab091e0cdaa02c329009653fa9c9c62b252e1e6a421c75927250f660d583379d761f52120d1f11072210c120833707b10f8623a83e1068d3a3e747896a8343088c0d04e8f83563a3a9fcc2390ec9068631781a0a7ef107c0fc49b38c5a26ca9f7c62d11054fae03681de823b047474c4e3784e638da9f4c0e927cf061411a474d87ee1d32764c00f1d914f96007800d023d047600f801902394f861ca84748e9b056c3a653dd888a09dc04f82f08e9b1d341ca5255891a49529edc47f27b54ee6abc8179277256929edc62129914f3610e821f16094b1e0df92c6804f36940138c510dd24f2e37b90c6832718b40748192a79308f4a398324a7831b3c9594e0d818a48da013c2b31c1a009a9dfc47707494ee6adb8dd8a75f1aa49585377a46e56dc447877b2b613b8e3b387888f671234697475785fe11f43e5474980f607e2013d3af1aae1eccabd88ed0c5e028c09492f30e2a1d5c9bb86b30446124c180921d004e11d43a483b50d3208f414d83df24620d1c3678ee2a7671cb437153afa7e2355a9d5d5792b6e06729d1c56b26c94e7e16e83249c17382c6464027804e11d29c9c47f247249e29c6c0210036047297cc76b0f114bb600f80190241496623f816b24b225a23d9c7b31dc338346ab47b3a6ee31440518d0516ea11fc3d992ed1b0a1c8c77087fa9b571d3c2b983948f674ddc9798c510926028c6828b7508fe0c0411287b32ab611d497c8afb070605ac6c28623019e1c8c40087ff10fe20cc1d0826514aa1c246d55385872210021d1c38507453b8e1928ee305e94e0e14b8497246120f61c2840d1079009e34a802707294de600f801101d91ece21d87b2a6ef33641b28da4a6db1244a9653658bba166a9afc86126994d562118ea712d14d4612e825f05e54d3627c85330a514b7696e8cd8a47305d491c5343808203b2911c49524454c861c78402a5e74bcc64f47af89621eba98fc1ab03e94c1e2b08f84a5ff03fc4b552f9882634ba979c3711b494bb6249952ca5cb188c5fc4757892210ec25347558eaa1d5c33d52e182ea1d641d252dd9cf63692945c7532515315e24c8c56a5af1d14ad387748f5f018c3d78944a5a34b443e852d5869210fc968c46f10d53ade75b87fea597109425052c7871e21aa3d9c495094905ce0b381730f610b16ad281c5058a1eca962c32525231ad494852ad85460d1a1f9c3f3068d4aae1c78474a54f012494ac6b105094a460228284a51709941d1527b8d620cb293cc47f0c4205d41175275890a1282931c043032d2b362468acca4c31ff411752598ffe20cc1d05255837218ec1ed9513048948e691c83a4a4930ca41939245809250b291dc049008e0efa91acae3095148166978aed8ed63682051caed0146320a769c307111d2bb60518aed08823b4a724d0e91c9203ba8e7c00d033137566ea879ea28f0054ad6913f8786012c1e050f1869a0d2403792f6a1d3005c00680eea1b71ddc8a34e0984ee3822829c7630c561e7a759ceb3008a0efa6f3d0531bce343a829cd57082e2bea81ad25523d12bb69778aec9907320c63e83711aa923e642088f89e130da46134ee784c2097c1a44eb3877e3acc1414ee380ca4bda770d1f11a5e2f7476b8d929dbf0a6c1a54dff8f9637fa5a7cb4f06953b760ea81cf00513b6e7678ed980e60d1a76bc48d19193b560238049078d3b4e7698bef06e2313a769c36906ee3272767c34d068e1b6c9ab4ecb801e0292764c00d02413b1e6978c5105163362571cae311d93b163fe958a9d871daca684ec18ad6167a75fc5730c29383e0c88e0e9d7b1d8c9834ebb90123ade3fb81f49d6b1d4c0b192089d670efc35b83c29d5f21ec449850d0bf2160271ec4991c792f961c48be49d5b1fdc755c1f51d53058cabc4dd587821ad46ea4ea383b23a4a74cc06d03b93a2e219808103f53a0e32182549c3717e42d94ddf8c4205b42c44d43892a094a69dc43303f1315e32181d904a930b62458d2e95db2bb41ab8cd896e71dac2b481b90b652d3e36f877495db028c64f4a63892a4882162ce83080509ee1628f0d20ca0b1c83f40a394c6028c57688ec8147298c57180a304e22d3c52a879314c6088c19e827b1aae315c6f39086969f377c7514aed84f61e8a571c3bb2af1298e5ba827b16be2d3c531870901460c041388325018a) (ReplayFast.packedGroup 6 0x54fab49c6212d231d64904568fa4f2541ea838584aa7314c4a9c568d897a422ab45c44109595a26a82878cad0f1c64abd5401886a5002b42c3d722555a0e25d87632d0318ac2cf567fa11216b484a525589c63c5a86ec38508261dac92a4f23a1ba0afc791567d897659ee3158598a41f088c317920e8f4f1e9ca7b5679871210d41e15677871210d424883feaceb12dc853965f09c2431ab39c8bf2ce3221c328560181ee090a4f4d34d10c21fea15bc2b72c01242e485853d13d157de0b695f6acdf068c0f5825501ee04f2b36c8b90c9159ae0848fdcaccb18fc2e856639fae2742a3dc49528f54afe235832491c3124c95f47ddaa5e495a086c0b111c21f7408656578c52199ab0ec6a52c393f5eb358fd72cbe595a7ebd65f1fad41b618b8280a0b70c5cb104fd7acd65994836905b2cd63f5c8df95e12382148c39989e8a317126cacf506da316050c25b80d920da598c2ae56698c0247a282dd05b0e12022cb36506da38e59ac270916ea0b759acb34918b20da423482d84e105da42d2836d66b2cca462c34886830e32050cb34830d2cd642d48468fb305ce5884836566d8aca598ca74566b896e426ab34c4b721361a2c34186f52ccf42d4b32c4e12119595eb2b915909c24682b2bc4e509be459aa86d3a90b05462e25b950d2cbe462aa86c4b70d161a0ca8686ef1ecd4ec6846909b09c63c52402c637091a201272fc49b04a5395e4e88e53896e394cb2b8e5f1cae137c9d85657acae12e425d96632cca195c32e8614accb12dcb2f9648acc712e425d86592cc3197c30a5657acc24ec485f4e53a12e394cb2b908cacc312dc84b84df214d597e34586830ddd3a562778e94acbb09c470f9212aa4f0e24a93565b8a461d029d8d3b11cb6595c859565989360942a66c0cf2999595e32e8657241d59563ff88950b05594e282909093cf18d431989e693a7594c4e9854713d1594e297853b13b54ec63308e732761272631a89c8a763195432d920e898f15fc26343e787ce4ec2b28c6fd0e020d321e6c67d0d0e1c62147c3cd06660a3a589c17102d62c4a585cc11161605b455b564f80a204c4278808c80a7014cb2753df8e5e4ad49ef8292ac9f00c40f782cf011d59361018e68a9db1d8ca76564b8a0602cab11c6a32c45592685a90a909ca426ab23c6eb0dce2e12b22d0b505ae41f2b21c5470a76356ab1ec6a52c7959062a0854d0a6a35d26b5c6250cc930d66b58c4f0dce30d26b5c6e90dd635aab1fc03f098957ce31395f2ac7b0c5c16492b0ac7701b497b5395858e1b0409d873f272958e610780a8ac6f14046c3563586661a72a23c2bf026a0154a2356238072588a455c56911564822b19c3c90b46147ab18c057005e07c4047545580965152978c2c325e11ebe6b287211add096612c87aeac5f02c412c8331057a1ebab16c823052958ae02981ef28d158a634f84ef26a54e5637693952c09589e6d98eea99bf337c684841319d54cf699e92e8ac4b1b4c17c56238a12130aa34c4ef28d1261636e92ea8ab3140435189850ab1588636682b50442587e4628280ac3b0c5c958561b802e13f2b0cc069008a0b7c05356178cb65182b0ac6cf0db60bd21f9c46f07e5584e0b68eb71491584607f853d2871583e20c9274ac1b190424a8250ac1706a494d84111d75582601986a3098909be01d86a904dd49161dc9244ac0f464c7b684e322dd09ae031826aa72f0194052402d805a0afc9cb4a2580622892b02c055057e0232974c6cd25d1580e1cd9160ac03415483282b91e1957fe01f826eabfb18fca7a55f9abf22a3454bc541152d57e62a785491abd293e0758a4e951315342a98a88a39f00648e755f7ab2a08b2afac1a9091a514aaf9c7a10f3547d631285db23e957c6374841d0f1953b61c4843929d957be25085130ca157b630e8a2cabcf42ac84c95e58da61352af1c4772595539e08494e6abbb18cc326547988fe08ba155c2ab055219f4a3c4b738c762dca74ec6231d39155e02e8556938b0b044e24249891a0922963c43f258d56e623f95b8abb711cc0458709065156160189058861f018c187545d8cfa56129f1c06d27c53b9e01f945c8ea33b9c3a841af80b206baae7c47b2b9d1d0e3578742abaf121c2428caea8db462ca3691139e7e13ac7b34fc3a2263f0c1998fd8abab120411855d1802e003407955cf9d4e08c2a10c17b2841573631b863317b5572e07e942aab9318dc51c55c789121f52ae2c48911e537b607e8decab7b127423a40eb802e00340754805900a193a776c6370ff61ff48f888b9048e04cc32745918b223bb409d8fb0ab6742ac16c8f12a9d7462c79f94eb1ecd56c6240822eab5f0d5c64055a186c20db4630558f8a123e12ac6c1590331562e15a82cb1e51544e12e9512aaff18bc3cf40bd817a11d25aac5490a9e2d520c1c56f030555a6277915897cb08945f248b3890222caaaacde923d154fe25d86950d161dd42ec551d818a537e23d8230a317537c8b384e32315544e1308326aa1b537c79f94eb89c23d32a6fc4e909de452aa6ec61b0c3234e2660c61b0c323302a6dca990a822a3a76aced50ef55346384808aa84315cca104a938c36186454954c98c5e36eaa56cb531a7e033c543549d8c3a526e30d861916b5524e3da878aa9230e2c0f3548f8346514aa38c25d28e1522e31b87b90485))) (q (ReplayFast.packedGroup 6 0x1d8c760485d8c4e19048f4823b2b6e4a3c12880b700291de602d85d6807700ec921927710ba58fa028c0510ef14a5e0389268a4a742c47dc81311e3d494630c864c8d8718fc9da428f8d860af4147477b82821dea927c6ff23ef02ec27e4015802a47da91dc0152aa936de00a8db69bfb00546fe4dd3802a374a918c0152725375e00a8dd69bd300546f44edd802a3b726fbc0151bed483e00a93b89bb300546ec4dc9802a3722446c01511191d4600a8750a3cb00548f251eb802a545a8bfc0152b69456e00a924ea1f30054ad650e7802a49427f2c01529093f5e00a95249f2f005497a4f3b802a4b7a776c015252d1a6600a8698805300540144ec5a4ce397634384fc9caf515437c4e53828637ca6e3c069040a02845894d5f82960292589d3fb08060aa2337c15503fa010c3374b0ba9661742512c05514492ade33085e894a31cec351803f062e577a505cd8f19aa1c846d147af8f5e32fa501c1451d0927fe021806703fa02924fdc15923d127be29e91ea93cf122423d861d1dda08c24f0c42323e5274e2b585db0b2d27460b6822c939700541948327016e494a4e4c015092e0c041c4833d1bd608a4aed923b0052294495649bf88de0efa4d8d0e720b126be00a80e3267d268e80f8f0d03d63f924cbc9971576109455b4997885610c4604499396262c2a4a0c0150d6a479219cc01506720012499c01126592456b2096431abd242e2a0852f2c86358a28dc21907c6084a25cc781237112de21c942881df16b484d401d884a144a00ac9d11fae007407789410912395c501969d002a12dc4f785350ca2597c45b813713c247c4123851b097a27ec2ee86450971146eaf084b72112148c84940ef802a146c0778a030bc2598a077c01d1266187428d80ef11721ff48f38163002a59f42ee89ff0a360074499861d0c8e03bc45c87fd23ce058cb41847b1186215cb078915002a242c4d189af084a56942508117090e264a499c933122b245428d490b9266280c4858973910e1fa2485c933121600724b3c85712b711ecb0749298932071421c944a8a3724a425b909b002a54fc4ff8e57140624a44fd80152a7e279caf086190ad242e47308e5d27fe146c4f749299cae0054a9f85e2924f045cad2491d912a21f248ac239002919c60679306802b00544df867106f2282a18dd0af06364262488d1f12b8d242e23d96bb046119c633889109213154c32847dd88ee108c250469588f225b2348c49b297d1a2e3218e5e8d0713b426f8f108ce327443388e53140519c63238671002a1e8cafc4671802a26c44e48915086219c4493861d08f622c4326899711721ff48f38a4902c65a0c4e546718d221a0c34a957929e618bc4b38719210242dc9b5879e803b26fc00ac909002a395c50195e10ce21f74b4e864f116e47c400e868b13ea2504485941b1325242e123848f1325007600a801d29e624cc33889410fba242472b8a030ce25a7432788b90ffa22dc8f8891d253656e44d794a91345242600e80151cae280c30b861d0c3652bc49447dd9cae274c50146719cae280c4e98671002a53cc00e4671892a129472b8a0312661874338844708825a62338ca0b003a19c44ad835f132500764888e5714061f74345890b003a25cc762856121611f763ee8e57140600744858561241e190c011c5e921510076af080150046007408f866d1cae280c48584b70ac23ec4857890921311f763ee89ef1cae280cb4a8e5714065ae4485864f11721ff443d96992d5e2784b5d90530e1226224c3c491130d1f7600a95e10fba1a2c4fa49738ece23644b9962c8fbb264c1b28a0a8d170054af0868b0fba124c180955b2a9e371a3eec68b003a1f72762c68b0d2a23643b949f5892648c24edc0e7064927360d48804938712045244987886a512a47dcec511710b2647d82c9059a0ad487c4973887a07142024015802a395c2ad4671892a5784345811727aa0d2ca3a84a48637148c7d840efad72193200ace571406274c00a867121590056b2f89870e76270c159965f2bc21c244b3917f130e127c34184b7002a008c4ed89732bb20c6482c828705be414c18d89f5097a457c8a490fb1f2e018c19980ef02524b0a4e1d65f130e1a0c00a82832bb241624c3d5e1235e261c8ad496792ce270c38789cc930f1c2434180150e66276c4e68973097a0c5c4fa905920a60a1a49dc4e509e23cea484c5231276261c07e8908ab17562c82c56bd893209429d0d3a1240d5aee4f08933019e2442b5cc63513dd5adeb3895b8ad3327bc499891d134618d4b4c56b39e925acc7ab4e5f822e397ab5ac5030a023e2ab59c4e11ee55ac647685952af15a06045873b1cc5563e845958f215958b64d7876b13fd12eeb16886e855f238415792ee897312e425d93910b165a02b57c91113c224cc4fd891d02da3a72b56c481063208c2429c70f10a53f860f88fe0ad571874b4c51f3ab8e47cc4b656a9a116426427090aa9217242c29d8553121159d67308846abf359d484b4a89abf2151c544517f896e45fcac384e12d4f13a479e517f896e452474a917ead4b29240b68b68ad4721fc45e56a18f72571a946d579251a42fa289c513094151bea3788b8ad3f14bc327569d8c6a18dc49d569b82e2582ab4cc64b110e56e2b4bc16b03e95a5630e861b12515a1ea799686aa7f12dc32181c72b56) (q (ReplayFast.packedGroup 6 0x1dee3bd81412b6e03c24bdc43d0eed25de1278601110525ce008800d03c525660a983cf03da06ea1a0c2cd0681255e1138fd72bb5253660a8b1918a2313456089732b71252624b95bf092e0c041a382a312923f5c11392aa9293125c18095db251249324a1c42503b924f67fe81eb1e6924e62ee9422926f18ac956492f891a24e2496c47713c1248e4858914922718844e8490d82ea5a4a46fc2251c71131e01e84c690bb0b6cb15484589d63a521f9c46907e500b602a802c8cc71894331483d80aa4bd2361c5db0d851d0eb51885c8e571aacaff426f873e09ba187c2b5061d0f8624b83e08d2f36bc724469388ee20f2346c41f1d851a1620f8ddc8027004c8a345cb806e2902289c6ad0e850f4e2228e0885ff1b9c62942638a7a154c62142618ade16620eec5130c9905269dc88b6824b26e41308263003611d2012cfc71fba0cc488c4021a15e424c28090c88037244c0fb890d00360f4c24c80250d2e0084115848304c2097417f8325018a05240924025925e24341e981f729e60bfa00dc90d03ee244c01286970036125c01086930d0a27742e5892f0c5e53cc0ee89230e321e8c751879e8b97120c130825d011222cc062832512ed00862e5894c80371a4c346872704be006c0108127131e1ca6a0d90308d2f07dc4dd45cb8816248a0eec95706de250a0a4c363125a02244ec412581122602085c05f0bae433c46f90c2804b097c83a890d0d261a3401283d30e520524868402583ee244c49b89230816097c83a90e509061a4c34682610036097401080250e560bfc09390d1064a04941998981018a25f4044c6232b9d00960fb8913126e248c205825f20ea0224872868d0036009434b84970eea11340ee90d7253e40bc1eb8845134d022649e890d122607a4349868d04be006c12e907520c624dc05082f51e42015401880890b961ef4868810b24e2429a49bc6930d1a1a144ab86f1218e1cdc39390d09227097412f82b31e564aca0fbc68d0d0a097c12e8913126e0acc37881f709460b2249bc1f71226128c4ac89238d1a1a14377935083ef5ae40fb49138956244c50394d50d261a34394849104be263c4d5828b22321c844f54913a9aa1a4c34687290922248c12f907521a20ccc00d8025126e25ec4a494c303ba5afc48950e5921a1a4c3429686a0bf150cb46490d927a2432751ce271d4611327bec7a32af524f67be893d137540ce2068385277d24f649e81f709265ae249ec923127a248c4c786930d1a1ca4094938d04be03f4818cfa906663eda7c5c47f0e453df61bc8a069d4f0eec2264ea38d0a1a5cab193f8929b10644a6492b8aee52c2491c2252439247e08487210a623f4a092c92d1246247c092892a9d03080c10785d29c7711ec311822e9bff126475149d38c4a274a4fbc569267d26e6a689512933f10dcb41498b84be098417f95eb069125c6320825092c735ac31294ce92bb417c7c58319062e3df249cc1b91d01246623d8ea6908b2114497847b094221443fe89191bc227da422c489090a24e2331c63f0bb6198a1fec16323e90f4e12f826109364392189c4a12a0a1e2a17fc2ff12ba25f41b7898a85ff0bfc4b1836312e10bfe1aa8359137107de6ff899f2d76124c248849509061a3434b877512ee263c49e821f05fe097c131825d06a60d5c4ac890d088251c41fe83bf00f65b0448c81630352107c8199031207238ec0fb83d306261fdc42256c1803600940fe81dc9bff5aec24889aa933f5aec24a893d2d76124c4bb898f133e0d4c4ac83fd06ae24324cfd6bb0926263c4bb82ff133e11f424889ab070a087c24a8483003600940ee891903525b0407b8e331bfd5b06249898f092226ac48c81a9004a006c24a81dd04be40741988fa287fb02841fe4ded8c6e37b2b5fc1a9205d3f1e19a83331f8d5aeeb5180130042006c130826308ea03cc0024f2b8d1a1a143784f239e563c8a872c117068d3e5687283151f290ff612f825d07f95ae613082632a26534423a521d892a4872795c2cb056a3caab57c7530749512e31d81ab28953be677c96af201613b480156af89c6139c8024ef99df23bdc26f8efaa8b3187c27c9458a6ab11fc9aa56a384464872b4ec6370c7a364a82fc319062a417a1c8c49706020d341118475071e0e444a080e101d200a2b4cc53129dd5a5604f827305e1508e3b19422ad1f1b4c9cd4a978a9e153454b5683852e4a12b3ec0d1019e2c92b31c34d23ca0d1ab2fcecf2c87005c00680ecac831254a7151ff8372104c3b5848d23fd25464a88244ac7f0e24a98562d8c6e5aaab02c2df1c8954fe00b800d2a7d57e61c484390785578631180cf2b9d577e2659190abb314342fc858293d327a439155b58356514aad6c49b022e0932a3ac49b28e9555625e861f0b1154fe3208df70226093a996c62904764cb48f455258c664942a8bc1630b0b1d642c25507818a484a996d60d25861c923ead209265a1f52a73c5690c964ea42c2494186022502926c301249a25061a3921b12820c92a5fc4312c255216b51850aa8eb1904947801504a1512e2448ebb9d7609129fdd507045d4ee68f89298a76b539c94c539388f610c4753cea714914cfe31081752d1d388e0d58e22a65b22544044ac380620ae402a8ac30525219e3668ee910ce581297ac2bf0bad4b7e01c84c4a58702dc0238014a55b) (ReplayFast.packedGroup 6 0x1560189061008a00b486286c1212a1a7c02a86ed11962324921872f2c463e3404790a5023a0ba4842890326de3ee4816813f0f59047601690c5212a516c4aa813f216227147dc408fa12a00b486286c10d3e015437688cb2486588c7c689ab11910156016873b2189014e3478718805b1bdc0168f1f00a619bc839402d80a641cc84a8055210a00b427190a5006241843588b10805b0154842805320e600b409d90610d620bac41e92bb219d00b602990730c26208426d881b2486014c8398055210a4254a2b82eb1fe224948699245005a3e3202ac05320e6015484a80331cda39c4161813b20c2097c08e881b1042490c26d886d011e42f40f481f103de3fc4816815526ce205c85290d325d24a84353863909864d4c27c861f0af64e8212fd0950066014c83984e3214a42f49b39449059e40b208ec05320e60b0c02a90950066097c42d8865256a1f1c047808d217a07a40f78129023a40b49b390a525d2168c9f1425f84be4294170945120590b8612f90a500a641cc84a803328920b3e5198fb884bf04ec830805320e60b0c02a9095006639bc4578945265240b419783c904be21bc3e386a1011e023485e8ff103d204a40258155102e434c35393530af206741d8802f023b04bc7dc402f80da00bc08e425f80a641cc1618945065e22bc97492a104be432c389883d219d097e31c9095006639b473886a32c12130c2b4861f09f2228209dc34100a7425436a86f705660b9c17082e51e3e4184842803300a6138c85290bd26ce51248168fb903de13ec3df9277289a269a029c2cf1fe2425437b82e120c21aac1738f1f00660b9484282b304be0d0c85280570b963e3402987bf24ee58f414084cf21960c34858813b270e14548674053a12a00cc02880530b55133e84a86f705c2418435582e71e3e0d0c85280570b963e3401982e5210a0accb1e828121960c349c3877b219e133c7dc4343a12a1bdc1738f1f00660b9484282e120c20acc1a187bf24ee58f4a2690cb0a0f19dc8694343a12a1bdc1738f1f00660acc0288342859f425437b82e71e3e00cc172908505c2418415981f1059e205426d84fb1f72141c350c4e32c610b3e1678380827742c409d8f1e8d3b2adc86b46778f26435a337c2ed0c2700c483045aba05a4b0c7dc4341806241ca05ed33b20e5024e15982d7012500be090824b0179000616c802f09e204ec28a882b0002429481681f124824212059d61d062e2062049d639210900c684a80311e3e024c7dc80b32162050c1a040b381263ee405990a50b56523486745ab81263ee40188f1f056a1b1c39c85ab2c963e34020813f266e252c86245ab816642940188f1f00d613ac2d5434181263ee401f80311e3e02cc85282b52892480c862834110b2203c397810b09ff40b4a1790bc86830c3418a94331f19024e05990a500623c7c035826505120d047c6804109fe04a49388093217913fe0188f1f0166429403584ff216227142d5d271218913fe0188f1f06823e3402d833101ee02cc852806b056a0a249018a03028a433c1a585d714be206c93b8281061a298407884bd14ca26cc9e2434180b600c478f80b3214a0ad4a4f880f0e5e175c0d7d203219d00c605990a50062425427f90c50da642f49379449205a3ee41a0812f035e3e3227fd0950d56015405990a50d8213bc52884ff11ce432c1978677219d141ea2490a4868751247dc4341866202cc85282b50682587486584ff0686431227fc055056a1b04277869d0e5e27421a1c0b3068642921a0c33100aa39bc40788150e5e136c2eb829100a2433c35c84ed217a42c494984d5061f585c2ad41af807e0cc415a949f016206bc40740b3861e02cc78f84e3212902ce18780b30d9a018c15a9095007e137c85890bd13024d1c8428341103649dcb0e8281289a432c18690d3079a47e21a0c291044250c41978fb9205a01949d6943a861f4254059830f1e3e263c858898109920ad42d5866f210a0bbc10180aa861f02cc366806300620d04858830f1f1a172c09a94470d4a25f419790cb0e26433a1a0c03101661b3403182b5281204ec8678a250d9e1efc3de92770e5e587414887d721950c3e01882b5212a1aac18787bd101e01449588fb9061a1dea187c6cd00c61cbc2eb829125a6433a059c063218a1a8441680b31e3e00c49ca85cb061e42c2059d0c50d4220b4a1f86cd056a39b4738898f216226ec99a8341101e205439792b510c6240c95092e90c72425405986130a0e13fcb4c8569290d20b641690c493774314187882d89c24252187cf8d0d421b3403182b51cda39c44dd8f1f00622744397882d0d3a3ee41978141016e0484036902d27be0c3c04749d180621a843de880f1192023495883710dd926ee35086cd056a26ac407885b11921bb439d90cb21ae425401f8613137309b43ac879321a526ae397936112063ee24c7c2b526663ee44c78f8d00824d8409f880f1dce42524d3d1f921a5263e15a964b212926060a281431f1a3ee418a9621212919be3378ff10702203c40a90bd256a218c97486130b4615e410285e68cdf1b34031866f103621a4149963325d1252e9c785ab0f5b50ec85e45aba14a16ac9a390bc8b5740b435582b5051239b47389085080a22bc9b483cb10364cf453b924324ee169c2d58613129641b43d6853328b125f651292db1079)))) (q (q (ReplayFast.packedGroup 6 0x12d42598849109617fc42a87fb034625b4117840b02c607b410a891a9143105c48c488daa7647a2437c7530b0120862a5882090db1d6499f4869895e12d4432c62102da59546f04863935a21763bb817290b7256c4d6482d905a24fa42cc6410c5219a2416c5071261208625784b31c0e188ca66481d895e12cc39987390a1517fe10f84b5096617fc406824490334c9c4fe48158c7a27b23ebc16304251f1e25a84b1035616c22c4c7532be5161e2c385ef0b111efe21881f529421e2218ec31d185d1eb61a082548f1f1d4c3c6477ba0a61d8c6e747138e2645dc271919a8e2713bc27491568e2318b4167859e8ddb221c7c546c7892e559a360c62f26ed1afe073921a8d4b106420f841315a51a8e83b907f09c241e2350c6270f3d02f627d88828127024c05e469f82f213ea34ec6410986094234cc63717ad19de0e295a50422043c08982d88cdf088c4fd86148c2756b43d745d38052065c0ce80e127dd172e3d790d08b5753cc1e6957a8af7045c1a544bb80c612ec950405b8662016c146401b8036255a290c01b2585147600d953e8a2b006ca3a439180360e42283c01b2659140e00d89c889ff006c4e544fb803626ba00ac01b0029136e00d923a89a3006c91844cf8036375a262c01b1bd1068600d81a08987006c76e43b1803637da1a1c01b241d0d0600d8dd885c3006c44642db803645fa16cc01b22b50b4600d90f8859f006c87342cd80363f5a165c01b23d50b0e00d8eec84f3006c34c4029803600a213ac05f2695097e9ad879a84bb0b2c79641f7857e3c920d8c14505e90496314955e803707dc092801b131505ce3b5800082770a2c88b411d8c362012085c7212cd502f6b5a8f808127563cb5a9652811f15ac2ed85d280af09d452a405584f237f2018c25d00520c1c7cb9425055900b63c7876c800300c401690c5212a00042778f1f09c24294035811d217900c601690c5212a00042778f1f09d642c427090a52406433c047806b00aa421401890610e6e015c40d881d11a623743c290d721a61e4c86588b51f1a294c16f907306661bca02bc02d218a425400084ef1e3e1384852803120c20114901806b217a015c2e1902d021641cc370961905be4bacb028921015212dc4a4941080af00b48629095000213bc78f84e1278a4292018c055210a000484a802d218a1384852808f217a13bc78f8031040a082c8168ff105a2203c3979431017900c60009095005a431427590b109c242942778f1f00d6280c7c6802d218a425400084ef1e3e13848529203219e1a7c39b803080ab00b48629095000213bc78f84eb216213848529203219e01ac85e869f041e280c7c6873729724184018d43500620c54409907310521b844af92eb1f710146b34825080774cec17c400180763c7c84a802d218a1a7c02a92432c5215e402b90a501260004047813b21a605cc86596231f1a06c437688cd09b60144842885d217a435c8168661283d014602b90a5011e425401690c502e6432c0288a5120c1014602b90a5011e425401690c50d3e024c01d8f1f0276434c02a924302e6432cb118f8d03621bb446684db2c5215e401983b92b4e01420d8c02d218a0acc16d82d3210a491483041738a0e04ee000802d218a00ec78f909500aa490cb1485790f0a249485e908521ae3fc4330820d0bd5014697580511f71023e016808f2189000600090d6811f1b0405e400180763c7c84a802d218a00cc02a9243119e42c42818f8d254a432c047809300ae4294b14869f0276433c35d86ed1192233439784db2c9e3ee403880b702e6418412e83df00920c8c0798de92c6a3fc4000907282e749dc84a802d218a1a7c4dc408f805a4314159808e827700ec0498057214a5234929814d1519024e01690c501261cfc8584093812642f202bc02d218a425401d8f1f00aa490cb1485790d3e0b6485e8057141e42c4049c8d721ad015e35f80571192233495a84db1dd251a42d181e90bcd023e169896f20c1015646588690f7e425401d8f1f006600b4862869f05b24e6402890cf1f72523485280570d7e283c85e84d128d242c42d181e90d3900ee84a802d218a1a7c257805520e601a404790a50d7e024c85e813b129e4e247f8803d007621a44658a0f273242c48678a530db623d486b8f8d26ae0ab47dc866100ba02c426885a30bc617a42bc9571041e08142628b0f285221940b98c0a8077425485e805520e601a409d93891fe2024c01690c50d3e234c9219277124a434c0d89085041e02b455e803b20c106c60349095005a431434f8e6f05a2418486b80450d6e0a0ca0a830d0db6433c3c987370e22432a09dc05520e6023c852802d218a1afc84a82df20c2294486582e3210a1e142834093805a431404982cd20c1024e02a907300d200b48628045012642f208ec2cd01260114830408f817a015601690c5058200c48309095005a431434f8e6d1ce2015486586b5011e4294a1f90cf0dfa04747dc813b1f1a06be191871882771a7c48180630d82208443684d11036490c9a2851d0a420cc401c80b1025a4b7c467825911d2187c2b481b11141047604790a5023a42c40a1856321ae198485e411d805a431436090950d3e283c39f88c9141a26ac7c6408f823a023c7dc411da12a00b4862869f00b6239c0d7408f805a431484a869f291a433c473805f09fd) (q (ReplayFast.packedGroup 6 0x13ce31e872102124a6492f9698896b1d8c2ce44b38bca42fa258c30127061f4438d80f72d3111860ad8460895f10c40ee446180e6078a167c7a129a904ae3d09234805b51bc46340078b1223340168007137a27e44af89a1059e162430e84af096a494445484611172058c2058419112626b44108580805b00b41678007137a11ec2c4861d043a12d425993ff0c9a118446184630862106442b8979123500b646685888013259c46140078012001c49f88d9119e0b3c2c4861d043a12d425884b3109a4ffcad292971cb100261678589123600244fc816d119a22a2004c589119a0b3c2c488b11342414c00489de800f162431b82cf0c3a16bc00388d30c9a118c22d88b71172514c8f887fd045e058c01685dd123625a494d81ed134226b423087632cf226f2016c2cf0b12187473088d28013162438489031411001e16785890c3a0024003845b11a5002616785890c3a118c46940078b5e162431b82cf0c3a13cc25888d30c9a260ca2988b90ffa08c41178e611cb216f42e085b90bd6168c738802d1ca212c472c8009000e07a47408dc1025619d40dd83d72676393233ac4b11cb219e433a87ef0fda23ac3e1876d10560f241eb82b326f63932016c0070cea0f3c4ac87f1005916be4be85af0e4920863a995208e4b16244de872513f916be2c4863712fa0b3c30e88d308c6514c0d1864d116e227425a84b113fa20842d7876713f226b44af8987134125f616785890c3a25f446984f30bd239824bec5890c6e0b3c30e897d130226dc2308419084a26a4a76899a930325f42c4863710420b3c30e88d308c6116caee88c310ae25e64de89ad259625e24bec5890c6e27f4410952f135925e6a7689a092ef250433648cf919e16224b7c43525dd257e16784b510d9255e23d81b90c7625424a7c0c502c608d24a5c64305b60952498c4772c1d249648e86f0924313ec91b491d8d5e1ab4abf4903895e12cc30d8547290a231a467c633119d061648195a3030a05e4446490f8c8615ac3168223049e220c9ce82da9207071cacf95a3046a11a408991e9283a13ea47ac643111a093c47a8882915312bc25a86192a1a49422c1c56b0c5a1d8c0ca859e859f13cc50082cf0b0624c425a84b3115223a449f821f0c6e4ffc2578e5491d3190ca3d8495246e55e42908250915326f449888e90c5e240c21888a891d323a4481c8cd08c123d606e82da91d310944d045838b0627f2473c41f090a0772469c4b50966087c31b93fe919f18d44f248cd8c6a27b2465c57303a205fc9e848a38c6a149a2c1c583126117fe43d966c8b0717fc11c8582912f06fc0e484fa8b07228c2c489f92af2058c25784b50b06225c43f9237018a12bc4f680f513bd228e27988a313e6187c4eb48c9911a25da451c6190c362752446c113021e00a2438c86101ee149a410c4b509622082431c49b06820932392c9f90c6612bc25a861924a21c9423088b90f0251da2ffc5ff1235212641684990c5a0934423c1cf017920b6089959c8bff17fc4984461896a12cc3268461116e116c22c884a8bff20b40d585ff13f224fc0d681a3135a4f4c1708071108d118625a84b303ba118423193fe908f12bc2589088905b162431984b1096a16c491e88bb0c9a0b3e30d89de846f0b3c11b47c7892a01422ffc5ff12611c9625a84b10b5e48fca9246d785160f722ffc4af096a18bc2c486330c32223444992b88b1313cc500450b82e2211a279c5890a1613cc4988629047647a4062816313be12bc25a84b31191162643885ff0c76162436b81ab12351b5e43185ff0c7616240dc955913591626279862110c612bc25a84b10b62227c44985888bff24fc285886309e612c425987252c1a03dc0d186d713d9142e4e789ed0a5a277a279c5ff137a1f1c4fc8931095e13cc28585e112361e84af9929f0b2a26840b58fe68a171e8433544f38f4208744e7850b13fa52ac4ef89ed0c46212427947c790e227e43d082390c5208ac25884b32d62199c335882d123618c429587c713da228c3db8527021253544c8487193fa142e43885db13f2232c4ef863f0c4e142c295866891971e8443148c98c3e22be286891d0b05142e30f8863095e12d425995472be61c243a9850a8b1316242c048718bfe21c44de48a99516246a438c63f10d3189c3d0866690c717fc4de484d90c627f2424c4af1d71211e3ac85868bff17fc4ef44f3896a12cc2798639109621c2279c4af09621b9c29b84f2811f18fc047482183722b343d585b0903b26142e84515847603848f480e90a29206611191e911064a4c9c845ff8bfe282240ac06b014917fe2ff837906de243ca8189788a17142c48e85808bff273c40a85ff1262150c4108869108e2064311848926aa207431e884913364a7c4f848498bb6278a40cc661103227e2423c63b0f8e1eacae348219262208440a85ff095e12c44e7890f1236177c4fe863b0dce13cc4268848903b24c440a8623043e12bc25a84b1096639d442388a910e6221443f850b103a1cec29284f3138d216e37384f2902b216c498893f0e86126c40a485b90b624fa426c84d10a9216e410890f298e20561b189908bff277c49884af102a39542ff4849939e150c23d848906de25e41b18991109247c412380f71292216a424c623095e12cc3fd88790462142c0628dfa8bff188c23d8489043e) (ReplayFast.packedGroup 6 0x19b400c89a89dbb3ca41608f5a9d870ca435a832493db15ac4f64dab9b5611d275fc02913a2030a75cc0ff19953a8e41b88c29ceb132429349bd937a39d26eccdd9218d36a63238da89d3704245e547878f0e0f3c3c64e95829247b249cc62b12711cae18690630e56425a73bd32f253939d63238e718f4639b2737c47b08625a92736c6470ac2536c8594e618ad6173c03a93389cb3191c2ae8a0f216539561bc836106e6300a728c485175939362f9925087f70fec24e4e4986f2365271ec6d30ba938de1bc8e0986c2336a6fdcd7b02da2bba6fbc361166537a62f590a88a4f18d427c852f0a4d377697585d88273187409c49c58c8e27126ecc4e1214d375e6a78cef24f22d4a4dec6470ac628344de4dcf8c0615c43cd89f90f3920760e38643103a4c8a6e0c6b10ddd2a5e1b08cce941b14f454b8a0c9b3f125c6be4d7f80924bea6bec44d0d4a421a6b5cd3f19de3e2c5a94d5b891e2f2a695cd2b1ab6138492a4d5ba13a13bc7884d2ba112423c2748f0e99a7089c75f4a718eca1d1c2e74a29889a1a94708437f86fe28a450d816b14e1331624495e294eb10c453a4c99889a1a9483e4c8b86520cb40258f9697db191c2b28a8921512f2e31b943697871adc17a4b5d8396070453b4b3b8d4a113483d4b238e2a2c46a33957e95e31c0c55ec0bf09f91a9657886a515792bc63528af0961f076c0e9802895e310c42128ad0957b2b5c2158cdc956f376c1924a8d883e305a53bc9d1246d29961ca868926ad298631a8a9e94bf180ca134a578bd642fa529d587108a5a9c8a44a519f2e030a3d6c49b0f59290620b842319d128ce7628614944b27bc6a34a2386f2361a389c7132d65283e2a7853d141b15246ad4a098c0a030a503c3011c6d2806021823493fb007c2b994b093f7111413880992ae5272e0e589ca93a303844e849f98e2e1d924efc61913bd007623b801d0c9d27ce23b894293e312f469a49ed8c0615cc44191e901d206724f5cbbb13d30de45ef49e786c22b3a4f2c7a311d9278e321849b04a609440e8834093c3186430d8bc293bf186c6bd4819aa9e552424993e90602088cabc923708ea05e440c49cb838200a24d5c6350a5e54f24d3c72115e5264603880288bff17fc4c44821a9664ce212ec25d21c116f64cd89d729aa2644323899b154616f42b088209323266c4eb94d513ae2a8c4c88aa30326266c4eb89cb2d1617024cdc9d70f4236844eb89a71336556c4d58aa29337269c4eb87a103262a8c4cd8e431355269e4d38aa29397272c5b8499b8b7a266c5b849cb9b46154c4cdcd032d6e2be2426c9bf29f20f1a1dac27124260cb43c98dda832721344eb81931546269caad899a80a70ed4a4c957f0d02014a426c9d7032654bc4eb81932b6e55e40bc862f11062a2c1118aa3134e124c180847510331d443b6d22b2931064e4eb81930eda535434bcc9b1b460d6466a41938eda2a8c4cd8aa30326275c3d0936d0d2d1db64eb884d0eda12ac256849115c6113a3b6c84d13ae56dcabc862f0326088c55187a10b7a170424992ef06021db4a5483e107ce11d41a481572756174c75280710ac21914913881928aa4aeca36958b186521364eb819315464db43b694d510991db63d086978b7a1a5c3b6493f803200340ce4821954620840918fd48d2f573434b88b723e22f6c57c929b1a59246e00f815728d51a5e4e5864e840355dc1ef957e8327275c34b8aa30a0e18bc8f485bd032653242b093d5040242a22dec5bd1afa367a34bc1930c5e275c24a88830446532444793d501721a5c23a83e30949064e31789d7092a47a428382231546158448d805106024bbc49f83ad0325246e48d8da2927f141c2f289df127e42a24efcd9f0b7a42a24eec7590f19275e4eb8da293b3117442149d79aa60de455149d581a227223a1c49b0e851186230834692b325647c749d181d200a24e7c47b08ee2cea4e5c61b1b0127263878510938f1d640b88a22938b15844dec7a3216526ee30e861b16b926e61cf878c936f1c5c38a8278936710dc138838917ca26fc71e8e77060605fc01449af8c6a04044d6c7212d3126ae6d18377189926a69158394934f33541b28da293430e1420988429337266c5f683711895266e1bb83691931264691185c18b822ffc1bb8cd280a3126c18093e900a2218c1a083b11d36094a028c1bd02f201424c7c47f0461262e4438e069303590c97b497d8bc235aa286c4bd0a1925e63a5861492cf1ba4214878c92bf4194a5e907e904320845cb8101179525664ac80d1019e2c8a4accc8b019a2d723dcc6370f7237b249fc5531af9246e6b9872d141642ba481c41f207123ae23d96a491cf121469648d389122f6a28ac6290a291d563d2880e800f001c3aa400b800e002a3d8c0070f611e9600387a48cf7001c33d47a9800e1ea2467c6e70f152336249830126c64bba049c0932b1d22a631e80ff13d121365ed81230e5a282c7db882181fa03fc66247f1a12e1fbe330908c8fdb121c66a41e39bd60cf40f147c38c6a239a3b6cd2b0eee1c9657680008cf318d457841938c5a4c040c991e90ba60d04aa288e08ceb110452b45c186ba31322dec5530a9235fa2d7c6351b1d04e64f3812d027250e2154d557055201cc9ea45898dd2553421495508b0318a411d91e9008e126434e80b7251d1486abc8521246d))) (q (ReplayFast.packedGroup 6 0x58c1dd83bd257e1efa839c50b19713d6e31a8bd09d3711ec8f381ed12d9142e74d850b090e3d6c30d861d13be2d8c504858308ee33ea825c9bf0ea6058c3df4f5b8a1605fc35e943902120d8c6ca46bd86c62f7a285cf5b0c3634fa25fc47d08561d640b8850b0f121e341d481fb2a9a00fc25f84bd0d7a518a7adcf5b02fe562432788b7202747c494c8d469eb705fc5dd4e9b9d36186c5774e9b95ca05fc55a943902122bca3e7c303060a13f206bc7cf01ad39060a690af1c8241aa736c48f1d3539165678a2f166938b645f8c8097db11e47164be991721ff45f44a2f88f6282621895ee82ff243c5178a0902fe2fb4630836d14d52fb6517817f1412243c1aa836114b528be4878a2f19860d8c6c34be9917e3182517c90f17d2332c5178af297d3243c30d86352d3e191c3d18be9159e2cd445c87fd2d6e3784653929f19a12fa630d8635153a121c218836303ba11ec5bb4a9d86c62bf2517c48708620d8c3288b65118611ec5f44a09a9e626f2487ccb911931cb432387a321a2351c3908d588c5b0b6c12842378c8615ac3168a2f0226050411b4819859a484a316c62d121e038c441466f8c86232c33780e301ba223416d824e8cdf190c465866f11920b6c446881891eb0b34194466f832208d20bfc643044618bc91b95792b6e23d40bf93010cde27f4500d24f162125dead095af19712066129846b1412220a1c9d183235e13848af437f80be205218ec2870096012411a405f80822802017c9bd005e53544de802f00be553c4de802f00be552446c955b10320c749f289811f190c76249866d11c2489c91591e512822a74722405f937a00bc249805f06fe0c749778435088224145f683010c8e1584a6d8e5b185e0c944c0965e863b26f401784930602017c32383932b564bbc21d856129b6396c1f083e727ca41ac7c6831d14950e4e5f6837f137a00bc249830100be191c2b094db25de396c23a90cf003e00441c99301258203b44bb4e4589260c0490d937927c10e4604590b12bb50dfe4de802f00be0dfc977843517da2a4c6dc437f80be191c2b094db07220dfc0cd8fea8723017c4de802f1cda39141c892c127553916ae48e449cdb017c4de88e92b5639b25f6c22517da00ba74fd42b1cf329ac51c8109153d39b65508a73145a268453d4e598da6173a722ca1f14722a84539969b14f5252eaab894a9b97372c5354db99b7228e20d9c04503651e5636491c28367010c4df8ea0805f017c01789bd0f2a236452581230c8e1bdca6d85631f6242ac37581b28f2b00bc02f89bd1c8a39e4a3d87949c8b00bc02f8a4b0c8e1bdca6d85632b65372e54f92991471252e62b8e9f129536e653d95f5143d00be017805f1cd936ae3b793849aff29cc93c8a2c805f00bc02f879594d62aa454f8a3909e62a6227fc91d0ddd00bead589bd092a12947ad89bd092a190c112844104a23a340e8802f1b5613fc6bf82db017e1e5430a4d7f9d923d6a017c643137a125412888d91eb611bc112802e994b3d9482581eb2025017e02f8e588d774cd435d83331949283e3ba937d1b7126a631a94ee855f3e5c192429589224a22131c44705f1017e1318295137a553c02f4295937a098c85e805f2a92236424983010c8e556c14a93e525823e3487889a921890a56aad866d11c21b6c722907280bf35fc4de826325de10eca5495ab079242f4180832f061a191c2b08a0f07ce0abc1f288cd13ea41ac9f28001204a489c95d805f0d960a541428dcb1036416493b828121150e4647082a3072135fe4de82630c8e35fc97790bd09260c042b08475055e4f9496090cf185e0eb4192957925f5433e2498301089e0e5491589f521e24e7a6bfc263217a2fb64de947b0232278c32195b71afe43242b58bec94cb00441398a649aff0c046bf50c98f2a1c54a5850c589264802157c66d055e164285ec08b01b642c63848a9c97db191c2f58beca14b04045bf5095985e0c92842c61d2bed39fe2b5967a941b1ab493d431d9cb60ad4160905921561ac418e82848abb11bc0b08f9684c7191c2ae89bd04c6048c24a8643141a39fcb134e2f892a2364ad5844f0949098e323855d04c50af6340922c84c726f45069085015654bc6ae8263057932ee39b90ae84c714f42a7826306ba32ea15ecf791f6241ac1988c05057a0ad4160907b20b242ac22192a69297315c717894a9cff39fc46c80aaa0db4c044e84ca9879e32a2506c9bd141a129424a81230c8e283c2ae906ca10b191c839c55d0b2141b675c8fb09ccf09cc7335061937e484a7fec56b1ffa3fc405250318dba4df2061c303018540b63c98c8a9ffb010c2cc4ff180ce01aca7a4fdd8c5626dc3cf870705853f5e138884c9fab4cec6e04fc7a67652cc2024dc1ac4a36ce17c8dc105e128363238563137a111c1868db3141a048c7bc859105c60ba402080a500d63f1a6d9cbed137a128c321947b04a236cc764943b1dd53f1e7d8906b20b24264b10908a9aff486c6bf83269d733f1c07e8eb89f8f2f440808b9c9f7309cc93e4ef583de3bd27c6c3012a02486a0f2c1e51e293d6ea3d89bc9e770c0475280a7008a399a79ad66721353cb6237830328fd3cae79291ad0e6e46da792c7330e7646ba78fc22724d93bb692393050ba93ba6b218e849dcf124c33688e11dce48ac91392cf1e753b9e24983011d9e) (q (ReplayFast.packedGroup 6 0x2e845e48b7f2aba2e321d4cba3179e2e3c5c28bd508fa14bc133953d0eb23a8c1d4478994b205fa25fc17f002653cc24984a5097e48dc06287890882389c38486370c3657d43268d31117221ec4c48c7706d6306a3c4d237018a124c252844f0402168431b861b2bea193469888b90a8e21ec4498c770e1e26242888ce11a3e17e44e345a1892612944339545012e04541a583472c2a0c2439344bf82fe124c00984a508164db4a5485a114b24a9c91b80c52b6e55e498486370c3605fc32688b910f612fc6368d070e1e26241b58c0e897f55e40b1861b0c6e193445d87f703ea069c3da88b9112621ec4189237018a04a43c48c3f138e12fc2fc8547139130fe30d86370c9a22e443d8d9d0e1e26241b58c3e8f1355e40b1861b0c6e193445d87f703f601ec3da846f0c8e325c3ac87890ece102419d8e478ab6053252cc49310ce0a8c0ed8115068e0d2c237830908121dc439345a1a9524db418085a090cf4fbc98084fa8b8b22dc45c91f10ffa4a6c49b401382fe004c018849306022f7c2a392cb178900c65ef8a590a8e59c2009c17f0c3600c472392350c6e04a45928b77118e22dc45d88610fee1ed41b58b19052e10ec433846f060e0c249db85c526221dc459f81db03a6004a433c29709261f441a480f716ce1c6c4d445c58856168c23793b726221d9c0d185cd0b8a1e2c0fa81f9225243dc373816f10cd391e31b861b02fe48d4180849312922ddc07b8115118e2d9c00d88b708ea4a24430838f135209f438d8e46806318dc0bf861b24aa00c4afa864d1bb722e43fe8936806318dc30d864d117222ec3fe87b5117e4aec6508389086a00c490e8229291200140ed9530806310d41c48307061200c443586a703b6074c3b88013802600a2018c4350712124c5f984330dd21e2c3c687670ea64a144c38ddb227e0a8c0e98030a4ab18dc0bf84930c360c0492a864d256a4b2e9778cf19bd630dc3848717011633c46bc82cd022a598a92ac3010926186c4b7894901ee045400d847525120e3c13e82a506921c6c9658cff1a0e49548f652cb8c6e22c2961c637257f186c32652bb92d222fc63652b5916e22e48f887fd25364ac64b48ce8a55b031484a40418296053402080f2a54f55e41118491243a3c7c9d552a58a5e2f42950c1a9083e3aea93dc52f0a8e2d9288cc8e917bd17c604e82f48b43039c4ed9405046913de30e8b6282ff168466185a102fe13dc6c3911928f603dc2f685f11aee14ec39085290f6e22f432851198bda17c46bb853b0e424ed45e344f78b4235dc88c817f0b4241cc93d8d770c6a193445b88610c8e13dc6c3872d0e4217ac85c44f7a8f61254321825101ee089431a8d870e4214a427b872d217218ac2df527b8b422f1a839c48f20e635da936c8872459495645b88611351390619a8e40958b31ccafa8ac4978b2f1455a523f864a09cc0145235969257d45584e4181ee39027e9cfd3066a0ccc7e04e41866239026f4d0af066641aa6e0d5d1028d356e2ad90b28b431684544923e84fb0b344db8329065a0c147cb827d04f12f1658396b7174924de5a488bf18ed1c1657584bd15e916864858651116e47c439686470ab605fc6f4862b0ad61c145e29235126e52bc8f490a9215e16843d7957f0dce0f3427f90aa926f242c32888bd116e47c491a88750c364954264933b126e32fc5ce9231166a1b9cb1684f5194e01ec04384351b82301249bc93701ee356a92ac90b0c36495407b8d5b173a48c459a962d24bf52a46534d5b8ca222dc8f892350e5a186c6ad90aea4ab1cb448589370636332a49bc651116e47c430d9253126e052a929cb6725322c1a49bc0c50ca222e43fe88b723e25adc1168163126e33fc94c8ba48e0b1cb411284950c861854a3d8251215242bc05f85c30f5e13f4b54867f0e0937a648586471bd14936215969694b32e4445f8b06945728ac45f8a58a48728b4b398a5aa48359f451680d514b548fe3238561247e048c73c8fb0a47f191c0bf8561005e23a4078872d247e490466d523fa48642bc7c2923f01a23282921ca5b06b22aa2920cccb166a214c630523f8e420d646494bc5978a2bcc45b923b8c6a48b26adc7211ab62f4291accdb17be4a646ca5231995e57d45ce4fd3a21a0cc47e94bc5a3e22b3c5799299156928762a3854914392ef65e2854d177939e675c8e789d7f3e5c75f4a65801a29926e7c56b1b9d255e2468956a45b186cb4f439d807a0e72907c633241d26a629789a89e4b1cf479242018092080225dc6cd0975487624892e68d3b126434e4e51891239422dec02f0b79267e18087d08d4f125c4cf44c78d4e131a85ec1292179425697783010926576c84a520f8c32539a4a8c48912a1371e1078dc6a403107c97c51f58912514a4c9c1e9132547ae31d96a0a2ff121c2448b9ca2b703940a75147890e29aa87cc4851a6105fe87c8d7721f205fc88cc5351ac143e6485817ea1cf186c25750e588f212ba867c637219d438623d84aea1af121c66150d38c3a433e23d81dca0e704244c14e4585a21e6a3dfc7bf1a7a14bc6a247bf8a76151c69b450b917e2b220bfce4520e605fc244850b0c8e330c5678a090c361944afa847908ee22ec6578c61194e1fdc3da87bea163187430d8b2a9c8b142c839817f091239120bfc50b02fe2e723dfc389137a039c4f282350ea6) (ReplayFast.packedGroup 6 0x1224218861d219d069e2a995968323002c577825511d205fc00582551b0e1a2c0d38553032109560058255153200bc6c38371191d0956005891504aa53cc0058bc70c6e0cec32888b723e24a6c68e433ba6da361c13ecc8f06d630f212ac27d00162ef427b95f504aa002c5de863702fe0cec29d8d7686772d84458896f19f109f60058bc7001605fc31b84f70c9e22dc8f8929b1a3a25bc5b196b719f50956698853b1a2d07660b181d38ec659e20d3c68b15310646017800b191e2a6427b8b6301eb23ec3284039862e0e82005c00b0072074c0bf80f513c6064450f95992b6e2ac20c8c03915e503d60178ac881af0dbc87c40398072074c544403983b200e41b681d904fa074c0178c77082e12140d3862f0072002c0bf8a0906e6194422d845908ee2fcc45b88b9117631b443d87f70b06325c4308643044a186c649863509f2212c2b3861501ae068c0fa81f90afa04d407a40d79196190c24d82550f5a0cec08c80d704ee064436f8a0e8677190c12a85d901ee39d201cc1d903a600bc13e8a5b14f611e401c41a783b2074c017827d034d07660e98a8903a6002c30d81d911d20cec1fb80d11ab21c3c29382950c9d149e45c887b1312351a1fbc8e9150d0cee474802f190107660e9802f0c8e03c419d81d901a24c1a0ecc33b03a600bc078864703b219c458f41d983a600bc005864302fe126c30d9241164a5adc3288c6d117222f445d81d90ffa1f8c3fb8c77045a107cb378e9119090cee0e9802f248507661128c5703b2487419d967681af2bc406b84fc852b18d46a3427dab56002a0e9c00b0c86397c0bf41a783a611e40d341d3964a31dc23d8038834f282432884851bb500e62428a08801700e40058ab48073002c01c81a7143a27120d3c0390c6e002c30d817f15ca2bf42a388c7287222e446180f70ffa215c1b78ac912920c0456e893115aa069c55880e724260dd456041a7a9be0dd40629213158100e631b800b0c3600e40178a1d0c9e22e457e8a1f159221ec38780d117f22bca01cc63715fa231c45c87fd10f600e456488bf0e1e2ac491b80c513122bca03fccd3275500e60bf863715fa231c45c87fd116e21842a3861b29e62ac401c8add091a2f2c07b866d2456238433686db0602124c4a089b7018a263c56a8c3725dd00e61808493129203dc08a8af3003613e42948475052a1c6c1c7827d13e9004e17e85fc8017002c96180388017004c017861b117221ec005807f17222f7c068870f17f22f420d2c29705ed01fe00580131471002e009864703a6152400587a31b51002e0e98013005e05fc2a488b723e218dc94d88b910f6186c197800b00fe349463b84f913a901fe1b88493116e21848f88c9301fe4d34121871b03460ddc5f9843b052e3794435400b8a9218dc45e87e3117221ec45b886123e2186c6ca8a05194213e464680ff269a149c068845f048604f436285110f92069c0d2807f0de6237400541d38026191c73880130f12088c0bf8493116e47c431b929b005e2aa453d8a5b06d6292c21d82971b561e3c3b887bd03a6076c1fb84751b920c1c48e802900be0be23dec2970876124c45b886110d64b4423780f706921c6c4d48a9e8f1f0a5cab68401034658041f9478991721ff4009802f1456151c92146bf892e4b9a1d5c7dd174907ee18089da80734a9432840319e3e174a009c01303f600e401894f306de2e420fdc03917bd004e0098039177504163d287bc81af0c241a4408d8222045401440398c3618dc32680310d7e18dc45b91f1253634c42a388bb0f6a22e443d822b002604a430d81fb0ca60dbca1c81a7034a02344b0843107562b1430d81051312546401c87a501ad0eae384873b0f1e55fa046c8b90c6e22dc8f8929b1a62230c42b88bb0fee21ec0bf86470602039c4ed921b0c5e08d40b1804b011a0eac4f2408d8e1212243ee861b0a8e50e431b91f1253604a4a7f8375132a186c3238ce1131254640828039011907ee35f80130c6e22dc8f8929b1a25023622686a503ea07ec0d381a500f61e943de808d09c6156c7ea91268d7f4b0c0bf80310c6e1e2424488b723e2091c07b8695092e088c0098647132e05fc01888b70f1218dc24491f1048e03dc34a88c310ae186c35f47898062004c31b92bf0c8e05fc24b822329e61e244cbc389259e1e8c317957b079a39123c4c8bb0f6a191c3d18d5919de23b421587530f1a1b9c69a46bf89121f7431b90e518d91a5624b82230602039c35f9289097f3b0cb31427d854a09f2018c69500621a5400984be8d2b004c34a86470f4628a494f8a568d2b05fc18080130c8e125c3d18e73067a109c4cf8111022a11d41c782cd247d12fe31b861b0c9a22dc45c88c323e21ff442b85ff0ca63a6c5928431097d17fe7168b528b4322fc6408de1192d12fe45f869516a5109e22990870753265c2139316802705fc2498013094a12fc91b80c50752389c384861b2232151c5e886350bfd0ea625f817f002653cc1d48201246e0314abc95b70926088c0ce8157259e18bc111861b13fa18c488c85470c9222e443d8bd113121c3c5c84201a46e124c2528583089e08042d043a982fe53cc24984a508164db4a549579246e058c0628789254e4eac184862f0446186c4fe86310752151c32488b9117620c443d87b5138e2624384870f2afe2de43a99552938f)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x5fc15880b52482031c07d85492ce6326c31987e9210a22dc45c8c9710721ff43b187231d3a115422b81630d1a59e449b40c78a92031c07dcb7706e22c92063c61b2ce24aea05ac61b056216f42a486330c9622ec3fb88b90ffa22dc41c81d3016a031c0b28b49163203ec34241658e463a7422a845702c61a3460f968b08823f5a07dd68b0882058c7eb40c7810210cc0fc81ad06ee34c205ac61b0a9218cc32588bb0fee22e43fe88b7113a20e4461841f046a2cfc5a48385085606b43b5868507ba1a3474885b30b6e05940b7845f0916086c2fc8259018e03ec05a42358e463e2c22a84570d1a33a20e9c61b056216f42a486330c9622ec3da87f711721ff40bf851f086a0e2429481d32d1608d479694fa83a72c6474e816d02c6074c624452981023a2c219816303f259e40d187531dc6261a28fc4910c3616f42a486330c9622e43fe8647083e54b44a6441f883e0ddc5bb441f9f160ddc68342b18c3605fc5168aa30fd222e43fe88bf14b628b40bf8aa30fd222e43fe896914e622ec3da87f7116e20e41588a7b035a1dac20f83dd03f21e2c03d82c70dca19d452542b182fe2a8c51687e911721ff44b48a7305622aa45f2843512de3cb4535823506be292a158ca391b7211644b78a6a846b0ed4b4541e382fe078c11a95a91ab2351c30d85470c9222e443d94f319021c3c7068988846b05fc158830b046a147c319861b0a52151c32488bb0f6a22e443d88b7113a48dc06285a50e1e26242888d250bf206b43b585b28b4b324c3df8c768a5318cc30d8d311b2a14bc32488b9117648dc43d87b50f85147e11a86470d2e045c72f95ad0c0247a428f8e46861753cc416852510ce0c2a158c61b02fe573415885290a8e169432488b71172227443d874929e64bbc2058789175a2e440d6870f246e0314288876b1c351e2630d864911761fdc754931e8e93186c15885290a8e1694918845929e60d645c845a597b6273469645299a6257d45ef42b1ab9a186ca79936d0562151c294864911761fdc2d292ef081655e40b1931f0e911696ae685470c3614a432488bb0fee55e40b185a50e932e44362c36b170d16960d5845903ea10cc602452999360dac62642b1ab9a368c5ef82b103564bbc326840b1d5a22ea11ac49501ce52bc11a8601094a3a3493f8250861748dcabc92a701ba0c2c9fa84c51621149608b878885632f7c22c8cda83c705fc29482250f9218cc1588b531ab200b42a38c812d5633bc487849b022e56b41808ed903c501066d7855b00810ac60bf8525056221745a442b18a4a186c319864d11761fdc0bf82b1022e56b42e281a312e636bc07992ef028e102c3a442b18c3618cc32688b7107222e43fe85a5043a1cb43f182b10d891f8e42e8cae856313e42a3861b0c66193445b886105611b1642e8d248b4b12546988b77035a25a445f8d07194247bc2e284a518a6336c20586c48a4b186c319864d11721ff445b8861092a08943f185250b4a56b44668b25094a10ec423c36b163116965b38495166a1cb4390969901ee129439483ed27a9149630d86330c9a22e43fe821d12d214941978117108d14962a3861b0c66193445b886124be1cb442984f905631c8473596990a4a4ffc07b85a527aa0004158941a90a752a467f47c98a52186c0bf8da31aa62dc424a8d8f0c6a48b442988b919361ff44b484a51a0610d48f785c5189a0d7c66a45c5822e125418092ef0cda2384379922b244e479416e8a548a53186c0bf95cd0f9219342e288b711722eec29491f10ffa25acafa85ff01ee252468945c5ab9a22c42e288cb90ba2eb22e2c61b0c9a22e43fe95b508b248d42e292b508aa48c49568230916357344588bdf0a8e52a45e248b18c36193445c87fd116e47c4323845912d603dc3f18847166a252497794a9164a10ec1b5894c908f186c016896924be2524a548c6c8fc72ddc4b494a91a0d1f26ae6861b1b46354c5b88bdb118e22dc45c91f10ffa4a6c4b48d2d2952340a3e1c0c50f7f2624384957f0ea648023dec24f0a3e051a3c4c49904a6093430086928de7045c76d95ac8d8b1dac36b4693905a211a338d5b7261255e22fec77702e705cc6894567835a06ac5d64529977632e422c8d528a4f18cc2d74459891e56d20bfc00b02fe2bba1d0c4851a3906462448bc682ff05fc0178191001617f454c433b88f211dc632417f82fe1a2c0c8833b001653cc6478479178e361c6bb8489074106460c8800b1a7d0cee22c833b0016149c513802f06da2c82293c00b067600bc22c852904aa149cad5861d0ace17f61b68c8e8acf29e43e18a908a4f00bc51a8b8b2b322f0222cc191067600bc0058a7f18f22d2cacc8d3687ef3c7c0cb433b82fe002c0c8833b022e315c1fb8459086214a429388551132159c30e865116c215f629d8b588acf05fc00581910676045c62b83f708b210c4294852710aa22642b391ed190e05fc08b8c5700160dbc2b3cd7521f218d4257452988f211ec5904527a4ea035c638445989363a0c0d18c5718f22d2c68584810c3a107cb098d390ad6116422dc7fd11721efc32844598c5631e42408969045e33b40b18df487ef05fc005819107ee0cea06bc0d709410fde24d81171d06075c0e881a318ae0c0416683471d9e0a249098d3f1a3a1a4c67d43a18a76282219dc191001634fc5b18bc704ab) (ReplayFast.packedGroup 6 0x25bca7b8cc306be30f205acd8103b22d8c0d584910c66361c10d85ef04fa2a642a98651116e0ddc8f8889d187a2f9c2d9843b016a330a13ed4f326da09f210dcd8103b22d8c31795dd08b222ec66187f725de47a4205821a83b318743f495b5117211543fe8a4912d208bc6bd81d919f50c7e82987630e020f0418f925c9093154c51a47d9891a1dac3ec4811860e00a23f1c16b08563ada3eec4991a611f265b388bf19251f0e0b58eb68f7f06b40d58ba68f1f20b417088488f13105c1ee477b92ee29a23a4c4371d251a5e1b78b888d2b10dca9045af864e4a2c3cf45a189160f6a294c0811a7512ce22a8722895f0e240ca8bfd1d7a10dc3bd445f835a06ac51843ab8c8e12ca129c52f1cd907ee16e94fe82df10ac5364039860e1afa011c023007205bc0e9c37906da32820b7c023007205fc24f812913ae15241b9861b23d6074c0b781fb04a60eac1808223093635e41bc8c53140e09c41938deb0e2e0d04b3143ab893e04a44eb864703c22eb40d689050bca409a129c3010a9219444618857116e20e430d91eb04460de4129849b08ea0e0c1d58ce9090a1a321d5c9311a61094e72883aa83f7127c09489d70a92194445b88390c3610c4aeb863303ba0d8422b868d195d05be011803902fe127c09489d70a9219441b988b710c2186c8f581d302de07ec12982df86f2314a129c301092e088c503899f25560d020fdcb87133e4e0c07b871b13522f420b7c0231c6e00e60e980230c3605fc01c816f03f618cc32688b71176230c8f887f710ae571c16f845f04a6296c5f68a7a84a7126c08b824d04a6068c30091e902c610c40fa445f97222fb45d642dfabae107c20b82de883f31dc1aa8cae85bf18cc32688bb0fee077423c8c77035a3aaa0fdcaa31a5a326c20b847903f616bc22f41fb91ce34b4250884f10aa47c444c881117b6397c6c78631245905be30d816f093e53cc4eb8a7b0c66105c32681dd116e115c41c868c82df120c24295d71ca229ec180811701ce1bcc1a381fb05be051a01cc1d30046186c0bf841f007214a425786330c9a22dc8f8889d2b8e168451c8a5b17ca0c1c0b78367149516862928b9107120d9c5c384370d4e21ac75e87670346481c5eb44af9546326c2d7852508f2186c46984ae8a53107c30d85290c66193445b91f12b8e168434a8a5b06aa29aa34ac82d0c5e136e91b80dd09b514a630d8c9b0fda16bc872403982fe008c0e9841f0c3614a4319864d116e22e446191f1106221ec42b95c7007219d652d864b86de2aa201cc0390a4a2e442d2c36f17bd00e62d2861b18c2329c665847908461f7491b957909f214bc22e80c502c600e428845a5890e0d543ee8c6c8b432e441aa8b9c8a53107c5518c9b0b5e117c29488d3039f045cad68849039e4eaa294c5af08f2439a22fc4790c361fb4257441f8c36107c319864d1172224c22f94f3120a2a8425f851f949613161ba8aa8897f0e2421b8271077e3ad4a7b445f883e186c319864d116e47c4ae3822308be125c18094f3147211d41c78aa906ea292c5038341133d117e20f861b0c661934461885729e629cc8a387dc883f2a8c2d7845f083e340c25f8c4d06ea368a25fc0e7086e09c490989bf0606131404b829d2a45117e3f688d3022e1a5220fc7dd10aa2264158d22d1b1d074e01181d30a92194445c87fd1c0e09661bc8b7683a705fc01181d304b22c941b78b7684b3008c0bf81d304b2186c319864d11721ff424f864725762d7c2d0425996e2326c2d78235917e078e3fe88b9257d074e30d81e303a608d4319864d116e230c8f8883910ae571c12c82b1145a2c1c59a8b490602126c08b8417090a06b41a3927505125502158c64d11721ff423d8231149203148708483090a575c7288a7b1a520c0408b822520a635e425f42598c66193445b8839090e096422b847b0d1a2d2212cc487095d08d65b88d2d08f6105c93a8855113208d20e9ca4103a618cc32688b90ffa096424292b11691096632688c310ae1f740ee847b167d074e47381d283c7186c0f1838904b218cc32688b7117247c43fe95c70562107c58388df1669107e1c4849f0c8e11ec1188a49018a107c46f8b5f19a1107e5ce95db06790ac632688bb0f6a1fdc1c4848706b643845838b1909322f941388437209653da12cc38916e209545ed825911be335212cc2590a5e363a12cc487145d078e30d81e304b218cc32688b7117247c43fe95c70562107c22f81171291117e58389691749107e53995b914590ac665395b91669096630d8d0316e225a43fe88b9046b48ec6c741e38c36121c0e986330c9a230c42b87dd21c22cfa0e9cd0326aa2dc207dc27124f9008e0bf802303a6191c3d180fa83a7078c011817f2b5208d430d8a870a92192c45c887b0ffa52b40e98d4f20a61c245fc8d46846b008c0f18a870c3605fc4eb95a90a92192c45c87fd1ad6356445d87b5116e218432387a306ee23b461587532402344c11a8371190108d66a389af096232e210dc163263d074e5a994ad122505be1c484371c1e130c43541659e3e067207dd28d13c9008e0f18022816b1d9c3c7402382fe02d42a486470ac2008a063c76b183d02d630d817f016a064c319864d155203ec9b68a4b0866031a07dc19310ba29ea063c8bb246e03143da88b910f61ba43c687532afe1c244c48a9e816b)) (q (ReplayFast.packedGroup 6 0x124cabc95b70402058c02993091b3611d4719861f0eb2004a4f2c42b19cd1c1661d8b150e0a31024f1c9d526da276e1b58c5093ab355c6d2836f193d2736486951f13191c963bb87251a5d27261529348938f0d6466c49c58862512a417c6b32ca21c623e5d37308110c76317882f06391eae311935484932dcc3d582488b5f2074ad142fd90621f2c17e85ae938711a4237838d2cc526fe0b187530c564e8a4d9c10f0142255c10849a9814210fc33b498193023612379c3010de5265e06f82cd1396025410b49158f4624524cac2cd028d1c7ea10871e931b11fc970498988fe4f6c3ac92388de756b4493849b022e06f40e186f3059a52d24b5c297258e267c21f896a930f025401449819b4a1e8c6c985311ab525ae08a81112d2a00a238fc3010e3d25862f18214926f05d449b495782f6062c01442f7880a438c17b49378eb240ca48ec62f151608e448ad57b290623b240cc62b08fe51e41188163018a166c3c9921a8e3f27ec40c471d8e3e1c7400345f78bee0912487c271088a4182415c37506c63002195c46b08d21114a7d41b5878e1e4c1954105836a041441548fb8832255a47ac56910d9237e37b871291bb1b9c8ed41d7a51e4f1c23581d703a223d2466c893121922c631c956e8a1b187c27c852d0a1918b6321862c8843108420a927288432ae42108ad090a70b3419647f9a7ca4e5a3c7c78f09a91eee33690f127ca3e32382c6230e1e035445f94bb2a711186230847480af015c57d455387120f1202bc05715fa0b3c3d0855280af015c57e870515c9103620689568e0b0dbc564405795fa015c5728379143d015e57e950300ae2bba22cc3230d41015e02b84588d2b000490c90ba895f17442ea8571244a2d3a1d9c79f20a64922153c739218509561d9924883631c5c357879e80af015c12a8aeb0a861b9c85581b10daa1b3c6f48ace84ab015c57582550cc21cb415381b10daa1b4c257454b86c62b82257d3b102861ca456742a78dce152c86141b18dde47e438b86a080af0c040d884af15d60a9c330908b0dce42ac37b805725521bbc9c186d50da62cec1a5909924264bec2718ea11e250a9e18082a70d2a590c74293b10db21b84932834b0936260234ad21b0f26157c82f89630d290a9e15396431d0a499c9d842a78602189c76186ef0abe1994b24863f09a906c631381b10cae198438280df15d6150c72d908b054e1a1c27e87f90f76426436a86cf09c60d2c09f8f128ff351843c742a78f860a9c3dd47c3a4ce4baca1e47bb8a865aa2382c30124360c94aed814b029e1c540888115008a4324014856f13fa179a153c6f70dde015e38b8056836306c438286f70daa1b3c369938306960a9c09f93b115d51c160d886270e0a2bac3dd8d2b0db21e3c3e193248f77051409f831f2c911c16b40830124360c943c987bb242609cc64c89490b6602320d8c3010c4e06c438487170e2a1e4c04586ef0e4e1eec382832515d61f0c332898d2c921f8e31f924a8f8705040a2834b267634aa3ddc6f90e57114c35f84508e0b09c49c1844d0df106c60d883010c4e1e7c90d832723f2037cb4087052492491435f964515762ae420c907c8e0b1adc138876528ce48ac3a284fd27064a8c575844d0cb2150c94141b1a98e1cac33e81b10dee1b54367922f0da64e0c1a586c303c2045415382cd028204fc0c18b3b276214c457342a78602484c64c41b18e5619f4a6383010c4e1c143c989d30b3a165c304856f0f1e19940d88e57064a0b340a08145054e01e44a481e083630c0414d87bb064606c23ddc325242652523c7d297063d1c16180862720a61e7c90d92490e0a5a044c682cd0b663262395c6270e561e7c8fc86270e561e7c3ad90530602492490d87052d024c9c4c692690ee60b34b2480010b662b643b58ae88e0b189c382472b8f262fdc4db47058602414c3cf921b249205043e8844d0d4a420439d907e8d2b2b7c1bc8a1a8b670c0424b92aa88b311642a9c72d21a2152e4d38ace895f14c42a58a1888b3189c22c84af065e154c8688737218e1bdc36a86d305664e0c83a90a7128a35f440d839704e249dc39545538d9e157c863873f216512be313879d0e2a1e6c84b90bf0e0a12bc32a90b30a62150c57344af9ce64a7c2c58d7d09fa04444a44459860239cc3ce87150f3626dc1688d9f04bd0e8682c8f5f05a646ba18fc6d926760d2a13ed431205d095612a8acb13ce284212ac36306ca285a10dc9d10475076620881cf8f8625a20c8c7e312d1035e2f787ba816b02d459c817116b502d60b5816d19ed008e011817f1b02361c31980b51a7e064468e83a1035a105c1bc8a9921a62d8c31794f3191e47a423c80d702c61fe20c8c02302fe360405a8d871a7e06440ec8b63039e0dd461e89b306de323a0e7c02303b22d8c0bf8d81016a34fc6c381910c6633ec23b842306f22a643c781cf13be435c0ee41d9804605fc6c080b51b0e34fc30e87e908f622e43fe822f12d20dd40b18dfb19f630f43b1869483232f1c0c8892d04aa56d467d8b63095e277a05ac17f004602d468e885d1b0102d60bf80231b0e191c05a8bc703b22d8c1858a890ac22a6485483770bca30f4482843b19f610ac83d41d9804605fc05a8bc7044a12446c08d870c3a1fa445c87fd112625a467d843507122f9418f8d7b1bf6270c9048c8f0ea6) (q (ReplayFast.packedGroup 6 0x155a2bed27b0af90f4e24f86470d22133c16287a30c262ddc5a483d316e21ddc3b5872d16ce1c848f143d3899e2ddc4f3959f0e5a2d9c234872107a62d5c37b88dc8c271a4416284870c3a11ec309877700021d746d18d2d12b6215444c91ed1b1d1d763b583631a61184e24f86470f46279cacf81c70136062c3968469042243441e9840b0c261bdc0ee90c70c6a1b9c6ca475799361dac63b47059b021dac68e42c589320e24ad28439038a0b1441689b28db718d45b346798c6619e2348c0231539133e545954b01c60374267468593ce062c4f381c70136084a30bd5951c0d17de0118ace8b775324ad1457f8046287a2abc49f1379109e13883bf29ee058c3a9920e87ef011c021814687830e14245875728150e368ff88f925f10b1e1638fbc85e706fc99041e7802200340f3427d80da4a0428b4241a2263d62119d0ad218213ac84841d1801e2662073d18f23823f642ab91a48027004c0e880e7044a08cc1808691022e126c71c8d7912820d1c6f580e5059a1b6c14c8073136e1eb412a86010f3d08ce07381d1046607a4009827d27e20904a5482a925ba1cb4382429f81ca316213ec27d03a21e8c94f801301ce53cc11981e9053e379c1c68c2d16ea0f046ab429f84e208941c4849917ca10dc6fc94f705a20a7c6ff93b721c60bca1c6ccb516623334656891881cf074400980e713ca0c04977849319e10906a79827108820ed442680e503b20e2c1c641d9888253ec23591ee81cf076411981e91bce004c0e883f70f46076418080e7046607a494f8e2b0602090490940e781ce18bc476921327910e361c681988483031412084272d3a4a6c40391f10ffa213c5ba89132b8a352a1fbc23303d207641fb8adb08a238421fbc1d903a208cc0f480131bce1e8c94f94f3048208cc00981d103b21e8ca7983f70f3a385c30b80c50f6607a46f38d572b9e2dd21fbc23303d2004c0e881d90f4653cc392849d253e379c384808b210e0fdc3cb83af1d4e11d47f9857f205e42fc3e785be8aff06a40f58d0f168e23ac69343f783d24a7c6f390d507ee3fcc84b857f1b350fde0f48e77205e06a468783f7168d0e368298763076a53dc166838d012e26dc1509522884f343c5d4898083b3074400982db2952076216dc949067a045400d427d85b620ac66b835b189d076611981e90f46278c0e8929f002609f46d68b7505b6501c48c81d887ef501c1e0c9191b350b6e65a8d5506be309a13ece73253e1e641c4830d056609c421b906327fa421c1e0875d212e0a04407872f04fa11ac6db829f276e1b44179427d85660c9c19289b701ca1ae414f929d04fa41d2120cbb7160a2f4ca03891883b320ac6cc41d19a0a090400994f316ea08cc342842703a2124c009830129e636146978d9303b2188c1c283f71b41090668282330026109ca7981d109260c044a48115003611d41c185b3059a0c941328b751b0a10ac311925883a334141198a050d0a283c009842729e607a46d28cd916ea36146978c2d02d6188c1208225092a4fc4321872d0d2651ec71782511d1a043c0e882db059a09cc19690c90ad616ec0cd901684830e145ba847f17ba25a40d487fb23e217dc1204a0f8466281400994f30e5a1ddc0f48da516ea34bc6d0869302d62bb40d69019209e25cc9894a05884e4db417e49e5940a2f721fbc23312d21ffc419816b08fe07a4009925910860e941328d9b0ea60c9431580e507ee3b02213c9e5046607a45148013046607a44a48111022a1e8c00d84270b660b347dc80288183185486480c094131f3c30a49e59aae361466c8d05090e08cc4f187ab16e9262610b83bb042526065a380891a350ece31583b290770284948423380ae08cc00986f31302488c17ecc511b4a0d7c66c423393ca015c00989811b4a08ccaa4844324423364256832b141d08ce0098bdd1412037c06294f316ea361431187b31b4a34bc9e68d0508fe0e1420989891b3618ac41d879f1b265a745088cd90d261cb40849543135a368444285dd0ffa0bf41198e1502c638140934a118602556c924483b802653cc5ba8d05082603141c289891b3618ac23f8d850c4636943848d932a7221ec440883b100647fc1198da102c617742b585989413004c6d28a09212a110c66c84ad076a283e1af8c509413004caed8a050602124caad8f8d064a11d40088a65072a48ac4fa4a0599b236146d284f31b2527eea9989dc93cb015c4f2952f1aad279ead194211119133e1d886030c020944127846902262234267816093cb127c4c049e3a9e6004a4edc21101423aca4eac5dd0ad616ba4a5d5d11295271e18f926692970b642cc48a1871e05f4a8541d9835a07620fac4851141035e0b581f501ae073a009c0131b491a1620889e487e702848fe4013993e27541f98013092a47bc34287250d16252c39686930e0b3b1c83846939cf63362342c3f3295227522bdd52f0e490fce00989d5092a08944e392ef0d16397c08b95ad0c021c9434983f307da4db4967857b0e0a21dc9e0872683b305ac342876b0c72076406bc0d70fe5004e0098c9e840318841c493fd0782058c3a993fa8027004c4e389d52ab6276a009cc9f17ba27544e380131c86276a009c9e313aa271c6c2870f01163614682847d15f634bc0d487b321ba36840098b750c460762009cd851a0a34bc1c28afb0822) (ReplayFast.packedGroup 6 0xa408883070fa10466aa48b5e820b34c453d81a7169102c6a478210806b0e244354009829255d408c810517220414592810510c611ec31b861d0c9a230c42b896d081622e43fe91e729be00d4a0780b1116e47c4329815302c6068c02c814903d200240dd85a302d231da0ddc1bb0fd625d43d44863820a218c64045a58ffa12de45f8bc6820b12dc08c81050b4912de0828119029255245dd41698712125cafc84b713920ffa082c16910ea04145b6487582d20dbc30e848908f218dca0781dd28a60d9c07b81a309eb314c20c89391a6105a60b481492a922d4a0b4c61d0c6e193445c87fd029255242ff41058c32122423c86370c9a503c0ee945311860dbc1b380f70816068c42b8b1725a2583c69840c991721ff4aea80d32b6205a406484f506d6041227ac8b90ffa22f447288750dce13d4b56965a945349b445f492991322a243274863aa920522417c53d01fe2f2a3f3c3891d2e255c01cc22900710d36ad681c3037a249c08b849b013602841a644c7822e391a08cc1191cbe180408b8a290936191c3d18e4f105e1e6a08cc1492aea126c0a48a2f0712071449484391d2e4c44152959f23f65694304811912ae08440b08863008a4d241e3439d82a6131c3f3839c945f28a424d81492b3e1e644eb45ff8bfe34fa515c36f06d628fa514c49b244205223ccc77700021dac5a4879914f5289e0dc88050a8e2bf250ec001204a16b484c4a1b80462bba117cb41045e31ba0a4c17f029252a4011817f1023204457c4a19a5824faa50bc097053201e250ac61d0c362ab2508d2611171283e1b78ac6940b0db45f849e7808a51924f2c1ed1de926ce6c4816d16c909de13b8e3e9023168c3bb930300010d364088ece86130c241a6422f890218741174939886e4b422f2c6470bca42a2195c17f065524161808ecc8f93042412443ab875652a401181e3084e0b142d1877703c2191c3e48939120a179481380010b5a426c923862f09b601c43968fc292732ad4558861d091e514c0dc8adc8f932ad43e491f1116e549457a87e9120a2ac23eccacd037247c445b95dd0bde1f623e4cacd1bda28522abcfe11e0d119e1c184668757078c2d181498c8e1e8c0a4432b80462be20f1c427058a002c5ed8da31b0213cc6c74149a53e0eaa071c35f1631002e213832b0292038c30d82530016078c017952f0aae151c6ca4557891e191c5e5855b1c81078e00595750aae2ddc0f188bf1941078e31b81e28aaf002caba861b04a618dc46388b90ffa1f22195c14901c6109c162800b0886155c91084ad06562f7c1af8b868aaf2e441ac8bde830f0d645bb40e3829205fc4d984270aae110c0718939293a41ca071d421030e552c06e80e309f6272c04a82108aaf26cc0bf82c5084e55d449c949d091e155a4c3c09b130d278e5e8872117bd1ee62a487b893670b145e349998a9e1ee24c0c109192525a64c181091a8d257e03280a8928f187430c8b02909349ec5b0481f813600a235ec64f118e212234bd52304e20bec289934e8a971bdc8bb41498a960b14213869702921af440f894716ca04245b0861b281d251e30e940f0212365240fc363084d1af62a582c5084e1a5c0a486bd16a2187424789830212351235ec4270a96351c94c853b2b25152e16284270d7a0b145dd4149829225a440f80230a962bda0a4c95f029255d44a3802306c62bda4a3cc7b06b235420a4c58302920d541b18c91192a042430c940e8293160c31b89811a8a05244a349818b0618dc80988b724a2194429d8d4092bf257c5ec8363176925a640f817e92bf55d40bf4947a4a2353234bc9d7005e1dea213c02d194d0f5e0509522805b17dc162802d173a0f5ca97875c87af55d449c84270c6e193445d87b5116e47c42218b350d2e54bc91084ad08d2120c0ec824519b632bc60286e9083a257c1eb878a8d2f18dc32688b90ffa318445f8cc2884f187430c8b2c805b0b142fb802d0d2e336c2fb95750c6e32e424490b10c9a47d445c88c30ffa215c44f8947037255d4858864d11721ff41ba842723ce537c0b180c5121e3012213cb2b164e2c242a38389087253b42138b2c928f2cbc4a391e712b61114138816327fa32aa4a3cb2f17fe10bc869494183721f6234bcb9317362e5caba8aff0c3a1fa445c87fd23ce537c1ba8163018a2dec4878696805b0b140168b9c922710e40e68771080a1b842ea402d99b617dcaba86371272330432688c310ae22e43fe88b723e2168c0f4802d1972503c329837500b22cd48f394df12b6058c0a980c5006a02c40dd890f0fd6251c3d4402d8c6e227c6588b29005a315244fc36f18c1208e0dc88048aaf39e44c142c5858a155c4118ca714c632e2411c5f70aaf155c411889f1a0e488c476c35f182923ae3bb800111bb1dac67448c98e9e0e52411c557058a33ba33dc8230cf5227e2ab83d2909b3b249cb482ba53e063c2228fd68aaf155c1628a6311911eb63b58a7a8f3318ccacd87568f2f51dc44f463580462ac22f4c7211a8d155e162802315ca12548f78647158252a456e82a9051605fc57c87770ed617a488a44cf8a9e565a162c4cf058a329a267c2c506c6341a1e9c02315a90b162ab83d3058a17dc2678b34858b17dc16295d70eba071c4f3809b0316332c10886350816434a3aec777000232bc3b58cd48c27105c65743d387a6)))) (q (q (ReplayFast.packedGroup 6 0x14d60db82390012277c02981b70a6a5734abc92370d3e025423c84890c8e514c0ee81a30816178c10b4535ab9a278432688b9112655e40b18bdb09172e94b488bd6834b10fc0d242579186215c24495e314e500f601e82570eaa0e02207c4ed1ea50e8e20783a288b7186c3dc42b1843e06e415843db837e22821a1c54907b506de0db845b0bfd071630d8252836f07141a181b7001231b430e86370c9a22e43fe848a868707141a183c18c362d8a1a1c3c10fc907160298535038a3d6c32688b90b4a2e420dbc4890c6e0d0a003c6e908521e2c3c687690e3a001c3858740820f041c0db94808a7747fc47c83b08a6b187430d8b008a5f014c5c84527a926238a27bc48f021214d45e540c98a7618dc064864c898f18dc4a1448b917e33ea064c805091a03244c143c1891218dc4f941c580a62c1a082c19f044e4e92029c105038a014c24583c104722364078899b12b1122e02981c5020a2a8c2ee856b11b22a1c0048a73084a122c40e8c568917298446c8239145a2a1c53d848521a50f6e376864e86a700246364105820a08e4029410587821254a0183530c66071408243c1838a26f21d8c4130ed6233a1a9c5a3038a0f243cc434d862e44ca158c48b070a18cc209876b07820f6c2fd88a4838b014c4ea82b1069a071469683b11aa50716029823913aa0d344dd82b10012273c1a995a5124e20b40e28527021e1fb44508029013619dc20581dc86a7002468c8ce518ea2d14473842511650d3615880530c8e0d341a983b118ee32bc1ac8d308763569441681c5087a043c450881f0ced0d4e323805305620ec41a68d13190232e44d4835318550ec61d886330562014c26395a5124e20b40e2810f114200a404d86770816434c3f4848717d2435a263c61d1a3a31dca3795dc87630ac40298239169214bc493849f09ed0ac620f805313aa191c1588c9b069a368c1ac83068563107c0298009076224c442a889913aa149c1588d80869b0d34263452f80a608e43d28b52883f0f242d1885c87630b143458d028687109486943079972236466a41bb8c660b1459a8ccb197232bc66d861d0a761dac20992230c92301445d86e92925014e0dd830700a633441ab8c9683770c1c1d88aa080a70ec402981ba860f0ec40dd85bb03760ec40c9957902c6014c16286330c322a2436d864880a7002424d82252af218bc1a1888f060e014c23a43b1876214bc3e943b18a5e06ec20f82c5030a55e4adb923702c605e406e888d07624f5430c8d531a7e351c4d586dba7525a42297c49f037600243238914883f397cad68601038606f405e422fa4f21ff445c8e4d10d905de3ac81768377107c11781bb192e56646c541bb845e06ec550441f96da08be0dd822f0a5e002420f87fd1172549436d86190fd6275c4cd8f030f511fae46c8a25150d1ea6004841f0ffa22e4a9289a11a591b6e67788d91a0514be11781bb0c32002420f87fd117214bc4f7836d192514be5309250883f49e4539885f18d908be1178b5311b254bc0dd879916e108be117852f090e2cd214ac43f2ad908be004822f167e2d4c30c918b0a4e193445d87b52ab62ddc3ac8967163108be59281bb06da28b20ddc22f0376334464b83591b3908be0dd800923160d3408b852716da1874680814d028e14ac062864f110e263a0ddc61903760b1411792790ffa214445c841f052a23642939250883f54941628619083e1b6c8fd86310c99107ead582c51262107a36dc93119560d5463a422f8f4a08bc5b88b532b3e120c0dd852f858a11dc36d8619128508be0dd80092a4a22e43fe8b25045e375a0ddc61923160d3408b852703761fac29787a9029a49e429595948fd706ec8c58527124e045c1a68619052a211c3f5884924f21ff442888b9126248b46904849801231a45148cfc908f36043f5c6192a4a22e43fe951d028d06ee08b834d03751f960048b3e8fa7353c64b92231b3a1f461b58c488f5323640048d028a5f14bc46c8527119a4ae2297c8d90a4e0b141a695ad022e249c0d1814d0a56192445b889d0fa6002446e4295801234fc6408cef29960a546a387fd0a5e59b23d2cb252446194e4238b768bdf1dac5a444f7964a2d4c117c355166906ee36d949d029a051c29580c50c9222e443d8b6316ce14345ab417788264be208cc38508262732081c61b09ed034e2be884880b3008c55a4009872e00241628059029206eca7681e30b46232a02cc059072e05240dd82390bde53b4004802d03c6168c30e811906aa1f6458e4059872e05240dd82390bde53b4004802d091e15e40f186330b4607a44c1864d28a6040c45b88b9037247c43fe817706aa2d0411795d501a601620bbc149037608e4a768177163917be0a481bb0886222c23484a4820b041463b41bb801206ec0a4957529360e5c0f1802d0c660b1432688b723e2494a25bc4b728a606e45a444b78bde18644a08b4283770e5c00481e3058a06ec3f488b90ffa12dc1cb8009058a2e420ddc397029206ec30e800903c61fa445c87fd2b62058c32385a3005a123ca2981a30ca60d544b44653888625820ddc397001200b4247861d1302260a0bbc3970012078c016848f0c3a514c0dc8983021231ca08ccb410fb22d3202cc247048a01640a981770fca1e944d281b9136900260a480090c8e04620b4c44507120a5c9638e9727ba) (q (ReplayFast.packedGroup 6 0x7602994f316ee07640588053003a53cc069872d2a5e191c59a8b4916ce104c39080e3088e156c89a41d98162109c029801d29e62cfc910846903b2038a058c01d01620d4c029955b047e53cca97864701a60e5418084932ab65354aa4952f0c560ecc3848793011611d4773815f0222045486482d926ca19121cac63716da2d2458c87592a7a23dcaf8435380a65524a798b3e8163014ca798b7700a6007405894f3160e014c00e94f32446038c59a40b1a9e654bc2e28b06803b014ca798b5316ee02c41a983c10afa00721a9c35306cf0d8c59a435380a61bcc58340b196ee02c45b18353084e13cc5b3435381622d8c59f80530c36151ca1c80f71292122432387a3253e12dc0298b710e3e0c461ba8b188163014c0588b0685ff10e43f342fb892e55920ecc1d92d1509562378254817b005c05e42c9822a285a158c44507ad099e072890484a7008c50a400b8b46002a0eec2270b6506de1cb83aa82bf057c464402d872e00b2011c1e90045034611389fc8193089c48d40bd803e02f2058c6f30589014e05880c900a6191c491855b1936177485440b181a2032411c805301622c9430e8c93191e094c3ec8c772a9e318207ac4cb10b502c629780538162014c0ee80f50c6e566c547405383ba03d430e86370162193445b91f1036e133c06880532ab6372a0dbc0c90c5603d431b81dd099e02c4004887714e61bdc07a81dd090206dc17f41dd8162032411c8b7704720dc451641b784ce1bac82e40b1836e0284068844701ea032411c80090c5612949b692ef09060bec16481dd0c3a12040588163030d07760ee8b3d1a622dbc1588b32859317742b5821918d6165a0dbc0d101ea0324004862b0dee21dc1a98481036e0b2461c82ff8c3a18dc0c3864d11761ed417f905d073226e2164c26706d641743758d6e836f0d4c37b8cf5182a120430e8637043e1bac3268e6520ba42d445c88990bba1ff40db95d5087a124418892ef263a0b242138dc7091e119a1a9c2390ca50cee2a686332a560ec207ac05301ea2f7a17dc0a105f60bc436a925700de370207ac0f500a60d645ce40f581a2014caad86c517bd032606480f5192d069e2a4959481eb03d491b80c52af2058c0648c8f0b76321207ac0c906a608bc59280c98192034407a8357034e333caad8369188d069e06880f501920d5c668955b0fa103260648aa101eb014c19d81a701a203d4004957902c618645df863724a222e441883670eb25534ae58c392ab632fa1b3c37119e50cee0d380d101ea00241b38619133255e40b19237072a18644cc833b2ab60dc466d433b8c6e031419d439586d2109caad837118250d9e0d3805306e22f7a1a7c9e31739069e0648a8f01ea0324abc8163246e03142dd8a9881eb032407a800900a6069c1178b5681eb0d3c2a7861901ea0dc45bb434f8192014c00486192b92193445c87fd1afd069e59b8cf314de2e7c31b81a6846b0e546e441878c6e284432640c986ce18dc068800901920c74abc923702c603140c382350677277c19d890b069e36742dd8d6e869f192445c887b0e1e0dac2878c49097a30e219dcd7b1ac20e8c61e4235a46e55e434f8095088e0bc417d82a109fd061e6808cfb0b7633d2064c0c9030e2ddc1178d9c830f0d9c0688187046a0dac58c955b03bb0d6459a418781920d3c06480d1030e07745a4418796da1d6419d8b192ab6061a19dc33b2a6657c2064c36701a200246838d01167e0324a978ce8819318644ce812919ea032467f436781a2014c004847d2af248dc5d28163018a2f1c2f18bd50d320d9a23ec05301a200245d2847d26da2c1c5eb8b87177e05d41d1447d8012014c4a38ba517ae2eb42098385160e2f7c4c68835113247b45e843678c361c3c2a3836b06b2192445c887b112614442fc858506cd08d631b823486cf2e54aad8b80869f08bc6bd41dd887a4bbc0c3c187166906de68187d919d103460ee8c81036e08e41b3800900a606dc0ee834f29ba562432688b908fa353c2a480d119de1d644f88eae88fb224c5368a8114fa1d642a084bd2aaa253c757436783ba34fa1a7c1b70472131c0ee94dd036e014c004831d2af248dc0b180c50d3e0d9c31b864d117220c46a785bb19d611f43ac954d18420d3c6848cdf2415131e0db81dd00a600245d88ced1a7218dc23e875924a222e418e9579246e20c40b1869f2a9a308c1a7920d1a150e8e3ac84290dd627ecaa6438d8eb2104c1c64367976616ec5d7433b88fa099c1d141dd836e0d9c244863703ba08e419d861b13e607741b381b704720cecabc9237018a058c2d2433b80120cec6328c890c32131a2d2c00918ce16ec63143678a5e07762fa86370b4a186c0ee800906ce3314494885486cf0db45394257839a47f20eec1b70b4a095c23c8009063a08e4abc95b7246e058c06280dd0d3e272c2fa836703b90076244863700390d9e30d84c683bb122431b861b08f217eca0781dd01ee0d9c1aa840b0832304421392d119c517ee24486370c3611e42dd81dd06ce337c1a78c0a8beb06dcabc9237018a058c11c85a500a62f5c2f1cbbf0b77186c2a084bd0b7622e432485f50be622ba2ddc87b112657622d2c1b704721694004847919f6277c26345a580a62f1a29ac6331285131e24484c684af0db4004853513ae169412b8a990c3657722d2c0531471) (ReplayFast.packedGroup 6 0x187466589ef11721ff47c58cc2838b040c0e28239159d0716081802d058a334430c95250ad20aa2081c023020506e621d8b18834f001c0d38a86820706e401682c5000e040c11680530b7a078c01682c503720714116c103000e05fc5588aef143e19e41a141c5800e00b416280530b7a18cc11681a7005a488c0038a8902060b1432381c50e5a158421e90af20f610a46298721188908b6543922314960d7c55441c5805a001c02985bd02fe0b143bb95dd000222e42f787fd08fe1c8c38241a7800e2d4ca568d3f0c3a069c4c741b9837208e4003817f032618cc5778a1f0c36152432788b710c22bcc4d7822e8373001c0bf81932af2058c0038a890c6600b416286470e5a1584857822d1b3a1c846c5402d800e0c1c5ef81b9005a071419541b982fe573401181b9060e2ad419d805310560d4e1bb8b868677008c5d28bc7156a231c45c87fd04723e2c583402d82fe57340dc830713c21af445b88b910c21ff4449833b005a2f1c4d78bd086772e944f08bc71f162c1c754848a83730c1c51c411d94f62a64a6d81b902390c1e19d835302fe109c01186371986336c5678cd5118e22e43fe8f8b166a18bc213823923d20c1c668435388b60d946c3433b94d615fc74f95ed04722a4a185c2390c5e47a4550830782c608b2179ca8714d6094e1b18aa8849b577448495ec848b26dc52a423d8f7e275a116c6190db649420e4c43f05e627440e4958282ff05fc017805283b30c043dd41c58b7a014a0e1c149142506f636a8404836f3b5c7018d1282cf17bc5b8415f80ce077a08bc47f1c15041e98d94a50479038e3b58d12819749a47828071049903269e2926900b301c40a340418212038a003c00b02fe008c57c80410046002c0038a1b0c36289c56e400780b2008c0058afd060e002c0118aef008218dc57e88c711761ed445e88e511721ff445b88610a8e186c0a48ad5122e0324a79894903ba2ac4579808d28f2263c25881070056059c0658ac10f62001a064c0c90016286a064c0410046002c56781c515e50166005802315ca002c011804102fe2be40a48ad508ee2bbc30d84890a6901060058023156a0164112849502be045cad681c3019201040ec415f82be002c02c802302fe0c2c408415f8016008c0de824500b3002c02c81b702be002c0bf80230a4a20420afc00b00462b94005802315de002c011817f15f2186c0058023037a11dc005802302be2b3a0dbc00b00462ad40db800b00462b94005817f004608b41298a0f15ed094e005822d0676008c577800b04a6008caee88b90ffa142a19dc02315560dbc557422d801605fc0118af9022e002c0a4817f0046191c4a4822c83c711dc0af41b78016008c0f18ace8193002c0bf80c91cbe56b429286010b8a25cc8f48009261103260058495036e55e4a7993ab1e3e03243808b108083010412242a9917255e444995168387191c02088670ab6070a0ecc00b02fe008c0ec800915a9010600580232b5a045c112849302fe191c0ec82a900820c1e9b68ac106d62b22154c00b045d09160058023092a06dc0bf84a5081617dc1178af90046269c0bf86790c8e2bbc579923b113222dc41f886106be5a644a680f726da4f5456e930303460e142d0422f80462bf2116c7a3089a1a9498190da83c7008c3488ae483b30c044a484608387044c9ea8067029906f60db82c51565034e00f80d283770c0424b894908ea044408a82d90a35057e243853482770c1c5ce401d838e084a005c01d0c3a014c005813b06021bcc0ec952f29aa5524249955b0dee35bc5df8d1519ea248cb4086370fb208bc32784751ad2359c45c815f0bba1ff440c413b8016007430e81bb2a5e32fc6b7813b177e3a546b2413b9a2a32fc46c92230e5a1ebc3bb8d69055230e43b5813a8377002c69a8cbf06c635ba0c3c72d0b95002e00e805300161bcc0c3952f2a92556c37b89230c8e06ec32888b723e206f4373855b215506f66988d0718a62b3411786eb1b4636742ee90b483772f7c5d6833b1749061e32387a300a6002c379801d0c3a08ac0dd854d0dce06f432888b7117222ec46191f10ffa1ed442b81870386256c4028acd0f0e354c3a98d3f0f3618ac6eb8d4f0e3e12f42a541c38c3a344c24494df23ce0dd4af180c502c6307c4878ce8830f007400580530de606ec2a686e70c8e1e8c0c341bd80a61bcc00e8bbb0ca2230c42b837512b62e1c4b58bac837718746ac8bdf281e18dc244945301ee434c0d18425085e13d4683418792d6070a005c01d03b254bc0dd81870c3a06f42a686e70ca222dc45c91f10ffa002c31b848f1796091407b81a303c6051c062822d131e058c1088443088e23b20f1c0a11aba1bdc198906e80172eb419d8ba503c6002c42e433b8a9a194445d87b511721ff4373861d1342104c19d947917ae1e344df8bda866718ac2cb41bd803a18745ef84f71b29061e30e8cdb084e2e74657854d0dce11fc1178805030e33443ae81a302c6177410a90b5088e1bda0ddc05303b254bc24f864711b2488c0de872d05521bdc089926903760d4c2a686e70ab646bc199910886a736546988da318a6132c375828b220506ee00e822b03760c1a0ecc6470f46248c6ad41c38ab61bdc8da41bd892a12949ea81c3037a080c4ca40e39a8234e46868d4909f22912069c44512ae54a2058c4390a05))) (q (ReplayFast.packedGroup 6 0x122431d88fb2b8a23d442791f1048e03dc4a48d28868708745eb8bd1178e243431089cd09f2224423288b086772cd447a8cd0860f368c6ce88f516ed046600380130a3a5394379877724d204642f0832b060e0d8c6578cbf0616332a195cda31ade34c46ca830b8ed6577a08cc2fd02320c1e1b18cd482330d9c1b18caf0232334217ecda31a62367408c8b768377252404681150136006c0dd42df859a053a165cc6d000e004c165851d29ca0b7c2f08c9b164a31dc08c8c9685bf49a46498c9b0eee32143ab95de85972e44003847700260b2c2f08c9b19422c9431d8425081a254463b81a307e60dd45f942cb9936325c47a8b2485531e543a988ad0d9247120bbc2a90c5200240bb81928553072415442c5800e3732120c241058a46842769166858b13c4ab442a9800e320c0294259800e31f47848a8283b3001c6b641c9845e00240c988d903920c04249955b2a5e0764249822308ea1db4abc41c98012064c0e48258854b16440294259800e08bc004819316ba55e491b817913a20964a7e82fc84b308bcabc820b0012064c2b288d902461cb42c8800714ce2a545528a37123e2a6a118c6e7256d08be0048193005e072631481778abe557a013c007004d0026aba80090472157c6808cfb1a0e417c67a4049892e0a8c9b98e968013012400482cf0461040e3bb80008093040c024823100121d0c0bb81a593d228e20bbd0dd1a620de453d4103809208c40048743177608e4689838d1a9d012611c823129ca040c5ef8103009208c4a7281772af20c740b181a517222e1c1178bd682ef002424b94e50c52168c1118301047647a40e4816317ae10943ac817711e220c412c93be82ef1d644b38b8682070124212847702062aa44b6884f23e2380c6ca4103809205dc00482310b4608ec0e4810284b30e0c23a410386ea040a024c2391a9e01243ac923704620c740d2957902f2002424b86290b46088c6dd8ed3111e2474360834707c24a2405d92cd054a15dc30a89250cae1e54a338726834b002414b9579092e539431485a3044636ec769835125124b3414a8907244e4aa40d2404984620024165823b1a9e1d642d181c905460064111849706024a249f48ea50ea2489c02487651e4630aa0e4c49727064b8c0e44231800e168c118872484a7001c628424d800e2f72118d52f005d08be3ac8588845b001c64f4049850a01249f341a7852e4b52017c0071dc2014a004c009034e558c65381a72ac600241168a730472141cab1952f174a34040178ce8845b069c004822d06c2558c677422d834e558c0048a72834f0024aba817f800e3412051c007014505ce0038d2e801300240d3850702e605fc65c837919b505ce0bf8361034e0024a7285a30eee141c0b941e386ca35620e2c0071dc1069e0bf85a3000e009c2bd87a282ff29ac129800900a6141c5434149800e03fc07e8cc68273001c902411d800e3362029c007154d0026004805319b60de4535405380120d841294051a93256f2017c0fd0491008e0038d928013002401181231cf200bc3d08fba805f001c39685611b4a2a9c9858cd8804708e4011402d800e355a011c1230c722eec65c8d4f1a7e356473c872d043e17a42b4861f09f226b470a94868017001c9798aa68013002411c8d8a8013351ca978bd1071a3492003c02f00461214029847b0c3a001c0a481c50c660024005802d0602577445c90d30ffa105411895070205008e0178053000e00240a4802d0602002c0118be5038a014453d8d31049a262c68e402f800e00240a4802d2a92002c180802f00462f942fe81c480a7001c0a4802d001655240288a2d04b22d4a011c0230c3a001c0a481c50c66002c016954900a62f1c51c8bbb0a92185a029c0070292002c0048391004618740038009029200b4aa4800b038a0c041cb811d067a04e40f14023800e05240e2800900a200b458380b10fb22d22003c00700a6008c1e94053804605fc0e28053005e54bc475417f80460f4c0bf8023038a1fa445c87fd14e633bc7038cfa82ff014459f8023800e05fc0d3802300a6071401787e911721ff43bb822d1f161c14000422d8f5a00020d3c1a70047008c028822c834f00b40bf954f038a1fa445c87fd116e21843198051034e08bc7c58a22845f01440e28633034e014c0168a9915522a7c25881c386ea292a0bfc0510c6a014451681c5045e22dc46181c323e2215c5a48931159a2d4c583922302fe2dda117c05116aa19420e1c1c300a228b40288258838700b4028954f16a505fe1bb8b1880a3008c028417786f20dbc52d410385be292a028c62f00a22bbc30d8103025205fc33c85490c9e22e443d8647110655e45798561018a2bf4a9c85e50e1255fc2ca90a880a3070c016805300a22f1c0e1802d00a601440e2861b0c66040c2a4864f11761ed44f5805300a2552411c952f174a2f5c0bb8bac8387040c0e1823913bd070e0e196111c91078e69f8d130a92208a0e1c1c3043e0714417853d01fe27bc231848d291622dc0f184f91a7e54bc68e41e390c218cc42585a71145070e094862f005a191c54485611a8e4bbc8f4820d2151040e00381030386088c0168053038a0c04028811d805a29cc51c86bf0239040e0038a61143e0c2c0e2402d804600b40e28103159d0716029800b0b7900b60e2800702062cd401682c514d6) (q (ReplayFast.packedGroup 6 0x3d4593407f830a0c2c2bc80d50cde18a432093ab00fe48dc50080d08617531c66a42c188f652fa0c2c5690276061406a8057298e32fc25e8865166a089ea81889e843b105c48c8b34830b531c661413ba98e32e206ac21d298e08fc66582270b46567c0c2813b09062cd466180d5197d089ea63821d0a3a32fc6658cc319aa539425e84cb24d2335465787770ed6455210ed4c7043a334428e94e5298e17844ea92690eee32bc665830b19a90876a638cbe81ab531c2a184bd0c46035407b93c7251e068c24c80f500ae568c10e8879112254643848cd50c4e1e7c2b4886e843b227419d8cd481eb184c48c40d5897a150c31180d500ae37843fd880110ca218443f85f32a321cccb4c40d5a9ca531c25e80d5195e21cc47884190dce03d44ee8cd5043a329a06ac87b106212f42a194e50c46531c6578ccb0a1a546449b86e7018a03543848ca718c2385c37b908e843b177c34241f18fce548201ac437006907564d18f0103e23f7a037c557206d00ae0458709005601bc06d954700a5047e0d581ad175501be3e2802b80560b041138225011a04541ea800526da011c74c80eb00ad00ae160822704460894249806f0252023408a83d50056001425280470282015c07581df023e3a6421a83ed03aa264c30386110b32176c1a0411f811636f47148e250e7a0872075ce1d1b7e07ac718406f892612941c8808b0e12088c08f9233001a01bc03280eb04fe57a406d95d31475047e1148225086a047c112822705823a64045870900de01946df954706ae0afc7254357844a11f423383eb08c10756af481d5001a0ce2160c2c125de111c1a0c6f70a1e398a160d2ef088e10f437b96810582525c47f8c5285834bbc22386f72d0211cc24983491ade4bbc22386f7087a124c9bd84ab01b2198423841d5abd24a544688dd10582371208dc36506ae120205cc8e9017103a60138052817310a405c93d5092a094430088830f8e011c29e8dbb01d20d04180811a81d3141c24a82510ac24f543008dbb11061cb429292ed01d2131c25884270a6242ba05cc53d0326002424a822303aa14846a18601110647a402384c3017211d44b284a48a7b141c00944298a0e144208dc4950446046c128815b08e9046e24a86011e3e47a2074c41502521584074840b25de10a2074c49513a21054094856101c203a4316811b20f603dc9ea85912b3a593208dc415025215847d8811b08531cb429290ae882b35cc2148533082914ee0168535084a05fa29ac0a300a514be1dc845280ab11d46e9805501ca3a1a285d0a71e42138c84b44a989da138c87f44639e4a3cac39c873f23a90136166804d00510ab604a80a105590d9e26a93a72c490876276850a82571e6c3a9852f1ab2590409580570886556425484931b3a08746d1853517bd08765e78d751ac63634691861f097a15a43cb8b72825736746ca964102560874310816d17be18f46c38da309f20d9c23188aa825759045ef8b771b4604ac24984910a6b336c3e48d308a5f1e6c3a9879d0e1218fc2ef80570cd214aca558d451a9a34f4699861f097a546443e88951bbe161c5a8816329a5039e23d8de2800f001c0734525800e4b7228dc0070d25004e003801280af001c02b4511800e1c92287c0071869142e00385588a07001c3d944fb800e19ca27bc00714cd13d60038c5c899f001c5cc44c7800e2a9225bc007150512c60038a948917001c6d04487800e2bea240c007193911f60038abe88df001c5f74467800e2e0a230c0071839116e0038a468853001c6c84427800e2a6a20ac0071b0510360038bcc87c3001c6d243db800e36121ebd57103120f6c2f080dd112e261c10942bd857a48ba1e9c18f0ec6166a1e0c76306650ec6802901109c2402a1d5c5430a6e2d621d1d1c722de13848c94399950e29cc4968a38872b02dc09f9342871b409c50c8fb2870b18a4545817684cf003c0068267024d0dae7cb921286cf18ec0d58e230faa1e0475d417982f2147427d40f58a6e03d21afc35f06b62a121a1cdb30ded0cee31c8569099616c218ccf95062e0c647c843078142051496241bb800e004c0dd8307298e33541b18da285fb1bdc9e296488377001c0098119860e539408c877703760dbca7282fd29ca14742f09269065506ee18394e50eee531c28e8d0724d206ea183c30706de0462183c11917be341c5bb8489084a22cc6c342cb80e24b22077c0ef0001091e0038b748233001c00982cb0232340c6838b3f048e2e9447d8ce9060e0d8c653430792d60dd460a42479a0e340c28e94e50de649a43bb81bb99d2329c3968cf519fe1dac39094d68233001c23b8013084a046412385e10376234c5b88bdb1b46363c6c0863d09e63314044895119aa214406281a306021ff490d83251c7620ec3eb41bb82320c1c19d8b0706c62cd40dd8b490a762d5a19dc007002617842128477043a0cec0dd8777068618ec47d95c512a200046928d1d10a216a431184f92ce906ee00380130bc20f6c0dd4343800e004c2f08777175a1dac5e8878f2bbe2efa19dc42508ee0d8c5ce863b12a21d740d183f306ea3012183c0070026178421284771b2a2f7c86e8d3107b60c1c0dd8cda860f12244a942478232109418382471b2e2dc45ed81750c42571490a9478848f0d8c19d8247160e2db41c68b4912d60c42123c4250686) (ReplayFast.packedGroup 6 0x484c1ba8c3881970764a8184891ac2189c5ab80cb084a33143d5808910a22bac06287fd243649e471d94f10f260ff46b340e783b2531c17b8a8e81ab47448e3877f23a5032e6b4820115d60a745ab80cb1a6a039c5df8d6f01aa0de454740cb853a2d5c6b4820115d607640658cf502d611fc21582b5177e06ac1ec924d08ba1fd441896af2be50ad6b2081d8819752a406542018402032caac81d884030a745ab81d91a6a11ec06594e5177e12241008a8f1aca382c6b042019a6a35a414e8b57019611ec0dd843929da359c2b482011ade0ad4058827118720d6c65f42b586de321214ec0cb053a34d4a9781d90c5247a40b180b9177e0f246b48aeb056a4db45478d6915d62efc0d58163187202ac21980810a520f6478087f3091e4c3c03a807323e23c4478592ff09750ad69b682b5187232fc2198336853b35a40ec8581177e0a7424a8aea85ef0de46b7429d83b2133c61c849f0c5235a4004822f1516122c21f80a1246e55e418e8cf51ace225c34f84250eb20a7417b9082899f127c0ec86291ad216045df849515d608bc545848b2af2321467a8d671ac2058c3ac861f2d22547caa644959d522712245c3d700110fb61f6848b200a13c4804448b89de13b48084487a4d2005c00c892a88fb0d5402b4427934627940ea441ba62a015a1d8c41b19b90c2618483b08827182c33343098612403c26f900886131394184440d884e412481f84e120850c262759002845f540c11742c589fa1c0c18442a5829a0a92065c103019635a2123d12d224a137c89b41a7892e069a0b9c173002654bc06b4173802604e6aba81c881af05cc02981c5081a014c24a8247099e0b1424380d70c8638d423e83da81af104c2458139035a035a267c8d90a211036123824d00a6028c0bf847f0a06008c70583da8293177c109405580360152080c149099e040420642c5814605fa12cc2c504b1152e00980528a930c7c26c450f8a1e015a2a3c567260515067da8fb109d63eb229ed0af2142139c78d45318e721ccc85645259e024094273902286571ddc195424986764acc6188b7d183209246194427884e13ac272903c8a1f066c0f242b5859e004a12ec627002507de12e82b503ed1436a9b866a8a0f24cc05444fb892e542227bc4970f9509b6355826c82e3341c0b58170898740342619014877f11041df44c786ca0de465944c389c2401a25bc4b7098646cc26f9174898713942709162896f461c8aa84eb233112d68cb918509d6454a258c65b0b7d128688e912709c63cca12fc79b0f3a097c4fc44818bb61b0c3a694f488fb188c0c8445b89f612dc27b835b08b511de88f912f09d644e2238c4372a4d0b4e0cd84531ffd06d694f8763036a154c22842c78dce0aee2388c4282130d3c622810918090ae615d8ef31f8a0ae47df42bb858e3bc415d8eee858f0b4c1634473ac8e1b9c79344719e4e2e12185c30b1ab1119e301941888cb10c4615446188622a3221ac42126322b4a19dc33b14a6211449d4429a05610a478c40eb926a03aa214c1eb1fdd109e824904509be41021f6cef71df613ac77f43eb8eee00041eec0c718990f06a30944486af11441df43559fda3c540f59026868305a46d1433b94a60cec27684df1e9d0cee7a084e722990c2e2f48cb8851722349e3428988e6282211cc60527ad073e52f955e82f3025404d8145028629444c3411996a22dbc094830b00ae05a42d180130472178408c818f096905a60bc8b771b3a073c0b48afd02da27120b4c1cf11ea341c2b4892f02d211ec2448d31087208041aa8ca104e2314c21789531b2905a60e788f51a0e24bc31d847b1a62336c21c838905b605a417f89db18a6068c2178950839f36746b78bdf07c2073ca7294c702f2168c08c828b03460a242658d94851315a46988cdb08321dac2da88a7113a2104477835507ba1b5c3c58ca10512314c3728df0851753942d187770c82531c28e824f24d236542658d3119b610643b5912b088a555c629828b2209073e1f08bdf1b3a04a457e81cf0582068c0d687dd12e105e619d83e1025208ac1858bdf246e55e40bc8056867704a4115830b043e18ec009833b2af2341c0b18d871b3a109423b85690eb2187c6ca920909f2224444d884b106e11941d2433baac6015a185c1cf16ee55e40b189c517bd05c6683817116d5073e55483e1298e2ddc66d950306aa328206bc0d70bda073a15ec56b0ae6067211bc63f0bbe21a207ad17b23b647342779461278a3dda03fc01301ea0d8c03f421d8e42349207ad641043a1474a72964100fe531c06a85e90e5a03d49348777044e47648ce86f7014245e42718f74844f038c6a9421d8bbe00720e3c5370a8634da06ac1d92c82035403f41858c4e199200ed5ab298e1474ad181c70d0a16bc0878eed0ae600a44c3801d042e012c22585f1289204ee15e85d481eb590403f86e701ab0d8c69a40cb8ed6345203fd641298e332c06a8057298e330c27c807f298e335465f84cb0a6e1b9c07a84830196579c84d8661214d03d609d843100fe531c66a8cbf099614dc31c80f5166a11ec3ae84a10932213c438928e81eb531c113407f8276035403f8057298e03d42ed8cd081eb531cad595d701ea3344661856b046e2cd43d583c1194d03d69938cd080ff0354a638acf00fe04eca638185061656acaeb821d2bae))))) (q (q (q (ReplayFast.packedGroup 6 0x1fdc41981f3074a160422e87aa8643165404493c506110c460099327009e540c12e879b0cd64a7c2ca8d0701124f14184816b16ed0b7eaed86f70976027404b83251f2e1f3c068858b0bcd0ade864832881ef01ec37380f7038e0eac2a185371cde35c207bd1a105ce0bb407b42b1833656341449212852710b4232426fabb6097400f856f0181099e08c8d871a0e52dc3118b6928f1092e009950304ba19ac23387a10b32092c1338fed0b5205b418842679b3a0dd4624424b9a9e3fb40b68b5284930c2c505834f040f571c40487f7086207e2003c0e5013a0114499832501124f1437b8589060210343968175000d01be49e806e82271d6c5fb41118e7a1ce48a2410fad1e0532027c04f04ba09040d89359009e034a07bd0591f9e45f4883962122b1034e9d88088809f013c0a640b58e2e25244e183572c2a3b7a027c0132a060974094830d009e0cbc1678111022a006c08780b501ee456c014811303ba557c0a7877701124a5c1f682f703621bbc37b86b90d121a1c36a82b301a61d9427e81bb0f3e103c30a822706460574030837b104e209493b872f04de0a4486f411381ee013c08a811100260b3c19d802903ba044c22686a50b5e07842e183d90111044e0278115022200a405a810f00360c0412e8dd31bfa0d1408980d10bcd044e02781dd021e0444180833b002619fc34387150d420c9c58d85a704e20784378854e81ef02d4087804f022a006c08883010676004ca81825d01ee066c1338dfd00520054ac6861509fa1bfc35085a7064d03de05a810f009e045408880132a060974aaf8957029e4a5c07282f7020a06c472e86ee816b043c02781150036004c08882cf06020cec07b825d0c1218fc32b879d0f36053c38b82cd064607740898475067e02d40b0824b041a081c94b82f10491092e75382f1056e0faa103c957052502d60f08207252e0bc405a411388d20e2c12f410f809e04540888013059e0cec12e85e10bb61e3c17b81b10dde1bdc34386cf09fa4e0c0f0810f0cae1e6c94f85950b61043e00d825d0b164e4428882de809f004c12e804f0bc2176c94b82f703621bbc343811300da09f4320810f0496053c27e92110599044e12e82f70362004c02786ef0d0e044c00d82b10c82043c128814f09fa11a416693912a150ac604485e100ae176c15841138026013c04485e100ae176c08982b18e5a14f42928175869e06ac505404f8026540c12e817503a2168c02785a50a2e049c03882b10f3e1e6c38487150cae022c27e814f0c2a0c8423a874f0aee557c02b8199091e0222158c25d02ea1694093807105ee06c44bf851705620a4a2d8c44d0b5d0ac617b80890dee548c158934100ae123e77c8525091e07ac789404f809e169606f814e816b1bdc17b404f82ea168c0e8801304ba145c093897f009e01c417b80b50f421304a6186f689831e84a9b40b5893a02d417b85a50b62130437b45b18026540c0cc84710ded16a66ce816d0231169612e82f703620a4ead386ee816b097417b81b108da11a40099503061a57cc3cf879b0cae12740a790c906460a4c2d2958d078a02d2149c2f126ea101205ac49d07920bdc2d2805708a60acc17b80890dde103c77c86b90aae02d42a182928b4b10fc37b45a3803e006409341758026540c12e82252c8219040878113029e19a416680e50d3a168c2d28469049616a43cf8715064643240688159078a16bc22681bb00fe0fb45a88d0702ea35322d7c21100ae1a944d145a984ba1e4c19386b70b4e185495181590eca09c41dc821100ae0ff44d145a78c1e13f40b083bd28cd1696112801308ea056c4b845a388d61f3c90845a1a946004a2c4c0e50b11166e1398589a4fa07422c3c01f219116161ba83631809090612080888afb10c4b44857c8b032ee40d58d5086830d041134569886615a22bfc1ed03de3bf22bed17f11e515ee39f8cba8ad310c461445678e7612a22acc05701121bdc2ac45659ff613ac7fb45598ab212a411945598dca08cc39d85571fd613ac7f345579a0e05c40b59327023112a684790ab0e7a58da153c2a72155123e341848e85274164354829321f612a4794429395860a4cb0f8f3c8a9f170c17b454d933e07841644529873e26c2288c56f0b3d0fb604483ed250e3be2281c0130a69133e12e86270a69132e3078573018600a2154c04500d652cc9e2938f0c7e133c2658271014e02a40a5942102f23e5c30783291d021e4c15444cf8cc2177c6af44cb89b219f434493c500d64e3ca598045050a132c3c987650652023c73f81551f2d132e17482a889770bb437b44b58112376484b44a1a74e4e6c1a3449589960222237c37106ee11ba247cf0f09ce4222245c7ad1545103e207848b1e8a139c8b0440fa30a103c8a9448b89be138c7b04461896a118426f84e1236111868b084e522e510764b992ae87fb0ff4219842f083a2b5a1fec461289d0f662508f311e5e139c88d4087810e02221add46d01110ceea638012866f34ac04442f78676022216dd4eb01110ad625e8088853b16dc2f985b4840302fc4c841d98b3e1c445214187a0f241ec272907e8113022469a81d9059e07643d0818681cf033c97240cb8e76431a044cd6f01120d8c65f40899ade0dbc17b80e703b22a3c6428bbf2a060c042448b571ade35840658cf505b6345420c8089018a) (q (ReplayFast.packedGroup 6 0x1b8c1614021828a02b419240078026013c00380210f421684107866a804304dc02780070142004c37b825d2abe4f1404480210b0a1cb418581c7072504de02780070142004c37b825d2abe4f14044809501360084a8182cf02e2007c0ee8777096e089c0dd817b1bfa04dc1078205078651040b486090f2619a20b4c567046504de05086f70233592404440078026001c0b4811906020ecc0c3879312c6001c0b4811906020ecc0c38793026e1c24045872b00264c9c02b804f06f602249e286f703e606d41d486a2830f04dc0b481190602001c1d9870901161cac009932700ae013c94f83a901124f1437b818682331cb40b480210dee04620b4c013000e4c9c010804f2a0609740b492fd0cd6119c2cc89630ebe1d8c3c9926303ae1cb42d182391b4e118a11cc72d278a0224b2484bb245e0b9c394875d276e0c9a0ebc0132a06013c0b4846704ba001c2cc89630ec6498c3af8089026e00840eb81dd25521134352847682d3004c027809d000e4c9c9e28089012e006c09b80212a0605a411c833b02e2075c0ee81e103061a94123856f04ba004c32b957d04dd08e600382390026013c04e809704ba1cb413e82490c8219a43c9837b0a220b34446814a8493013c00382390e5a09f404b802104ba09243c9837b0a220b34135832484fb0084027832704d712ec08c424980261cb4044813700ae0084a81825d0f361d4c85981c7075615ec2be4239809e025c04e825d00260c041818f970ade0a2432b86410f3a049c9fa814a82d3013c0108da702d20c04396811882d3013c17180972972004c6d38007264e4f1400d81372a06097419383250e2a493c1ca82cd0ade185432b929f09a211344a483e5276504de0098007264e013c16787a12be61684a71872d04724a7c3ad8da708d612447ee844f0eee4f1417186e2800f097400980070f421432003c01304ba04dc332860d0c7e05a4003824906021cac010825d023206c4378935d0da20bec125c00107d60dd4113424982d2004c09b825d0cca18fc97e8057009e01ec07bd0b902ea0922003c169004204640099503009e008402b825d026e199431f816903ae4bf4003830d036248bc6d382e70496101413e93c501ee0222125c1e1262a1d740cc85a30e51075e08c84bb05ce49f41ca834a82d3004c027813704ba199431f922702d2025c9648089255259220b4c013009e015c09b825d25fa199431f80072a0605a48e780a882d3004c02b825d0cca18fc12541378026013c12e85e70c7e05a409b872d06760c040eb826b01ca01142c4814a84d70224054806b09f611441fe818683e7004400c80a883af027404b801b02e203442b995c082e30b34046814a82d3004c31f804f04ba06c437b84bb0dde027404b868701a20c8209bc119004104ae3738088823315ec15340218026013ca81825d1b0e07cc0b88119025609ac09b833b0c821cb43348793012600841ca830b02d2075c50541378026013c0f98119025609ac0b88d8704ba179c31f95350f26024c09b8097059a0344182879128cd04dea818d8701260e54072808900ae1bdc0548569046615040358069239e1a8c2548309026e1564228852f13660cf4959847284d709742608012825705c4009825d025619a43c981f3009e046410785a101421bdc044955f278a0b4ca728d872a06024c0c38233072a12a42a0894905ae0b1a095c01303e6013c08c820f0b42028437b808904ba557c9e282d3040a0254105809b0c12195c2ae90d90f3a0b34192883b0256061c133c169085e312a08cc04f03e6004c03d950304ba4bf4332866b0c7e1e8408c95030622099a0b8c1f30026013ca81825d2be61e7c0b886650c7e09ac17e8057062316a47f642fd814202249e286f70986118416995f9062109ae009825d02e2199431f92fd03e6013caf9807b2a060466483811904cf015c05082fd0111046608c8d9d204e39bc2c0417184ba1e7c384808b0f3607cc02780132a06195c0b8804304160664ac6858682e3099c009825d0f36195c0f9804f0f3e1c2404587152be6540c044826b02e2557c10793c508c20c2416995210623341c948852885a71ddc1a084b682e31c24045826b0112015c2f380d102e20e941c580451c3e3a820b8c56902e2114c2b282d284d7022404e80970142015c2f380d1059a00a40a5965d017e05c4a30830884cf09743cf87170f36004c0f9804f2a0604a4186938f1b4e1bdc95482b301423f5c173805702e209aa0f9c04f0026097418881f304ce1e7c3cd896306f61bdc25d8511013a025c190c2cd055d099e027831103e64e3c12e81b100ae004ca818129061a1d8c13385951b4e1bdc37785a105660b9c367855704d752dc7fa900104d63fe2133c311009e1d8c009932700ae01eca81825d0cd6119c2cc87a102c6099a188c04f04ba004c4be85e10142026c04a86090cd60ccc1e985990ebe1e4c142817d10a507ce0099327009e540c12e80571b0e0c443d081f30f3e0c8404493c506f6167c2b781b50aae0c220dac01304ba1e7c3d0804f074a59741c5804503690e9619182cd078e154c04b84508717052cb2e895e86f7004c32b8709011616349c890c9249e0d1605f814a864309740099503009e015c6c383110f4207cc233859683e7004c99381190c4601ec12e87530ec6341c2ab94b708fe0c8497e94790ffe) (ReplayFast.packedGroup 6 0x50c32c80ad01ca4a3ca098499065601fc0268daf02ba4322072c01b00ce004c0038659028a576c0a1825d01ca0134499801f02ba036415b40e58036019c00980070cb2051412e809b01b20ca43c980e481eb019c28340e580ce026c10180d9060e57e4a4883c281b30a240ae8f96815b004c003801b028a013c044950301b2015c05086f7015a0cb419287930602387c39681bb0616356437390c2815b028437b821504ba02b43cf883b2bf21ddc34a40d98036004c00ed503003a013c1888089262a369c06c40b5800e006c0a295db0026097435083290f9e55ac144401d8026001c00d8143028a097400e859d0b32098473f87930c1e05e41968057009a02b498a404d80ce39a495e81de803b4fb4333401b8036013400e83672676579478294d904f610141f5401d803a034a046c08d069501be10c81e500ad0146037857f03a9007600d804d0026001c12e86610caa1e743cd87090e2a022c08486150b164a8c96c857702b2084421380568037013400980072a06097431f801b0cc2177c2ed879d0f36015c38487150116034408484b1084e205c0cc80e5036a0c9423589708037004c31f804d04ba006c2b58333051205c43b1801d1faa02d4924401d8112173c91794ea80370974009863f0112006c00f801901a2334c33f86871d8a1bbca75401b802618fc12e8667009a013c07a801d0432085c02881b50396272c4cb801b2b76051a07ac04d0026540c02b850f03ca0664072804b053e1e4c55b4051802618fc12e8667009a013c0449503003a086410b81b50b92067c4cb94eb076a1bda026c04f0026001c044950304ba01343cf879b0e121c5438b86590cc2022c084861500a2015406f8571136e03d400e8137042617240e594eb059a1bdc0a382eb0b360aba09bc089036a067c22283b70dee53ac269832081eb198402a80df0cb20224a81805702d2066407a80e5036a0c94235813704a105a6044813706a9037ea21812680ab05640ae818680a3004c003825d009a1e6c32c879f0e12022c38a81090c2a1984027950313a615bc2b689b700aa167402880f5064a050416680df06761cac18f854c81eb0edca4a40df8112540c0728197075a037c78293b081bf0a2c24e843707ca1bdc34a405181be1c2404580892a06063c0dd818d03fe0b6414580512bca356406cc6e72169015612e804d0f3e004c003879b13a60c049fa80c90cc2034a026c04f0026001c044825d00aa01340b880d90eb61d8c0bd863f0cb21e7407a830127ea0324b0340f58cb2190431f80890b3206d40b480f4836b012c2c483f681eb18fc06f86590c8218343059503032e06ec014805126760324af292970f1e0c8c6ac82f501e901460ff808929d61bdc21f82c900a1037e044801701be49a4192945729d505ee026817101b21d8c02a80132a0609742cc817b0e121c543c9808b298a185427e800f003e065a0bdc04d04ba01540b880d900260a242cc8763009e0224a8183b306520c9c17580df01ca53ac0bd84d524d23c143c794d9277a1a1c00c84fd032e18541f981bb044e0c2c772417b82f61a1c26980d1005105ee93380191cc2065c12b937c82e3004c003825d0e2e1adc3ce83270cb20a2206cc01300aa036431f81272b4e0eec0da80d2824f022437784d529d5036612e8013009a015414480d90c2a199c3c98329064e037c1dc946709f9036612e8289011211b400d95db01161c241938c37248a0bacad3876501b213543a2947c809b013402a80d2809b013412e81270e8e0154027933b038e1d94a33817b02e1071e2b5858f036b3c140c3c21308f905ee12e81b1178505c699d87470c221824225845304aa49242358171090e3c142c7821282e3184430785c70b921022026c0070026097409387470c22182402a80890ec60ebc1dd83b90ec20c9c196846b06060c140a08db7251e05c437b94eb090e134c068804c82e31114238805706aa078409bc5c92761049e30480550026097405ac7930ccd01560278013000e022412e86610caa1e7438487150e2e022c084858b254601543b2936b136e0c041dc832502820c7c05a844511bd042692784fd017e051a02ac25d000e004c330879d0e12022c32a808900aa11ac18187cf05124fd42c592a325b2051c128812700e2142a02ac25d000e004c330879d0e12022c38b87150caa013c02a85df01a204240728141249e0c8c16688c10c2a4a8c258961700f2373c4db83e705420ebc1ab410984ba001c00986610f3a1c2404587150caa0c940a383b91b9e2af430a40558112015419280c91da21c4a02ac709011605049278055049e18542c592a325b10156384808b01be493c30a858b2546179c2bb8765003210e424e8054809f004c003950304ba52ac16796410f42551caf985a129c61c5c235846d0042013c0728141249e0c8c09b8237088e110c07a86550bc2538207ac6f7011253ac9d380f50e6e07dc0848fda81eb1bdc04494eb0e5a03d209bd4e3092211b423495f30f4259040448057026e199c31f81e106aa0eec0cb8169803249a4b034137abe61e8404486550c2a162c951958d0bce1d94b0b83bf11bd013e00380132be61684a71846b00421244aa38715059e1cb43d096412a060c940a383b90b460744a16844705d60b7402b81971d320d5432a804f0bb6373cad392d71bb9013e3bb80c90bce))) (q (ReplayFast.packedGroup 6 0x27c04c82b3041e082c93480ed015e09840bd813320f63fac8458153030600f485582ed20b104ce099826b82fa3eb2133d02502663e8a130d09902663eba124c04f1b29069e01682050bbe270412a81a725c60a52100c44500fd078e312856b29ea080430a402d805a092471b81e284bb2d441b28b2883c7078c65c401b8252395400d4249805a488c1248c0506ee336a124c35d06ca314a063c75d00020d74063411b87c2046c1b884f4805b09241f08379005a05cc12cd55b08dd092624d959f0492488ca7282558252275c3bb8001044e0de4127c76b1a61092e125837306ee0da463f424b84960dc41bc8be28497281461442498936567ca7282470936538a123c12913ae1ddc000822706e6031a090c12106f20dcc62341219a9a0ddc612406d82460484036960c8473028437b4233a78a4a5c0a64113a166425c0cd817d0226431a118d1dd237a1cd48f14209a06e44a42d6914083ef14d40bf41618c520024a7881928227579485340a38f4253a203fc0a30406083c10481130dee01fc10781612169079652f94f080ff1bdc03f820f278a07ca03fc20f0406028c0f281d70dee18fc0f9806b12aa52cc203933b09b2564433e8cd300fe026c0a18179138e1ca41e6828303ed08b69598be080ff083c37b81f3267601ac203823f242e516c7d9854900fd07ce0f990b4843342340cd90a880ff1ca4959807f147907de959895d17c107ce84d8183211907c6a7881e58c06297ca59966483bf033c07f8533027a1f7c3f091f10ffa076e2598c8c83af18fc2338b0b02b50756302841282c305bc0958b84822705849e381d51be5006e0eb801b147e044c52e401b80360d945fa41d79852006c55441d58412083c10180a302c21904128849b1d924f1a0b0c64104a211a49e3809b0286223423381608147028c21e801300a60746016837304a5028e2a580a304a605cc1b4822c8147028c225408989de0222042c0850111073e2a28088838f14dc04441bf8a5a02220ddc551011106d62768088833713ac044407d80fa02220ccc4e9011106462738088831f1394044418d89c602220c1c4e1011105f626f808882f71334044417189e202220b7c6eb011105a693284a082b7177c0e74159899e37520a8c63f090104de0948258822b10e40f8411386ba0d7a084c62b022503f6094838481ef04a40bb40f5899e1e7a077c42d0846105c60340e5884210d455d40d983b6045415184f681870dd41b7836317c103060b581a9032217b4b0540b593361e72056c0ef204d020e6fb8b50803b0074554407f80fe42945bd407f81fa03fc5fd407b81060222027c5390111010637080770fc500de218816e80370dcc00d402181120ea422980ab07b1007654f872114d5006e1bb835d196d001e009825d000e013c00d8145028600749e2806b09b218fc34380d10042199c154832d1d0e0c943c9830305123e5c00f89870b92010c4f384530835008600980070036007426c867d0d124f1403581452bb6097433094610bbe176c3cd87cf0eca3a8490980a8803b004c00d804f0112007401080a10bbe083c2f086f7006e1a8c11886e704cd00de00e80070026198400d802101424f2a010c25d0026001c00d801d0cc21e6c3ce87150caa051416f86610969007e04e809700510076003801b02860514009801d0082007c320928f09321ef200fc01b0112007c04b86f71e69007e003801b003a007c0108041120e010c0a280a9006e060c1b540378026001c00d801d003e0084020890702860224a8192630ade0ccc01b8301015a1cb479a90e305ce1014394875c806f001c00d814501b20222010c043028a02540c7817d19163e5c183401f803a006c02089070026001c0a18145009e0224295950304ba007c305865901861e743cd807b01420254104817912ae51cc0a88157060e06ec235830106162c4c39683ff1a7e008425e91231f363f2487e915121da00dcb17407b84ba004c003801f0cb21e6c00e801b0082051403d804f2a06015c0cd83bd24fa1cb407b401f8036007402180132a060974333801f0332004c00d825d0cce010400e801f016a1e4c05082090dee1be200fc00700360514aed825d003e0564060404180360074021800702860514009950304ba18fc020807f239e0ac4054407f808602540fe84cb0ba1010600980070036097431f8667028a3fc44e9826f2059007600980070036050c0a2804f00fe039400e872d061642e200ec0410026001c00d825d003a18fc0a1814501e901fe00980070082006c12e801d0c7e050c0a280e500fe03d64a4921b095e3a2438a80d081cb0224947846b01b30c9425d8f3480ff006c044807f015b369c79a407f8026001c02080570036097400e863f0cce0514aed8143009e4c54033807f013a0ed426580d90b9e1d341fd847480ff010402b804f01120a4c37b86a28083004c003801b04ba007431f866702860514050809b012a1bdc26582890ba20ca410187930df100866598bb30082350200ec01d0036001c009825d00fe199c30581790f36182401081bf0142013c3bb824b0655008604a809b042a1574010401d815a004c02b801d003502b600980070036097403f86670c821e6c0a18089009a078407a815b015a11ac1d182ef05ce438c20040ad800e006c0a28089064a0bb479a407f8026001c00d81452bb6) (q (ReplayFast.packedGroup 6 0x1ccc45a8fcd1a0e3e743d38ed484ef04a488790ff221a0e6c37d8733220e3f04683803d04ee4e5a134c2b30d361abc356800300b601f43589059062e099c4098829101e1cbc33e82f109b2489c6f4837d0e66460c4a2910c84cf099c1349603223909be197930d236d0486090916484cf00fc140834d289a0c5c8dc4265a23a449c0c68f3284431ccc86841f7831a464a02dc05b00fb09bc2af405b80b601f4133803d00f6015a03ec05b00fa1ac400182ef20b21abc7b08efb073e09bc13281f680b71ac400182ef034e416417286ad0d020acc7ac820d220e468cb0e880f0e5e20f48d2948d1f9e016c11083c90d9648948d4420da2b23d640c6917c80fb083414586b10006416415982ef034e1ab40e7961d101e1cbc03e8056839f073c8ae407d85ca0bbc00182b30526000c17782e5056601f414f883d04324c341978291051a1b2c1e4829501b50a7e87d818d21fd0a56340883d244a086610c915e85273cf47a58f2905062514197930c8517000c149828b0006396a145c67f0cfa0a2a149c20d0b2617ac32e90b285175794933961b28c10a0e1418f4b1e52505c7af4283831a086441e90fe84df1ab435786a10025073e8c0818d1eb90456789818d2131000e356867d0a5609bc6c381cf1552000c280817d0f86427a059c0a104f9000e141800305de09f2001c28300060b9c13e400384de361c0e786b10d5a0a0c0df8003141a1ac435680b30a0a045418b8c90816743ac7cc83151921000e848906715520bc409f82b32112415c7d686cd0662155400180b2850719f41378d87039e2aa429587c284fb3c3c0c8908884f742440be909e84df06ec133c54b04cb1ab435786a084c31cf412fc25f02fa06447a1425fa29e06d47a8425d825a19840f9412784ba18a444191e9295e1e84aa395f30b4216ac35987190d1e4dac3358145024d09766a98da30c5252bc1b78c9a84b318f494d408382f6020c787819b1e2d020e0b88082849f096412781b503363cda12cd11d1e660224898424f9e5e05c4890424d9e7244940da9136848f06348cd4219831a06d48c14083a11e06d40414211a9b24ef4782921e83f707ec0be81911e9107ee7ab81b522ad012602491851ec206348b041eb9e42425c0c690a683a33da48b48089237d07167b49169031a46320d3d0592b0a00fc79e40498092454c0c88f44809306d4024417f849e368a0bdc0831e2505ce8b791ab036a3db20b2d097216605f48534153a12e431c0cd90b2827b42fc32f8219216904b6096813d211e05f484e413d8336063c844413782561e2a08ec7f7249903e624a829c804701ec0fc400b80163df408e8503039255fc3a9822300a60c0424990c52436015c1938383018a105487882650e36093401183db02fe5a7407f842b269a03e44428889106220341d381eb048504d692d802a82670f8402985631ae641ea096d0992116060c85541219eca06348c4411b8602125c19e81648057124c180866d13ea43c401593e524360c9461781fa822b1ac47c940f9ad3a04f401183db26be1f7a076c0e501da305c2088c0881db4c641d840c781ee031c22394a2818f03dc11b80f7022a03e406380ec822b03dc11b877681fb000483e8783216903e616780f781f2071201ec03d01ee03e60b983e104b2046a07bc03d2946177c01e8447087a03b44bd82cf018d03b6094899b095a538c22384930b810026004819281b7458c8c3818d1ec5020e8558089211501267a9817d1ec100f6024803d0106111406d80ed0d2e25da041c03d009207142f080fd0252177c4eb808304aa03b621f82972b860d0c36886cf0d8d020e041837901d9020e683808311ea2a5c6a640ed86ca131c65188f504b9036e0e285df04a9012601e81290092036c2ef80ed01f23c7407b8f0d022a29343c0878500023c5c2899374822b045412340f78bbe03da07cc0ed01b6177c07b80ed0252036c2ef8049007a00b407c86610b22091c08a812281f304bc09a802d02523eec7c7963b016e08444ab81232c7e091a07bc439048d03b606d80fd0bbe1784024803d01da03dc0428f1c81ef3054076812913ae03dc1bc812113ee2c5a07bcc2513ee2c32076c0ed01ee1d6409040f798120de468340ed86ee04843ac8d0681b7094c1bb83e08093074412585df0bc20124313801b0602492412390bd0f26125c12f40498036177c0588246807b00f400d80ed0c4e03f42ef85e1007a083c102802d025203dc52780db242e091c0248f79092e029c32a800f00220b1430a874b0aee1d3c20140f782523cec24b824681db00f409b812908b614d407b8f3b092e035a01ec1c5013e02641078205041604a42f085df01fa275c0d381330cb6198432a8261217a00f41338f8f01da4de405d90a7288a185201ed0bd0252060c137812d007a3e2481480ed26f216b405d8979000100f609682b302524f3c176803d1ef6407480d80f1061a588201ec17b0b5a00046d8803d2102419482d9054807b04b4831803d1fde416c7f1403d82a604a401e8381015e03e440793430e5e25147bf426f83060acc7d18fa11f563ed49e782ed1f523e9c9f988c50701098604c81a70266195432d81290bbe275c07e85e1013e08141304267825a3eea130c129217a3eb4810812d1f0203b49bc80bb0c2a0f043a5967e826708140d382671ef204a42ef89d701fa) (ReplayFast.packedGroup 6 0x1a9402b851501c1014e092877703c2014c81c87bf06f2047a028c00b2a0603dc00a80d7089a1a9402b851500a203864eb81e10eee09540924053844e0de40bf405180160144082950301ee005406b844d0d4a015c31f85db1646014c01086f70cc203844f6867103421762029c00b00a2176ca8180f7002a035c226862905f20bc41a195a708b2220a028c00b020a540c07b801501ae113435280570a2a18a409a82db026606c450382f100a2014c36186d102121dd2029c00b0c7e540c07b930912020c8cabf92d714e10146005863f00a60144a7a819c826b275c0f08777041104ce37b82da824b1eb422f9038820f00649d541058016540c07b801501ae1134352810709fe0412083c00b2a0603dc22686a50da604162af824e81c3002c0708661049d0386005951b2d62569a00ac00b03ba540c07b8015133e14849d581dd140e267c9c182230602125c94480e102d24b8c202810505c2002ca8180650abe0bda082c2eb0d9e091200ad5b70016540c07b80152af10406016827681d30d24165834681c3002c31f85db03c5005606b8453001618a444180e104460c0424b92892a0603dc1a48347002a10141ff838f0236174c03881512599035e167800b8016152a05ec6d90173499c02cc06b00b1028e11090cc80f31b4c3e1406d80f63c32015cf1f032e012c0238e868017002c09480e90f460f841bb936d04a5002e09480e90f46002c06b4027801604a40749237001655ec92780b9025212ac24981230922120c2568ae30c5e1e6cabc86b302c2015c015800b0252058405c84ab0922009c91b88690c7e064c0f090e90eee49a40564027801655ec317879b0d6604a405c80270476534c07b8057059e038425694e315c6120c248806d249e028c015c72d0816058c09482230b2a0f449b592d7254618c432a863f032616446d3802b02ea3aec1a7402b805608c408f904e8057151c828400b825201e405e81010602088c86280b90f420cbc00584932af248dc252815713a2158401581351d4a01c436782f6820301e409494c8817b02e4094812300f31e8409480b900f20cbc249800b2ca202f438c866d0fb6238205ec4930f420cbc05c800b0e2e489c36040798f4202e439683e10a3604047db40538ae65992017c24b14b628ac5544013824a07342ef801302b63f1c09981f28027004c2ef8053039a085c12b8213087210f437b8177005e503403c92670ee21a5203cc5df05b500be02989d28027177c02981cd002637bc04782852bf9004e01781490026197c2ef863f00a607340ad815901363f1c5f596650c1e15cc08280bd130d00be0e680130266177c0a483f30cbe5394029821704260b6c21c843d005e07c400b800d281a01c4111822f020e05bc24b82c500f105be85a812b02de0aec14541f1a4ce1a840f2c007079905260e68133024a18fc2ef94c12cae53c40f281f10292133c3b8940d051904ce37b843f00060a42092c55b002500be1f78e008027004ca88802f1e06004e09285df026654bc0094133887a00ba009c013026506f637a937503790a460c581bd0ddd04960e681250baa0a440c5835a85230a440ad937085231e8c0e681d6824b07340928fc702b710fc03f4125839a04940ad82410da60a42092c77124ce0494148d2eb054904960e681252abe4c9c10984cf2819062e37b8003245d014e0c580530bbe18fc313855f0cc90a3693382da8317014c2ef863f039a062c04794f507ae0a163b889852966499c0a38281800e57420c5c0530bbe18fc0c58627039a0fcc00388772b4e47e4a3380d10e4e0a0416d933b25d60a12145c2db26760ae4629428586961ca49598c04850307341f98095013601fc490819f17d5062e02985df039a26240c58e12826714ec099412183f604820acc1cd0bbe10e47e384cf2abe17543b7891302b202842af4159871203d44db8158831707342ef863f08723f1c2e886110c1e17540f8818b122650843c982ff08721cb414083f907ea01a41568f97094a1dea140ce9308d61c1c16842779552071c54f426f8bbe07c2134c5232126060c861425facfa321c0668b5881b31ddc245800080f3036458785c700f107268a19125030644b207bd5630391014e00980f700a500be009802e83ef45bc0fb8f6c848f45dc1238f7284930afc52540ef890e1a2426a40ed81de03b20e7c25f039d06be35a81ae8433092437b417982f20864367824980061bba10cc6f702f3480c03ed0912182060c84f404589b219f49e2814500d601143e6828501520aa4a1085df03aa05e202dc05b00fa46540be91ac80fb066c0c1918080b745c48a7818f22b900b60dd82488007016c00186b10d5a1abc03e9059005a0b9c99d8049039e09941cd9331007e1ccc07a8d0680c70454845403f84323d7a016c6b1000601f482c805b0d5a1abc33e82b3005a44cc8ae91b9221600fca26880f0e5e018c26c92eb1fa2489c134406380b6000c03e86ad005a44cc35791b90d624164159915d007e5134407872f2216460403189450bae09ba134c7791ebe44d497891bb11fa4692133c29f1e5100b6358800300fa416402d86ad0d5e19f434d82f109b209a4094922704ce0cbc7e98123005a2132133c2b3062e099c407872f04ee43d44a2912684ef04a4159831704ce204c46a880f11b61cbc13b8945229246148c1839b0ef2)))) (q (q (ReplayFast.packedGroup 6 0x99401b808f00ad036e133803f050620f479e4029820a018401d88d70052079409e926f025900a6030803b09ae00ec46b80610202023c006800f00c602ac09686ad245e370c10c86d51b4e41ec01486a5276e399a047c20502f6422c9b38114809b0134446815e80cb08cc0964061811e00ec46b81810202019417b86ad245e4cc46e182190dee1b5418682b300c21e4c06d803f04ce01243c0826505d6316c0cfc1a7275e4162032c19f011e06040f8803b00ca4e0404d8dc30dee0bb48f4839524fa36d20cfc1810202023c01d88d7204a018c09686ad245e4cc410c86f70daa369c000872906363b7c2028ca920f50606047803b11ae04f40964147a49e0d14ac0408f8076235c109803b11ae040404793c52bca05ea047c03b0202235c047806b09a608640bd408f8076046c2dc8101026a235c9389267079a396c0bd8ecb219100ee01d8219033e1b4c10d403b8f26051c01d810103020904a59808e830300ec2af41478076157c08c40e182320384119403b83ca04f401d84d903e100ee09e81e505b609049758181000e051c01d92672676574417a9579076e0f7a0d0c933255d067e09e855e83031bdc46b90b511ae067c0c08f14833f1bdc46b855f03ca13640f941899e2a42d40c0c089036100a60d980a91c4200a2047c08f23521dfc8d0413d83ca086209dc14902123ff203fc20d00fe3cfc0be8f4c821f4f0c08740fd831a3daa03fc20d032206d48a54077888e01fa022c04500ee52cc08d813b09b203f434a82012b4d04ee08d81490ad659ec0fe882080ef0604022c0450006046c37786d32296011400186ef0da6062c367811b00ee07f417382ef05da0acc880912921de40348c791910702231414740e1829204f40704045808a046c033806b002604ec0f94045823601fc0228043042a06242e6938f01f9062608d909a8303046c0f940458292046c02280a681270cb4049895d191d05d60078a3282df0dbc543404f838e013c55440e781ce21e444091f11006076a07ac1490432062c72c408fa34e470c0cd916c80ef08640c58e3c80a3003408d8149008a072c10b805104420164269801904824cec009940d044653cc0d080f500ee023494982090ae20bd4913808f046903d608d800d002e09fa03bc11b029201141108071030201da047c4a3089501de99d82f502dd012e03b80950442014410b804b011e03be1dd80f4811f13543439269001a00640cf822300be03bc036879c80ef0884028818900ee49a414080c880ef023c81881748097025412040178096005c028404b812a090404a8221007607fc26e8075088a4cec9338f0505ea19f40a481c10b920ce4b3d95a700960a1c0078ec5027a1852025c33904e60b340148147017e082406a40178442025410b8445002e19f437082f50096001c14340178442499c04a8217088a088400b8019001a016403b82f509aa089c0cf94f30639089e08481890ad6001c4a54221812a0b6a10dd08d213605f485440958472011404a814924d207ca061c0c317c60d645fa421383ca1f0a005c26f00150826b30800a824f049c00541f184ba002a09ec13d00150106020800a809b013400541d783ae002a0eac1d50015078eb20800a83bb08dc0054185830a002a0e6c515001507263f8800a83631fbc00541a1acae002a0cec8590015065e350800a811f023c005418f8cc6002a0c0c51d001505d64e9800a82d357cc0054161a9c6002a0adca2100150566a60800a82af52ac0054155a78e002a0a8d3bb0015052631f800a826b195c00541338caa002a092c5db0015047e2f0800a8237177c00541098c4a002a083c641001504163d0800a81ef19ac00540ed8cce002a070c6650015029632f800a8137197400540738cb6002a036c6590015017e314800a80a7189c0054045808a028437b81f2808b4e3c005809b01420254022813d0cc901160058e53028a480c99d84d9138e0794022872912ba0cb41164051842a084c050807e806300c40288f6303363dc2028c089036a46ca018d1751e8e05c48b14021831e06647b14015a1823e24284908e8023002c31491e900160044018801501ae540c07b851508a6014c010937b00a204d2010c301092e3c7c0108a7680a70044010800b2a0603dc314888320da179a010c00b2a0603dc06b8031002a0a8c028844900d201dc008851500ae04d403680208023002c31491e900160054a8180f70022003403b8073127e0af42ed96648023002c10d800b00620054a8180f70446004400c857303020554029800b0c7e1b7c37085d880a7046c9ab40318016005414d8299052e281c06b950301ee0c0428a82230d4a113401880e100be183c23a833f1d7e15cc0ae85750efa014a02fc00b0a2a035c070950301ee005414b844d05360a6450380ed020a1464052821905ee198402f41058016005414b80d72a0603dc64c40ed8016540c07b844d0d4a18a481a800b00a618fc2ec80a51fa900c6005950301ee005414c8a07060211a4018957880a7014c4eb40e594e624b4543406d80da002c0f089d7089a1a94330845f20750386005950301ee015a02fc6a50391014607680e4802b002c00a950301ee145402880e100be041474481552af1017e005805f2a0603dc2ed81070149041600580e10c7e017ca8180f706fe4e5c25740e18016540c07b80d7089a) (q (ReplayFast.packedGroup 6 0x23ea97808f03ba025406c952f018d023ea97808f05b607743c781dd0eee023c16d93a704c60904002872d0146031c00e8f750492445a051c3dd02fe0ddc245409183ba25ea047d52f0dee0774223800f011e4cc4977802f018e122c8e5408f83ba54bc3bb402f8eee00bc000408d820a12b2017ca0b0ed605fc10e8cae8037006c19e802e8117107c692849102c101f6093819280f3003c2af4075800a157a039d579008627fc9cb815480e3049409d406f8bce003a034c041249601d420440639e0e04c47d2403f807e018a018c11b006101960bf800080c33d240b8917680bb041cb5e405b8092179a010c02123663dc40c8919880635794a6c803080b3064c5b840498092047c02c811f009202ac78786f71e2e066c0bd88d71e41016602b808700f6292a02ad06720d605f48344049800a04941198048809700140a6814b00d63032024c6f7008f0014096403f84fa05f401f4019800a0062012c0050236011c087802501661bda023c11b000a019201dc005007500de1078447088610f408f8005029a046c37b82f700e2492c0f286dd006e05fc0184025823600940cd817d213a011c0be811b004a00fc1029023041e082c0f480490d5e3fa4851839d20f1012610780a1040a1bd49ba81bd0daa347402483cf07964412024d68521e5011e08d8047004a05f4280909e808f00a408d8005008e08cc0cd817d2335011e014817d0236001408790a6807f06d47884037807e001401b8463029a523417b4037807e001499882190da600da01fc005007e011c0248da70316086489990cb2b4e12e2024c0050091011e01f8005008e012602d920308c5011e01f8da703164cc410c90cb2b4e1ce4088878123bd00fe01f82192b4e065a01fc73b0e7a00148554025800a08ca010c0211eaa05c48c34019826a00fa00bc47b12a1003e007800501c1005603493d8801f001403c821a801b07dc0148014800b0034998800503ca08640064005801e235c00290b70e6642e200ac1c50e660062007c0a30009003600b8015001a001400790c30e66430200bc1f3002a003400288d7002e00940258f6f22e206348ca402591ae005400280cb02f100560068029218d003600a8005004a00a40f28049001a1cdc0234049800e0242012c02500aa05e40e888d7001e012202ac73b00090096002873b000a009446b8730804b1cdc8f04017804a475a00ac015002e431c0028737244e005433e800d008f45ec0c1919e804b1cec39991da802f19f410c4015a44e19f400288d7005208643984013a0a6114a002c0052662001400a80131b0e005c46b800f00a9005e0028017266207ca00bc00f0009005600281e524b5003e00980bc800b0014007800d008e235c25a400d802602e2002cd8700261a1c00b80730266235c03080152676032402c85b901a200140068615011a2af40128cbd212d00560f2800f1b0e004c00a8129066e01f40a1808b030601bc7d68f8121260cd402e810d0df5022e7c18509211101be0c182691f5901860098017024a032446b81e5001e361c02ac015214e060c84b4017802e4cec023c00f03e5005e00b804702863f0a023c00f0099005e00780170286013200bc34b19b5003e10c81e50daa055c00980170286011c04a8057069612ec6d38fc3001d011e10c86d5002e050c1a581e502ae004c6d388d709761bdc0508057004a003e1968cb718be10c418c400d826601cc007800d09fa517a009c013026605140a480472bca01b40fb4047802601b40998046809b3c5485a80892119004e0098073014a051402681f700a31b4c10c404d80e60294023c1451eda471c044916e8027004c8fb8687008e235c10c8145218e01347904047a3ee1a1c0a2804704320b6a023c1d523ee1a1c33f814501763b1426a80752b2248bc0c44019a31e03f48b540138026051400bc2190da6034c46b81ea802701840238611028a05040098057002e235c19b84d728c24cec26a9269277a1e3c34480190e5215dc9c884290196336a025c73b048d005e0a2818901d9004e0308047028a01bc076805505b6022c02580130aee3c140c3858f032d004e0a282db0b92004c0c38217002e03bc225404b828a0b6c02a8611009615ac2e48187042e03bc25180511fc9012e0a282db1e0a54bc025408b8d0215b42b880de80df051446b806f0d12056c024406f8236047c46b81450aee00649348049a14e01240c181991e91018609e81e5028a018426a833680c300a407680470c2205141878336808f185404587090c2a0184111846d045208940a28141000e05840cb95d101e6011c0c3859900de023c10c86f701ea569c21b81e6811f0ce416d933b080e271c17a95e92bf6030c60140618c2a235c739404d8112425a024cf73031a45da01fc18f022500ee0038053029e053405b803b007e16342ca82f700e2076201fc03b024a053c00395792ba249a417b403b829e053405b82f700e2012401d811b24d100ee2f3803b007d012603880b7000e011c07982230d3e179c01fc05300e23b14a30403b81d6015a01bc261007e1ccc0e740298e1200ec46b809b026a0184014803703ca04f4045926f05ee051c10286150b7e0574026403780c200ec26b802900c200eca1d810111ae0bdc9988dc304321bdc36a830d0d0e0acc08287930092036c40d9277033e06bc17582711dd6) (ReplayFast.packedGroup 6 0x3a3a021c00106ee009c000814902ce2c64248843b0049010697f81ab023a202200fc107029200045ed876b175a124400f8025894a000200bc001013e10ac24881072af22c1c0b58017003f10ec1a940178002129c0368ffa801352a4000c0090002041c5ef4009800a00040838a39020e000400f8bd08003000402180091c1200040218379001300140838e790e5a048c0234001800a05240008009002e2aa46ca8d5916ee122423d8e0b1b0d005e002801709122a1c6a3801f8a7e000400580250002002c85f4017800a052400089d7003e005c54383711902010405885fc808300145438d4719de045c69f4017800a012c1bc8a9f003e052400089d70c6223ec53d80b114e610940208016809700141bc816f14b501060d180050002002c0278003004b01b4854401f800a05240008009145a0de45a94001800a009402b814913ae06ac0008107003e01040f08777009610c480f404b9a26038c481401f800a015c000810702461cb473c801f008f0c2c7db401f8862007a021c00505e5010600280570082010c2188a868087010402b8431000a010401280570292275c0d58d47085610cc97f8cef18562024353923d0ece03e2020c005004a015c0a489d7008601049719383008e074c6a380ff00f63a3a023c0050cea2a1a021c005092e00040a4810700820a5cab686a7276e10044998a1906a20e3c4cf922702be0a1c1784041800a010428f8a86808300140a489d7004a015c0d5804101023a3c0fc80ff0fe624446a3404198a60de46154025800a041c0d28bba803f001408381231cf23eaa000c0010292179c00f95e5278a013200fc1490002179c0468da701a500060008149003e4f140464001808e000409a80248003011c000806d004900060258043008e00141ad80410292275c083929700023ecc73c82110a8e1eb4031904680970524a6c808d0087011c0a486010c12012c028804321c6165a021c00500da052402189d68097014403f40478292041c0f083e907c60fc4023804b00a60154036807e80ab00142af8149020e011c0f083e907c60fc402580f700a704d40998120809705243698068808f0524782808c8087464c04c91d2807f0014055403d800a28e201dc005154236741bc8d4e806f00140914031800a0254554402f9a2606a45dd401f800a4caa00ac0050ad604940f4807b025601c407a8f66801f0db4003c64b000b00c403c800f013600dc04b809d000e005400282330f8616e47588615005e007c05f803a805f00140078079000e1f0c3438233013600540684007800a00bc01b809d008e08640f28097000e014c26d92372afe0374a2e4007808e00dc176809d0432079400386d50d720acc0028129012600f402a813f01e6023c0578554807b00f4023821903ca1b5499880370566001409482ed00aa00fc6f490af213241644a28531062e4e2a01fc73d037e361a01ec04704320794002827b215900ee05d814a806f1bdc007803b00f2026c02d8015006e07c4025806b0b720f540ba8082807700ec007403389124e4a00cc77700c90056007803702920064037400380060052012c033007e015c001c003011201e4019902f03d202ac012806105c607a405582b3096a480c0358a03218e41d483190d10d763e3a012c1e9000601e401980250086205425a4025810e40ba001c079006640bc001801503d202ac1778086802b00cc0128056800700cc01e8057006601e401e80ab05de000c1768043102a4e5c00a84ad210e425c85390751f76418cb1082911a220dc453a40898066009402b8079006640bc07b816502a601ac9a39381010f421c0f68ff280f301e4002805102a501e6002816480c300fc17480aa806700cc863805103d500ce0198f2101120722019c03300c202240b8916480c33d940cd8f48806700cc7b28f7300c21b4c0fd4061806608647b9403380c246d403c800b00ae01e409088fd237a57940c7933b222249c48b28033001640bc04381ef194a09d4126893f1036515c1cb927704da4162030c06100a20482030c1b500c101e603c8172813f008402b40998b5a4132039c099001601cc46b802e8133157c0ce409599420db46ac4091881612b2047cfb104d63eba046c07502590216005805680b7002c02d4083815200dc05340778ada1dca022d1cf26fd00fe1018024807b07f40124037801e002e00580310abe002c0174031800a00ba005c2050015009601284c9008a4f12012c0310abe002c0eb80250316028a012c0210062002c0eb80ad13ad002e01880250016046c08f88d7026a026c9e2812d0dee086404f80990d123ac401b926b258239f201bc03102364f1400588d7025a1bdc173818b26620d2c010811b13ae2874394803d0f8100c604a80a10dee046c0028031001500960058025000a0254050811b0dee00c611981f0804b041c1288155001600941ca80310052504a018c1072cb200843bd402580be04e46dd400b801600942af400b8042002c01289d702024f14096818b1439009604a8025000a42ca010c021011900be01f80510105008601080370abd008622386f700ee10f4221803701ae077404880210062122c0bf83dd0556543c0dd802f074100c622386f700ee10f401b81dd0042122c0bf83dd010a06ec76e4021811e111c37b80770062008201bc08f006e1682051d3c50231))) (q (ReplayFast.packedGroup 6 0x3400e8ca118a6002400880051b0e34c4138807d14aa160c38480410075005e0138031004e005c69f80271ab20064025863d047e13cc65c8009060200440388807101621ec3db805100b630ac38d803d04e201640628a5508d21c243c983c500a6065430f8d4e802f3564012805700be0064025863d043e08fcabd80370e2a00240088d3f005e005c6898071253e13e4817806b100e353c74c8fcb0c3e007c70c82d4806f006411f80370e5a042c65c4041803201b4403887b0c7a187c00f894f00a500e678988d71e2900ce09590c7025642d446b8032800b356411184311bc62714496804108ae058c68380392a2a34c40028471006101060d58206803300640208d95003a351a020c02716cd006600c822b008201fc01680751f0900ce09580792155006e0168f8f00363e12018c031003a00cc640401b80ae01dc46b8f871e2a018450140198032015c00d84890862022200dcd951a8e035c0098cca8033006c244808b011a00640588d7700ba007420c8d228033007400c8cc8811b0074683408b89121094044c05d1aed006e0108d46802b369c2564007802a001a002c007000a006a011c023000d01160028044810f001420e4083800a0682040c0e7000d013e002804e804f009c003407f84be001a03dc0051dd100b6016800680f306ec003407780f6001a000c001030901ce00287f880e306dc003406f800a3a12036ce03000d01ae00080d080d300144eb40659152001a031ce0b000d0186002964280bb5784003405ba69a001a02cc00521e10156646800680a72fe4003405186ee001a026c0cd000d012e07f800680930dcc0034047819e001a020c00501e100e6097800680670dc4003401d86f2001a00cc361000d005e00281e1047a40ba009c365000d00261118008801b38dc003c007020a001ca538005000e078c51c802100ae29ec0d48039155202440b48a9902b22a8409582b5001a29ccad380c1043228b40199040801b0014554812b000e423c83b84410ded001e0028007150d002e0d1800280130cf40084007800a001c0028aa900120494024800b06de0d8c52d800514f629ac1808297092e4e0c0749331011900260028aa906de01040048013000a00745544009800a2aa452d8391008200340048057003210c402387370096013403b800102120a241f28016809b013406a91cd24521acc37e8278809b496c8e5877f0f264722025d25b2279011e0208029238d010610c800d808e1b4c3678041009600146d3800d1551012e002800900ae10c4554913d0e6644ea020c001021200a40764013800a002402b80191546471c2189139093e005c009804b0081011e00280191546005c02380051552070c00480570862127c83e804b800a0fc421b805d0731011e000810901da01060028aa9216a1a543c9801d8e7642da00cc0050ad6002403880f50099005e0028a7b0017001424f800b13ae005c00c81250ad60014554812b01ea471c0028aa9025600a407a91be80330014003c0071541005e0028aa9000e127c00589d70792002402b8431002e113455081250ad6010200bc0070e1200148298aa0801700145548363000a002402b876b090a10c4554800b08ae005a003c009000d002e0028aa90012015c00c876b090a10c40058737062500660028aa906ea002402b81ad0ed612142188a990e1a1c2c39d878b11de20e444e868d0f120a7412d83870d9a19ec4a240178d1a20e44778136800f15e4003400b800a002402b876b08622aa4005812b0a4e1d02005c00504ed0026000800b00ea0612003c005000e28e4002849f000e005c02b84311532187c00e8009154603948f995c71c46292c23c88070916296c44984be8013001400e805700122a6430f8aa90032011c0078a7b1496296c180801101f609c419380c50e122a7c12c95612a71011e0028aa9008e2a6200cc00515522a6400c804794d613cc54f4019800a00745258009000a00640088674803b001426240098012001e002801d00ae001c52d82250862012c516939308ba451c42180468097015c0028a2d03ea29ea00ec005000e296c00281cd0086007439690b8808f0cf45394043800a01ca020c12b01ea44e201ec0fb002100e600280d88033125c00c4033804a19c2015c0211a7d00960029575004205da00fc48d2541006614b8749086e0e2401c8e0f161d005e002803d09122a1a004c057000a28e451680331541000600281490002027c08380091b2a005c09a801f15522f7c00c94011a0e01040138b76803f05246d14017800a00246ca8149020e180400b801f016a01640218bda803f0024000809f020e2f7c0d58d95002e03fc002800100420524083838c802f001455480098002041400094a7000a041c0048a390292000404f8aa3035600840f0902e8013052400080090116363a004c017001200140a4804700b100261bb801f001200040a481030922009401381b88013052400b801f06ee00240814017803e14fc0a48103020e005c5c880010096124c012843b0d89005e000804b09260084083860d218a0c044b78ba5002200ac00b404b800a041c091872d069e3ae47db401f8002027c03d801e8013000404f84910012009421d80411829011e00281490c0202d4021c70901ce360200fc043003e05240ef8d8103be03fc0a487050002027c24880250816) (q (ReplayFast.packedGroup 4 0x1e0f180038006001c0218003000e01d40a84007800e007400740038012000c00e8b768013000c5a94007800a2eea001c00900f201dc00581e9000e002403b803f045601ec01982ed000608ac014801b065a0032001c22b0066006c001800c800f01dc0048079001600240038079045607a4022801102da0024003801d1a9d004603a8fea801b011c0268c8e801700e4790400384321b540c586f700063c84041808700ce369c1768499080201bc74340099ab20024218800d1a0e002c6ce400d8012367416093930092068c242800d1a6200d4629400b93b24e4a004c22b03d201dc6c38075008e002c09280091b29003e0028bde801700b47cf807b1eb100260348495009e00249e290988013013c03b8f12800b002c00280190012013c03b80388013002c00281e90032012c11f804f00e60022005c00500ee00640f4804b047e3c840398fba800b002c00e80050032002c244847b00c6361a005c00b013e3562005c0570056001400c80810e66001400c804b0c7a019402d84551112203402a4005801e002c002805700422d4a007c01d000a2dda005c00516ee001400e8b53020a002c0028019009618f41218051163220243fb8077004600cc00993f708164cc40c58b350d8e2d22004cfb311ae3ec2002c027004a015c00b800f0092) (ReplayFast.packedGroup 1 0xea0004042800303c6001c0048077000a3c4a004c52b000e01dc0054005800a01e40278bce800f00140038003020a2f7c00180150065)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok39829 : (runProg 6 (evenMask 217) (s39829,get4 s39829 0) p39829).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.H1 := by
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
  have Z4 := (m.upC 0 0 [1, 4] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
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
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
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
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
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
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z218 := (m.lowC 4 0 [5, 6, 12, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z303 := (m.upC 6 0 [7, 4, 22] (by decide))
  have Z304 := (m.upC 6 0 [7, 4, 38] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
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
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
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
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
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
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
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
  have Z618 := (m.sepC 12 (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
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
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z994 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z997 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z998 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1000 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1004 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1006 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z1007 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1009 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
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
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1106 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1211 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1213 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1220 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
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
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1331 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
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
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1377 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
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
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1405 := (m.upC 26 1 [30, 10, 58] (by decide))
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
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1447 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1453 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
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
  have Z1471 := (m.upC 28 0 [29, 12] (by decide))
  have Z1472 := (m.upC 28 0 [29, 60] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
  have Z1475 := (m.upC 28 0 [30, 12] (by decide))
  have Z1476 := (m.upC 28 0 [30, 60] (by decide))
  have Z1479 := (m.upC 28 0 [24, 60] (by decide))
  have Z1483 := (m.lowC 28 0 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1489 := (m.upC 28 1 [30, 24] (by decide))
  have Z1490 := (m.upC 28 1 [30, 20] (by decide))
  have Z1491 := (m.upC 28 1 [30, 12] (by decide))
  have Z1493 := (m.upC 28 1 [24, 20] (by decide))
  have Z1494 := (m.upC 28 1 [24, 12] (by decide))
  have Z1496 := (m.upC 28 1 [20, 12] (by decide))
  have Z1499 := (m.lowC 28 1 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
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
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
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
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1994 := (m.upC 38 0 [34, 46, 54] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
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
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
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
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2304 := (m.upC 44 0 [46, 60] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2307 := (m.upC 44 0 [40, 60] (by decide))
  have Z2308 := (m.upC 44 0 [40, 12] (by decide))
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
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2397 := (m.upC 46 0 [44, 38, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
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
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
  have Z2498 := (m.upC 48 0 [50, 16] (by decide))
  have Z2502 := (m.upC 48 0 [56, 32] (by decide))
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
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2529 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2530 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2531 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2532 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2549 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2550 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2552 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2553 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2555 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2557 := (m.upC 49 1 [48, 57, 17] (by decide))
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
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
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
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2737 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2746 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2790 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2793 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2850 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2856 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2859 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2961 := (m.upC 57 0 [59, 49, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3007 := (m.upC 58 0 [59, 50, 42] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3125 := (m.upC 60 0 [52, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3363 := (m.bitC 4 1 (by decide))
  have Z3366 := (m.bitC 4 3 (by decide))
  have Z3370 := (m.bitC 4 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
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
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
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
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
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
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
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
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z4013 := (m.poolC true [7, 37] [16] 0 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4047 := (m.poolC true [7, 62] [32] 0 0 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4066 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4117 := (m.poolC true [11, 62] [16] 0 0 (by decide))
  have Z4118 := (m.poolC true [11, 62] [16] 1 0 (by decide))
  have Z4119 := (m.poolC true [11, 62] [32] 0 0 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4224 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4257 := (m.poolC true [19, 22] [16] 0 0 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4265 := (m.poolC true [19, 26] [16] 0 0 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4273 := (m.poolC true [19, 35] [16] 0 0 (by decide))
  have Z4274 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4298 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4321 := (m.poolC true [21, 26] [16] 0 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4330 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4333 := (m.poolC true [21, 37] [16] 0 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4365 := (m.poolC true [21, 62] [16] 0 0 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4367 := (m.poolC true [21, 62] [32] 0 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4388 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4390 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4392 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4405 := (m.poolC true [22, 55] [16] 0 0 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4407 := (m.poolC true [22, 55] [32] 0 0 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4419 := (m.poolC true [22, 62] [32] 0 0 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4421 := (m.poolC true [25, 26] [16] 0 0 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4447 := (m.poolC true [25, 42] [32] 0 0 (by decide))
  have Z4465 := (m.poolC true [25, 62] [16] 0 0 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4467 := (m.poolC true [25, 62] [32] 0 0 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4469 := (m.poolC true [26, 31] [16] 0 0 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4491 := (m.poolC true [26, 42] [32] 0 0 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4511 := (m.poolC true [26, 62] [32] 0 0 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4529 := (m.poolC true [31, 42] [16] 0 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4550 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4553 := (m.poolC true [35, 37] [16] 0 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4558 := (m.poolC true [35, 38] [16] 1 0 (by decide))
  have Z4559 := (m.poolC true [35, 38] [32] 0 0 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4606 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4618 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4623 := (m.poolC true [38, 41] [32] 0 0 (by decide))
  have Z4627 := (m.poolC true [38, 42] [32] 0 0 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4646 := (m.poolC true [38, 62] [16] 1 0 (by decide))
  have Z4647 := (m.poolC true [38, 62] [32] 0 0 (by decide))
  have Z4648 := (m.poolC true [38, 62] [32] 0 1 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4655 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4660 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4670 := (m.poolC true [41, 62] [16] 1 0 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4672 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4692 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4707 := (m.poolC true [47, 62] [32] 0 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4717 := (m.poolC true [55, 62] [16] 0 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [32] 0 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 62] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5875 := (m.poolC false [3] [12, 60] 1 0 (by decide))
  have Z5879 := (m.poolC false [5] [12, 60] 1 0 (by decide))
  have Z5883 := (m.poolC false [6] [12, 60] 1 0 (by decide))
  have Z5899 := (m.poolC false [17] [12, 60] 1 0 (by decide))
  have Z5903 := (m.poolC false [18] [12, 60] 1 0 (by decide))
  have Z5919 := (m.poolC false [34] [12, 60] 1 0 (by decide))
  have Z5923 := (m.poolC false [39] [12, 60] 1 0 (by decide))
  have Z5939 := (m.poolC false [54] [12, 60] 1 0 (by decide))
  have Z5947 := (m.poolC false [58] [12, 60] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [12] 1 0 (by decide))
  have Z5971 := (m.poolC false [3, 15] [60] 0 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 27] [12] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [12] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [12] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 39] [12] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 43] [12] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 53] [12] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 54] [12] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 57] [12] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 58] [12] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 63] [12] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 10] [12] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [12] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 43] [12] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 57] [12] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 58] [12] 1 0 (by decide))
  have Z6102 := (m.poolC false [6, 9] [12] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6110 := (m.poolC false [6, 15] [12] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6126 := (m.poolC false [6, 27] [12] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6142 := (m.poolC false [6, 43] [12] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6155 := (m.poolC false [6, 54] [60] 0 0 (by decide))
  have Z6162 := (m.poolC false [6, 58] [12] 1 0 (by decide))
  have Z6167 := (m.poolC false [6, 63] [60] 0 0 (by decide))
  have Z6170 := (m.poolC false [9, 10] [12] 1 0 (by decide))
  have Z6174 := (m.poolC false [9, 15] [12] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6190 := (m.poolC false [9, 27] [12] 1 0 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6202 := (m.poolC false [9, 39] [12] 1 0 (by decide))
  have Z6206 := (m.poolC false [9, 43] [12] 1 0 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6234 := (m.poolC false [10, 15] [12] 1 0 (by decide))
  have Z6235 := (m.poolC false [10, 15] [60] 0 0 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6250 := (m.poolC false [10, 27] [12] 1 0 (by decide))
  have Z6251 := (m.poolC false [10, 27] [60] 0 0 (by decide))
  have Z6254 := (m.poolC false [10, 33] [12] 1 0 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6262 := (m.poolC false [10, 39] [12] 1 0 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6286 := (m.poolC false [10, 58] [12] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [12] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [12] 1 0 (by decide))
  have Z6299 := (m.poolC false [15, 18] [60] 0 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [12] 1 0 (by decide))
  have Z6307 := (m.poolC false [15, 27] [60] 0 0 (by decide))
  have Z6310 := (m.poolC false [15, 33] [12] 1 0 (by decide))
  have Z6311 := (m.poolC false [15, 33] [60] 0 0 (by decide))
  have Z6314 := (m.poolC false [15, 34] [12] 1 0 (by decide))
  have Z6315 := (m.poolC false [15, 34] [60] 0 0 (by decide))
  have Z6318 := (m.poolC false [15, 39] [12] 1 0 (by decide))
  have Z6321 := (m.poolC false [15, 43] [12] 0 0 (by decide))
  have Z6322 := (m.poolC false [15, 43] [12] 1 0 (by decide))
  have Z6323 := (m.poolC false [15, 43] [60] 0 0 (by decide))
  have Z6326 := (m.poolC false [15, 51] [12] 1 0 (by decide))
  have Z6327 := (m.poolC false [15, 51] [60] 0 0 (by decide))
  have Z6330 := (m.poolC false [15, 53] [12] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 54] [12] 1 0 (by decide))
  have Z6335 := (m.poolC false [15, 54] [60] 0 0 (by decide))
  have Z6341 := (m.poolC false [15, 58] [12] 0 0 (by decide))
  have Z6342 := (m.poolC false [15, 58] [12] 1 0 (by decide))
  have Z6343 := (m.poolC false [15, 58] [60] 0 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [12] 1 0 (by decide))
  have Z6347 := (m.poolC false [15, 63] [60] 0 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 57] [12] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 58] [12] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [12] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 39] [12] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 43] [12] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 53] [12] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 57] [12] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 58] [12] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [12] 1 0 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6498 := (m.poolC false [27, 34] [12] 1 0 (by decide))
  have Z6502 := (m.poolC false [27, 39] [12] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6542 := (m.poolC false [33, 43] [12] 1 0 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6550 := (m.poolC false [33, 53] [12] 1 0 (by decide))
  have Z6554 := (m.poolC false [33, 54] [12] 1 0 (by decide))
  have Z6558 := (m.poolC false [33, 57] [12] 1 0 (by decide))
  have Z6562 := (m.poolC false [33, 58] [12] 1 0 (by decide))
  have Z6567 := (m.poolC false [33, 63] [60] 0 0 (by decide))
  have Z6570 := (m.poolC false [34, 39] [12] 1 0 (by decide))
  have Z6574 := (m.poolC false [34, 43] [12] 1 0 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6582 := (m.poolC false [34, 53] [12] 1 0 (by decide))
  have Z6586 := (m.poolC false [34, 54] [12] 1 0 (by decide))
  have Z6590 := (m.poolC false [34, 57] [12] 1 0 (by decide))
  have Z6594 := (m.poolC false [34, 58] [12] 1 0 (by decide))
  have Z6602 := (m.poolC false [39, 43] [12] 1 0 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6610 := (m.poolC false [39, 53] [12] 1 0 (by decide))
  have Z6614 := (m.poolC false [39, 54] [12] 1 0 (by decide))
  have Z6618 := (m.poolC false [39, 57] [12] 1 0 (by decide))
  have Z6622 := (m.poolC false [39, 58] [12] 1 0 (by decide))
  have Z6626 := (m.poolC false [39, 63] [12] 1 0 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6638 := (m.poolC false [43, 54] [12] 1 0 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6666 := (m.poolC false [51, 58] [12] 1 0 (by decide))
  have Z6674 := (m.poolC false [53, 54] [12] 1 0 (by decide))
  have Z6690 := (m.poolC false [54, 57] [12] 1 0 (by decide))
  have Z6694 := (m.poolC false [54, 58] [12] 1 0 (by decide))
  have Z6698 := (m.poolC false [54, 63] [12] 1 0 (by decide))
  have Z6710 := (m.poolC false [58, 63] [12] 1 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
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
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 58] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 54, 58] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 58] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 10, 43] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 58] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 43] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 43, 54] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 58] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 54, 58] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [10, 15, 53] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 15, 58] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 27, 58] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [10, 54, 58] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [10, 54, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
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
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 33, 54] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 34, 58] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 43, 58] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 54, 58] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 34, 58] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [27, 43, 58] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [27, 53, 54] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 58, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 58] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 54, 58] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 43, 58] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 54, 58] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 54, 63] [] 0 0 (by decide))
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
  have Z7813 := (m.poolC false [39, 54, 58] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 58, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [43, 51, 58] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [43, 54, 57] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [43, 54, 58] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [43, 54, 63] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [43, 57, 58] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [43, 57, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [43, 58, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [51, 54, 58] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [51, 58, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [53, 54, 57] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [54, 58, 63] [] 0 0 (by decide))
  intro h16 h24 h44 h60 h63 h64 h80 h88 h94 h98 h100 h102 h103 h120 h124 h126 h127
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u29 := Z1466
  have u93 := Z1467
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u125 := (R u126 (R u109 (R u93 Z3141 93) 109) 126)
  have u62 := (R u126 Z3158 126)
  have good : Claims4 f s39829 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3455,Z7244,(R u1 Z3 1)⟩,⟨Z595,(R (R Z4707 u63 63) u127 127),Z595,Z595⟩,⟨Z1408,Z5335,Z1408,Z1408⟩,⟨(R u109 Z2313 109),(R (R Z6110 u16 16) u80 80),(R u109 Z2313 109),(R u109 Z2313 109)⟩⟩,⟨⟨Z158,Z3679,(R (R Z7439 u16 16) u80 80),Z158⟩,⟨Z931,Z4852,Z931,Z931⟩,⟨(R u29 Z1508 29),(R (R Z5463 u63 63) u127 127),(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u113 Z2508 113),Z6382,(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨Z310,Z3881,(R Z7598 u44 44),Z310⟩,⟨(R u93 Z1070 93),(R Z5064 u102 102),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1936,(R (R Z5637 u63 63) u127 127),Z1936,Z1936⟩,⟨(R u113 Z2714 113),(R (R Z6764 u16 16) u80 80),(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨Z492,(R Z4386 u102 102),Z7771,Z492⟩,⟨(R u24 Z1226 24),Z5201,(R u24 Z1226 24),(R u24 Z1226 24)⟩,⟨(R Z2157 u44 44),(R (R (R Z5806 u63 63) u102 102) u127 127),(R Z2157 u44 44),(R Z2157 u44 44)⟩,⟨(R u60 Z3056 60),(R (R (R Z6936 u16 16) u80 80) u98 98),(R u60 Z3056 60),(R u60 Z3056 60)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3505,(R (R (R Z7297 u16 16) u80 80) u98 98),(R u65 Z29 65)⟩,⟨(R u45 (R u29 Z638 29) 45),Z4753,(R u45 (R u29 Z638 29) 45),(R u45 (R u29 Z638 29) 45)⟩,⟨Z1424,(R Z5363 u100 100),Z1424,Z1424⟩,⟨(R u45 Z2336 45),Z6182,(R u45 Z2336 45),(R u45 Z2336 45)⟩⟩,⟨⟨Z184,Z3719,(R (R Z7457 u16 16) u80 80),Z184⟩,⟨Z972,(R (R Z4888 u63 63) u127 127),Z972,Z972⟩,⟨(R (R Z1629 u16 16) u64 64),(R (R (R Z5505 u63 63) u120 120) u127 127),(R (R Z1629 u16 16) u64 64),(R (R Z1629 u16 16) u64 64)⟩,⟨(R u49 Z2526 49),Z6498,(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨(R Z349 u103 103),Z4132,(R Z7691 u98 98),(R Z349 u103 103)⟩,⟨Z1131,(R Z5093 u102 102),Z1131,Z1131⟩,⟨Z1995,(R Z5681 u103 103),Z1995,Z1995⟩,⟨Z2797,(R (R (R Z6792 u16 16) u64 64) u80 80),Z2797,Z2797⟩⟩,⟨⟨Z511,(R (R Z4467 u63 63) u127 127),(R Z7797 u44 44),Z511⟩,⟨Z1328,(R Z5239 u103 103),Z1328,Z1328⟩,⟨(R Z2188 u98 98),(R (R Z5856 u63 63) u127 127),(R Z2188 u98 98),(R Z2188 u98 98)⟩,⟨(R u126 Z3306 126),(R (R Z7038 u16 16) u80 80),(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3579,(R Z7356 u98 98),(R u65 Z62 65)⟩,⟨(R Z745 u16 16),(R Z4789 u100 100),(R Z745 u16 16),(R Z745 u16 16)⟩,⟨Z1450,(R Z5392 u103 103),Z1450,Z1450⟩,⟨(R u109 Z2412 109),Z6262,(R u109 Z2412 109),(R u109 Z2412 109)⟩⟩,⟨⟨(R u65 Z239 65),Z3763,(R (R Z7474 u16 16) u80 80),(R u65 Z239 65)⟩,⟨(R u24 Z996 24),(R (R Z4951 u63 63) u127 127),(R u24 Z996 24),(R u24 Z996 24)⟩,⟨Z1734,(R Z5552 u102 102),Z1734,Z1734⟩,⟨(R u49 Z2579 49),Z6582,(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨Z383,(R (R Z4252 u63 63) u127 127),(R Z7716 u44 44),Z383⟩,⟨Z1192,Z5127,Z1192,Z1192⟩,⟨Z2041,(R Z5725 u103 103),Z2041,Z2041⟩,⟨(R Z2861 u64 64),(R Z6842 u98 98),(R Z2861 u64 64),(R Z2861 u64 64)⟩⟩,⟨⟨Z542,(R (R Z4553 u100 100) u102 102),(R Z7819 u44 44),Z542⟩,⟨(R Z1355 u94 94),(R (R Z5277 u102 102) u103 103),(R Z1355 u94 94),(R Z1355 u94 94)⟩,⟨Z2223,(R (R Z5971 u16 16) u80 80),Z2223,Z2223⟩,⟨Z3353,Z7099,Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3637,(R (R Z7409 u16 16) u80 80),(R u1 Z103 1)⟩,⟨(R u113 (R u65 Z875 65) 113),(R Z4817 u102 102),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u29 Z1475 29),(R (R Z5430 u63 63) u127 127),(R u29 Z1475 29),(R u29 Z1475 29)⟩,⟨Z2478,(R (R (R Z6323 u16 16) u44 44) u80 80),Z2478,Z2478⟩⟩,⟨⟨Z281,Z3825,(R Z7500 u64 64),Z281⟩,⟨Z1019,Z5006,Z1019,Z1019⟩,⟨Z1821,(R Z5590 u103 103),Z1821,Z1821⟩,⟨(R u113 Z2617 113),Z6674,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z455,Z4321,(R Z7745 u98 98),Z455⟩,⟨(R u24 Z1209 24),(R (R Z5161 u102 102) u120 120),(R u24 Z1209 24),(R u24 Z1209 24)⟩,⟨(R (R (R Z2080 u102 102) u103 103) u120 120),(R (R (R (R Z5760 u63 63) u100 100) u102 102) u127 127),(R (R (R Z2080 u102 102) u103 103) u120 120),(R (R (R Z2080 u102 102) u103 103) u120 120)⟩,⟨(R u126 Z2990 126),Z6860,(R u126 Z2990 126),(R u126 Z2990 126)⟩⟩,⟨⟨Z561,(R (R (R Z4620 u63 63) u102 102) u127 127),(R Z7845 u64 64),Z561⟩,⟨Z1388,Z5313,Z1388,Z1388⟩,⟨Z2281,Z6038,Z2281,Z2281⟩,⟨Z3393,(R Z7181 u44 44),Z3393,Z3393⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3463,(R Z7251 u98 98),(R u1 Z16 1)⟩,⟨Z605,(R (R (R Z4719 u63 63) u120 120) u127 127),Z605,Z605⟩,⟨Z1412,Z5341,Z1412,Z1412⟩,⟨(R u109 Z2318 109),(R Z6130 u98 98),(R u109 Z2318 109),(R u109 Z2318 109)⟩⟩,⟨⟨Z162,Z3688,(R (R (R Z7444 u16 16) u80 80) u98 98),Z162⟩,⟨Z936,(R (R Z4859 u100 100) u102 102),Z936,Z936⟩,⟨(R u29 Z1556 29),(R Z5474 u102 102),(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u113 Z2512 113),Z6406,(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨Z320,(R Z4020 u103 103),Z7606,Z320⟩,⟨(R u93 Z1083 93),Z5074,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1943,(R Z5653 u100 100),Z1943,Z1943⟩,⟨Z2734,(R (R Z6779 u16 16) u80 80),Z2734,Z2734⟩⟩,⟨⟨Z498,(R Z4405 u120 120),(R Z7775 u64 64),Z498⟩,⟨(R u93 Z1281 93),Z5208,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R Z2162 u44 44),(R (R Z5819 u103 103) u120 120),(R Z2162 u44 44),(R Z2162 u44 44)⟩,⟨(R (R u60 (R Z3075 u44 44) 60) u64 64),(R (R Z6940 u16 16) u80 80),(R (R u60 (R Z3075 u44 44) 60) u64 64),(R (R u60 (R Z3075 u44 44) 60) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3547,(R (R Z7301 u16 16) u80 80),(R u65 Z34 65)⟩,⟨(R u109 (R u93 Z664 93) 109),Z4761,(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u60 Z1428 60),(R Z5369 u120 120),(R u60 Z1428 60),(R u60 Z1428 60)⟩,⟨(R u109 Z2359 109),Z6202,(R u109 Z2359 109),(R u109 Z2359 109)⟩⟩,⟨⟨(R Z191 u100 100),Z3733,(R (R (R Z7461 u16 16) u44 44) u80 80),(R Z191 u100 100)⟩,⟨Z983,(R (R (R Z4900 u63 63) u120 120) u127 127),Z983,Z983⟩,⟨(R (R Z1655 u80 80) u94 94),(R Z5524 u103 103),(R (R Z1655 u80 80) u94 94),(R (R Z1655 u80 80) u94 94)⟩,⟨(R u49 Z2531 49),(R Z6534 u98 98),(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨Z353,(R Z4156 u102 102),(R Z7698 u44 44),Z353⟩,⟨(R (R Z1145 u88 88) u94 94),Z5104,(R (R Z1145 u88 88) u94 94),(R (R Z1145 u88 88) u94 94)⟩,⟨Z2001,(R (R Z5692 u63 63) u127 127),Z2001,Z2001⟩,⟨(R (R Z2835 u120 120) u127 127),Z6810,(R (R Z2835 u120 120) u127 127),(R (R Z2835 u120 120) u127 127)⟩⟩,⟨⟨Z518,Z4491,(R Z7801 u44 44),Z518⟩,⟨Z1333,Z5253,Z1333,Z1333⟩,⟨Z2205,Z5879,Z2205,Z2205⟩,⟨Z3319,(R (R Z7069 u16 16) u80 80),Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3594,Z7371,(R u65 Z67 65)⟩,⟨Z750,(R Z4795 u120 120),Z750,Z750⟩,⟨Z1460,(R (R Z5402 u63 63) u127 127),Z1460,Z1460⟩,⟨(R (R Z2456 u44 44) u64 64),(R (R Z6294 u16 16) u80 80),(R (R Z2456 u44 44) u64 64),(R (R Z2456 u44 44) u64 64)⟩⟩,⟨⟨Z255,Z3793,(R (R Z7479 u16 16) u80 80),Z255⟩,⟨(R u24 Z1000 24),(R (R Z4965 u63 63) u127 127),(R u24 Z1000 24),(R u24 Z1000 24)⟩,⟨Z1765,(R (R Z5562 u103 103) u120 120),Z1765,Z1765⟩,⟨(R u49 Z2589 49),(R Z6602 u44 44),(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨(R Z402 u88 88),Z4258,(R Z7733 u98 98),(R Z402 u88 88)⟩,⟨(R Z1196 u88 88),(R (R Z5137 u63 63) u127 127),(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨Z2045,Z5732,Z2045,Z2045⟩,⟨(R u113 Z2928 113),(R (R Z6847 u64 64) u98 98),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨Z546,(R (R Z4560 u100 100) u103 103),(R Z7827 u44 44),Z546⟩,⟨Z1360,(R Z5285 u103 103),Z1360,Z1360⟩,⟨Z2230,(R Z5990 u98 98),Z2230,Z2230⟩,⟨Z3363,(R Z7133 u98 98),Z3363,Z3363⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3644,(R (R Z7414 u16 16) u80 80),(R u65 Z117 65)⟩,⟨Z905,(R Z4822 u120 120),Z905,Z905⟩,⟨(R u93 Z1489 93),Z5437,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R Z2485 u80 80),(R (R Z6334 u16 16) u80 80),(R Z2485 u80 80),(R Z2485 u80 80)⟩⟩,⟨⟨Z290,Z3854,(R Z7525 u98 98),Z290⟩,⟨Z1029,(R Z5015 u100 100),Z1029,Z1029⟩,⟨Z1828,(R (R Z5597 u63 63) u127 127),Z1828,Z1828⟩,⟨(R u60 Z2646 60),(R Z6710 u64 64),(R u60 Z2646 60),(R u60 Z2646 60)⟩⟩,⟨⟨Z466,(R Z4333 u102 102),(R (R Z7749 u44 44) u98 98),Z466⟩,⟨(R u24 Z1213 24),Z5173,(R u24 Z1213 24),(R u24 Z1213 24)⟩,⟨(R u45 Z2084 45),(R (R (R Z5778 u63 63) u100 100) u127 127),(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨(R u60 Z3007 60),(R Z6864 u44 44),(R u60 Z3007 60),(R u60 Z3007 60)⟩⟩,⟨⟨Z565,(R (R Z4636 u103 103) u120 120),Z565,Z565⟩,⟨Z1392,(R Z5319 u103 103),Z1392,Z1392⟩,⟨(R (R Z2293 u100 100) u124 124),Z6058,(R (R Z2293 u100 100) u124 124),(R (R Z2293 u100 100) u124 124)⟩,⟨Z3422,(R (R Z7193 u16 16) u80 80),Z3422,Z3422⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3489,Z7266,(R u65 Z21 65)⟩,⟨(R Z612 u80 80),Z4737,(R Z612 u80 80),(R Z612 u80 80)⟩,⟨Z1416,Z5345,Z1416,Z1416⟩,⟨(R u109 Z2324 109),Z6146,(R u109 Z2324 109),(R u109 Z2324 109)⟩⟩,⟨⟨Z166,Z3707,(R (R (R Z7448 u16 16) u80 80) u98 98),Z166⟩,⟨Z959,(R (R Z4868 u102 102) u103 103),Z959,Z959⟩,⟨(R u93 Z1580 93),(R (R Z5484 u103 103) u120 120),(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u113 Z2516 113),(R Z6422 u44 44),(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨Z329,(R (R Z4048 u63 63) u127 127),(R Z7611 u64 64),Z329⟩,⟨Z1101,(R Z5079 u102 102),Z1101,Z1101⟩,⟨Z1948,(R Z5659 u120 120),Z1948,Z1948⟩,⟨(R Z2756 u62 62),(R (R Z6784 u16 16) u80 80),(R Z2756 u62 62),(R Z2756 u62 62)⟩⟩,⟨⟨Z502,(R (R Z4419 u63 63) u127 127),(R Z7780 u44 44),Z502⟩,⟨(R u93 Z1293 93),(R (R Z5221 u63 63) u127 127),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z2174,(R (R Z5828 u103 103) u120 120),Z2174,Z2174⟩,⟨(R u45 (R u29 Z3125 29) 45),Z6948,(R u45 (R u29 Z3125 29) 45),(R u45 (R u29 Z3125 29) 45)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3564,Z7309,(R u1 Z38 1)⟩,⟨(R Z695 u16 16),Z4772,(R Z695 u16 16),(R Z695 u16 16)⟩,⟨(R u60 Z1432 60),(R Z5375 u100 100),(R u60 Z1432 60),(R u60 Z1432 60)⟩,⟨Z2382,(R (R Z6234 u16 16) u80 80),Z2382,Z2382⟩⟩,⟨⟨(R u1 Z195 1),Z3739,(R (R Z7466 u16 16) u80 80),(R u1 Z195 1)⟩,⟨Z988,(R (R Z4920 u63 63) u127 127),Z988,Z988⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z5533 u102 102),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2552 113),(R Z6550 u98 98),(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨Z360,(R (R Z4187 u63 63) u127 127),Z7706,Z360⟩,⟨(R u24 Z1154 24),Z5110,(R u24 Z1154 24),(R u24 Z1154 24)⟩,⟨Z2033,(R (R (R Z5704 u63 63) u120 120) u127 127),Z2033,Z2033⟩,⟨Z2841,Z6830,Z2841,Z2841⟩⟩,⟨⟨Z525,(R Z4516 u100 100),Z7805,Z525⟩,⟨Z1341,(R Z5259 u102 102),Z1341,Z1341⟩,⟨(R Z2211 u44 44),Z5919,(R Z2211 u44 44),(R Z2211 u44 44)⟩,⟨Z3327,(R (R Z7074 u16 16) u80 80),Z3327,Z3327⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3615,(R Z7394 u64 64),(R u1 Z89 1)⟩,⟨(R Z773 u80 80),Z4802,(R Z773 u80 80),(R Z773 u80 80)⟩,⟨(R Z1464 u124 124),(R (R Z5411 u63 63) u127 127),(R Z1464 u124 124),(R Z1464 u124 124)⟩,⟨(R (R (R Z2460 u16 16) u44 44) u64 64),(R (R Z6307 u16 16) u80 80),(R (R (R Z2460 u16 16) u44 44) u64 64),(R (R (R Z2460 u16 16) u44 44) u64 64)⟩⟩,⟨⟨Z263,Z3810,(R (R (R Z7485 u16 16) u64 64) u80 80),Z263⟩,⟨Z1004,Z4979,Z1004,Z1004⟩,⟨Z1789,(R (R Z5571 u63 63) u127 127),Z1789,Z1789⟩,⟨(R u113 Z2603 113),Z6618,(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨Z406,(R Z4274 u100 100),(R Z7737 u98 98),Z406⟩,⟨Z1200,(R Z5144 u120 120),Z1200,Z1200⟩,⟨Z2049,(R Z5739 u120 120),Z2049,Z2049⟩,⟨(R Z2942 u125 125),Z6851,(R Z2942 u125 125),(R Z2942 u125 125)⟩⟩,⟨⟨Z551,(R (R (R Z4588 u63 63) u100 100) u127 127),(R (R Z7831 u44 44) u64 64),Z551⟩,⟨Z1374,(R (R (R Z5291 u63 63) u103 103) u127 127),Z1374,Z1374⟩,⟨Z2237,Z6006,Z2237,Z2237⟩,⟨Z3373,Z7147,Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3652,(R (R Z7419 u16 16) u80 80),(R u65 Z127 65)⟩,⟨Z920,Z4831,Z920,Z920⟩,⟨(R u93 Z1494 93),(R Z5445 u102 102),(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u49 Z2491 49),(R (R Z6343 u16 16) u80 80),(R u49 Z2491 49),(R u49 Z2491 49)⟩⟩,⟨⟨(R Z297 u102 102),Z3859,Z7533,(R Z297 u102 102)⟩,⟨(R Z1036 u88 88),(R Z5030 u103 103),(R Z1036 u88 88),(R Z1036 u88 88)⟩,⟨Z1837,(R (R Z5608 u100 100) u102 102),Z1837,Z1837⟩,⟨(R (R Z2676 u120 120) u124 124),Z6735,(R (R Z2676 u120 120) u124 124),(R (R Z2676 u120 120) u124 124)⟩⟩,⟨⟨Z475,(R Z4354 u120 120),(R Z7754 u98 98),Z475⟩,⟨(R u24 Z1217 24),(R (R Z5182 u63 63) u127 127),(R u24 Z1217 24),(R u24 Z1217 24)⟩,⟨(R u109 Z2121 109),(R (R Z5789 u102 102) u103 103),(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨Z3045,Z6872,Z3045,Z3045⟩⟩,⟨⟨Z579,Z4651,Z579,Z579⟩,⟨Z1396,(R Z5323 u120 120),Z1396,Z1396⟩,⟨(R u45 Z2299 45),(R Z6074 u44 44),(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨Z3430,(R (R Z7200 u16 16) u80 80),Z3430,Z3430⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3498,Z7288,(R u65 Z25 65)⟩,⟨(R Z617 u80 80),(R Z4743 u103 103),(R Z617 u80 80),(R Z617 u80 80)⟩,⟨(R u60 Z1420 60),(R Z5353 u100 100),(R u60 Z1420 60),(R u60 Z1420 60)⟩,⟨(R u45 Z2330 45),(R Z6167 u64 64),(R u45 Z2330 45),(R u45 Z2330 45)⟩⟩,⟨⟨Z175,Z3713,(R (R Z7453 u16 16) u80 80),Z175⟩,⟨Z968,(R (R (R Z4875 u63 63) u102 102) u127 127),Z968,Z968⟩,⟨(R u93 Z1591 93),(R Z5495 u120 120),(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u113 Z2521 113),Z6438,(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨Z340,(R (R Z4118 u63 63) u127 127),(R Z7629 u64 64),Z340⟩,⟨(R u24 Z1111 24),(R (R Z5087 u63 63) u127 127),(R u24 Z1111 24),(R u24 Z1111 24)⟩,⟨Z1987,(R Z5674 u102 102),Z1987,Z1987⟩,⟨(R (R Z2783 u102 102) u120 120),(R (R Z6788 u16 16) u80 80),(R (R Z2783 u102 102) u120 120),(R (R Z2783 u102 102) u120 120)⟩⟩,⟨⟨Z507,(R Z4436 u102 102),Z7785,Z507⟩,⟨Z1321,Z5230,Z1321,Z1321⟩,⟨(R Z2184 u98 98),(R Z5843 u120 120),(R Z2184 u98 98),(R Z2184 u98 98)⟩,⟨(R u126 (R (R Z3206 u94 94) u125 125) 126),(R Z6996 u98 98),(R u126 (R (R Z3206 u94 94) u125 125) 126),(R u126 (R (R Z3206 u94 94) u125 125) 126)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3572,Z7351,(R u1 Z42 1)⟩,⟨(R (R Z720 u80 80) u94 94),(R (R Z4783 u63 63) u127 127),(R (R Z720 u80 80) u94 94),(R (R Z720 u80 80) u94 94)⟩,⟨Z1442,(R (R (R Z5381 u63 63) u100 100) u127 127),Z1442,Z1442⟩,⟨(R u45 Z2393 45),Z6250,(R u45 Z2393 45),(R u45 Z2393 45)⟩⟩,⟨⟨(R u65 Z226 65),Z3759,(R (R (R Z7470 u16 16) u44 44) u80 80),(R u65 Z226 65)⟩,⟨Z992,Z4940,Z992,Z992⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R Z5541 u63 63) u127 127),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨Z2575,(R (R Z6567 u64 64) u98 98),Z2575,Z2575⟩⟩,⟨⟨(R u24 Z369 24),Z4206,(R Z7712 u44 44),(R u24 Z369 24)⟩,⟨Z1167,(R Z5118 u102 102),Z1167,Z1167⟩,⟨Z2037,(R Z5718 u102 102),Z2037,Z2037⟩,⟨(R u24 Z2850 24),(R Z6838 u64 64),(R u24 Z2850 24),(R u24 Z2850 24)⟩⟩,⟨⟨Z531,(R Z4538 u120 120),Z7809,Z531⟩,⟨Z1348,(R Z5264 u120 120),Z1348,Z1348⟩,⟨Z2217,Z5954,Z2217,Z2217⟩,⟨Z3339,(R (R Z7080 u16 16) u80 80),Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3620,(R (R Z7403 u16 16) u80 80),(R u1 Z99 1)⟩,⟨(R u49 (R u1 Z846 1) 49),(R Z4809 u120 120),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u29 Z1471 29),(R Z5423 u103 103),(R u29 Z1471 29),(R u29 Z1471 29)⟩,⟨Z2469,(R (R Z6315 u16 16) u80 80),Z2469,Z2469⟩⟩,⟨⟨Z270,Z3817,Z7490,Z270⟩,⟨(R u24 Z1008 24),(R Z4992 u100 100),(R u24 Z1008 24),(R u24 Z1008 24)⟩,⟨(R (R Z1814 u100 100) u103 103),(R (R Z5580 u63 63) u127 127),(R (R Z1814 u100 100) u103 103),(R (R Z1814 u100 100) u103 103)⟩,⟨(R u113 Z2613 113),(R Z6638 u44 44),(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨(R u65 Z441 65),(R (R Z4310 u63 63) u127 127),(R (R Z7741 u44 44) u98 98),(R u65 Z441 65)⟩,⟨(R u24 Z1205 24),(R (R Z5157 u102 102) u103 103),(R u24 Z1205 24),(R u24 Z1205 24)⟩,⟨Z2056,(R (R (R Z5749 u63 63) u120 120) u127 127),Z2056,Z2056⟩,⟨(R u60 Z2962 60),(R Z6856 u44 44),(R u60 Z2962 60),(R u60 Z2962 60)⟩⟩,⟨⟨Z557,(R (R Z4606 u102 102) u120 120),Z7838,Z557⟩,⟨Z1381,(R Z5299 u120 120),Z1381,Z1381⟩,⟨Z2241,Z6022,Z2241,Z2241⟩,⟨Z3384,(R Z7154 u44 44),Z3384,Z3384⟩⟩⟩,⟨⟨⟨Z139,Z3671,(R (R Z7435 u16 16) u80 80),Z139⟩,⟨Z926,(R Z4840 u102 102),Z926,Z926⟩,⟨(R u29 Z1502 29),(R Z5455 u102 102),(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u49 Z2502 49),Z6358,(R u49 Z2502 49),(R u49 Z2502 49)⟩⟩,⟨⟨Z303,Z3864,Z7582,Z303⟩,⟨(R Z1040 u88 88),(R (R Z5046 u63 63) u127 127),(R Z1040 u88 88),(R Z1040 u88 88)⟩,⟨(R u45 Z1873 45),(R (R Z5621 u102 102) u120 120),(R u45 Z1873 45),(R u45 Z1873 45)⟩,⟨(R (R (R Z2680 u100 100) u120 120) u124 124),Z6755,(R (R (R Z2680 u100 100) u120 120) u124 124),(R (R (R Z2680 u100 100) u120 120) u124 124)⟩⟩,⟨⟨Z486,(R (R Z4367 u63 63) u127 127),(R Z7764 u98 98),Z486⟩,⟨(R u24 Z1221 24),Z5193,(R u24 Z1221 24),(R u24 Z1221 24)⟩,⟨Z2136,(R Z5797 u102 102),Z2136,Z2136⟩,⟨(R Z3049 u124 124),(R (R Z6886 u16 16) u80 80),(R Z3049 u124 124),(R Z3049 u124 124)⟩⟩,⟨⟨(R (R Z590 u16 16) u44 44),(R (R Z4671 u63 63) u127 127),(R (R Z590 u16 16) u44 44),(R (R Z590 u16 16) u44 44)⟩,⟨Z1404,(R Z5331 u102 102),Z1404,Z1404⟩,⟨(R u45 Z2306 45),Z6090,(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨Z3437,Z7239,Z3437,Z3437⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3458,(R Z7248 u98 98),(R u1 Z4 1)⟩,⟨Z599,(R (R Z4708 u63 63) u127 127),Z599,Z599⟩,⟨Z1409,(R Z5336 u120 120),Z1409,Z1409⟩,⟨(R u109 Z2314 109),Z6114,(R u109 Z2314 109),(R u109 Z2314 109)⟩⟩,⟨⟨Z159,Z3680,(R (R Z7441 u16 16) u80 80),Z159⟩,⟨Z932,Z4854,Z932,Z932⟩,⟨Z1553,(R (R Z5464 u100 100) u102 102),Z1553,Z1553⟩,⟨(R u113 Z2509 113),Z6386,(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨Z314,Z3992,Z7599,Z314⟩,⟨(R u93 Z1076 93),Z5066,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1937,(R (R Z5642 u63 63) u127 127),Z1937,Z1937⟩,⟨(R u113 Z2719 113),Z6766,(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨Z495,(R Z4388 u102 102),Z7772,Z495⟩,⟨Z1254,Z5203,Z1254,Z1254⟩,⟨(R Z2158 u44 44),(R (R Z5807 u102 102) u120 120),(R Z2158 u44 44),(R Z2158 u44 44)⟩,⟨(R u60 Z3061 60),(R (R Z6937 u16 16) u80 80),(R u60 Z3061 60),(R u60 Z3061 60)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3506,(R (R Z7298 u16 16) u80 80),(R u65 Z30 65)⟩,⟨(R u109 (R u93 Z654 93) 109),Z4755,(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨Z1425,(R Z5364 u102 102),Z1425,Z1425⟩,⟨(R u45 Z2338 45),Z6190,(R u45 Z2338 45),(R u45 Z2338 45)⟩⟩,⟨⟨Z188,Z3721,(R (R Z7458 u16 16) u80 80),Z188⟩,⟨Z979,(R (R Z4893 u63 63) u127 127),Z979,Z979⟩,⟨Z1639,Z5510,Z1639,Z1639⟩,⟨(R u49 Z2528 49),Z6502,(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨(R Z350 u103 103),Z4134,(R Z7693 u98 98),(R Z350 u103 103)⟩,⟨Z1140,Z5096,Z1140,Z1140⟩,⟨Z1996,(R (R Z5683 u103 103) u120 120),Z1996,Z1996⟩,⟨(R Z2809 u63 63),Z6803,(R Z2809 u63 63),(R Z2809 u63 63)⟩⟩,⟨⟨Z512,(R (R Z4468 u63 63) u127 127),(R Z7798 u44 44),Z512⟩,⟨Z1329,(R Z5243 u120 120),Z1329,Z1329⟩,⟨Z2189,(R (R (R Z5859 u63 63) u120 120) u127 127),Z2189,Z2189⟩,⟨(R (R (R Z3315 u120 120) u124 124) u127 127),(R (R Z7053 u16 16) u80 80),(R (R (R Z3315 u120 120) u124 124) u127 127),(R (R (R Z3315 u120 120) u124 124) u127 127)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3589,Z7362,(R u65 Z63 65)⟩,⟨(R Z746 u16 16),(R Z4790 u102 102),(R Z746 u16 16),(R Z746 u16 16)⟩,⟨Z1451,(R (R Z5393 u103 103) u120 120),Z1451,Z1451⟩,⟨(R u109 Z2421 109),Z6270,(R u109 Z2421 109),(R u109 Z2421 109)⟩⟩,⟨⟨Z244,Z3764,(R (R Z7475 u16 16) u80 80),Z244⟩,⟨Z997,(R Z4957 u102 102),Z997,Z997⟩,⟨Z1735,(R (R (R Z5558 u63 63) u102 102) u127 127),Z1735,Z1735⟩,⟨(R u49 Z2586 49),Z6586,(R u49 Z2586 49),(R u49 Z2586 49)⟩⟩,⟨⟨Z386,Z4254,(R Z7722 u64 64),Z386⟩,⟨Z1193,Z5131,Z1193,Z1193⟩,⟨Z2042,(R Z5727 u103 103),Z2042,Z2042⟩,⟨Z2893,(R Z6843 u98 98),Z2893,Z2893⟩⟩,⟨⟨Z543,(R (R Z4556 u100 100) u102 102),(R Z7820 u44 44),Z543⟩,⟨(R Z1356 u94 94),(R Z5278 u102 102),(R Z1356 u94 94),(R Z1356 u94 94)⟩,⟨Z2224,Z5974,Z2224,Z2224⟩,⟨Z3355,(R Z7100 u44 44),Z3355,Z3355⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3639,(R (R (R Z7410 u16 16) u64 64) u80 80),(R u1 Z104 1)⟩,⟨(R u113 (R u65 Z876 65) 113),(R Z4818 u103 103),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u29 Z1476 29),(R Z5433 u100 100),(R u29 Z1476 29),(R u29 Z1476 29)⟩,⟨Z2482,(R (R Z6326 u16 16) u80 80),Z2482,Z2482⟩⟩,⟨⟨Z284,Z3828,Z7516,Z284⟩,⟨Z1023,Z5007,Z1023,Z1023⟩,⟨Z1822,Z5591,Z1822,Z1822⟩,⟨Z2626,Z6690,Z2626,Z2626⟩⟩,⟨⟨Z459,Z4326,(R Z7746 u98 98),Z459⟩,⟨(R u24 Z1210 24),(R (R (R Z5164 u63 63) u102 102) u127 127),(R u24 Z1210 24),(R u24 Z1210 24)⟩,⟨(R (R (R Z2081 u100 100) u103 103) u120 120),(R (R (R Z5764 u100 100) u103 103) u120 120),(R (R (R Z2081 u100 100) u103 103) u120 120),(R (R (R Z2081 u100 100) u103 103) u120 120)⟩,⟨(R u126 Z2991 126),Z6861,(R u126 Z2991 126),(R u126 Z2991 126)⟩⟩,⟨⟨Z562,(R Z4623 u103 103),(R Z7851 u64 64),Z562⟩,⟨Z1389,Z5316,Z1389,Z1389⟩,⟨(R (R Z2289 u100 100) u124 124),(R (R Z6042 u16 16) u80 80),(R (R Z2289 u100 100) u124 124),(R (R Z2289 u100 100) u124 124)⟩,⟨Z3395,(R (R Z7189 u16 16) u80 80),Z3395,Z3395⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3464,Z7257,(R u1 Z18 1)⟩,⟨Z606,(R (R (R Z4720 u63 63) u120 120) u127 127),Z606,Z606⟩,⟨Z1413,(R Z5342 u100 100),Z1413,Z1413⟩,⟨(R u109 Z2319 109),Z6134,(R u109 Z2319 109),(R u109 Z2319 109)⟩⟩,⟨⟨Z163,Z3689,(R (R (R Z7445 u16 16) u80 80) u98 98),Z163⟩,⟨Z941,(R (R Z4860 u100 100) u103 103),Z941,Z941⟩,⟨(R u29 Z1564 29),(R Z5475 u102 102),(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u113 Z2513 113),(R Z6410 u98 98),(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨Z321,(R Z4036 u120 120),Z7607,Z321⟩,⟨Z1091,Z5075,Z1091,Z1091⟩,⟨Z1945,(R Z5654 u102 102),Z1945,Z1945⟩,⟨Z2737,(R (R Z6780 u16 16) u80 80),Z2737,Z2737⟩⟩,⟨⟨Z499,(R Z4406 u120 120),(R Z7776 u44 44),Z499⟩,⟨(R u93 Z1286 93),(R Z5213 u102 102),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z2165,(R (R (R Z5822 u63 63) u103 103) u127 127),Z2165,Z2165⟩,⟨(R (R u60 (R Z3077 u44 44) 60) u64 64),(R (R Z6941 u16 16) u80 80),(R (R u60 (R Z3077 u44 44) 60) u64 64),(R (R u60 (R Z3077 u44 44) 60) u64 64)⟩⟩⟩,⟨⟨⟨Z35,Z3550,(R (R Z7302 u16 16) u80 80),Z35⟩,⟨Z671,(R Z4764 u120 120),Z671,Z671⟩,⟨(R u60 Z1429 60),(R (R Z5372 u63 63) u127 127),(R u60 Z1429 60),(R u60 Z1429 60)⟩,⟨(R u126 (R u109 Z2361 109) 126),(R Z6206 u44 44),(R u126 (R u109 Z2361 109) 126),(R u126 (R u109 Z2361 109) 126)⟩⟩,⟨⟨(R Z192 u100 100),Z3735,(R (R Z7462 u16 16) u80 80),(R Z192 u100 100)⟩,⟨Z984,Z4906,Z984,Z984⟩,⟨(R (R (R Z1656 u80 80) u88 88) u94 94),Z5526,(R (R (R Z1656 u80 80) u88 88) u94 94),(R (R (R Z1656 u80 80) u88 88) u94 94)⟩,⟨(R u49 Z2532 49),(R Z6538 u98 98),(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨Z354,(R Z4158 u103 103),Z7703,Z354⟩,⟨(R Z1146 u94 94),(R Z5106 u102 102),(R Z1146 u94 94),(R Z1146 u94 94)⟩,⟨Z2030,Z5693,Z2030,Z2030⟩,⟨(R (R Z2836 u103 103) u120 120),Z6815,(R (R Z2836 u103 103) u120 120),(R (R Z2836 u103 103) u120 120)⟩⟩,⟨⟨Z519,(R (R Z4510 u63 63) u127 127),(R (R Z7802 u44 44) u64 64),Z519⟩,⟨Z1335,(R Z5254 u120 120),Z1335,Z1335⟩,⟨Z2207,Z5883,Z2207,Z2207⟩,⟨Z3320,(R (R Z7071 u16 16) u80 80),Z3320,Z3320⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3595,(R Z7376 u64 64),(R u65 Z69 65)⟩,⟨Z767,(R (R Z4798 u63 63) u127 127),Z767,Z767⟩,⟨(R Z1461 u124 124),(R Z5404 u120 120),(R Z1461 u124 124),(R Z1461 u124 124)⟩,⟨(R (R Z2457 u16 16) u44 44),(R (R Z6298 u16 16) u80 80),(R (R Z2457 u16 16) u44 44),(R (R Z2457 u16 16) u44 44)⟩⟩,⟨⟨Z256,Z3794,(R (R Z7481 u16 16) u80 80),Z256⟩,⟨(R u24 Z1001 24),Z4968,(R u24 Z1001 24),(R u24 Z1001 24)⟩,⟨Z1770,(R (R (R Z5565 u63 63) u103 103) u127 127),Z1770,Z1770⟩,⟨(R u49 Z2590 49),Z6606,(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨(R (R Z403 u80 80) u88 88),Z4265,(R (R Z7734 u44 44) u98 98),(R (R Z403 u80 80) u88 88)⟩,⟨(R Z1197 u88 88),(R Z5139 u102 102),(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨Z2046,Z5733,Z2046,Z2046⟩,⟨(R u113 Z2933 113),Z6848,(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨Z547,(R Z4564 u100 100),(R Z7828 u44 44),Z547⟩,⟨Z1368,(R Z5286 u103 103),Z1368,Z1368⟩,⟨Z2232,Z5994,Z2232,Z2232⟩,⟨Z3366,(R (R Z7136 u64 64) u98 98),Z3366,Z3366⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3645,(R (R Z7415 u16 16) u80 80),(R u65 Z118 65)⟩,⟨Z906,(R (R Z4825 u63 63) u127 127),Z906,Z906⟩,⟨(R u93 Z1490 93),(R Z5439 u120 120),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R Z2486 u80 80),(R (R Z6335 u16 16) u80 80),(R Z2486 u80 80),(R Z2486 u80 80)⟩⟩,⟨⟨Z294,Z3856,(R Z7526 u98 98),Z294⟩,⟨Z1030,(R (R (R Z5020 u63 63) u100 100) u127 127),Z1030,Z1030⟩,⟨Z1830,(R Z5598 u100 100),Z1830,Z1830⟩,⟨(R u60 Z2648 60),(R (R Z6716 u16 16) u80 80),(R u60 Z2648 60),(R u60 Z2648 60)⟩⟩,⟨⟨Z471,(R Z4334 u102 102),(R (R Z7750 u44 44) u98 98),Z471⟩,⟨(R u24 Z1214 24),(R Z5174 u120 120),(R u24 Z1214 24),(R u24 Z1214 24)⟩,⟨(R u109 Z2110 109),(R (R Z5779 u100 100) u120 120),(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨(R u60 Z3009 60),(R Z6865 u44 44),(R u60 Z3009 60),(R u60 Z3009 60)⟩⟩,⟨⟨Z567,(R (R (R Z4646 u63 63) u103 103) u127 127),Z567,Z567⟩,⟨Z1393,Z5320,Z1393,Z1393⟩,⟨(R (R Z2294 u100 100) u124 124),(R Z6062 u98 98),(R (R Z2294 u100 100) u124 124),(R (R Z2294 u100 100) u124 124)⟩,⟨Z3424,(R (R Z7194 u16 16) u80 80),Z3424,Z3424⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3491,(R Z7271 u64 64),(R u65 Z22 65)⟩,⟨(R Z613 u80 80),Z4738,(R Z613 u80 80),(R Z613 u80 80)⟩,⟨(R u60 Z1417 60),(R Z5348 u120 120),(R u60 Z1417 60),(R u60 Z1417 60)⟩,⟨(R u109 Z2326 109),Z6154,(R u109 Z2326 109),(R u109 Z2326 109)⟩⟩,⟨⟨Z167,Z3708,(R (R (R Z7449 u16 16) u80 80) u98 98),Z167⟩,⟨Z960,(R Z4869 u102 102),Z960,Z960⟩,⟨(R u93 Z1581 93),(R (R (R Z5487 u63 63) u103 103) u127 127),(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u113 Z2517 113),Z6426,(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨Z331,Z4066,(R Z7614 u44 44),Z331⟩,⟨(R u24 Z1106 24),Z5081,(R u24 Z1106 24),(R u24 Z1106 24)⟩,⟨Z1950,(R (R Z5662 u63 63) u127 127),Z1950,Z1950⟩,⟨Z2757,(R (R Z6785 u16 16) u80 80),Z2757,Z2757⟩⟩,⟨⟨Z503,(R (R Z4420 u63 63) u127 127),(R (R Z7781 u44 44) u64 64),Z503⟩,⟨(R u93 Z1299 93),Z5224,(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨Z2175,(R (R (R Z5831 u63 63) u103 103) u127 127),Z2175,Z2175⟩,⟨(R u126 Z3195 126),(R Z6949 u98 98),(R u126 Z3195 126),(R u126 Z3195 126)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3566,Z7321,(R u1 Z39 1)⟩,⟨Z696,(R Z4774 u100 100),Z696,Z696⟩,⟨(R u60 Z1433 60),(R Z5376 u100 100),(R u60 Z1433 60),(R u60 Z1433 60)⟩,⟨(R u45 Z2383 45),(R (R Z6235 u16 16) u80 80),(R u45 Z2383 45),(R u45 Z2383 45)⟩⟩,⟨⟨(R u1 Z201 1),Z3741,(R (R (R Z7467 u16 16) u64 64) u80 80),(R u1 Z201 1)⟩,⟨Z989,Z4924,Z989,Z989⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5535,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2553 113),(R Z6554 u98 98),(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨(R u24 Z363 24),(R (R Z4188 u63 63) u127 127),Z7707,(R u24 Z363 24)⟩,⟨(R u24 Z1155 24),(R Z5111 u120 120),(R u24 Z1155 24),(R u24 Z1155 24)⟩,⟨Z2034,(R (R Z5713 u100 100) u120 120),Z2034,Z2034⟩,⟨(R u24 Z2844 24),Z6831,(R u24 Z2844 24),(R u24 Z2844 24)⟩⟩,⟨⟨Z528,(R Z4520 u102 102),Z7806,Z528⟩,⟨Z1342,Z5261,Z1342,Z1342⟩,⟨(R Z2212 u44 44),Z5923,(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨Z3328,(R (R (R Z7075 u16 16) u44 44) u80 80),Z3328,Z3328⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3616,(R (R Z7398 u16 16) u80 80),(R u1 Z90 1)⟩,⟨(R Z774 u80 80),(R Z4803 u100 100),(R Z774 u80 80),(R Z774 u80 80)⟩,⟨(R Z1465 u124 124),(R (R (R Z5414 u63 63) u120 120) u127 127),(R Z1465 u124 124),(R Z1465 u124 124)⟩,⟨(R (R (R Z2461 u16 16) u44 44) u64 64),(R (R (R Z6310 u16 16) u80 80) u98 98),(R (R (R Z2461 u16 16) u44 44) u64 64),(R (R (R Z2461 u16 16) u44 44) u64 64)⟩⟩,⟨⟨Z264,Z3811,(R (R Z7486 u16 16) u80 80),Z264⟩,⟨Z1005,Z4980,Z1005,Z1005⟩,⟨Z1811,(R Z5573 u120 120),Z1811,Z1811⟩,⟨(R u113 Z2604 113),Z6622,(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨(R u1 Z408 1),(R Z4276 u100 100),(R Z7738 u98 98),(R u1 Z408 1)⟩,⟨(R u24 Z1202 24),(R (R Z5147 u63 63) u127 127),(R u24 Z1202 24),(R u24 Z1202 24)⟩,⟨Z2050,(R (R Z5742 u63 63) u127 127),Z2050,Z2050⟩,⟨Z2946,Z6853,Z2946,Z2946⟩⟩,⟨⟨Z554,(R (R Z4592 u102 102) u103 103),(R (R Z7832 u44 44) u64 64),Z554⟩,⟨Z1375,Z5293,Z1375,Z1375⟩,⟨Z2238,Z6010,Z2238,Z2238⟩,⟨Z3375,Z7148,Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3653,(R (R Z7421 u16 16) u80 80),(R u65 Z128 65)⟩,⟨Z921,(R (R Z4837 u63 63) u127 127),Z921,Z921⟩,⟨(R u93 Z1496 93),(R Z5446 u103 103),(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u49 Z2494 49),(R (R (R Z6346 u16 16) u64 64) u80 80),(R u49 Z2494 49),(R u49 Z2494 49)⟩⟩,⟨⟨(R Z298 u102 102),Z3860,Z7579,(R Z298 u102 102)⟩,⟨(R Z1037 u88 88),(R (R (R Z5035 u63 63) u103 103) u127 127),(R Z1037 u88 88),(R Z1037 u88 88)⟩,⟨(R Z1839 u44 44),(R (R Z5613 u100 100) u120 120),(R Z1839 u44 44),(R Z1839 u44 44)⟩,⟨(R (R Z2677 u100 100) u120 120),Z6742,(R (R Z2677 u100 100) u120 120),(R (R Z2677 u100 100) u120 120)⟩⟩,⟨⟨Z476,(R Z4356 u120 120),(R Z7756 u98 98),Z476⟩,⟨(R u24 Z1218 24),(R Z5183 u120 120),(R u24 Z1218 24),(R u24 Z1218 24)⟩,⟨(R u109 Z2122 109),(R (R Z5791 u102 102) u103 103),(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨(R (R Z3046 u124 124) u127 127),(R Z6873 u64 64),(R (R Z3046 u124 124) u127 127),(R (R Z3046 u124 124) u127 127)⟩⟩,⟨⟨(R Z586 u16 16),Z4655,(R Z586 u16 16),(R Z586 u16 16)⟩,⟨Z1400,(R (R Z5326 u63 63) u127 127),Z1400,Z1400⟩,⟨(R u45 Z2302 45),Z6078,(R u45 Z2302 45),(R u45 Z2302 45)⟩,⟨Z3432,(R (R (R Z7201 u16 16) u64 64) u80 80),Z3432,Z3432⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3500,(R (R Z7293 u16 16) u80 80),(R u65 Z26 65)⟩,⟨Z618,Z4744,Z618,Z618⟩,⟨Z1421,(R Z5355 u103 103),Z1421,Z1421⟩,⟨(R u45 Z2331 45),Z6170,(R u45 Z2331 45),(R u45 Z2331 45)⟩⟩,⟨⟨Z178,Z3715,(R (R (R Z7454 u16 16) u44 44) u80 80),Z178⟩,⟨Z969,(R Z4878 u103 103),Z969,Z969⟩,⟨(R u93 Z1593 93),(R (R Z5498 u63 63) u127 127),(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨Z2522,Z6442,Z2522,Z2522⟩⟩,⟨⟨Z343,(R (R Z4119 u63 63) u127 127),(R Z7688 u98 98),Z343⟩,⟨Z1114,Z5089,Z1114,Z1114⟩,⟨Z1989,(R Z5675 u102 102),Z1989,Z1989⟩,⟨Z2787,(R (R Z6789 u16 16) u80 80),Z2787,Z2787⟩⟩,⟨⟨Z508,Z4447,(R Z7786 u64 64),Z508⟩,⟨Z1322,(R Z5231 u120 120),Z1322,Z1322⟩,⟨Z2185,(R (R Z5846 u63 63) u127 127),Z2185,Z2185⟩,⟨(R u126 (R (R Z3207 u94 94) u125 125) 126),(R Z6997 u98 98),(R u126 (R (R Z3207 u94 94) u125 125) 126),(R u126 (R (R Z3207 u94 94) u125 125) 126)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3574,(R Z7352 u64 64),(R u1 Z43 1)⟩,⟨(R (R Z721 u80 80) u94 94),Z4784,(R (R Z721 u80 80) u94 94),(R (R Z721 u80 80) u94 94)⟩,⟨Z1444,(R Z5385 u102 102),Z1444,Z1444⟩,⟨(R u45 Z2395 45),Z6251,(R u45 Z2395 45),(R u45 Z2395 45)⟩⟩,⟨⟨(R u65 Z227 65),Z3760,(R (R (R Z7471 u16 16) u44 44) u80 80),(R u65 Z227 65)⟩,⟨Z993,Z4941,Z993,Z993⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R Z5543 u100 100) u103 103),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u49 Z2576 49),Z6570,(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨(R u24 Z372 24),(R Z4224 u103 103),(R Z7713 u44 44),(R u24 Z372 24)⟩,⟨Z1186,Z5121,Z1186,Z1186⟩,⟨Z2038,(R Z5720 u102 102),Z2038,Z2038⟩,⟨(R u24 Z2853 24),(R Z6839 u98 98),(R u24 Z2853 24),(R u24 Z2853 24)⟩⟩,⟨⟨Z536,(R (R Z4550 u63 63) u127 127),Z7813,Z536⟩,⟨Z1349,(R (R Z5267 u63 63) u127 127),Z1349,Z1349⟩,⟨Z2219,Z5958,Z2219,Z2219⟩,⟨Z3341,(R (R (R Z7081 u16 16) u64 64) u80 80),Z3341,Z3341⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3632,(R (R (R Z7404 u16 16) u44 44) u80 80),(R u1 Z100 1)⟩,⟨(R u49 (R u1 Z850 1) 49),(R (R Z4812 u63 63) u127 127),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u29 Z1472 29),Z5424,(R u29 Z1472 29),(R u29 Z1472 29)⟩,⟨Z2472,(R (R Z6318 u16 16) u80 80),Z2472,Z2472⟩⟩,⟨⟨Z273,Z3818,Z7495,Z273⟩,⟨Z1009,Z4997,Z1009,Z1009⟩,⟨(R Z1815 u100 100),(R (R (R Z5583 u63 63) u120 120) u127 127),(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨(R u113 Z2614 113),Z6654,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨(R u65 Z446 65),(R (R Z4312 u63 63) u127 127),(R Z7742 u98 98),(R u65 Z446 65)⟩,⟨(R u24 Z1206 24),(R Z5158 u102 102),(R u24 Z1206 24),(R u24 Z1206 24)⟩,⟨(R (R (R (R Z2077 u100 100) u102 102) u103 103) u120 120),(R (R (R Z5753 u100 100) u102 102) u103 103),(R (R (R (R Z2077 u100 100) u102 102) u103 103) u120 120),(R (R (R (R Z2077 u100 100) u102 102) u103 103) u120 120)⟩,⟨(R u126 Z2978 126),Z6857,(R u126 Z2978 126),(R u126 Z2978 126)⟩⟩,⟨⟨Z558,(R (R Z4608 u102 102) u120 120),(R Z7839 u64 64),Z558⟩,⟨Z1383,(R (R Z5302 u63 63) u127 127),Z1383,Z1383⟩,⟨Z2269,(R Z6026 u64 64),Z2269,Z2269⟩,⟨Z3385,(R Z7162 u64 64),Z3385,Z3385⟩⟩⟩,⟨⟨⟨Z141,Z3672,(R (R Z7436 u16 16) u80 80),Z141⟩,⟨Z927,(R (R Z4848 u63 63) u127 127),Z927,Z927⟩,⟨(R u29 Z1503 29),Z5458,(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u49 Z2505 49),(R Z6362 u98 98),(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨Z304,Z3866,(R Z7589 u98 98),Z304⟩,⟨(R Z1041 u88 88),(R (R Z5050 u63 63) u127 127),(R Z1041 u88 88),(R Z1041 u88 88)⟩,⟨(R u45 Z1886 45),(R (R (R Z5624 u63 63) u102 102) u127 127),(R u45 Z1886 45),(R u45 Z1886 45)⟩,⟨(R u49 Z2682 49),Z6756,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z488,Z4374,(R (R Z7765 u64 64) u98 98),Z488⟩,⟨(R u24 Z1222 24),Z5194,(R u24 Z1222 24),(R u24 Z1222 24)⟩,⟨Z2144,(R (R (R Z5801 u63 63) u102 102) u127 127),Z2144,Z2144⟩,⟨(R (R Z3050 u124 124) u127 127),(R (R Z6917 u16 16) u80 80),(R (R Z3050 u124 124) u127 127),(R (R Z3050 u124 124) u127 127)⟩⟩,⟨⟨(R (R Z591 u16 16) u44 44),(R (R Z4672 u63 63) u127 127),(R (R Z591 u16 16) u44 44),(R (R Z591 u16 16) u44 44)⟩,⟨Z1405,(R Z5332 u103 103),Z1405,Z1405⟩,⟨(R u45 Z2307 45),Z6094,(R u45 Z2307 45),(R u45 Z2307 45)⟩,⟨Z3451,Z7240,Z3451,Z3451⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3460,(R Z7249 u98 98),(R u1 Z8 1)⟩,⟨Z600,(R (R (R Z4717 u63 63) u120 120) u127 127),Z600,Z600⟩,⟨Z1410,(R (R Z5339 u63 63) u127 127),Z1410,Z1410⟩,⟨(R u109 Z2315 109),Z6118,(R u109 Z2315 109),(R u109 Z2315 109)⟩⟩,⟨⟨Z160,Z3682,(R (R Z7442 u16 16) u80 80),Z160⟩,⟨Z933,(R Z4855 u120 120),Z933,Z933⟩,⟨(R u29 Z1554 29),(R (R (R Z5472 u63 63) u100 100) u127 127),(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u113 Z2510 113),Z6390,(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨Z315,(R Z4013 u102 102),Z7603,Z315⟩,⟨(R u93 Z1077 93),Z5068,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1940,(R (R Z5646 u63 63) u127 127),Z1940,Z1940⟩,⟨(R u113 Z2726 113),Z6770,(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨Z496,(R Z4390 u103 103),Z7773,Z496⟩,⟨(R u29 Z1255 29),(R Z5204 u120 120),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R Z2159 u44 44),(R (R (R Z5810 u63 63) u102 102) u127 127),(R Z2159 u44 44),(R Z2159 u44 44)⟩,⟨(R u60 Z3067 60),(R (R Z6938 u16 16) u80 80),(R u60 Z3067 60),(R u60 Z3067 60)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3545,(R (R Z7299 u16 16) u80 80),(R u65 Z31 65)⟩,⟨(R u109 (R u93 Z660 93) 109),(R Z4758 u100 100),(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u60 Z1426 60),Z5366,(R u60 Z1426 60),(R u60 Z1426 60)⟩,⟨(R u109 Z2356 109),(R Z6194 u98 98),(R u109 Z2356 109),(R u109 Z2356 109)⟩⟩,⟨⟨(R Z189 u100 100),Z3722,(R (R Z7459 u16 16) u80 80),(R Z189 u100 100)⟩,⟨Z980,(R Z4894 u120 120),Z980,Z980⟩,⟨(R (R (R Z1653 u80 80) u88 88) u94 94),(R Z5517 u120 120),(R (R (R Z1653 u80 80) u88 88) u94 94),(R (R (R Z1653 u80 80) u88 88) u94 94)⟩,⟨(R u49 Z2529 49),Z6510,(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨(R Z351 u103 103),Z4136,(R (R Z7696 u64 64) u98 98),(R Z351 u103 103)⟩,⟨(R (R Z1142 u88 88) u94 94),(R (R Z5101 u63 63) u127 127),(R (R Z1142 u88 88) u94 94),(R (R Z1142 u88 88) u94 94)⟩,⟨Z1998,(R (R (R Z5686 u63 63) u103 103) u127 127),Z1998,Z1998⟩,⟨Z2810,(R Z6805 u64 64),Z2810,Z2810⟩⟩,⟨⟨Z513,Z4469,(R Z7799 u44 44),Z513⟩,⟨Z1330,(R (R Z5246 u63 63) u127 127),Z1330,Z1330⟩,⟨Z2203,(R (R (R Z5865 u63 63) u120 120) u127 127),Z2203,Z2203⟩,⟨Z3317,(R Z7061 u44 44),Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3591,Z7364,(R u65 Z64 65)⟩,⟨(R Z747 u16 16),(R Z4791 u103 103),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨Z1453,(R (R (R Z5396 u63 63) u103 103) u127 127),Z1453,Z1453⟩,⟨(R (R Z2433 u103 103) u127 127),Z6278,(R (R Z2433 u103 103) u127 127),(R (R Z2433 u103 103) u127 127)⟩⟩,⟨⟨Z247,Z3765,(R (R Z7477 u16 16) u80 80),Z247⟩,⟨Z998,(R Z4958 u103 103),Z998,Z998⟩,⟨Z1736,(R Z5560 u103 103),Z1736,Z1736⟩,⟨(R u49 Z2587 49),Z6590,(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨Z392,Z4256,Z7723,Z392⟩,⟨Z1194,Z5132,Z1194,Z1194⟩,⟨Z2043,(R (R Z5728 u103 103) u120 120),Z2043,Z2043⟩,⟨(R u113 Z2921 113),(R Z6845 u98 98),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z544,(R (R Z4558 u100 100) u103 103),(R Z7821 u44 44),Z544⟩,⟨(R Z1358 u94 94),(R (R Z5281 u102 102) u120 120),(R Z1358 u94 94),(R Z1358 u94 94)⟩,⟨Z2225,Z5978,Z2225,Z2225⟩,⟨Z3357,Z7101,Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3641,(R (R Z7412 u16 16) u80 80),(R u65 Z115 65)⟩,⟨Z883,Z4819,Z883,Z883⟩,⟨(R u29 Z1479 29),(R Z5434 u102 102),(R u29 Z1479 29),(R u29 Z1479 29)⟩,⟨(R Z2483 u80 80),(R (R Z6327 u16 16) u80 80),(R Z2483 u80 80),(R Z2483 u80 80)⟩⟩,⟨⟨Z285,Z3829,Z7517,Z285⟩,⟨Z1024,(R (R Z5011 u63 63) u127 127),Z1024,Z1024⟩,⟨Z1824,Z5592,Z1824,Z1824⟩,⟨Z2628,Z6694,Z2628,Z2628⟩⟩,⟨⟨Z462,(R Z4330 u100 100),(R (R Z7747 u64 64) u98 98),Z462⟩,⟨(R u24 Z1211 24),(R (R Z5168 u103 103) u120 120),(R u24 Z1211 24),(R u24 Z1211 24)⟩,⟨(R (R (R Z2082 u100 100) u102 102) u120 120),(R (R (R (R Z5767 u63 63) u100 100) u103 103) u127 127),(R (R (R Z2082 u100 100) u102 102) u120 120),(R (R (R Z2082 u100 100) u102 102) u120 120)⟩,⟨(R Z2996 u124 124),(R Z6862 u64 64),(R Z2996 u124 124),(R Z2996 u124 124)⟩⟩,⟨⟨Z563,(R Z4627 u103 103),Z563,Z563⟩,⟨Z1390,(R Z5317 u100 100),Z1390,Z1390⟩,⟨(R Z2291 u124 124),Z6046,(R Z2291 u124 124),(R Z2291 u124 124)⟩,⟨Z3412,(R (R Z7191 u16 16) u80 80),Z3412,Z3412⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3467,(R Z7258 u44 44),(R u65 Z19 65)⟩,⟨Z607,Z4733,Z607,Z607⟩,⟨Z1414,(R Z5343 u102 102),Z1414,Z1414⟩,⟨(R u109 Z2321 109),Z6138,(R u109 Z2321 109),(R u109 Z2321 109)⟩⟩,⟨⟨Z164,Z3690,(R (R (R (R Z7446 u16 16) u44 44) u80 80) u98 98),Z164⟩,⟨Z957,(R (R Z4864 u100 100) u120 120),Z957,Z957⟩,⟨(R u29 Z1565 29),(R (R Z5477 u102 102) u120 120),(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u113 Z2514 113),Z6414,(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨Z323,(R (R Z4046 u63 63) u127 127),Z7608,Z323⟩,⟨Z1095,Z5077,Z1095,Z1095⟩,⟨Z1946,Z5656,Z1946,Z1946⟩,⟨Z2746,(R (R Z6782 u16 16) u80 80),Z2746,Z2746⟩⟩,⟨⟨Z500,(R Z4407 u120 120),(R Z7777 u44 44),Z500⟩,⟨(R u93 Z1287 93),(R Z5214 u103 103),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z2166,(R (R Z5824 u103 103) u120 120),Z2166,Z2166⟩,⟨(R (R u60 (R Z3078 u44 44) 60) u64 64),(R (R Z6944 u16 16) u80 80),(R (R u60 (R Z3078 u44 44) 60) u64 64),(R (R u60 (R Z3078 u44 44) 60) u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3551,(R (R Z7305 u16 16) u80 80),(R u1 Z36 1)⟩,⟨(R Z693 u16 16),(R (R Z4767 u63 63) u127 127),(R Z693 u16 16),(R Z693 u16 16)⟩,⟨Z1430,(R (R Z5373 u100 100) u102 102),Z1430,Z1430⟩,⟨(R u109 Z2362 109),Z6210,(R u109 Z2362 109),(R u109 Z2362 109)⟩⟩,⟨⟨(R Z193 u100 100),Z3737,(R (R Z7463 u16 16) u80 80),(R Z193 u100 100)⟩,⟨Z985,(R Z4912 u102 102),Z985,Z985⟩,⟨(R (R (R Z1658 u80 80) u88 88) u94 94),Z5527,(R (R (R Z1658 u80 80) u88 88) u94 94),(R (R (R Z1658 u80 80) u88 88) u94 94)⟩,⟨(R u113 Z2549 113),(R (R Z6542 u44 44) u98 98),(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨(R u24 Z356 24),(R Z4174 u120 120),(R Z7704 u64 64),(R u24 Z356 24)⟩,⟨(R (R Z1147 u88 88) u94 94),Z5108,(R (R Z1147 u88 88) u94 94),(R (R Z1147 u88 88) u94 94)⟩,⟨Z2031,(R (R Z5697 u63 63) u127 127),Z2031,Z2031⟩,⟨(R (R (R Z2837 u103 103) u120 120) u127 127),(R Z6817 u64 64),(R (R (R Z2837 u103 103) u120 120) u127 127),(R (R (R Z2837 u103 103) u120 120) u127 127)⟩⟩,⟨⟨Z522,(R (R Z4511 u63 63) u127 127),Z7803,Z522⟩,⟨Z1336,(R (R Z5257 u63 63) u127 127),Z1336,Z1336⟩,⟨Z2209,Z5899,Z2209,Z2209⟩,⟨Z3321,(R (R (R Z7072 u16 16) u80 80) u98 98),Z3321,Z3321⟩⟩⟩,⟨⟨⟨(R Z87 u98 98),Z3613,(R (R Z7382 u44 44) u64 64),(R Z87 u98 98)⟩,⟨(R Z771 u80 80),Z4799,(R Z771 u80 80),(R Z771 u80 80)⟩,⟨(R Z1462 u124 124),(R (R Z5407 u63 63) u127 127),(R Z1462 u124 124),(R Z1462 u124 124)⟩,⟨(R (R (R Z2458 u16 16) u44 44) u64 64),(R (R Z6299 u16 16) u80 80),(R (R (R Z2458 u16 16) u44 44) u64 64),(R (R (R Z2458 u16 16) u44 44) u64 64)⟩⟩,⟨⟨Z261,Z3799,(R (R (R Z7482 u16 16) u64 64) u80 80),Z261⟩,⟨(R u24 Z1002 24),(R Z4975 u120 120),(R u24 Z1002 24),(R u24 Z1002 24)⟩,⟨Z1774,Z5567,Z1774,Z1774⟩,⟨(R u49 Z2591 49),Z6610,(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨(R (R Z404 u80 80) u88 88),Z4266,(R Z7735 u98 98),(R (R Z404 u80 80) u88 88)⟩,⟨(R Z1198 u88 88),Z5142,(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨Z2047,(R Z5734 u120 120),Z2047,Z2047⟩,⟨(R u113 Z2934 113),(R Z6849 u44 44),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨Z548,(R (R Z4576 u100 100) u120 120),(R (R Z7829 u44 44) u64 64),Z548⟩,⟨Z1369,(R Z5287 u103 103),Z1369,Z1369⟩,⟨Z2235,Z5998,Z2235,Z2235⟩,⟨Z3370,Z7137,Z3370,Z3370⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3649,(R (R (R Z7416 u16 16) u44 44) u80 80),(R u65 Z125 65)⟩,⟨Z907,Z4827,Z907,Z907⟩,⟨(R u93 Z1491 93),(R (R Z5442 u63 63) u127 127),(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R Z2487 u80 80),(R (R Z6341 u16 16) u80 80),(R Z2487 u80 80),(R Z2487 u80 80)⟩⟩,⟨⟨(R Z295 u102 102),Z3857,(R Z7527 u98 98),(R Z295 u102 102)⟩,⟨Z1031,(R Z5024 u102 102),Z1031,Z1031⟩,⟨Z1831,(R Z5599 u102 102),Z1831,Z1831⟩,⟨Z2651,(R (R Z6733 u16 16) u80 80),Z2651,Z2651⟩⟩,⟨⟨Z472,(R Z4336 u102 102),(R (R Z7751 u44 44) u98 98),Z472⟩,⟨(R u24 Z1215 24),(R (R Z5177 u63 63) u127 127),(R u24 Z1215 24),(R u24 Z1215 24)⟩,⟨(R u109 Z2115 109),(R (R (R Z5782 u63 63) u100 100) u127 127),(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨(R Z3025 u63 63),(R (R Z6868 u44 44) u64 64),(R Z3025 u63 63),(R Z3025 u63 63)⟩⟩,⟨⟨Z568,(R (R (R Z4647 u63 63) u103 103) u127 127),Z568,Z568⟩,⟨Z1394,Z5321,Z1394,Z1394⟩,⟨(R u45 Z2297 45),Z6066,(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨Z3427,(R (R (R Z7195 u16 16) u44 44) u80 80),Z3427,Z3427⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3495,(R Z7272 u44 44),(R u65 Z23 65)⟩,⟨(R Z614 u80 80),Z4739,(R Z614 u80 80),(R Z614 u80 80)⟩,⟨Z1418,(R (R Z5351 u63 63) u127 127),Z1418,Z1418⟩,⟨(R (R u109 Z2328 109) u125 125),Z6155,(R (R u109 Z2328 109) u125 125),(R (R u109 Z2328 109) u125 125)⟩⟩,⟨⟨Z172,Z3710,(R (R (R Z7451 u16 16) u80 80) u98 98),Z172⟩,⟨Z962,(R Z4871 u102 102),Z962,Z962⟩,⟨(R u93 Z1582 93),(R Z5490 u120 120),(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u113 Z2518 113),Z6430,(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨Z332,(R Z4084 u100 100),(R Z7616 u44 44),Z332⟩,⟨(R u24 Z1107 24),Z5083,(R u24 Z1107 24),(R u24 Z1107 24)⟩,⟨Z1983,(R (R (R Z5671 u63 63) u100 100) u127 127),Z1983,Z1983⟩,⟨(R u126 Z2769 126),(R (R (R Z6786 u16 16) u44 44) u80 80),(R u126 Z2769 126),(R u126 Z2769 126)⟩⟩,⟨⟨Z504,Z4421,Z7782,Z504⟩,⟨Z1304,Z5228,Z1304,Z1304⟩,⟨Z2178,(R (R (R (R Z5834 u63 63) u103 103) u120 120) u127 127),Z2178,Z2178⟩,⟨(R u126 Z3198 126),Z6987,(R u126 Z3198 126),(R u126 Z3198 126)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3569,Z7323,(R u1 Z40 1)⟩,⟨(R (R Z718 u80 80) u94 94),(R Z4775 u102 102),(R (R Z718 u80 80) u94 94),(R (R Z718 u80 80) u94 94)⟩,⟨Z1440,(R Z5377 u100 100),Z1440,Z1440⟩,⟨(R u45 Z2384 45),Z6238,(R u45 Z2384 45),(R u45 Z2384 45)⟩⟩,⟨⟨Z218,Z3756,(R (R (R Z7468 u16 16) u44 44) u80 80),Z218⟩,⟨(R u24 Z990 24),(R (R Z4936 u63 63) u127 127),(R u24 Z990 24),(R u24 Z990 24)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5537,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2555 113),(R Z6558 u98 98),(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨(R u24 Z365 24),Z4196,Z7708,(R u24 Z365 24)⟩,⟨(R u24 Z1158 24),(R (R Z5114 u63 63) u127 127),(R u24 Z1158 24),(R u24 Z1158 24)⟩,⟨Z2035,(R (R (R Z5716 u63 63) u100 100) u127 127),Z2035,Z2035⟩,⟨Z2846,(R Z6832 u44 44),Z2846,Z2846⟩⟩,⟨⟨Z529,Z4529,(R Z7807 u64 64),Z529⟩,⟨Z1343,Z5262,Z1343,Z1343⟩,⟨(R Z2213 u44 44),Z5939,(R Z2213 u44 44),(R Z2213 u44 44)⟩,⟨Z3333,(R (R Z7076 u16 16) u80 80),Z3333,Z3333⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3618,(R (R Z7400 u16 16) u80 80),(R u1 Z91 1)⟩,⟨Z776,(R Z4804 u102 102),Z776,Z776⟩,⟨(R u29 Z1468 29),Z5420,(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨Z2466,(R (R (R Z6311 u16 16) u80 80) u98 98),Z2466,Z2466⟩⟩,⟨⟨Z267,Z3813,(R (R (R Z7487 u16 16) u64 64) u80 80),Z267⟩,⟨(R u24 Z1006 24),(R (R Z4990 u63 63) u127 127),(R u24 Z1006 24),(R u24 Z1006 24)⟩,⟨(R (R Z1812 u100 100) u103 103),(R (R Z5576 u63 63) u127 127),(R (R Z1812 u100 100) u103 103),(R (R Z1812 u100 100) u103 103)⟩,⟨(R u113 Z2605 113),(R Z6626 u64 64),(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨(R u65 Z434 65),(R Z4280 u102 102),(R Z7739 u98 98),(R u65 Z434 65)⟩,⟨(R u24 Z1203 24),(R (R Z5148 u100 100) u102 102),(R u24 Z1203 24),(R u24 Z1203 24)⟩,⟨Z2053,(R Z5743 u120 120),Z2053,Z2053⟩,⟨(R u60 Z2950 60),Z6854,(R u60 Z2950 60),(R u60 Z2950 60)⟩⟩,⟨⟨Z555,(R Z4595 u102 102),Z7833,Z555⟩,⟨Z1377,(R Z5294 u120 120),Z1377,Z1377⟩,⟨Z2239,Z6014,Z2239,Z2239⟩,⟨Z3378,(R Z7151 u64 64),Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3656,(R (R (R Z7422 u16 16) u64 64) u80 80),(R u65 Z129 65)⟩,⟨Z922,Z4838,Z922,Z922⟩,⟨(R (R (R u93 Z1499 93) u94 94) u125 125),Z5448,(R (R (R u93 Z1499 93) u94 94) u125 125),(R (R (R u93 Z1499 93) u94 94) u125 125)⟩,⟨(R u49 Z2497 49),(R (R (R Z6347 u16 16) u64 64) u80 80),(R u49 Z2497 49),(R u49 Z2497 49)⟩⟩,⟨⟨(R Z299 u102 102),Z3861,Z7580,(R Z299 u102 102)⟩,⟨(R Z1038 u88 88),(R (R Z5041 u63 63) u127 127),(R Z1038 u88 88),(R Z1038 u88 88)⟩,⟨(R Z1843 u44 44),(R (R (R Z5616 u63 63) u100 100) u127 127),(R Z1843 u44 44),(R Z1843 u44 44)⟩,⟨(R (R Z2678 u100 100) u124 124),(R (R Z6749 u16 16) u80 80),(R (R Z2678 u100 100) u124 124),(R (R Z2678 u100 100) u124 124)⟩⟩,⟨⟨Z478,(R (R Z4365 u63 63) u127 127),(R Z7757 u98 98),Z478⟩,⟨(R u24 Z1219 24),(R (R Z5186 u63 63) u127 127),(R u24 Z1219 24),(R u24 Z1219 24)⟩,⟨(R u109 Z2128 109),(R (R (R Z5792 u102 102) u103 103) u120 120),(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨(R (R Z3047 u124 124) u127 127),Z6879,(R (R Z3047 u124 124) u127 127),(R (R Z3047 u124 124) u127 127)⟩⟩,⟨⟨(R (R Z588 u16 16) u44 44),(R Z4660 u120 120),(R (R Z588 u16 16) u44 44),(R (R Z588 u16 16) u44 44)⟩,⟨Z1401,Z5329,Z1401,Z1401⟩,⟨(R u45 Z2303 45),Z6082,(R u45 Z2303 45),(R u45 Z2303 45)⟩,⟨Z3433,Z7216,Z3433,Z3433⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3501,(R (R Z7294 u16 16) u80 80),(R u65 Z27 65)⟩,⟨(R u45 (R u29 Z628 29) 45),(R Z4747 u120 120),(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨(R u60 Z1422 60),Z5358,(R u60 Z1422 60),(R u60 Z1422 60)⟩,⟨(R u45 Z2333 45),(R (R Z6174 u16 16) u80 80),(R u45 Z2333 45),(R u45 Z2333 45)⟩⟩,⟨⟨Z179,Z3716,(R (R Z7455 u16 16) u80 80),Z179⟩,⟨Z970,(R (R Z4879 u103 103) u120 120),Z970,Z970⟩,⟨(R Z1604 u127 127),(R Z5499 u120 120),(R Z1604 u127 127),(R Z1604 u127 127)⟩,⟨(R u49 Z2523 49),(R Z6446 u64 64),(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨Z347,(R (R Z4120 u63 63) u127 127),(R Z7689 u98 98),Z347⟩,⟨Z1127,Z5090,Z1127,Z1127⟩,⟨Z1990,(R (R (R Z5679 u63 63) u102 102) u127 127),Z1990,Z1990⟩,⟨Z2790,(R (R Z6790 u16 16) u80 80),Z2790,Z2790⟩⟩,⟨⟨Z509,(R (R Z4465 u63 63) u127 127),Z7792,Z509⟩,⟨Z1323,(R (R Z5234 u63 63) u127 127),Z1323,Z1323⟩,⟨(R Z2186 u98 98),(R (R (R Z5849 u63 63) u120 120) u127 127),(R Z2186 u98 98),(R Z2186 u98 98)⟩,⟨(R u126 (R (R Z3208 u94 94) u125 125) 126),Z7001,(R u126 (R (R Z3208 u94 94) u125 125) 126),(R u126 (R (R Z3208 u94 94) u125 125) 126)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3575,(R Z7353 u98 98),(R u1 Z44 1)⟩,⟨(R Z722 u94 94),Z4785,(R Z722 u94 94),(R Z722 u94 94)⟩,⟨Z1445,(R (R (R Z5389 u63 63) u102 102) u127 127),Z1445,Z1445⟩,⟨(R u45 Z2397 45),(R Z6254 u98 98),(R u45 Z2397 45),(R u45 Z2397 45)⟩⟩,⟨⟨(R u65 Z232 65),Z3761,(R (R (R Z7472 u16 16) u44 44) u80 80),(R u65 Z232 65)⟩,⟨(R u24 Z994 24),(R Z4942 u100 100),(R u24 Z994 24),(R u24 Z994 24)⟩,⟨Z1723,(R (R Z5547 u100 100) u120 120),Z1723,Z1723⟩,⟨(R u49 Z2577 49),(R Z6574 u44 44),(R u49 Z2577 49),(R u49 Z2577 49)⟩⟩,⟨⟨(R Z375 u16 16),(R (R Z4250 u63 63) u127 127),(R Z7714 u44 44),(R Z375 u16 16)⟩,⟨Z1187,(R Z5123 u120 120),Z1187,Z1187⟩,⟨Z2039,(R (R Z5721 u102 102) u120 120),Z2039,Z2039⟩,⟨(R u24 Z2856 24),(R Z6840 u98 98),(R u24 Z2856 24),(R u24 Z2856 24)⟩⟩,⟨⟨Z539,(R (R Z4551 u63 63) u127 127),(R Z7817 u64 64),Z539⟩,⟨Z1353,(R (R Z5268 u100 100) u102 102),Z1353,Z1353⟩,⟨Z2220,Z5962,Z2220,Z2220⟩,⟨Z3351,Z7082,Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3633,(R (R Z7405 u16 16) u80 80),(R u1 Z101 1)⟩,⟨(R u113 (R u65 Z866 65) 113),Z4815,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u29 Z1473 29),Z5426,(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨Z2473,(R (R (R Z6321 u16 16) u44 44) u80 80),Z2473,Z2473⟩⟩,⟨⟨Z275,Z3821,Z7498,Z275⟩,⟨Z1017,(R (R Z5001 u63 63) u127 127),Z1017,Z1017⟩,⟨(R Z1817 u103 103),Z5587,(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u113 Z2615 113),Z6658,(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨(R u65 Z447 65),Z4314,(R Z7743 u98 98),(R u65 Z447 65)⟩,⟨(R u24 Z1207 24),(R Z5159 u102 102),(R u24 Z1207 24),(R u24 Z1207 24)⟩,⟨(R (R (R Z2078 u100 100) u102 102) u103 103),(R (R Z5754 u100 100) u102 102),(R (R (R Z2078 u100 100) u102 102) u103 103),(R (R (R Z2078 u100 100) u102 102) u103 103)⟩,⟨(R u126 Z2979 126),Z6858,(R u126 Z2979 126),(R u126 Z2979 126)⟩⟩,⟨⟨Z559,(R (R (R Z4618 u63 63) u102 102) u127 127),(R Z7842 u64 64),Z559⟩,⟨Z1384,(R (R Z5306 u63 63) u127 127),Z1384,Z1384⟩,⟨Z2272,Z6030,Z2272,Z2272⟩,⟨Z3390,(R Z7169 u64 64),Z3390,Z3390⟩⟩⟩,⟨⟨⟨Z150,Z3674,(R (R (R Z7437 u16 16) u44 44) u80 80),Z150⟩,⟨Z928,(R Z4849 u100 100),Z928,Z928⟩,⟨(R u29 Z1505 29),Z5459,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u113 Z2506 113),Z6366,(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨Z308,Z3868,(R Z7593 u98 98),Z308⟩,⟨Z1042,(R (R (R Z5053 u63 63) u120 120) u127 127),Z1042,Z1042⟩,⟨(R (R Z1920 u102 102) u103 103),(R Z5626 u103 103),(R (R Z1920 u102 102) u103 103),(R (R Z1920 u102 102) u103 103)⟩,⟨(R u113 Z2708 113),(R Z6757 u44 44),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z489,Z4378,(R Z7769 u44 44),Z489⟩,⟨(R u24 Z1224 24),(R Z5198 u100 100),(R u24 Z1224 24),(R u24 Z1224 24)⟩,⟨Z2145,(R Z5802 u102 102),Z2145,Z2145⟩,⟨(R Z3051 u127 127),(R (R Z6932 u16 16) u80 80),(R Z3051 u127 127),(R Z3051 u127 127)⟩⟩,⟨⟨Z593,(R (R Z4691 u63 63) u127 127),Z593,Z593⟩,⟨Z1406,Z5333,Z1406,Z1406⟩,⟨(R u45 Z2308 45),Z6102,(R u45 Z2308 45),(R u45 Z2308 45)⟩,⟨Z3452,(R Z7241 u44 44),Z3452,Z3452⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z3462,(R (R Z7250 u44 44) u98 98),(R u1 Z11 1)⟩,⟨Z601,(R (R (R Z4718 u63 63) u120 120) u127 127),Z601,Z601⟩,⟨Z1411,Z5340,Z1411,Z1411⟩,⟨(R u109 Z2317 109),Z6126,(R u109 Z2317 109),(R u109 Z2317 109)⟩⟩,⟨⟨Z161,Z3684,(R (R (R Z7443 u16 16) u64 64) u80 80),Z161⟩,⟨Z934,(R (R Z4858 u63 63) u127 127),Z934,Z934⟩,⟨(R u29 Z1555 29),(R (R Z5473 u102 102) u103 103),(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u113 Z2511 113),Z6394,(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨Z318,(R Z4016 u102 102),(R Z7605 u44 44),Z318⟩,⟨(R u93 Z1082 93),(R (R Z5072 u63 63) u127 127),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1942,(R (R (R Z5649 u63 63) u120 120) u127 127),Z1942,Z1942⟩,⟨(R Z2731 u125 125),(R Z6772 u44 44),(R Z2731 u125 125),(R Z2731 u125 125)⟩⟩,⟨⟨Z497,(R Z4392 u103 103),Z7774,Z497⟩,⟨(R u29 Z1267 29),(R (R Z5207 u63 63) u127 127),(R u29 Z1267 29),(R u29 Z1267 29)⟩,⟨(R Z2160 u44 44),(R (R (R (R Z5813 u63 63) u102 102) u120 120) u127 127),(R Z2160 u44 44),(R Z2160 u44 44)⟩,⟨(R (R u60 (R Z3073 u44 44) 60) u64 64),(R (R (R Z6939 u16 16) u44 44) u80 80),(R (R u60 (R Z3073 u44 44) 60) u64 64),(R (R u60 (R Z3073 u44 44) 60) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3546,(R (R (R Z7300 u16 16) u44 44) u80 80),(R u65 Z32 65)⟩,⟨(R u109 (R u93 Z663 93) 109),(R Z4759 u102 102),(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨Z1427,Z5368,Z1427,Z1427⟩,⟨(R u126 (R u109 Z2358 109) 126),Z6198,(R u126 (R u109 Z2358 109) 126),(R u126 (R u109 Z2358 109) 126)⟩⟩,⟨⟨(R Z190 u100 100),Z3724,(R (R (R Z7460 u16 16) u64 64) u80 80),(R Z190 u100 100)⟩,⟨Z981,(R (R Z4897 u63 63) u127 127),Z981,Z981⟩,⟨(R (R Z1654 u88 88) u94 94),(R (R Z5520 u63 63) u127 127),(R (R Z1654 u88 88) u94 94),(R (R Z1654 u88 88) u94 94)⟩,⟨(R u49 Z2530 49),Z6518,(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨(R Z352 u103 103),(R Z4152 u100 100),Z7697,(R Z352 u103 103)⟩,⟨(R (R Z1143 u88 88) u94 94),Z5103,(R (R Z1143 u88 88) u94 94),(R (R Z1143 u88 88) u94 94)⟩,⟨Z1999,Z5688,Z1999,Z1999⟩,⟨(R (R (R Z2834 u103 103) u120 120) u127 127),Z6809,(R (R (R Z2834 u103 103) u120 120) u127 127),(R (R (R Z2834 u103 103) u120 120) u127 127)⟩⟩,⟨⟨Z517,Z4470,(R Z7800 u44 44),Z517⟩,⟨Z1331,Z5247,Z1331,Z1331⟩,⟨Z2204,Z5875,Z2204,Z2204⟩,⟨Z3318,(R (R Z7068 u16 16) u80 80),Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3593,(R Z7370 u44 44),(R u65 Z66 65)⟩,⟨(R Z748 u16 16),Z4794,(R Z748 u16 16),(R Z748 u16 16)⟩,⟨Z1456,(R Z5399 u120 120),Z1456,Z1456⟩,⟨Z2435,Z6286,Z2435,Z2435⟩⟩,⟨⟨Z251,Z3774,(R (R (R Z7478 u16 16) u64 64) u80 80),Z251⟩,⟨Z999,Z4960,Z999,Z999⟩,⟨Z1737,(R Z5561 u103 103),Z1737,Z1737⟩,⟨(R u49 Z2588 49),Z6594,(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨(R (R Z400 u80 80) u88 88),Z4257,(R Z7732 u64 64),(R (R Z400 u80 80) u88 88)⟩,⟨(R Z1195 u88 88),Z5133,(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨Z2044,(R (R (R Z5731 u63 63) u103 103) u127 127),Z2044,Z2044⟩,⟨(R u113 Z2927 113),(R Z6846 u98 98),(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨Z545,(R (R Z4559 u100 100) u103 103),(R (R Z7822 u44 44) u64 64),Z545⟩,⟨(R Z1359 u94 94),(R (R (R Z5284 u63 63) u102 102) u127 127),(R Z1359 u94 94),(R Z1359 u94 94)⟩,⟨Z2229,Z5986,Z2229,Z2229⟩,⟨Z3359,(R Z7106 u64 64),Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3642,(R (R (R Z7413 u16 16) u80 80) u98 98),(R u65 Z116 65)⟩,⟨Z894,Z4821,Z894,Z894⟩,⟨(R u29 Z1483 29),Z5436,(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨(R Z2484 u80 80),(R (R Z6330 u16 16) u80 80),(R Z2484 u80 80),(R Z2484 u80 80)⟩⟩,⟨⟨Z287,Z3830,(R Z7522 u98 98),Z287⟩,⟨Z1025,(R (R Z5013 u100 100) u103 103),Z1025,Z1025⟩,⟨Z1825,Z5593,Z1825,Z1825⟩,⟨(R u60 Z2645 60),(R Z6698 u64 64),(R u60 Z2645 60),(R u60 Z2645 60)⟩⟩,⟨⟨Z465,(R Z4332 u100 100),(R (R Z7748 u44 44) u98 98),Z465⟩,⟨(R u24 Z1212 24),(R (R (R Z5171 u63 63) u103 103) u127 127),(R u24 Z1212 24),(R u24 Z1212 24)⟩,⟨Z2083,(R (R (R Z5773 u63 63) u100 100) u127 127),Z2083,Z2083⟩,⟨Z2999,(R Z6863 u44 44),Z2999,Z2999⟩⟩,⟨⟨Z564,(R Z4628 u103 103),Z564,Z564⟩,⟨Z1391,(R Z5318 u102 102),Z1391,Z1391⟩,⟨(R (R Z2292 u100 100) u124 124),Z6050,(R (R Z2292 u100 100) u124 124),(R (R Z2292 u100 100) u124 124)⟩,⟨Z3417,(R (R (R Z7192 u16 16) u80 80) u98 98),Z3417,Z3417⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3488,Z7259,(R u65 Z20 65)⟩,⟨Z611,Z4736,Z611,Z611⟩,⟨Z1415,(R Z5344 u103 103),Z1415,Z1415⟩,⟨(R u109 Z2322 109),(R Z6142 u44 44),(R u109 Z2322 109),(R u109 Z2322 109)⟩⟩,⟨⟨Z165,Z3691,(R (R (R Z7447 u16 16) u80 80) u98 98),Z165⟩,⟨Z958,(R (R (R Z4867 u63 63) u100 100) u127 127),Z958,Z958⟩,⟨(R u29 Z1567 29),(R (R (R Z5480 u63 63) u102 102) u127 127),(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u113 Z2515 113),Z6418,(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨Z328,(R (R Z4047 u63 63) u127 127),Z7609,Z328⟩,⟨(R u24 Z1096 24),(R Z5078 u100 100),(R u24 Z1096 24),(R u24 Z1096 24)⟩,⟨Z1947,Z5658,Z1947,Z1947⟩,⟨Z2750,(R (R (R Z6783 u16 16) u80 80) u98 98),Z2750,Z2750⟩⟩,⟨⟨Z501,(R (R Z4418 u63 63) u127 127),(R Z7778 u44 44),Z501⟩,⟨(R u93 Z1292 93),(R Z5218 u120 120),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z2172,(R (R (R Z5827 u63 63) u103 103) u127 127),Z2172,Z2172⟩,⟨(R u45 (R u29 Z3124 29) 45),(R (R (R Z6945 u16 16) u64 64) u80 80),(R u45 (R u29 Z3124 29) 45),(R u45 (R u29 Z3124 29) 45)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3563,(R (R (R Z7306 u16 16) u64 64) u80 80),(R u1 Z37 1)⟩,⟨(R Z694 u16 16),Z4768,(R Z694 u16 16),(R Z694 u16 16)⟩,⟨(R u60 Z1431 60),(R (R Z5374 u100 100) u103 103),(R u60 Z1431 60),(R u60 Z1431 60)⟩,⟨(R u126 (R u109 Z2365 109) 126),Z6218,(R u126 (R u109 Z2365 109) 126),(R u126 (R u109 Z2365 109) 126)⟩⟩,⟨⟨Z194,Z3738,(R (R Z7464 u16 16) u80 80),Z194⟩,⟨Z986,(R Z4917 u120 120),Z986,Z986⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R Z5531 u63 63) u127 127),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2550 113),(R Z6546 u98 98),(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨(R u24 Z359 24),(R (R Z4186 u63 63) u127 127),(R Z7705 u44 44),(R u24 Z359 24)⟩,⟨Z1148,Z5109,Z1148,Z1148⟩,⟨Z2032,(R (R Z5701 u63 63) u127 127),Z2032,Z2032⟩,⟨(R (R (R Z2838 u103 103) u120 120) u127 127),(R Z6829 u98 98),(R (R (R Z2838 u103 103) u120 120) u127 127),(R (R (R Z2838 u103 103) u120 120) u127 127)⟩⟩,⟨⟨Z524,(R (R Z4512 u63 63) u127 127),Z7804,Z524⟩,⟨Z1337,(R Z5258 u100 100),Z1337,Z1337⟩,⟨(R Z2210 u44 44),Z5903,(R Z2210 u44 44),(R Z2210 u44 44)⟩,⟨Z3325,(R (R Z7073 u16 16) u80 80),Z3325,Z3325⟩⟩⟩,⟨⟨⟨Z88,Z3614,Z7393,Z88⟩,⟨(R Z772 u80 80),Z4800,(R Z772 u80 80),(R Z772 u80 80)⟩,⟨(R Z1463 u124 124),(R Z5408 u120 120),(R Z1463 u124 124),(R Z1463 u124 124)⟩,⟨(R (R Z2459 u16 16) u64 64),(R (R Z6306 u16 16) u80 80),(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩⟩,⟨⟨Z262,Z3800,(R (R Z7484 u16 16) u80 80),Z262⟩,⟨Z1003,(R (R Z4978 u63 63) u127 127),Z1003,Z1003⟩,⟨Z1788,(R Z5568 u120 120),Z1788,Z1788⟩,⟨(R u113 Z2602 113),Z6614,(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨(R (R Z405 u80 80) u88 88),(R Z4273 u100 100),(R Z7736 u98 98),(R (R Z405 u80 80) u88 88)⟩,⟨(R Z1199 u88 88),Z5143,(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨Z2048,(R (R Z5737 u63 63) u127 127),Z2048,Z2048⟩,⟨(R u113 Z2939 113),Z6850,(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨Z550,(R (R (R Z4587 u63 63) u100 100) u127 127),(R Z7830 u44 44),Z550⟩,⟨Z1370,(R (R Z5288 u103 103) u120 120),Z1370,Z1370⟩,⟨Z2236,(R Z6002 u44 44),Z2236,Z2236⟩,⟨Z3372,(R Z7145 u44 44),Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3651,(R (R Z7417 u16 16) u80 80),(R u65 Z126 65)⟩,⟨Z908,(R Z4828 u100 100),Z908,Z908⟩,⟨(R u93 Z1493 93),Z5443,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u49 Z2490 49),(R (R Z6342 u16 16) u80 80),(R u49 Z2490 49),(R u49 Z2490 49)⟩⟩,⟨⟨(R Z296 u102 102),Z3858,(R Z7532 u44 44),(R Z296 u102 102)⟩,⟨Z1035,(R (R (R Z5028 u63 63) u102 102) u127 127),Z1035,Z1035⟩,⟨Z1834,(R (R Z5607 u63 63) u127 127),Z1834,Z1834⟩,⟨(R (R (R Z2675 u100 100) u120 120) u124 124),Z6734,(R (R (R Z2675 u100 100) u120 120) u124 124),(R (R (R Z2675 u100 100) u120 120) u124 124)⟩⟩,⟨⟨Z473,(R Z4340 u103 103),(R (R (R Z7753 u44 44) u64 64) u98 98),Z473⟩,⟨(R u24 Z1216 24),(R Z5179 u120 120),(R u24 Z1216 24),(R u24 Z1216 24)⟩,⟨(R u109 Z2116 109),(R (R (R (R Z5785 u63 63) u100 100) u120 120) u127 127),(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨Z3041,Z6869,Z3041,Z3041⟩⟩,⟨⟨Z573,(R (R (R Z4648 u63 63) u103 103) u127 127),Z573,Z573⟩,⟨Z1395,Z5322,Z1395,Z1395⟩,⟨(R u45 Z2298 45),Z6070,(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨Z3428,(R (R Z7197 u16 16) u80 80),Z3428,Z3428⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3496,(R Z7274 u44 44),(R u65 Z24 65)⟩,⟨(R Z616 u80 80),Z4740,(R Z616 u80 80),(R Z616 u80 80)⟩,⟨Z1419,Z5352,Z1419,Z1419⟩,⟨Z2329,Z6162,Z2329,Z2329⟩⟩,⟨⟨Z173,Z3712,(R (R (R (R Z7452 u16 16) u64 64) u80 80) u98 98),Z173⟩,⟨Z967,(R (R Z4872 u102 102) u120 120),Z967,Z967⟩,⟨(R u93 Z1590 93),(R (R Z5493 u63 63) u127 127),(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u113 Z2519 113),Z6434,(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨Z334,(R (R Z4117 u63 63) u127 127),Z7628,Z334⟩,⟨(R u24 Z1108 24),(R Z5084 u120 120),(R u24 Z1108 24),(R u24 Z1108 24)⟩,⟨Z1984,(R (R Z5672 u102 102) u103 103),Z1984,Z1984⟩,⟨(R u126 Z2778 126),(R (R Z6787 u16 16) u80 80),(R u126 Z2778 126),(R u126 Z2778 126)⟩⟩,⟨⟨Z506,(R Z4432 u100 100),Z7784,Z506⟩,⟨Z1307,Z5229,Z1307,Z1307⟩,⟨(R Z2183 u98 98),(R (R Z5842 u63 63) u127 127),(R Z2183 u98 98),(R Z2183 u98 98)⟩,⟨(R u126 Z3201 126),(R Z6993 u98 98),(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3570,(R Z7346 u44 44),(R u1 Z41 1)⟩,⟨(R Z719 u80 80),Z4779,(R Z719 u80 80),(R Z719 u80 80)⟩,⟨Z1441,(R (R Z5378 u100 100) u120 120),Z1441,Z1441⟩,⟨(R u45 Z2386 45),Z6242,(R u45 Z2386 45),(R u45 Z2386 45)⟩⟩,⟨⟨(R u65 Z221 65),Z3758,(R (R (R Z7469 u16 16) u44 44) u80 80),(R u65 Z221 65)⟩,⟨Z991,Z4939,Z991,Z991⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z5538 u120 120),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2557 113),(R Z6562 u98 98),(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨Z366,Z4198,(R Z7711 u64 64),Z366⟩,⟨Z1160,(R Z5117 u100 100),Z1160,Z1160⟩,⟨Z2036,(R (R Z5717 u102 102) u103 103),Z2036,Z2036⟩,⟨(R u24 Z2847 24),Z6833,(R u24 Z2847 24),(R u24 Z2847 24)⟩⟩,⟨⟨Z530,Z4531,Z7808,Z530⟩,⟨Z1347,Z5263,Z1347,Z1347⟩,⟨(R Z2214 u44 44),Z5947,(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨Z3335,(R (R Z7078 u16 16) u80 80),Z3335,Z3335⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3619,(R (R (R Z7401 u16 16) u80 80) u98 98),(R u1 Z92 1)⟩,⟨(R u49 (R u1 Z840 1) 49),(R Z4805 u103 103),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u29 Z1469 29),(R Z5422 u102 102),(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨Z2467,(R (R Z6314 u16 16) u80 80),Z2467,Z2467⟩⟩,⟨⟨Z268,Z3816,(R (R (R Z7488 u16 16) u64 64) u80 80),Z268⟩,⟨(R u24 Z1007 24),Z4991,(R u24 Z1007 24),(R u24 Z1007 24)⟩,⟨(R (R Z1813 u100 100) u103 103),(R Z5577 u120 120),(R (R Z1813 u100 100) u103 103),(R (R Z1813 u100 100) u103 103)⟩,⟨(R u113 Z2612 113),(R Z6630 u44 44),(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨(R u65 Z440 65),(R Z4298 u120 120),(R (R Z7740 u64 64) u98 98),(R u65 Z440 65)⟩,⟨(R u24 Z1204 24),(R (R (R Z5156 u63 63) u100 100) u127 127),(R u24 Z1204 24),(R u24 Z1204 24)⟩,⟨Z2055,(R (R Z5746 u63 63) u127 127),Z2055,Z2055⟩,⟨(R u60 Z2961 60),(R Z6855 u64 64),(R u60 Z2961 60),(R u60 Z2961 60)⟩⟩,⟨⟨Z556,(R Z4603 u102 102),(R Z7836 u64 64),Z556⟩,⟨Z1380,(R (R Z5297 u63 63) u127 127),Z1380,Z1380⟩,⟨Z2240,Z6018,Z2240,Z2240⟩,⟨Z3382,(R Z7152 u44 44),Z3382,Z3382⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3658,(R (R (R Z7434 u16 16) u80 80) u98 98),(R u65 Z130 65)⟩,⟨Z923,(R Z4839 u100 100),Z923,Z923⟩,⟨(R u29 Z1501 29),(R (R Z5453 u63 63) u127 127),(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u49 Z2498 49),Z6350,(R u49 Z2498 49),(R u49 Z2498 49)⟩⟩,⟨⟨Z300,Z3863,(R Z7581 u44 44),Z300⟩,⟨Z1039,(R Z5043 u120 120),Z1039,Z1039⟩,⟨Z1871,(R Z5618 u102 102),Z1871,Z1871⟩,⟨(R (R (R Z2679 u100 100) u120 120) u124 124),(R Z6754 u98 98),(R (R (R Z2679 u100 100) u120 120) u124 124),(R (R (R Z2679 u100 100) u120 120) u124 124)⟩⟩,⟨⟨Z483,(R (R Z4366 u63 63) u127 127),(R (R Z7758 u64 64) u98 98),Z483⟩,⟨(R u24 Z1220 24),(R (R (R Z5189 u63 63) u120 120) u127 127),(R u24 Z1220 24),(R u24 Z1220 24)⟩,⟨Z2133,(R (R (R (R Z5795 u63 63) u102 102) u103 103) u127 127),Z2133,Z2133⟩,⟨(R (R Z3048 u124 124) u127 127),(R Z6880 u64 64),(R (R Z3048 u124 124) u127 127),(R (R Z3048 u124 124) u127 127)⟩⟩,⟨⟨(R Z589 u44 44),(R (R Z4670 u63 63) u127 127),(R Z589 u44 44),(R Z589 u44 44)⟩,⟨Z1402,(R Z5330 u100 100),Z1402,Z1402⟩,⟨(R u45 Z2304 45),Z6086,(R u45 Z2304 45),(R u45 Z2304 45)⟩,⟨Z3434,(R Z7238 u98 98),Z3434,Z3434⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3503,(R (R Z7296 u16 16) u80 80),(R u65 Z28 65)⟩,⟨(R u45 (R u29 Z634 29) 45),(R (R Z4750 u63 63) u127 127),(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R u60 Z1423 60),(R (R Z5362 u63 63) u127 127),(R u60 Z1423 60),(R u60 Z1423 60)⟩,⟨(R u45 Z2334 45),Z6178,(R u45 Z2334 45),(R u45 Z2334 45)⟩⟩,⟨⟨Z181,Z3718,(R (R Z7456 u16 16) u80 80),Z181⟩,⟨Z971,(R (R (R Z4882 u63 63) u103 103) u127 127),Z971,Z971⟩,⟨Z1606,(R (R Z5502 u63 63) u127 127),Z1606,Z1606⟩,⟨(R u49 Z2525 49),(R Z6494 u98 98),(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨(R Z348 u103 103),Z4122,(R (R Z7690 u44 44) u98 98),(R Z348 u103 103)⟩,⟨Z1128,Z5091,Z1128,Z1128⟩,⟨Z1994,(R Z5680 u103 103),Z1994,Z1994⟩,⟨Z2793,(R (R Z6791 u16 16) u80 80),Z2793,Z2793⟩⟩,⟨⟨Z510,(R (R Z4466 u63 63) u127 127),(R Z7793 u64 64),Z510⟩,⟨Z1327,(R Z5237 u100 100),Z1327,Z1327⟩,⟨(R Z2187 u98 98),(R Z5853 u120 120),(R Z2187 u98 98),(R Z2187 u98 98)⟩,⟨(R u126 (R (R Z3209 u94 94) u125 125) 126),(R Z7009 u44 44),(R u126 (R (R Z3209 u94 94) u125 125) 126),(R u126 (R (R Z3209 u94 94) u125 125) 126)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3578,(R Z7354 u98 98),(R u1 Z45 1)⟩,⟨Z724,Z4788,Z724,Z724⟩,⟨Z1447,(R Z5390 u103 103),Z1447,Z1447⟩,⟨(R u109 Z2409 109),Z6258,(R u109 Z2409 109),(R u109 Z2409 109)⟩⟩,⟨⟨(R u65 Z233 65),Z3762,(R (R (R (R Z7473 u16 16) u44 44) u64 64) u80 80),(R u65 Z233 65)⟩,⟨(R u24 Z995 24),Z4947,(R u24 Z995 24),(R u24 Z995 24)⟩,⟨Z1729,(R (R (R Z5550 u63 63) u100 100) u127 127),Z1729,Z1729⟩,⟨(R u49 Z2578 49),Z6578,(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨Z380,(R (R Z4251 u63 63) u127 127),(R Z7715 u44 44),Z380⟩,⟨Z1191,(R (R Z5126 u63 63) u127 127),Z1191,Z1191⟩,⟨Z2040,(R (R (R Z5724 u63 63) u102 102) u127 127),Z2040,Z2040⟩,⟨(R u24 Z2859 24),(R (R Z6841 u44 44) u98 98),(R u24 Z2859 24),(R u24 Z2859 24)⟩⟩,⟨⟨Z541,(R (R Z4552 u63 63) u127 127),(R Z7818 u44 44),Z541⟩,⟨(R Z1354 u94 94),(R (R (R Z5276 u63 63) u100 100) u127 127),(R Z1354 u94 94),(R Z1354 u94 94)⟩,⟨Z2222,(R (R Z5970 u16 16) u80 80),Z2222,Z2222⟩,⟨Z3352,Z7089,Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3635,(R (R Z7406 u16 16) u80 80),(R u1 Z102 1)⟩,⟨(R u113 (R u65 Z872 65) 113),(R Z4816 u100 100),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u29 Z1474 29),(R Z5427 u120 120),(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨Z2475,(R (R (R Z6322 u16 16) u44 44) u80 80),Z2475,Z2475⟩⟩,⟨⟨Z276,Z3823,Z7499,Z276⟩,⟨Z1018,Z5005,Z1018,Z1018⟩,⟨Z1819,(R Z5588 u100 100),Z1819,Z1819⟩,⟨(R u113 Z2616 113),Z6666,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨(R u65 Z452 65),Z4316,(R Z7744 u98 98),(R u65 Z452 65)⟩,⟨(R u24 Z1208 24),(R Z5160 u102 102),(R u24 Z1208 24),(R u24 Z1208 24)⟩,⟨(R (R (R (R Z2079 u100 100) u102 102) u103 103) u120 120),(R (R (R Z5757 u100 100) u102 102) u120 120),(R (R (R (R Z2079 u100 100) u102 102) u103 103) u120 120),(R (R (R (R Z2079 u100 100) u102 102) u103 103) u120 120)⟩,⟨(R u126 Z2989 126),Z6859,(R u126 Z2989 126),(R u126 Z2989 126)⟩⟩,⟨⟨Z560,(R (R (R Z4619 u63 63) u102 102) u127 127),Z7843,Z560⟩,⟨Z1385,(R (R (R Z5309 u63 63) u120 120) u127 127),Z1385,Z1385⟩,⟨Z2275,Z6034,Z2275,Z2275⟩,⟨Z3392,(R (R Z7173 u16 16) u80 80),Z3392,Z3392⟩⟩⟩,⟨⟨⟨Z152,Z3675,(R (R Z7438 u16 16) u80 80),Z152⟩,⟨Z930,(R Z4850 u102 102),Z930,Z930⟩,⟨(R u29 Z1506 29),(R Z5460 u120 120),(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u113 Z2507 113),Z6378,(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨Z309,Z3875,Z7597,Z309⟩,⟨(R u29 Z1044 29),Z5059,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1931,(R (R (R Z5631 u63 63) u103 103) u127 127),Z1931,Z1931⟩,⟨(R u113 Z2713 113),Z6758,(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨Z491,(R Z4384 u100 100),Z7770,Z491⟩,⟨(R u24 Z1225 24),(R Z5200 u103 103),(R u24 Z1225 24),(R u24 Z1225 24)⟩,⟨Z2156,(R (R Z5803 u102 102) u120 120),Z2156,Z2156⟩,⟨(R u60 Z3054 60),(R (R Z6933 u16 16) u80 80),(R u60 Z3054 60),(R u60 Z3054 60)⟩⟩,⟨⟨Z594,(R (R Z4692 u63 63) u127 127),Z594,Z594⟩,⟨Z1407,Z5334,Z1407,Z1407⟩,⟨(R u45 Z2312 45),Z6106,(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨Z3454,Z7242,Z3454,Z3454⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p39829 ok39829)
