import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H4_R1_H2_R1_H1_R1_H3_R1_H1_R1_H2_R1_H1_R1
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
private def s39305 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3277079) (lf 135249863294996) (lf 57349)) (node (lf 88859811120685952352403462) (lf 1008913530458210348) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 1548349) (lf 7084360466799689891884) (lf 1548349) (lf 1548349)) (node (lf 761941) (lf 16846340214) (lf 761941) (lf 761941))) (node (node (lf 40134926082057) (lf 3342661) (lf 114360350015526) (lf 40134926082057)) (node (lf 103915728511117) (lf 109961363914776) (lf 103915728511117) (lf 103915728511117)) (node (lf 46734412128261) (lf 7896161326730020814902) (lf 46734412128261) (lf 46734412128261)) (node (lf 16443547813) (lf 140749300785200) (lf 16443547813) (lf 16443547813))) (node (node (lf 7748434236364146507923) (lf 3506557) (lf 8707610890496253411364) (lf 7748434236364146507923)) (node (lf 3691421747) (lf 112163071557696) (lf 3691421747) (lf 3691421747)) (node (lf 100344827885064449117683724) (lf 10403020812) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 139654017630382) (lf 1130538761970434152) (lf 139654017630382) (lf 139654017630382))) (node (node (lf 3825410069) (lf 918823944382414872) (lf 140749300088880) (lf 3825410069)) (node (lf 135802505339063) (lf 9371900836136794882072) (lf 135802505339063) (lf 135802505339063)) (node (lf 117112149942421) (lf 1130504671472320532) (lf 117112149942421) (lf 117112149942421)) (node (lf 16443580601) (lf 9002839845076273135624) (lf 16443580601) (lf 16443580601)))) (node (node (node (lf 1335431) (lf 3227941) (lf 1153051256911921172) (lf 1335431)) (node (lf 31338833174537) (lf 900819985864613942) (lf 31338833174537) (lf 31338833174537)) (node (lf 12684992669) (lf 7896161321232462676012) (lf 12684992669) (lf 12684992669)) (node (lf 141302345490641) (lf 1130533259848810532) (lf 141302345490641) (lf 141302345490641))) (node (node (lf 1006739467) (lf 3359063) (lf 17181311024) (lf 1006739467)) (node (lf 61026184060943) (lf 123155772080156) (lf 61026184060943) (lf 61026184060943)) (node (lf 8412670170696942895236) (lf 8265096218100487585864) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 15638257831) (lf 1130538758749208632) (lf 15638257831) (lf 15638257831))) (node (node (lf 99516339658901) (lf 1597480) (lf 1071946878650204196) (lf 99516339658901)) (node (lf 64325255864357) (lf 139652204838996) (lf 64325255864357) (lf 64325255864357)) (node (lf 8707854107422429315212) (lf 1062934733606715404) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 7986913395) (lf 8559955857719852957704) (lf 7986913395) (lf 7986913395))) (node (node (lf 1279072875734867988) (lf 878307490923020316) (lf 9003074058645175894072) (lf 1279072875734867988)) (node (lf 1515577) (lf 7822320292945868685340) (lf 1515577) (lf 1515577)) (node (lf 65426781003799) (lf 140754333892628) (lf 65426781003799) (lf 65426781003799)) (node (lf 210015244697710) (lf 8707908112678497615880) (lf 210015244697710) (lf 210015244697710)))) (node (node (node (lf 2483200005) (lf 3457325) (lf 9076536757075279380502) (lf 2483200005)) (node (lf 7181033515) (lf 954870336271843392) (lf 7181033515) (lf 7181033515)) (node (lf 12819292335) (lf 7527172397661583638574) (lf 12819292335) (lf 12819292335)) (node (lf 1990885) (lf 137999849930790) (lf 1990885) (lf 1990885))) (node (node (lf 95118293049477) (lf 3539297) (lf 135253084520516) (lf 95118293049477)) (node (lf 131404458762415) (lf 105564659515436) (lf 131404458762415) (lf 131404458762415)) (node (lf 44535120437257) (lf 738675560167014408) (lf 44535120437257) (lf 44535120437257)) (node (lf 16040943819) (lf 1130538759554515012) (lf 16040943819) (lf 16040943819))) (node (node (lf 3691192343) (lf 13691543628) (lf 828753595599355942) (lf 3691192343)) (node (lf 134702591025317) (lf 6420241640352802766872) (lf 134702591025317) (lf 134702591025317)) (node (lf 6510223433) (lf 1130494775464869902) (lf 6510223433) (lf 6510223433)) (node (lf 16443662517) (lf 6493992579054663139336) (lf 16443662517) (lf 16443662517))) (node (node (lf 352291) (lf 95668450738216) (lf 1044949469739221062) (lf 352291)) (node (lf 12416639157) (lf 819754091852234792) (lf 12416639157) (lf 12416639157)) (node (lf 6510256201) (lf 1044920335768289302) (lf 6510256201) (lf 6510256201)) (node (lf 141304358772929) (lf 8707655913298387664908) (lf 141304358772929) (lf 141304358772929)))) (node (node (node (lf 2617319431) (lf 3391803) (lf 91270471270436) (lf 2617319431)) (node (lf 59926672416805) (lf 963886881576763476) (lf 59926672416805) (lf 59926672416805)) (node (lf 869299194305118384) (lf 7822320306140008218676) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 7047258181) (lf 1130504673351368752) (lf 7047258181) (lf 7047258181))) (node (node (lf 385039) (lf 3309941) (lf 135255500439656) (lf 385039)) (node (lf 35737416622125) (lf 100067638165556) (lf 35737416622125) (lf 35737416622125)) (node (lf 1044949476249731208) (lf 1062934733338279944) (lf 1044949476249731208) (lf 1044949476249731208)) (node (lf 130307430383788) (lf 1044949473161969744) (lf 130307430383788) (lf 130307430383788))) (node (node (lf 118209782145159) (lf 17046683715) (lf 1153052357631524902) (lf 118209782145159)) (node (lf 65424767508519) (lf 7084369463003828371480) (lf 65424767508519) (lf 65424767508519)) (node (lf 102158438002440724053245970) (lf 1130534357884059662) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 17114783959) (lf 9002758780282980319240) (lf 17114783959) (lf 17114783959))) (node (node (lf 125906229436549) (lf 123156241842216) (lf 125906229436549) (lf 125906229436549)) (node (lf 1564861) (lf 954873077803057192) (lf 1564861) (lf 1564861)) (node (lf 1827027) (lf 16845832248) (lf 1827027) (lf 1827027)) (node (lf 3383707) (lf 8781442890692871716878) (lf 3383707) (lf 3383707))))) (node (node (node (node (lf 548871) (lf 3440925) (lf 6789149498030877360148) (lf 548871)) (node (lf 819750800901554310) (lf 864786796906020910) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 532541) (lf 7896017206044386557996) (lf 532541) (lf 532541)) (node (lf 761885) (lf 1130494776941264932) (lf 761885) (lf 761885))) (node (node (lf 79791760605869319544422404) (lf 3293511) (lf 134151559610406) (lf 79791760605869319544422404)) (node (lf 130304812884133) (lf 123155503644696) (lf 130304812884133) (lf 130304812884133)) (node (lf 97926681115941660810297348) (lf 7822320312737077985344) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 7449944167) (lf 101165472202808) (lf 7449944167) (lf 7449944167))) (node (node (lf 46731190542357) (lf 3408255) (lf 8560081973902582349860) (lf 46731190542357)) (node (lf 12282388627) (lf 139650862661696) (lf 12282388627) (lf 12282388627)) (node (lf 114912724082829) (lf 1130494775330652172) (lf 114912724082829) (lf 114912724082829)) (node (lf 7449976881) (lf 1130537662727225452) (lf 7449976881) (lf 7449976881))) (node (node (lf 101715094462601) (lf 963853888912908312) (lf 1153056756349190192) (lf 101715094462601)) (node (lf 100617327796375) (lf 918820090991149084) (lf 100617327796375) (lf 100617327796375)) (node (lf 134704470204565) (lf 137998641971220) (lf 134704470204565) (lf 134704470204565)) (node (lf 135256306679992) (lf 8560172030501967134728) (lf 135256306679992) (lf 135256306679992)))) (node (node (node (lf 1597579) (lf 3162407) (lf 107762206408726) (lf 1597579)) (node (lf 26940786647049) (lf 963870386754863158) (lf 26940786647049) (lf 26940786647049)) (node (lf 4362592303) (lf 7527082325669036064814) (lf 4362592303) (lf 4362592303)) (node (lf 140752589668572) (lf 1130537657895387172) (lf 140752589668572) (lf 140752589668572))) (node (node (lf 9814001136676590682123) (lf 3293529) (lf 127555697705016) (lf 9814001136676590682123)) (node (lf 34637770711055) (lf 12080021544) (lf 34637770711055) (lf 34637770711055)) (node (lf 1646665) (lf 9371954905720602493000) (lf 1646665) (lf 1646665)) (node (lf 1108016365787996326) (lf 138001863196740) (lf 1108016365787996326) (lf 1108016365787996326))) (node (node (lf 117110136316053) (lf 11678277678) (lf 8781695104366632828964) (lf 117110136316053)) (node (lf 93091568025198314593337380) (lf 702645107438092312) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 5436399631) (lf 1098963530625744908) (lf 5436399631) (lf 5436399631)) (node (lf 16443662547) (lf 90169080578056) (lf 16443662547) (lf 16443662547))) (node (node (lf 846763051944411276) (lf 918841536836894748) (lf 1153055657374416952) (lf 846763051944411276)) (node (lf 35737953558569) (lf 864785690750451752) (lf 35737953558569) (lf 35737953558569)) (node (lf 135254830145746) (lf 1130493676490096662) (lf 135254830145746) (lf 135254830145746)) (node (lf 141304358953199) (lf 1153055654153191432) (lf 141304358953199) (lf 141304358953199)))) (node (node (node (lf 10000343173) (lf 3506479) (lf 6789194535126662774806) (lf 10000343173)) (node (lf 15772000427) (lf 918844288233209928) (lf 15772000427) (lf 15772000427)) (node (lf 11806208975238779568176) (lf 7896161322331974303790) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 1990887) (lf 1130531060959739942) (lf 1990887) (lf 1990887))) (node (node (lf 774704907278172292) (lf 3309923) (lf 15972810822) (lf 774704907278172292)) (node (lf 105015105872015) (lf 117659287601196) (lf 105015105872015) (lf 105015105872015)) (node (lf 7047094345) (lf 792718755695558664) (lf 7047094345) (lf 7047094345)) (node (lf 893035) (lf 138002668585030) (lf 893035) (lf 893035))) (node (node (lf 5838659603) (lf 14227767363) (lf 8781478932684030279718) (lf 5838659603)) (node (lf 134702322458773) (lf 7527046284777389129752) (lf 134702322458773) (lf 134702322458773)) (node (lf 5436448841) (lf 1130504671069667342) (lf 5436448841) (lf 5436448841)) (node (lf 134705544077493) (lf 8560027915313891016712) (lf 134705544077493) (lf 134705544077493))) (node (node (lf 1400995) (lf 107214463729704) (lf 1099005860212703302) (lf 1400995)) (node (lf 106115288703129) (lf 954862082686615592) (lf 106115288703129) (lf 106115288703129)) (node (lf 1549291054145634376) (lf 1130534358420930582) (lf 1549291054145634376) (lf 1549291054145634376)) (node (lf 3187075) (lf 6789077437138304417806) (lf 3187075) (lf 3187075)))) (node (node (node (lf 4764852231) (lf 3350935) (lf 11006427172) (lf 4764852231)) (node (lf 90673421238059478307651620) (lf 1144030866671910996) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 1153027620231119024) (lf 9371864822732938641460) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 7315693605) (lf 138000521019440) (lf 7315693605) (lf 7315693605))) (node (node (lf 11678113930) (lf 3252619) (lf 17181802604) (lf 11678113930)) (node (lf 4362477615) (lf 116560312827956) (lf 4362477615) (lf 4362477615)) (node (lf 15772262603) (lf 1098963530357309448) (lf 15772262603) (lf 15772262603)) (node (lf 7449927727) (lf 1071971070926241872) (lf 7449927727) (lf 7449927727))) (node (node (lf 7896026202252887867526) (lf 89620398538776) (lf 7674674293757002055728) (lf 7896026202252887867526)) (node (lf 34638307581975) (lf 7896026202248525037592) (lf 34638307581975) (lf 34638307581975)) (node (lf 16309215443) (lf 140747891392526) (lf 16309215443) (lf 16309215443)) (node (lf 16577650871) (lf 792708305905909768) (lf 16577650871) (lf 16577650871))) (node (node (lf 1026919682161262724) (lf 783720904101576748) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 2056381) (lf 963882476215304232) (lf 2056381) (lf 2056381)) (node (lf 1728715) (lf 2056262) (lf 1728715) (lf 1728715)) (node (lf 3293449) (lf 8781587005880947834894) (lf 3293449) (lf 3293449))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3359007) (lf 828743699994705940) (lf 77978150488493595035746308)) (node (lf 8486322024707295297670) (lf 819754099167117364) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 4094009373) (lf 7896071249239915102252) (lf 4094009373) (lf 4094009373)) (node (lf 14832804045) (lf 1130504672546062372) (lf 14832804045) (lf 14832804045))) (node (node (lf 110511187370117) (lf 3457357) (lf 107763951239216) (lf 110511187370117)) (node (lf 8707655931444491223180) (lf 95667980976156) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 112713432342661) (lf 7822338327135587500096) (lf 112713432342661) (lf 112713432342661)) (node (lf 7986864231) (lf 1044936279022436408) (lf 7986864231) (lf 7986864231))) (node (node (lf 83418980840614172431630340) (lf 3539327) (lf 828752496087728164) (lf 83418980840614172431630340)) (node (lf 1482805) (lf 123158724870216) (lf 1482805) (lf 1482805)) (node (lf 114912724033677) (lf 1130504670935449612) (lf 114912724033677) (lf 114912724033677)) (node (lf 7315726417) (lf 1130538762373087342) (lf 7315726417) (lf 7315726417))) (node (node (lf 101165338640532) (lf 89620666974236) (lf 1098979471933358136) (lf 101165338640532)) (node (lf 135802505322663) (lf 7084324429206577840156) (lf 135802505322663) (lf 135802505322663)) (node (lf 1098995421161226388) (lf 1130531059751780372) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 2056435) (lf 936823494653034504) (lf 2056435) (lf 2056435)))) (node (node (node (lf 1089541) (lf 3309863) (lf 130851950936086) (lf 1089541)) (node (lf 57727112224777) (lf 1144014371850010678) (lf 57727112224777) (lf 57727112224777)) (node (lf 516151) (lf 7527091332868290822190) (lf 516151) (lf 516151)) (node (lf 843877) (lf 140754334023716) (lf 843877) (lf 843877))) (node (node (lf 13624270987) (lf 3473755) (lf 135252279214136) (lf 13624270987)) (node (lf 91277957943850287122169870) (lf 13690830888) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 40136939708425) (lf 698136016694919176) (lf 40136939708425) (lf 40136939708425)) (node (lf 15638257865) (lf 1130531062973005892) (lf 15638257865) (lf 15638257865))) (node (node (lf 117110136283269) (lf 13087719478) (lf 1153055656032239652) (lf 117110136283269)) (node (lf 101716973740181) (lf 774702701744554008) (lf 101716973740181) (lf 101716973740181)) (node (lf 7449665551) (lf 698139315632504846) (lf 7449665551) (lf 7449665551)) (node (lf 16309182643) (lf 9127378952) (lf 16309182643) (lf 16309182643))) (node (node (lf 8117414155484147122316) (lf 963859940924637212) (lf 1071964470836248644) (lf 8117414155484147122316)) (node (lf 35737953542169) (lf 963864884028997672) (lf 35737953542169) (lf 35737953542169)) (node (lf 135254830145686) (lf 1130500273559961622) (lf 135254830145686) (lf 135254830145686)) (node (lf 140203773386943) (lf 90169349013516) (lf 140203773386943) (lf 140203773386943)))) (node (node (node (lf 11074117765) (lf 3473717) (lf 828744799506333718) (lf 11074117765)) (node (lf 8633859947400709554314) (lf 1144024264971190307) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 1441187619047669808) (lf 7822239241346715402292) (lf 1441187619047669808) (lf 1441187619047669808)) (node (lf 1925315) (lf 1130534359494672422) (lf 1925315) (lf 1925315))) (node (node (lf 7527046286980775231620) (lf 3309929) (lf 127557308317776) (lf 7527046286980775231620)) (node (lf 7010555477762724118670) (lf 100067235512366) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 128107132035269) (lf 882790748243132424) (lf 128107132035269) (lf 128107132035269)) (node (lf 7315497005) (lf 138004547862598) (lf 7315497005) (lf 7315497005))) (node (node (lf 5838921751) (lf 14362001475) (lf 1153029267886997542) (lf 5838921751)) (node (lf 9002839869819446395028) (lf 6715398552731947221016) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 123159329734856) (lf 137998239318030) (lf 123159329734856) (lf 123159329734856)) (node (lf 69826975162423) (lf 1153011673687425032) (lf 69826975162423) (lf 69826975162423))) (node (node (lf 29139809902597) (lf 109955995164712) (lf 140753863868486) (lf 29139809902597)) (node (lf 864792845495992472) (lf 900819985864507432) (lf 864792845495992472) (lf 864792845495992472)) (node (lf 1549291054011318296) (lf 1130538756467507222) (lf 1549291054011318296) (lf 1549291054011318296)) (node (lf 3285391) (lf 101164599672846) (lf 3285391) (lf 3285391)))) (node (node (node (lf 9597689991) (lf 3506497) (lf 130852890460196) (lf 9597689991)) (node (lf 97318390292645) (lf 1144037461594194016) (lf 97318390292645) (lf 97318390292645)) (node (lf 614467) (lf 7379562420672666271798) (lf 614467) (lf 614467)) (node (lf 15906709733) (lf 1130531061630828592) (lf 15906709733) (lf 15906709733))) (node (node (lf 5570224147) (lf 3449251) (lf 135256305746036) (lf 5570224147)) (node (lf 4362477609) (lf 105565330604086) (lf 4362477609) (lf 4362477609)) (node (lf 1679437) (lf 140747891343368) (lf 1679437) (lf 1679437)) (node (lf 8523735147) (lf 140751448268880) (lf 8523735147) (lf 8523735147))) (node (node (lf 13745439023113) (lf 783715955561054232) (lf 9076626843361478115376) (lf 13745439023113)) (node (lf 93696104730989123407855638) (lf 8265006119719660945432) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 5704933445) (lf 16845537300) (lf 5704933445) (lf 5704933445)) (node (lf 17249001717) (lf 9076590792574226530312) (lf 17249001717) (lf 17249001717))) (node (node (lf 25841275035655) (lf 819749701120606252) (lf 25841275035655) (lf 25841275035655)) (node (lf 2056383) (lf 1144030862041055272) (lf 2056383) (lf 2056383)) (node (lf 1663131) (lf 16846225512) (lf 1663131) (lf 1663131)) (node (lf 3195149) (lf 91269397528596) (lf 3195149) (lf 3195149))))) (node (node (node (node (lf 1335429) (lf 3490079) (lf 1044916484390305812) (lf 1335429)) (node (lf 57727112241189) (lf 1008905283517022260) (lf 57727112241189) (lf 57727112241189)) (node (lf 12953559213) (lf 7896107278036934131756) (lf 12953559213) (lf 12953559213)) (node (lf 17114603743) (lf 137999715713060) (lf 17114603743) (lf 17114603743))) (node (node (lf 900803497552822404) (lf 3457359) (lf 129754184122416) (lf 900803497552822404)) (node (lf 1433647) (lf 109961632350236) (lf 1433647) (lf 1433647)) (node (lf 117111747289221) (lf 9371900858127027437632) (lf 117111747289221) (lf 117111747289221)) (node (lf 7986798631) (lf 1130534360702631992) (lf 7986798631) (lf 7986798631))) (node (node (lf 99516339626131) (lf 10940022812) (lf 9002839860469435924516) (lf 99516339626131)) (node (lf 64324987412517) (lf 123158993305676) (lf 64324987412517) (lf 64324987412517)) (node (lf 8707854109071898132676) (lf 936833944040112140) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 13577299093589848621104) (lf 140753998405750) (lf 13577299093589848621104) (lf 13577299093589848621104))) (node (node (lf 1286299) (lf 878300893853155356) (lf 1153035866164822072) (lf 1286299)) (node (lf 9076653869361651925142) (lf 7379481341585722294300) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 5839151175) (lf 1098963531162615828) (lf 5839151175) (lf 5839151175)) (node (lf 208914994659388) (lf 140746615734280) (lf 208914994659388) (lf 208914994659388)))) (node (node (node (lf 4630585349) (lf 3244331) (lf 6125057705276382412822) (lf 4630585349)) (node (lf 57728185999369) (lf 900825483422752832) (lf 57728185999369) (lf 57728185999369)) (node (lf 1040447) (lf 7379562416274619760686) (lf 1040447) (lf 1040447)) (node (lf 876611) (lf 1130504672680280102) (lf 876611) (lf 876611))) (node (node (lf 9887797121270128132100) (lf 3375457) (lf 127556503011396) (lf 9887797121270128132100)) (node (lf 105015240155303) (lf 17046683688) (lf 105015240155303) (lf 105015240155303)) (node (lf 4899528713) (lf 698140414741495816) (lf 4899528713) (lf 4899528713)) (node (lf 7449976939) (lf 1130534361507938372) (lf 7449976939) (lf 7449976939))) (node (node (lf 7822230218758660702340) (lf 13087801408) (lf 8560081975002093977638) (lf 7822230218758660702340)) (node (lf 103916265447589) (lf 918817891967893528) (lf 103916265447589) (lf 103916265447589)) (node (lf 1712209) (lf 16845488142) (lf 1712209) (lf 1712209)) (node (lf 7852564533) (lf 130851011411976) (lf 7852564533) (lf 7852564533))) (node (node (lf 19193643022) (lf 1144003926019784732) (lf 1153035866970128452) (lf 19193643022)) (node (lf 11511025036863824265240) (lf 918829986595848232) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 5839167513) (lf 1130511268676403222) (lf 5839167513) (lf 5839167513)) (node (lf 9445881521099197104318) (lf 127552744914956) (lf 9445881521099197104318) (lf 9445881521099197104318)))) (node (node (node (lf 13221798021) (lf 3211577) (lf 936831191234428950) (lf 13221798021)) (node (lf 24741897609229) (lf 954875284275494988) (lf 24741897609229) (lf 24741897609229)) (node (lf 106115557171377) (lf 7379562419573154644020) (lf 106115557171377) (lf 106115557171377)) (node (lf 8929278100447367282850) (lf 1130538757541249062) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 122891) (lf 3457393) (lf 135253889826896) (lf 122891)) (node (lf 8781505959783715618958) (lf 116559910174766) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 127557309112516) (lf 936833943771676680) (lf 127557309112516) (lf 127557309112516)) (node (lf 130307833233612) (lf 138005084799046) (lf 130307833233612) (lf 130307833233612))) (node (node (lf 100615582834823) (lf 15033172035) (lf 8707908129171172032550) (lf 100615582834823)) (node (lf 31339772796967) (lf 9371729699350954491928) (lf 31339772796967) (lf 31339772796967)) (node (lf 123159329734856) (lf 1130531059349127182) (lf 123159329734856) (lf 123159329734856)) (node (lf 17114783987) (lf 747672309632122888) (lf 17114783987) (lf 17114783987))) (node (node (lf 88255274414891845003001860) (lf 116553870016547) (lf 1153055660998295662) (lf 88255274414891845003001860)) (node (lf 516147) (lf 900825483422728232) (lf 516147) (lf 516147)) (node (lf 1810643) (lf 16845684774) (lf 1810643) (lf 1810643)) (node (lf 3350935) (lf 135249460641806) (lf 3350935) (lf 3350935)))) (node (node (node (lf 11208351879) (lf 3195205) (lf 96768163708966) (lf 11208351879)) (node (lf 130303739125925) (lf 95667712540696) (lf 130303739125925) (lf 130303739125925)) (node (lf 1728707) (lf 7822320307239519846454) (lf 1728707) (lf 1728707)) (node (lf 16443613413) (lf 1130534360165761072) (lf 16443613413) (lf 16443613413))) (node (node (lf 14161191059) (lf 3391869) (lf 6789149506826970382372) (lf 14161191059)) (node (lf 105564995961004) (lf 117659958689846) (lf 105564995961004) (lf 105564995961004)) (node (lf 59928820162573) (lf 698139315498287116) (lf 59928820162573) (lf 59928820162573)) (node (lf 139654017663206) (lf 1071984265065775208) (lf 139654017663206) (lf 139654017663206))) (node (node (lf 1677910025) (lf 864774695835664408) (lf 1153029268558086192) (lf 1677910025)) (node (lf 101717107957927) (lf 7896125281440327368728) (lf 101717107957927) (lf 101717107957927)) (node (lf 7852433429) (lf 1130494775867523092) (lf 7852433429) (lf 7852433429)) (node (lf 17249001657) (lf 7674674271766769500168) (lf 17249001657) (lf 17249001657))) (node (node (lf 88858040197222780681601030) (lf 918841537910636588) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 1400987) (lf 7084333445201925619756) (lf 1400987) (lf 1400987)) (node (lf 6510321741) (lf 16846274670) (lf 6510321741) (lf 6510321741)) (node (lf 3178773) (lf 9932685332) (lf 3178773) (lf 3178773)))))) (node (node (node (node (node (lf 155653) (lf 3326231) (lf 17181081620) (lf 155653)) (node (lf 100617059360903) (lf 1144008874291871788) (lf 100617059360903) (lf 100617059360903)) (node (lf 4362575925) (lf 7379508371979579588652) (lf 4362575925) (lf 4362575925)) (node (lf 6241820701) (lf 2097307) (lf 6241820701) (lf 6241820701))) (node (node (lf 9740061028098481635332) (lf 3162439) (lf 127554489745446) (lf 9740061028098481635332)) (node (lf 130304812916909) (lf 112160387203096) (lf 130304812916909) (lf 130304812916909)) (node (lf 97926681115943860034904130) (lf 9371900852629469298742) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 15369543845) (lf 140754334122032) (lf 15369543845) (lf 15369543845))) (node (node (lf 1220629) (lf 3539325) (lf 9002758795676143108132) (lf 1220629)) (node (lf 12282405043) (lf 116561118134336) (lf 12282405043) (lf 12282405043)) (node (lf 100344827939109294114947084) (lf 738675560435449868) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 1144045712696983726) (lf 140754334580840) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 3825410057) (lf 918817891968114712) (lf 8560226095687728234544) (lf 3825410057)) (node (lf 101717107859607) (lf 783712100156768284) (lf 101717107859607) (lf 101717107859607)) (node (lf 134704470319253) (lf 882790749048438804) (lf 134704470319253) (lf 134704470319253)) (node (lf 17248886969) (lf 1153022668803866632) (lf 17248886969) (lf 17248886969)))) (node (node (node (lf 1597575) (lf 3260709) (lf 90170020102166) (lf 1597575)) (node (lf 57728185999399) (lf 918834384642531382) (lf 57728185999399) (lf 57728185999399)) (node (lf 864795044384964764) (lf 9371900847131911159852) (lf 864795044384964764) (lf 864795044384964764)) (node (lf 141302345474257) (lf 1071946881670430756) (lf 141302345474257) (lf 141302345474257))) (node (node (lf 2885787659) (lf 3178841) (lf 107764488110136) (lf 2885787659)) (node (lf 25841409253391) (lf 139648446742556) (lf 25841409253391) (lf 25841409253391)) (node (lf 8412670172895966150788) (lf 9371900862525073948744) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 16577847527) (lf 140749837656120) (lf 16577847527) (lf 16577847527))) (node (node (lf 117108525703317) (lf 11543085091) (lf 1107975676206039076) (lf 117108525703317)) (node (lf 64325255864341) (lf 123159664394326) (lf 64325255864341) (lf 64325255864341)) (node (lf 8707854109071898083468) (lf 1130533258238197772) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 7852679251) (lf 82472499068936) (lf 7852679251) (lf 7852679251))) (node (node (lf 1279072875734867980) (lf 900805692213452828) (lf 1153051259327840312) (lf 1279072875734867980)) (node (lf 35737953558581) (lf 9371846795140289593372) (lf 35737953558581) (lf 35737953558581)) (node (lf 65426780905495) (lf 10403102742) (lf 65426780905495) (lf 65426780905495)) (node (lf 210015244697662) (lf 1153049057083326472) (lf 210015244697662) (lf 210015244697662)))) (node (node (node (lf 4630683653) (lf 3359023) (lf 6494001593950499291158) (lf 4630683653)) (node (lf 90068884478223274941366282) (lf 963875879145463872) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 17114325175) (lf 7822320302841473335342) (lf 17114325175) (lf 17114325175)) (node (lf 1876163) (lf 936839992360697894) (lf 1876163) (lf 1876163))) (node (node (lf 112710479093893) (lf 3162467) (lf 17181474884) (lf 112710479093893)) (node (lf 131403519221903) (lf 109962706092076) (lf 131403519221903) (lf 131403519221903)) (node (lf 7047028805) (lf 1130493675550572552) (lf 7047028805) (lf 7047028805)) (node (lf 16040943787) (lf 140750642962500) (lf 16040943787) (lf 16040943787))) (node (node (lf 5838675991) (lf 13690830915) (lf 7674674288259443916838) (lf 5838675991)) (node (lf 134702591025301) (lf 6715389545532692463640) (lf 134702591025301) (lf 134702591025301)) (node (lf 663625) (lf 792718756098211854) (lf 663625) (lf 663625)) (node (lf 16443547861) (lf 6789140484234552836104) (lf 16443547861) (lf 16443547861))) (node (node (lf 417827) (lf 107214061027368) (lf 1107999865461932102) (lf 417827)) (node (lf 106115288719513) (lf 864790088797028392) (lf 106115288719513) (lf 106115288719513)) (node (lf 6510256153) (lf 1130531059885998102) (lf 6510256153) (lf 6510256153)) (node (lf 17248821441) (lf 8707691942095406694412) (lf 17248821441) (lf 17248821441)))) (node (node (node (lf 4764803079) (lf 3473723) (lf 96768029491236) (lf 4764803079)) (node (lf 59926672416781) (lf 1008922877850550356) (lf 59926672416781) (lf 59926672416781)) (node (lf 9445602264933595545776) (lf 7896107282434980642868) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 7047258149) (lf 882802294390292528) (lf 7047258149) (lf 7047258149))) (node (node (lf 95667109314694) (lf 3342709) (lf 17181769832) (lf 95667109314694)) (node (lf 3288719405) (lf 105565196386356) (lf 3288719405) (lf 3288719405)) (node (lf 630859) (lf 1130533257969762312) (lf 630859) (lf 630859)) (node (lf 1957999) (lf 1130531063778312272) (lf 1957999) (lf 1957999))) (node (node (lf 819738705199775878) (lf 17047249022) (lf 1153055656166457382) (lf 819738705199775878)) (node (lf 65424767508503) (lf 7379517368183718068248) (lf 65424767508503) (lf 65424767508503)) (node (lf 14430150867) (lf 1098963530759962638) (lf 14430150867) (lf 14430150867)) (node (lf 17114783927) (lf 1153012773199069192) (lf 17114783927) (lf 17114783927))) (node (node (lf 810742502000967812) (lf 123158389325864) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 1548467) (lf 963880277192015912) (lf 1548467) (lf 1548467)) (node (lf 1827019) (lf 13154607172) (lf 1827019) (lf 1827019)) (node (lf 3178761) (lf 1153022669206519822) (lf 3178761) (lf 3178761))))) (node (node (node (node (lf 548875) (lf 3473693) (lf 747678906701889556) (lf 548875)) (node (lf 1035927981531652258) (lf 900815593925050414) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 4094074925) (lf 9371756731943835041836) (lf 4094074925) (lf 4094074925)) (node (lf 15101305045) (lf 792723704772952100) (lf 15101305045) (lf 15101305045))) (node (node (lf 9740205152083657170950) (lf 3342663) (lf 135251071254566) (lf 9740205152083657170950)) (node (lf 130303739076749) (lf 139648178307096) (lf 130303739076749) (lf 130303739076749)) (node (lf 97926681115943859833552900) (lf 7896107289032050409536) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 7986815079) (lf 138001057890360) (lf 7986815079) (lf 7986815079))) (node (node (lf 46732801155093) (lf 3441023) (lf 8707655926492527198244) (lf 46732801155093)) (node (lf 16308953267) (lf 112163608428616) (lf 16308953267) (lf 16308953267)) (node (lf 130305886871749) (lf 792718755963994124) (lf 130305886871749) (lf 130305886871749)) (node (lf 7449944145) (lf 1099009161364930670) (lf 7449944145) (lf 7449944145))) (node (node (lf 101715094446217) (lf 1144003925751349272) (lf 882806686732550200) (lf 101715094446217)) (node (lf 135801968418983) (lf 954848888546983964) (lf 135801968418983) (lf 135801968418983)) (node (lf 1098999269653364932) (lf 936833944576983060) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 140753999036600) (lf 8707745983091911983112) (lf 140753999036600) (lf 140753999036600)))) (node (node (node (lf 1335443) (lf 3211559) (lf 10066903062) (lf 1335443)) (node (lf 57727649128485) (lf 963877534855512118) (lf 57727649128485) (lf 57727649128485)) (node (lf 532543) (lf 7822230230848925761582) (lf 532543) (lf 532543)) (node (lf 1153045214564942032) (lf 1107975678689460260) (lf 1153045214564942032) (lf 1153045214564942032))) (node (node (lf 9597722763) (lf 3342681) (lf 129754720993336) (lf 9597722763)) (node (lf 61026049777679) (lf 12214255656) (lf 61026049777679) (lf 61026049777679)) (node (lf 44535120453701) (lf 9371909876321398472788) (lf 44535120453701) (lf 44535120453701)) (node (lf 1908841) (lf 936856485035114564) (lf 1908841) (lf 1908841))) (node (node (lf 99516339626117) (lf 13087653934) (lf 9003074047650059616292) (lf 99516339626117)) (node (lf 93091568025198314593337364) (lf 6346382606463792283672) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 7449747471) (lf 1130537656284774412) (lf 7449747471) (lf 7449747471)) (node (lf 16443662515) (lf 91268592222216) (lf 16443662515) (lf 16443662515))) (node (node (lf 990878240020267148) (lf 954852741669879836) (lf 936856480001867844) (lf 990878240020267148)) (node (lf 35737953558553) (lf 900814488306286632) (lf 35737953558553) (lf 35737953558553)) (node (lf 122060220809366) (lf 747682760361295894) (lf 122060220809366) (lf 122060220809366)) (node (lf 141304358953151) (lf 7231790286609372577804) (lf 141304358953151) (lf 141304358953151)))) (node (node (node (lf 11074084997) (lf 3522863) (lf 792716002487304214) (lf 11074084997)) (node (lf 11745452171) (lf 954873077803057187) (lf 11745452171) (lf 11745452171)) (node (lf 11806208975238779568176) (lf 9371909855430677545006) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 1892547) (lf 1062940781927301158) (lf 1892547) (lf 1892547))) (node (node (lf 918820095354028164) (lf 3178857) (lf 16375513158) (lf 918820095354028164)) (node (lf 131404458746023) (lf 123156845821996) (lf 131404458746023) (lf 131404458746023)) (node (lf 5436416009) (lf 1130500272620437512) (lf 5436416009) (lf 5436416009)) (node (lf 7315742797) (lf 127553751547974) (lf 7315742797) (lf 7315742797))) (node (node (lf 47832446984211) (lf 14228676692) (lf 9002839861568947552294) (lf 47832446984211)) (node (lf 6936804533563976614036) (lf 7822194189957278826520) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 6510223437) (lf 882790748645785614) (lf 6510223437) (lf 6510223437)) (node (lf 1103514964915290292) (lf 8707601867903835865096) (lf 1103514964915290292) (lf 1103514964915290292))) (node (node (lf 1466531) (lf 100059182333987) (lf 1108013059601662022) (lf 1466531)) (node (lf 12953526453) (lf 963869282075574312) (lf 12953526453) (lf 12953526453)) (node (lf 12691792315561036808216) (lf 1098963531296833558) (lf 12691792315561036808216) (lf 12691792315561036808216)) (node (lf 3195139) (lf 90169483231246) (lf 3195139) (lf 3195139)))) (node (node (node (lf 2617434119) (lf 3375425) (lf 114360215797796) (lf 2617434119)) (node (lf 90673421184014633310388236) (lf 1144031964036055126) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 1153027620096901296) (lf 7896161325630509187124) (lf 1153027620096901296) (lf 1153027620096901296)) (node (lf 7852564549) (lf 936845489918836784) (lf 7852564549) (lf 7852564549))) (node (node (lf 11678113926) (lf 3277175) (lf 134156391448686) (lf 11678113926)) (node (lf 35737416605737) (lf 117659824472116) (lf 35737416605737) (lf 35737416605737)) (node (lf 13758980235) (lf 1130537656016338952) (lf 13758980235) (lf 13758980235)) (node (lf 1040495) (lf 1130534362313244752) (lf 1040495) (lf 1040495))) (node (node (lf 963870386017198214) (lf 774702701744513048) (lf 8560118009296671146032) (lf 963870386017198214)) (node (lf 65424633159703) (lf 7527136356769936703512) (lf 65424633159703) (lf 65424633159703)) (node (lf 14430134419) (lf 698140415546802196) (lf 14430134419) (lf 14430134419)) (node (lf 140204310421687) (lf 7674638242969750470664) (lf 140204310421687) (lf 140204310421687))) (node (node (lf 8412526040113556504708) (lf 878297596391964716) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 1564851) (lf 1144026463994478632) (lf 1564851) (lf 1564851)) (node (lf 2056403) (lf 13959913552) (lf 2056403) (lf 2056403)) (node (lf 3326217) (lf 1153052356020912142) (lf 3326217) (lf 3326217))))) (node (node (node (node (lf 1106053) (lf 3408159) (lf 8707691946493453205524) (lf 1106053)) (node (lf 26940786663461) (lf 900818886352986164) (lf 26940786663461) (lf 26940786663461)) (node (lf 499757) (lf 9371810775139363586092) (lf 499757) (lf 499757)) (node (lf 14832803997) (lf 882795697320525860) (lf 14832803997) (lf 14832803997))) (node (node (lf 83572078723204) (lf 3490125) (lf 11811733552) (lf 83572078723204)) (node (lf 8707709976289488486540) (lf 98966515908636) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 125908377215173) (lf 9371864829330008408128) (lf 125908377215173) (lf 125908377215173)) (node (lf 7449927751) (lf 1130531062167699512) (lf 7449927751) (lf 7449927751))) (node (node (lf 86321931657363) (lf 10939990040) (lf 8560118002699601379364) (lf 86321931657363)) (node (lf 31339638579237) (lf 139651399532616) (lf 31339638579237) (lf 31339638579237)) (node (lf 130306155323533) (lf 882790748511567884) (lf 130306155323533) (lf 130306155323533)) (node (lf 7315726385) (lf 140754334629998) (lf 7315726385) (lf 7315726385))) (node (node (lf 828746454143238280) (lf 107212853018652) (lf 140749836959800) (lf 828746454143238280)) (node (lf 135801968320663) (lf 7379472334386467536924) (lf 135801968320663) (lf 135801968320663)) (node (lf 9003002017000365523092) (lf 1130533258775068692) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 2056427) (lf 1044909887320539144) (lf 2056427) (lf 2056427)))) (node (node (node (lf 872488965) (lf 3326247) (lf 134150485868566) (lf 872488965)) (node (lf 31339370061833) (lf 1144014369366499382) (lf 31339370061833) (lf 31339370061833)) (node (lf 8523341879) (lf 7822239238048180518958) (lf 8523341879) (lf 8523341879)) (node (lf 942181) (lf 792724804284579878) (lf 942181) (lf 942181))) (node (node (lf 7453250302387237781643) (lf 3490139) (lf 17181376568) (lf 7453250302387237781643)) (node (lf 91277957943850287122137102) (lf 14227767336) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 5436416071) (lf 1130481580922486792) (lf 5436416071) (lf 5436416071)) (node (lf 15638241481) (lf 1062957274601717828) (lf 15638241481) (lf 15638241481))) (node (node (lf 6641530511650192507012) (lf 12885426211) (lf 6789194543922755797030) (lf 6641530511650192507012)) (node (lf 134702591025331) (lf 819738698689347608) (lf 134702591025331) (lf 134702591025331)) (node (lf 1504262754050588742) (lf 698140415144149006) (lf 1504262754050588742) (lf 1504262754050588742)) (node (lf 9224480056519836713138) (lf 114358336749576) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 4228046863) (lf 963856087936163868) (lf 1098986069003124804) (lf 4228046863)) (node (lf 31339638497305) (lf 1144008871808172072) (lf 31339638497305) (lf 31339638497305)) (node (lf 1108007568553951382) (lf 828747553654112278) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 9445881521099734106334) (lf 96766418878476) (lf 9445881521099734106334) (lf 9445881521099734106334)))) (node (node (node (lf 13221601413) (lf 3359031) (lf 8560117995003019984918) (lf 13221601413)) (node (lf 1417261) (lf 1144024264971190339) (lf 1417261) (lf 1417261)) (node (lf 1441187618913452080) (lf 7896026217641687826484) (lf 1441187618913452080) (lf 1441187618913452080)) (node (lf 1925283) (lf 1098969578946330662) (lf 1925283) (lf 1925283))) (node (node (lf 918828892453707908) (lf 3285391) (lf 129756331606096) (lf 918828892453707908)) (node (lf 8781505959783715651750) (lf 105564793733166) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 114912455598217) (lf 1130511267736879112) (lf 114912455598217) (lf 114912455598217)) (node (lf 7315497005) (lf 130852286480454) (lf 7315497005) (lf 7315497005))) (node (node (lf 84023517546404981246148614) (lf 14362894422) (lf 1044926379994955814) (lf 84023517546404981246148614)) (node (lf 9002857884217955877012) (lf 7084333434206809341976) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 14027423944) (lf 936833944174329870) (lf 14027423944) (lf 14027423944)) (node (lf 69826975031351) (lf 6494001586253917896712) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 88253503491431971867082756) (lf 109964249595944) (lf 1153055658985029712) (lf 88253503491431971867082756)) (node (lf 516157) (lf 918834384642424872) (lf 516157) (lf 516157)) (node (lf 761931) (lf 11007123492) (lf 761931) (lf 761931)) (node (lf 3293443) (lf 9530032142) (lf 3293443) (lf 3293443)))) (node (node (node (lf 10134560903) (lf 3522881) (lf 134151425392676) (lf 10134560903)) (node (lf 97318390292621) (lf 85772107743256) (lf 97318390292621) (lf 97318390292621)) (node (lf 680003) (lf 7822284278442500816950) (lf 680003) (lf 680003)) (node (lf 16443580645) (lf 1062946279485440048) (lf 16443580645) (lf 16443580645))) (node (node (lf 10109185075051545919507) (lf 3187075) (lf 17181868148) (lf 10109185075051545919507)) (node (lf 106114751783085) (lf 109963377180726) (lf 106114751783085) (lf 106114751783085)) (node (lf 42336231399437) (lf 140754333794312) (lf 42336231399437) (lf 42336231399437)) (node (lf 8523735087) (lf 140754334384208) (lf 8523735087) (lf 8523735087))) (node (node (lf 31337759301653) (lf 810737553325326360) (lf 1153022671488221232) (lf 31337759301653)) (node (lf 93696104703966975552176150) (lf 7822320290746845429784) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 7852433491) (lf 738675560972320788) (lf 7852433491) (lf 7852433491)) (node (lf 16577896681) (lf 1153018270757289992) (lf 16577896681) (lf 16577896681))) (node (node (lf 56628003282983) (lf 864785697394393132) (lf 56628003282983) (lf 56628003282983)) (node (lf 1466539) (lf 1008923970718318632) (lf 1466539) (lf 1466539)) (node (lf 9224371956932425629850) (lf 15838961772) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 3244301) (lf 96766955749396) (lf 3244301) (lf 3244301))))) (node (node (node (node (lf 1597573) (lf 3522847) (lf 1062930883168223252) (lf 1597573)) (node (lf 31339370061863) (lf 1008913530995081268) (lf 31339370061863) (lf 31339370061863)) (node (lf 12953559197) (lf 8265042159511796252716) (lf 12953559197) (lf 12953559197)) (node (lf 17114587351) (lf 1044925283906158628) (lf 17114587351) (lf 17114587351))) (node (node (lf 109961364447366) (lf 3539279) (lf 130853695766576) (lf 109961364447366)) (node (lf 26941189349415) (lf 112160655638556) (lf 26941189349415) (lf 26941189349415)) (node (lf 8412670172896167502018) (lf 8265105220901695832128) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 6912794663) (lf 1098979474550980664) (lf 6912794663) (lf 6912794663))) (node (node (lf 117108525670547) (lf 10469531676) (lf 1153022670682914852) (lf 117108525670547)) (node (lf 64324987412501) (lf 139651667968076) (lf 64324987412501) (lf 64324987412501)) (node (lf 8117504253868195217548) (lf 1130517865075179532) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 1657385143260282928) (lf 140754334695542) (lf 1657385143260282928) (lf 1657385143260282928))) (node (node (lf 1269907) (lf 819744752848519196) (lf 8707908139066776682552) (lf 1269907)) (node (lf 9076626847213796245654) (lf 7822203199355556839452) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 7986667591) (lf 1130537656821645332) (lf 7986667591) (lf 7986667591)) (node (lf 208914457788476) (lf 8560226073697495678984) (lf 208914457788476) (lf 208914457788476)))) (node (node (node (lf 1409392645) (lf 3375405) (lf 6789140491931134230550) (lf 1409392645)) (node (lf 1400875) (lf 900827140743299136) (lf 1400875) (lf 1400875)) (node (lf 12953575607) (lf 7527136368864564609070) (lf 12953575607) (lf 12953575607)) (node (lf 106994141370981130044981282) (lf 882796796832153638) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 95118293049483) (lf 3408225) (lf 129755526299716) (lf 95118293049483)) (node (lf 97318524477583) (lf 95669054717996) (lf 97318524477583) (lf 97318524477583)) (node (lf 57729259986953) (lf 1130485978969063432) (lf 57729259986953) (lf 57729259986953)) (node (lf 16040960235) (lf 1098986071620747332) (lf 16040960235) (lf 16040960235))) (node (node (lf 7822230220957683957892) (lf 13422362659) (lf 8707655927592038826022) (lf 7822230220957683957892)) (node (lf 103916265447573) (lf 963853888912687128) (lf 103916265447573) (lf 103916265447573)) (node (lf 5436448841) (lf 738675560569667598) (lf 5436448841) (lf 5436448841)) (node (lf 7852433461) (lf 135249057988616) (lf 7852433461) (lf 7852433461))) (node (node (lf 157234323701774) (lf 1144000075715338268) (lf 8781713136357328388164) (lf 157234323701774)) (node (lf 11511056563710483300376) (lf 954858784151683112) (lf 11511056563710483300376) (lf 11511056563710483300376)) (node (lf 6510272585) (lf 85222218055702) (lf 6510272585) (lf 6510272585)) (node (lf 9408965512754617893054) (lf 129751768203276) (lf 9408965512754617893054) (lf 9408965512754617893054)))) (node (node (node (lf 1105927) (lf 3277113) (lf 1044917583901933590) (lf 1105927)) (node (lf 59926403964941) (lf 1144026463994478659) (lf 59926403964941) (lf 59926403964941)) (node (lf 141300197728441) (lf 7527136372163099492404) (lf 141300197728441) (lf 141300197728441)) (node (lf 1876069) (lf 140748629696550) (lf 1876069) (lf 1876069))) (node (node (lf 3154239499) (lf 3482023) (lf 17181573200) (lf 3154239499)) (node (lf 8781505959233624260750) (lf 117659421818926) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 114362699776136) (lf 1130517864806744072) (lf 114362699776136) (lf 114362699776136)) (node (lf 130307833233580) (lf 135250333057094) (lf 130307833233580) (lf 130307833233580))) (node (node (lf 118207768879239) (lf 15033983072) (lf 1153049059096592422) (lf 118207768879239)) (node (lf 31339772796951) (lf 6715425574329711493144) (lf 31339772796951) (lf 31339772796951)) (node (lf 1728595) (lf 1062934733740933134) (lf 1728595) (lf 1728595)) (node (lf 16577880279) (lf 7674593206973476683784) (lf 16577880279) (lf 16577880279))) (node (node (lf 88255274414894044026257412) (lf 116559171977256) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 516139) (lf 954868679756480552) (lf 516139) (lf 516139)) (node (lf 1810635) (lf 11812429872) (lf 1810635) (lf 1810635)) (node (lf 3482023) (lf 17181032462) (lf 3482023) (lf 3482023)))) (node (node (node (lf 11208417415) (lf 3227973) (lf 101166210285606) (lf 11208417415)) (node (lf 103915728511141) (lf 98966247473176) (lf 103915728511141) (lf 103915728511141)) (node (lf 1613893) (lf 7896107283534492270646) (lf 1613893) (lf 1613893)) (node (lf 15906676933) (lf 1130537658700693552) (lf 15906676933) (lf 15906676933))) (node (node (lf 12013723795) (lf 3416479) (lf 7231871364596804927524) (lf 12013723795)) (node (lf 12886352046) (lf 123157516910646) (lf 12886352046) (lf 12886352046)) (node (lf 51132458639373) (lf 1130484879725854732) (lf 51132458639373) (lf 51132458639373)) (node (lf 1144045712696983726) (lf 1130534363923857512) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 3825410071) (lf 900809545872900120) (lf 936845484885590064) (lf 3825410071)) (node (lf 101717107957911) (lf 8265060162915189489688) (lf 101717107957911) (lf 101717107957911)) (node (lf 64327135043605) (lf 792718756500865044) (lf 64327135043605) (lf 64327135043605)) (node (lf 16577798329) (lf 8560117987306438590472) (lf 16577798329) (lf 16577798329))) (node (node (lf 88859811120685952419553314) (lf 954857689941966892) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 2056363) (lf 7379481350381815316524) (lf 2056363) (lf 2056363)) (node (lf 794717) (lf 16375832692) (lf 794717) (lf 794717)) (node (lf 3195157) (lf 129752305074196) (lf 3195157) (lf 3195157)))))) (node (node (node (node (node (lf 90119) (lf 3375389) (lf 738671707447132180) (lf 90119)) (node (lf 127005875364007) (lf 810743601377476654) (lf 127005875364007) (lf 127005875364007)) (node (lf 4362575917) (lf 7527082324569524437036) (lf 4362575917) (lf 4362575917)) (node (lf 761933) (lf 2097403) (lf 761933) (lf 761933))) (node (node (lf 9740205143286557491204) (lf 3211591) (lf 129753513033766) (lf 9740205143286557491204)) (node (lf 130304007577741) (lf 116558433779736) (lf 130304007577741) (lf 130304007577741)) (node (lf 97926090784102505085681668) (lf 9371909859828724056118) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 9003074085041038983332) (lf 882806692436803640) (lf 9003074085041038983332) (lf 9003074085041038983332))) (node (node (lf 29139004465171) (lf 3359103) (lf 1153012775078117412) (lf 29139004465171)) (node (lf 12148170899) (lf 117660629778496) (lf 12148170899) (lf 12148170899)) (node (lf 100344827939109294114897932) (lf 1130493675819008012) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 7449976937) (lf 1071986464089030764) (lf 7449976937) (lf 7449976937))) (node (node (lf 84122774184073) (lf 954852741401444376) (lf 8707908134668730171440) (lf 84122774184073)) (node (lf 135802102669479) (lf 864776894657396764) (lf 135802102669479) (lf 135802102669479)) (node (lf 134705007206597) (lf 1130511268542185492) (lf 134705007206597) (lf 134705007206597)) (node (lf 140753999134952) (lf 882780298453483528) (lf 140753999134952) (lf 140753999134952)))) (node (node (node (lf 1204363) (lf 3309861) (lf 96767089967126) (lf 1204363)) (node (lf 57727112241161) (lf 954863187500105782) (lf 57727112241161) (lf 57727112241161)) (node (lf 1564735) (lf 9371909854331165917228) (lf 1564735) (lf 1564735)) (node (lf 1153045214564942032) (lf 1130534359360454692) (lf 1153045214564942032) (lf 1153045214564942032))) (node (node (lf 2885804043) (lf 3211609) (lf 12348604472) (lf 2885804043)) (node (lf 61026049810471) (lf 11543085096) (lf 61026049810471) (lf 61026049810471)) (node (lf 5839069255) (lf 8265105225299742343240) (lf 5839069255) (lf 5839069255)) (node (lf 16040911015) (lf 140754334187576) (lf 16040911015) (lf 16040911015))) (node (node (lf 99516071190661) (lf 11544059948) (lf 140748494782500) (lf 99516071190661)) (node (lf 64324987297813) (lf 139652339056726) (lf 64324987297813) (lf 64324987297813)) (node (lf 5436432399) (lf 1071941932861472780) (lf 5436432399) (lf 5436432399)) (node (lf 7986896979) (lf 6789077433839769534472) (lf 7986896979) (lf 7986896979))) (node (node (lf 10478164998020038557708) (lf 900827138327379996) (lf 9076870042139403075640) (lf 10478164998020038557708)) (node (lf 31339772813353) (lf 783720896249823272) (lf 31339772813353) (lf 31339772813353)) (node (lf 12618104419007622332438) (lf 16845553686) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 210015244632126) (lf 1153051256106614792) (lf 210015244632126) (lf 210015244632126)))) (node (node (node (lf 4630814725) (lf 3408175) (lf 6789149499130388987926) (lf 4630814725)) (node (lf 11745468587) (lf 1008913531800387648) (lf 11745468587) (lf 11745468587)) (node (lf 17114325167) (lf 9371846805035894243374) (lf 17114325167) (lf 17114325167)) (node (lf 1876131) (lf 1130517866820010022) (lf 1876131) (lf 1876131))) (node (node (lf 112711552835717) (lf 3195235) (lf 13959299142) (lf 112711552835717)) (node (lf 96218744414351) (lf 112161729380396) (lf 96218744414351) (lf 96218744414351)) (node (lf 4899512329) (lf 747682759421771784) (lf 4899512329) (lf 4899512329)) (node (lf 9224444023324234301610) (lf 140754334285892) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 47832447000599) (lf 13691805772) (lf 8560118003799113007142) (lf 47832447000599)) (node (lf 103915996881045) (lf 7084324427007554584600) (lf 103915996881045) (lf 103915996881045)) (node (lf 794705) (lf 1130500273023090702) (lf 794705) (lf 794705)) (node (lf 16443547829) (lf 7231862342004387381256) (lf 16443547829) (lf 16443547829))) (node (node (lf 1351843) (lf 98966985670696) (lf 140751447654470) (lf 1351843)) (node (lf 12953526455) (lf 900818886352863272) (lf 12953526455) (lf 12953526455)) (node (lf 5704851481) (lf 1130533258909286422) (lf 5704851481) (lf 5704851481)) (node (lf 141304291655872) (lf 8781713105571002810380) (lf 141304291655872) (lf 141304291655872)))) (node (node (node (lf 1543626759) (lf 3506491) (lf 101166076067876) (lf 1543626759)) (node (lf 59926403915789) (lf 1144030864524427348) (lf 59926403915789) (lf 59926403915789)) (node (lf 1153027620231151800) (lf 9371846808334429126708) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 7852630117) (lf 1130511270421233712) (lf 7852630117) (lf 7852630117))) (node (node (lf 9597698182) (lf 3162487) (lf 130857722298476) (lf 9597698182)) (node (lf 35737416622121) (lf 109963242962996) (lf 35737416622121) (lf 35737416622121)) (node (lf 876619) (lf 1071941932593037320) (lf 876619) (lf 876619)) (node (lf 8523735147) (lf 1062963871671484496) (lf 8523735147) (lf 8523735147))) (node (node (lf 963853893275631750) (lf 734172511369134104) (lf 7231952435987167510576) (lf 963853893275631750)) (node (lf 30239992635415) (lf 7527091320773662916632) (lf 30239992635415) (lf 30239992635415)) (node (lf 16309199059) (lf 1107970730014720014) (lf 16309199059) (lf 16309199059)) (node (lf 16577781975) (lf 6789194527430081380360) (lf 16577781975) (lf 16577781975))) (node (node (lf 1026919682631049378) (lf 139648916504616) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 1548459) (lf 1144024264971190312) (lf 1548459) (lf 1548459)) (node (lf 2056415) (lf 16845930564) (lf 2056415) (lf 2056415)) (node (lf 3211529) (lf 1153029266276384782) (lf 3211529) (lf 3211529))))) (node (node (node (node (lf 286739) (lf 3490077) (lf 6789194534027151147028) (lf 286739)) (node (lf 1035923583015338118) (lf 1008901984982138926) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 4094074909) (lf 9371765739143089799212) (lf 4094074909) (lf 4094074909)) (node (lf 15101305037) (lf 1130500274499485732) (lf 15101305037) (lf 15101305037))) (node (node (lf 9740205152083657170948) (lf 3375437) (lf 17181229094) (lf 9740205152083657170948)) (node (lf 6936768500368374268044) (lf 10469310492) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 117111747322053) (lf 8265042170506912530496) (lf 117111747322053) (lf 117111747322053)) (node (lf 7047274567) (lf 936849887965347896) (lf 7047274567) (lf 7047274567))) (node (node (lf 29139004465157) (lf 3473791) (lf 8781442902787499622436) (lf 29139004465157)) (node (lf 16308920467) (lf 116561655005256) (lf 16308920467) (lf 16308920467)) (node (lf 121510062301381) (lf 1130500272888872972) (lf 121510062301381) (lf 121510062301381)) (node (lf 7449944113) (lf 1130537662861443182) (lf 7449944113) (lf 7449944113))) (node (node (lf 828746454143238280) (lf 1143997876692082712) (lf 1153029269094957112) (lf 828746454143238280)) (node (lf 135801968418967) (lf 963856087935942684) (lf 135801968418967) (lf 135801968418967)) (node (lf 990909030104334484) (lf 1130517865612050452) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 140753864818872) (lf 8781532959386884407304) (lf 140753864818872) (lf 140753864818872)))) (node (node (node (lf 1597587) (lf 3227943) (lf 114359276273686) (lf 1597587)) (node (lf 31338833158153) (lf 1008906383028650038) (lf 31338833158153) (lf 31338833158153)) (node (lf 8523358271) (lf 7084369475098456277038) (lf 8523358271) (lf 8523358271)) (node (lf 140752589668560) (lf 1130538757407031332) (lf 140752589668560) (lf 140752589668560))) (node (node (lf 11476770955) (lf 3359067) (lf 130854232637496) (lf 11476770955)) (node (lf 91277957943850287122169894) (lf 12885426216) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 4899528773) (lf 698134917183275016) (lf 4899528773) (lf 4899528773)) (node (lf 7047028777) (lf 1130517868833275972) (lf 7047028777) (lf 7047028777))) (node (node (lf 117108525670533) (lf 12080930868) (lf 1153051257985663012) (lf 117108525670533)) (node (lf 93091568025196665124454420) (lf 7084252369413516525592) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 5033746447) (lf 1107970729880502284) (lf 5033746447) (lf 5033746447)) (node (lf 16577880275) (lf 101164197019656) (lf 16577880275) (lf 16577880275))) (node (node (lf 990895282651873428) (lf 954870333855924252) (lf 1044942872669372484) (lf 990895282651873428)) (node (lf 31339772715033) (lf 918828887084204072) (lf 31339772715033) (lf 31339772715033)) (node (lf 1108007568553951382) (lf 1130494776001740822) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 141304358887647) (lf 8707529812508821061644) (lf 141304358887647) (lf 141304358887647)))) (node (node (node (lf 13221568645) (lf 3375413) (lf 8707655918795945803798) (lf 13221568645)) (node (lf 15772016811) (lf 954873085252239432) (lf 15772016811) (lf 15772016811)) (node (lf 1441187619047702584) (lf 7084369478396991160372) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 1892515) (lf 1130533259983028262) (lf 1892515) (lf 1892515))) (node (node (lf 918828891447050372) (lf 3211625) (lf 16509747270) (lf 918828891447050372)) (node (lf 131403384938639) (lf 139649520484396) (lf 131403384938639) (lf 131403384938639)) (node (lf 57729796874249) (lf 828747552714588168) (lf 57729796874249) (lf 57729796874249)) (node (lf 893005) (lf 138004279394374) (lf 893005) (lf 893005))) (node (node (lf 3691175943) (lf 14362001443) (lf 1153022670817132582) (lf 3691175943)) (node (lf 9002857885867424759972) (lf 7895981166252251250712) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 6510223433) (lf 1130511268139532302) (lf 6510223433) (lf 6510223433)) (node (lf 2023543) (lf 8781388844198808289288) (lf 2023543) (lf 2023543))) (node (node (lf 1351717) (lf 100066497314856) (lf 140753326932038) (lf 1351717)) (node (lf 12416622745) (lf 1144013269854748712) (lf 12416622745) (lf 12416622745)) (node (lf 1549285556453179416) (lf 1130537656955863062) (lf 1549285556453179416) (lf 1549285556453179416)) (node (lf 3219847) (lf 91268994875406) (lf 3219847) (lf 3219847)))) (node (node (node (lf 4764917767) (lf 3408193) (lf 127554355527716) (lf 4764917767)) (node (lf 90673421238059478307651596) (lf 1144031961552699459) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 565315) (lf 8265096207105371308084) (lf 565315) (lf 565315)) (node (lf 7852564517) (lf 1130517867491098672) (lf 7852564517) (lf 7852564517))) (node (node (lf 95667109314694) (lf 3309943) (lf 135255903092846) (lf 95667109314694)) (node (lf 3288703017) (lf 123157382692916) (lf 3288703017) (lf 3288703017)) (node (lf 15772246155) (lf 1107970729612066824) (lf 15772246155) (lf 15772246155)) (node (lf 8523735087) (lf 1130537660848177232) (lf 8523735087) (lf 8523735087))) (node (node (lf 963870385950048390) (lf 774708756306296856) (lf 8707691961886615994416) (lf 963870385950048390)) (node (lf 93694038668630720082395158) (lf 7822284261949826400280) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 8929188018558074372242) (lf 1130485979774369812) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 140204310192311) (lf 8560081958509419560968) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 1368103) (lf 810742501865848876) (lf 1368103) (lf 1368103)) (node (lf 1564843) (lf 963886874261880872) (lf 1564843) (lf 1564843)) (node (lf 1728667) (lf 16846028880) (lf 1728667) (lf 1728667)) (node (lf 3457291) (lf 82473304375316) (lf 3457291) (lf 3457291))))) (node (node (node (node (lf 1138821) (lf 3440927) (lf 9076626827968315326484) (lf 1138821)) (node (lf 31338833174565) (lf 900827139937992756) (lf 31338833174565) (lf 31338833174565)) (node (lf 499741) (lf 7527172396562072010796) (lf 499741) (lf 499741)) (node (lf 14832738461) (lf 1130511269615927332) (lf 14832738461) (lf 14832738461))) (node (node (lf 900803497552822404) (lf 3539277) (lf 114361021104176) (lf 900803497552822404)) (node (lf 8707709974640019669132) (lf 100066027552796) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 117111478853765) (lf 7896161332227578953792) (lf 117111478853765) (lf 117111478853765)) (node (lf 7449927719) (lf 1130533261190987832) (lf 7449927719) (lf 7449927719))) (node (node (lf 99516071190675) (lf 13087473688) (lf 8707691955289546227748) (lf 99516071190675)) (node (lf 64325255864371) (lf 116561923440716) (lf 64325255864371) (lf 64325255864371)) (node (lf 130306960629957) (lf 85221546967052) (lf 130306960629957) (lf 130306960629957)) (node (lf 7315529777) (lf 1130538762775740532) (lf 7315529777) (lf 7315529777))) (node (node (lf 101165338640520) (lf 774708756574732316) (lf 8560226100085774745656) (lf 101165338640520)) (node (lf 7010591510958326464662) (lf 7895981168451274506268) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1098999269653250196) (lf 1071941933398343700) (lf 1098999269653250196) (lf 1098999269653250196)) (node (lf 208914994790492) (lf 1062924286098456584) (lf 208914994790492) (lf 208914994790492)))) (node (node (node (lf 1409359877) (lf 3162411) (lf 135249997512726) (lf 1409359877)) (node (lf 57728186064937) (lf 1144021519950659638) (lf 57728186064937) (lf 57728186064937)) (node (lf 516143) (lf 7896026214343152943150) (lf 516143) (lf 516143)) (node (lf 942183) (lf 1130500274633703462) (lf 942183) (lf 942183))) (node (node (lf 1155085) (lf 3539291) (lf 13153910852) (lf 1155085)) (node (lf 91277957943849737030778894) (lf 14362001448) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 57729796874311) (lf 698139315229851656) (lf 57729796874311) (lf 57729796874311)) (node (lf 128108541542600) (lf 1130533261996294212) (lf 128108541542600) (lf 128108541542600))) (node (node (lf 7822122132367603810436) (lf 12886237248) (lf 7231916401692590342182) (lf 7822122132367603810436)) (node (lf 99517816152213) (lf 864774695634141208) (lf 99517816152213) (lf 99517816152213)) (node (lf 1504262754050588686) (lf 1130485979371716622) (lf 1504262754050588686) (lf 1504262754050588686)) (node (lf 2007157) (lf 127552476479496) (lf 2007157) (lf 2007157))) (node (node (lf 157234323701774) (lf 963877533110681628) (lf 140750642266180) (lf 157234323701774)) (node (lf 35737953443865) (lf 810743593928343592) (lf 35737953443865) (lf 35737953443865)) (node (lf 6510272597) (lf 1130504671606538262) (lf 6510272597) (lf 6510272597)) (node (lf 9445881521099734106302) (lf 101164465455116) (lf 9445881521099734106302) (lf 9445881521099734106302)))) (node (node (node (lf 11074183301) (lf 3424567) (lf 8707691947592964833302) (lf 11074183301)) (node (lf 26941055131685) (lf 1144024269602144328) (lf 26941055131685) (lf 26941055131685)) (node (lf 106115691389105) (lf 8264961099116549947444) (lf 106115691389105) (lf 106115691389105)) (node (lf 1990851) (lf 1130537658029604902) (lf 1990851) (lf 1990851))) (node (node (lf 1171471) (lf 3375473) (lf 130855843250256) (lf 1171471)) (node (lf 8781442908838841073806) (lf 109962840309806) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 128106595131529) (lf 85221278531592) (lf 128106595131529) (lf 128106595131529)) (node (lf 130307900154029) (lf 138004682096710) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 100615582834835) (lf 15033172003) (lf 1071947978161831974) (lf 100615582834835)) (node (lf 9002857885867424645268) (lf 7527055291976643887128) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 15034097868) (lf 1130517865209397262) (lf 15034097868) (lf 15034097868)) (node (lf 13798732086116386390102) (lf 6789149491433807593480) (lf 13798732086116386390102) (lf 13798732086116386390102))) (node (node (lf 88255274414894044227608610) (lf 112155286634531) (lf 9003083094431732973676) (lf 88255274414894044227608610)) (node (lf 499763) (lf 963870381587218472) (lf 499763) (lf 499763)) (node (lf 190221686292554) (lf 16845668388) (lf 190221686292554) (lf 190221686292554)) (node (lf 3318163) (lf 114358739402766) (lf 3318163) (lf 3318163)))) (node (node (node (lf 11208302727) (lf 3547567) (lf 135250937036836) (lf 11208302727)) (node (lf 130304007577771) (lf 10200875032) (lf 130304007577771) (lf 130304007577771)) (node (lf 1614019) (lf 9371810780636921724982) (lf 1614019) (lf 1614019)) (node (lf 15638241477) (lf 1130533260654116912) (lf 15638241477) (lf 15638241477))) (node (node (lf 10134659219) (lf 3219847) (lf 17181884534) (lf 10134659219)) (node (lf 105564995961004) (lf 112162400469046) (lf 105564995961004) (lf 105564995961004)) (node (lf 59928820162629) (lf 698136016963354636) (lf 59928820162629) (lf 59928820162629)) (node (lf 140203773485231) (lf 1062977065811017832) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 1677910037) (lf 819744752580083736) (lf 882802288686039088) (lf 1677910037)) (node (lf 93696104730989123407757334) (lf 9371846792941266337816) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 7852433477) (lf 1130493676355878932) (lf 7852433477) (lf 7852433477)) (node (lf 16577896633) (lf 7231952413996934955016) (lf 16577896633) (lf 16577896633))) (node (node (lf 56628540153895) (lf 878307491996762156) (lf 56628540153895) (lf 56628540153895)) (node (lf 1466523) (lf 1144031961552699432) (lf 1466523) (lf 1466523)) (node (lf 1810525) (lf 16846258284) (lf 1810525) (lf 1810525)) (node (lf 3358995) (lf 101165002326036) (lf 3358995) (lf 3358995))))) (node (node (node (node (lf 1138823) (lf 3178789) (lf 1071938082557181972) (lf 1138823)) (node (lf 26940786663433) (lf 1144013272338382900) (lf 26940786663433) (lf 26940786663433)) (node (lf 12685058221) (lf 9371846803936382615596) (lf 12685058221) (lf 12685058221)) (node (lf 1843297) (lf 1130531060825522212) (lf 1843297) (lf 1843297))) (node (node (lf 109961364447364) (lf 3342675) (lf 134152230699056) (lf 109961364447364)) (node (lf 26941189316623) (lf 116558702215196) (lf 26941189316623) (lf 26941189316623)) (node (lf 7822338331541218279556) (lf 7822338331533634011208) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 16040927463) (lf 1130537659237564472) (lf 16040927463) (lf 16040927463))) (node (node (lf 117110136283283) (lf 13087506460) (lf 1153029267752779812) (lf 117110136283283)) (node (lf 33538930286629) (lf 117661971955796) (lf 33538930286629) (lf 33538930286629)) (node (lf 8707800064226900869260) (lf 1044920335097200652) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 1657385142991847472) (lf 81372987424776) (lf 1657385142991847472) (lf 1657385142991847472))) (node (node (lf 1269899) (lf 878301993364799516) (lf 8781695115361749106744) (lf 1269899)) (node (lf 9076653869361651826838) (lf 7822230220953321111580) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 5839052823) (lf 1107970730417373204) (lf 5839052823) (lf 5839052823)) (node (lf 1711431637323710524) (lf 8781587002582412951560) (lf 1711431637323710524) (lf 1711431637323710524)))) (node (node (node (lf 2483134469) (lf 3391789) (lf 738672806958759958) (lf 2483134469)) (node (lf 3154485291) (lf 918839882200670272) (lf 3154485291) (lf 3154485291)) (node (lf 12953575599) (lf 7822284274044454305838) (lf 12953575599) (lf 12953575599)) (node (lf 1892581) (lf 1130511269750145062) (lf 1892581) (lf 1892581))) (node (node (lf 112710479093899) (lf 3490145) (lf 130855037943876) (lf 112710479093899)) (node (lf 131403519221927) (lf 98967589650476) (lf 131403519221927) (lf 131403519221927)) (node (lf 5436416069) (lf 10402988040) (lf 5436416069) (lf 5436416069)) (node (lf 15906726091) (lf 1130537660042870852) (lf 15906726091) (lf 15906726091))) (node (node (lf 7822230220957885309060) (lf 13422362691) (lf 9076590809066900946982) (lf 7822230220957885309060)) (node (lf 134702859493557) (lf 1008889885857480728) (lf 134702859493557) (lf 134702859493557)) (node (lf 6510223437) (lf 1130493675953225742) (lf 6510223437) (lf 6510223437)) (node (lf 13724904574675183108148) (lf 17180983304) (lf 13724904574675183108148) (lf 13724904574675183108148))) (node (node (lf 303139) (lf 94568939094056) (lf 1153051260133146692) (lf 303139)) (node (lf 106115288719541) (lf 963865983540641832) (lf 106115288719541) (lf 106115288719541)) (node (lf 6510272537) (lf 137998776188950) (lf 6510272537) (lf 6510272537)) (node (lf 17249067233) (lf 130851279847436) (lf 17249067233) (lf 17249067233)))) (node (node (node (lf 1006706695) (lf 3309881) (lf 9076734915458884042774) (lf 1006706695)) (node (lf 33538393350181) (lf 1144026468625399884) (lf 33538393350181) (lf 33538393350181)) (node (lf 141300197728433) (lf 7822284277342989189172) (lf 141300197728433) (lf 141300197728433)) (node (lf 7315726437) (lf 140754334040102) (lf 7315726437) (lf 7315726437))) (node (node (lf 3154239495) (lf 3195253) (lf 129757942218856) (lf 3154239495)) (node (lf 1450033) (lf 123156980039726) (lf 1450033) (lf 1450033)) (node (lf 127556839309448) (lf 1044920334828765192) (lf 127556839309448) (lf 127556839309448)) (node (lf 1067481769849749676) (lf 138005219033158) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 118209782161559) (lf 17046683683) (lf 1153051258119880742) (lf 118209782161559)) (node (lf 34638441930791) (lf 7084360455804573614104) (lf 34638441930791) (lf 34638441930791)) (node (lf 5839167571) (lf 1130533258372415502) (lf 5839167571) (lf 5839167571)) (node (lf 16577880247) (lf 8560036922513145774088) (lf 16577880247) (lf 16577880247))) (node (node (lf 99517413499013) (lf 116561319460904) (lf 99517413499013) (lf 99517413499013)) (node (lf 417835) (lf 1144019866924613672) (lf 417835) (lf 417835)) (node (lf 2056413) (lf 16845766704) (lf 2056413) (lf 2056413)) (node (lf 3514795) (lf 8781388847497343172622) (lf 3514795) (lf 3514795)))) (node (node (node (lf 747680011046158471) (lf 3260741) (lf 107763280150566) (lf 747680011046158471)) (node (lf 97318390243469) (lf 100065759117336) (lf 97318390243469) (lf 97318390243469)) (node (lf 46734412161093) (lf 8265042165009354391606) (lf 46734412161093) (lf 46734412161093)) (node (lf 15906676901) (lf 1107982275759226928) (lf 15906676901) (lf 15906676901))) (node (node (lf 14161207443) (lf 3441021) (lf 747687702794911780) (lf 14161207443)) (node (lf 12886352044) (lf 139650191573046) (lf 12886352044) (lf 12886352044)) (node (lf 59928551661581) (lf 698140415009931276) (lf 59928551661581) (lf 59928551661581)) (node (lf 131407344877742) (lf 1130537662458789992) (lf 131407344877742) (lf 131407344877742))) (node (node (lf 31337759285257) (lf 900803493190197272) (lf 1044931877553094704) (lf 31337759285257)) (node (lf 135802102669491) (lf 9371864807339775852568) (lf 135802102669491) (lf 135802102669491)) (node (lf 102762974726246480931749908) (lf 1130500273425743892) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 17248985321) (lf 8707691939896383438856) (lf 17248985321) (lf 17248985321))) (node (node (lf 88859811084653856798556166) (lf 963864884028997667) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 2056347) (lf 7822203208151649861676) (lf 2056347) (lf 2056347)) (node (lf 6510321693) (lf 16846323828) (lf 6510321693) (lf 6510321693)) (node (lf 3277077) (lf 130851816718356) (lf 3277077) (lf 3277077)))))) (node (node (node (node (node (lf 155655) (lf 3391773) (lf 8707601874500905631764) (lf 155655)) (node (lf 127005338427527) (lf 819750800632234030) (lf 127005338427527) (lf 127005338427527)) (node (lf 4362575901) (lf 7822230229749414133804) (lf 4362575901) (lf 4362575901)) (node (lf 6241755165) (lf 747687708499165220) (lf 6241755165) (lf 6241755165))) (node (node (lf 9740205152082650513412) (lf 3260743) (lf 130853024677926) (lf 9740205152082650513412)) (node (lf 103915460010125) (lf 117657945423896) (lf 103915460010125) (lf 103915460010125)) (node (lf 97926681079912863791333380) (lf 7527172407557188288576) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1892455) (lf 1130511270958104632) (lf 1892455) (lf 1892455))) (node (node (lf 29139004497941) (lf 3383707) (lf 6789194542823244169252) (lf 29139004497941)) (node (lf 16308936883) (lf 123158187999296) (lf 16308936883) (lf 16308936883)) (node (lf 114912724082885) (lf 747682759690207244) (lf 114912724082885) (lf 114912724082885)) (node (lf 7449976913) (lf 1130534364192292972) (lf 7449976913) (lf 7449976913))) (node (node (lf 101715094462613) (lf 963859940656201752) (lf 8781713125362212110384) (lf 101715094462613)) (node (lf 135802102669463) (lf 900805692213231644) (lf 135802102669463) (lf 135802102669463)) (node (lf 121510330671253) (lf 85222083837972) (lf 121510330671253) (lf 121510330671253)) (node (lf 140753999134904) (lf 7674728314962298044424) (lf 140753999134904) (lf 140753999134904)))) (node (node (node (lf 1335435) (lf 3326245) (lf 101165136543766) (lf 1335435)) (node (lf 31339370061861) (lf 954870335600754742) (lf 31339370061861) (lf 31339370061861)) (node (lf 4362592311) (lf 7084360467899201519662) (lf 4362592311) (lf 4362592311)) (node (lf 123709958095056) (lf 1098968479434702884) (lf 123709958095056) (lf 123709958095056))) (node (node (lf 5033517067) (lf 3277145) (lf 114361557975096) (lf 5033517067)) (node (lf 61026049810447) (lf 11677319208) (lf 61026049810447) (lf 61026049810447)) (node (lf 98531217821732469624815622) (lf 9371909869724328706120) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 16577781927) (lf 107762541969476) (lf 16577781927) (lf 16577781927))) (node (node (lf 117108257235077) (lf 13087637548) (lf 8707908128071660404772) (lf 117108257235077)) (node (lf 93089501971846011145191444) (lf 139653010145376) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 7449747527) (lf 1130534357749841932) (lf 7449747527) (lf 7449747527)) (node (lf 16577896691) (lf 1153003977105915912) (lf 16577896691) (lf 16577896691))) (node (node (lf 103914386137229) (lf 918820090991370268) (lf 1153052358839484472) (lf 103914386137229)) (node (lf 31339772813337) (lf 810742494416699432) (lf 31339772813337) (lf 31339772813337)) (node (lf 135804116164759) (lf 738675561106538518) (lf 135804116164759) (lf 135804116164759)) (node (lf 1720444884563640382) (lf 9076870015751124008968) (lf 1720444884563640382) (lf 1720444884563640382)))) (node (node (node (lf 9463472261) (lf 3457327) (lf 8560036930209727168534) (lf 9463472261)) (node (lf 11611234443) (lf 1144019866924638272) (lf 11611234443) (lf 11611234443)) (node (lf 1581121) (lf 9371864819434403758126) (lf 1581121) (lf 1581121)) (node (lf 1925351) (lf 1044926383417786406) (lf 1925351) (lf 1925351))) (node (node (lf 112711552966797) (lf 3228003) (lf 15570108486) (lf 112711552966797)) (node (lf 131403384971431) (lf 116559775957036) (lf 131403384971431) (lf 131403384971431)) (node (lf 57729259970569) (lf 1130494775062216712) (lf 57729259970569) (lf 57729259970569)) (node (lf 1941613) (lf 114359611818054) (lf 1941613) (lf 1941613))) (node (node (lf 3691175955) (lf 14228414548) (lf 8707691956389057855526) (lf 3691175955)) (node (lf 134702859460757) (lf 7379472332187444281368) (lf 134702859460757) (lf 134702859460757)) (node (lf 53331750395977) (lf 828747553117241358) (lf 53331750395977) (lf 53331750395977)) (node (lf 16443416757) (lf 738665110377365512) (lf 16443416757) (lf 16443416757))) (node (node (lf 1368227) (lf 98960543219752) (lf 1071984262045827142) (lf 1368227)) (node (lf 12416639129) (lf 918833285130780712) (lf 12416639129) (lf 12416639129)) (node (lf 6510157849) (lf 1071941933532561430) (lf 6510157849) (lf 6510157849)) (node (lf 3162371) (lf 1153051256375050252) (lf 3162371) (lf 3162371)))) (node (node (node (lf 2617368583) (lf 3522875) (lf 107763145932836) (lf 2617368583)) (node (lf 90671650296583557193433100) (lf 1144030862041055299) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 1153027620231151792) (lf 7822338320538517733428) (lf 1153027620231151792) (lf 1153027620231151792)) (node (lf 7315693637) (lf 96767425691696) (lf 7315693637) (lf 7315693637))) (node (node (lf 95667109314694) (lf 3211639) (lf 135255768875116) (lf 95667109314694)) (node (lf 3288719401) (lf 112162266251316) (lf 3288719401) (lf 3288719401)) (node (lf 614411) (lf 1130534357481406472) (lf 614411) (lf 614411)) (node (lf 8523735143) (lf 1130533262801600592) (lf 8523735143) (lf 8523735143))) (node (node (lf 963870386017198226) (lf 702645109250031640) (lf 828759093157494832) (lf 963870386017198226)) (node (lf 65424633258007) (lf 7822239225953552613400) (lf 65424633258007) (lf 65424633258007)) (node (lf 14295916691) (lf 1130538755930636302) (lf 14295916691) (lf 14295916691)) (node (lf 16577781943) (lf 7231916385199915925512) (lf 16577781943) (lf 16577781943))) (node (node (lf 1026915284114751620) (lf 139651063988264) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 1548443) (lf 954875276826345512) (lf 1548443) (lf 1548443)) (node (lf 1826971) (lf 1269830) (lf 1826971) (lf 1826971)) (node (lf 3260681) (lf 1071934784022298638) (lf 3260681) (lf 3260681))))) (node (node (node (node (lf 548883) (lf 3522845) (lf 792714902975676436) (lf 548883)) (node (lf 1035927981061849222) (lf 1144009973803499566) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 499765) (lf 7822284272944942678060) (lf 499765) (lf 499765)) (node (lf 15101304989) (lf 828752501791981604) (lf 15101304989) (lf 15101304989))) (node (node (lf 110511187370119) (lf 3391821) (lf 101166881374256) (lf 110511187370119)) (node (lf 8707709976289488486564) (lf 94568469331996) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 125907840344261) (lf 9371846814931498893376) (lf 125907840344261) (lf 125907840344261)) (node (lf 7047274535) (lf 1130517868027969592) (lf 7047274535) (lf 7047274535))) (node (node (lf 46732801187861) (lf 3506559) (lf 7231952429390097743908) (lf 46732801187861)) (node (lf 8929043885775664726162) (lf 117661166649416) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 130306155323589) (lf 828747552983023628) (lf 130306155323589) (lf 130306155323589)) (node (lf 7449747505) (lf 1108016360619688046) (lf 7449747505) (lf 7449747505))) (node (node (lf 84122707067016) (lf 1144021517937393688) (lf 1044936275599605816) (lf 84122707067016)) (node (lf 105015642742935) (lf 6715389547731715719196) (lf 105015642742935) (lf 105015642742935)) (node (lf 1098999269653364884) (lf 1044920335634071572) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 2089211) (lf 1153029265873731592) (lf 2089211) (lf 2089211)))) (node (node (node (lf 7158066364012550996100) (lf 3260711) (lf 127553416003606) (lf 7158066364012550996100)) (node (lf 57728185999397) (lf 1008913531129298998) (lf 57728185999397) (lf 57728185999397)) (node (lf 4228309039) (lf 7379517380278345973806) (lf 4228309039) (lf 4228309039)) (node (lf 140752589652176) (lf 140748495478820) (lf 140752589652176) (lf 140752589652176))) (node (node (lf 13624254603) (lf 3391835) (lf 134152767569976) (lf 13624254603)) (node (lf 91277957880799342247591950) (lf 13422362664) (lf 91277957880799342247591950) (lf 91277957880799342247591950)) (node (lf 57729259987013) (lf 1130480481410842632) (lf 57729259987013) (lf 57729259987013)) (node (lf 13282128667113555558440) (lf 1044942876092203076) (lf 13282128667113555558440) (lf 13282128667113555558440))) (node (node (lf 117110136348821) (lf 12215148598) (lf 1153052357497307172) (lf 117110136348821)) (node (lf 101716973740197) (lf 7379400274593406222360) (lf 101716973740197) (lf 101716973740197)) (node (lf 7449698319) (lf 140747891376140) (lf 7449698319) (lf 7449698319)) (node (lf 16577880243) (lf 107761266884616) (lf 16577880243) (lf 16577880243))) (node (node (lf 990895282651873420) (lf 963856087935901724) (lf 1062957271447289924) (lf 990895282651873420)) (node (lf 35737953542185) (lf 954857684640038952) (lf 35737953542185) (lf 35737953542185)) (node (lf 135254360342678) (lf 792718756635082774) (lf 135254360342678) (lf 135254360342678)) (node (lf 141304358887615) (lf 8707538819708075819020) (lf 141304358887615) (lf 141304358887615)))) (node (node (node (lf 10000375941) (lf 3424565) (lf 9076590800270807924758) (lf 10000375941)) (node (lf 15771984011) (lf 1008916280780783688) (lf 15771984011) (lf 15771984011)) (node (lf 1441187619047702576) (lf 7379517383576880857140) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 1990891) (lf 1071947981182058534) (lf 1990891) (lf 1990891))) (node (node (lf 918828892453707914) (lf 3260777) (lf 2097222) (lf 918828892453707914)) (node (lf 131404458745999) (lf 98967723868206) (lf 131404458745999) (lf 131404458745999)) (node (lf 7047028745) (lf 1130504670667014152) (lf 7047028745) (lf 7047028745)) (node (lf 892973) (lf 129752774836294) (lf 892973) (lf 892973))) (node (node (lf 5838659591) (lf 14362632278) (lf 882796791127900198) (lf 5838659591)) (node (lf 9002857885867424759956) (lf 9371720692151699734552) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 123709085556937) (lf 85221681184782) (lf 123709085556937) (lf 123709085556937)) (node (lf 69826975260727) (lf 9002749773083725561864) (lf 69826975260727) (lf 69826975260727))) (node (node (lf 29140078370853) (lf 105564055535656) (lf 140753461166150) (lf 29140078370853)) (node (lf 12953526425) (lf 864791188308672552) (lf 12953526425) (lf 12953526425)) (node (lf 1549291054145536024) (lf 1107970730551590934) (lf 1549291054145536024) (lf 1549291054145536024)) (node (lf 3260675) (lf 96766553096206) (lf 3260675) (lf 3260675)))) (node (node (node (lf 4765048839) (lf 3473729) (lf 129753378816036) (lf 4765048839)) (node (lf 90673421238059478307602444) (lf 1144031966183538774) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 581699) (lf 9371900851529957670964) (lf 581699) (lf 581699)) (node (lf 6778560549) (lf 1044931880975925296) (lf 6778560549) (lf 6778560549))) (node (node (lf 1543675923) (lf 3342711) (lf 17181818990) (lf 1543675923)) (node (lf 4362477613) (lf 139650057355316) (lf 4362477613) (lf 4362477613)) (node (lf 1053954476615417994) (lf 1130538755527983112) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 909359) (lf 1130538760359821392) (lf 909359) (lf 909359))) (node (node (lf 1253401) (lf 774702703288090648) (lf 8781478938181588418608) (lf 1253401)) (node (lf 93696104730989123407855654) (lf 7896071238244798824472) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 1744981) (lf 10403086356) (lf 1744981) (lf 1744981)) (node (lf 9372058511608756486326) (lf 8707655911099364409352) (lf 9372058511608756486326) (lf 9372058511608756486326))) (node (node (lf 30239724216359) (lf 878300894926897196) (lf 30239724216359) (lf 30239724216359)) (node (lf 1564827) (lf 1008922871206674472) (lf 1564827) (lf 1564827)) (node (lf 2056395) (lf 15570526312) (lf 2056395) (lf 2056395)) (node (lf 3178765) (lf 6789077440436839301140) (lf 3178765) (lf 3178765))))) (node (node (node (node (lf 1204357) (lf 3473695) (lf 1153022669609173012) (lf 1204357)) (node (lf 22542605918217) (lf 963869282075697204) (lf 22542605918217) (lf 22542605918217)) (node (lf 12953559221) (lf 7822320301741961707564) (lf 12953559221) (lf 12953559221)) (node (lf 15101321431) (lf 90170355925028) (lf 15101321431) (lf 15101321431))) (node (node (lf 109960357789828) (lf 3408207) (lf 127555160834096) (lf 109960357789828)) (node (lf 8707709976289488437388) (lf 105563585773596) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 125908377247941) (lf 8265096213702441074752) (lf 125908377247941) (lf 125908377247941)) (node (lf 7986798663) (lf 1071957876786708536) (lf 7986798663) (lf 7986798663))) (node (node (lf 117108257235091) (lf 10469269532) (lf 8781478931584518651940) (lf 117108257235091)) (node (lf 29140480991253) (lf 117661435084876) (lf 29140480991253) (lf 29140480991253)) (node (lf 130305886822541) (lf 137998105100300) (lf 130305886822541) (lf 130305886822541)) (node (lf 7047094321) (lf 140754334679156) (lf 7047094321) (lf 7047094321))) (node (node (lf 101165338624136) (lf 878296495806578716) (lf 8781587028970692018232) (lf 101165338624136)) (node (lf 9076653869361651925158) (lf 9371720694350722990108) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1761367) (lf 1130534358286712852) (lf 1761367) (lf 1761367)) (node (lf 208914994790460) (lf 1071931485487415304) (lf 208914994790460) (lf 208914994790460)))) (node (node (node (lf 2483101701) (lf 3195179) (lf 17181098006) (lf 2483101701)) (node (lf 57727649128457) (lf 900825483422728227) (lf 57727649128457) (lf 57727649128457)) (node (lf 8523341871) (lf 9371765740242601426990) (lf 8523341871) (lf 8523341871)) (node (lf 843811) (lf 828753601303609382) (lf 843811) (lf 843811))) (node (node (lf 42334217805837) (lf 3318163) (lf 114362363281476) (lf 42334217805837)) (node (lf 97318524510375) (lf 15033172008) (lf 97318524510375) (lf 97318524510375)) (node (lf 7047028807) (lf 1130484879457419272) (lf 7047028807) (lf 7047028807)) (node (lf 1925227) (lf 1071964473856475204) (lf 1925227) (lf 1925227))) (node (node (lf 7822230220957885309074) (lf 12885450816) (lf 792724798580326438) (lf 7822230220957885309074)) (node (lf 134702322573477) (lf 900803493189976088) (lf 134702322573477) (lf 134702322573477)) (node (lf 1504262754050555918) (lf 10403037198) (lf 1504262754050555918) (lf 1504262754050555918)) (node (lf 7852679221) (lf 129751499767816) (lf 7852679221) (lf 7852679221))) (node (node (lf 19193643030) (lf 1008913529384468508) (lf 8560226106682844512324) (lf 19193643030)) (node (lf 11511056563710617616408) (lf 900815587817930792) (lf 11511056563710617616408) (lf 11511056563710617616408)) (node (lf 5839167561) (lf 882790749182656534) (lf 5839167561) (lf 5839167561)) (node (lf 9445881521099733975230) (lf 107761535320076) (lf 9445881521099733975230) (lf 9445881521099733975230)))) (node (node (node (lf 13221666949) (lf 3178809) (lf 1153022669743390742) (lf 13221666949)) (node (lf 59926672416811) (lf 954875276826345539) (lf 59926672416811) (lf 59926672416811)) (node (lf 141300197744817) (lf 9371765743541136310324) (lf 141300197744817) (lf 141300197744817)) (node (lf 1990819) (lf 1107976778201088038) (lf 1990819) (lf 1990819))) (node (node (lf 3154239499) (lf 3408241) (lf 134154378182736) (lf 3154239499)) (node (lf 8781505959783715651726) (lf 112161863598126) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 128107132035209) (lf 137997836664840) (lf 128107132035209) (lf 128107132035209)) (node (lf 130307497500845) (lf 134150821412934) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 118207768879251) (lf 15033720928) (lf 1098969576328708134) (lf 118207768879251)) (node (lf 1499191) (lf 7895990173451506008088) (lf 1499191) (lf 1499191)) (node (lf 15034097864) (lf 1044920335231418382) (lf 15034097864) (lf 15034097864)) (node (lf 13798700558169410289718) (lf 7231871349203642138632) (lf 13798700558169410289718) (lf 13798700558169410289718))) (node (node (lf 88255274378863047984037892) (lf 112163272884264) (lf 1153055660864077932) (lf 88255274378863047984037892)) (node (lf 499755) (lf 1144014369366392872) (lf 499755) (lf 499755)) (node (lf 1827037) (lf 11141341222) (lf 1827037) (lf 1827037)) (node (lf 3326211) (lf 130851414065166) (lf 3326211) (lf 3326211)))) (node (node (node (lf 10134610055) (lf 3178821) (lf 17181212708) (lf 10134610055)) (node (lf 95119232770189) (lf 94568200896536) (lf 95119232770189) (lf 95119232770189)) (node (lf 1663171) (lf 7527172402059630149686) (lf 1663171) (lf 1663171)) (node (lf 15638241445) (lf 1071953478740197424) (lf 15638241445) (lf 15638241445))) (node (node (lf 12013707411) (lf 3375485) (lf 6494001601647080685604) (lf 12013707411)) (node (lf 11879694508) (lf 116560447045686) (lf 11879694508) (lf 11879694508)) (node (lf 44535388872717) (lf 1130481581190922252) (lf 44535388872717) (lf 44535388872717)) (node (lf 140203773452463) (lf 1130533264412213352) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 31337759301641) (lf 864780748853870616) (lf 8560172052492199690288) (lf 31337759301641)) (node (lf 93696104730988573316399126) (lf 7822338305145354944536) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 5704818709) (lf 747682760227078164) (lf 5704818709) (lf 5704818709)) (node (lf 17249001705) (lf 828737102924939272) (lf 17249001705) (lf 17249001705))) (node (node (lf 56628003266567) (lf 918828892922937388) (lf 56628003266567) (lf 56628003266567)) (node (lf 2056371) (lf 1144037459110920232) (lf 2056371) (lf 2056371)) (node (lf 6510321749) (lf 15973179502) (lf 6510321749) (lf 6510321749)) (node (lf 3522835) (lf 107762072190996) (lf 3522835) (lf 3522835))))) (node (node (node (node (lf 1204359) (lf 3195173) (lf 9003074038853966594068) (lf 1204359)) (node (lf 57727649128487) (lf 1144013269854871604) (lf 57727649128487) (lf 57727649128487)) (node (lf 12685058205) (lf 7822338316140471222316) (lf 12685058205) (lf 12685058205)) (node (lf 193520556802128) (lf 1062939682415673380) (lf 193520556802128) (lf 193520556802128))) (node (node (lf 1138699) (lf 3424597) (lf 135251742343216) (lf 1138699)) (node (lf 61026184060967) (lf 117658213859356) (lf 61026184060967) (lf 61026184060967)) (node (lf 8412634141899923931268) (lf 7896161336625625464904) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 16577798375) (lf 1107986673805738040) (lf 16577798375) (lf 16577798375))) (node (node (lf 86321931657349) (lf 1335336) (lf 1044925280483328036) (lf 86321931657349)) (node (lf 31339638464533) (lf 123159530176596) (lf 31339638464533) (lf 31339638464533)) (node (lf 8707854109071898132620) (lf 1130531059214909452) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 1657384043480219696) (lf 666607516339306504) (lf 1657384043480219696) (lf 1657384043480219696))) (node (node (lf 1286173) (lf 864776894858919964) (lf 1153049060304551992) (lf 1286173)) (node (lf 9076653868811560468630) (lf 7379517370382741323804) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 7986667543) (lf 1130538756333289492) (lf 7986667543) (lf 7986667543)) (node (lf 2089087) (lf 1153035862943596552) (lf 2089087) (lf 2089087)))) (node (node (node (lf 4630618117) (lf 3440941) (lf 8560027923010472411158) (lf 4630618117)) (node (lf 3154468875) (lf 954868679756505152) (lf 3154468875) (lf 3154468875)) (node (lf 17114341567) (lf 9371810776238875213870) (lf 17114341567) (lf 17114341567)) (node (lf 1925349) (lf 91269867552806) (lf 1925349) (lf 1925349))) (node (node (lf 112711552835723) (lf 3514795) (lf 134153572876356) (lf 112711552835723)) (node (lf 105015240155279) (lf 100067101294636) (lf 105015240155279) (lf 105015240155279)) (node (lf 57729796874309) (lf 16845438984) (lf 57729796874309) (lf 57729796874309)) (node (lf 15906726059) (lf 1107993270875504708) (lf 15906726059) (lf 15906726059))) (node (node (lf 1237015) (lf 13690830883) (lf 7231952430489609371686) (lf 1237015)) (node (lf 101716973625493) (lf 1143997876691861528) (lf 101716973625493) (lf 101716973625493)) (node (lf 663629) (lf 747682759824424974) (lf 663629) (lf 663629)) (node (lf 16443662549) (lf 6125057697579801018376) (lf 16443662549) (lf 16443662549))) (node (node (lf 319523) (lf 107213926793256) (lf 1153052359644790852) (lf 319523)) (node (lf 101717107974297) (lf 1144009971319816232) (lf 101717107974297) (lf 101717107974297)) (node (lf 5839069209) (lf 1130517865746268182) (lf 5839069209) (lf 5839069209)) (node (lf 17249067201) (lf 135249326424076) (lf 17249067201) (lf 17249067201)))) (node (node (node (lf 1543577607) (lf 3359035) (lf 9076843001849941131286) (lf 1543577607)) (node (lf 26941055082509) (lf 963886874261880867) (lf 26941055082509) (lf 26941055082509)) (node (lf 141300197695665) (lf 7896071253637961613364) (lf 141300197695665) (lf 141300197695665)) (node (lf 7852597349) (lf 828759098861748272) (lf 7852597349) (lf 7852597349))) (node (node (lf 122887) (lf 3277173) (lf 130857453863016) (lf 122887)) (node (lf 26941189365801) (lf 139649654702126) (lf 26941189365801) (lf 26941189365801)) (node (lf 127557309112456) (lf 1130531058946473992) (lf 127557309112456) (lf 127557309112456)) (node (lf 130307833036972) (lf 17181139014) (lf 130307833036972) (lf 130307833036972))) (node (node (lf 118209782145171) (lf 17046986878) (lf 9076870032243798425638) (lf 118209782145171)) (node (lf 31339772698647) (lf 7896017195049270280216) (lf 31339772698647) (lf 31339772698647)) (node (lf 5704933395) (lf 1071941932995690510) (lf 5704933395) (lf 5704933395)) (node (lf 17114783975) (lf 8707610875103090622472) (lf 17114783975) (lf 17114783975))) (node (node (lf 125906229502117) (lf 117660831105064) (lf 125906229502117) (lf 125906229502117)) (node (lf 1414164371881738282) (lf 918844280247222312) (lf 1414164371881738282) (lf 1414164371881738282)) (node (lf 1810587) (lf 12349300792) (lf 1810587) (lf 1810587)) (node (lf 3547567) (lf 6494001589552452780046) (lf 3547567) (lf 3547567)))) (node (node (node (lf 1122313) (lf 3293509) (lf 11140644902) (lf 1122313)) (node (lf 130304007577765) (lf 105563317338136) (lf 130304007577765) (lf 130304007577765)) (node (lf 55531042086981) (lf 9371846809433940754486) (lf 55531042086981) (lf 55531042086981)) (node (lf 16443547845) (lf 1130538758212337712) (lf 16443547845) (lf 16443547845))) (node (node (lf 14161436819) (lf 3473789) (lf 8560036937906308562980) (lf 14161436819)) (node (lf 1466419) (lf 109964048269376) (lf 1466419) (lf 1466419)) (node (lf 100344827939109294114947140) (lf 1130485979237498892) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 139654017663150) (lf 1108013062084804712) (lf 139654017663150) (lf 139654017663150))) (node (node (lf 1677893641) (lf 900827138058944536) (lf 1107982273275805744) (lf 1677893641)) (node (lf 105015777091751) (lf 7896161310237346398232) (lf 105015777091751) (lf 105015777091751)) (node (lf 134704470319301) (lf 828747553519894548) (lf 134704470319301) (lf 134704470319301)) (node (lf 17248985273) (lf 8781478916191355863048) (lf 17248985273) (lf 17248985273))) (node (node (lf 88859811120682653817520134) (lf 1008900885470511148) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 9224227824150015983770) (lf 9371729710346070769708) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 6241820749) (lf 16510050422) (lf 6241820749) (lf 6241820749)) (node (lf 3162391) (lf 134150351650836) (lf 3162391) (lf 3162391)))))))
set_option maxRecDepth 524288 in
private def p39305 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xdf41ff536d88820e529b1c0f502c9484e90982b0907b4d8c41e536b8cf649a20ebc1bd007a09940eb536981ea04e29b3c12f069d038e05580e2a6cb02ac066532387be4c8c47b536391f624229adc11b26b508463538210a6c31f0c3164505887a1412317c4750c161834251462d8c5e175c316486787be21d4433535f86e24d76485885591e221529adc61308a506be0cc81ae8f5f1ebc9acc43d0df54d5e0ce819901954d562b28732a6a7221446ec8f511b94d4605580e4a69f1ea437c534d8392091c017534b86c207fa9a4c43d08c14d1e14c86fca68b008432c534385821ebc37d534188de01bc253533f9046237e46988dea67b0c0c1ff533b87ce0fe4146533980ae04d299bc1c70d4a196299ad2190fc54cce352807504194cc6043881f903e4cbe47a87e4a65b4864465532b810e4ca644188f30fc54c9e12282d0a64b3a7418f8d9a913f23f4478889ea647241c42f5321837a49e40ed531f8852112a98ec4090f2d121e23684869f5700f40228faaa637207498cc8f311054c5e98b93192106084c83653198456087c8305317a0c6425c10c9078a62b177c2f8851aa6270d845e85311837a075a987c07301294c3616886fca6172a1c0a88a7ca613103c3cb53018f224c02983c46d0cc212fc24353058fe62082981c6fd048a0ffa980c7290be54bfe18f86630082076297ec66109861aba42bc3b9105223cc42b40d381ea04d2067c0cf002a034a97dc611091a146a97cc431028206da97bc43501c206e2964c42925914bd620986d30f354bce30f844f25e322f445f8870a5db18649764505848a0bcc16b45018a02174c28252ef8c0a1b3490552ed8f1e1f04235c43f0f7104f62bc81a0826f04dc00b813c88d307140258681068207a204ec46b07c211a204dc09d0026026a975c05709391f36012801f01c91f2e00887cd0f9513be36084ee8a1302bc28480cca5d3187c3d292e7a3ee22e2927c2f3249d4abe0048001255d4b9622287baa5c719d424d52e18cee1ad296fd2ab0fcd4b7633181d6a5b3071c96c52dba5b63f341619086a5b70af415d8fd681d70b3407552d98706083a96bc4430f6916162bf85850be54b56350820ea5a7071c350820ca5a30c2c1ff52cf8e8e1e22966c303072d4b2e02b8138a59310242274859a56a2162453c8f311951f463e888a70b994b1e12982f8a54f066495352c581ea05a23ddc78f0f754b0e469885a8413071c10452c18c3a155295fc475038a016401752bd8ac617ca470c67b0a2a128a3fdd2bd0d5d001e00380010ff51f563ea88e09abf35846af85f2a57b4ad446652bb8d06016424f52b9916e21fa3fdc1110ff6173295bc8a5256b23d440f52b38b2e17325b9c57716e5209e07b83fe8fb31f6441340b3833a02ca958c2b9056e0ffa957c5cd24e61222956c8cf2557234c45352a981620392953c5f307d206c294ac1c7041e1a8426e4811a52a2042952c6e305ad485e3ed88169133485c44c52a38d761be2950c6a7041d4a7e0e38210a53b03ec0b1529b81ea058a94cc54f0c4d2036307880ca52f10840d65295920e22e2949c117024e00ba0d6c61303594a46308858ca51f49f430f528d8836119a945c60d0a9e146a944c87b0fe723a43f952878c26048c2ca527b833249ea942c87d0ffb234c3fe52718c1a146a3fdd2710ff54a0e47a88789143241c4505281900e22ea3edc7db113149fe47d883ca4fb23e445d527b883606ba93cc87f116e209293bc419248d49d62e6927390f249c647a88a4a3cf18548f34809909e23c440447b58f1e1ed2937c87911ea2332936c19d01c949ae1748ad4a4d31aec36d4905920a1c6a933c84f11e223f2932c6a30df1498e12282d2a4c3192432786f8a4bf18f431f86f8a4bb1f74480525b816a1b1c92352598dd6494492bc71d120b241448388d4a4ab48c436788ff0e3623663ed88d8a46310449185253a3ee23da928c6eb0f41493e20c8460a49b0f248f8524b87e60b6a924c1c903960ffa922d2450899491e1228292a48b47a43d251ed8dd647b2921c3e505b5490627585f2a47f01c404b801501c948f603b80e4a477489c226523990da201e47d8806906b489c22547c98f9220d4121523788ee11e42f948d7818a077414a471f91ae1c7a91ac1030e6a163a919c6cf04d948c630486cf0f3548be181922d848a10741ff522b8c120682914c2ef1585489e47c886ca44b107c0908452a44706bc0d5841f027148863048798a43f04a40cb521d8cfe128290dc81d243323cc4144701a3d2114237fc6ff0c8e1c02074c0e9003a03aa439c91108961f7e3ef887290971f7c42548c38f92230c31d5213a4261e9290bc8db121948560ac8194a4272434423c8db108d484609481909087241c421520f81ea00ba906c5630b1d482e38d879b11af235c47cc8fb11f1482603880e4a40f10ac22781b9240b21ac901c9071021480637591ff887247f63d291fb837247e64878819917e20628fbc907120947d605a8292a3e70f8c1cb47e1920a24343f087db11ee22643cd85d30a6947c620b8460a3df107414751ed885a1e948f5c44f23d32414483886aa3cf0664063880d884206ba3eec7dd101947962a2861e835b066409181ac88a706640d6445188a60f4c22851e38bfa101c0d051e1885606da8efc4e90a3147761d5842708a1476e36283f90be5) (ReplayFast.packedGroup 6 0x7ea43ac4c327c91f3e43a87ce903721d440d480f90ea203a41bc8bf106d224e45f88bc90d322fc44947d790d21f5a3f5c8690fd51f4e45b87d2915322dc4544889916e2222054c8db0151224646d8890909f23c442747f791f61fda3fac8fb0fe9223e47d888e9073241c41c40f3920e03ca429c90710a5227646988ea848723a412147ed91ea1fb23f8c8f50fe11f1e47987c68c77232431d4863918e18ea2eac8b50ba9218645885d4907322b42ea4837916617523fbc8af0ba9158644e856087bf218c1ef47f590c20f7a121c83904851fb641b824281e71fd407947cf8fee03ca054c7ed015100463e780108f8f1f1c00847d38fa600423ebc7d70021512632786daa7f706649fd53cd80de4f321c8c4b907214dce0e29372a6ab1e449aa41d78cd2075a7d5c0411f5513be23b84eea5ff08bc97f52eb88ea4baa927c43d249d11ae3c7846a91c311d447052e388ea4b8a96cc07b25b1511e35092e0901b0664406410183360402399c7910e6509460e482508f671e3c3d947b78f1e1eda3dcc78f0f7108360e3820c8417071c10541a9833206a20d5c199035506c60cc81b083d707140f541e9838a07a20f2c1c503c9079e0e281e6893b11d424e44a388ea128a362c7930d890c3e0e5830e8adb11e42b641e3838a078a910c4152441127e23a849e893711d424d52a180f64a829e5c07b27954fa603c93e8a57711d495d54458ade1742a21c511093d51061f983ed072d4e5e017864b041949ce2b185a8a4df130c93741ff8d1e06fca1981fe852f01d40e382bb04190a4614883e5052d239e2d892730ba121962ea83df10ca22ca400c06b037e239c4009396a75b130c9d653e580864eb2453c025019120a63468829114e4de2999c67b27c948be220922e90cb22fc432420f80ea071c99986a5058e0b2c107543f862204e2a1ec07527b120ce4348832a7e3088c9f848838bb216a2414c1bf08de20a444181ff094e0d5c2cb8168a87713ac28f420f841e50e61bc83fea86f186c9725435888e0eea937c04325fa49bc9d6534b84464d2ca19d32d0d5d50c6049942f802a039a950c1c707264a82a16c7cb11094ffe9ff8152a857071c1c286a7041550a60e3820f041a0de495853d9838e4f629d6c46d0cc24eb2a0fc46f283d03f698085f301fa15b2a13c28505f94dbe07c85f28b0f161c9b754258cf21b62244c46d0911508e0df81fea7e306fc34793f0842301ec0e383930421508601a817f0111507e2ce84a6a76706fc9d9541d8d1e4f22a0dc65f26f14f6635393d8a69f1aec9a746bd8d7a17caa01c6bb0db123be997808891cf03bc0ba8152918b062ca0148038c22163a006c6910d721d5c47388ef11ea21a446288030c7600340a954198d3a1ad2a0bc66b0af61cf242bc22106c2215c9a55415804a03b2a09c6190c55217e483885f07bd216e42d88d30fcd504607781750aee010c088540f82fe15e42e6540d883a0d4a9e4c1bf043a4f22a05c0c702695026338808ca80f0d7c9e6463388da0604319540588da18caa01c04901294b563b4839a91db061404c4879838e4b522cac049012516462c885d90b2918ce2bb80430b9a229445488f5116e21e447684890c661d5a9f7c06f27dd500620c828ca7ff200c43488aaa7fb1da42d744a188ea12829fdc61303554fe631f86fca7ef0fcc16853f587ca0b429f9c0430aee03bc244815310ee1ffe47987fea7e30d7c0ff53e588ea014c9f2433186760cc41ff53efa78a4eec9a5c1bf26954fb643c857711ea22942e853eb868604da9f4c2bb25a54f9e325864d005d4ea6237836b27524f349ddd3bb11114f9628b849ea7c71aec9f0c6f927bf1d6432c439180c64f121c5c38b07220ffa9eec8f5118a18ea43fc1c7041d1f563ea887e91cb23cc47253dba65e02129a5c6992695023635d86dc8117022c000808ca7b30e1410753d78d761bf2962c18725891ea63d486fea7ab201c40953d3849a0ffa997d32f10f14f460d3813aa79f00e42d853cd837e1a6c0ff53cb8d424b629e4c29d03f94f1e14c80eca78b11bc34b859b094d4f0e15e92d2a7830b0c07453bf91a21aba9d1c85727454ef6347835f27464cb49db4273850209cc1ff53bb916e20c29dcc5e30a314ede32e86aea76b4c6446553b3853e07f22d8c46d0cd615d424445af8b5e17842d853b18ac616b29d7c7270cfe19629d6c5770911487623a921ca7570dac9d153a98d2e168c25353a7a6f2018c3f4c8d101120e7645b87e887370e6c1f5839ca74b011c9b252ff837a4bfa9d1c1bf272d4e8614c86fea73f005c0098162a73b004c0b2539b837e08840fe933501114e6632b8649057601e410653978d1e01ac0ff4801905e234c40043558ec21d8c0b3435186aa0f8c1a8539588724e4e3d19391a3f206da9c7c60b271b185c313538b8246184c2c746e18a9e1b82600c409082630029c4c04701260074066416b830605fc7fa416782d6007c0b352d78ec64b5a9c3d387271241b411690a8a71308c411c9064a70f3cd4796822f1e514e160e2805103c54e0e1d983a5075e2d829c0d3811fea05ec7f65381830205d4813537f81ea04ca370c60b0c4d1b7e370863f0dbd4df647f884191b621029bdc1ab01ea488a9bcc68d0d5d4dde3b8858ea6eb08f415853738d0607aa9b8c265180d4dbe2c085f287031bac977437d8702)) (q (ReplayFast.packedGroup 6 0xe62acac67703c9564e307927aab23183c0d743c388760f0c232558f80c212e434d80892652129aac6c66f2a09562e2bb85d12556010c43e94e8ab1306149b15587844e052aac2c1810aee010c93a848887bf19dc1b4c04b03cd097602e808284ab207c045414b808a548493c85b0815306f423787e50fc64ad490c931926224f34253825d04aa0da41b2814b07be1f2c27380a8a41f01dc907558381f200baac0c69b03f955fe9989504aafb03dc18754bd80f252f2abdc299282b01dca0a816caaf3198c01b87e50fc64ad490c88ad03b25304205823d2ae555de01b93312a9555d616680ecaae71a3c03094c128460c0421782b1108e0f7aab8d21903fa0a64074556f8c321edaab6c69d25c123be01c818311de16c2a3ac57b28e955ae2cb816caad31f6c43040eb80f203aaab3c8d12acb1a3c3575563a74207f2ab0c68f25f9557e0708a788553198c01b868f00ba1f943f192b5243222b40ec88b72982508c180840b05460aa4aaec85f107609b29a3d34703f9556e01a84c529d1556602881e6aaaf115c1ff41d3863e074aa9ec6832a795556114866d064a020caa9c81f03b154a602a9528a87f19bca1f53d1809e4f42aa8c68300b25382aa7c0550d020d240f4554d80a61272aa5c6632a0955263418059094502be05784eeaa8f0aec17b55458066550e02e8086aa8303d419f8138aa7f0d040f4553d80b21282a9dc45f05f94efe1ce93beaa73060c04555378cde121c98884f104a64d92a9ac67509a2234aa99c05929c5515e02b945691a7014c46955318912121c2ff855d2a5f140c4488860aa5b19b4a8253b38d2a4ecaa95c25f017154a633b9527867e07a2a92c695116954861909520aa4719bc24355218cda0762a25c66f2895547e26886b4aa3b13a4362551b86060e6242cc8590771539625494e4aa334cd40fe551780f6538aa8ad513285218f40f481e7065e09c495883ff06fe0822a89c27b0672078aa88c27107fd543e15f845505f554369948084850f0ce4143550b80ea0262a84c7c70fde02e2a83c071015652faa82c03d04be4c42a81c06b06be508aa80c68103d153be02284af29de0762a65d4cb119953fe1818441073153f62eb85aca9f7107492354f982ae0402a7bc07329eb062404c54f3809601d4a7154f18cee079a996c21f28de4cb497e54efa56a23349bc54ed8bc2189aa75c0450cde53a418f88810fb20762a74c5770911539e3a38590850f0a1c0f154e58cde4c4493c8488a9c71a8433b94e190fe08340f4922f03cd537e34181e8a9bb01342698096a9b71a0c0f354d984fa079aa6bc17529ab507c2ce87d18fa2221aa16c0ef014200eca1654d380e60624049542d88de50b4a0f54d18096078a3fdd2ff0cc61feaa67c04308da03bc0089410a99b01d404954cba56a0762a64c04d09aa025a5eac3a107360d7c5ea54c78242531620f861508a5530e0389350a87f011424481d90ade50faa60c68f044a07f2291c061044a508228ec51d0bb6148aa3dd219297e4f34012947a890b010c24254bf8d3601bc90c93c703f952f616686a5253d41062ce9040a83f01b4a0f54bb8e4216c43ab889d10f952e61e18460a96f167481d54b589e21b62a59c43b08c552c6181834aa95f1a9c10654ad849a1962a55c6790f1952a6080802ea94f1d1c3a284a2a94b162425154a38eee18b2891d1232079528610d93eea93f1d1c2c5549d8d3a4f5a944c667014200fc13180b92512121aa4dc5e10b1952662ce9038890b15dc242549786220f42a4ac44307fd524e22f82faa8d74f142cd946aa92349843b753f180d64fc2a47c3430b15523621e8464a7db4fb443a480186d6167c400548b8c161632a44c60b0be5521e0a487c6a90b05243e554838c1a1462a40c8cb26f151fe33081fea8fb4a0c46692fca8f70d5c0b45479823a0402a3bc65f0d5d501e01f9406a8eb19ac24454738286050463d5471828a129aa37c29d03f951b60268675093d4f9620d84529f974f947e550418b364102a35c8872556173a811d02320d151a603a8096a8cf071c352887f005e51961848100a46748cc88990f9043e441aa31c615035551862c685e90a35517e2f18626a8bb01d491151238b3a167c891545b893e127433f858ea8b30bbc8f653e5a7ca41aa811c59d2045515e2c4921ca8ab1a8435a545389d602caa28ce171c3217caa27c7d3106151369418484a89713dc24354438ce21ad2a0ec07302c9506e033829d0d1e07f2894c7170e1e44a2a03c4f7260d4fce3c687270f154f962949068a79319ec24f53bd88820e5a9d7c69d0d6a1ef492f53a98f8602729d3c69d25454e6e3de862ca6f70d5c3b7534b8c1e06aa7eec5290a4e3f7296ec5e10b1d48ce9199109043643fa919c223046a43da911c2bd0d4a0832008c7fd0021476e0ba93f2827b17f409e40fda46e03f2483c061273523ee25d93a691eb06649bd48f38332488a478c68f2695215e030885691d7088c9de48e98f26476a46dc4132465234e23a9442919301e404b48c7808e024a45fc071012522f625b941a916f0174a0e48b580c24f22459c475275d22c603793a8915f01bca0348ad837a4b720eac1bd03a9076e0de81da83a706f40e941d9837a0762241c46d090512162368484891711b42454201837e08020fcc1bf03f1129e23784a683fb06fc0fe41fb837e) (q (ReplayFast.packedGroup 6 0x34fc14f8d5e9ce7067407649f799c20f9c1fc82930be2066c1f785df033a39cc6858e771c1627dc132852108ea00bc0e382d31c6627ac15580ed1a8533861f383f9052617c40cd85df033a33847398d0b2d92382c13289f70a3e148423a802f038e38cc3268645137a0864a8f8e6e93ef382c132819b033a27dc27c84fd1cd6398c23a802f038e1914719849f09a6332410b89bcad930f9c1fc82931ab55b1e71d829d1a955b166838cf51a060a7413089ea9ab7066c0ce96c499c3356c1f383f90526066c0ce8ce104c2098cb628d02a61b0fe41f7930cad8b079c0e28643005d33861f383f90526356c67085df0be2148436689f6ad87101cb60c42b089927de0cd819d13ee27e401756bfad7e13e427a8d12ad7f346427e8eaa9d9f27e40708d4b09fa33d2670c3e707f20a4c670819b033a11d495f802f1d9e26f4b5ecef509aa4f1e9e38213045233129e3ce07043a330277acef50456087c7034ef59c36084c7234ecf87ce0fe4149819d033611d40178ce11dea4f1c76756b98ec216a29e3c64d0c8a08ac10986b51c8d3bd60ce819b257e374a767c19d033611d44de802e9ab70f9c1fc829319c2066c0ce8d211c96356c01781c51c3e097c10989bc9d671df43db4d5b87ce0fe41498ce11c9634840ce84751d663b3c01f869b00de3bd470f825f0cde084c9888d5b10393bd632181e69ab74864a3781fd278e356a670c5f10336177c0ce81c7005e11d432185212d72348467081e71c3d3b96031868d0cc24efc0434ce188ea3acc32186a504be27e427b8ee52d7a3bd4b5f82290d6a135c67056bf84be26fab5ec22b137d5ae62ef85f108ea1484b5c85df0be211d429082610d9a27e2b5cc64308ea5ae413189f909fa079c70956bb8e263abab5cc1e71a0527ae0cd819d13d627a401756b784c2340a12ec19d04ba039467a47d18b361f449e256b586820792b59c0b703455ac633d86790b155abe2fe95c6a9cf04c4a73569f86925a7ab56c47508ee1462909c43724255aae06181b084df17a42f185ac84d709bc1eb826aad53155c28e56a78c1e18a28c3c2e30dda461ab52c6052b3e58eab51c12106a109b620282e104d95a8633c86db0c9f193c3a5569f8d0207aab4ec44505b31d8430d87b685ab0b641f682d4a7f7048c9fd5669883e59a2136c23d04d95a6e2ae8838ad3358843cd566f8eda59bab4bc1230b195a562ff952ead271b3c1779612ad23056c0ca568f85de1b4429f9612ad1b18643de968b888a1ee2b44c60f244947a68f487a2ad0f10fc3e09672ad0b1a9c10552138dda484ab41c43d05ed5a060248096acff58bc918567d887a106cb3dc3cf0f861192b3cc3cf2c81597621c87532cb959de30796758f8259aab39c41707921192b38c6ed2cd959be0ae8398acdb10e43d2566b8c3218a23f0c6eb0fc159a609081a8accf19f40f35665886a08f437784e301c2568e15895a30a6957ae08195eaab5b1044ad6873b101e240cb1d4fe181c23f82b31c6050f35557611e955c81f303e4396c72d0ad959861c1807b253555f6397957cacbf105c232565d82a21e9c8fc81baa8271f04a0952a581aa4a92b24c0b52c91596e42f883b04d1596621c9628ab4b10d407086ef09c614fcad2565787961192b2ac07b041120fe2058301074a073c193883f04dd594e33e81e4aca31d8c3db564f90322122b26d63b24ba0692b25c60b2b5d592608181a8ac8f48c4b22c8f723ee590e21995f6ac83106c232563f87b657dab1ec23d05c609b2b1dc6d30c0a1e72b1cc6190f7a18a297ac60525e920fe427883e8a07138c28156378c2e18aab09c42d2c2558a63cd962911ed4db6101936cac6b10b43d15633875e4c7aa12c6bb284952e621d94b8a7530f3c9d45631881e1cec3cc562f91ee47dcb15562d89c620e2b15c4392bed58761d7961cac5347dcafb56278bc6147ab12c51f0a36588e33d84a0ac4320dc480561f906a1e62b0ec2f10895586e180960aac331f94042561788965856913879aac271bac48256118d9a1e5a434c79b09ff21a427f560f8ea64d761b8935d0f45583627184feac171cec93356098252163ab02c60f2c09581e36684feac0b2034229804f0176044c0175267881e499c3cc560390aa2052b00c67f093d57fe352820aabfb183c22955fba3ee1e92080c567020157e610b9138abef1bac3d255f58cfa07a2af9c43f0f7e10641e78464abe3105430486c70f3557be090834eab6f106417995b6abdb158c2d555eb8e6a0d3aaf4c4e30a69579ea2f851eabcb040c1a855e382520d3aaf0c079005d577e3768904abbb0f3c04e55db8f8657662a9862c8fc31f843d255d781c206eaaeac43f0f7e119a482c9050f4952463519490aba710ec1e28460aba34df413455cf88760f1423251fb887247ec3d14899913214caae6c7c308cd572e27195c4ab931bcc3d255a5ab4a14d2ae3c1070341499e933832aab8b1e9444c8534ab870fcc14755c18ac6162aadfc3ed051d56ee3e195baab7b04bc22955bb87960272adcd2530f3156de21e8466ab6b183c9f255b38ea61e8aad8c7c32b5156be30b8628ab5b102c2ff80b72b57043c0d255a98c1618a2ad3d25f2831569690b81baab47212c44d486990d22402ad0c68103c9567e47f88910a0547c621d83bd23e156761e2809cab3701540f15599878a4ea2acbc13f0e9a) (ReplayFast.packedGroup 6 0xe41fc83ef02de02143f2928301da0b4ca239295078e4f3c0cb954f1bf55bce2bb87d0ade30e149368ddb07f20fbc16b96f125a65b22b78cabb05da2a9ab77c2290466383ab76c05d116a20c41ce8cd9010d4c1698280b8add70b5c10656e987ce0fd4aca8d5b00aa0d3ab71c3c1069d0e164f586bb070a5b94b7156e7806e00cc68156e58ce21b6ab71c0051bdd5a7e02a969e870b00141c28deea657018c9958390adbf165c72953e18d3a1be21c2c69d13d61aec2f383ef27c20e142f6869d07ce0fe414689eb0cfa071435d83f50efa1ccc32c96df0df15b864a985b512955b7e6ed87bf12420bc449c53e18d3a27ac35d83e707f20a3433e819d03364afc2ef83f50bda1dec3b9858b27c207a41a796db0df206543b0876302d94f8634e81c500364f82b6ec77719e13b5e2ba89dc99b3131425c8ea6800b27ac1fc819b07ce06740028ed719b25b7495f828d10415b762678cd5095e334266cc0052dba132466c56dd899e001276bc005099e3b5ab6bc0b71575552e3868ed2a97b344c410c67b10414fae38b870d1dd13b5e672870d1bb50e163db86f884bb08acaa540059bb6066c0ce8385000a32b466892bf198208acaa592b5119a06740cd92bf198208ac331937919a900166f18ddb046e27ac1fc819b07ce06640ce92bf051a00146818663006e3b5c46688d1256a0e740ec825d062205bc0bc817f19fa33e496cc05726fd3b5e0ce819b257e340c33193791a29001633d8005033a066c95f867b0e1a1c5c711906b1043143c0464005806608dc12f954b2aee1c34410800500c61fcc05c84f10dba1aec76943859bb60e144f54e579dae1a943518e569daf3c3c3538e4e9ca7018c2534385a5b208dc1c287e5073a4a0c4688ed725f90e1696c82372dae19847299283119a1c3497e96cf26f21a1c34793eb1a2a3b4c76d8e3f2a8a0e14a5e8d4ea7d73a5c74f934f1d45394e11b80390cc221d424485b10ade377c045808702de5b7403081991ca64fac6bb56dd8332022c043816f02f2018c6c39661026e0d0c6e556db8336066402a8134a5b35b5c6568ccd007e5b6c115821f1982331496c88750b6232d4aa78ce8a5b34f64676868b10ee4c643868ce50d4a4b6465c941f19a95b6eb6d868b0d1e33b49ec8cc4adb700fc330819b03321abc93788cd196a4a0c95a84890b6256342b78ce919820d0c02a813aadaf19840cd8199046a5b5c357926f119a234494192b5073a54e46568cb5007e563424485b1198215bc67480552db30d2409d56d7846a1a1c344868b2db61f94b6c95392dad5b6e9418ed6adb354e46724ed78d1a1a2c76b56d799da4d3c67856d58d764cda76bccd51db63b7c9e787711dad523e0cd81990bbe17b409a948f02655b4e33d96ccada319843318e6300b2382ab67c68b0d5d5b36287849ead8b018c11696c4ad970884b62c18301115aee28d86dca7cf066c0ce93e69d671d647598732ad6f350c2988e76a78f14c46a14d219cce39ac2948d42983f0d845e0425584aa075a4f5c9eb1bb53056990848693ef13dc56249eb9be627ac1f383f9052617c42ef89f71a42098c9e3804d0a42305460f96b72d7e2b12b5bc4d72d75307e13184fd158930562f685df009a01242c685f10a42348413196b709fa307c2bb8c151b0d5ade0268de2aa0b028405c4c158be2177c23d84ad0a4230529e3c9f719793b3e6f384af1bdd3486656804d0096012469087131a3a3b3c3be8d2e9d9f33e46818d1307ce177c1fa85ed1a520d4c2c996b693ef34044fb8e4b8e2637ba70fc39d011527de70f82290cd25414412839d13ee27ac018819d1c9655fcaa2806300c23b0e6a795751c7d392e72584b907ce098c1fc82931dae07341f385df07ea17b42628ea700ae0d4c6c3858f064a15e46034e4b845219a4a828825073a20843f9826300621b3405c80052afe020c3c084b903063a22715c4b909963b1a713c7831c5d387e713826300fe0f9c1fc82931c3e4f1c5524e1f84c627ac1f383f9052617c40cd85df0bda067495f80550cee56542908e2b1c3e5ad42c98bad043a38ec6bb8e5309fa15ec60f4bad8d9a2eb270fc2631c6e3a1410e8e1e9c57098c1f383f5074208cc7254e2784c627dc4f583e707f20a4c2f8819b0bbe0fd40ce8e2b074208cc71392bf00aa56542908e4b869e2eb43be84fd1d85389e34e887f01d634ec050823304c600c41ab8e4b0fca1f9c3f892c3017213f470980571ae63b3c1dc83231c5e1df47134e2b93ee1a7413183e707f20a4c0cd819d01d621fc71592bf2b2a511c1e084a91a8e3a14944c4fd251138ae34e887f07ce0fe414985e70bda383c9e593d91b4e38ac2d6859f02f20f1c5a656b78af60c946035397a72e01640268cc0a72f33440258e129e0b0e0c9cf4ecf833605bc0be81711c1e369c1c181629c9700c42f885e70bbe17b40c1808300c6514270fc4fd175933860768d5e93ef1c246fb49eb87ce0fe41498d5b19c20f9c1fc829303360fbc0ce89f72d8a27ac16981c7005e348449349eb9a42066c0ce89eb1c3e3c1414f8e4b038e4e5a70fc9eb033a03b40cd819d2d92071c01784751d9d348670f96b71a415b164fb8ce107ce0fe414985f103360fbc2ef819d0a4211d401781c705a639ccb6489eb1c3e5b146904e1f84be098c70f56c9ad920a8414e8e4ead9317c42f385df0bda)))) (q (q (ReplayFast.packedGroup 6 0x3122690c00500e23482b9dc6470db52dfe6b78b7f1bc535ce739813f0bce177c2f6809b012612a426b805b00e201d42d5948f0b1a5cec6b9867d2e7a079c145973f1d5e363c5bf8ecaae7f06fc347821f1a86342c733942d1af535ce2f685df0b1a179c09f85ab1ae65cfc5bf8ecb0432385ab9fce1304323aba6b9cd8f043235cab9ec27f2ccd5cee2f685df0b1a179c09f85ab1c7e38ec6bb8b7f8b3a15dc0ba8b7e9e0b062478294d2aa7f1a04a9f573585325cd2b9cc0630072021c3f287e30a5a4a0c98c95311ca55b662c496d8ae6f05fc47d5735a43207f290dd21b26215cce16d82f6ae63011c04b572f8cde0114998d33126215cb62f881990bbe067406780c900a61462b92c2bb2e495cae10b8086ae5354fc0f49727867e163ab92c19d00f203b2b91ce6b1dd24ecc72157219da65c7e6e389bf1c9d5c7630484150f355c6e740821d1cb55c6673b821d1c9d5c5e902844cae2b39bc25d8e66ae235c04b63570f908221bab80c52b2db714a476956cd9c4608c477c56c78be2179c2ef85ed1aa6357c2938d4e9893376c6f7821f1bad2ffe5ff8e33046e391a5ffc21d044a39ba5dac2331c6d044601080230d3a2ed2008c011022127ae35d86a507de0fd43388c49266e1d741cc49bf82f21674ac7400593d600144df8e7317fd4eb6022866f2e2a563277ac6430c8a00ba767ce230a6234ea739c67b009a134cb664bff97fe376c73981c5038e3bd448f4e73800a3b3c02480311ce6376cb638d011bc635bc12e882525724eb2b63c04b1ba53b3e73980051bb6066c0ce802f124208d4115821f0126190c9f38dd31bae377c0f483bf10fd3a367678de29ce737bc5ffc9bf000a376c4f583f907ce179c1f7867109ae1ad434e86a10d3e4f9c16987bb009639cc14696c917fe2efc5d286eb1a4a097c7114bff87f20fbc16982ed17fe1bac71182131c9d2fee5db82ed17f526fe00289eb0be2177c4df81c72d76146cb63970f1d1a5c047704e8d800a26fc0e396bb2e1e3aacb6386a51bb627ac0cd819d0d5621fcb88867d009607a40178ec7095e5b6c11a83c11d195b6e26c89d29b1715bc08496db1b155c46b878d191bb626fc00281c72d7617c42ef851b07f20f9c0cc828d20d608acb885715a4f2121ab87cddb0e2e27ac4df85f10bbe00140e396bb0a365b1cb8080eb1aae14a4765570d8ce21b62b84c70d1a49356e0258d5aae0f1a84a2156c79bd6501e6f385271bed282e6e982271bbd26feb8689be93ef17c42f385df0bda345412f9450937f0f9c1fc9707051a37ac0028ddb13d60fbc1688a0b13ee5b24a4e8ef51fba097cb5e825d104a4ae44df94072d8d26fe02689bead7b355c14e8e469fbb381c14e8d3a93ef376c50583ef07f20b444fb83e72e0e0a347ee89e904be385a7eec0051fba5aee0cd819d08ea01340174fdd9bb6282c1fc89f707ce5c1c14685f10332179c2ef85ed0a365c4471f821328a1282e1f783f905a25c1c6ed8d0719ea340c109829d154d27de6f5970d2e120fe4b8685f12d760f9cb83828d1bd600146ed85df1416146cb8596bd04be27da505c3ef07f20b447ee819b033a01349f3802f0ca6282c37e96c8ad7b14a469d4a0b94165af44e04fdd83360674255970b009a4f9c01786530dfa5b244f4825f1fb95c361f383f92e0e0a340028ddb0be2177c68096f52e1a5c3c28d8ef503325c42b89cb0b153202dc5615711951a2ac405b8aa4ae1f3bd40268dd304be26fab86c9eb0d760f9c1fc9707051a5b92b7ac3f907de5bd2b5dc3e707f25c1c14689eb0be2177c23a86430ca25aeab85c5291a955c262948cf4ae0f37ac0ce819b257e17c42ef851b000a376c680819d03360714025802f257e378c2ef85ed09ee275c6eb821f043637bc6ef95290b1a35bc2bb8a58937f066c0ce89bd137e00bab82c6f90f061edab81c321174d5c063389402adff086c66656f78ce249a2670c5f107f2179c1f785df0bda06741698ce0ade33adcb768e9728ea5ad478556ed9c463a5ca948d94aa4b4f2c6e34dfb851a1b6a624c1c717692eee14686de976b19c41fa85ed0d7619643c0877b0e650e1604393352765001600283851bdd270e1198e90870b0e146ed89eb07f20f9c33896f1051a270c6568bb519aa3394349819d03364afc668803f07f20fbc2988cb11ce60b4c43f835717765b746764bbb8d6a12a42cd94bb19d21e04aa78ccd0c6632d25dacce5033a066c95f83f907de1a8434f93e7198a0b4c02a829f196a33b466a8cd10bce177c2f685a90b1a15dc2cd8c489387376c6fd83f9070a0fbc16b819d03360f9cb78828d257e4a542f885e70bbe17b44e186870d421a7cb6496fd0f760874b768bbf0dd6357a4e1d6f71bb637ec1fc838507de0b5c0ce819b07ce5bc414692bf252a07140cc85df0bda0834b6489c3005e077402a858d2dfa08740308b83176a021c5dd87e3021e48646ca95251a61270eb6489c3043a5bf67278e3f2df714c469f56f9889a4bc697891e4adef06740cd83e707f25bc414692bf19b137ee1f383f92de20a341c283ef1bf612a4a2396f585a639ca94ac0330072344a6fdc19d03360f9c1fc96f1051a4afc1c28ddb1bc6379c01c8063252a5bd4442888b25061fac04382331bbe1e049e78dfaadeb37dc6f386930336394c2cb81650b3a368a94acde700c606740cd92bf1bc6) (q (ReplayFast.packedGroup 6 0x8b45b3cd3b0a62514252fcd470a623a2246fce231e1e08b43bd8e968d6f5c941ab86a104160af443f80132e7a01ec02d9707095206cc35b8e231b8e3b4c0bc8391006e543235bc6a106ae21fc03d86b706c6237c4fec5311a8e1e0c6b448df9d121e0c76f46b79a6614c46dd41b394161ff40d98a0b2e4a1adc65c807b19624f0c672853119a91ade0d986a114165c9465886b704165d1c66a46b7941604fc1f783f52dba0e620d9ca0b07de177c1fa85ed198a1adc65c81b3196a05d446f8ccd2e960e540c9821506be5cf43fc93970b1a15dc5b348df997232d40ba8cc50bce0fbc1fa85ed0ef616b41cf8ced06d6167c0c78b688367282c35b8cb9198a179c1f783f50bda26bcba5877b0b5a0e7c676869906d6167c0d99743022233943dd86eb190906ce505877b19da00c402b8cd1036627f235bca0b198a1adc46f974b135f0154b9e48df9416066c3bd9529030e33b4660869911be0d5c4d78cd1291e06cc022801302ca165c4fec781297633a24d7c19b0332015c1e0813291bf179c2f685a902cd1ade50586b70ff25d2c3fec78319e11fe602c973c8d6f282c65a8cd103661adc3c0974b2e7a004c3b98ccd198a066c1f783f5072e33b40b683610d32165c31946b78366282c65a804308da33140df867119d219ac2d8887710fa237c242877b19da1a64390941711860c9435b97491981121650583e707ea5d2c1a7827f2b2906ce50584ad19a9051e6f98a0b0336121474281cd0cfa5cf413f80552d6a004c01881e50622051c0d9939719ba32d46748661098653a42bb887d0ffa4aac46f9411282e32e43908ced070e058c0b6816f256506ce6f782251bad051e6f98e850cfa09fc0f28311090a5ad4b9e805900aa1644018801300a2073416e8a0b0bce17b4748972527b216b43fc89af028e355c6988d631a96133c0d993ce935f37046db8d6b1b9e32b46e54147828e167c77f8ebf1b3a1984aad81b3a50a50420a3c199028e07040e189fd135e10440d9965a828f051c6ce8a5f1a59051e02e8d131b1e36646c18cf9099e1a2c9e794bb08da028444081470fad344e52f8d1d1a52344c656c4cf279e1f5639087d494bf05e402e80a1299e3abc75d84cf281e4b7c04247f98bce17b42d68031272e32d46568cb9196233b423694110aee03bc05080650b3e1fe452f87c69d0b282c65e8a0b2e8a3a147788ecb00f25b32778c48514165d1474897511d0a386c01b817900be4f6477f8ef10fc6021425c8eca9de34c641c88eca9d23066c2f385ed00f64a841c185a902d93a161188dd2890b282c2428e851de25d32742cccd280a3372242ca0b2e025cf413f805500620164aa38cbd2ea601747428e911d5e363c2628183010a1fac440848527b713c436f4e8580ba133c11c8d7f1d0a05fc9ed8874ae035c0466e8cc504463332ba9cd570472351aba7c27f0dbd5d2eba78cc1198a08546664d21833206746904e5b9c9e085c7114e2f9c5e085c72d5745ae965d1466e47d58faa505ab66d7532d9a14c46ab82311a755d4e35282bd27ad5d466e082311b4d5d1e15e9746ae9309fc36d5701ae025d22ba7d74f045a0884703574f9c6e085c707574d9d2208c47074ef184723bc2ba5d74b1c8e085c70d574b844a08c470357499d22089471b57478a623392ba2ccc504323302b80c2390442391aa02c22f04723302778ccdd045a386a6c5cecf28a1356e0c280929a430a140644c498cfa0a2c0f34b7fad8e5c042988ee89417282c7788b7f00e6066c69081c725421a84a2e96bb1bfe21fca218df71bc61a441ab84a91b16379c0b295890b3605bca028d6e96ff3bc45058b7f1892356c690cd211bad356e77a804903360f9c0cc83ef0bbe0fd42f681c700ea1a84b5d887f07321dcc1a6858b02752dfe6248da31a42375c0e380752d7606445bf4a0b9a42375c03a8c491bb600146ad8a0a9a4331246ef821b042a3482ba1c19b033a28a4515802ea80f136404b4ef19892377c6f7822f046a34866e98ef51bb53126690816f031606247788c49038e4f64b5d94071d1a368c6f38d6f1bc637fc03696f2ae83144c9ab54078d420f1c43f4c499de249b47788d2103120fe42f383ef18925d1404893e7280e5d043bd8783079e1edc17d86f905b55d06a0393e70bce17b42d583f907de0fd416886fd0ef60e7cba087832e86396aba2c67107f20fbc04b8047000a506416d83cf05f53bc6690818900e201d4ba28c4998923bc477a8dd2ae8b179c2f685ab07f20fbc1fa81110ef60b6c1cf97412dfa5d0eba18d4f1db63b4c155836b0b3e30d2ba1c3ef0bce1eec6fb85311aca16741b58c350de63212ba0cd332e8236ea6adc28b1ab55d062988dc69a4334840cd8da300e605940b183871b153bd6025973c9b17179c2f685a89ae7179c2ef86269a433484024804d16ff179c2f6813f0b56177c2c68b7f1bcd34862f885df1ae6348445f8d8b0132231ca0397410a361b640cd819d1de95d0626a96bb038e3bc47e55407833606743288653005d362e03a8d211ae6362c6e98ef19bae08646f74d8b82221e0ca038ef09a4335cc33e846903d25cf40f3833f0516001403a8d211b163122b9fc6a30df9362e2ef85ed09aa163cb114d218516001403883ef07f201d4168833f08d206642ef85ed0b263484b9f81112d922a4456c8a792e22362ab9fc00500ea) (ReplayFast.packedGroup 6 0x2084009803100a2021c71182a919c120866f9974127d51ff64fe8e32870b00143fe807911620e1452f8e32870b044400287fd00f222c46f98821070a22dc01997091a1522de002805b0222021c3f1921929821bbc002811100f201dcb904385800a016c7378d1d1c8e3be40198384916337cc4588821904212e445b8eca91631ff46f986bb000a01dc03c805b022222c446f8d151c7e36ec01980870fc64864a6093ab05325cfc76d48df8222001402d87fd00f201dc6f986bb1162270c46f86a313974d3c69749c39be61aec0888033010e1f8c90c9319189236aca6082992e7e4cac6e748b19d9634747238dc100661a6c45880871dfe1f8cb9a973e91bf347467e8d071a5a12ec45847fd93961ff47658d4f1cce044468a8df3116e55143f287f10066028433e80050026237caa548b7899a3b1c25484c7090a3a9a3fec9cb000a016c08889c3097622dc03d87fd0066021c3f287e30fe24c64642807b189234ca642c00500f637cc33e8013014214c46248dc711bf1aec0f3825311bd3126346941e97ff1aec5dac50f0db11ff634684bb022233d467e87fd0fc62d9e98c941e916f1a3425d800500b637cc1fc83ef05a22d9c0198d0b19ea341c45b85311062349444486bb094e5cfc2cd8d2c96cf0fbc1fc82d1000a12ec02d81111be617c42f385df0bda021c3f1921916ce350c69f93b31abe1aec995973f1ac92d9e25d800500b6044404387e324320fbc1fc82d11be614c45b38e770d765cfc9958e7c96cf044425d8df328365bf435d86fd2656395a4fbc661090d22d634d88b49387355c68e8005139637cc00984b90a623be402d867d1386094c0f349c39be61aec05080330222270c04349cb800a016c0888df307f20fbcb738821010e1f943f192b5263227dc2378b6705a2080c16b807b139639bc70d8d1d1aae37040de957f01421f2c3188149094d272e237800500b60444b7380870fc64c6499d868d094e2ed469d8d031b4e02840a4815113961f1a5dac00500b6044404387e326321a34253846f0fca06f45da8d431a1636bc0509484976b198c088868d1be655dc38b8cf52e7252f468c49f79d96399c4fb88ad1c2d208699d971509723b2c26684c71d8e3a9c410954a96cf4cec0888b6716d22ed425c89f71a9e03845d24bb582222d9c2f885e70bbe17b45538d8b000a016cb7380870fca4ad45b486ef05c622b477c4b69ad6e399a5b3cb692dce4cec002805b022237cc35d882116ce5c547378e63010e19843f29283090e1bf4278863d01192d9e0888aa726762d9a5b4c111154e03846a18d570e2e354a5b3c2e31549297e72389fd8e1a393a4f5c4c51d5d1ff6aa28d008d6f4a3c3cd44858a1e4aea0a3ce43053a354a088cdf3028e044435b87fd0cfa18cc002801303ce094c24281e9067e2ffc03c807b00b627ac11b8d8f1a3a37046ab803502e20284765867d0a6214a477c8ee10d761b64278850f017233643f8961893d7044435b8bff0ffa18cc00280790cfa004c0f38253090a07a419f807b00b65c547338d431af6342c6d780a10a6200d40b88e77010a1aec4e1c7e50fe2237ea5a80b88ffb1ff473782311c151ff611b82291c351ade5058cbc890b121411c82371cbd12164e18e6e822319c424281c50c66001401181110d3e4f8c5058cbd0d6e1ff473b82331d2d1ff650584850c6632f435b80050d22237c03c85310ff9237e73382331d111ff66a382331a851ade3bd81118d6e282c2428633197a001403d80770d220444b8c87fd0a62399c10e8e3e8ffb350c10e8d3e8fab0f041e681668d6f1adc5058cbd0d421a443c1971a8d6f12143198005002619c40f48a0b197a1adc3c1811107825c6c1fc83ef00f20b5c10546b78ce212143198005002607a40118a0b197a07141fc83ef07ea17b41cc869100f2082c16b86bb0cb21d0439946918d222ed47194691843a088472f463380a23122242ca0b090a33246608a0b044e1ff46664485890a382c71396ee890b08b41148e5f03671e0c74041479be6051c0d98633090a282cba587831c5d121624286910dc618cc13f973d00260fe41f7926d2e6512163198a0b0ef65d2c3b9973d00aa1212348c6331416179c1f786910d761a7435b97052e951ade35d86712e911a4631981b30ce2393c72d8f0f042e0884b9e827f0ff23a5cb76803103ca3adcb5a8311098a3c2c3ea96f08c671a444f5863303661d343bd877311be5cf413f80132dd11a4631989eb1da6282cb838b690be25c942ef85e70bda357c25481b30d225b9c71186b7045a05e4a928e9693d71a8491182bd004601ec4f5820a8d6f0174787950d27891a4633886a12e0e12a4b9285f10bce177c2f6973d04fe01543fc801303ca4f0c43f83c11abe3b4c7878d951d6e3a5c02e81832de518ce35b86710d425c1c25497250366066c2f383ef07ea17b44fe973d04fe01543fc80130062079443f974f078213c4b7487730b520e640b2816f14be351c6b28d4f1a9634c4348859b0c65297e02e8531010a361c75387e50aee51324fed7250be2179c2ef85ed16ce06cc116972514be1e0c76f81b32e4a08b44fe4b6983320a1469080cf00a6144c26d46b78d425c940d9835710fe082c00982bd2e7a1adc46f8b691aca14c476d4b6983661a841ab820b057a21fc009973d0d6e237c2f385ed2e4a17c42ef877b14be))) (q (ReplayFast.packedGroup 6 0x4b609681b09a0f0c0c09796e29a0710242fd879911ee240c90191f70fbe06e4b3682a1259133f620a8609100e23e40d095eb244133e63008109082a068267ac61908861eda678d20323ee06dc1b187a299db04bc674c7470b1d3396210960499c305048f04cdd8ec60e6266cc3a908a10046050803b002133560a181b699a34b9c3d14ccd89c617fc2ea4cc18bae178465cc7472c1132d616982d701565782658c41d2b860d323afc6090345145630a81ae8a171d7c9ef43d98a1614542f9437580723b921b9c37507b20dca656c0370cc623ea642c0612981312633e828903cd2dfe94192b5287d2da602b94a493d7011433784889387088ca3f48df80e603d40c28168916f507c9dd95028c6f01d4353955085170c940ec41478c3a1f12018c35f03fd00160188005197903466f184ad1bcd00164e18111033606740a38005038e24840174005828e00149a88147000a270c6f9828b01a212a49ab8517116e06741fc819b07de0b4431b8fdd125224ac017463781a212a46f989c3028e0014ba093570a2e237a0a3c0d10222179c2f68075011e01c403985ab07de0fe41688aa714ea2ad40a189eb1b5d03460888df307f2179c1f785ed0c6e001403a807100e60b442d580d1154e2da47378e671b5e051c2ce8b0e96d3044431b800507de01d41fc807105a22a9c0688df32d7a051c55749eb9b560a7469941479d1a39cc264814681a318dc00281111be627ac068800500e20fbc03a83f905a25b245534637938637ccba0828b26662da49f3807500e23f2c46f8e8d0d3a18da46fc19d03320324129935709e2044445888de96d3270c5b48096916319bc4584b6993864d5c6f9819d0332032436a974100ea01c45b44b7382da06425b4d30d0c6d27f60a08da29397038456a49c38026011c002428b8332067414580c891bf2da475348b1808a22c245bce0b1cc6011445b4147828e39aa3fec69b00de48649a346378c6e17c42f385df0bda3ba476985291abd18de1fc83ef05a618da154c0450cde4c42068ce671cee01c49e340319be600c406882a919b206cc715463781d25c44b6385311d8d03466f38031055204446f980630c6e00cc01a87fd01a25b9c67c8d192a52343c0c1808b0fc64c649e28d2d0d3e149c4e58d2481a318dc01b8dd31be600c431b80390332067414589c301a11ff601b8039033206740d992951c26144c3fe4637806237cc31b974113fa18dc6ed811111be2dfc52fc07926a1237e1fc83ef05a603a4b63971111be390a4fec6371be60aa433881110d761a7436c86db0a26094c14589fd1be6145c289869d0d76018c08886fd0532297c166972f16d35c2c7554a5f9be6145c0888063010e5cbc3f18e3b243256024fec06320d6021c3f192190a521bf469d8299059a560470349f780464d1231bcdf3055200c431b8005004219c434e80230d7619641fa85ed13ee1ccc3a081e926761b6a4fbc0210ce21a7401193e28c6f018c08880870fce4b0c3f192190fca00142378ddb006237cc15486710be20fe42f383ef0bbe17b44fe82d713ee1a8403d8a5f0c6218dc3498d251abe371cabf80a11d9e1f2c0f480ef04160c44b76835702ee0ee252fc063010e1f8c98c84a714be16746e34a5f8a62167469949fd80c6021c3f193192432001403c807713fa129c52f93b30b3a36aa52fc00500f201dcb8f49fd8d261a6c72749f7adfa5b24ac049eb8042008c33886bb0d3a196437c85e707de0fd42f68eb2916f04446f98199033a032c06484f104a60a2c705866f1163121c93c931083671344b6940318026001402980311cc613140098005009e00c46bd80511c16014c73182a9022206cca758e5e8063004c15483f907de00c435088b12dd6004c9a8800491630aa40098005116e37ca018c031002600146f982a90ce222c40098e3f1c9e5bd4b7d40318026001402982a9022237cc0f6806119b227acb7a96c900621f8c90c93b303fa1a6c76940318062021a4f5c013116e001246fc06103da021c3f1921927665b6cb9148b78ce222c635d86d9018a1b6a410c17f16e50e161c28a7b02122a4a1c2c10f021629ca154c2a9099e0aa41c28df309524ccc4f542a99bde0e1403f8df3055222c44108031007200dc45b853911be270e28b8de291bf06640ce80d10516384c26f9332916f270c6f94821822237cc0cc819d116e1c5c06597410192237c129828b1102208483548df89e227dc46f48b79be604440098a5f116e13c44fe928313ee1c5c46f4a5f80a2004c088825313fa4ad44568dd293fb27f43f2808693fb0674031806100ba3b0a45bc199019d22c60888df30332067473380631162021c3f2839d25064ad446888b713fa0344b68937893fb13c428985171cd64c1c73148b7822237cc129828b115a382a458c199033a22c2410c7d911590aa61c282a9116e552c05a81111be606640ce80630d1a021c3f287e325064ad498c84a70e1a297c4fe8eb71042145c456825301a127f6330871713fa121a52fc0b500a6014475b8e230cc2548c38b89fd89c654c24e1d35711bf144c28b8eaa916f37cc0188039006e1c34410c199033a3adc4108e2285530aa445b8b68916300c445848b780f249b2154c3f907de0b4c1548e671cee14c40748d42916300e401b8e631c16208628b87fd85160342154c7fd00c20e1405a81110e1a) (q (ReplayFast.packedGroup 6 0x7841a8574180f60b52b9cc1c9038e0b4a9bed37d0f2d5cd61a596fb03cd5cbe33e86daae5b1d4c3d3572586061d143a08e16a7a71e4c9e957238ac65c86308848d0b155c6e8fb971b0dc659b2b8dc431240647dc0dc836701aa5c6c42f571fa3ee59b2b8dc23b05ad5c66b88807b05a15c56308920c86cf10cc9288367036d5c4616b82d1257b1a9443f4f2b8c224af2794cf351e560864794570b802a024ab84c8c7008e0074064426d84da5c029e1c615083e4f0ab82c56b0be55c06202844eade31d1c30996f0aab35becaac834aadfb23dc3cd5475887251d2b28c4432ca15bee1a58681069d5bd639a878cade74df43ce56f1825e4832b77c04902695bb68fb9250add719f493456e9885a113a152c42f23ee214c152885eadcf08f413356e3a44e113ab6ed22724415b6e27a8d52ada7184428c56d18fba243ab66c22f22715b267aa8f3f045e3d72afcc5eb0bba1632ac4d5891e5a41ec11290a8a21348e422650f78c065b227a0cf41221257e47b64f419e82089411890f6ad97180c20396c982120682b63c21920f55b16038807505a15af60ac936cab7f56fc231563b883a0cbcb1d4f419e8208647a956b78c96194437c56b58d4a1bea9c9c43906060e5cb30874d027e4e4ab59c233046e08748a256ab84363d5ab37c41524554ace2b4875b0e824aca9c8c439272259b2b31c6eb21dd47f621c91fcacc30c0c1ca555b816a556ab1dc27907fd58c620e812b018206a2b13c093118e01240d4561991ee47dc6ab5609a0f23f3c155909a913f227c3ca5605abde333c11a8cdeabdf332c73082391ce157ae0398162abc3398471a8221199538fe3098e3eab8f1a9c03c820cab874e7c0398092ab7b49441b5907aab6710e46ab81512721565eacb822d04424182acbcf2b042a3ca2ac4d5890446088479a5589a10608e47955581866a0ffaabfc853100950c60389430aaef45347b1822d220955861179060aab71f743af55558f4633f4484555186061d8c1cb554b80e605a2aa3c85506e55516023828ca3fb0914168926301aa1b8c8fe553180ea21faa92c4a90d5d4a162229284aa471f14859551f8aea4632753c6131d4d5436b42820900f616baa5ec303282e48bc3c894bca9df109c1d5844ca9d3101c8f64f0f82063c3aa6dc4090f3153663b687baa99f1d3492854c18dfe43ba152c2a50f4d52f6181922f08821e4c70b54b58e8e04a41a854ad8d461dba942c6f70dea4a12136d70f04d9529605a8294a91f0fb414a54858bb216aaa3fc15b0b5d51d690191f724a2565c0db546f8bb217a4290546d83964a1aa08c42d28214a96b3692a50371513692e875ea897175cb13543f881247b2a1bc5f52449506e3c9824907fd505e20e81df0e8a0d32a08c8f71206503e6788e76a81701c404b4fdd818e3f72a02c7070f354fe69b3922aa7db077c3a28350a7d748140db53e7832e0644039809686df158c9c542a587ba0a941b753e383360c1491653bb8c1210549dd81a0a7bf1acc9e7c7450f114f1e0ee812506a14f0e09596aaa7774974910539780f608329b9c119025600ba9b3d239089d4d5e4368450a69f107c9b35347827e064a9a2c0b504d94cee964886b24064bda996c63d27f14cae027940aa61b02d43af530987e60f941fc8ef8a60f039416d52df87e60f941a652b3860e1cca94ac34d069e01540f3528f8ec250da943c305005d4a1620e922d24920c1c32c526d8c221234721858a9fbb18540d84f0f8e6a0d4a785c2d31dd20b5a77fc5df0be25cb428f4ee188a63b840d74ef9a49252b41ff4ef180a253c2774c07910fd3b8602780cc9dbf06bc229804f26c93b6e91c84509da727dc32c802901cd382e70583529d9f0ffc92482490cb13b2eb8b92f89d8f48142244ec3883a0cbca884ebf80a6128a75dc6cd21d13ade03a82089d671b348694eaf865e0ffa755c6cf21313a9e09781b09d2321b4746c8f91d13102471d4e858dee1962740c48d250d39f6124951c9cef1f7c2264e6fa442040c39a85909cd710ac0dc4e678842031c1494e638fbe113a72fc13f0321396e12486c49caf0144a6c4d31883e34c2723c151036d390e2f485189c7f107409780c7036138ee36696629c6704a42c84e2f825e386a715c24523dd389e24786849c3712342c84e178cb2372c10283969c271b3c8744e0b87e60a526f7c42b089d373e1488295048a0bea6e5c75d0ece19626e3c2292afd370602095549b771a3c9964375895e0dd245bc69b116d208626288209b6f0184b654daf89725b126d5c4b92655368e11595769b3b19bca774d9989864fb24e1c4c31385341e3a38d0699db184c6764d958cbe5b3a145c66d0515363e221966e9b17158cb4b4d87883e57ba6c1c40d2b8d35ee11195608a47133c29141d38082074a6b4c6752a3d359601e944a9ac7010ca744d5f80ce51ba2b0c4730ac11f260e087c88487070412147ed83821fb2685c4111a15355e21995b28ebf10543af4d53808a548a6a7c06f2b01352e30096309a8f13149e74d43808651d269fc1872cc134ee03995889a67104cb1d4d318c2656f2143c051050d34be10f941a9a5b20d49844d29883606b25b4c67f16d1349602c94da9a431354a364d1d80b24dca68ac439240647dc68a4d19ac564b9c8f24d15a4a206dc3a6813f0b59344e2fc8d0f8a96187a685c6072d65) (ReplayFast.packedGroup 6 0x2d3c2e38c1c9d7f145c75f5841b0822a042de8b0eb03b611cc0e585f9566170c53a585da54216a2127c24f0d89616e3a2985a9c17382c24e585b83be1a12c2cc86d0895615e668861eb0ab0fac1f0834cb0a7009400b80ccb0970714c2558519e823abc7388ccb044a38d2b02c42d25d157beb0295eeb083171cc205349882e4d22753c41f1d4d51e62b39478b03b6074540584f83062cdab02d605046608dc7495139a6e6114a7aecf5d2271613620381a2b0970724147584988125ba2c23c5c70b822a12c22ca7f3087170c58158418b762a1ac1fc6c7000953e62b594f8b07b4aec24d92eb0cfe0d42b71c6730cee0d3264ac67509412db6b718b6d0b7a3252b71c5c30b6a2dbab59c42d2dc53deeaa4834c9c1701647054f5dad663d7410f82351ea93d76b598f5d04363deac1dc77f06a560e620f946d069e0d340e29372b06f1024b605479860a51e2c1ac67d06d153e618294f8b0672b447238adaad8f5b1c832583186a20d3c20e81e69d9f1074767582f82ae0642b64c67b09353afe33d8ebe8ed7110c3b597bea953062c0c494a8a92b012c04b4811902206da889c04b28153abe19c8eaea1ff1e3c18194949e933d2488990ff043208c4b6451139e9208e411196c8a1ff3d0c11290f89e933d2487f8215045a5b2287fd145042e3dea7a4d11321fe08847a44e0b883a014c02b8e0aa27360bc899913904723d4ac17d82f1eda088c7b2582f844a08848b5582d80ee01e4b30582b842a418ac0dcad705c22b1216fd81b05bd60a690192f8a50f492494383feb0330a8414e90869753489c22842df95a6606416f8ba8b04f01dc0388192b04b1cd4b71c4092dc6536ac11c42b3043187c40881b8b03f087c6a742df85be2ab2c0dd81b15760bac553581d8b862c32b52c6d308265a92c0dc2e105ca2a92c0cc2df1581605ebbf93d51c8d605600f8013027506d621a81b4b02705440dd576f8e7e5dba41ed63d107a59c2949d293032d604636880b704d51e9eb3882a3a4a638ea0dad20310a6217c0da82a306d90ab6376830108660b8cbf0823d1212204c42287a7036e0dac1564d158ac63452c07d2530f35193e33c864f0db160360ac82030735602e9c2959b0351602609181b09b17184c6c5481f8112207c98858078c2606ba94fc07702c9347603d929e83d734740f5867d0a316016060811f03515c2e038970b01c9600e00a801301c9552ebb8954ab003012c04957ff842a41aa397c72f061d580e2189602ab57103430195aaaffb19e43a557eb8c2a047cbf5487390e6355abfdc7472bc55fe60a8960eafef056c03881949fbb10847ee412d8c261084060812cafeb4d44b8857f38d8e399abf8c141206d5cb6219972cafdf1064ae7578d88825e32b41c1cf20ed219eb41846484b3102c12c83210626219a428c8510476210413457ed8ed20592bd5c43b2f550cae201832aafd7030c0d557e990d65f9e8fb9762afcb10243cd45698eb615a42d457e3a4ce23dabf0c23d08161fd2befc40f0f395f761d3832aafb723e471d57d9a4fe1fd418c8268afaf1da43c357d5a4be500abe9d3010e955f461d18ec6af074814bbe522baf0648aabe2c6110a425f1428f57cf851a1aecbe6c67d0db15f2e84c909b0e0a425abe4c76127615f1e3b187baaf8b12342ab4371874e0dc2404c8091b055f0e0278132a4b70bcc21e841924b55f0621c8ecaaf7f0c2c1cb51fd888247f2194c3010651491621692448e8716342c78743093d5ef62ab90daaf77193432986f8a54b009400b80caa4cf480c8fb92a482171cec300810b24cd5ee61d38326af3748ac91081032f355bd6b7a9220af6f100c8f657b5881e38eabd9d77f24ba352abd7c4152f5d5ec61d891091b055ebe48489111cef5e2473b57ada5a61e2abd5c3c508c55ea62c18136af4f011c06557a5828a583abd1c30907310a9615288f6af430dac928544f88de513aa6cd20323ee5d4cb3680d529b15e7e25c869b120d536637182daa7a3110ca6c48a7a3ee59c218bc04f114e4f42133c31704cd513e037944f1a9d5e7622187630f7e1edabcdc73524195e660f680d505a15e2620a978891b708f446d560f8866583a433c86712061e5abcbc20305a15e561229247051e0144bc9c67703d14d56185873f26a95e4615b9440af1f012c0f4578da40647dca3a83f32549496e122925b1212204c95242b38dda469a157c2b307b60ababc5c76902ba16babc4c80711f248ac1919220af0f1d0c39f8e84af0b19cc3a55783864a4882bc0c7430f195dfe2068603021e0682b05c609021e582abbec4270899496e20a8609100e23e492d52a588724a92bbdc0490265391e2188e46a4b71d7c92d879aaef31a7c3b75777900e0682bbac05929bd580e0a883712c0606dabb9c43d05e6118abb8c017003e024abb7c7430cb15db61d2914caed7009c00c80caad8f5b1c85457698bc6146abb3c47908ea162abb2c051009e0d2ab76d6ed10d55d8e21695f69d0b1bd47425761802604d2bafc34f00aa0d3252fc2d714be0b4abaec01d00260332badc02900360322bacc439036d5d5e21c8cf0aeab011ca345753887206e2ba8c6110a4217a42c9574f883e0484aac9668ac531804b14574d875a409a7b1c2231ec5579639a95e4ae9719dc3398350ae93144c36f57478ac65d162469290ae8719e436d41e18256))))) (q (q (q (ReplayFast.packedGroup 6 0xbc45db8bab08425e52405c42d23d258d417897af170d1b9e62c880b0ec618fc32d86e7191e497c375912f06424762373cc8f147228dc8c691a92346446c39b86cd0d92354c43b88c30dce1be48d3480b97b231643a68c71074a0c048d191d30d9a322464386110b16158cb018c8a8f472bfc188865b0e9a30744058b31173e2e841da8b630ec60c0c5ba9417069a10b45a3841f0f461b3c597890911f25c725d0c74d17a21d8c8f48be4973f0ea41d58b36966346348d1911b0d9a1b3c0228c14901730741a8810330aa5a8ca5a880b084e2cc45c9c40927f12cc65c38ba10752474a405c80b18362cc4367932117262e7c1819416a64317ec658d1e31943201c63cc8bb23c931de63b87690ec6329a63bcc7b0ec231fa598c5fb08121e6c598890117421f748f14c1b98fa32841818b31282e1b3c60d480b8e9a202c3b4876118f231fc59886cd18ee623c29c9258983b0b7417782f119622eaa405cc1d0ec618645cf87b90dc659bc204880b101e2364481871d1c7614e4c478c76983b19043a6876f0606505c8f48c1d19461b3c59851e9885a47a4c2452e78c1a56ba940c60d2c71474ea8f91a89f0319d433b91249eeb3dd42ba8f80a333182c2c54f5b842a3d6a8b1c61f25ce4942898c41b300d44162f485db0b152ef630b95ec9663626c8eb446bb02a5a021dbd8612e610c5e18b8f4b1efa08547af4317862e08b41109100862f445410b9146856708cc116910a83eb11ac33886770d661dec3bb81f525023e9404d87770ef602743bb877b0cee19c423581f525023e948cc8b3122b907d63bb877b0cee19c434f87730cb61904359867508d64664355863f05661b3c18b95bf05e605bc2788447177a07d45d783b722363e0c0228d53042e22048e9914c876f44148b18d53045a5a1443e8fa906ae4b0c19083b6a20b3d448988d4700720884440910523a71fac106805b010907d68cc86ab0eee1a7c3b9877b0cb6190431f86b30cee19c433a846b05661b3c18b95bf177a11b417984190d9213c4c4a8b3103ea458c88291310aea474c8928482a3a706fc0b7844710ee21f496191d30e6e0e9499088c2a3a72b3c0f783b6a2c7011410a91d322c620942ba848ba572122a0fac46d223646a48a681bd008a15d4245887711021f640ed8737118607d4990c1f32b9e2b428e9c1db042a0c848b14bbd88d619d433b877b0eee44748c68215045a45445988f8e862f1b3c18b8ac30d9e2b2c2dd85c1158e622c56444638c22162a159c6cf01360acc2318bbd14ed46e6022857506425b4a231c6cf15850ace04d86cf0e9a474c1598b11303a622cc2042b3ab7e0b7417984f1311e118c37e8539264246e40c18ad505662c4a990d25916e9474e04d8baf975e131488e822d2319466633a86770d66196c3bd87730eee4664ae051b99f1e3d447c18fa9008a15d424183b32641466636786cd2bb2156458c96a920d646e48e99199008a15d4b69d32109155aa62a68b0aa33341ac8e98321233157063bb867121d152be03a820ca2bb468c896821522b94a06896822d2345239e2ba88e696631a7c03a94af0cea19c433b86b30c821dec3b987772eaa0bcc28e83170aad11ae33a86710cee1acc31f86410ef61dcc34f8777312e11acae0831716612e3600f9760862f18349d482f7311a6254ad78629087a2e342f196790a42618418b9731032d2cc6c4e86cf17564a0459855c1b12e183420c84632b821192adfc4192b7d570621d989088c7106421f92ed08c60bcc37e528182de026c5decbaf030613148c64baf9f1e12b47cc4b8dac72573c3b7446b8d561ddc3b9877b0d6619dc3388675312e2adc23585c1155d11aec4e86cf156e2ebc20c95bf0bf60b7417996a9016a031c55986110b22162c08185e10bd2158cb69853908d616ec5c3861f082a4a040d2446b971a2ef420a81a51016236438e86e30dda11ac5fa4baf97562ebc2dd86112b822ec293cd279091562768eb91a3225a46f40a591cd895a4732c4dc5752379626620b985508c9625e75d8ab0b12b6154b3958938c165702c46c60b31196246ad7876eb11f18349dc8624b11b162c2f08628b1171844ae05125a24a12b488e4d2d88060bbc3678d2cb113182c9065293802a004c04892928d7b5ac436c87930d794f56b3793d5036d621e6c193d519a95e9618097a4b10b0bbcb8055e386060efcaf1588388120bbc36796152e016206177844ab0ff0e8c225587d8d621362c3dc40d034161e603c92d2b0ef10e40dd581383c60794009863d10fd55461e09550ad2f184cb4b4cad846232b2717c7471c5d36be01b8daeae7310c4c094d07883e341a145c04105155abe20696ae87f30fe400286c707ce0a4a054c06f015155ce1129572aaf30894abc482980de20a2a3dc07728f554de0229536996b5ce465a55fb886657eab4cc4092d3150b6034942c97ab04fc5ea51db88da476a681c4371a051ade2fd86b6b0eb10cc616586f880e61baac1c7690b51539e3a3976729ce527cac18590b0e72f74ad98bce986f10b42148427186d61c6a2b834aa96b0f34a5a586fa212068aa7cc11529f15aaeb55913f043a3dd2b55c2332d5544d67b3913504424592c36c67f094561ae92e92f4b0d310ac66a586780f64d8a8faccfd0ebe0fcc8fa5865a5ea2b02c31c8bb0c3d618600e801301912046408861eb08f) (q (ReplayFast.packedGroup 6 0x18742d1946b1cfd327e669866726425b4c6758cd30cee0a743c987910bca17742f581c50e9a162c2d485750b36327c530989f8d621962b93cccf0f0633ca990ccd3053a553c65b87810ee6333c677859b2b090a7614e8de9097232fa6b0c5ef0bba4d045c385209aab17bc2ee851b0c6614626a6cd4d19ae132c7644d4d897212cc66d4d458bba17ac6744c35896e335a14ec04b053a5e4cbba8c3523a63b3261ac29d2eea012cbc98c35095e37c261ad1d31d610a76c4f807109520a7461a8d45249a358433b94191a9a12ac6aa85311dd535366a685311d7149365d792ba9ac34764c504d45853a351433b868323b23b326a2cc351dea3b4414e8ec9009612a42f785dd03ce09f428f92bb23b23b34a0c87071da930d6c4f829d07e20fec038807505a21e3c37f8c351d9235442958ed4986b0fc41fd82d10f1e1bfc61a8d551a83149c6b04c358f1e1bfc29885291dd50a76254809b07e2627c038807300ea008c3c983fb0f220fdc0e28c351aa239046de8d451d9a19dc6a0865905a239a434f829d073e3b741b58ad09a8b627c0398dbd00ea39041f883f71a8a0e84111835f072a2aaa61ac4b71869351625485dd0bd6474c990953d08d25c9a61acc351be23506c4f807500e212a41fd83e907e219dca0c82db0aae59ec17d4c35b13e0fc403885e500e601d41fd85eb05a249346f8869f0d3a16cc1e685a31cf214c46a245a387e20fdc1cf85a317ab37242988d348b47168c6a08d4917aa359a2d1d8a31c72396472885a306c60a8461a58a38a623a647888bd58436168c5ea524d87e20fecc4f807100ea0b4401187930f22071432c867703be39c492682deb1433ac42558ee2b13f12a4a4a544f837e513ac4eccb92a792ebe2f785dd0ff22ebc28f589ba6823992c4bc7131dcd625638b8e68b1231e3c37c4f039e021dc47814bb58f264edcc4798910e1a3bac5da8f06b1231e4c73a8bb51cd9623e38b870b1cf1622e3c8878f0d4e0e4c3b7554180aa5502365c6cb09055e562578d42aec31e4c38b871319b62ed4671572f8e2e39eab95c7131da15b663bc8f02a57f14c46ac807701ea4afc0b480ab02de347c01986ef2f3d5b4e677877719e55ade32e88faad470b0c37f568580ee20a2b40c0592db14fe69fc8ce6ac071c1487355c18066021aadfc4bb00c21e3c46588d124324c641ce81fd094e0a642cb86ff1d3214c46a4947b02de022aab1c6870f1e4d0474a87051d324edc46592192ac531163758c44aaf71e3cb5b55778e0a4d0474a55218e0a3a62a8fc4fd090d521e3828df526831e4c9a053f98f261c14671934184fe5cba99fc36b1b693aa699f8cd309723aa299fc4ad098a335a990c4b71d154ba63868eeaa50b1d942d45279896e37a28ecd1d9096a12fc75451d99d9212bc75651d3896e130c75451d1830217328e6c185253546fe745806f1c7146f6722806f1d9146e673c870b1cd946d63c98791038a11d43418658a35319942ba84f50905464e346868f1c814636330865f1d7945e6a9e854f2a9145ce1309310a2a301d4a4a5125826a59cc09d511d8a961b3435b51198cc212bc9bc510f883606a27f2c5750cd61cf234bc59b0d2e1d5a17ac45f05e93f8e7948231044a41820dac42b08060c0422481b510d50ac621482e9089e0f5c1584fa98dda4ba27d2c42b25e53e3e20986cf0d6d3e063c79284990f17ecc1041d183a2321a09ec80711f204f49104f518072199c2444ef18cde5b4a40fc2610452207a45bc215116d18d6a6a859d0c6a173439e88dd11493ba6039804911d920b66af95050fe620b2644c4a90916321e34f86b498ef55dc11082151ea13076274851e939b27344e783a31389306e1ab957a982b00dcb954baf84fa34925d0c1790b3a17325cfc061043a021a5c3c27d1de12dd621e965e96c7135c35a4a378d364d02405c7770ef642ca245c1d10cea19c43bb8a371016074433a86770cb61dec3b98777224a430c256804523264744a908575104a1b342454b478532353a598c0452a41294640581d10cea19c433b865b0ee61ddc5284b2fa67e0762528ca511f4a13148de4a5194a212e426291b494a31b3c3668f511f523e3c2ba82a9008a49e2405c1d10cea19dc3bd8777175e202c33a86770eee294488e8227042a45e48a893e928ba3f948df853123692946ae086cf0d9a202c0e887730eee12b432d8f812372474251bd1cd2379202e0e887770ef619d48c684ad23251e8e832907b042e3cb2373c04503b50c6688c8575221d07d6bbb890883a307d433a86710cee1acc32d877b0ee61a7c3bb86ab0f461b9c0e88319178a2cc41d48c4e863307443bb869f0ee61dec35986770ce219d40fa86ab0f461b9c18c8bd1074646348d1911b0d9a1b3c458431983a21ddc34f87730ef61acc33b86710cea07d435587a30dce196c17883af22e646348d491a3223611b439b86cd0d9206f46a988771186202c18c914c90173ba4b428fe323260af429891a686331a6c8c941d18ec61ddc34f87730ef61acc33b86710cea07d435587a30dce1d340e88c65178a0bc48f441d18d661d8c1ab87770d3e1dcc3bd86770ce219d40fa86ab0f461b9c204874d10162f9463b8a5314a20bc41d7842b08a246348d491a3223621ac43686cd03a20c649018d530fea06dc0dc8877014a053ca43480b901647a416e82e905de) (ReplayFast.packedGroup 6 0x21f4340954f2bf236443a5882102fe15dc1a081930fa23a4c78082212542392243ec5a30b9a3ac414b8cdf00720a7477e85751a8e21dc43e888126324aac3f5839117423c046e192a11c9236dcb6c8e928b9b0a5c2e68cd3044a08dc71e8e6529ce4d0475c87051d6917362e685a3052e1e445308a4b0d02553c1a095f90e95292e2d1829709ba1734530829d0f2217742f5858b14961b1c33e9341297632746758f170aea087c5268cc72daa1c346734c9d8f1e08dc6be882102fe0f3c6cc81471d05292e2f585dd0b16168c14b84dd0d1a1734530846f053a32745258ceb046e39ea525cca30aea292c6558713199532ae33082371a8e3a0c36488770ef2230c3908e7e9947338c11b8e74993b17ac2ee858b0b460a5c26e829d0f1e32747848ce30aea08946518e4d29ce1bac7834c9d8bd617742c585a3052e13742e68a61195632746b08cea993b0a742f785dd0aea1b3c3668c172a4e3272655d4e727f21c14a738f130ef23c2a530d5ef199e4d041128ed31c721c14a738e988b9b1a342d1829709ba0a742f785dd074208e411182352bde334c6638f1726821734340954f1cae57e465b8521195e15dc27e8c9c8b9b334c1d08ceb0aea628c65d92a10f110a5e2d1829d00960a5caa784692a020c442e68cab14c2360411182351af235f49a0945d1b261c146cb4cab853a168c02582972a9e11a4a8083110b9a3a1cc4d8223046a38f4732945d0e0a3ae2530c29d0b46012c14b954f0d0211a4a8083110b9a57e443a857710ee4c6469a8a610ee23a92530c7930f2217943c785eb0b523a842cd93c514c232ac8df93370dd63a6269ac29d0b46012c14b954f0d0211a4a8083110b9a1a3443a88772632507c2bb81e70bde177411a8181000e366430e8d351cfe4d0413e85210aa934d611198a917ab1dc472e45cd9d62364474985771e06001e0c0859b000e1f4214bc5a3052e37c22e4c073030a600214bc5eb0bba162c025829d0d1a463414b8ebd0b9a507c6e694d3052e17222e6c29d110a4a0c6b18d9b2e3e172674e8223046a395473d934128ba3c243828f0c852f0a5c2e485cd17aa1de414e868d283e221494185eb0bba162cb8f8ec497ab0a7434685eb0bca04fc2d5879107e21e3c1fb83950ede1a8c5ea8223043e3a64abb8e6097ab38e471e889d8aea628a2e6c5c9052e173434bcdd9044637822e6c7930f1e17346d6821f314a1c149328dc88b9b012ca6945c9852e46342f585dd0b160a7434b85c90aea15e47608db91b0a5ad40c495408b930a5c34b804b0b461e2444e85c929a636e22e4c59b053a172445288a325064c642d880012789172614e85c90b992276a698dd08b9b012c14e943d0b9917263c7805b00e201cc69a8dd11b5a36ec2cd8db10b921e1430e845f0f891a5e8c6868d053a1674a0f8885110e4a0c955889d0d2e15d424185c909e24b0234bcec11c7a1c841b58696852f1a342f585dd0b160a7403a829717aa507c443889d314e15d42bc8ec11b0a1c8434b835706c654c4743863d2975629e025829d287a53525eac5eb0bba162c8c6829700ea012c14e8bd529a637446dc8575255e50f60b78092a55f166c95787d097ab17ac2ee858b052e168c3c442978d1a0a74a1e86a72542629ca0f8db5046a36c4a2e829717a9629e2f585e5254216aca1e874d0a720a743c78887255662a4c55989b0aea629ac4dce871d6a08d4c4d58ab8d1a1c1438998ab0aea3ae4a2e8e64b157628c6f058a9a54250f46da8235314a36c4382945d1b91629e2ce8cab0b9217ec8b158a59b624d046e258a382f65352c50c3570b2e237abcac6a7044239224e9d2190f261e443c789d317ca196435386a31c7a3ae43798d4eae4f2f8439d8bc4ae3f012c19f818b2da75dc409c5313872e088498956b59c7a3a1c478c06f11e1549e13e8520a9cf1e4c3c782bd2d693c5e671934119953b1678b8ec52f2a3682a5dc0552a4d3b4e74a823919c535861128e5493ef15d43668a5890b71bac53745a39da6168c33b87930f22071435886590bca17ac3a685a90b36254a2d1cd611da6168c33b829d0f261e442ee81c50d6219644fb802900365e4ca73885b1cca3b043bd96d31d0d216e188807f0072216c3b9877b29764a84b8f89212da6087471c571f9cf6578476b54bba9765b4c73d8db1030619ac2ba8634ada708cc49054bb9d3a36d4335857502f218d242dc31100c639fca5d887f06ae0f04750823303060ee442d8088a97739fc72c821d12413c2e14e8eb91e0e3c4401c86670722221494185b11ac63c34aa78d969ac335849a082dd1da619dc35585390f261e442ee81c50d6219644fb802900365e4ca738f0b0dd61c7638e971f11a94c8636689449e171e3c52e8a690d9a3ad42bb85751b26553c7844ed39e163b4c33b9419053a0fec1f8944705a62b543c786ed16252ede5f286ed176d3c2e33b94191bf13b4e6b085529a730a7c5db4c9f9bf214c469c45a38b46327c9a086330f261e3c6698caf26424f8401f8677053a1e4c1fd879107e2071467386930a6232cc3588ed31e160d5c67987770efa33bc675859b29754c866658677053a0fec1f89419288e339c66382d3053e2edc10d9726993f168c64f8ce28b47012c26b97932226026c04b805b00e605bc2f2867728320a741fd83f10bd60744a2382db079a154c2ab85b31ac2))) (q (ReplayFast.packedGroup 6 0x1448da85c9249a1fe4410869d09bd17263c9805108ea1e4434185c9266e46d4350988f13ad172602891b50d06172466597610e1e337c34e8ce68b9321f402891b513b21c5c3878a611df63c1c5e3869f0c66172478880331b55298602891b50d0e0a743c7869d1dee39243198d1f006629824ecc06310fa01448da9775053a1e3c73a8e350c6634340198ba11ce2623c4ec80870fc648645a386fe97431a744ea4a61a742173243ecba117ce21f40288d250d8e0fec1f48a6105262fb4a61859297db014469286c707f60fa4530829317da530c5f54bed9daa298436380511a4a0fec1f482930a56530c6a84be780a22e848da97750d3a2f9c26a953d013604a46a24beb8a523502530cba10a7201448da924d14c2135434e8be799ae149c6734a6180a25dd429c8baf2a9249348da8059053a0fa41fb8a6109be5fec96787670eca5334aa58de11b4a37c44758dd897bf4b3cbba4bd384464fba5e3ce79043a39425d0c051236a1c445d087150e0e39c434e8e78974301fc29c80512eea0c448da924d175e5524530870709be2e7e34e869f0d423c4474c8e5110af060c42b4b67a976200a530c0510d0601642ee85eb2e51292ea5d858e93b301fc1fd83fd07e257bc11b985093af149c77d49d58a4e39e2478c7051da921f63888cde8dcb3a2c1f883f70d3e1a8476e93131c811b2e0398d5a80a301446f445cd843a0184a8c8b9e8b63232c37288c28b4751f42d84297843e3762028c051052e37b2240c7930d3a6242028c7930f1e1b2c9f086cb052e35542e680511dee120438a8e7089031e3cb5188f080a31b2c02894e7052e35542e684810e2239341128ce30b4621f2028c2971aaa1734365848107f60fa43c7859300a202d414989d50096497c0f349d58e22328a2c9c79307f60fc43c786f90dfe1a94168405189020a5c07589d500a2275c71a82370b26331a4ebc05109020a5c112821f0b26332a4eacd0d043e3422478c5291ab11b2e2938df88b47012c2c9c071280d120e75687171d61120614b84811aaa1e4c24197cd1d69120e14b84811d5a120c3888eb0890719dc14b84811d5a1e4c3c881c50e0e3ae434e957b0cb1120614b8d55053a1e4c3c881c50b46120c33b848109ea29845ef4481890619dc2d1848102060a5c6aa829d038a164cafc87910e961dcc3c083111dde3a3c2bb80068b27040c3c987910bba17ac2c98eed14961b3453044838b46120408182971aaa17742f584830d02164c36587111dda15ec4ec46cb9dc63bf427a857b17cd120e2d186670902010c14b8d5508de0a743c987910f1e07142418ee309ea275c4ea8beb090e1b2432c88770e0e1a1c90c8efb11864cdc3518e491e021d3c9e644838b461c442d18667052e0a743658e571a36120c4e946cb8b460a5c3898e6c8b470a5c6aa87930b465f3477345a38902040c14b829d0f261e440e295f90d961a042bb8be113ba168a365c481020657e414b829d0d961aac26c857717c11b2e24081032bf20a5c6aa829d0d962d9c2bd8be109b2173447846cb82060fa42ee80b509ee06c45f38b890af6043c0848efd178e2ce41e686ca89074a0c4669118890317742f584832a9e162c2404b679e1218cc6954a6193ae627a525c57517c112062408483052e35542e68ee72a9e3bb42ba89d98d9a2f9a4e9c03f2a3d17363c997cc8903120caa782971aaa1e4c2e684f5090219dc36c88f18cee1e4c3c881c51e123b5c32c869d1043149c78345c98a4e349a240c4f709ea0a742e488f117c211fc240882113a6347c7728cae90430a74774882113a718cc6fa48219a22347c4108cfe91e30a5c26c482180da00c429388211a1203ac693487d8a523572410c52919ed1726aa78297053a52ec19f867d0b923c22365ce9d13ae1e4c3c883f107ee071433b86590d421a7c1cb8e551e2a0d845e945cd852e35544eb829d17be1e4c3c881c509b219dcc4f4483852e355414e8d8d0b9a2f7cafc848317ce136c2ba84691b35173627a84f71b2618cc67d4483852e0a741f483f7038a57e424186810cee5bec6cd85c989b25c9a241c7930f2217942f584830b52367c2cd89df17c6168ec3e8658890736343c9878f0a4e49946cb4297853a1e4414b88210d1a120c340954f2bf21d2c1a08de50cc249bc6c085a31b3e1dc46d045a38f261e442f2878f0bd61d342cd88f10b52277c5fa8d79266e1bac6cb448390421a3414b85a3053a1e442ee878f0bd607142c5918d09063af435788cb119e4c64961941f1b7217342bc8d850b92137466997270722394c188833f1d82165c2dc8e8713a60ee431e937a8b9b3af42f585dd0b160a741f483f717c2137402585c91b0a534c2e68e86890717ac2ee858b10421a3414b85a3053a0dd424186cb17c21374025971f10fa22f4465926f2632507ca698d6c90fb1a3443e46cb8aea15dc675971f1b35120e410829706ea1a3414e84830aea15dc6758d9b0b924bf46e68b671195120e410918d0bd617742c5868d052e168c14e83e907ee2f844ec84dd0096120c2e4834f03d22f2433e86cb10fb49bc6cd46cb8d1a11bc45e8737119a232c93788c325061b2c6c944838f1e2fc434685e50bd616ac5f6859b0b3a16646e69477119a4a0c241860509c61fdc48492509043168c6f845cd869e0c8c5e442978b460a743c8829709ba17347588cdf00c6) (q (ReplayFast.packedGroup 6 0x167c86647958b3a166c81a473d8e7a3fdc2ba8ffe8e7b15e42bb90be8ba314a47ec4485845612122e4c5c921a212dc86245c9899212cc86345238a46425c117908e8a4708ac11390a8890b0d041179168868346541139182853b135433a9418823b0b9caef4051808a1222003c7910f260a7402884750d0646d42e4811d06823a3c003856f2a922ebc73684851dc6148c99b92e88a47391411a8ec927de1c3477786a31dd5121608e85c900a2001c2b79549175e39b41a08e8f236a0a7434f86a11d923bbca508e44800f04742e483411d1e01448da86872eea0c4414e85e507e20fdc2f584851dc61a7c3508ec91dde16a41cb91bd31461f440038dbf0306363446f8cda890b04742e483411d1e01448da829d090a553c6c681810a463bac35286a31d9246f43e88eee8a47172408e83411d1e1214aa78d8d030201448da86872eea0c44341829d0f1e1b8ca438e6d046a2ed446792c325560eec2e884470c3a1f147794485823a17241a08e8f00a246d4343977506220a74776865f0a463bac24294770e0a08d44108ee6890b172408e829d00a246d4bba83111dda197c2918eeb07d20d041fb834f0d563a3c34388cd1196237498c873d0e423bbc3538ec91c8a46f4c51822303fe1c3451b8dbf06ae39b42cb88df09be49321a0c5c9023a0144bba8311236a1a0c14e85dd0bd60d04a5d8eed0b1e3634aa48579175e39b42428ee30cbe4ba4291c6a50d463b248de8a611ddd1216028977506821a0ca5d85dd0bd6163ca9e86b12369047624280512eea047428787472a9112164ec89070a4612140289775023a0d04aa787350b9246d43438d250d0611d414e879307f61e441f485e50f1e0fdc2f587472a923f74288829305ba4a143ca82390446331c99b93f88f2b0c4459c8b3b167e2fcc2fd85c30f292cfe2dc85b5032e2cf259dcbf50b6a2fda3cac61f2d6622ec1dd88f925861e5446793b696732fbc5c585fb19fa31e24ecc0512eea17742f584d3313a026a483c051120e54f42688df0920f0144bba87470239148e0289775023a0d04aa791b5053a36044838ccf0a4605fc749869f0d4213443728ea1237e54f42b787d0920f0144bba811d068246d43438059053a134c04d80972a7a05bc74580730ade53546da452380a25dd408e83411d160474aa780512eea0d046c08ccf006a05fc3418475053a1e4c3c88063120e3a841c887d1111615bc3f595490a4602242878e391da64cdca90490780c604740289775068246d414e86a30d4e3a6471c82250e1a558c730448580a25dd408e874722f104760289775023a1a0ca5d85dd0bd6163c8bc83cb0f1e1f14702411d80a246d434397750622349414e83fb07d20474a9e954909a61344288850f052612147498cdf1a3e060c0198b291c9208846db89070fce0a64961943505f512160288d25023a552428883fb07d2143c14982dd2a7a134426991b5090a276478b4b298d4e1e224ecc7890d462f4a242c29d00a246d408e91792a7a1344aa4850f090a08e4bba83110f1e060c3c687c5088e0eec70f885c890b3a545a38788823b01448da86872eea0c4414e856f090a134c268811d199e3a4c74e8e8b0cbe018c5308ea10d4e38e411288bd11964c64adf941f1b6904760288485091a134426983e92eea0fdc1a7811d02524d3c2b791b50d0e0a744ec86a30d4e2e7c5948ceb19ae339c663865f3146088c2988cbb2d0a32ca594c2390f1e060c59c8b3f16521d9c3b2841516662cec1518d56973f01448da86a70d460fa4bba83f7069e1a1c14e8cdf1d9a3bec72498a31b861d9c3b292be93b3014424284d117bd21f6677859b19ad1216028977507d20fdc1a78129236a0a74242809b13b221f45cf92cf01360a745db8051236a1a8c692848507f60fa434188d327f20a4a5e9c70519cd2ede11c984e973f0fa41fb834f0252026c43e8e95259e2d1e351952093b30144bba83e907ee0d3c0948d25090a0fec34188d30526026c2b791b50d0e0c4414e869d0d3e1a844ec8ccf1d163a5474c8ea11c7211bc35c8391037e221474e86650e424f724ecc3f707e21a7c35083970f1e2d1c5cf89d917a22cdc5db83ab05e62f625a3c5e50bd616a46638cef19ae0d842cd8c7a93b31a8434f86e50442018c72c81830fa121f61f483f7069e04a47498cdf03062cdcbca92ce90431fe473645c993b201442e491b50d4621f441087f9311d20864108ed08b9317245a389d90d562f7c0284a4b882a48ecb8e45c9968e172402886830bba17ac2348a4a968f276429c80510d0611d43c987912a922ebc5a39337311d2f1e31387c497433b542cd8f1096cf39a42cd8e7e968f14e40289549175e2764c4780510d0646d435185392a922ebc4ec86ab168e2f1c5b3954f29761e225a3c0510b9246d435185392a922ebc4ec977506220a745d08b46978f01442e485392a922ebc4ec829d0af25cbc5d0c4690e2e39a47308e3517a639fa5b3c7171af92d1eb97865f0e2e39a471a8e7f00de298639093c526a61cf24ecc5c900a2276426a8df093b3172429c8051236a5dd402c953d249a27645308b4702520264038859317d52d1e1f483f70e8e0d3a4ecc0512a7a4aec2e486830bd6275e2348b668b93275c2e48051236a2764530cecd1cd21a743878ed493b3275c2e4989493af172443e80510ff23b422e4c87d0a72) (ReplayFast.packedGroup 6 0x7a44c989e3128a26dcb4b8a630e961cec8579073044e08540e7909d21122804179820c9327216c1e789a9087e1efcb3c84650832190c00d831103d2251483b8993039e265a4d4c9a9128a24724d4c64310b60c441e7865508ea11e4b4b874b1352279c534873b0b6a42bc53783a52f1628d24d4c47908ea5a5cb708439134a480c8fb81b724a204fc3a685ae934b17ec4b1c8b923c9216e59f885b134a2cfc498885b147628546948121298e258c5264999a18615dc8014963967e2924328864308ea1b6436689a92175216e65b8545128a266448e847509b2194432184792d2e258c86d86d90efa216a4ccc94501a224742aa8963a98e479c7c789ee8f47565c3d1493192c6034423a8479135a286c4a2893113be26624d6c9dd081225144d689b5132527762048963135a2774498847508f2277eb4b96e093bb034450d89e3136b0ebcb6049ad92c6034423a847910da23e44d689b514365a5c6a58a62936b26b443688f9126211e42fd94db0e6a4e2cb7049ad90e2224c4a280d1136e26762fd91e492c724c44a280d108ea26744db89b50bf6258c43688f929b61cd42da8e331359258e4ce8945132610244b183a92ef926761e68931005a008c23c8ced024232dc4ce87351b0e0c0c5b9499d926210242fd94db12061f7c4b1977d0752277c2da89dc92c70f344a2899d12c661244fb82f1132527de18180d10036066420f81211b0e0d2cb9a8735000e48bc4ad8d031255258e4a2891d0606192c32180230036066420f81210696001ca7089631393110caa8499d92622514068847508f228bc4ce8a2b2d2e16d45134931af1624c44fb8cb71392258a65bc0d112b5272665b8cff07460ea44e44cff8bf61024978977c99bf224c8f24cb78bf627dc204844701a20f3465b94db0e6a337cbbe886b23ee58d43a68cf78f8a1e1a66fc3a9124132debc589f711ee240c3ef8cb719be0ea44f3842719e1337e8fb92032f1627dc51a8cbbac6a1d342d7813f23c132debbe844d085a28d2659c5e70c5132be1799276934b25144d24cab8c2e16a2651c74b0f1927e636686cf13f131ee1e7809298f3185c2d54bf5928a26825f9c3c926912ede21e9326967f2edc25b8b3f08ea2fcc85c4bb788ea42d459fc4ad17e92976334917294b309841544a55808a3bc24fbc61b14b120462188810935315dc7fd485b88ea42dc86989f721ad03464a286510c862974068860d0c1e1b644d486cd0a7e434a068ca5d128a18b40688b3f14aa2edc42d86510c961be463c8c7a993b149c8764c7b8ca2192c37c90c90a562fdc7e94c798a52149c5fb8fd690b719443258475218a189c26c86f90c2e43543bb90d90b36216a5fbc023005203925f3c77d2ecd295606886510c9626943078bb714aa2fdc5f386f90dd643525fbcbb714aa194432586f90dd643225f3c0d1176e2954294852723fd27d68f389f494bb29740688945167e26943078bb714aa19443258be717ee1be4b314be794ba03444a28b3f134a183c5db8a550ca2192c63d4a5d928a034459f86510c96153c5f389a90c1e2edc63c8a5d18f71be43758df897cf25140688b3f0a9e194432186d90d9a2f9a63cc6510c962edc37c802300522fdc86790ef0a6203947ed4be7a1d237d45fb4b3f8ca2190c00d8475005206646f189a51ae6153c06589a90db2340427e8df281a311d459f8c7901a22f9a63ccde9095e2fcc6f84be797ce2fdc5f985c897ef11dc23c86210c4617ca5f3cb3f095a433a59fcb3f08ea2f9a4a2c94508ea2fcc5fb90b5096e42e25fbc945095a25145facbf30986431a5f9c4a90c96190c35a4be7896642d2530c72114c12f4e5da966e968f61ac6854b3b8382070c3fa4a4f85d24b2227fc60909fe5c724a2ca4f168e252c5e9894512b5296623c96b8928b2514304861f17ce296452784751176201c47c8b3b2cde1d7c910971d020602d439a86c72ea2252a5f3ca4f17ce22ec40388f90ebe13f4b8e4be7928a182430f4a59928a182430f8a4f08ea22ec59d8be714b1293e4a28b3f0c1211d45278be71176187c4ad4a4f949e2fd44a28b3f17e6298a527cbf5128a2cfc527860908f22fdc91089010fba224cb3781032e8a187c5314bf797ea1cd44a586112ecd2fd64a28b3f0c12256c30f88bb100e23e4b37857924412fce52c8bed882a447259fcbed167e11d431086231bca378c91b4bef820659ba5f6c475216d2f7e20b8466975f10b422649458a7215144a28baf0c1a256a4a2c19f0ca2190c00d80290db2032c4a28bdf08ea2fb427c90ba97db11d47db4beb8c1247925f3c80711f239bcb374bdf89ee13d45c54bb5a4ba5c7259dc80711f259bc2bd9220949f2cec527854517692cee59d860d14922f4c52686510c8611d436c86cd168e42ea59dcbdf167624225efd6392c5629525e9c47508f2182c5e9858d17b31cd408193ba97a711d423c9198976f1e3c30c9236976b17ec59d9862975f11dc23a96ad0a361b1c5cfc0b517175134b8e4b478aea15dc9dd4b3f88ea430a59dc8f9100e11d4910966f0e6a040c2bc859114992ce6b559134903f19a440f4b2f86fe50e2530c66d008a2cbc7f248c580ea23124ecc05d099a021a46ec05f11b9241e90c931928e2508a46fc063006e4cc246ec03702ee08b404448cf88261b3c2fd879a904313dc9d647d18cce274a3cac7952056)))) (q (q (ReplayFast.packedGroup 6 0x330a400c779000e23144008dd51c0235c46f2822b0d1649ba4e8c2050df116c62d88ddc900301d4a6e45b19c0a32ec65b845f0ef216c410c89d1099e30d404d8189031638046d288011ae1274610c868f0d5e233446592b5243227447008cbf2756026c0c48da493a3086401b8c85115a0a6496345b19c0a117c3c784830f8a18743bc877f197606f465b8ce71bb238046fe94e70e4237e42d88231197e01d4462809b1ae205bca6e958b1bc916c634596cf13a216c45f24ce7896e133c7208cd700ea53748e94cbb800e375265bc77f19bd2766003822504623822241cbc71c0a32dc2418cbb13b237b43858df8978f32dc6f849d9978e39c473684c9178e39b473880071c1a198c71a82190d1e1b8c3bf87790d5e39ec73f88cd11964ad490c828b275635f46d88ee911a20e744659219119a4ad473880071c1a198c71a8219199600dc64289d9115a076411e84132ae5337e00386630cbe38a266dd5650d5e1a2c72c4cbb890632eca738ddc9977120c65b8cbb237239c265dcbc71c09232603a88c9057650ba5e3c5e50bba1e3c22f8bc6993f1824c374bbb8bba17aca2d4593800e330c1308ce2890732dc241859317763b8c38a8ef69777164c38b98968d0b001c3428c9f1c411a16130825f1a45164e16e851b0f2619ec36d451b800e0fec1f4828d26662eda241ccb71be2120c16e8e05000e1c5c835822b25d23ab4003906b0f26146c66d84c70b26094c36f974309e23bb46a99283119a36543bc8eee8b27131c003906b008a1e4c45888ad09e2209436c92b90cf2351c776451b8a361e4c2c9864524d21b6412984f123b222c228dc00707f617bc1f485dd0a35164e34285930036011c1fb85eb015652a404a468580e2164a28dc51b1775120e65b8483196e381434287130e2a3b8a342c0071dce388477b822b097e1dfc00d8ef7000e1e4c3c886851e1232ec343868f0cb2071c7264cbb800e388402285a2996f1e0c7024c9f84c6341264dcce70e12338a621cc171886098464d8d391c99310e2f585dd0b16001c7048d11053e310a60bc5eb0bba162c5d58c171a22326e1098229198d325e0038e351c1a085c6654c4b800e0fec1f4828f0bd617942d48e7919ce2e8452884b91831311637786eb18952db63778c4493ab27547364a51800e38941308f0691c71e3c3798be48dcf1c843368fe511c61f6436786e6948301cc476498f8762254a1fcc01b08820914181922f27c606741fc9765005e60b4bcb494b882a02dcb26494587e60f941a5493980b23494a7d94de92431a7c52886b4923b073c135420d96da08323b5c01727391c9e39397be88eb006c3b58e84841b325c64d85b916e100b6b3891f925ed00a61df94fe8047100cb0e401b841a32dc4a2891d12722904014802d131e10b44a58023003611d42fd84090126136c29c92f305e2248249cc735127129a664f886a927300a42fd94db19be2402014c0291271263e4c785c314d12fde2018bf6993f480c8fb8cba97ef0ec42264be78c321eca5d7c5f91a31256e2fd8d1892571514433c6eb2c09192e2038bae88ef149c86c40d181aa219a014c47701a2256c32580230052151407285051256342421a8c86967f17f468c491588762452526c3bd2599291621b8fa8932f10f4179926290cf6064b044477928a03444ad8867132e11dc29c8f8e92ff104487b494b967e25fa48ac3bd2a35219e068820d10ce24544ad85c312950ace159910b222a08cc7a542b385663df4114916c85670acc1138f6e942b10e466a486790ce184c5f38023041a006c049847701a211d426e855690cf008c106801b012611dc309841b01a211d4328855709ba1e04bb3447988f241da3dad2330f6a089c115821322891ed652682152d991b767de907104ca4392328c8670139190e21f87b488ef1b745fb8477142a291223bc6dd0ca2190c23b84750bae1b6c28c49f9883652e236ec6510c861b7464f89f921a5327e068854512b52fde3258bf7193e37a2688c0071c2a15d47144bb787f62eda684c0e11255340e87c9107043a3d0a526d133043245aa4bfca4d0b8625fa680cec730d126de20b89b699ff603cb364cdd885662125fac0051c96376a5dbc007051d29be1e9879a946b104413181a28c9719443258a350df1298e1798bb6949343142ce902c948b194432184752eb61b6c28e4a418c265d9a51dc41b08c128d6068802d12b528be1d1840313eb5e0c7234953b0d24814b604927828640da016c545124e1874016855512a61efc7c789f517e9254e2a28927041a245449c843f05b216f44a9402d8a8a249c106802d0046245449c843f0f7e0b640b28953028640b2493c409128a3e3c35b891d124e479c9904a2b8bf610247d24a27afb621b2242c43f0909286e2a596a8890b1efcb3c4341890a0d0250ac1990c2a48da500c53f09c6567a4fbc1630b5d27be3a38e3293cf073c175910693c71cec7ff45038a7e140a4efc47d216d27760a08fec936f0ef4a594931882e24c2280ce3b0d9a23fc4488500936b0c0c2218cdc935b12c479a49a98812587a4d0c40f106a352a4c9d239034124c618183bd069d216e20494ee8cab10ec1ca44799e7a085c846420d926203441068a450bf6216c23a8479128a2684b4b8a411a96240444991e51489083642d831101a2192c32180230036195423a8479079e) (q (ReplayFast.packedGroup 6 0x17bc2f285dd0bd6337c2c98e111c12088c3ab87551dd236a403586e500611d5e0038e111c12088c3ab8da902f60d7c9d14757800e38a41fb83e9069a17bc2f285dd0bd63ba42c78d750af23184372c4b728a1164e034811d0b263ba43aa86e50eae39542bc8d788dcb17742f583f71dd2163c3aa800707d20d343728c608eaf047434780690b261a1466f800707ee0fa41a6878f0dca559463288cd11964ad490c81d903aa00f420986cf000207f40ff963d0dda57ec41d46e5800e0fdc1f4834d07f617742f591d3099212dc0268ec91db24c3c73981851da2163c5dd8d890a2215e468b829526e1164e034859302391a1611782191c71164e93c8de91bc2376445b8da4823b01a47028df10efa047428dccbb13aa3782235ced906423a2a08ec0691be2146c70285930efa1ddc372800707ee0fa41a685dd0bd6047433a804d0942163c77486850eae11aca058fca8eaf013414e800707f60fa41f8953528160a54b99446b8bca0fc42f585a907ee0e5c2ee862708d51a162f283f10bba1df42f58675009a12842c78ee90eee16a41fb86e5072e001c1f4834d0366189ca058fcb08d71a14235879517951a1662a8c4f0b76314a235c46b1c724cfc750446b842a39641b18dac823b0fdc6f88e050a36164c3bb83f100d21df43728397000e0fa41a687930bca17743c785eb0b161a146308bc918de3144219846b0d8e19c436d85a9023a31ac62e875307523a8208ec7c318da153408e82f3185511ae2f585dd0b16001c1fb83e9069a17bc23587568d0b0fdc1f88397000e0fa41a68d11100215d474e8e550d0a3c52400c3f707e20e5c7438e3d0d0a3b02235c6cd0d9e319c603852101365cc4063846b00e606423abc5eb0bba162c00383f707d20d3474a8eb51e12388472685750dcf08545e446e5800e0fdc1f4834d07f617bc2f283f10bba17ac35097552a625c1c35a8295073219d4774858b0a421d5495386e51d6a348c37385751e111b9e6038b9d016e319a372c6cf0d9a30122c9cdf11c0a01a400383e907ee164c6678cc312421df4677834d19d60c8437286a12e0e1ad467186750dce334a372ccef000e330c66783f107ee331c1cb8685842a307a2c9cdf11c0a01a40038dd5124200dc2c9867528321ad435086e50d0a08b410b8e388dcb12e46f4468587ee0fc435083970bd617942d4878f17ca1b945f18bd10ea62e847508e5911c6060cbcf45938b2608b46f045938bd61df42ee858b000e0fdc1f4834d1bfa3aa4b93451b9be21d5c702806914821df400383fb07d217742f5851b0cea19c42c5828f0b2639ec4728ccb1cca15d42628c608b2717ac2ee858b000e1a142c98a51100238a470a84c52e4d29462f585dd0b163a745e39726900320041308eb51e121314ac3480197562e9c19084c51d79164e3428007199e330c2c9970319d51a160038bfb199e089c661451b8a36193435a451b80361e443c994190eee29043be85e50bd619642d486a11002146cb72868511ca2d9caf08bca8d0b146c1fd83f10d420b4c2f585e50b521e3c64d8a511a9a54d43428bfb17662e945d886ed17412fee003822904663842528c6a107f60fc41698c9b17f61b943778c4a90030fec1f8941905a629043be80070f260fa43c78ea914a21b6436d828d0a2620045b68e991c4a3c34ac38eb894a30fec1f882d3000e0fa41478c0911ca305c6218a5098132f1460182ed192d2f1e74384c5199d290600383e907ee29023abcdf100d2381400383e907ee1d5c520c77d06991d5e70280691be21d5c039877d0bba17ac5208675009a1284476858e94831df452085eb0bba162c6f28dfd0aea31842568de88eaf38143be806914820fc41f484610bca17743c785eb0eee16b43e28627178e162c3ab8c0918b2317c2db8c5c981332dc60447578bd617942d683f707e20e647308db10eae39fa604c00707f60fa460a82ef186a0a3c6044cb78bd61df42ee858b000e0fec1f48b67182a30d414782ef180616dc6034c358f265c3260ac0070f260fec1f48481182a19c42898dfa982b0fec2f783f10bba14841748a5f159d2f1ea9a851b1ce61a1455e4b5f87565f02520c77d0eaa01243bb8a410efa0fc41fb83990de2001c5af89d51ba92d7e2f585e50b5a0fdc1f883991b6a38e4750836b0b3e2be24eac3211bf923960038e611c1a0c8473d480193aa39a23abc3630b3e314a3aac0070eaa384471483231ae91d569928321064a3602342c0070d0a383468682651ce91bc635095308b63001c716831f1b3d120e0b98b5b02a22d7a1c8cd65265e5702034c069178d0a5e03184b928d501a624184cf1c0a1de403485b109060a5c1c844e580c23052241c5b10906139461a91d31ce612dcb9544e58b6201a47029193052e17942f5877f0ef2337c2d48cdb1196486498c84e51cb23b74697981f279a507c6b3829906ae50546e844e58bd617942d4829709ca17ac2f285a9000e336c46688cb256a48640de8e191c82097469793ab1a2e35446de804700e253d2272ccb719ae06f62cd8be280d316c424185391c0a001c3bc8801196e339c6618cef19ae06f4331868b08de30d43bf937919d6233446587210b364c6447293dd0eae1d54253843300d21bc427295c499cf133c2d88e050906200465b87790723001c6ea8e011bd2198c1c893b52d9d32de003822b046e) (ReplayFast.packedGroup 6 0x41c6b74ccf87de333a673c0190056072c0e2834d06961d1c09a4ce58a9e18b2667c1c7004200ac0e58cce99b710ac9f58cdc90b30c7c97f818110b1335e4f6896d020e265265bccb71985334e36d8cc6999f0e54665d7ed072d331e131906f04be4262131c26504c6418a661c1c7038a419483d8213211d32de0e381c5305641e21b8c30106e132d629f95e899371b3c3668ac4992f499c45c4c6d8f6a26f2065c01d0026032a635d717036d319e305848d251617a42c64c6186060efc1a74c5fab621d2a62ec6010fed316607a845298ab0b8498f4c538f7a13aa628c55d2c59313e1ba8d4a98975f64bef4c43881258542274c35879a064260fc6190f8210fc3db4993880e264c3254bd1900e23e4bcd49d58206201cb3748b18b1e4b642c547d9a40647823d6c42d0ad3100c30497b08a33001c6ee8bb71baa30d41158df08a17201c47c966f246a1e62275c60f2cd50e46260839089070e0c75b4481806e085c030921b28450a2613c828907fd0c3630c86fe853b0d8c1af913c84eb413c1b0904284e7076c14e869d0dc6009c0e580190c8a194c5b1827509020c34139851d08020b744a083e78a7e4bba139c3e704e60bf420d80c8861b07240e5802707fe177c0cc85f11be61464bd396bf1281076e14e869d0ce22d8c0ed850a84eb0b0417d843f0df5076e34e86bb0df21a743388b630d761b6414e96e5050a4c54141827526861e0c3be877717a212a477a945d0f1e1efc3d683ff24920bec32c84750586275418687310ad2307c24185db0c2202cc0ed44838f1e12a42c585f309d6076e615954b04a613c48f3813727023eac241866f1aa622c444087d903b64e0c85290b10e7a4aba241cff72052428c18f848298570244047802e8a171aec34e86f9293a111424086710db21b6c1418285262a492428587b70bae5da260fc69d0ce22d8c7e54c17843a4eca60ac0792ae93026055804f0035301e26295389807191c1e083030c9218f44594bfb8ec633d25e8c69d2885161698085850e952f2e20482f11bdd0046b3780110ebd2f261fb83e9000e0d2c3a54bc78c2e49ca5e2d2dd2b512eee35282bd165e082a00dc01b241d2ec600d92929757006c89c4ba7803660e25d2c01b1d9d2e8600d946c973b006c9434b7f80364dca5b3c01b2edd2ca600d972494a3006c7424a4180365e1a4eac01b1f01274e00d8ef891e3006c98448ed803652f2472c01b1969142e00d850a91c7006cb6a48c980363392459c01b1c2d229e00d8dca9077006ca33482380364d32400c01b266d196600d8658805f006c017475789825b6a372c68f00c2198c11680370dca508c3ab8089074e532cab247578cc64efa372c68f0cc608b4a19465b80c255e427245b187824b3208ec05529c501a60348f31095a3cba034c4c5097242d2028c4872d2a1222018c04d0939000600d800100a200c40e3811d0d5601a43c987910cb61e2435386590d0a19ec37285b11d321c1474a46e58f1e497a32dc01b0f261e4433f93370cb61a160038e8b045e386232dc0070b62384474c822b0462398466788c90a6235222d8c007045e08d411c8e251c1a330c46485311a7907566e683211b6906f601b805f0111000600d80510d0a00c40e3811d00d2001c3c985ef0f2217942ee85eb00025144346814b037a075435386591166196c3aa937911964c64a0f8e53094e36a4661805b072647320eac5eb0bde001c2f285dd28a2052c2d48be2837b00c400085eb0bde001c2f285dd28a2052c034811d00a21a1435583e907ee06f43a685a918c661c43c441bd80620004003806900a21a140e3879307d20fdc71686a711660d345e2414b800e165c2cd859d1c5a622c6d4400180d20144342800707d20fdc000945706962f1400d806900621a143c88793038e0144000867f0cb2515c2f585e50d4e16a40a581bd03a90dd645388f683ab3a2c18f8d88829716c4750400180360474034803100a2071c35587930f22000433d8b290cb10006034811d0cc600c434286ab02963a547688f090d1a4de419088cd11964ad498c878903b2507c0008dc5094e165cc45414b80d20474331803100a21a140a5846b0eaa1a349bc80571196234498c839d283e37841908daf1b9a33ac03d88ec8297001c1fb83e900d20d3408e866300621a1436781d518064ad45db88cd29ce4de447840518d0a00c408e80691c0a32ec6f28de10cc608bc0a5875710020dd476c86e5008a198c3c89283256a01446a982a903b215bc188874b0cf21b4476848018cc61e4466b8ceb1b3a4de418888cd25064ad40288d53055215bc3a586790da6338a3abc7571bd11b9646696cf0dc91d5e11794eb0296198c3468d9d26f20c4446688cb25064c64028941f0ade2004baa875690031a2c6d247578f22366c67d874b13a619e46c9468b81ea06140248b7e8d0b04748e9811d0062133c25b84c919ae3b247398ed111e2539c3898e688b27013ca9b4031823a01a40188de1000e32fc6ea8183195a37a2018c11d00d238142c98cbb0cc61a140188ee90ee21d5c72c8e391af21a2c97f92b5119a1abc25b8e408eaf37840188ee919761a146b8866325fe060418f8823256a4b0c46683b92aca0d8425b86e58ee23b72018cdd919761a146f08da50cc60d7c03593f1138600c441584b7256a4bfc6f294571b11164e08e8069000e))) (q (ReplayFast.packedGroup 6 0x724010802b0396116c1e491f1082e25b44f883ff02c627f222dc7030392072c22d83ff0dba119a22dc45b0836006401595dd0266335c8014703800a1184200841708361c0c4f68985013a26540e381cb038a1f0c3df877713fe280c1cb89f108661824675890911761c1e3d287070c3d26160e381c518d91c0e36780048dbb1e0c5fa4005800a492436e870292f7340c7b2821722651b76329864512f61b743298645038e084c36d908492f7071432986450db641ba4b2d013203e0c848034703937a106c2008991176a18243298645038a334c0d146dd8db64262315c1c903961064c25983f07fd06d61d183012c1d03264a7899901920f144fb40c98032253c064841b00562664099802102c606d422c9381122506d601580211332058c4a780c9083625944a787c3013a00ac4cc8019026619140e38657038a185cad7964b18be176431785ad0ef64c5c39e89da8193253c3e18999038e00640e480210056072c0e295cf0c5604cc06485d90bae17742ef83ff02c61b742d681b508aa1dec98b891e836b4e040da46dd8c562592064c7030032009c31580c90056266409986530c8a1b6c4a787c32b9e19340e480210cae072c0e295af2c7218a40b4876f0bca179c1ff97bb087a263c7fe86dd19ad18ae4a787c30c5a573c38189990c9a00640e480210056195c0e580270332183cac9862b09d656bc77085110bca1dbc0b48ce507fe5eec04a843d131e01a4818947312f51c0e4a787c313320724010802b03961064ae789850332183cad7862b02d2179430c83ff0c9a194cadb87030cae1dbc8f381c7038a3374aec84550952263c84390712062432445b90ac931f1e546224985929e1f0c20c95cf0c9a072432b81cb038a18b44c2860d19ca56bcb1c86290ede17942f383ff131e612c289828c931f193432284550d6a1e2a4c2c6530c8a07240e2976b0db20a524b2c94f0f86266449689dd1225253e49a8999129e24b448989a9128d253e49689650c1e10244cc96391226257c1d896c1131e21ac4a786171a2925964cc8645003200ac32b8133130a1d2c4b2892d1232251c08389e2930b26643059639125a244c48c87ad12bd1406010802b02c911f623e85008c57183cad781991332006401586572b5218ac09c88f30ada114c1f484210a1217ca4b2c99912ca26123d9c6530c9a1edc4d587b29a0b1834af34cfb8f0633d67f18f292106085c836499ba0ee42cc18f899a99df166c8674ceb900e23e4bc4922b20c93376329864523ce108436c984a9793071c0e593bc9333247c4cc86530c8a071c00c8021038a24d43e183cf26c22f2404b854f12821b64366915c9793266449a93610a724ea416e83cf125a103c3268645038e07140cb8f4917921ad4b1c854f12be0e044a04bc9803200ac305860f027527362a1969293332f2421584092d82113c4cc82f11389266616e8447038e0e8c1d7899913ca273466e82e9137a47f44e049998c8a006401587bd0c3258e42758bfb2b5218bc512813b13312f26435920323ee2f241d0842b038e072c49683a3125e06dc09f83950736110c3a6925112bd2f2643688f9100e21ac9018409038a2f24832892d2166352c91587bd128e24644af81231cbe5d625e4c4091791332e305963897930f1c43688f910d6480c496892f1c8e253c5e489190c1e56bc3bf8d4b06de251a5e4c8f9100e5dfc4a3860b2f3527de0e380210056072c21d8ccb0ca906d60da897493bb253c48c8609310e10e4218895f17f624ba32ac1c7039619524dcc403131d26c6180960a935310ac4d449ab888a1bf24d4cd4b244e2fda4cdc32127752606305862492cb25ccbd9896492ef153c312496985e247b2152d04122450a6e40c890f2bed06d667381b512e62774015802102c6050481341b5836a277485941b5836a2774015801919ce04cc4cd81c903960a941ff829b020e3fd214dc29b13720c044b4810b135525a6bd289b1084a0c042b18969241a175c2d485ab0e9a04fc9ae49698ee2008401589f68f57071c0e28f4913210a962f5878f0bca36043aa81070ee226e4bd285a9136106d64ee802b0032339c099899b038e07144b282a512ee109c0da92491b02384471c83250c1226a41098968836b0a944ee81b50536262c4bb842712ca10340e396c118d621ac8fb95bc8537071c010802b0f56058c813907b06d642c20dac2a512ee109c4b2840d06022774015801919ce04cc0e380211302262c222816312e22f244c28ccf130e054472381b510261fd414d9044999f186cbe44bc9838e043cc0b90091fde261c1b5876120292606152897712ca27740e38427081a5ebc63597a122990a964b289dd0056006467381330042260421e843f02c625c44c58bc9081a0c040e381c5202e453488d9057064a0dac1529220979310fc4c5843d12e2194c32687af0dda42b24c0c02b0032339c099899b0c8a195c92485eb0bba17943aa8bc900025d1435e89810d9a3a524eec02b0042058c015801919ce04cc6678ceb13ba25ca667cccf19d70e941d38968999f339c0c0897293370064010802b0332339c0998ccf02c6266c67589fd12e533ae0158021199e058c0e381c519d638dc7078db31afe0dac1928e9f1d361dc47514ceb838e0714675831f1b4e0d7c7034ceb9aee0d7c6b5499b8056333c00c819919ce04cc4ba899b1422) (q (ReplayFast.packedGroup 6 0xa3405a984b0d8e2e2c48c462b8c56265c1748928932f18ac50482e7139d18ae4d589351332071c4cb862b0f1e5eea4eac0c70db1270622283fe93570bc448f499985ba00144f982f113790a86ba982a12cd92656329864d087e4d624c7c03d260a4c4214fc3012ff1034606896091fae0a7c7e6498b85de26f24c3c1c7038a261c8469077042642824c3c987038e07143c19316930f071c0e28cc3196e089c10d9060930b340c10982291ea925d621597d11c8d25b62a489de929f380c924470185d21c04b38432b87460c04195462b887a0bcc31547b99bae34dc1558df68f6718643dc47a388820e7a1a9c2dd08ae255c49a83478a8a28aa19ec0e10dde14fc7f4433b99ea1e0c3d142eb883a0d2a0b1c3a9089905162158c6a805724640a2802b068e111c4a78ce707c210741758447129e1ef40b1842b131d0bae223894f038a0b644cc895e80570d1c0a28919088e0cec3a6894f07820cf44ba8427088e253c1e083a1080e0064015898b0e0604d439a82ea867b0cec3a68347028a2464223894f07820e8400c802b131604d41758735067a1dfc9dd898706a6261219dc96d068e051419d891886a7185c3d9433b888e253c1e083a1080e0064015898b026a0bac39a833d0efe1c0c78c8f1b084a4922175c447129e072c0e2835307c20bac223894f07820cea4c5c447129e185c010860b0ac61d1c906929b0b590dae39a836a92db0d1c0a28919088e253c1e087610eea0cee30483a1039207144b6833b146227944b982f1084e280c621986f083a1b1ca52433b874210b44c3864b0dba107419d886d311223e491889fa92db18244ba898b084e261c20e896c92e748c41778ba8868f0514223894f079a2464223894f0c2e0d1c215844712e60f8420e8163131f07144ca898e868f1ef43b087b285d71ef416c42ad8856620a14ec1cb038a50320a2c1450c32246422380190056072c0e2894f0f7a594417587b7068e0a741d087752b5204d41a9841d0856182420382ad12d90a7648c81450f7a18641a3842b0c120a724b6d88312d90a76223894f19ce107400c802b038a0a74ad48135304a0d421a3c1450f7a186448c82eb00560084b28816d0f1e26ac223894f079a1934322862d032a06441a38b630f1926ae92485018bbe32ca175c447129e0f8417583cd12e50bae1f08447129e1ef430c80190056072c0e28ce705d61dd41a995a902690bae3de86190f6505162808447129e05141d082eb19ce10741f08919038a26664ca8163838e072416e81632f760b4a4cac6092d66612439a886d13aa0d42280c447129e05141d082eb19ce0f840e380210056072c4c583ab0a0228c2175c1450742111c4a7891905d610ac4c7c6093106263c4b942eb9232051421683a1088e253c010802b05d605b40c883a112e60f840e381c9020659bc40291f719e25364b388a0692e7072c0e2834d17b20d2a175c42d0c12101c0e381cb27260bac1f0874d2aa90bae0e381cb038a25ca0a2c91905d605124c7c41d14050bae203842b05d6263c09f8c6a85d7111c4a783cd05d5263e0e28447129e0f3420381c72cc2615439a870292e70e6c1cb813f07c206dc1a5881302065dda175c64d0cae1dbc8588447129e07141758a6b0b3642920a2c447129e19340e380210056195c0e581450ede0f0467383e10a0305941ca42eb885a101c3048972828b111c4a7850112320bac20e8447028a253a4c3c42d130d26160e581c5130905160e581c50856261c5358a31131605149ea8985820604241a9874714c90bae223894f0a02246420389850856263c4c58a0305d627924c7c44d10d647dc6ab895312e90bae1758d00930f101c0e581c50c121c0c7878992930b111c4a785011232101c5148a6b2f82261a4b9c7032bca264a280c1c7078214041cd497187563b2a3d7c6c72fc9098e6638fbb04c3098c7d882611f65042e180810a8f5717eca6d4703adba113236ec40722125b2a1b5c10331110ab6b60886b10da480c40396cb25f2289214ec93505de249213ac4132239058e0b189e905de28220b1c2e305d227ca002c2ad079602740b1800507c20ab40e581c507960d3421e81c70efa1ed44c282e31381058e002843b055a0f840e581c507960d341a581630dba071c13a87710139058e08187350796008401581630e060484aee877d27761eaa13ac7af053a09d4824429d86d60a7489947afa2e20a748274703804200ac0c281628dbb001421d89f1087a281c21f8a310ca6193432286fb0d9e1b6c8c3454d88261b3c2a686b688b71bcc070965c855b001421e843b087e1094156845b143a280c5188a0f081e08f418087f51026577497c898a88b70ab4002845b2bba10ec21e8a07004200ac0b197f112e1116eb3882ad000a10ec487881908b61b74508445b800a10ec497890f10322424002842506025f8422d42ad924a194c32286db0c9a00143d782ad087a10fc3818a1d140a1b3c8c34703800a10f421d843f084a1c0c2098a31141e0c04467823d26451c0e32986450db6193400287af087a10ec38186cf230e281a381d645119d0ab60648005087a10ec21f89ff14e228b450682ad14311b76aee92f912e5116e97c95dd12d9001600283e908ce1b7400286530c8a1e0c36d845a8dbb00141f4846088b7071c0e28df5262e37546ee82611379001600286cf0e06) (ReplayFast.packedGroup 6 0x1ff40208f3b09a60982020c7fd0952196c83a808321c208ac800804100ba550c6d1881d0fca3efc87392b50cf6145c4568253011a039a40ec0830e2643823fec65b20ea020c87087fd1e76017438990e726663efc6d184bb21991ff6026881d0ffa3efa40ec22b0cc6028412f898f0e2613c49e490e68ffb4ccc35dc71321cd196e04190e1219a1a0c38985310a52439c8768bff21b113ce7ec90cd0cea135427945cda1da14c48664083810613ee7ec90cd09f3075c33a84d109e75064145c53121d9098686681d78a5243620e9c5af0f2a2a1a041d0010106004c03b807100f240d479d90cd211600d40eb907503a6427ca789793191212e41459329146d074e01a821d137d03b638490e6810737fc0419075219a299484580592002074c79d803502fe12e4130909f2e7a2e1ca78979321ce3efc129828b0fca1f9c3f892ab09e6436429384f921da02e4161809f01d913ce26885572a7a1874a22428b9bfe36dc858950f13c90986041907503a63cec6ff8a6521160874800817f006a01844df958f097240d42cb80890fc648646a78c1b2799074e02c84d52815020e800826121164fa484f828b21b254d42688fbf219a020c79d804d2815020e12f8041045205fc0318dc1010643c43f292b503a61e04858428ba0020984145908a899b03ac876428b81d632748664261a19a084c79d804101c64364a9a8fbf02fe12e410b8061011209543f190e7297e00540d941d784263cec10b803700ee40d44df90cc81c7075c87082131e76085c03084cb219a09842cb8a37111620cc3f58d4f2b820a640718fbe84c3075c87082131e76085c01b90cd137e40d426582612002018414587e3011205bc9b1428b83ae43841098f3b042e00dc86689bf206a132c90c94bf28f6353c055816f0532149c7df90ed04aa5274873426183ae43841098f3b042e00dc4df903500c2040ca10817f0fca1f8cac792b50b2e0a2ca3d90f10f02065a12ec4cb155d084e03894c883af035403781d71e761334385865a83af01bc84f804d219a149c87682c3117e433425a806f213e075c858949321e9075e10c868f116e1fec8008185206901be03790cc81cf1c3487640a98e2e4362037c0e700de12e479d406f81ce01bc25690c080df039c03784b321b101be0548d2109e21a6c037821305ba0734739953521ce3efc13081d7007a20b440e95711fb1039e05482dd039a039c79d86bb21b2135c12e90c11ce654d4873829104c22b0a12ec0a901ce3cec35d90d909ae084c673882b216207f60c4809a81cf02a434d806f006e07f486c80e71f7e278c2e68669145a0a64873949d21d907f601b80a90d3601bc109852721da139434e87e50fc64ad490c8a5d03fa439c14c93d681cf00dc05482132a6a430433780e7103a21dc52e93111aa6439c12993da81cf1a6c037921903fa357c14c80e91fb102a603790e10cc61ff40738f3b13c602a2073d0e10ffa1c3410986bb21b2039c12e881d104a1c4c90c93192572439c6978a371ce643049d689eb09f613cc65a855d2ad11ff625b90e081cf438425b80a99f7e198c34d806f04261ff479d803719e2486445a8c851fb20a6405580e700ee40d448380a9011133c601b87e3010d1ff6331821329024864a838d2f1fb11aee35d871721c11aee10985291fb201c435d8fbf008e541c40e88772a6e532486046bb8a4e43b438b90e10d3a084c38a90e721ea1aec3be87fd21e22074a96482b8d1653ac800468b8d3601bc345882b110a508cc508a3699cf084c66bc5af0f2a2f8a516c4e5266a28b2669c2391e75331e858822f20ea3bd48738cc3a8ba1f4638290ec890712a486090cd067e422ca2e90ed090642c411790751dea580a241d45d21da1a343e88049200221d443b9319283e14c481a8fd90576120a3e8d4cd29a605bc0c5903529aa15dc800433f8d1a086411190752162012c77a846929a6439c87890350aea507ca6a888502ea4a0c80087d1067e3efc13e94d0996f1a3488c926f1196400498c8cb38d96507c81a4c8980ee1e52636c48b2f01317e30284e30ba9305e3c38c890f1923be26288ee82d3005c009816897f7012ca854ba988260bbc5d4879a97eb10ac5d591e09077055441d4bb7a4be20021a0c34120d52ed6650977e97571024409920311f221ac45c97e5089e1c5430f4b29880e21ac4369203100e47840ba81a093e70f044f9426d85c209b2144c0070511252e303894a88d711ac504411d800e0472538c4bd235129ae1d397a48c6f001c31b4a65800e54ca526c0072a2d28c63059636945b018460b46cb80921b2a514c4192ee526d621d8a4c8e670f044da43ed87da1cca512c00729e528763de8bfa943319dcbc74a1187d22eda507c6d51cf928360038e209413001c70c4a07800e3892502c0071b51280e0038e1c93ff001c71649fd800e38c2054c213015127ee20597d884b3099412c48b3888222ca4fbc40d245527ce2208b2884db10a413649f1ad92382a4f6c41f175527a6003963a93cb001c76148ed878223b24f1c03d1b8d277e003951493bb001c75748f1879a5fea399c3fb11e10c2e185873293b75e3443549d582463f724d5c43f0f7e0b6229ac4290ba614d4ad1889b07ae398a4ccd4b51a4a27ba4cbc441125d18ae4cc862b0ca6191416e8419309607240e2828d13aa0b740e481c50832)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x17483a9443219a439c25880630d26296498d84a68113149c866405180a24332041d0f100df1df487a4051806a3cec85886a100a261e49cb8fd9206a05dc0ca85af01c22d5a028c0351e76018c25490b1006643046ff805d00a201e49f480eb023a427c87690750d2619bc25389e3110a3efc94192b50b2501467ec8051015101766ff8e01045a08cc83a909f00aa53c4bc982b9066a48b2028c0351e7612a485885390306018c01990c1007214c429690ed057a427c1198c0711de1f943f190f125064ad498c954f1ca641d4318881f13d656342b88050806b1b2c03a92d30d4254c42208dff144a41d402490b1038e00cc8608399061200bc01a84a909ae436486685291fb24fa4055909f1f7e089c4104035809251a2019c03521c200cc79d821309e500d60198f3b0106134c86c8717213e00d4845945d00b900d604180351112234403790750cc612a410c9564806b00cc79d8083095243343468cb3006901be04180331e76134c86c87110e2e439c3fc909e8067433401a806f21c2022483a9529216237fc02b808d206a2934845822101ea060c0e284b901323f6403b8c091f7e00cc045958f0fc6165c90c93cd06ae05b204cc06f09f24382046c03500de438404490752a5242c40c1807f027e06540e94089a19a01bc87080890452085c84f908b27d21a847ec8d6903ad022603790e10972018c01b80992116023481a817901121f943f192b52632507c34990ed01c613e47ec40e3a7d20b3484f949d14ba439a046c0992116071c01a806f21c20234278803700ae03d49e5807b216200bc6d78087013e1f9487887f128ae134486c85d1038e4fa4604909f2a563efa04cc03500de438425c805701324364a9a81b31f7e439c334826511bd026601b8098811b00dc01a806f21c219d402b849f219a134486c808d2116085c04cc9bf206a14a47ec807701c5023601a806f21c2015c8668b6921e2021c8588675093e134486c84a30ade12a49e590350b5e1e540468229213e4fa427d408d82f206f45f487e7255614f42e540878cda00dc6d78321045a554a037c035010612a4037908b219a1a340468b6921e2021c83a8231195a22f40c18179119642c481a931900f60e0cb6f92c4810f00d4046808300de422c866868d09521a0c04394bb2a9201ec858856f314640d2046c08d21b201bc84590cd0a523f6403c81ff0131023604184a9006a14442878fbf21ce023483a823104aa05bc0bc857f2069023628685110106123c246806f211601fc01a8057010e52ec00f807b032a23cc09a406f810613942478289006a01bca5d907480df02343f19219190a0a643f292b5051208940378037115a427c12982f521e91396046839d11a2089404184a9006a2da4878865f2ac9023604184a9011a139483a457f81ea015c24685110a1a23cc069408d8512023401a4289844a020c25490b10dca41d414484a92a710a263478083095200d43f1839d243223449f89477206a43c407a8b692d3e479cb40408783fe427c11b90cd00c61a3404184a9006a37fc7008683297642c438690ed0afe3efc0198713010e439c1ce88e311a251dc8788b692d3e1cac39483d905121ec416586fe8aff08dc866868d00fe020c25486ab006a060c26f808b0a220e745b488d128ee43c20ffc03500ae37fc0ff8239046242c44ef907483ff43343468083095200d402b8dff03fe42c44ef90750afe40d40bc941f265206f22bfcd3f006907fe01a8183195a41d43418e57135e3efc87380332d6d039e11b9223213d026638b909e8107020c1d086ab006a515c3c44083806a42c4041808d20e9020e85881ff2116026479d857f010600d40738d3f206915fe0b78cad219907fe04c8f3b006e020c01a945721e2197c03081ff02de133c3f4956483ff01bc84f80991e76018401b8083006a515c878865f0d56133cab281ff119a0d5c3c292b508be525c0ec40e7899e05e459b4099806a062c04d4083806a020c858808d20ea08c410c8f3b118a422a046c6832975020e01a8057047208bc1118f3b20ea422c5fd86832a7a04a40f4405d8e1643b2020cbbb051500d6866900100ba3cec0bf808321c2133c01a8041213e1a3404690b104721fec47d90750cba1fe4873408d81064384346900100ba3cec0bf84cf006a010484f8dff011a41d402c953f21e2197c2bc88fb29ae089481a908b00f6277a046c17f1959017602e9075219a020c870868d011a198c020909f2002026485880e711122344357821921165174876870b0e0a436473990e681cf020c870868d009a507ca6990348153174486c4099845e1fea046c083011a438202ec08321c20174046c4b7219901768668041213e3bd4873808321c2017438890d880bb020c870868d0d06010484f8e571f7e013480084d32816454404b8fd9211601cc0df942d20690106046808321c2010426980a88083020c046805d20ea1a0c02c953d257601044eb92cf03d1010602e90752a7a15bc866808321c212dc0208fd9011a01c434180590afe43c432f878929ee07a404c9035062205bc31a408da19a3cec04190e10152020c8708237011a400401a80832e6e4382046c08321c2017483a870d21da1a0c32e8bff21cd01760208fd90106017479d806f2116438486684bb00c6368c3868fbf21da02ac60a405da1c21aec73980a88083) (ReplayFast.packedGroup 6 0x10f4497895f12521bb48b081ef123d010648f892d038e0714020914d2236086410b81cf233e3e0c492827310160bcc8d3864312521bb44af4041838e006401081c518ee0e94049892f0786106c4cd891880735a2448940358bf6310a019c38f07120ffa00dc01b21c200cc86084c3007200cc00d84dd006900e600d90e10066430401c8cb7219900e601c90e70086010479d404380a2422c00d90e11bfe380411b82390462427c858804320e9010601a801b21c200cc02090750456120c84f40418072439c028908b008243b400d90e11bfe380477a867d009660d484f81e9189209e411a90b1219a27a459785311d6e0b247ec4051803643841128219043e3cec83a8ef5213d010600d90e100a2427c020908b044a086479d8ef520e90106028909f003643846ff8e010082010ca2e907504623cea028c01b21c237fc7008237043e08ac11a8f3b211641d4858804b1892083a01cc01b21c200cc8608039213e08dc10f822b046a3cec8459075216201447df92890e1213347ec405188d243c403a8dff1c020a1c10790ed219a006c870868900664304463816f031215d4a6a9034807300d4019801b21c200e4845822509063cea01cc01b21c200e483a823119863cea01cc01b21c200e491187d08083006c87090b1198e334a01cc01b21c237fc700801d002601e403a8fd91e76433411c90b12a2600e413880408073544c0f181e7065e18f431f92b1041609445974035806a3cec01c8e011bfe006c8708237213e08e48588225211608c483a804321ce1c1487a90ed01ce0af4aff801305ea0de41bf95132a21010e33e827f2e7a079400a801306720cbca1492b10c8e094459782088073433401990c1006a3cec01c801b1dca438201ac03500364384866868d0066430466b8ee924de400201ac0352116006c870804320ea08bc85888c5200243343468033218221d443b9319283e07f481a4043806a4544845403580364384557821f213e00cc860833f2199006e00d8f3b00ba400401a818b0136006c79d805d2002012401a818b117e3f6426b8260806b0174800804320ea014400d8f3b006a422c01990c12162085486688b70d1640d202ec0352116010c83a80510066430404590b1042a53aa021c01b1e76010c800952900ba1b2c2d7404380de010c34e90ed00363cec8668051006643042bb803521161a6ca6b903500be42c4039810307be286420e90f1069e19ac18283032ad6561202fc01b1e76433402594f709ae11da021c01b1e7643340258051006a422c01990c1008654a4234900121e2350c43b9319146e534c3ca4043a5c2006c79d90cd00a200d48458033218242c402185970b5e28dc44392ab00be1b2c800405f8aee4742021d0b100363cec26b90d900a200cc860805d2002010c0c0806f21e21514473405da16200d4845801b1e76433434d805100664304aa790f10aea628c69d903480a300cc86084ad2199006e04c8035211600cc860803900a2006c418839d1b6d006e01a908b0066430401c801b00ba220200dc01b219901763f58db6803700d48458221279a0d646a78299115e017483a801b21ce527437790ec8037018401990c1007206fc3338f51090e006c3f28db6803740d40e28033218211b423f8d632002017c02a87cb013e036c00d8fd880bb00d484582210066430401c866f00a201743f287e325064ad490c93191aa627ac15481d90bfe0c4c18e90cd1a9e4f3451b823d06ba1574271886480bf157c3e78ccc80bb00d484580332182014401c8db680a300cc26290c0806b01740288f3b0066430401a9001008643342588063010a1f949418d43010501760288f3b006a40040be817121624f2c81a40518066430401a900100861a846ff8a252a6241d40288fbf00ba3f6402f8089213e51742e640899fb23efc86c8033218213dc12f95050fe621ec25e8d6480bf00cc86084d72886439c27e826509ae00cc860809b16c60f1c33990b121e20c7c2bd8a5480bb1a849f480eb213e43b404490d909ae510c0764051806643046ff8a2520ea19bc03a92d30d4254c42208357006a4004023805f00a24fa407582c511ca51a404990cd0952055481a806d00b9017e26b973080a33f6486c8051219a40d40328033218237fc51290750cde1a84a988357006a4004255805d8f2a476a028c033218237fc5129075006a40049e590b1219a12aca758227213e14c4a2e90ec806b00d42cb80511e7634ec3ca4051811a436401990c100721304028903500be017483a95292a9e42c487881770cd602143f29283090e13d427b90e70c663efa02ec051206a023486c805d0133022c858405d80664304337805f098200e411688dd07221f947df9283256a1d5c243931121ce13c4129940921da14ac01990c10982013ca9b8fd880a34f2c85886a1272e0174019808d00fe136c028408d806a1a8401990c1011a3cec866879500c64f2c9cb90b100ba23bc041408d806a135c7748794806b00d4045c78321e9014612e90d8806b022c7ec8051006a3cec85886a1011a4e5c10590cd206a05dc04c822d25c241d204cc033218212c45f1978b166d0236858805d219a1a84a2190e7011a427c15e828a811b00cc86084b10072550c3f292b514b214c483a956d21d9022e02880351e7642c43508033218237fc03c93e901d661e408e909f21da)) (q (ReplayFast.packedGroup 6 0x3c49b43398c2e0ce41bfc7c32d4d0ce6236800906fe13c419c87c32186592c971849d21c601342678f3c86730e3c1bf80090672268a1c7c53f06ff1f0c30b800908da430c314964b0c5a143424d92eb14ae19fc801857921e50dae47c88072cde0dac91043798c2e4ec21b8c59f24a10c7600085f2801f002449e831d08de11c44a1860d2c7225842a1800e863b14fc236847106390ce6236847106710d6e71d97e711ed0d4e17484090a7e1bbc977431d8812181418e433f8c1e1084406800508a50cbe403930c863b1b3443442f586060efc6c74273891a09cc39a926d220a1b1c5cf92fa801f003cbb14287ac56003e3758898801300242a78943001214e40074009801218b20bac6eb272100263e180090f7a05d448d831d081211cc238833f18ba0a1c302894905ea050c4a1832f12a10bd62158c6b07560ed41d882f4867f10ac409886d036e05ecc1b431d82ea267c5238439060a0a1c3028a3d065e290c66a881906390cbe2a7802a860b2424b1542f5938e341c7178a2282eb11cc2388609082a20e43fb880510d623dc409966f21ee360c3cc92f902061cd40ba82f5028605ccb608a3f3112290a17ad759036e10ac5234175820605d4bac8a1f126228ca164c6050d9a310a0a9c60d12ed002600481530a9e4d84004815300161864278847308e225e452384392bee242462e8287147e1824182415382a614fc4a1415388e611c40078a3d13060d4c19f894918ba225a007c46d08e611c43028839111a581a004c00908de433a005c60d25310026254861d0f7a0b242cb85cf114a228c3ff8961081200b4215800f0016002431c86eb2ec65164922939112121fb40a9835b0fe90b263de8409095218740078009065e0b242e78989136629b445186eb2d121ffc9229391142e0e8c0a942c988120dc4302860105920bd44c1896723ce51644b742c9931a26ec52d82c914cd0dc6215847308e21fdc4848813036e167cb1a8960865f10ac204847308e2182419788390fee20144358909102659bcb6081b702060e8409f859f032258d44c6432f88560cbc536435d8f7a33921acc6e3251d0d4e69483530c1218144d3435388e611c443087db067f11bc23885330dc64bb4375896086771b34b8e43398d9a13fa197c47308e2175441b96990fbe243cc2487090f490c76487962a860b0c144d38d2914790c162a786e1091a4d842f09697133d0bd648d894912860b2609186e10bc25d12162c5390c590aa620b933c853b09dc066428ba33e3e8c110915a8513360cabf8370850f11c423987f684f3105435b42738c224eec91081031202556ca3042658a1e5b2212dc4053101095e1ed825b04ae4d9c0d142619f4e4694110915e84bf05a4a7b425d8d3e006a12ac24b0165094600c8133027202ecc03405580aa5e4a11bc421035d08a612282da841f0fac92541ff9eee086c7ac41fd8b36432201ac871112621ac8fb842d0bf61c1c01a41d785e250fa0e9cb6d21dd072e3df864283930ba48f641c78f7a2f9a0e2c69f09162d8a002c005181106fe0028c2a837b001460141b3800a0fe20bbc00508e905c60028bb0826b00144f6411d800a2dfa076c00516cd03ae00289f281cf001452840e3800a290206dc00511d9032600288b281530014453409f800a5aea04cc005119100be0028658803300bc002c0050032261a046c21b044e3cfa030c59b230100ae307938c800b00640e481c5005627842fd8061000a273a030c42b081200640e29883137a18ac66e9063089e2644030886c805700643298645011a273c0158cdd137a262c36d8eaa811b00640e481c5000b0014046841919ba0a3c05a89910d8e2e2a046c01903920714a0080048117151435b40898a8a1bbc07085353045021619d847881074be490291dc80df445c7bf82172291018e201897480c323e440392312cde27dc91089bd0206271439a829c80bf1b34525405d88264bd436995d080a31b3c9054043883a43fa020c6cb069500e62a79360804f11143d940218f86381200cc027007224d422a845908be247c4a781c70032008472e89fd042e31ec6794039804e0e8416e842b0812112c436887111f2224c01c8919005618248f289568073102471d894123ce249436788cf2fca255c30089471a620322013c91f004e24d420482dd038a0bf401c8421083a246449683af19d64d5a01cc02700820bec49a804300a200e465d924880a319343228657039607144fe911b13a60ea44cb4043804e010417d82fd126a010c859802705f6010449a82fd008600e46f09248807310242208445125e0d4c4af8b5f005600e40644043838e072c0e283af07520854496892f069a2f245ea922e8083071c0e28dd31bae08546ef40278082117422b8027125a247c02182f3125201443df895e80a3194c32681c7038a1e7c37d86ed00a2492474b8e4f042a388a028ca071d32085472840438ca6191436d89250d9e073c6f98a0d2491009e22b845d0ca619140e380190392008401380430db624943678df3173a283474a8e4d042a247a021c45708ba194c32680190392008401382f312521efc4af86fb0dda010c74b8e991739010e494891f039607141a586530c9a1e7c37686fb008607bc10a8221125e3d3436586548087071c00c81c90042009c7278e51173901060e38041082e11944ca843b087e) (q (ReplayFast.packedGroup 6 0x47843d597e5306e1c84332975700191fee6488d4b18b51fce0f7836c8fe307bcbb647ed8ac6184465c47eb8dfe283a3f4c01928fe1de43eb47e782ae00623f2c53d16351f8e0ab811303211f4eb1887d28faf00640df969089ef2b4c21a80e109ed1f4e09094f92cd202ec00c815b18691f4605d80b30bb608da085c3a702151f3e1d18aaa89ef2b4c58484f716011f2e2e18c208f8f0124b6947a3840a1e8a3e0c54f091a136a133d27f080610a411e82672fc11ede06080188eb31d64073411b8ace046a3d9c3c129fd1ec62fc8a448eb71bbc65a47578d4e1dba395d261061d1ca620497892d811c6e20b967a8e0f551c48541a3881a068a37dc64128911b9630686210a9e0c72370c07302d91b6e02681968da71e1c3c681c512411aee3c38c170d2707443c6468b85e6091420c8caf051a19f4a5d97750b211a26363946e8ccf1084c02465d879e493a32dd2531a9518d61798bf28c5718ac31a46598bf6187c93e92f48caf201c8fa4639aeea1482121c2430c71195611c8f6284f709c413d83fe8ca71df41a8464d82420642322c11f0182443a008c79125a1002600480108c8700243eb463b80121f1a006c009001918e600488628c6b002431d46318012230a315c0090fa51756300873b2fbd174621881410b9b04249ea45cb82ce5fc22c9d54d25d64d2a2bfc6091b0515ee47c89fb263915c605a97c48abf09cc64545358f7e56da296c43f0f7e595a295c30319f914a648a98671369149e8fb94ce8a1b1b3c41e44fd8e7634b227bc6f30a7a572a272c6ef01c24bdc90b8cb4894f0f349f644798f8656da238c40528b109e621684052ce20b848f5408985d20222136c47104f22c8c30c826d08f22c143e096a684db09b454f84a7160a10ac1438adb09ca10544099203100e23e4435966f0ebe4884b8e844f089a0c8c05a86c705ba53ec57544e584da10ac129894d037206dc06c80df090621b45e58ab4894f09b423887c1094e56dc56d44a788e21f0413684190c32129a13cc26d09ca2a7c13c8b05081244748f38b1689cb09b42fd8253129a09e458284c188562eac8f081b900ca17ec8f280d9090622ea13cc2790f7e11c206bc06501ae120e40388f9090509e62fd826d04f213d456d824509822c1421584090a8a447497986b7162e0b74bf944c188e21114260826c84f317ec1368253129a2a7c2728adb0a8a479413c88b911761b1c901880711f21d7c05a8caf160a608c8f080df0142120a27ac4350a8a038464344a7887e1edc55a829908ca50ac84681ef2ca22be2136cac909ee2c14202842b094e11c427a8b230c1e0bbcc4286cf310621b4437860111f2236458e879704da2b6c3de8619004e1b8c38d85390c4909b611e826d13f602d47538aea89f717ecc4144f9a4fa343a27bc4a7159211c436784f709ea2c8a27bc60f2b261f04a09974921d113d6564808b8d9e104c04544a7953e2b242538b0509e7182415644a7953e2b245a38b1708e2129c57597b3163a184427996751645129e54f8b47162e11c425392310d9e24045c587dd016a59bc08184f316464bb4b4386e3150e49544bf8543163a319c58744f3a46224044498bea89cb0a6407080e91fb511c65928471005a2b6a241c009082a1824b3781a31c7603bc01d950886cf10e490191f706ce217a238c48308e22b24253c2ed156911c6592848309ca0b742798aeb081e11c4122843d24ce23dc71d8b17018e129cac985fb164513ce23f847089cb1394238c4711609139654f843d05ba105492d8ac9090e5c6c57c83c52f19121e304880511ee28d4b8e4483964a120c2438b052f6e2baa266c4390806113c43591f70f4a480cba9852b14551306179928c890f121c24184c1164656d43e18aeb2b6e2b2455a959b2d0513064ad8b248237046cba244a7887a09141798e6724ce1b1cb7e448789062bac5928a9f081a121c8f68b04890f2a7c592925b094d120e592848309822c8cb448a87099a2c14c24840916be21ac57c84410606121ca3a44cdad122a1c23f95b5159204bc20986cf163a18043cd88f711f2480c23a92f915f113062418b2509822c1401ac0353091130623f8ac90826233c88e88f711f22c5c90184750c2a2be491292f9150d120e5928a9f0906129eb3f8ac8890f0f041e583cd15f22c140418a8689072ad423f8b05080e25a223fc2f307964d2223cc42b081211e45759689150e28744b88af888f3102430c8a1d0f7a2be41d196c110da23e46a595a9163911de1f0947488eb204c48492512eb21d3409f891488e71f0cae7447185e22ad2237c13f199d11b63a3972288d31d1c49844558eca1d6c01743f9880e0544635433982b2030a004c33900110f6ebf4825a818702f40618018873b1b3c5d443918bf60ab21c7c40f22390dce2a0861e867317ec239847110722692162c61f073a1e92143c2e9267500260048958801f07bc1b9400986720a1c1c8800f00120b142db8a5309d6268a19cc3db058b0ce41c7828714da4bb437182c5001e11cc237847118ba225c29943db850e0e3c00780090b6e16e4529897d2d0e2874509981714410e463e1838e858b0e3c3e182c4801f0e440078287148e332c51f4391850e25244b086192b610a1e143800f00120e4451c42878f8618b429c846f08e20a1a1cec52b2ea50e4623784710a860a1a19cc339071f) (ReplayFast.packedGroup 6 0x1e2c3c283a1079a1d1c2288a6910c9019e25482dd2d3a4acc7028e03048a0a6420e859721d2222437193c105820af47ed83ff211a019c867869b146e222c4198d4f0402109c66c83a910d642cc8fb83cd06661e94b918864911343bc507882d0e0a438a41bc41d11ad1ebe3fe81478f5e051a1a7c3030ed211041e080292a360d3cbaf80d28f5f1e3c10d8541088a4f8c30d80a525664a3c3b080e70f5e0c0c1e094168f5f1d1400d861d106e0f349ef87890b521ebc2ab86750ce222062ec8e42906f1d140ef801b048a10743d786d7052a49cc99593ed0f06389cc0e47af83be17ec30e85550a8a187c45d88c1100e23e43ef87af048a107414a91ef016a0b7415e984d08a242041b08a94903b0b9456f42f582c2057c1c242438c3a1514bde421b8a82187440e8243079a1f1485982fb2f165434850908d04360ba45534243903a0bd42a0861d0f8a03a47ed955f0b86171c4e5846d04862192146d4f901d251fc1e6841d070a07740628125128a0bec146481d8ec216bc09f85fb17e9202e9cf80d285eb1ff430e863f0c3a1504405881d05ea1f1240ec01b0a82202c1e6861d0aaa151485382fb2a1a4254840821b06c22aaa405c7fd101617ec30e87c5199e04fc5fa480b8bf6187407485550a8a3f5430f955f1172170c90192f715b11ff630e85550a8a436a3a4c69f09bd1ae624d867f13e1131e26385c10d711ca63a4881c8a8302942a085fb0e522b8c54b8bb51606479445d880730f6040cba38b0115c6103488e47518ea247922a8d72317b25d1a2a0c0a50c3a17ec3948aff15c62a5c2a0861f1176201cbbf8b0330f6040c47c840d13ee1e645e887350c2216442a892bb20d51f4e31d87ee8e53151405285fb0c3e22e490191e111821f7c45d88070fa6100cb6083af0e522a323e9c13f1526101c8f196c102060e840b9819114f51f3ec0a81928f5704dc16190028ea322ec46087df0e511d3e5908aa32f662bba35ccb21148a2b62263cad5148a2c4a25dc4bb098e12bc4d644c7a18e131c79844bba16a42e425d8f2e8ccb066cb82463f8ec21f1227cc04d00ae063a1c2c80b017e0062161c385153a2a140838ae8846f54f4b11829482af1e3c12289c08257108400c87b7023e06c2052c12b2f1604ac3e9812b014a1d8430d878f08420664a3f823702ae1edc8f3866710461f9c3e880e9088a4b9437a84f905861b6492345478a8e1f3c5544547875e0ea457042a78e961e22095c0a5094e04ac05282518ec216ba095c0a50a8e18748f38555303a0a9c0958251253601cc2b9c4db09be1acc25142a781ea4b2c1534547858a176405287610c3616a227cc63d09f114961c78b1489f3190431f830f260513de03b929a894f1d8430d9272858b108422942378ec2186c43785ad0ad608da128c3c104a10a9e36584da84a3110c3b68421033258c487f951b048e09260b0815f0031090e0168ad8814b479c05282431626092409688690b8e2a2a124c5c11641090e12180a523ce17ec21082c50492184c096886926b6114c128812d10d21024153876902c216ba153c2a715e6171c53e42a796be129c444861e849317ecc0e978b04920a9c2049411094e187c2a38b0d1a962b92253c42d1172503c4604363874629ea162c243014a479c2fd8aff15c62c0420785470c3e22ec47c88770f321cd41b785c714fd0a9e57b85c115e5092658a85c1161502962108881035a479c2fd80a516362c8412184f915dd090e3e98880814b22048f38253049217ec2538525085a187405283c719ee1cd4a6d88f71202480c8fb8893058902962fd84a70a4a17ec27b8409085a221c2b9941106c61d3c3a887ab2fca1134922866510d61ae490183672ea6070415380a5048515ce57a8af715c213e627c8d4a8a4b1d343b484f7ac6a243c449861f12221f7c48488f9085a10243d5844d23f6149441b857315d20e8c57b44a78bf62c0427c88768493220427b824928fe1ff4437813f110d092609084a7079a17ec3a684552c6a0924484891111f21f7ca7c812108421eacbf298490e6a1b1c16e93c7052602ec3f381bf032513de44091e70bf6066445180db09ed228e8f388a30e9a51fc3fe886f027e22b2440c8812de2229c5848a8b15de10241d8842b18d604fc0a093fd15f9229e44096f1025a184c8f3842126b6114c12888a70b5e04fc0b085fb110e22b65808af10a7a2042453d6f10e9a1da42fd88a3085a58d4487891111261f7c30f888910b62fdc57048a396022bc42198cd11a1d22062fd984510ca22043a68887113304fc2d748898a7a2a0a443c42d08121874bac8c6b10260e8447c87ab0e6a33da440c42d081247ec92893951212243c48888f911261f7c3d5861f089a14940bd87f70ae62a1243dc90f1126187c48887df121223e4c2487152fc921de5818d4b15c508de3db823690d321a46c547fd88420484a7c87fc90df1764a7e4869ac020dba432ca8b0b862c82431c6d70daa00ba405c80b003118e6afa863890c35e4cbba84dc8cab1954145483d8ee21de41a74831800e560221bc42d086e61d2416c6b10d6600ba415d05702f23e0a410c3ab0762315a40fd7752a02162a40ec49708c5202e41194528fff02ec3f3402982ba00a23f3c15b0fcd1ff60d887b781761eda390c4210bb215ac11b8453018204e22acc55912d900368fb92512406)))) (q (q (ReplayFast.packedGroup 6 0x604b6047fd9a3230323d8c1410862022229ec2e32cc9003e1d6800e801b14f4006895b09ea26ac623453d8a7a19643d8804115751ec600687b1008226ac7c78acc8fdb171c46f47eb8d4a4e5a108c2110b511f5eb6b8a908f732a8c05b8acc866734645ac42d986660b622acc8230ab10fe621883f884bf062412f47ab8bfa2ca2397c4211189086e206821a8e070d14418464d87921932154c43b05511a2e020826c8a5b105c29645f980e2231a0dec4410379161633f85848b4710545e84557880e1c0a282c4ad255d131e117885887a7182c5e241b3883a06ca197c4c30b45022608393d4801b15142cb83d301120cbc2fd800d098e17ec43344c78bf6187c46087df306e0ed45df400d96b210b4b0298230c3e22e445d88c1240623e43ef81b700ca0032197c08907a630ec5d78c3e8113022419744558ed21152197c3d3065e17e40168c9287a70f4c21584c70bf6187c45c88bb1182480c47c87df036e04fc2828ce117ee3a246188733185114162fd861f117623e47448b54898f02241e9c5fb098e30ec5a9861f1172480c97c8c2d223a0e3c1e98c27036e13b609f8732898f17ec197c435065d114605b8ac081a31074068438988520b84b8042f5880a3152151c41505450aae2fd861e84e34acc3a2802e849f13b412740c58ef216ba033c7790b59010603380412b6e019c020865d00ce010423f806700820bcc20c95d304e2019c2b18041087a091420c82ab249e479c3bf868b10065c8c062813300021c82155c0671356010421e82f3048a106430e85550a8a493c6f68deb0ef20ffc28288dd0b5d09c60338041087a0bcc12289ab0bf6219464b91e4848700b4567421f81c22b7a068c8f905e9010647d80670832010406883c30bf603a437f88ef1fb643bc155950d211903460688067008223ec1c480e90c3a0f3c47682710fda1f5c2a285570e5e235c50c821e81a3019c02088fb07121bfc07483cf0fd623b413885fb23ce034447787b9098e090cac488a3011e0244228838501ee60ba263c545098d0e26553802d1571087e443845f043d090e41692b3048509c6bc5950c848700b43a740418486010403389ab11921bfc13887fd0712222a121c04100ce10644d595cf0dfe543412187fd0712479c3d592b310c62222464d50d27fa1da41e2807b2f59195eb388afc88af0134251421fa1a2420410f909485eb57c432b404180ce26ac020856304e2115ca86876906664ff42d4890701d20bd42eb848d116a137222bc0671356010413886ff0712222c47643898d622392138c6ff0c3a026c2a2855721aa3ccc5b684b92189010603389ab083217ec02095d32a1a03a40684041b03a019c20c845f120e09c4a86876906664ff43c480e9272e0e2446486490c7a12443a584dd03ba0102138c06713561bfc2fd985f303a117c4838a0f23ce115c489943111de1ee413888a30eee20b42d797bf2b8509c60338419300209c403993810b5e1514545874d22c5244eac4882d25660b0c09b8ff51fe2088478e490780ce26ac47647eb8fd623b62fd854511de291447648fb9356019a068c6ff01a223be68c8ade91db139458d48e58eca1aa2138c2711062553cb9187c691bf4be463f48dd80ee4a723ebd747024e045c3eb801d070923662eb93b88c37186c9e848d7a1025ffc85348c9aa1a0bd42d748c5a6b61eda461c70d21a922d602680490b1922ce03995ec842308442d54889911243a2457c19716d21372456c4d90caa137a453d06b114e3de410b9142914f08b47ad43198632229c45682151eae15d47b048ad9e9e15d47a248a7845a0884881857521f50c6618c88a7042e3dd2453d14b0aea44fa451d6c71146088cab048a3a0da08548414655809a61b2145c28b0caa3e0c112914c91175c8c50780ec910f43448538223210105ae0b58f1d03023cb243dc5d70bc6148241bc789104f19043e8c6490d691ebe12296c5012e012caa2472fa14e3ccc11090808e57429c0c18f328e43066c41346d7a7e6328a282c43d0832141453186d724c2497c9e988008daf10f412297110a0a007c39546b98926137234dd3012f0918fe2b1872082c3080c0b092d48ab300643db80b28a83091c3e8445588aa1cbca0d4451800e1064138955686671a849cb93fc85b31ddc3508d1d0b5d086e18081072fb9080626784c31f0d02962b1949e80cf086c16c8067014a2a5c100855104850b6610d82d92d3a019c2fd8d19161104f620a813c85b3019c05285fb152e2b4c581841505b22c2409e967085b3019c569821b05b21514212832f81c26082146c41525dd086e1978563051a150430e92b304361ca43e280e7251d0cbe03380a5152e17ec14682450a82107430e92b306661f1494786f701ce479443181df11760cbc14a4333851a187419987c50a824acc033928f0ec2039c9ef83cd30890cce0338b011606150430e8aff0d72156209ec13d12110a3603385410c3a086c31f8333051a29fa199c0670a82170c581846d0b8e2bfa10dc067014a080654b8bed1601051e26c804d09bd019e10d81472d3a150495982450bf61ebc033824308da080436a86d708aa20b43c585af079a04fc4438864840311b4959841d21d20a4c41b8889017e1b8c10094f9079a1f5a100c865085621ec3d240678436051cb4e87af0a824acc16e824300ce1b5436b882d08aa) (q (ReplayFast.packedGroup 6 0x2df24d2c4a309b5268e9e980ea933f1bac64c4411882217f40d0406180c246224cdcaab1aae2ae248fc91f12cd1dbe320863d0edd0cce20b878f0665265e81b902708be409227dc4fb169526565b295b316f926463ec8d1316ed261e13a8b4c925b13c464d88f92e3a261a464cb970a9a2e8a423c8c903410ad6b388909121a243c42388190569157e30e8b6f041a171c2af403589ea00d23ddc6cf082624b2158c8172406211c43582b08e6748c42414035959e00d42fd88ee8d8714ac23a40358a5a00d2199c7332f3a272436185e7006500d619980350f76264420e80410c3a1f141838ad88f770ccc01a87bb15a526462da868a8f771a2c2da8ad919821eec568842b0bf625f65d58e4684a31514408403584a225f456f82df006925f64ad8c3e92df14bc41c425192de10ac20482df089e21ac90191e1027e1ccc128983292df022c5fc47d38fa65412032d2250bba04840cc83c9082e10ec18189f904f652c2004c06500120682050c0a109050a76bb280ad05390cce1998ace88db17dc68c433388da25bc2fd852d066525be29685c30b8e16f43ec8991082e1a2c1368adf12fa25bc23a852b152125f62e185c725f2204c4be87470c22168cb918b98932316f42e1826d0d165bc44be446d88da29e24c7c5bd0d1511b64c8898f0fb216f42e3826d12ea11b408185fb187232c45cc498f931e1eac2e18b9a93231f648f38d310b8625f24c7cb530b8630f24c6cd5715a116663ed859883ef07dc15747318e620c3a4c5c7b529a23d724c4d11d16911a263af971d016a1a223ddc3c10ec61eea3a4c7490edd261e4678a8e8b33166429949838b7a16d45c0497f81162d024bec08b17f925e620282e12dcd091e123945292ef1d749aa4307879a1d1c47895e30f1a1e1c183977892eb1d1cb8a496f986611b461742e3881610d4171496d885634024b3c4352bad257eb798268908b1bbc367823d26ea257c422496182aa5e8a4afc40f11f2312a4acc42b259221ac43692030372035c0db43158c025962189c60931050b8e11e86cf062a0c4c12c82e292af06dc0dc88ed81b2226e0328482862b596c18a937d04d1225e00b801302d908e611c888f911e08bc10a9158911f449c11191008473466c88a8219228d0896112888f044608e47af488fa2b208847d047f58fea223c116822f1f41223e7be823123351fd688a912704723d2a100c7f5040223b23fac4bd0992132c7c44225a3363df411291468de73e6c25b8f90893f015c24f43659f9214c4828416982d24dfa184c07b03290ad621c823d0de603843fa836505690a864848813054104061848117020121ceb76864a90b310e40a8875326be5cb2171c2e32ab9090617682409097158c458424d849a499240dc10318691c8e07086ef2e72593c9ba42f5880a0bd2315c9db089915ee1df894c8a4f10241d1857b30b10f5e36696588483073c886423faff20f540f9c42d10e507c618083a32ff106ee293885881e3038417386ef0a7e138c3668605086a32d4ad1889711360f5c11f8241111e23e43fb881b1096140cb06961103760abc01f866b0e4603c40f881f30c55254622197c6906b5f9417883a91069253e29f960c929b0c0cba747ebab3653440cb475b81c21d6a3ddc443259a546c3f587ba824b0454092801892934b5c3b183c701c61e1a0e1c4150e765dfc92e9610838307040e1885e928f185c1bf49458dd659724a1c41519fd250620a8413165524f63029658926f181450041dd83ba006249ac23d05c2484a497d61925e90bd617a963c925b1bb467f492988121e9a17ad70f05e90d961b298768a7b14fc29e436386c62ccc1d78b5a924b182c2c748899112391a285c4150a15247e40d8c5e923b0f941258ee092370e8c1fc491985de29da48ac70f21bd23b68db84c51f35237e53c82e905ce2cd2077ca8901de237c36f88ed0f86384c5a448ed81de237c36f87c31d75237e541847909ca29e2077ca7f01de2dec46f89030fbe2f2c59e40ef94fe2454476400981de002248aca83081238ec48187df149e29e448a8a1d14f9245647b92031c8e244e13689078f7a5a72476ca8b11da29fa47dc7b7101923b6541835b88120d6a472c13f06f10a8e151962a91bf3a245b848dd885610244b8487182ce249a37ec40302891b0e1de87bf0ec621c496b97910d861bf20b2d8532eba0592464c805100e203c8fb88bb120659b4a02861e8a570f0429548938762100c224488b882e573a444c819121e5cb237ed73f0dfa1a944da4487885e121a438c7bf2f55219612588308fe71c8409c47d9801a1ece2de826c890f0eb43f9436785da2472006c865001a2a0a155c5fb1255095e21681e1081250441b382572e39078643584872e01058606d83fd0fb100364328889081215140068af507565df443888930555003600680411112222c432815f085617ec204816107625be20b0d8831809057e3b484410332107c1e081bd06064acc3d9816127a600bc0af80eb2df6078400c834d04961c0a462c42b12e1222e445888991122194580489999425aba445c8650f5617ec20485451f4a0bc45c4488992b626ac4328b1a910f10142018abc90cf0bb40e7910a90cb152c020861d0aaa1b7c7594859a4062264bac483188824cf23ecc3c103651eae20388310f565b04402817b0fb120c68f184070f56) (ReplayFast.packedGroup 6 0x25661778ac6801b00340208372929b04f4496c5451f1e2af23d9c373027a29ea29ac7b30a6921c6438826c8a6b24b429a83730a8a3e3c53b492d925a1ece4d587b2925b25344968419087e13d4020868b0f7e5754bf7846505ba059c5a883a102a2265a4a6d5f3125b13d41b9897e91930384548481b823229ea3e7d7190f9d1f6622d8af48fa3184cc044763887e0f1496b87632b3a573c15e91f28e632b1c0e78ab283574e14acd81aa8e4b23dc2ea464382aa51922bcc6d70fa21d2a004c8bb100e478c45c920323c223e421584070bfa190c9108579001110de20e88f0885f10dc61f842f18e9190e20688bb1cee23022b0c2e912b106ee0dd886c8a5f14bc06f80d91072190c2d087250ac10b9620182e52c651a2636683a32c2d11de3a98476824b0efc09245f78c02586a2d1c403119109ee003827a8a3310ac40d40ff81fe1cc2123c0bf048d0d3e0b787d884cf0b84133415f82be0d3a1c8c3e90a310dce1c885f71a520dcc689892d11750dce0458ac506e625342fe85f70c22022c561827384e6123429c861f1176201c47c868886e717dc4a685fd0c2216ec13683730b4622ea4a6c3910bee34a4498c08b151d1a26344850a91af06fc90a80188bef022c208cac701160e4420885f6919f58bc6a545f78bee1ff203cc07906650ca620581cf06512326213987e90cb16ec57f43918b8626741c8842b027a2af444388c10fbe11341d78aa486530e9419448478a22163240dc439086a30fa080c15502010dc6484881306e11ff668c8acc8fdb0b5c10283ec8f970f1c0ac81928f73480c8fb837186e25d62383c08b181d1bde1d789e68deb0e8c4fa46c38276066c9b74659878e603422089610031171ea3792908b87022c56045c18f722c6a2d8d05d0b3a470a2afc127093216420f9c403074607ca276d4c72cd25d74c298121079a152c1388b7288ef1c1c6ab405188260142202c4770a5504f6188813d006906c60d88c7287130e24b8789788377201c004d20303720704004413d8232266409e41b1ab6616d464c413d83620e4409e81190362152c0dd826d080a0e442768acc8a97048420f8199060611044d18c6089db56cc55f41bb83620e4408c813d024209c42fd8acd0376258a0d8c119027a04840d8848504e209d6260826c8363046409e9437036209b413a84c18b6a2c0a13ac3cd0242443ca63975d30a625340b6864c8363130408c94f9027a0f34090841f09da0bf413a93c30c2a5cd40d883eb07e602f406187e72d8a064a276c119027a057c1e68121083e1874912910f298e10f432685d90bae55640cb813f30ba0fcc9d2804705b61b8c9c8925f0a8a15540f3881111ae2f5a13ac2751601130608c813d079a048420f8ac1244a443ca63843d0c9a17642eb9559032e04fcc2e83f3274a0b6c37193911599129e45c92031c8e2bc223ac13f103511b64168788827b022c547808b08da2b1c566813d2c5511b60458119080b2b1c2da85c1079a09b42028ac2882316d44d5826c84e30f349598761251e1bdc37a80e704e25d2c3c440298ed200a2202d2b30ec24a3c9ef80e6866721fc35084de824b0c0cb5e828b02490ab603b9740851706744324251acd2531cc29975d02d9083617e9710837b1e243b784a28233046418880350c3a11fc0de80db02c2179c70187c513920af44a841bd862200d408c847f0d1606f44e08a7f0bf625f453e41bd931e046608c81bd0fb217ec53f842b0812620c4c441bd8a5a06f46988119130e0c4401a843d07961f644c195b3041a0c0ca3a88b90b6a2642106c99504ea2d0a0dec1190fb214b400684110cb2152c5be4119823206f41288a7f1a6210ac27d85f7310629da08cc2510c3a06f469894c5055a083408c93c3083e066418880350666110418183c127a603ac4d6824b0032080c9b689c90b6204fc69d87c50e9a02a4245828b272a2ecc66d8bdc866716f42e18c80841b1874202820c855b0c4401a81bd04a234c40af82ad01162afa156c5fb08624be45d5984284a306f412882ad278611b41888035087a0f2c20f819906060ccc9e980eb126226b4294824b0e9a2e9c9b6813f272a2a2a236c5fb261615147c7881116850ab612881bd13565bc42fd85451f1e187c5a788bb11f2233c23642518f6606f418880351356057c2fd825101161ff2128c14104a106f623a85fb037a129c59682ad1655129e0458b4512d6130223ac1bd08ea129c04585bd1729129e3d584a70b7a3042253cf8f0a7216f42af4475837a17ec4ad847501162e445cb8409085625c45d591e109da2e3a23ac7ab0b86022c60984a7181d104620b8411169a2cacad986c31685104646788f711f2480c23a930b2eb106f629681bd0bf6022c68c8b4e837b06f404587cb082216f461244118e8e16f45ca84110206386c2e38c18837b06f44ad85c318461d1cb919846882317ec20a8846837b4acc1888035087a105c4ad8411060606f44e2802f27a61b3c0888ab88823271c3a3972312ea23240818411100a480c3f649c7919e23dc90192f90b86320a4e2c76906060f2c20b87452dc64b3c1a7446d88da2d2a202c42b12e210143e5c5bd0f95261e3ec800d130e2de24e0c42b08622d824dfd5310d4e16ba4ded1df0df126ee3e6929e93670bc41768ac0935b0c0c41880070699269e36685028cb31f645a787d90cb2))) (q (ReplayFast.packedGroup 6 0x1b3c4af88fd11fe0f744278841065a5924135408b839204b40048afb084e0e8c180840f00ca07c458c861501160544593844523ce2b2c17786cf1a5a096c4d085270e6a21ac58f823b2406214c091973906da16442c780d503da125c2b280e705b507c6004842700ca18143668e892c2e23dc16e82ef240647dc4298acb1aae0914593844502a20776b9c979906d9072609681c900120f1c03291e71596077439a873b163e048c70d859110062c4424b85e10aca305c3e280e712a10776004842b1a5a0ebc55b41c9825a002458c8e890856240c3ef8023156d04b60048b06811700240f88afa80cb022c0329689159e0194b44808b0392106cb3d843b025a01940e493a905ba106cb3d843b2b2602d46948c532d12022c6378c57043e15740a89739123e204c634927f23ce236c60541c983920194b44808b15c610240708935157a0194b44808b23ce1e9c57341c980ca314c045968915dd04b622d8ae080cb002456e8065025a12140048afb2b662c9a0d8d6190f3104b6004808b00ca04f42cb8b0715f605440968acb05c2002456582f90d9e531c12886df209904b60048151083e479c58c81ad163e157448f4065811604b409e80650af504b6045813d083e04846838c610e6a06c40048b07164e2c7c204812c8363107c09083c7060652c40cc90ff2cd2531c14e413d80122bb2095c3e11dbd04966a58b1e82330024214840f16322bec17486050d11022e08c808b088e103c0928c53252e0b7c215844f10d6480c3dc821f037104960048add0232022c0929297088e0be416f8123269602d42078c53025504060918101269504ae2158ff3089e21ac43687b904ce2b32080c3c70201049600482e9252e4fec56580b505c61b3c17a41198232049456f88cf15b1049609581190116103c09e8b21024a479c13c8ac6827b352c47b91f7011610ac223813d05be2684b3882e3159904f66a588fd109e23dc8fb873b0c1e10ac20784210132199c229801d003e040c19585b7027a06c41d088d70cad06c617489a0827b0724589412b8012046458f8add189e2c9a08cc0090116314c58f8add0012314c6a589030fbe0b9455b410182020ce40c8408b827a022c569841b1a5259dc56c8adf1a961f0c47b83c323ee2632045c13d081e10d4045841b2b2659dc05a93a90f860f3c16e83c303620464286812a8363106c1e195b5022659dcac98d2923ce02ec09295d90aba06fc0ca813f0362247c3ec41b1923e2c6a092cb210f4e2c52045c13d081e022c3d38125160104f6004840f160e2b746948485163e2c9c39d812d8c0256e4b38412b88b62afa092d1e705be0be4074879f0dfe2b4c3758fe082332b3456f872315f9022e6298b0880830e9414f40358f4e2b62004c61d001200d409e8119024a18d43e2812b01161044020841d05560c1c2da81b08257049401a813d048a046431a841d001218743e28e031c0a20c2045c035027a046409286350c3a00243e28e031c0a48bc2fd8411011610ac4be8afc811700d408c813d024a18d40964035806a022c40d898f1259022e045803502565ecc0ee868b04da5ecc2fe8899150a29dc2a8854d150107762fe85970b7a61040ee8a84811700d40458a730b7a1a2c498412b806a0d3c1c78a82806b04ac59f8035025617f420885bb011600243a78b1303bb1844139412b86e60494095865d0bf6022c4958a96834704148fb920308725d4cbac966d24a20704297412b81160024551408b825616f434585fb011600243fe412d80122c22095c0090256256c545412b825a04940cc83730822197409582ab15c6036cad98af0825b04941b9865d025610440cc800915de479c06d85fb15fa05443f288108257104414584a7085a13040ee85fb025607c41b888f9034504ae1b984210fa202ec096812303ba184c09281010cb204ac3a687cb30ae023c50d44c1882207c42168403024a16d42668af705ba0f1c31583af15650a2e253837308220a2c26044a78622104400485b51642077401a44118d160dca1dfc77f11610a2ead984210fa202ec0918af102021edc3e581bf10c9049627a85fb024907764ea8372824b0024477403580122c6c1c78aee8013267401a8009023204943c7813d088a4f8c006868b11821f7c45c92031c8e2f2c55541a39d122bd2092c78f006a002409e844527c6046400685350bf64794253868a801b10741df828b024a0c0ca5896bd03b900260068411034600243d987ab15250026345800d082217ec0d185bd152600248f24411882200344a64411a3ce068c0068409223a2b9a0d1c00d0a6a2b8a01ac035001b00340d189b90d16187c20841a38a6a00342de868b0b8500360d185fb0ea200342a28a2b068f0bc4546427589e615820d1c53503461a2c1b98a7e834714d4383800d0a6a09d4308840f0bf6187454b854523ca1adc45d86c7100e142c0d185e90ae1003627d852506e6003430f8919068d187e20183b113720514237826c8a4b00348f385450bf6187c46087df08065b041d7838f156113ee27d8041001a104621585fb3106104227dc26d001a16d42928373137210ac27d4525a3ce16d4292400d8a6a00344b091e70b85003629a800d06e627543834961869e0e3c5b54707871e2c02006c535001a01042e1400d8a6a003413691e70b6a1c1a13ac5350981003629a800d04e9) (q (ReplayFast.packedGroup 6 0x152cb448acb15f6018c593892f298e2c62031c00500ca13b4029c009000a04847ee8065079a152cb448b0716322bec204860502a2014c59381b10e6a361c55b82ff0752583a029c009000a5a240328b070a962bec0908fdd1632102420f819902ae0bfc55b83a903e1008e7468812800b0194045967d000a022c01191e71802314c5718aef157a010436785432c561bac572890919fe23e4300931d15d21cd4740402380a60014011808b18a62bbc573968f1579008e0458005101a02d457386cd0045014e0028ae280832bbcb498abc80472b9c49b8e88800b022c032967d0116314c00280532d4e18b42f0804123ce01a40318023034d01a63078123108e4fea020c08b0c1e00140328041123a01a40458005008206f46298241034d01a60d693fb07c25d7417e97f480a700140458c530c1e014c8f38069024606b49fd840102561dfc0c88197027e01cc061811b02b207240da80b28393022c629800500a601a40d6840127f6183c091812b02b21dc457887530035056658486f515f904ae40185910bc2144431340698116014c8f3800518a6069c011806881fb1804c414023811610b4629802281672afc4e68af280d3022c629800500a6479c031c1a715e2586443b4053800a022c307806500c61dfc020891d05fa01a409181ad27f616441f0975d00a64d94b8840698116183c02081ab000a314c03480b3085a008a059c08b18a60014059406985fa040436f815917b901060029297008201a2011c0231aae266c17881ea8083090402040698116183c210845302064a5c0028c5303922c22031c08b000a165c0318069049e083407e812b020607ca095c12b269507ce12d83a303e617dc4ac425b95ee16dc57940fd81fa23dc8fb8d5718e216dc639424f82464fec095d75d025508360458063000a314c0d3c101161104ae9a5819130a605b2034c08b0c1e0194031891d000a314c0d380b305fa0834216824f011e01a4371825b05aa04ac169425b90fe1bc4324863d0d4e0a9a127c065032e0654089842d0b2e01a40b686e3055908360458c53000a018c032860f123a069c059810195fa2c8456683a3084e13f2059cb09020202ca0d3c1ad27f605c41f0975d26ca0832059cd5715e1018e045800518a6183c032842101324a5c229810300c601d403881bd0856072403486e305aa0b74127406980461e92031c08b252e02cc2c9880d016a0264032800518a606540de842b034e0b74127806300d231fa0d3c13f055a1b8c9c8825b034d06f6045800518a606f212dcb130a762c6a0d3c40316262c6c23e8b208203242447c80fdaf6a1fea059c08b0cce4a5c04c800518a6165c0478101034e1acc4d285970116314c00292970cce0264047819500ca108403d886101660b7403b860f08a6040c406801f048a066431080fd084a06f40e4824f83e607ae57b85471341072657e85470bee2c820dec0411611069e0de84dc82031df445740fd85b6524493080af24be0c3cbe993d308d901065788041155902ce122828f2faa0ab2002c08b0c1e0f1c05996a70c5a1784002812302024a5c9fd858d032e5d74a6e4005811602ccb5385e3078e183c03280fd23ce5fac67282fd03d6502c0cb8195000a1aeca2b96a10a4103f604580b3078e314c30795d9051606ac07e82fd0482096a0accc1319261b3443340b380ca022c0e480b327f60f1c0918191027e04043079297123a110417e8a5f0dc64e4207ec6df19360a72059c08b078e183c0328597033202cc8f397eb034e0bf40f587cd2816065c0ca8159000a4aa4b12800101f907ae1e38c5304f2093c13e83e52b21069e04580b32fd6479c0e483c70c1e002c2a782730bc607ac05e928b28964dac0d38241885a5d8c011c909122223e43ef8d4b00462aca0d3c2fd15822ab437582408167072404583c718a6183c03280b3034e1b7c48e81ab05fa093cc01940b19360a741598aa52d1e2ac2127c3c7088209e416882d724c2497cad3874b0f120e4c0c88195023e025a0d3c0b30392022c1e3806508821084122809904060564c0681950e9a1ebc03882dd05b61b8c3d08909122223e43ef887708065ba2059c1c901160f1c0328c530c1e0a2c48e81a72696564408f811307c6100446b81ab05fa02cc1e380d511ae1b7c64d829d085a0a9431385e105560b8c12786b30f121d34b1a890911f2352c3cd86051629093e1e384410192128c12784db059a06141ca42e38eba0c2a155c77d11590a9629c87e08167110405982d105ae1b044e841a78116183c03283c7051624740e4844118a6165c0cc98532eba4d440d582fd14be0b443719261015e497c400856d0e961e4c2f9862100ca110417e82d10dbe066464d829d085a1e9448488f90556069c1c58033054a352c39842ab92ca3f2c192831f23410a7617e8aad10ce2b02145c099101a199c05d801f11ad03f631086e501fa1cb441b856c84fb5fac06180970226065a13cc44104064fdcb5e4273afd6002c46b85e10226190a0e4c08b0392183c1e38c5303560bf412dcb09159a1bdc55c41c9878e01942208c530842026440691e70cce02ec00f820302b2603446b81950eee154c3d7827d0b92228c5f2408b80122bb4032808b087a34a412d83cf039228ea133c6cf107d096e032865d0115072616e800908362c7c55b8acb039e102c39d86011a96) (ReplayFast.packedGroup 6 0x894155830305520d343b89790844b0bcc12d82252c8e0942112c2f304b6104c69881e5862a09f20f1c417031b041ca46417d85e60632083c2f304b6093c1e5813d078a0f3c15580b90482102c0e78251020e213c47e9230802f0bcc16e817d08b2063421e83cb04b6104c1278111000e07340f181e5301604f400b864104a20f141e7830f055609041ff8851020d05f6179817d031b1b3c12d417d847604f412782f32b425344acd95952ca6001c1129813056e05f48d190210646475a0becdf305ba11740be8033031a090211dc1cd05e610f416e836d04b61b3c2098df306de0944698827d0c021e6c47f884104d609a405a823b0e06443a1b7c2f304b60db46928007039a0b743678df308265c7447b88ff23ee21041358269302202d411d82a50552147443d82ab0a7249543719643041a1efcb45436d85e619f436396eb2cce004c003824f0222600c21e86fb067a0fb416d82a910fd0d9e38f971c86b302ec3f38c3486ab00144a3826c86a756bc136434f9f5a06047e1433d8c7a5cea19cc13d0766093a193d2a31379099e5e18bdb2f662e120d6c3f7000e0d2a085c7db0eb502e6155813d083602e41208063035a096c13e873b02161b3c2ea410b91fa213c194824e81730aac09e810b04fa184c21880b9041a57dc484927f11f25ed493d82a5016a031c12d824f0d9e0d9a05cc7bf027a10fc155810b04fa184c1d3840f060226ac13680b9109a23dcbda824f054a4f940818327039e479c12d40b9821609f430983a70282103c18084312406217c4b3823b054e02e4adb927b27ca0b7412d824f016a040c133417d82fa117c84c417da1563cdc0be8ffa86571b3415241078602041cbdc431b8d9a2f4a183c4092c2d0bfe26b85528427135402684a080db0c1c856804900da437c10993e9217a421c365940b206212a426b90c9116e167486a9071146e5cf4aa7888521ca43ac9418a7080db432418390ad00e2012406a82ff04461b2c049940b210e4b6c818816f0952571c03682b300350bfe346831b21aa0cac8388663096e0bfa195c307215a01c402486cb2816553ca6e9031095243ac44e90bc86370c6c83889af0e22439218dc4b50d1a198c17fc2ff0d5d0c1e024818b117d0bfe331807100921a344659319283e40c40c280f5299a20a484342f583020aba172c4c324ea21d2171c59d218d03be0a185cc80130024077429780120a5a170c00911cd0ace004946a855f00246cc42ad80122552155c00915f50a9e0048adc854b002458c429d8012173a145c00918f909f60048b1e84f3002465242738012323212dc009159509460048aa0849f002455b424180122a22106c009164d082e0048ca883ef10e41b58909102649440db874d11c907ce30b95b0839307240ee821920a616748c741f1829616741178db483df370c2ce8ecc83d710542078a9283bb45042ce9044839352dc88841bd80e213720ddc699090106d62168c9e83630914be792468353185c00541a787da0b5a0adc7910f2600ba0acc7bd09d6287435886b3021a082c1ae810d143a05640d384e502b5069e0868a1d154e2b5c5488ad10c0a10543668431034e20d456941a7821a2b5c3668a1d15a24bb460f89ab087e1064a01877b04da59ec0a88a7906aa0eb482a415b81d22ac457a81ef05ce1bbc0708fdf055e0bec42489ab10325ce413641598dbe0bdc64d815902b62ac40d38af482b7056c0d3853d1549069e0f782e72275056e29e8abe82b3033c17b8aa715ae2aec3eb82ed1f8104363de810d02571114ab7410d8eb25a32082c009160e2bec1d18aec81bb3f4429890a481730544901885303b9028e30484092d8661bc2ab8a4b10d621b439b87390d921b3442181c1100e59bc082810d0636217c05180b90fde18ec3e4863101ba0ba437481f6824b21ac436920312ad048e47681b6823f10b430481e1240647dcbac975324a259b42d0896e82375d8cb68977e820310ac30484072d8605140dd886a8083001413680510c1e4e3429c8c5300c6010408d80c30201046e028860f000a09b49c6853918a6018c02086170aa6046c080d78b2d260402028c009000a09b40288b1901862c7c300806315962bb417786cf2fca240c3ef85a32f162bea028c00900c62b2c002826d00121814177968f06a614fc0288b2706b22b72061c12306de5d1c05e80c303121dd42d7411b80c60014136819906de06b49fd8d8b092a0fa42848584817b5fac0c79463017a1f9a061c6130246158c9fd88b510d21f8c0c8815b018502ce288954c81330024588408b80122c1c56582e115b9018e002826d00ca251c032865d000a09b44d591e701d2018a032c00504da479c3338099000a09b421081ad00ca1d343b0800915da2c9c58f865b24a10196002826d00ca022c21081ad01660466333842108a606a43ff886e8167040c0048aed160e2bec1d180b282271f9c2d7408b8cce10843b4815d0cb221bc05d81ae80cb001413680650ed2199c8f3808b0133183c9c68099003a007c30b86290fd2154a032c0e9000a09b433384210a821f9c137886f08a651fc03240b380122bb457d85f7163d022e0048aed15ba046458340698012049457640638dfe15540314065823e044c2ac406380122b7419e8b1880a7228c557400580ca001402986350af6165c128864c80a70024029800500ca))))) (q (q (q (ReplayFast.packedGroup 6 0x4f9a0dac7c3013106ce04c81b5024a59dc13481b30c2a1f0cad78b1315e609b43a9801b0ede106cada888916da10f4233964103a252ec1e5957d2d4e0494002809b083606642f292b119ea2f842dc8b36836b0494b3b8269036618543e195af16262bcc136875300361dbc00281672b2656c42f0862d0a26234ca4884630e7e1dcc3ba87572c8210f45b6908721ca42b486f88eb206106ce04c95d90f86049608f8afe824710ac1898124823f097c589811f036a026208fcad503660264128812319b6241c08f4251953210ac18981228367097c589412384be2c4c04c81230f1e111c2158ac300ca2a0420482512d822fdc22794ef07422b9416e81b315e5094604c844700ca2a04215886b240633544894123824621b41284123953224ec091920310d609465e58aae824710ac0918e6a828b10b45fb886b23ee0ec44dc925104a2051212fc25f155e0bc42388ac323ce53a454c425f955e0ce458542578f0e1a6c3c54251827e1d341bc826c8477222c57981672e99082e3a98af283db0eb462641cb979a0ec45ee41c18bc618a20dad281053213941a941a38b3a432a08fc26d000a09b408f815115e504962158124814310ac2049207089e21ac43692030382201c0db875f029e0282032d68900c9047e1368a8108560004204986912a626e490183a110d6113c16e922924d606cc57241059e0a04149e5838300f6047c015833308b6026208fc023020a185c1d9985c82172bc45818a9713622b8a082d3cb070607b409f83a1020a042c26f811f034609e414584770415068e08f93cb0216137c082838300f604fc1d081670c5a1f541e78779257a006c0da81fd03461bac63f41b582ea329a0d1c75318ca1bf4647411fa796042c26f8105070601ec09f83a1257a4a84b2a968d039609cc204814482170e0c0c48166820b4f2c1c184a904be116a06bc4d9013502e627196211a65010e05c80228053008c3228063000a0484b34835904d9008e014802304a2010c3df812d050e13cc21582a701ae04f411d80a281af1114279825b085610543c793e3001a0aac12782f107522e4c23a8144808700a4011825101ae04b4279825b050e380c1538245020a0f3402181b521650416096842b027a028cbd98105129209f206bc029004609441e7843f2bba1194b3982dd002e106409e843501c2096c30488448053008c128820d0c12035c153810b025a068c221825b023e095c13680290555110e1e6812d2a461f1470180db036b0aac1d4824e834704b420a8609027a5ecc22181b52d86264c435803b0345110e09e812d04770ebc127410b854e0f3c00b843d249e4d24230825b07ca5f8c11d40d781ae0832011c2510482042c01182a5082a110c1068497025a1eb45af813d0556063423f864a892f125c09e83cb01ae0ab615380172691035e15686090f76035a24bc609011215fcc43813f0282201413682ab23ee10ec1e2876907320f8cae995c9002d110e304810b0482110c4d5852d04da621c09e44438216090409684150c12620c2b4825b027a107422182a7092e09f4253826d19aa2314409852b0555129e959928f0ac61ca407344978dba11fe1da824e88870ab413a402384a2008c221812d0672093a221c9ab05460832011c023021710d4218842b08720a9c155812d041a1efc3b14023848209b43038cd5310e204c09e88070216342c153825b08fe008c096410b848209b466a810b102d086e404821a858f107c0cc8303088643fc3b6861b28820e6435282c7272d1256090815d18691216305949b2b510936168824d05a911f60ad89d288e71b3c5d6422b845611cc8858235224d11ce1178227230908ae8b6919b04564452163c2c7288111b6441862885cb15dc17240d78dda59c49c891ff01ae242222cc4590dfd1176360851e88b7116c26584c909663e4a084c10917a50ce6204833888b71bcc26784b9238111669968159283110a614183fe88233ce40bc9030880b42b40c18f3887bb40c40bd90ac81ef2da407b94791ef50ece2ec94ec87270d8c9c18b5c871f0e3c8e5859f20b50e3e2cd859d20bd0dce1f0948e86e30dc4839866b20cd0dc6337866d217d0dbe3c389210f190db62078cfe86a70a1c6204339944e2f2a191c60919fd0c563bf95a8861f176ca2f42e18e8e0f4a154c60f000a0d4a134c41b08e504e62b1856b027108963e1888a839f0ec41ed418d87820c0c435840510d905f6a98830910fd05de3bb85a8820f1c2c8184017854e005c0be818d05e6096c2098177044a093c088810705ba078c3df813d067208340e78241047623dc47f91f7108258fc134423b80d248c46948250844b093c15583a5075a04f4120852d296a083413e84332c5105de127817d05e6041c00b843d02ee597c106825b027a073c89686eb067a4a8c89741e3887a105c18189a3069905de0c6824f02fa041c00b843d05e6096c0f181772cbe04f20bbc1cf07660e9412082ab12924b5c13e82bd0e76223c0bb86732255078e5ba813d05e60e94155822525ad0636179825b049e041c00b81e3027a073c0c6845d223500fe01f82e0844b1bec07396f7295506360be8107002e0bcc12d824f03c604f40e79115067a06343df820d25461bac88b41e385e6005c083817d082e078c1fb87931d2a5d0c1a641e3882e093c0be8111020e005c0f187bf041a) (q (ReplayFast.packedGroup 6 0x59ccc4c8651087a09fc5c386ff02c605a436691d51f8a00fc8dd4169a4b22c6a037c77b25421dcc36586ab01ea04fc02a813b112e013c0b48419145211541b986c70dfe058c38c88d52406084418c806f15ee0e9457441698dbe326c18b8a8d15722a94b238aaa82671b2c35583c31116106402a86df19360c5c1b38a8c814b1acc3bd877302b21f0c07680a50ed20e34054876b087603d40998417136e0d3494a827f145209ec37f85f11cb5029607687c301d6059c405860b1462134405240ed928e09a40b340cb81960f3c1e283cb0f0203ac4a3816c81d704dc0b4860b1095032e01c87c3019610f4b208a290f0e1cd436581590d621aac07a80eb26c24ea429c82dd041a03b413681711936073430281e2839b078c1b38a9d039a2a3a0f1c367153503ae3e18039019610f4b20816d178e034c01c87c3019628a421e964102da2f1c09b86df17be1e1c30b954f0026600c9cf820b01d6078c91185ed0bbe17c4474420b8d621acc0ad97bf259a0e5c41681372f520fd410786c1291105b63b5820a81971ac49cb87c30f0e553c36581590d5603d409f84a90c5a027429c82dd0dfe0bdc20c95cf08ca0834136816d00b6032c0b3837302de1b1c0b1871911aa480c108826100de0acc890821522a908464b38aa68197013c10580050195083630b846c81db1f0c9d4954f087a493cb3c967b0dbe449413683e307ca56a407685e30d8a0af41cb8c9b062e439c55c87531555082e07a816704d214a409942018dd62fc20f2c6eb1571074e3758b2083a31f0c0b783570b95073e0e886eb00124d8429c81cf0866479c20d8a7708261b3c15a890514f20b7421e95cc83a359dc54541cf88361f0cae78a7c839b157405c41b58c5e4e320b1c6eb0dde2b7a090c19702d6002206dd19d232a1c3c8b5409981b6048404c415f8286311209ec20109c2014a096c54900a5022e096808b22d104b638b870d232d048638b88c28233046484c90d30e2e437208cc1190e221c4c84a4119a12e1c5486840dba12e2454868408b8e1645ba040c1231795017685981810306400c69d8f3c80a3129402940438102014a016c76f279d00a626f845b00a5008e25d8052802f005c01180291a0e09f40218241078200b41638068805b083400b80230052341c13e802d025a0c0c20f81990c02014439a94db11ee47dcb3882a70882268a028c20d005a014412d8043002e00a41e083030046107c1a681cd01b60a9c045823d0232017405a851505490466016812d0712096a06dc0170052008c20f82411a0e09f40af80698b7209b2028c017004600a48f382a50332036c153802d125204b2021c029002e008c24a81b4805b005c016852d041900b600b8029077a00b402840298052010c1364029802e00a401189ab0ec204b40348241024209c4153813d054a0cac74488ff10820464b34934504b504f600b80690482531c0114069855600a44d588dd0259010e01180050482010c2dc827c8087008c69880168053083415580170046010c1e58d3104fa180402887bb2ce2096c485802923ce215412082a502821e9c1ea8487049d014615680168087083409697e9025a0aac021805110b60902028c409055610cc00b802302423f741528e3b12061f7c0b1824e808704b4155825b008609040118017036a096c36784092de20792021c12d075610cc1ed40178086005c096813d0046014412083b10806479cb608e910549010e12d8017025a010c106842d027a008c02881cf0481010e12d8017025a04f4011805104820ec420189b92d8209b443688f900d211bc66d40178046010c20d813d2ba6573c00b87bf041a103c0e896710f4e44c448482a5016a49fc8f3825b0d9e58f20e8c0230086106cae9801706ea01a20dac023036700141364125a7c6003204cd0950e16426a029c12500a6026457240538416014c0d9857f1531026604c805303662a641058cf9161902660d98a9900a62fbc04c87c305c1014e1058099100a480c0e981d1100a480c02981b525f22bca0dac0990f860f143b4878b0f0e19cc0da9455136906d63b489ab01321f0c0e8880524063194bac813f06f206d2029c0990f86014c63184170796573c5f1947304750746402920301320744105826d03a7391c50a81d28417014c54041d395e6287458941d181321f0c0e88af300a6074c00498291009074e973809883a3026418883c50ed21e2c3c386732c9615e20dac617078a1da42d6826f10de17b412b411fa54a5f0a029c1b5079e014c349878680a702640da95d9036a047cadb80530ce60264a0c87730036307c30695af16da07f4136411f80a619cc35a86a10ee6006c04c8c1f036a57741e795d90c1a56bc17b8651162610f41f18397041609b2029c11f036a0f3c0d981d1145256840299713019e1b7c7dc8fb51f763ec4117847280a702640e8811f079e06d451495a127e61e2c39a860d250256bc029835703662a6485993bb21c6131c83b40538eae014a0e8c099036a07449408b6d29810746aed8098823f02649b081b5079e1b4c0da888b15e659cc21e80992d0e1d0408f8b1304da1d4c00d94ad03a5047e20b81b52ce60fac478843d01320f3c2cb86172b5e17643068211307a11b4188816f0ee6074408f90a9214641ec14e86611152559a08fc11f07762174454829c83a3228cac483490096) (ReplayFast.packedGroup 6 0x90207bc1d100d2105c0f9812116d2615407b93390e36005a090c3510caa04820f9c1d1002e07cc5b487c3313107ce0e8874706a1074600b95492576074419a83370242249426983b283a3552400b81f31a4a493c00b95490c1659d409786ff02c6074421b816683a30f749088008825f089400b4069802e5a2400481d104d2005cada812f15ee251c03441d1802e5a24004894703a1127ebb186eb24ad1276054839e82673d4c8318f41042a0eb47b240ed826603b211dc23b03d9125e40e8b0885c30bc417044959f5e05ec7e144898c1a50ea23bc69d0d6a569c9d7848b08ed0f561ea805304fe42d2243c361003511fe23f8f8704fe46aa23fc05304de3e4218ec623063911de5f3812b265911d69b58098873b18041ce446f924249ca236c40312d9119e79b818321561e0c26f44638556584a230d1b104fe3e321b3c61706ce592c2b1818700cd117e30b985d18f110b63c1813c87bf3cf48618273219d0da61b48f9504de3e2a1b4c05304fe46ba016d4d107be00b41b44323a4be0b6a171c27d1e610a9e1e0865284f70b8c311826084e30f043a397d684c309c413d90b904c2431a13dc2a704f642d2138d0c5216e09c486841cf885a005c0e784550d9e094c4a086eb064629ca216c01714ee1f0c2164449b07e3bfa21ac245088248bc3f9442d88922a2c21695b70dfe557c07486eb1fd510b600491e7151629fc3758409151610b43d2890912221f7cc24924505ba10d453d83a101a229ca22dc5070b0d11565458449802e4a04004444380a2433a21ac009151610b4bb197af23ce29ca18cc27f04de3d9a173c319055a0b9a217c05121250186030826c87c30f849fa44138b36424a205c91914fd0fd630b958287c71dec3ca43a78b62167c2cd905883db08440f68bcf074e2f0a0f6d38303d90f6e3c1802887ab3cc41378f2e8793017c02393e687871c0c09d43bd847e015c36d43bb906622aa1d6c3ad04fe1e0c7b943ad8f0646021c9c3931ed609fc8bd439384f20a947b44389a7fe0a721c1d77128390c7e30b8f2a84d7102c7e0826b1f8e069422f831f1f850d9e30b860b0c52158cc4487710b510d567968179204d035e06b813c86133494a41863324e1082675b830904110c4e20b83c90ca104962208124860b3b6cb65424fa432232ca924005860a2b8c2078017000a2c0c189861704da186458485d70bc21bacb158909121a23e43ed824f152e479c56086cf0f361e5c2e987350b16123402882ab0a65093e00b8619161258ac48480051606175c2f0824e860b001458185e119da0c1454b43139602181400b84e30c322c2430b826d0dd614fcb158909121a16643fb4305802e00145818619161210e430b826d0bae17846608ce914fe040c0a193d4800b005c30c8b090dd6185c136856f062629fc0028a970c061574499830511f21fdc2739201272248c444d4305802e18641828b088627005c30b826d0b722c0a131c419078508de180885880bf0f3c02f41df90de56ba0cdc19d033606fa0d1c1a32065017e00b818b0626017c3c082130f060f4a02fc18906ce005c02f826d06aa1e5202fc05f06ce0c4c0268017031239cca05855328d209b41c185110a0e1e542f0861904c60e2411b82fb05220294bba81df13ad08de026824505b60f842208373046e1dbc4eb4389878e5242131cd2504c50e0e02f8367002e06242a9826d0c1a1e541bac7790c510d2620e8dce86270c4c1b381890ef60cee3ca826c8627017c11f426385fa098c98b8aa4847f08fc863826f21710b8e86182ad21c50a7e1a48016847f09f415690b480bf0d9c171805f04da0e8411f831316120f1c1e68af1053e2b8a189c3a1080e0c4c55c81e524890c4e203842b07420bc4224886b2406391c1e3840723da2bf211fc3a1151a2a5c55182f1047e0f1c54a405f86ce09b4171801703161864005805f15362a34050c339152d017e005833b0856017c55882f10626028202fc42b0742017a19dc00b16020cec47b86cd0c0e138c29f84ff08f620e4b4d855b29162c0a1b3c01703120d221b1c617290a18a21accaad10e62ae21aac7790c590d2630b834886a7013424e860b0e850d262d585d9018a56ba149c41d05250cae30b83b30b5507062ed81c0863345dc137917c85cf09f48ba42e3802e062400282a9018a09b2170caad05ce2b4a163c2e3205d0a76254829c856b12a42444053898a014a159c6ad00a50ab626180528557150c02942a7897e014a152c4cb00a50a2e2df8052850f16dc029427f8972014a13ec4b700a509ee25a805284f312cc02942738962014a138c4af00a509be256805284c312ac029425f899e014a06dc4c900a5022e04580da81ef03d407b425b88564f5212bc605134d094661b842e835b0fa40d642138cea084a127c6090a1509060ad8ba484770ed41d883ab178108461b183931669082e33a849e83c71dac9bf41cd802e1ef43b0820c82db12f40294169a3ce00220acc5c500a504ce2ce859b209d03b6825859f22fd032e1228419087a0ffa052c60d052245e428f406f95622ae4552968f155900fe300889f0af900e601c86cb007e1374014854f16d100fe3e1878d079e0f141e580ed01d500e63e184a90d66056401c80cb014a4d8428084d106aa1dcc3e1988d27524d843b992a10ef614e416e813302de1d34355806f082e))) (q (ReplayFast.packedGroup 6 0x7442109627002e28742208357048a0a6402d807105b61b8c0a18131207640fc81c8223025d04c61458117025e0774829868f03f2198c127412fa722072a08bc1c9045e0854823410f802e11040e88421048a066408b843507fe0df41bd810e822f005c08b844103a2183c2f585e5025e0c542c5412f8f260fdc3e39369093a0e7c245812389ba008a08bc01708820744210860f0332045c21a936907ee17941ba839e822f005cbba91e70882091408b85e502461de4ad44123802e066421080110f26048c2f283f70b022da41ab82530c1e0e7c36580010d7a124c14a802f01761a1c124826d10fa32ec6ec84810cda337c77e4123905a082a08bc245084206641be844107fe0dec00b810f86f20cea060c0c11019042621a936907ee0e5207bc7c1002d03be23c8016818b01cc06240eb81de0c648ba408d811a418c075897a811b2614119808c81e70f7c3c18b3901de03cc119821d04e64502079c26f03fd03be18c80531ed103ae10a822d1ea50386bba80550279034612f917c819f249c13640cb9e4605ec1aa40b9830a16aa05bc7790f2902c60c18de080ff01fc0c18354815702c4055928a814f19ec22b40898ad631e2032c2a504f205b47c2403586b22a32007c03d0c0e005c00780351996019457e841507ad019600b80350f8618b429c964b04da332c0cf803d078a5664ae782dd0802106464d8381159a170403284e300125a9439a8088813b25dc1e2843b0f86105c3a38303136e11a413881310a521e341a6876718da5cf4a788121015228a42f884591cb5019606786df0b820d3c24a8039051500d6007803500ca2b8457b81c30079019601a80170f86019404482632d42326c8744065806a067c09b82c3002e1f0cae7841919361b7c8104035825e005c00787c3007a2bdc20a86cd006a04240044035802e5a1cb398afd087a1e9c568400f801e00f401a80b700ca00241e78035007a003c00b87c3016e019400480892bb218b404e8b6909a6065a04ec0170f8600d430595d92b6200f4007964b04da02dc0328009013a067c05382f702e2178440f86df1936033c0e0862d06ae1214c46810300721cd439f8195022e0bfc0df80cb0f1609543ab80d504720794b2e406582de019205bc0172b62178430583cb01ee527a032c0170c160d5c303819f086205041518aef310e086c144826d0e6a1d3490680eb06f100d6032800f1642005c3e1803d016e105c1e58465087a105401a40b780ca2ba4206800f1642005c3e1803d0c0e067c3d386cd0f622b6471d80092b6e23fc48093a901122b1c06796a110821f7416e80b704d5019600b87c300ca105c1e58465087a56ec16e800f007a18b429c80b88197252c56640b982c60a32032c065079e005c9b0856f001e0d5c3e1819f007a028c0538c9b0dbe1fac05c8aa52b5a2aa205cc0b905fe1ac40be831681731b5c11c87f50c7a54c2053c01727520b749b085390f8656dc0b181eb25dd028eaed801681130f3c00b93610f861e343c381c5032e065401c86d280cb1744004400f80ca07341368151086214b400b8c1f0e9a1e3c1ab803d0c0e067c0f580890012621c66a93d515d2204c40a81030c16201c47c88551a162af436696110e6a2aa42c78111001e03fc06581f2811314b40cf8065087e005c30c803d079e59ecad8841915d22b1c64d86df019e02dc7e183a5156501960e6826d086214b400b843f06ae00f42ae80ef001259ec20c8c9b0dbe10fc00b967b08320f3c9d492ed183e1a8c3e186070fd605f417b810d09161e3411c873501722a9201ec03d15ce019458080890a5a2c6a044c03d15ce019458080691536105c00b83cb0f8656ec23282dd087a4d8456b85392ce21bb4484871d11f21aacb7a406580ca2a6c49f8089024660da044c08915ea0ea455840898112019454d8407085600f457383c1031a113c16e80a301a205841508ad68147019454d84070856022401e8ae7031a113c16e83c1158a606cbc681e08113005c58d8a1d16362bd40328a9b007a2b9c49f8017039a09b42798151158a09d41fc825b15ae0e8408193ed0219019603283371635019601e8ae70812005cb44800916be2bd418183c100ca480ca3a975308820382032c03d15ce005cb44800910d660dc1da8ab0807b0224004803d1636029c580801700ca2b1412084f3153501965808439002e094c0328a9b01460ebc55840a7807a2c6c00b87c3079e029cadb826315ae2ac410487f115e9029e00b82a908720c4456280cf19361b7c7e391a304b21fac896403d881e005c30c8a1d039a314c57a826d15360c0421881510c12246c580843f183e59ecad8874d08322c545628c9b0e761574087879d11ee23f44808853114203cc42f8839109e1f741bb85a5014e08f419683292b5600f4a274089802e022458d8a1d15ea1ec421b4089881e005c0448b011352051458a4089802e02241368947153607dcbd98b14811310e400b814314d6022457a8269153510de54d833798a6005a120d6890081089637591ce820304041128aef075e2ae2112c407088e13cc566841d0a562ae44368def05ba058424b4101881211342ab810110da1cec577852b083a13cc5664101802e2c84204844d10d621b4901836b04da0894129986901460402112c973159907ce54887b1159d03860708ad683a35a240314121a82e) (q (ReplayFast.packedGroup 6 0x17ac033841102be3692010c021002d016e00b85e50bba18a43e1801700b601c42f283fd0bde17ac2ee8629063a032c0e8806908a61b94003879307f61e4417d882d015e0a3caf786bd0f8d016e00b80cb00e217941fe85ef0bd61774314831d0dca1e4c3c88011249e02bc416805a8197005c03485dd0bca0ff42f785eb0c520c7437286df1936283474a822f045a3bdc26b8ce281834ab4a924069802e1e3c1f887910f2617942ee86290bde0ff42f586e5063a01c44168453035e013c00383fb00d2016c05780c103a20a3c00486bd26d21f1c06540c18dbe11cc6fa40af802e17942ee862907fa17bc2f58071035e1b94003879307ee5a241a6874500121b6401b8a112711016e00b85e50bba18a422981af000e1e441fe83f107ee0bf417d80bb002204d41a6812100b6081c5b487711bca378400d8dd91be20d844e1406994760b74034803d1552079420783e681133a2c2cd8ea080f7003c546407180e201ec00b85e507fa17bc2f585dd0c520c7402f816f0f261e44416877f0ef20f340448187015e2aa42d4826d016221f406080070bde17942ee85eb28a236241928ed8818332b414b89fe815f17942f585a904da02c443e823113b2052c5044089802e17942ee86290ef217ac033833a80f7005c03885e507fa17bc2f585dd0c520c743728089015e134cafc807b0b1502be3c88793105a22bc0ca87910f2620b400394b50f124a847a4851b1551022600b80710bca0ff42f785eb0bba18a418e86e5000e1e4c3c883f7105a02240cb819501ea048c4578057069a04ea044c0170bca0ff42f785eb0bba18a418e87910f2620b4038800709a602240578789018209b42d5845f0d961d544518aa88183030406e8aa90eaa11ac0c2859d03aa281206ec6850d2e4a840f840c194063a4c75881ef1dfa0c8495085750dce3922057c0170bca177431485eb0ee216a413680af01633b342cd8f00815f17942f585a904da05bc3ca86cb1ae20abc6f24089802e17942ee8629000e0fdc2f581ad069a01ee0c2807a80e3005c2f285eb0bba18a400383f700e2022405781ad069a012405880d300f716ac03d40b1800e0fdc3a3834c815f005c2f283fd0bde17ac2ee8629063a02242698071000e0fdcbb8983b0686162cb774089802e01c42f783fd0bd617942ee86290dca00dc004407d8d1e549201bc01700fa35c418885e507fa17bc2f585dd0c520c7465f8cbb016205e41a18da51bfa00dc11882171be24f2c6ec4037997619b401b81d9104a4ad495c88cd1a8e37942688df1117a37a203ec17f197d01c600b85ef07fa17ac2f285dd0c521b94004807100fa05ac3bf8d710b1e0b0a03ec00707f60ff42f285dd0bd6047c09b86bd052a326c6fa4071802e17942ee86290bde0ff42f5831d09a601c46b881372ef6162c07a808900f71dc419d4071820657e41614011802e183c210845300f601f4008807127b2005c0e89363067501c600b807d03a201ec9b184212c4e00440778245015e043c220820501820fdc0ad839909160004091801703a2123c03840c18e421edc0a040af802e01f40e8807b26c610841368011048a06643ca86a710fe0e2c745859d1b6901ee8f3801703a2002400b81d101de004410183d100ea01ec065407d802e10843078453002e00440e8807d002601ec09c8c7880fb005c47d8011003e15ac07a807d10fe1da400b86170b5901f600b86170d4e16ca038c0cb0011004600b84210c1e114c00b80af002203bc0e88071021e3782038c017018201f403f8617015e01c400880ef03a2183c0cc812d273e4a6c09c801d0be6479c277810f01ba1012097c82b030605ec793412d802e01f40578071002203bc0e8810f06a9030600b807f0022074421080c109ee18fc06bcc79002d0306afe801680ff479c00b801103a2059c07780af00e2002403f801703a200240a1826c80ff01fc0878f24815f005c0e880ef00220f4203ec01703a205a2038c01700220744210807d015e030416e962700e2035a087c23b0421035e00b81d101de00441e8826d23ce002419b87950e9a52441ee80d702860d92084d0270b3a429206bc1ed23d22082060c0170842091430781af29860b4422280170842183c0d794c305aa02bc008807d04da52443ca40af802e004403e81d10c2e02bc02481390b5502be00b84212bf901f600b81d10842183c62c95ea80ef0e3c38b83a68023005c210860f0022114a02ac12d0079004600b80c1002e11040e884210332043c0848017101a005c00880770c1e56a4b25862d0bc209b4a9a858b0ee633bc00d4011802e043c03b8055033209142208421002207443c5878d0ece31b42c4847d071a0504063872f001257640de812f00f9015602a954f0f1901de00b81d102624da40878a1d048a11041ab82530d9602bcbc9877701ae160433a83f504da4d8c03b82db0d3a50648f38d692546002400d84670b3641a483f8f310cd206ea06bc0170eee1df4365856f04a6624c13683d50036166c04290b520d20114a7240af802e1b2c22081d108420914307819902c20e5c3c483f70b12160c06b862123ce06bc19f85f3015e0b6a0b0c44100220e349e983ff01921ae40004131802e043c0e891e7001204c4065c07f0195050640680168263005c1cd8777143a11040e88245025e22fc19181e8825f005c07792d504da) (ReplayFast.packedGroup 6 0x540aec36f0227515c0cb4015809a017c9f394570da5004e12295350d421a741328c952a7a00540098373260d03c617b8651087a490a024c16101ea002c0018563116a09640ee8001046901160b0800b007a080c007807b122e03c45484003800601240ae80448007000c024c0b90269000e0ae801d030a000c11f877d0e7a1ddc00d978b0de206240b7811300960dc457b85050092428a0aec05f043200c407a81610376141c00086650166013490e84a12c46084c0ae82350322007400c97f700ea073492f824f302a074417e898b155a0904552424faa7a615496f82db05f6029416f97ca807f00fc060423582c21f9c2d3818a82bb01340ae4219806207e607a81b582c205de02d8130807f0904581873b0d9e00fa0aec213243a1e2206bc1d104820e8c55f40c1837e074455e824115c502e60d6807d81ea154a001c07d0172000c06080d7055a1aac26c40d7818202e400180a700fa42dc38890ba8183058405c800300fa04d41048177040e029c10e803d0a7e434205cc07d02c201cc04780d70bb204c4022c271047d000e02f90a5008a000a035c05b0f150126243907c808b012c83480491ff201f405c978b008a1bc485a907f042a15dc559404580be02441de4003812e135c00190c700fa42d40c2816f0b2e025c0ae805f00fa011433082e5053a22a44688d7b201654c495e8687203a03043828235045e406c807973d200901168c5918f05ca4042001c07d012e135c02f816f03220114aa7806b036a000c852406b80d646b433591c880d7198432f91b28007165c83f81f9235a416c8e4806b06be15d414e8389114a000c94182b483f31a3c11180c0808b025c12d85af09ae017c2cb816f049e01148c7905b03f206d48a941f9842a01ac1af82892a0607e434a82990f52471a022c25b0b5e01f402f816f036a0a348c59141008a0864347832f0ee24642146c6630b5e165c117877101820a7434788a5229e455c95a8b30849f135c02f859702de447c888903d051a43f40dad78b137d02e60b085630172093a03ec16100fa05f445994dc80fb013403e8683038606d203ed06900fa017c852407d8426431c1098161009a017c2cb816f0cc608bc14a93e70322134c14e820911526174468807d051d0a56117818501ae0824a6e978b00ea40ac83f835f15550a3e8a9900b21fa4bfc95b829c84f73494aa480bf04f50306060829c851b4fc4144c3bb053909c63bb85ae803b005400e809684d7459c7b4913710ae45fa128cab908e22a920cec17519b62c220c5c0f5033a490209ec53f007904162038dee8157073417891f72c562ae2053c1bb02fa029c1448209015604f40c5810504a209c44514251805606ec07a81f3021700f455c82a3151904160dd80a702fa0a24055813d01ea19f408240ab826a082405541059dea500c04c40ab82c205da053c161026a08240bb817d037603d405580a704d602ac0dd80f502fa029c26c40ab831e065c0ae8105051a0f340be81bb11c203d4c01867b074217d4363802b02e207cc36c94030d7e02ac16e82fb05b61094183810a81570b54085825101560c1a146c197085a04d2144c05711c102ae17882e9177e2ee41518b82802f02ac00b409d813a005a120c241002d09ee244801684eb11dc00b4273a946005a0e8c1d1002d09c622f801684d709ec00b426986ce005a12dc363002d09665de801683bf077c00b42558612005a129c353002d093ea45801684930c7c00b423dacea005a01cc039002d06a60d480168477251c00b4145828a005a052c0a5002d08ce1958016845b49c400b421da906005a10dc925002d07060e0801682a7054c00b420d841a005a015c02b002d085e4c080168423332c00b420bac6e005a0dac1b5002d08261d98016840f0c3c00b410d821a005a095c12b002d0816b46801684070dfc00b41ffad4e005a0fbc35d002d071e0e3801683e74e6c00b41f186d6005a005c00b002d009e013801683df341400b41ed943a005a0f5cc1f002d0786275801683bb2f1c00b41d987a6005a0eac30d002d072e6728016838745e400b41bfad12005a0ded67b002d06ee9c68016835f564400b41adab5e005a0cfd64b002d0666ad48016831b4ea400b4183a696005a0bfd3af002d05f69c7801682f318bc00b4171a6c2005a0b6d2ed002d05a6945801682c3185c00b415f8c16005a0a5c619002d05062a7801682731ef400b41358c5a005a098c629002d04b631380168243189400b411f8c46005a08ec621002d043e307801681eb183400b40ef81de431413790b681df09e40b690b481b7431406d90c681bb09e413e90d08197101c92240c5a18e424c38b90c48177005c352860d11c6117401740af8dd61152038c603128501a600b860d0d3a0c9a02dc7c3002d013e6558016806f58e400b4021802e17942ee86290bde0ff42f586e5004201c402d8edf006e1f0c17c82df1bb900de00b83f10bca1774314879307f61e443c7953b05a22edc16b4021802e016c2ee807108a606bc2f283fd0bde17ac31486e503a202ec00480210022047400b85e50bba18a43bc80370d96031419d4021802e17740388453035e013c2f783fd0bd6179431486e503a2002402d800707f600843bf877905f60a3c35e8ebf00d20c4465d8dfd00360e445308de480d31f1c9b480170bca1774314878f0dfe)))) (q (q (ReplayFast.packedGroup 6 0x8c0a083e3007e33d4aa48122807f4f643ca4023826a03841998cfa8043008409c81cd00890086001806b04da00840d4806f02150086035826d02c201f4035826d00f6154c00c818f0206065401081610006077c03383cd0046156c2b5856308f613e4059813b084200fc552407b803206540b0820900cd01ae00c81950b2e0e841e383cd00d5006603d80190eee02e200cc09f01420124136814100322922050c0b900be000c07780a1021e06cc0df81d10ed206ac17e89bf0f69028602f81910206000c01e831b014103be03d81390216000c037c1d100dd02e62d7833a813f027c2a9804904da01ec05c87770f2902e604f8553009209b43ca805f032201ec04f8553009209b408f811d000208fc16380ef0a0e17cc22d80f8813f01ec04f87770062098204fc233030609b203dc25b008b09b400ad0cf0b3a40da007c0f50259000e0c68003008a06cc02f805b02e200540b681eb047a14b4108945d038a03d43c686d7049a003c327868104722a3200ac17100b601140c680030366017c03d8163087a0bcc0de967307ca00540e5800f0dd62a8a03dc17100b6063400180450366017c03d843d05e606f4b3983e5002a027c0e58202813f01ec21e81bd07ca016cb39818d05e605c429c804505ba000c0d9805f002a072c1268439120900560e08553076e0054369923f01ea148409886fb2ffa19e42f088b524d251a416d407b80b6063403d826305ed01ee03d86ff00b6000c13681b31546003c0e580e9043e07a203dc0030dfe016c13681b302fa003c0e5822480d709b45558ab91552079411b4045879e016c0358045013d01ae1e78154808b011402d83cf0f0e065c0ca803928ae0f52022c3cf0ee6065c0ca80390089000e001805b017205c2022c05b06dd000e0d48003079e05e2001c1a30092017c02d823b00d65e2c3b2953100060c4ca6888a300f5000e0d1800300be493c02240038346000c0b0815f0ac6067c9398259030a4dda001c00303470f3c0d140b381ea015c0598507035e1b0a0d1c1f9032a065c0b880390aa500862ee8021037505f65518a95119259720bcc1710aa60bfc0aac1970072065208ac1151fe504a67f9908f022b425c17a90908227044c0af83cd198227bc90f84d302590326849827d212d021e04380c8822727bc09483cd013100861f4802082130a2c13640dd87aa012404d40db840e0872062c3d9094502b62288a96815319fc0bc95010ff2395c28f94a6813f1e3408981228133065c02693e680db037406d405591b204b2019c279054a3ddc7ac82151e8d00b67cb82791f3900ae01581b28033165c29c8135003200cc01a802d0f2900ce0b881f3040e05a410e84d929864e9ca1382730de20b5400d816303f9006600585e50a7202440cd808f0b2e06cc09a817103e6081c02a818502aa05f400c8169043a136400b80ad017e4e9c319942704e60a9c211801b006607f416a816280ab002c02f808f0a7204d43ca810904e613643b882c7091e12340d180552eea408c190822f155101563ca813504e6064408a80a8805b1354269817104da04d409e8035058e1de40c88109001617940cd808f03e6081c026949100aa408cbba802d066a0d1408a8823070a0ffc07482bf01310156047826d045e61cc2a3811509aa134c02a80990e1601b201ac18500be06cc039809f04da04e426a848f091a002c2f2817d0dc203ec3e680352eea00b4127801b04a607f437f922d0582166c062403580b609b409c803500361e2412981fd24c21bfc95e874b06960bac17e83e084a71c2c2cd90c6806b016c09c874d0ee24a841a888a304ce151c01a424f82725dd4016841d107905f6005848d091e017c03984d502aa02a62f282070272016c0548055000902a609c805b01d24d4422081ef02fa049436a80a90f121d2c3939261273202620bec2fd08e90156026838504aa0bf47e5852304a100c601880f5037609b415590c501ba166c139801a806300c40be826d0412094c02a8ee91491060e15583a6819b0b140668182844b0144112424d8d9a00f211acf2104fa3c7a114c16108dd086602d81ca84270bf411482fa80fb04d403e813083bf06543bd878303bd080e0078aa2840309fc12f91ca83eb182420a93912cda05cc0fa41fb888209320f4c0511fcd06260c48f9904f23e7a0c4c2a504fe47120aec4e90df103c6178849e81a303c413f80d081e33da413e8f6c81df09f46f3405381d60da4384805304de1182064cf3504fe431a04bc76b261d021e12f82e280cb019423f401d810e154c07a80f10d421a7434f86470c7a192417d82fd01de0834098826d0bc21e5400e83d5002605740c387810435007600e805f2412025c10780c881df03c417e82fb0d3e021c2a980ef04da0774024801307a903be3c1877d0d3a1a7c0e380870aa603c412e86a10c7a1a1c02880ef0f2a41fc8528215044241a47988073292903be17d829902de07f483f90a521960d8414381fb040220bc2af92c327ce0ee4094832103d241a2043c1350efa1e0c34f8209009e09b40c482090f2a03bc101858f0252061407082ab21ae429c79990c5010e41aa101cc950426015c0cb41898c7a057c07a849b01dd03c60c483cf00b61a7c10686a10d3a48fc078826304da1e5404bc073112e025a0c4c18907a9014e23080531f2d06260b8805b079e) (q (ReplayFast.packedGroup 6 0x237c17d8fce805f050c163810720590076003801f002e04d43bb977104da50743ca401782c2001c00e400d800e007c07a81bb000e5c2c003800d0136007c0178017006a011c28e803105f9011e07a942700a900d60038017001a026c00f82f3087a081c0b4821d008e5c243388a0b03b6533420d820f067a11f2017c00d005e001cbb8941d003e026c26c8147299a123c136808b1dea0282017c007005e007c04f402f800e5dc4a0e826d016e001c00f813480570b5422087ec801b00ac0268007001a007c04d94cd012622fc24782d500e6039c04f826d006a00bc076403585aa09b403b802f83f652b2015c007001a007c26c80070135003600f80170019007e0a0809a802f135404d400d802e003400f82d50de21a8422081a6803f17e411685e3003b002c04d401781ea19c446c851d0bf2231c03a82d50d6605fc090400d81ce01a2003c017003a050400384d901c220b2003c01d028200ac00b868300b25dd4692848d083a0034123801f005e01ec014805f00de023c0cd8ba13062012c00386370d4620f416a80a90bc6054a003cd252eea10740258157000e48b4001807d127200d436382f116062c2454b86eb00e101f616092b10d51012e00182fb009501ee00b86831a4a007400f81410d6200ba00fc01d03ee007c00e8141002e1a0c72b800305c200d401480590dfe024200fc0171a4a09dc3418e57001a5dd407a801d0282001c0018125003e5c44b62971905ae00a4073807900f9007e00b86831cae03d400e8141000601ec014801f006901ee22283ef002e001cbba8d25024a0034123831100b203d400e8141000605bc26a807900fa29343f382d504da52441e6826b00f60a5c8b88221227901f603e826d0e9203b203ec271041501e607a801f85e20014096400d803a123400b8d252eea01643418141000e1f34074800d048a007c014807900fa09ec072923d010a2e1c04482cf01231ac4059408980560f340c983c30d223314b7f8cc8810b091407a851f052617c415f870313ba609a03ec01d0282005c692801f005200c63588862803f03d400e8141002e001c3e6848d0006012404794c3241215b4954851f03161fe401a82f10009007600b801f222600c40918677288e1ad4079801d0245012e1708034803f005c00f8031aeea044ca9e401f802e007c0258031024619dca2386b5003a0b52025c01704ea048c018c04b00be01bc9f3401f80060bec170803501d5005e044801f0092017c037826d006201d435094af2992005c13a94690d6a510c10280472e96122c2e38003050e006c0fe859b15d2267c1d790a4802f007c04480310de201d4a6486a100de000c0a08091002e01f417e8863070a2204321407d803e022401886f100ea532400b809102821a84a57844100de00d4053824510c6091c1c282d7110220ea018c01f0112000c018803505c2029c122807d0282066c26a801705aa0f84168806907d6055a00bc017241101f613a923f05a900c600f80890062050403e801d288501f60a0923f028209d400182fd00de084c1e48372806300c400182fd01b60a14103822c80f73da42cd8f70803f026400f813480670b5422082d307e6092c91e87a2803f022404c80650cea1ddc019849101ee00ac0fb86b1105a1e0c04280b100f60fb400f93a701760b3416580b930c2029c43c978b00f902e60158e2b017e19643e78332814f000c4d9407d84da0224019882d010a02c403e407b80060b64170939701da09b200fc0b1141e1124032867502b61ddc1f6951d014e09b403d80c50ada009400f865910f101ee001800505e201ea058c00305f60bf415e8a0e8067022404c80650cea1ad435081350f0600cc4534099811205041ea8141124202e40a080f501321e0c1e38781030e06b40ec8897192902660a086750d6a1a8400e808c8113022404c80290a22048a04cc0890006011c02f806f003201cc1e4814109b2066c00585170bca530c04c803505f60bf4140838501f64ac4451409985ba0d0438a822a8117072404c808a811303e402f8089114502661178223293243f2045c08b022e08542ce91528117447c2ce903e811302640a084d9091e03e402f80bb011200d41a0808b044e44a2044c0990282136424780f90336023c0a38003009209b402f82fb05fa0adc15c82bb070a00bc7e586a7016208bc3ca8089021502c6024826d071e02c4085c0fb085207ba04cc0f900de017c04c823e81f300a40a082b321c60acc0b793871e6a431c3bc8297040103be14889b2805f03d401788631839038607a84e923be18cc11640c981ea05da059c02f141e079a050ce5703dd027e07a81ba80cb136c032406b876211b201ac09f00d600d404882e680d7013401ac05f013e01bc094805f00de4f9c050804900d614e409a80350031028609e806b813e01bc050811500be027c03780a102de01aa050c0a109a64252050c0c9013f027c136804901420bfc84a40a1809204f204fc42f09ae04d403ec77700f7104c00d403189aa00c2037c185003101ae8b2916b055e4032033c15d0a3d01160a88af08047008400c819500460acc01f826d07c60b1a01fc019053e0652011c019032a008c01f82690032065413683e320461e5416382310ef23cf201fc019031e049c0ca83cd10c1008e00c8195053e00640ca83c7079a063c13681b3302a) (ReplayFast.packedGroup 6 0x342788031080e2cec20397631212201c06f847102ea61340d0814900761f4a018c26d006200cc0d98287153900ce1438a84806309b40079763121e2064c34402f80a25d8c375890d0fb614da009ca9d03a6032a007c003001e09b40178b09126605d4900962b029e050c06c890914fe23e40d98733152d003e0098003005e0034584800f0dd614e4bc5962b121200c48f38ac10d9e24141768aac8063201c53f8a9719f207c4581400f800a003a017c1ed0027000c0098b09005b03d401b4013805a000c57886eb086624cc3d2817523fe242409f814d01b2004c54b9647090500b60018af10dd629fc21987a5121e206497c402983da0404551402588c61152011c0490179006e0718204802b057cb584013807e06ca006c43908562c22003c0ad0079000e002805b001a0f14001800702a6002443880050006016c0ff800d0796004c09b9003000a000c02d81ff001a0f2c161801384b200142b1805b02be00341e581ff000622c43ba804e801b001402d8199000a016c00d800d03fe000c00980390045004e006816b002a000cae1805b00260032011cb8d0b2a04ba00dc0a3000a032200ac05b002a1da41064015802a003402d80ce802b000c1c1800d02d60014001876b00b607fc0f1809d01a500160b0826d00360474002800302c200540b3800d078a00c200ac005001a050c00a401b82e2001200ac05b206d001600d814b002a146410f81b9000a058c1588ade802b00542158004802b0014011801b004a00a40b08015029609b42eb85e119722bbc0808a2f15f900a60b080150366052c00d826d0bce17943a7922f15fa0fe41d48ab88047006c0a58acd033a04fc0118014804b058400a81b302962a8c00dc4390536005421c81b7003304fc01140178032065200ac01702c209b400a801b002e00b40b0826d004a04d43ca87790eee4e0426c8147005205841368a49027a175c0499771171a23cc8f38ebf05fa0462012c01702c209b409a87950eee01b200dc01702c209b400d85e10f2a292409a87710eee04f4b90806c8037005c0b0826d002b047400a401782c2059c00b853900360474018802c802f00bc00b802d026a00cc01a877d004a00a201ac16104da178410d8d3b0e5604f4b90828a806705842eb85e10faa0efa017c01702c21dac01680d3005e04d401283db02d500be00b81610ed6034c0b3802d0a7200cc012c1610705005e0b08383004a00bc0b081670ed600d400b8573005205840b3814b0bc204d413991e70efa0c2c000801c802f04740a0801730da1e141c3878c806b009401781610ed600b42eb84db023a050447a8035058a4da43ea8030806b05840b2402f82c21dac04b83d5192a021a012c161004a0424016402582c217840178d3b2e8a0092019c01b02d500be07b813d02c2059c016802f0e560474018c16100b900be07b813d00370e1c0b0826d0036166c0b0826d218a0474677402582c2175c3b58d3b283a0094066402d82962a2c53f802b881247b41788a74803f162c2c8856700de5dea00bc4d125c5001e00f805f002e013404a8073053e09b43ca8779000d005e00b823e803f005c043401d84a22ab200bc77b0f06083413687950ef61e0c00b820d00be0f1c3c0818703b2225c64a83d4802f005c13688270516007200bc09b0f0606242a98783002d0076004800114e9004e81b90b302e6400a006c003039d001e221826c80030074000800703ae00140054007802600340008141005203dc00e800701ea2a2c5848b2105e20ed4358801f274e019c01582fd018e0c14551402b8002050400680290026001c545801d16120ed4178908f028203d43bd87830416018200fc00d00020504014882d0026001c545801d16120ed407b8b21141e0e74566401383ee0006003801d00021aac006802b003e14e4016892102b20a2c13681dd00260bc4581402d94fe03c422a402b808629fc22a82ab01e1007e13a8921038e00b40c48783015e007c1da86eb1611007e7bb82791ef1004e00680011242077400e80dd0cea070c35a86a102660bec00982fc8003001c006801d005214e40008a7f05e20acc24f8454800300740008007001a007c01481230a1e1444017802b0a0e010c65e8249021100be17e89b301a100ae09180290386373c20e813705860acc11a827f2031007e00e800d003e00ac091850f0a2200bc0e1803105f60bf41a48010806300bc00f800d0056048c28385110a1e007406880a5136500be00f800d0056048c28385110a1e007407a803109323a9c068863901dd00ae00f801d001a001c07a892104ea071c015822904da00c401786a100660b8407680eb02ce1dac28885071a0e18e41d6808c80670b5401980d5137603b41788af1128a2c22018c2fb05fa38fc008402b803a00ac8f382fc805709d40068921003e0074003803104da00bc350802b01da0b8416a9803192a03ca017c275005d00c613a800d1242007c00e80070b5e00ac017c6b5288619d4029402b8d4203cc350863d04ea070c64a808d30064e7c1d6802b05c1007e00e800d00ca00a40178c9500ae3f7417e801e805f003401480650cea1ad4350801d0452007c17d82fd1c7e01fa00fc00d003a01e41c9401d843203d40da80070212073a00bc0f5035900360038017001a0074bb8941d2862007c07a812d03aa09b401781cf2abe))) (q (ReplayFast.packedGroup 5 0x124c00f8122801f181c6288724801b04e4095810d0916000c0048007048a009c2228415000200f43668607039a09b40f6878f155a0444006942505061e341ff800f1606314444688f7129e15d4b08400f8cf600542c8833101fd003609c812b021a122c0018009000e0734136800d04222c0a006c001007a1b3430380030012314444688f7129e175423d985b15c5002e0e6826d00060024000803d09c604f420a86cd0c0e140ca9788950ab615744078b03034a006c081821a800f04e400181e1000200f40048ac10da22a5c00386070a06224447f9864801300040058009007a00340df806304820cdc64d8409127a2b32006c001007a003c000803d1d220414000803d1d1223dc901800d1c8e02ac136400d800200f4151810505e210ac0148aaa8017000401e86cd1d12240c3ef800b17a60604b61400b800200f400684091d1223dc48191f70fbe002c54a842707560d1c225400b83da002a007c3391519003619b800d00020d6c01e400d801a003c1788ab8801f0004164803c801b111c006400baec62a8a000c02d0016000400797630dd624443ef801130920bc453a8a8d03ea60da008c00b001e5d8c48887df30920bc40ba813f0041002e0188001801e111c006800b0022003c0008e3f159a0bbc0098a8b0106341c57e40118002004c545800f15de005c17782e9159a004456f4017800a003c000889300d621ac136920325f206dc57e813f0ed24ec2005c001001e002c6988471002e00440b180350762090a00bc887028a2af2005cd31002600640054013818606ca005c005001e111c2058a7700161b3c0124001801e00bc0008013002e00cc00e8023150a29ec32d97628047003c223804100460304bc58ac70206035c2fb8abe803b00cc007801d0092221cbb186eb08e249144848ac7151e0e84403802a8067003c00c801d0092003cbb1890911f200cc54e8d4b152500cebb18909100e1bac20380cb12d20e84559802b8c060684081934702e900765428a73023629ea00cc1d10022557c90040178026003c000801d002e074401540178002004c00b8a73003205d200bc00f080e003c3758175248a25a409f83a1002e29d200ec00f08e229dc491920102ea06fcbb180df01b22a3c24189088027003c0008447002610244b4801c802700cc8f38012806b1c049228403159d00ce000817b02e9004e002800b001e00040ac801280032c840078447001a000407e8acc800300bc590800100632a8c007895d01022ae2000c1d11516003c4d48aef2566000455c402f800a002c0178b21050e09b2017c26d0dd60aac028800f2ec624343ed853309ce174c0178909088e) (q (ReplayFast.packedGroup 2 0x2a5c20f81af016a095c446889123ee23fc53795f6800f00240028001007a34c41518a96800b00240018b09027207840018009000a2b4c0e6826d03da000401e80452b4900160028001007a000c00486cd152e001c0e6826d0272009c095810d0916002c05a800d03621074571800f1606057c10b801b0aa6) (ReplayFast.packedGroup 1 0x600240038ae3000a1bac000803d0d9a18141b6400780120014000803d000e2c0c2ff86cd0546)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok39305 : (runProg 6 (evenMask 217) (s39305,get4 s39305 0) p39305).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H4_R1_H2_R1_H1_R1_H3_R1_H1_R1_H2_R1_H1_R1.H2 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z218 := (m.lowC 4 0 [5, 6, 12, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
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
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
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
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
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
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z942 := (m.upC 18 0 [19, 22, 2] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z955 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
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
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1056 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1088 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1106 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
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
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1171 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1174 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1179 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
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
  have Z1201 := (m.sepC 23 (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1311 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1318 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1332 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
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
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1377 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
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
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1436 := (m.lowC 27 0 [26, 25, 31, 11, 59] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1439 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1443 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1449 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1455 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1458 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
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
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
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
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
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
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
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
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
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
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2090 := (m.upC 40 0 [41, 44, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2139 := (m.upC 41 0 [40, 43, 57] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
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
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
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
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2397 := (m.upC 46 0 [44, 38, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2498 := (m.upC 48 0 [50, 16] (by decide))
  have Z2500 := (m.upC 48 0 [52, 32] (by decide))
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
  have Z2586 := (m.upC 50 0 [48, 54, 58] (by decide))
  have Z2587 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2589 := (m.upC 50 0 [48, 58, 34] (by decide))
  have Z2590 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2591 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2612 := (m.upC 50 1 [48, 54, 58] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2789 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2792 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2794 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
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
  have Z2863 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2901 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2907 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3017 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3030 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3034 := (m.upC 58 1 [59, 50, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3079 := (m.upC 59 1 [58, 57, 63] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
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
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3366 := (m.bitC 4 3 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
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
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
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
  have Z3635 := (m.bitC 33 2 (by decide))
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
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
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
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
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
  have Z3977 := (m.poolC true [7, 13] [16] 0 0 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3979 := (m.poolC true [7, 13] [32] 0 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3989 := (m.poolC true [7, 21] [16] 0 0 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4004 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4005 := (m.poolC true [7, 31] [16] 0 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4009 := (m.poolC true [7, 35] [16] 0 0 (by decide))
  have Z4011 := (m.poolC true [7, 35] [32] 0 0 (by decide))
  have Z4013 := (m.poolC true [7, 37] [16] 0 0 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4015 := (m.poolC true [7, 37] [32] 0 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4023 := (m.poolC true [7, 41] [32] 0 0 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4025 := (m.poolC true [7, 42] [16] 0 0 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4027 := (m.poolC true [7, 42] [32] 0 0 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4029 := (m.poolC true [7, 47] [16] 0 0 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4031 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4045 := (m.poolC true [7, 62] [16] 0 0 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4047 := (m.poolC true [7, 62] [32] 0 0 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4051 := (m.poolC true [11, 13] [32] 0 0 (by decide))
  have Z4058 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4061 := (m.poolC true [11, 21] [16] 0 0 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4063 := (m.poolC true [11, 21] [32] 0 0 (by decide))
  have Z4066 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4079 := (m.poolC true [11, 31] [32] 0 0 (by decide))
  have Z4082 := (m.poolC true [11, 35] [16] 1 0 (by decide))
  have Z4083 := (m.poolC true [11, 35] [32] 0 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4087 := (m.poolC true [11, 37] [32] 0 0 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4099 := (m.poolC true [11, 42] [32] 0 0 (by decide))
  have Z4118 := (m.poolC true [11, 62] [16] 1 0 (by decide))
  have Z4119 := (m.poolC true [11, 62] [32] 0 0 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4151 := (m.poolC true [13, 35] [32] 0 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4165 := (m.poolC true [13, 42] [16] 0 0 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4263 := (m.poolC true [19, 25] [32] 0 0 (by decide))
  have Z4264 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4265 := (m.poolC true [19, 26] [16] 0 0 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4275 := (m.poolC true [19, 35] [32] 0 0 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4277 := (m.poolC true [19, 37] [16] 0 0 (by decide))
  have Z4280 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4285 := (m.poolC true [19, 41] [16] 0 0 (by decide))
  have Z4286 := (m.poolC true [19, 41] [16] 1 0 (by decide))
  have Z4288 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4342 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4345 := (m.poolC true [21, 42] [16] 0 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4382 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4431 := (m.poolC true [25, 35] [32] 0 0 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4447 := (m.poolC true [25, 42] [32] 0 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4467 := (m.poolC true [25, 62] [32] 0 0 (by decide))
  have Z4475 := (m.poolC true [26, 35] [32] 0 0 (by decide))
  have Z4479 := (m.poolC true [26, 37] [32] 0 0 (by decide))
  have Z4486 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4488 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4490 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4492 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4511 := (m.poolC true [26, 62] [32] 0 0 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4513 := (m.poolC true [31, 35] [16] 0 0 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4561 := (m.poolC true [35, 41] [16] 0 0 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4585 := (m.poolC true [35, 62] [16] 0 0 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4649 := (m.poolC true [41, 42] [16] 0 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4670 := (m.poolC true [41, 62] [16] 1 0 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4672 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4690 := (m.poolC true [42, 62] [16] 1 0 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4692 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 62] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 10] [12] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 15] [12] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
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
  have Z5998 := (m.poolC false [3, 39] [12] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [60] 0 1 (by decide))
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
  have Z6032 := (m.poolC false [5, 6] [60] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 10] [12] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 15] [12] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 57] [12] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 58] [12] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 63] [12] 1 0 (by decide))
  have Z6102 := (m.poolC false [6, 9] [12] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 10] [60] 0 1 (by decide))
  have Z6110 := (m.poolC false [6, 15] [12] 1 0 (by decide))
  have Z6112 := (m.poolC false [6, 15] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6116 := (m.poolC false [6, 17] [60] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 23] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [6, 27] [12] 1 0 (by decide))
  have Z6128 := (m.poolC false [6, 27] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 39] [60] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6152 := (m.poolC false [6, 53] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 57] [12] 1 0 (by decide))
  have Z6162 := (m.poolC false [6, 58] [12] 1 0 (by decide))
  have Z6164 := (m.poolC false [6, 58] [60] 0 1 (by decide))
  have Z6166 := (m.poolC false [6, 63] [12] 1 0 (by decide))
  have Z6170 := (m.poolC false [9, 10] [12] 1 0 (by decide))
  have Z6172 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6174 := (m.poolC false [9, 15] [12] 1 0 (by decide))
  have Z6176 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6180 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6190 := (m.poolC false [9, 27] [12] 1 0 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [9, 39] [12] 1 0 (by decide))
  have Z6204 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6220 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6222 := (m.poolC false [9, 57] [12] 1 0 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [9, 58] [12] 1 0 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6234 := (m.poolC false [10, 15] [12] 1 0 (by decide))
  have Z6236 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6240 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6248 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6250 := (m.poolC false [10, 27] [12] 1 0 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6254 := (m.poolC false [10, 33] [12] 1 0 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [10, 53] [60] 0 1 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6282 := (m.poolC false [10, 57] [12] 1 0 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6286 := (m.poolC false [10, 58] [12] 1 0 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [12] 1 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6298 := (m.poolC false [15, 18] [12] 1 0 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6302 := (m.poolC false [15, 23] [12] 1 0 (by decide))
  have Z6304 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6306 := (m.poolC false [15, 27] [12] 1 0 (by decide))
  have Z6308 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6310 := (m.poolC false [15, 33] [12] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6314 := (m.poolC false [15, 34] [12] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 39] [12] 1 0 (by decide))
  have Z6320 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6326 := (m.poolC false [15, 51] [12] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6330 := (m.poolC false [15, 53] [12] 1 0 (by decide))
  have Z6332 := (m.poolC false [15, 53] [60] 0 1 (by decide))
  have Z6334 := (m.poolC false [15, 54] [12] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6338 := (m.poolC false [15, 57] [12] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 57] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 58] [12] 1 0 (by decide))
  have Z6344 := (m.poolC false [15, 58] [60] 0 1 (by decide))
  have Z6346 := (m.poolC false [15, 63] [12] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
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
  have Z6406 := (m.poolC false [18, 27] [12] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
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
  have Z6462 := (m.poolC false [23, 39] [12] 1 0 (by decide))
  have Z6464 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6470 := (m.poolC false [23, 51] [12] 1 0 (by decide))
  have Z6472 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6474 := (m.poolC false [23, 53] [12] 1 0 (by decide))
  have Z6476 := (m.poolC false [23, 53] [60] 0 1 (by decide))
  have Z6478 := (m.poolC false [23, 54] [12] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [23, 57] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 58] [12] 1 0 (by decide))
  have Z6488 := (m.poolC false [23, 58] [60] 0 1 (by decide))
  have Z6490 := (m.poolC false [23, 63] [12] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [27, 34] [12] 1 0 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [27, 39] [12] 1 0 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6522 := (m.poolC false [27, 57] [12] 1 0 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [27, 58] [12] 1 0 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6530 := (m.poolC false [27, 63] [12] 1 0 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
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
  have Z6570 := (m.poolC false [34, 39] [12] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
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
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [39, 53] [12] 1 0 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [39, 54] [12] 1 0 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6626 := (m.poolC false [39, 63] [12] 1 0 (by decide))
  have Z6628 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [51, 58] [12] 1 0 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [53, 54] [12] 1 0 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [54, 57] [12] 1 0 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [54, 58] [12] 1 0 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [54, 63] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [58, 63] [12] 1 0 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 58] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 58] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 54, 58] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 10, 53] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 58] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 58] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 18, 23] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 58] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 27, 58] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [10, 15, 57] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 15, 58] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [10, 23, 53] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 23, 58] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [10, 27, 53] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 39, 58] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [10, 51, 58] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 57] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 57] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 58] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 58] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 57] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 34, 57] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 39, 57] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 58] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 51, 58] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 53, 58] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 54, 57] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 54, 58] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 57, 58] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 58, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 58] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 34, 57] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 54, 58] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 58] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 58] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 58, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [27, 54, 58] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 54, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [53, 54, 57] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [54, 57, 63] [] 0 0 (by decide))
  intro h8 h15 h16 h39 h44 h56 h62 h64 h72 h79 h80 h84 h99 h103 h108 h120 h124 h126
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u39 := posOk (f:=f) (i:=39) ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mpr h39)
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u99 := negOk (f:=f) (i:=99) (fun eq => h99 ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u29 := Z1466
  have u93 := Z1467
  have u45 := Z2295
  have u109 := Z2296
  have u47 := (R u45 (R u39 (R u15 Z2397 15) 39) 45)
  have u49 := Z2488
  have u113 := Z2489
  have u60 := (R u124 Z3052 124)
  have u61 := (R u62 (R u45 (R u29 Z3115 29) 45) 62)
  have u13 := (R u45 (R u29 (R u15 Z634 15) 29) 45)
  have good : Claims4 f s39305 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3427,(R (R Z7200 u16 16) u80 80),(R u1 Z3 1)⟩,⟨Z962,Z4352,Z962,Z962⟩,⟨Z1500,Z5432,Z1500,Z1500⟩,⟨(R u62 (R u45 Z2335 45) 62),(R (R Z6344 u16 16) u80 80),(R u62 (R u45 Z2335 45) 62),(R u62 (R u45 Z2335 45) 62)⟩⟩,⟨⟨Z161,Z3641,(R (R Z7415 u16 16) u80 80),Z161⟩,⟨Z1135,(R (R Z4741 u8 8) u72 72),Z1135,Z1135⟩,⟨Z1730,Z5687,Z1730,Z1730⟩,⟨(R u113 Z2557 113),(R Z6490 u64 64),(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨Z455,Z3878,Z7496,Z455⟩,⟨(R u29 Z1255 29),(R (R Z4850 u8 8) u72 72),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z1947,(R (R Z6042 u16 16) u80 80),Z1947,Z1947⟩,⟨(R (R Z2838 u103 103) u120 120),Z6668,(R (R Z2838 u103 103) u120 120),(R (R Z2838 u103 103) u120 120)⟩⟩,⟨⟨(R u44 Z581 44),Z4086,(R (R Z7659 u64 64) u99 99),(R u44 Z581 44)⟩,⟨Z1393,Z5041,Z1393,Z1393⟩,⟨Z2171,Z6192,Z2171,Z2171⟩,⟨(R u124 Z3093 124),Z6836,(R u124 Z3093 124),(R u124 Z3093 124)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3491,(R Z7286 u64 64),(R u65 Z26 65)⟩,⟨Z997,Z4475,Z997,Z997⟩,⟨(R u93 Z1534 93),Z5488,(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨Z2469,Z6384,Z2469,Z2469⟩⟩,⟨⟨(R u1 Z195 1),Z3716,(R (R (R Z7433 u16 16) u64 64) u80 80),(R u1 Z195 1)⟩,⟨Z1158,(R (R Z4763 u8 8) u72 72),Z1158,Z1158⟩,⟨Z1762,Z5769,Z1762,Z1762⟩,⟨(R u113 Z2605 113),Z6528,(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨Z497,(R (R (R Z3988 u8 8) u72 72) u84 84),(R Z7535 u99 99),Z497⟩,⟨Z1322,(R (R Z4888 u8 8) u72 72),Z1322,Z1322⟩,⟨Z1975,Z6082,Z1975,Z1975⟩,⟨(R u49 Z2895 49),Z6758,(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨(R (R Z694 u13 13) u16 16),Z4148,Z7724,(R (R Z694 u13 13) u16 16)⟩,⟨Z1413,Z5150,Z1413,Z1413⟩,⟨Z2205,(R Z6232 u64 64),Z2205,Z2205⟩,⟨(R (R (R Z3232 u47 47) u61 61) u64 64),Z6869,(R (R (R Z3232 u47 47) u61 61) u64 64),(R (R (R Z3232 u47 47) u61 61) u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3531,Z7318,(R u1 Z43 1)⟩,⟨(R u29 Z1057 29),Z4528,(R u29 Z1057 29),(R u29 Z1057 29)⟩,⟨(R u93 Z1590 93),Z5542,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u113 Z2508 113),(R Z6416 u99 99),(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨Z290,Z3764,(R (R Z7451 u16 16) u80 80),Z290⟩,⟨Z1183,(R (R Z4802 u8 8) u72 72),Z1183,Z1183⟩,⟨Z1831,Z5974,Z1831,Z1831⟩,⟨(R u113 Z2719 113),Z6564,(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨(R u15 Z518 15),(R (R Z4014 u8 8) u72 72),(R Z7579 u99 99),(R u15 Z518 15)⟩,⟨Z1348,Z4952,Z1348,Z1348⟩,⟨(R u39 Z2035 39),Z6120,(R u39 Z2035 39),(R u39 Z2035 39)⟩,⟨(R u124 Z2976 124),Z6794,(R u124 Z2976 124),(R u124 Z2976 124)⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R Z4258 u84 84),(R Z7770 u99 99),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u124 Z1443 124),(R Z5340 u84 84),(R u124 Z1443 124),(R u124 Z1443 124)⟩,⟨(R u44 Z2253 44),Z6270,(R u44 Z2253 44),(R u44 Z2253 44)⟩,⟨Z3300,Z6977,Z3300,Z3300⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3591,(R (R Z7398 u16 16) u80 80),(R u1 Z91 1)⟩,⟨Z1108,Z4652,Z1108,Z1108⟩,⟨(R Z1653 u80 80),Z5610,(R Z1653 u80 80),(R Z1653 u80 80)⟩,⟨(R u49 Z2525 49),Z6452,(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨(R u39 (R u15 Z320 15) 39),Z3848,(R (R Z7477 u16 16) u80 80),(R u39 (R u15 Z320 15) 39)⟩,⟨Z1203,(R (R Z4826 u8 8) u72 72),Z1203,Z1203⟩,⟨(R Z1870 u108 108),Z6010,(R Z1870 u108 108),(R Z1870 u108 108)⟩,⟨(R (R Z2786 u120 120) u126 126),Z6606,(R (R Z2786 u120 120) u126 126),(R (R Z2786 u120 120) u126 126)⟩⟩,⟨⟨Z558,(R (R Z4047 u8 8) u72 72),(R Z7629 u64 64),Z558⟩,⟨Z1369,Z4991,Z1369,Z1369⟩,⟨Z2107,Z6156,Z2107,Z2107⟩,⟨(R u124 Z3031 124),Z6815,(R u124 Z3031 124),(R u124 Z3031 124)⟩⟩,⟨⟨Z929,(R Z4294 u84 84),Z929,Z929⟩,⟨(R u93 Z1484 93),(R Z5375 u84 84),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u109 Z2318 109),(R (R Z6308 u16 16) u80 80),(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨Z3341,Z7114,Z3341,Z3341⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3454,Z7216,(R u1 Z11 1)⟩,⟨(R Z983 u84 84),Z4378,(R Z983 u84 84),(R Z983 u84 84)⟩,⟨(R u62 (R u29 Z1504 29) 62),Z5437,(R u62 (R u29 Z1504 29) 62),(R u62 (R u29 Z1504 29) 62)⟩,⟨(R u62 (R u45 Z2339 45) 62),Z6352,(R u62 (R u45 Z2339 45) 62),(R u62 (R u45 Z2339 45) 62)⟩⟩,⟨⟨Z165,Z3649,(R (R Z7420 u16 16) u80 80),Z165⟩,⟨Z1139,(R (R Z4746 u8 8) u72 72),Z1139,Z1139⟩,⟨Z1736,Z5710,Z1736,Z1736⟩,⟨(R u49 Z2576 49),(R Z6498 u99 99),(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨Z472,Z3882,Z7506,Z472⟩,⟨(R u93 Z1292 93),(R (R Z4858 u8 8) u72 72),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z1954,Z6052,Z1954,Z1954⟩,⟨(R u56 Z2844 56),Z6680,(R u56 Z2844 56),(R u56 Z2844 56)⟩⟩,⟨⟨Z599,Z4099,(R Z7687 u64 64),Z599⟩,⟨Z1400,(R Z5079 u84 84),Z1400,Z1400⟩,⟨Z2182,(R Z6200 u99 99),Z2182,Z2182⟩,⟨(R u124 (R Z3102 u108 108) 124),Z6842,(R u124 (R Z3102 u108 108) 124),(R u124 (R Z3102 u108 108) 124)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3498,(R (R Z7297 u16 16) u80 80),(R u65 Z30 65)⟩,⟨Z1001,Z4490,Z1001,Z1001⟩,⟨(R u29 Z1555 29),Z5512,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R (R Z2484 u80 80) u108 108),Z6392,(R (R Z2484 u80 80) u108 108),(R (R Z2484 u80 80) u108 108)⟩⟩,⟨⟨(R Z218 u13 13),Z3730,(R (R Z7438 u16 16) u80 80),(R Z218 u13 13)⟩,⟨Z1165,(R (R (R Z4786 u8 8) u72 72) u84 84),Z1165,Z1165⟩,⟨Z1818,Z5782,Z1818,Z1818⟩,⟨(R Z2626 u99 99),(R Z6536 u99 99),(R Z2626 u99 99),(R Z2626 u99 99)⟩⟩,⟨⟨Z501,(R (R Z3994 u8 8) u72 72),Z7553,Z501⟩,⟨Z1329,(R Z4905 u84 84),Z1329,Z1329⟩,⟨(R u39 Z1984 39),Z6090,(R u39 Z1984 39),(R u39 Z1984 39)⟩,⟨(R u113 Z2927 113),(R (R Z6779 u16 16) u80 80),(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨(R Z718 u80 80),Z4156,(R Z7731 u64 64),(R Z718 u80 80)⟩,⟨Z1418,(R Z5316 u84 84),Z1418,Z1418⟩,⟨(R (R Z2236 u99 99) u108 108),Z6240,(R (R Z2236 u99 99) u108 108),(R (R Z2236 u99 99) u108 108)⟩,⟨Z3242,(R Z6882 u64 64),Z3242,Z3242⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3542,Z7332,(R u65 Z63 65)⟩,⟨(R u93 Z1077 93),Z4556,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨(R Z1627 u16 16),Z5566,(R Z1627 u16 16),(R Z1627 u16 16)⟩,⟨(R u113 Z2512 113),Z6428,(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨(R Z294 u72 72),Z3773,(R (R (R Z7457 u16 16) u80 80) u99 99),(R Z294 u72 72)⟩,⟨Z1191,(R (R Z4807 u8 8) u72 72),Z1191,Z1191⟩,⟨(R u44 Z1835 44),Z5982,(R u44 Z1835 44),(R u44 Z1835 44)⟩,⟨(R u62 (R u56 Z2736 56) 62),(R Z6572 u99 99),(R u62 (R u56 Z2736 56) 62),(R u62 (R u56 Z2736 56) 62)⟩⟩,⟨⟨(R u15 Z525 15),(R (R Z4023 u8 8) u72 72),Z7584,(R u15 Z525 15)⟩,⟨Z1353,Z4957,Z1353,Z1353⟩,⟨(R u56 Z2042 56),Z6128,(R u56 Z2042 56),(R u56 Z2042 56)⟩,⟨Z2992,Z6800,Z2992,Z2992⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R Z4264 u84 84),(R Z7784 u99 99),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1451,(R Z5345 u84 84),Z1451,Z1451⟩,⟨(R (R u44 Z2263 44) u60 60),Z6280,(R (R u44 Z2263 44) u60 60),(R (R u44 Z2263 44) u60 60)⟩,⟨Z3318,Z7057,Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3613,(R (R (R Z7402 u16 16) u80 80) u99 99),(R u1 Z101 1)⟩,⟨Z1117,Z4672,Z1117,Z1117⟩,⟨(R Z1657 u80 80),Z5624,(R Z1657 u80 80),(R Z1657 u80 80)⟩,⟨(R u49 Z2529 49),(R Z6460 u99 99),(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨(R (R (R Z350 u72 72) u79 79) u103 103),Z3854,(R (R (R Z7482 u16 16) u64 64) u80 80),(R (R (R Z350 u72 72) u79 79) u103 103)⟩,⟨(R u56 Z1210 56),(R (R Z4831 u8 8) u72 72),(R u56 Z1210 56),(R u56 Z1210 56)⟩,⟨(R u109 Z1905 109),Z6018,(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨(R u56 Z2794 56),Z6614,(R u56 Z2794 56),(R u56 Z2794 56)⟩⟩,⟨⟨Z562,(R Z4058 u84 84),Z7635,Z562⟩,⟨Z1377,Z4996,Z1377,Z1377⟩,⟨(R u109 Z2121 109),(R Z6166 u64 64),(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨(R u124 Z3035 124),(R Z6820 u99 99),(R u124 Z3035 124),(R u124 Z3035 124)⟩⟩,⟨⟨(R Z933 u84 84),Z4314,(R Z933 u84 84),(R Z933 u84 84)⟩,⟨(R u93 Z1488 93),(R Z5384 u84 84),(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u109 Z2322 109),(R (R (R Z6316 u16 16) u80 80) u99 99),(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3357,Z7148,Z3357,Z3357⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3460,(R Z7239 u99 99),(R u1 Z18 1)⟩,⟨Z988,Z4422,Z988,Z988⟩,⟨(R u29 Z1508 29),Z5458,(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u109 Z2360 109),Z6360,(R u109 Z2360 109),(R u109 Z2360 109)⟩⟩,⟨⟨Z182,Z3675,(R (R Z7424 u16 16) u80 80),Z182⟩,⟨Z1144,(R (R Z4754 u8 8) u72 72),Z1144,Z1144⟩,⟨Z1751,Z5718,Z1751,Z1751⟩,⟨(R u49 Z2586 49),Z6510,(R u49 Z2586 49),(R u49 Z2586 49)⟩⟩,⟨⟨Z483,Z3886,(R Z7513 u99 99),Z483⟩,⟨Z1307,(R (R Z4863 u8 8) u72 72),Z1307,Z1307⟩,⟨Z1963,Z6060,Z1963,Z1963⟩,⟨(R u56 Z2852 56),Z6696,(R u56 Z2852 56),(R u56 Z2852 56)⟩⟩,⟨⟨(R (R Z614 u80 80) u108 108),(R Z4126 u84 84),(R Z7702 u99 99),(R (R Z614 u80 80) u108 108)⟩,⟨Z1404,Z5091,Z1404,Z1404⟩,⟨(R Z2186 u108 108),Z6212,(R Z2186 u108 108),(R Z2186 u108 108)⟩,⟨(R u109 (R u93 Z3150 93) 109),(R Z6848 u99 99),(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩⟩,⟨⟨⟨Z35,Z3505,(R (R Z7303 u16 16) u80 80),Z35⟩,⟨Z1005,Z4510,Z1005,Z1005⟩,⟨(R u29 (R u15 Z1565 15) 29),Z5523,(R u29 (R u15 Z1565 15) 29),(R u29 (R u15 Z1565 15) 29)⟩,⟨(R u49 Z2490 49),(R Z6400 u64 64),(R u49 Z2490 49),(R u49 Z2490 49)⟩⟩,⟨⟨(R u65 Z233 65),Z3738,(R (R Z7442 u16 16) u80 80),(R u65 Z233 65)⟩,⟨Z1172,(R (R (R Z4790 u8 8) u72 72) u84 84),Z1172,Z1172⟩,⟨Z1822,Z5958,Z1822,Z1822⟩,⟨(R u124 Z2662 124),Z6548,(R u124 Z2662 124),(R u124 Z2662 124)⟩⟩,⟨⟨Z505,(R (R Z4004 u8 8) u72 72),(R Z7565 u64 64),Z505⟩,⟨Z1336,(R Z4937 u84 84),Z1336,Z1336⟩,⟨(R u39 Z1996 39),Z6102,(R u39 Z1996 39),(R u39 Z1996 39)⟩,⟨(R u113 Z2939 113),(R (R (R Z6784 u16 16) u80 80) u99 99),(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨Z722,Z4166,(R Z7737 u99 99),Z722⟩,⟨Z1425,(R Z5321 u84 84),Z1425,Z1425⟩,⟨(R (R Z2240 u99 99) u108 108),Z6248,(R (R Z2240 u99 99) u108 108),(R (R Z2240 u99 99) u108 108)⟩,⟨Z3257,(R (R Z6932 u16 16) u80 80),Z3257,Z3257⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3568,(R Z7344 u99 99),(R u65 Z67 65)⟩,⟨Z1091,Z4585,Z1091,Z1091⟩,⟨(R (R Z1631 u16 16) u64 64),Z5591,(R (R Z1631 u16 16) u64 64),(R (R Z1631 u16 16) u64 64)⟩,⟨(R u113 Z2516 113),Z6436,(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨Z298,Z3799,(R (R Z7462 u16 16) u80 80),Z298⟩,⟨Z1195,(R (R Z4814 u8 8) u72 72),Z1195,Z1195⟩,⟨Z1856,Z5990,Z1856,Z1856⟩,⟨(R u56 Z2750 56),(R Z6584 u99 99),(R u56 Z2750 56),(R u56 Z2750 56)⟩⟩,⟨⟨(R u15 Z531 15),(R (R Z4027 u8 8) u72 72),(R Z7596 u64 64),(R u15 Z531 15)⟩,⟨Z1357,Z4967,Z1357,Z1357⟩,⟨(R (R Z2078 u72 72) u103 103),(R Z6136 u99 99),(R (R Z2078 u72 72) u103 103),(R (R Z2078 u72 72) u103 103)⟩,⟨Z3017,(R Z6805 u64 64),Z3017,Z3017⟩⟩,⟨⟨Z897,(R Z4275 u84 84),(R (R Z7795 u64 64) u99 99),Z897⟩,⟨(R Z1460 u84 84),(R Z5353 u84 84),(R Z1460 u84 84),(R Z1460 u84 84)⟩,⟨(R (R u44 Z2268 44) u60 60),Z6288,(R (R u44 Z2268 44) u60 60),(R (R u44 Z2268 44) u60 60)⟩,⟨Z3324,(R (R Z7071 u16 16) u80 80),Z3324,Z3324⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3618,(R (R Z7407 u16 16) u80 80),(R u65 Z115 65)⟩,⟨Z1122,Z4706,Z1122,Z1122⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5653,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2549 113),Z6472,(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨(R u1 Z421 1),Z3861,(R (R Z7486 u16 16) u80 80),(R u1 Z421 1)⟩,⟨(R u56 Z1219 56),(R (R Z4838 u8 8) u72 72),(R u56 Z1219 56),(R u56 Z1219 56)⟩,⟨Z1924,(R Z6026 u64 64),Z1924,Z1924⟩,⟨(R u39 Z2801 39),(R Z6626 u64 64),(R u39 Z2801 39),(R u39 Z2801 39)⟩⟩,⟨⟨Z567,Z4066,Z7641,Z567⟩,⟨Z1383,Z5007,Z1383,Z1383⟩,⟨(R u44 Z2138 44),(R (R Z6176 u16 16) u80 80),(R u44 Z2138 44),(R u44 Z2138 44)⟩,⟨(R u124 Z3079 124),Z6827,(R u124 Z3079 124),(R u124 Z3079 124)⟩⟩,⟨⟨Z942,Z4322,Z942,Z942⟩,⟨(R u93 Z1492 93),(R Z5402 u84 84),(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u109 Z2326 109),(R (R Z6328 u16 16) u80 80),(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3373,(R (R Z7189 u16 16) u80 80),Z3373,Z3373⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3465,(R Z7259 u99 99),(R u65 Z22 65)⟩,⟨Z993,Z4450,Z993,Z993⟩,⟨(R u93 Z1528 93),Z5467,(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u109 Z2411 109),(R Z6368 u99 99),(R u109 Z2411 109),(R u109 Z2411 109)⟩⟩,⟨⟨(R Z191 u84 84),Z3684,(R (R Z7429 u16 16) u80 80),(R Z191 u84 84)⟩,⟨Z1148,(R (R Z4758 u8 8) u72 72),Z1148,Z1148⟩,⟨Z1756,Z5737,Z1756,Z1756⟩,⟨(R u49 Z2590 49),Z6520,(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨Z491,(R (R Z3978 u8 8) u72 72),Z7519,Z491⟩,⟨Z1316,(R (R Z4871 u8 8) u72 72),Z1316,Z1316⟩,⟨Z1971,Z6070,Z1971,Z1971⟩,⟨(R u56 Z2863 56),(R Z6710 u64 64),(R u56 Z2863 56),(R u56 Z2863 56)⟩⟩,⟨⟨(R u109 (R u93 Z654 93) 109),Z4140,(R Z7711 u64 64),(R u109 (R u93 Z654 93) 109)⟩,⟨Z1409,Z5105,Z1409,Z1409⟩,⟨(R u44 Z2191 44),Z6222,(R u44 Z2191 44),(R u44 Z2191 44)⟩,⟨(R (R u62 (R Z3181 u61 61) 62) u64 64),(R (R Z6855 u64 64) u99 99),(R (R u62 (R Z3181 u61 61) 62) u64 64),(R (R u62 (R Z3181 u61 61) 62) u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3521,Z7307,(R u1 Z39 1)⟩,⟨Z1009,Z4515,Z1009,Z1009⟩,⟨(R u29 (R u15 Z1569 15) 29),Z5532,(R u29 (R u15 Z1569 15) 29),(R u29 (R u15 Z1569 15) 29)⟩,⟨(R u49 Z2500 49),Z6408,(R u49 Z2500 49),(R u49 Z2500 49)⟩⟩,⟨⟨(R Z270 u8 8),Z3758,(R (R Z7447 u16 16) u80 80),(R Z270 u8 8)⟩,⟨Z1179,(R (R (R Z4798 u8 8) u72 72) u84 84),Z1179,Z1179⟩,⟨(R u44 Z1827 44),Z5966,(R u44 Z1827 44),(R u44 Z1827 44)⟩,⟨(R u49 Z2682 49),Z6556,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z509,(R (R Z4008 u8 8) u72 72),Z7572,Z509⟩,⟨Z1344,(R Z4943 u84 84),Z1344,Z1344⟩,⟨Z2030,(R (R Z6112 u16 16) u80 80),Z2030,Z2030⟩,⟨(R u62 Z2964 62),(R (R Z6789 u16 16) u80 80),(R u62 Z2964 62),(R u62 Z2964 62)⟩⟩,⟨⟨(R (R (R u15 (R Z748 u13 13) 15) u16 16) u47 47),Z4186,(R Z7747 u64 64),(R (R (R u15 (R Z748 u13 13) 15) u16 16) u47 47)⟩,⟨(R Z1437 u60 60),(R Z5331 u84 84),(R Z1437 u60 60),(R Z1437 u60 60)⟩,⟨(R u44 Z2246 44),Z6256,(R u44 Z2246 44),(R u44 Z2246 44)⟩,⟨Z3261,(R (R Z6940 u16 16) u80 80),Z3261,Z3261⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3582,(R Z7362 u99 99),(R u65 Z71 65)⟩,⟨Z1101,Z4596,Z1101,Z1101⟩,⟨Z1643,Z5598,Z1643,Z1643⟩,⟨(R u113 Z2521 113),Z6444,(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨(R u39 (R u15 Z315 15) 39),Z3829,(R (R Z7466 u16 16) u80 80),(R u39 (R u15 Z315 15) 39)⟩,⟨Z1199,(R (R Z4819 u8 8) u72 72),Z1199,Z1199⟩,⟨(R (R Z1865 u99 99) u108 108),Z5998,(R (R Z1865 u99 99) u108 108),(R (R Z1865 u99 99) u108 108)⟩,⟨(R (R Z2781 u120 120) u126 126),(R Z6592 u99 99),(R (R Z2781 u120 120) u126 126),(R (R Z2781 u120 120) u126 126)⟩⟩,⟨⟨Z546,(R (R Z4031 u8 8) u72 72),Z7618,Z546⟩,⟨Z1362,Z4978,Z1362,Z1362⟩,⟨(R (R Z2082 u72 72) u120 120),Z6148,(R (R Z2082 u72 72) u120 120),(R (R Z2082 u72 72) u120 120)⟩,⟨(R u124 Z3026 124),(R Z6809 u99 99),(R u124 Z3026 124),(R u124 Z3026 124)⟩⟩,⟨⟨Z907,(R Z4285 u84 84),(R Z7850 u64 64),Z907⟩,⟨(R u29 Z1473 29),(R Z5363 u84 84),(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u109 Z2314 109),(R (R Z6300 u16 16) u80 80),(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3328,(R (R Z7080 u16 16) u80 80),Z3328,Z3328⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3633,(R (R Z7411 u16 16) u80 80),(R u65 Z126 65)⟩,⟨Z1128,(R (R Z4737 u8 8) u72 72),Z1128,Z1128⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5665,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2553 113),Z6480,(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨(R u65 Z441 65),Z3874,Z7490,(R u65 Z441 65)⟩,⟨(R (R Z1251 u72 72) u120 120),(R (R Z4843 u8 8) u72 72),(R (R Z1251 u72 72) u120 120),(R (R Z1251 u72 72) u120 120)⟩,⟨Z1940,Z6034,Z1940,Z1940⟩,⟨(R (R Z2834 u103 103) u120 120),Z6658,(R (R Z2834 u103 103) u120 120),(R (R Z2834 u103 103) u120 120)⟩⟩,⟨⟨(R u44 Z574 44),Z4079,(R Z7651 u64 64),(R u44 Z574 44)⟩,⟨Z1388,Z5023,Z1388,Z1388⟩,⟨(R u44 Z2152 44),Z6184,(R u44 Z2152 44),(R u44 Z2152 44)⟩,⟨(R u124 Z3085 124),Z6831,(R u124 Z3085 124),(R u124 Z3085 124)⟩⟩,⟨⟨Z957,Z4336,Z957,Z957⟩,⟨(R u93 Z1496 93),Z5420,(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u45 Z2331 45),(R (R Z6336 u16 16) u80 80),(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z3412,(R (R (R Z7193 u16 16) u80 80) u99 99),Z3412,Z3412⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3430,(R (R (R Z7201 u16 16) u64 64) u80 80),(R u1 Z5 1)⟩,⟨Z979,Z4366,Z979,Z979⟩,⟨(R u29 Z1501 29),Z5433,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u45 Z2336 45),(R (R (R Z6346 u16 16) u64 64) u80 80),(R u45 Z2336 45),(R u45 Z2336 45)⟩⟩,⟨⟨(R Z162 u8 8),Z3642,(R (R Z7417 u16 16) u80 80),(R Z162 u8 8)⟩,⟨Z1136,(R (R Z4742 u8 8) u72 72),Z1136,Z1136⟩,⟨Z1733,Z5692,Z1733,Z1733⟩,⟨(R u113 Z2558 113),(R Z6492 u64 64),(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨Z459,Z3879,Z7498,Z459⟩,⟨(R u93 Z1281 93),(R (R Z4852 u8 8) u72 72),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z1948,Z6046,Z1948,Z1948⟩,⟨(R Z2839 u103 103),(R Z6672 u64 64),(R Z2839 u103 103),(R Z2839 u103 103)⟩⟩,⟨⟨(R u44 Z585 44),Z4087,Z7661,(R u44 Z585 44)⟩,⟨Z1394,(R Z5074 u84 84),Z1394,Z1394⟩,⟨Z2172,Z6194,Z2172,Z2172⟩,⟨(R u124 Z3096 124),(R Z6838 u64 64),(R u124 Z3096 124),(R u124 Z3096 124)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3493,(R (R Z7293 u16 16) u80 80),(R u65 Z27 65)⟩,⟨Z998,Z4479,Z998,Z998⟩,⟨(R Z1552 u126 126),Z5493,(R Z1552 u126 126),(R Z1552 u126 126)⟩,⟨Z2475,Z6386,Z2475,Z2475⟩⟩,⟨⟨(R u1 Z200 1),Z3725,(R (R Z7434 u16 16) u80 80),(R u1 Z200 1)⟩,⟨Z1160,(R (R Z4767 u8 8) u72 72),Z1160,Z1160⟩,⟨Z1763,Z5773,Z1763,Z1763⟩,⟨(R u113 Z2612 113),(R Z6530 u64 64),(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨Z498,(R (R Z3989 u8 8) u72 72),(R Z7537 u99 99),Z498⟩,⟨Z1323,(R (R Z4889 u8 8) u72 72),Z1323,Z1323⟩,⟨Z1976,Z6084,Z1976,Z1976⟩,⟨(R u49 Z2901 49),(R (R Z6764 u16 16) u80 80),(R u49 Z2901 49),(R u49 Z2901 49)⟩⟩,⟨⟨(R (R Z695 u13 13) u16 16),Z4151,(R Z7726 u64 64),(R (R Z695 u13 13) u16 16)⟩,⟨Z1414,Z5156,Z1414,Z1414⟩,⟨Z2209,(R (R Z6234 u16 16) u80 80),Z2209,Z2209⟩,⟨(R (R (R Z3234 u47 47) u61 61) u64 64),(R Z6873 u64 64),(R (R (R Z3234 u47 47) u61 61) u64 64),(R (R (R Z3234 u47 47) u61 61) u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3536,Z7320,(R u1 Z44 1)⟩,⟨Z1065,Z4531,Z1065,Z1065⟩,⟨(R u93 Z1592 93),Z5544,(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u113 Z2509 113),Z6418,(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨Z291,Z3765,(R (R (R Z7452 u16 16) u64 64) u80 80),Z291⟩,⟨Z1184,(R (R Z4803 u8 8) u72 72),Z1184,Z1184⟩,⟨(R u44 Z1832 44),Z5976,(R u44 Z1832 44),(R u44 Z1832 44)⟩,⟨(R u113 Z2720 113),(R Z6566 u64 64),(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨(R u15 Z519 15),(R (R Z4015 u8 8) u72 72),Z7580,(R u15 Z519 15)⟩,⟨Z1349,Z4954,Z1349,Z1349⟩,⟨(R u56 (R u39 Z2036 39) 56),Z6122,(R u56 (R u39 Z2036 39) 56),(R u56 (R u39 Z2036 39) 56)⟩,⟨(R u124 Z2986 124),Z6795,(R u124 Z2986 124),(R u124 Z2986 124)⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R Z4260 u84 84),(R Z7774 u99 99),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1445,(R Z5341 u84 84),Z1445,Z1445⟩,⟨(R u44 Z2255 44),Z6272,(R u44 Z2255 44),(R u44 Z2255 44)⟩,⟨(R u124 Z3309 124),Z6987,(R u124 Z3309 124),(R u124 Z3309 124)⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3594,(R (R Z7399 u16 16) u80 80),(R u1 Z92 1)⟩,⟨Z1111,Z4656,Z1111,Z1111⟩,⟨Z1654,Z5611,Z1654,Z1654⟩,⟨(R u49 Z2526 49),Z6454,(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨(R (R Z347 u72 72) u79 79),Z3849,(R (R (R Z7478 u16 16) u64 64) u80 80),(R (R Z347 u72 72) u79 79)⟩,⟨(R u56 Z1205 56),(R (R Z4827 u8 8) u72 72),(R u56 Z1205 56),(R u56 Z1205 56)⟩,⟨(R u45 (R u39 Z1873 39) 45),Z6012,(R u45 (R u39 Z1873 39) 45),(R u45 (R u39 Z1873 39) 45)⟩,⟨Z2787,Z6608,Z2787,Z2787⟩⟩,⟨⟨(R Z559 u79 79),(R (R Z4048 u8 8) u72 72),(R Z7631 u64 64),(R Z559 u79 79)⟩,⟨Z1370,Z4992,Z1370,Z1370⟩,⟨(R u109 Z2110 109),Z6158,(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨(R u124 Z3032 124),(R Z6817 u64 64),(R u124 Z3032 124),(R u124 Z3032 124)⟩⟩,⟨⟨(R Z930 u84 84),(R Z4296 u84 84),(R Z930 u84 84),(R Z930 u84 84)⟩,⟨(R u93 Z1485 93),(R Z5376 u84 84),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u109 Z2319 109),(R (R Z6310 u16 16) u80 80),(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3351,(R Z7127 u64 64),Z3351,Z3351⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3455,(R Z7218 u99 99),(R u1 Z14 1)⟩,⟨(R Z984 u84 84),Z4382,(R Z984 u84 84),(R Z984 u84 84)⟩,⟨(R u29 Z1505 29),Z5442,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u109 Z2356 109),Z6354,(R u109 Z2356 109),(R u109 Z2356 109)⟩⟩,⟨⟨(R Z166 u8 8),Z3651,(R (R Z7421 u16 16) u80 80),(R Z166 u8 8)⟩,⟨Z1140,(R (R Z4750 u8 8) u72 72),Z1140,Z1140⟩,⟨Z1737,Z5711,Z1737,Z1737⟩,⟨(R u49 Z2577 49),(R Z6500 u99 99),(R u49 Z2577 49),(R u49 Z2577 49)⟩⟩,⟨⟨Z475,Z3883,Z7507,Z475⟩,⟨(R u93 Z1293 93),(R (R Z4859 u8 8) u72 72),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z1956,Z6054,Z1956,Z1956⟩,⟨(R u56 Z2846 56),Z6690,(R u56 Z2846 56),(R u56 Z2846 56)⟩⟩,⟨⟨Z605,Z4118,(R Z7688 u99 99),Z605⟩,⟨Z1401,(R Z5081 u84 84),Z1401,Z1401⟩,⟨(R Z2183 u108 108),Z6202,(R Z2183 u108 108),(R Z2183 u108 108)⟩,⟨(R u124 (R Z3103 u108 108) 124),Z6843,(R u124 (R Z3103 u108 108) 124),(R u124 (R Z3103 u108 108) 124)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3500,(R (R (R Z7298 u16 16) u80 80) u99 99),(R u65 Z31 65)⟩,⟨Z1002,Z4492,Z1002,Z1002⟩,⟨(R u29 (R u15 Z1556 15) 29),Z5514,(R u29 (R u15 Z1556 15) 29),(R u29 (R u15 Z1556 15) 29)⟩,⟨(R Z2485 u80 80),Z6394,(R Z2485 u80 80),(R Z2485 u80 80)⟩⟩,⟨⟨(R u65 Z221 65),Z3732,(R (R Z7439 u16 16) u80 80),(R u65 Z221 65)⟩,⟨Z1167,(R (R (R Z4787 u8 8) u72 72) u84 84),Z1167,Z1167⟩,⟨Z1819,Z5842,Z1819,Z1819⟩,⟨Z2628,Z6538,Z2628,Z2628⟩⟩,⟨⟨Z502,(R (R Z3996 u8 8) u72 72),Z7558,Z502⟩,⟨Z1330,Z4906,Z1330,Z1330⟩,⟨(R u39 Z1987 39),Z6092,(R u39 Z1987 39),(R u39 Z1987 39)⟩,⟨(R u113 Z2928 113),(R (R Z6780 u16 16) u80 80),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R Z719 u80 80),Z4162,(R Z7733 u99 99),(R Z719 u80 80)⟩,⟨Z1419,(R Z5317 u84 84),Z1419,Z1419⟩,⟨(R (R Z2237 u99 99) u108 108),Z6242,(R (R Z2237 u99 99) u108 108),(R (R Z2237 u99 99) u108 108)⟩,⟨Z3244,Z6907,Z3244,Z3244⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3543,(R Z7334 u99 99),(R u65 Z64 65)⟩,⟨(R u93 Z1082 93),Z4561,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨(R Z1628 u64 64),Z5576,(R Z1628 u64 64),(R Z1628 u64 64)⟩,⟨(R u113 Z2513 113),Z6430,(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨(R Z295 u72 72),Z3793,(R (R (R Z7458 u16 16) u80 80) u99 99),(R Z295 u72 72)⟩,⟨Z1192,(R (R Z4808 u8 8) u72 72),Z1192,Z1192⟩,⟨(R u44 Z1836 44),Z5984,(R u44 Z1836 44),(R u44 Z1836 44)⟩,⟨(R u62 Z2742 62),(R Z6578 u99 99),(R u62 Z2742 62),(R u62 Z2742 62)⟩⟩,⟨⟨Z528,(R (R Z4024 u8 8) u72 72),Z7585,Z528⟩,⟨Z1354,Z4959,Z1354,Z1354⟩,⟨(R u56 Z2044 56),Z6130,(R u56 Z2044 56),(R u56 Z2044 56)⟩,⟨(R Z2997 u126 126),Z6801,(R Z2997 u126 126),(R Z2997 u126 126)⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R Z4265 u84 84),(R Z7785 u99 99),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u124 Z1452 124),(R Z5346 u84 84),(R u124 Z1452 124),(R u124 Z1452 124)⟩,⟨(R u44 Z2264 44),Z6282,(R u44 Z2264 44),(R u44 Z2264 44)⟩,⟨Z3319,(R (R Z7068 u16 16) u80 80),Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3614,(R (R Z7403 u16 16) u80 80),(R u1 Z102 1)⟩,⟨Z1118,Z4690,Z1118,Z1118⟩,⟨(R Z1658 u80 80),Z5632,(R Z1658 u80 80),(R Z1658 u80 80)⟩,⟨(R u49 Z2530 49),Z6462,(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨(R (R (R Z351 u72 72) u79 79) u103 103),Z3855,(R (R Z7483 u16 16) u80 80),(R (R (R Z351 u72 72) u79 79) u103 103)⟩,⟨Z1212,(R (R Z4832 u8 8) u72 72),Z1212,Z1212⟩,⟨(R u109 Z1906 109),Z6020,(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨(R u56 (R u39 Z2795 39) 56),Z6616,(R u56 (R u39 Z2795 39) 56),(R u56 (R u39 Z2795 39) 56)⟩⟩,⟨⟨(R Z563 u79 79),Z4061,Z7637,(R Z563 u79 79)⟩,⟨Z1380,Z5003,Z1380,Z1380⟩,⟨(R u109 Z2122 109),Z6170,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨Z3038,Z6821,Z3038,Z3038⟩⟩,⟨⟨Z934,Z4316,Z934,Z934⟩,⟨(R u93 Z1489 93),(R Z5389 u84 84),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u109 Z2323 109),(R (R Z6318 u16 16) u80 80),(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3359,(R Z7169 u64 64),Z3359,Z3359⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3462,Z7243,(R u65 Z19 65)⟩,⟨Z990,Z4431,Z990,Z990⟩,⟨(R u62 (R u29 Z1509 29) 62),Z5463,(R u62 (R u29 Z1509 29) 62),(R u62 (R u29 Z1509 29) 62)⟩,⟨(R u109 Z2362 109),Z6362,(R u109 Z2362 109),(R u109 Z2362 109)⟩⟩,⟨⟨(R (R Z188 u72 72) u84 84),Z3677,(R (R (R Z7425 u16 16) u80 80) u99 99),(R (R Z188 u72 72) u84 84)⟩,⟨Z1145,(R (R Z4755 u8 8) u72 72),Z1145,Z1145⟩,⟨Z1752,Z5724,Z1752,Z1752⟩,⟨(R u49 Z2587 49),Z6512,(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨Z486,(R (R Z3974 u8 8) u72 72),Z7516,Z486⟩,⟨Z1309,(R (R Z4867 u8 8) u72 72),Z1309,Z1309⟩,⟨Z1966,Z6062,Z1966,Z1966⟩,⟨(R u56 Z2853 56),(R Z6700 u64 64),(R u56 Z2853 56),(R u56 Z2853 56)⟩⟩,⟨⟨(R Z615 u108 108),(R Z4128 u84 84),(R (R Z7704 u64 64) u99 99),(R Z615 u108 108)⟩,⟨Z1406,Z5092,Z1406,Z1406⟩,⟨Z2187,Z6216,Z2187,Z2187⟩,⟨(R u109 (R u93 Z3151 93) 109),(R Z6850 u99 99),(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3506,(R (R Z7304 u16 16) u80 80),(R u1 Z36 1)⟩,⟨Z1006,Z4511,Z1006,Z1006⟩,⟨(R u29 Z1566 29),Z5525,(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u49 Z2492 49),Z6402,(R u49 Z2492 49),(R u49 Z2492 49)⟩⟩,⟨⟨Z244,Z3739,(R (R (R Z7443 u16 16) u64 64) u80 80),Z244⟩,⟨Z1173,(R (R (R Z4792 u8 8) u72 72) u84 84),Z1173,Z1173⟩,⟨(R u44 Z1823 44),Z5960,(R u44 Z1823 44),(R u44 Z1823 44)⟩,⟨(R u124 Z2668 124),Z6550,(R u124 Z2668 124),(R u124 Z2668 124)⟩⟩,⟨⟨Z506,(R (R Z4005 u8 8) u72 72),Z7567,Z506⟩,⟨Z1337,(R Z4940 u84 84),Z1337,Z1337⟩,⟨(R (R u39 Z1998 39) u47 47),Z6106,(R (R u39 Z1998 39) u47 47),(R (R u39 Z1998 39) u47 47)⟩,⟨Z2942,(R (R Z6785 u16 16) u80 80),Z2942,Z2942⟩⟩,⟨⟨(R u15 Z741 15),Z4167,(R Z7738 u99 99),(R u15 Z741 15)⟩,⟨Z1427,(R Z5326 u84 84),Z1427,Z1427⟩,⟨(R Z2241 u99 99),Z6250,(R Z2241 u99 99),(R Z2241 u99 99)⟩,⟨Z3258,(R (R Z6934 u16 16) u80 80),Z3258,Z3258⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3572,Z7347,(R u65 Z68 65)⟩,⟨Z1095,Z4587,Z1095,Z1095⟩,⟨(R (R Z1632 u16 16) u64 64),Z5592,(R (R Z1632 u16 16) u64 64),(R (R Z1632 u16 16) u64 64)⟩,⟨(R u113 Z2517 113),Z6438,(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨(R Z299 u72 72),Z3823,(R (R Z7463 u16 16) u80 80),(R Z299 u72 72)⟩,⟨Z1196,(R (R Z4815 u8 8) u72 72),Z1196,Z1196⟩,⟨Z1857,Z5992,Z1857,Z1857⟩,⟨(R u62 Z2754 62),(R Z6586 u99 99),(R u62 Z2754 62),(R u62 Z2754 62)⟩⟩,⟨⟨Z536,(R (R Z4028 u8 8) u72 72),(R Z7599 u99 99),Z536⟩,⟨Z1358,Z4968,Z1358,Z1358⟩,⟨(R (R (R Z2079 u72 72) u103 103) u120 120),Z6138,(R (R (R Z2079 u72 72) u103 103) u120 120),(R (R (R Z2079 u72 72) u103 103) u120 120)⟩,⟨Z3018,Z6806,Z3018,Z3018⟩⟩,⟨⟨Z904,(R Z4276 u84 84),(R Z7816 u64 64),Z904⟩,⟨(R u29 Z1468 29),(R Z5354 u84 84),(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u45 Z2299 45),(R (R Z6294 u16 16) u80 80),(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨Z3325,(R (R (R Z7073 u16 16) u80 80) u99 99),Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3619,(R (R Z7408 u16 16) u80 80),(R u65 Z116 65)⟩,⟨Z1124,(R (R Z4733 u8 8) u72 72),Z1124,Z1124⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5656,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2550 113),Z6474,(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨(R Z429 u13 13),Z3866,(R (R (R Z7487 u16 16) u64 64) u80 80),(R Z429 u13 13)⟩,⟨Z1229,(R (R Z4839 u8 8) u72 72),Z1229,Z1229⟩,⟨Z1931,(R Z6028 u64 64),Z1931,Z1931⟩,⟨(R u39 Z2807 39),(R Z6628 u64 64),(R u39 Z2807 39),(R u39 Z2807 39)⟩⟩,⟨⟨Z568,Z4070,(R Z7642 u64 64),Z568⟩,⟨Z1384,Z5014,Z1384,Z1384⟩,⟨(R u44 Z2139 44),Z6178,(R u44 Z2139 44),(R u44 Z2139 44)⟩,⟨(R u124 Z3080 124),(R Z6828 u64 64),(R u124 Z3080 124),(R u124 Z3080 124)⟩⟩,⟨⟨Z943,Z4326,Z943,Z943⟩,⟨(R u93 Z1493 93),(R Z5403 u84 84),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u109 Z2328 109),(R (R Z6330 u16 16) u80 80),(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z3375,(R (R Z7190 u16 16) u80 80),Z3375,Z3375⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3467,(R Z7260 u99 99),(R u65 Z23 65)⟩,⟨Z994,Z4452,Z994,Z994⟩,⟨(R u93 Z1529 93),Z5468,(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R u109 Z2420 109),Z6378,(R u109 Z2420 109),(R u109 Z2420 109)⟩⟩,⟨⟨(R (R Z192 u72 72) u84 84),Z3688,(R (R Z7430 u16 16) u80 80),(R (R Z192 u72 72) u84 84)⟩,⟨Z1149,(R (R Z4759 u8 8) u72 72),Z1149,Z1149⟩,⟨Z1759,Z5738,Z1759,Z1759⟩,⟨(R u49 Z2591 49),Z6522,(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨Z492,(R (R Z3979 u8 8) u72 72),(R Z7521 u64 64),Z492⟩,⟨Z1317,(R (R Z4875 u8 8) u72 72),Z1317,Z1317⟩,⟨Z1972,Z6072,Z1972,Z1972⟩,⟨(R (R u56 Z2864 56) u64 64),(R Z6712 u64 64),(R (R u56 Z2864 56) u64 64),(R (R u56 Z2864 56) u64 64)⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z4142,Z7718,(R u109 (R u93 Z663 93) 109)⟩,⟨Z1410,Z5108,Z1410,Z1410⟩,⟨(R u44 Z2197 44),Z6224,(R u44 Z2197 44),(R u44 Z2197 44)⟩,⟨(R (R u62 (R Z3182 u61 61) 62) u64 64),Z6857,(R (R u62 (R Z3182 u61 61) 62) u64 64),(R (R u62 (R Z3182 u61 61) 62) u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3527,Z7309,(R u1 Z40 1)⟩,⟨Z1042,Z4516,Z1042,Z1042⟩,⟨(R u93 Z1580 93),Z5533,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u49 Z2505 49),Z6410,(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨Z281,Z3759,(R (R Z7448 u16 16) u80 80),Z281⟩,⟨Z1180,(R (R Z4799 u8 8) u72 72),Z1180,Z1180⟩,⟨Z1828,Z5968,Z1828,Z1828⟩,⟨(R u113 Z2708 113),Z6558,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z510,(R (R Z4009 u8 8) u72 72),Z7573,Z510⟩,⟨Z1345,(R Z4946 u84 84),Z1345,Z1345⟩,⟨(R u39 Z2031 39),Z6114,(R u39 Z2031 39),(R u39 Z2031 39)⟩,⟨(R u62 Z2965 62),(R (R Z6791 u16 16) u80 80),(R u62 Z2965 62),(R u62 Z2965 62)⟩⟩,⟨⟨(R (R u15 (R Z750 u13 13) 15) u47 47),Z4187,Z7759,(R (R u15 (R Z750 u13 13) 15) u47 47)⟩,⟨(R Z1439 u60 60),(R Z5333 u84 84),(R Z1439 u60 60),(R Z1439 u60 60)⟩,⟨(R u44 Z2247 44),(R Z6258 u99 99),(R u44 Z2247 44),(R u44 Z2247 44)⟩,⟨Z3263,(R (R Z6941 u16 16) u80 80),Z3263,Z3263⟩⟩⟩,⟨⟨⟨Z88,Z3585,(R Z7364 u99 99),Z88⟩,⟨Z1105,Z4619,Z1105,Z1105⟩,⟨Z1645,Z5599,Z1645,Z1645⟩,⟨Z2522,(R Z6446 u64 64),Z2522,Z2522⟩⟩,⟨⟨(R u39 Z316 39),Z3830,(R (R (R Z7467 u16 16) u64 64) u80 80),(R u39 Z316 39)⟩,⟨Z1200,(R (R Z4820 u8 8) u72 72),Z1200,Z1200⟩,⟨(R (R Z1866 u99 99) u108 108),Z6000,(R (R Z1866 u99 99) u108 108),(R (R Z1866 u99 99) u108 108)⟩,⟨(R (R Z2782 u120 120) u126 126),(R Z6594 u99 99),(R (R Z2782 u120 120) u126 126),(R (R Z2782 u120 120) u126 126)⟩⟩,⟨⟨Z547,(R (R Z4032 u8 8) u72 72),(R Z7622 u64 64),Z547⟩,⟨Z1363,Z4979,Z1363,Z1363⟩,⟨Z2083,Z6150,Z2083,Z2083⟩,⟨(R u124 Z3028 124),Z6810,(R u124 Z3028 124),(R u124 Z3028 124)⟩⟩,⟨⟨Z908,(R Z4286 u84 84),Z908,Z908⟩,⟨(R u29 Z1474 29),(R Z5366 u84 84),(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u109 Z2315 109),(R (R Z6302 u16 16) u80 80),(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3335,(R (R (R Z7081 u16 16) u64 64) u80 80),Z3335,Z3335⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3635,(R (R Z7412 u16 16) u80 80),(R u65 Z128 65)⟩,⟨Z1132,(R (R Z4738 u8 8) u72 72),Z1132,Z1132⟩,⟨Z1712,Z5666,Z1712,Z1712⟩,⟨(R u113 Z2554 113),Z6484,(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨(R u65 Z446 65),Z3875,Z7491,(R u65 Z446 65)⟩,⟨(R (R (R Z1252 u72 72) u84 84) u120 120),(R (R Z4844 u8 8) u72 72),(R (R (R Z1252 u72 72) u84 84) u120 120),(R (R (R Z1252 u72 72) u84 84) u120 120)⟩,⟨Z1942,Z6036,Z1942,Z1942⟩,⟨(R Z2835 u120 120),Z6660,(R Z2835 u120 120),(R Z2835 u120 120)⟩⟩,⟨⟨(R u44 Z575 44),Z4082,(R Z7652 u99 99),(R u44 Z575 44)⟩,⟨Z1389,Z5024,Z1389,Z1389⟩,⟨Z2156,Z6186,Z2156,Z2156⟩,⟨(R u124 Z3087 124),Z6833,(R u124 Z3087 124),(R u124 Z3087 124)⟩⟩,⟨⟨Z958,Z4342,Z958,Z958⟩,⟨(R u93 Z1497 93),Z5421,(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u62 (R u45 Z2332 45) 62),(R (R Z6338 u16 16) u80 80),(R u62 (R u45 Z2332 45) 62),(R u62 (R u45 Z2332 45) 62)⟩,⟨Z3413,(R (R Z7197 u16 16) u80 80),Z3413,Z3413⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3451,(R Z7206 u99 99),(R u1 Z8 1)⟩,⟨Z980,Z4370,Z980,Z980⟩,⟨(R u29 Z1502 29),Z5434,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u62 (R u45 Z2337 45) 62),(R (R (R Z6348 u16 16) u64 64) u80 80),(R u62 (R u45 Z2337 45) 62),(R u62 (R u45 Z2337 45) 62)⟩⟩,⟨⟨(R Z163 u8 8),Z3644,(R (R Z7418 u16 16) u80 80),(R Z163 u8 8)⟩,⟨Z1137,(R (R Z4744 u8 8) u72 72),Z1137,Z1137⟩,⟨Z1734,Z5697,Z1734,Z1734⟩,⟨Z2574,Z6494,Z2574,Z2574⟩⟩,⟨⟨Z465,Z3880,(R Z7500 u64 64),Z465⟩,⟨(R u93 Z1286 93),(R (R Z4853 u8 8) u72 72),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z1950,Z6048,Z1950,Z1950⟩,⟨(R u56 Z2841 56),Z6674,(R u56 Z2841 56),(R u56 Z2841 56)⟩⟩,⟨⟨Z593,Z4094,Z7673,Z593⟩,⟨Z1395,(R Z5077 u84 84),Z1395,Z1395⟩,⟨Z2179,Z6196,Z2179,Z2179⟩,⟨(R u124 (R Z3099 u108 108) 124),(R Z6839 u99 99),(R u124 (R Z3099 u108 108) 124),(R u124 (R Z3099 u108 108) 124)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3495,(R (R Z7295 u16 16) u80 80),(R u65 Z28 65)⟩,⟨Z999,Z4486,Z999,Z999⟩,⟨Z1553,Z5498,Z1553,Z1553⟩,⟨(R Z2482 u108 108),Z6388,(R Z2482 u108 108),(R Z2482 u108 108)⟩⟩,⟨⟨(R u1 Z206 1),Z3726,(R (R (R Z7435 u16 16) u80 80) u99 99),(R u1 Z206 1)⟩,⟨Z1161,(R (R (R Z4784 u8 8) u72 72) u84 84),Z1161,Z1161⟩,⟨(R u39 Z1770 39),Z5774,(R u39 Z1770 39),(R u39 Z1770 39)⟩,⟨(R u113 Z2614 113),(R Z6532 u64 64),(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨Z499,(R (R Z3990 u8 8) u72 72),(R (R Z7538 u64 64) u99 99),Z499⟩,⟨Z1327,(R (R Z4893 u8 8) u72 72),Z1327,Z1327⟩,⟨(R u39 Z1981 39),Z6086,(R u39 Z1981 39),(R u39 Z1981 39)⟩,⟨(R u49 Z2907 49),Z6768,(R u49 Z2907 49),(R u49 Z2907 49)⟩⟩,⟨⟨(R Z696 u13 13),Z4152,Z7728,(R Z696 u13 13)⟩,⟨Z1415,(R Z5313 u84 84),Z1415,Z1415⟩,⟨(R Z2215 u47 47),(R (R Z6236 u16 16) u80 80),(R Z2215 u47 47),(R Z2215 u47 47)⟩,⟨(R (R (R Z3235 u47 47) u61 61) u64 64),(R Z6877 u64 64),(R (R (R Z3235 u47 47) u61 61) u64 64),(R (R (R Z3235 u47 47) u61 61) u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3538,Z7321,(R u1 Z45 1)⟩,⟨(R u93 Z1070 93),Z4536,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨(R u93 Z1594 93),Z5550,(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u113 Z2510 113),Z6420,(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨Z292,Z3767,(R (R (R Z7453 u16 16) u80 80) u99 99),Z292⟩,⟨Z1186,(R (R Z4804 u8 8) u72 72),Z1186,Z1186⟩,⟨(R u44 Z1833 44),Z5978,(R u44 Z1833 44),(R u44 Z1833 44)⟩,⟨Z2731,(R Z6568 u64 64),Z2731,Z2731⟩⟩,⟨⟨Z522,(R (R Z4016 u8 8) u72 72),Z7582,Z522⟩,⟨Z1350,Z4955,Z1350,Z1350⟩,⟨(R u56 (R u39 Z2038 39) 56),Z6124,(R u56 (R u39 Z2038 39) 56),(R u56 (R u39 Z2038 39) 56)⟩,⟨(R u124 Z2987 124),Z6796,(R u124 Z2987 124),(R u124 Z2987 124)⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R Z4262 u84 84),(R (R Z7775 u64 64) u99 99),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u124 Z1446 124),(R Z5342 u84 84),(R u124 Z1446 124),(R u124 Z1446 124)⟩,⟨(R u44 Z2257 44),Z6276,(R u44 Z2257 44),(R u44 Z2257 44)⟩,⟨(R (R Z3314 u120 120) u126 126),Z7027,(R (R Z3314 u120 120) u126 126),(R (R Z3314 u120 120) u126 126)⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3595,(R (R Z7400 u16 16) u80 80),(R u1 Z99 1)⟩,⟨Z1114,Z4670,Z1114,Z1114⟩,⟨(R Z1655 u80 80),Z5616,(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨(R u49 Z2527 49),Z6456,(R u49 Z2527 49),(R u49 Z2527 49)⟩⟩,⟨⟨(R (R (R Z348 u72 72) u79 79) u103 103),Z3850,(R (R Z7479 u16 16) u80 80),(R (R (R Z348 u72 72) u79 79) u103 103)⟩,⟨Z1206,(R (R Z4828 u8 8) u72 72),Z1206,Z1206⟩,⟨(R u45 (R u39 Z1885 39) 45),Z6014,(R u45 (R u39 Z1885 39) 45),(R u45 (R u39 Z1885 39) 45)⟩,⟨(R u56 Z2789 56),Z6610,(R u56 Z2789 56),(R u56 Z2789 56)⟩⟩,⟨⟨(R Z560 u79 79),Z4050,Z7633,(R Z560 u79 79)⟩,⟨Z1374,Z4993,Z1374,Z1374⟩,⟨(R u109 Z2115 109),Z6162,(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨(R u124 Z3033 124),Z6818,(R u124 Z3033 124),(R u124 Z3033 124)⟩⟩,⟨⟨(R Z931 u84 84),(R Z4310 u84 84),(R Z931 u84 84),(R Z931 u84 84)⟩,⟨(R u93 Z1486 93),(R Z5381 u84 84),(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u109 Z2320 109),(R (R Z6312 u16 16) u80 80),(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3352,(R Z7136 u64 64),Z3352,Z3352⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3456,Z7227,(R u1 Z15 1)⟩,⟨(R Z985 u84 84),Z4402,(R Z985 u84 84),(R Z985 u84 84)⟩,⟨(R u29 Z1506 29),Z5453,(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u109 Z2357 109),Z6356,(R u109 Z2357 109),(R u109 Z2357 109)⟩⟩,⟨⟨(R Z167 u8 8),Z3671,(R (R (R Z7422 u16 16) u64 64) u80 80),(R Z167 u8 8)⟩,⟨Z1142,(R (R (R Z4752 u8 8) u72 72) u84 84),Z1142,Z1142⟩,⟨Z1749,Z5712,Z1749,Z1749⟩,⟨(R u49 Z2578 49),Z6502,(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨Z476,Z3884,Z7508,Z476⟩,⟨(R u93 Z1299 93),(R (R Z4861 u8 8) u72 72),(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨Z1961,Z6056,Z1961,Z1961⟩,⟨(R u56 Z2847 56),Z6692,(R u56 Z2847 56),(R u56 Z2847 56)⟩⟩,⟨⟨(R Z612 u80 80),Z4119,(R Z7696 u64 64),(R Z612 u80 80)⟩,⟨Z1402,(R Z5082 u84 84),Z1402,Z1402⟩,⟨(R Z2184 u108 108),Z6204,(R Z2184 u108 108),(R Z2184 u108 108)⟩,⟨(R u124 (R Z3104 u108 108) 124),Z6844,(R u124 (R Z3104 u108 108) 124),(R u124 (R Z3104 u108 108) 124)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3501,(R (R Z7299 u16 16) u80 80),(R u65 Z32 65)⟩,⟨Z1003,Z4494,Z1003,Z1003⟩,⟨(R u29 Z1557 29),Z5521,(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R (R Z2486 u80 80) u108 108),Z6396,(R (R Z2486 u80 80) u108 108),(R (R Z2486 u80 80) u108 108)⟩⟩,⟨⟨(R u65 Z226 65),Z3733,(R (R Z7440 u16 16) u80 80),(R u65 Z226 65)⟩,⟨Z1170,(R (R (R Z4788 u8 8) u72 72) u84 84),Z1170,Z1170⟩,⟨(R u44 Z1820 44),Z5954,(R u44 Z1820 44),(R u44 Z1820 44)⟩,⟨(R u56 Z2647 56),Z6540,(R u56 Z2647 56),(R u56 Z2647 56)⟩⟩,⟨⟨Z503,(R (R Z3998 u8 8) u72 72),(R Z7560 u64 64),Z503⟩,⟨Z1332,Z4910,Z1332,Z1332⟩,⟨(R u39 Z1990 39),Z6094,(R u39 Z1990 39),(R u39 Z1990 39)⟩,⟨(R u113 Z2933 113),(R (R Z6782 u16 16) u80 80),(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨(R Z720 u80 80),Z4164,(R Z7735 u99 99),(R Z720 u80 80)⟩,⟨Z1421,(R Z5318 u84 84),Z1421,Z1421⟩,⟨(R Z2238 u108 108),Z6244,(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨Z3245,Z6912,Z3245,Z3245⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3563,Z7338,(R u65 Z65 65)⟩,⟨(R u93 Z1083 93),Z4564,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨(R (R Z1629 u16 16) u64 64),Z5587,(R (R Z1629 u16 16) u64 64),(R (R Z1629 u16 16) u64 64)⟩,⟨(R u113 Z2514 113),Z6432,(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨(R Z296 u72 72),Z3794,(R (R (R Z7459 u16 16) u80 80) u99 99),(R Z296 u72 72)⟩,⟨Z1193,(R (R Z4812 u8 8) u72 72),Z1193,Z1193⟩,⟨Z1837,Z5986,Z1837,Z1837⟩,⟨(R u62 (R u56 Z2748 56) 62),(R Z6580 u99 99),(R u62 (R u56 Z2748 56) 62),(R u62 (R u56 Z2748 56) 62)⟩⟩,⟨⟨(R u15 Z529 15),(R (R Z4025 u8 8) u72 72),(R Z7587 u64 64),(R u15 Z529 15)⟩,⟨Z1355,Z4960,Z1355,Z1355⟩,⟨(R u56 Z2047 56),Z6132,(R u56 Z2047 56),(R u56 Z2047 56)⟩,⟨Z2999,Z6802,Z2999,Z2999⟩⟩,⟨⟨Z883,(R Z4266 u84 84),(R (R Z7790 u64 64) u99 99),Z883⟩,⟨(R u124 Z1455 124),(R Z5351 u84 84),(R u124 Z1455 124),(R u124 Z1455 124)⟩,⟨(R (R u44 Z2266 44) u60 60),Z6284,(R (R u44 Z2266 44) u60 60),(R (R u44 Z2266 44) u60 60)⟩,⟨Z3320,(R (R Z7069 u16 16) u80 80),Z3320,Z3320⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3615,(R (R Z7405 u16 16) u80 80),(R u1 Z103 1)⟩,⟨Z1119,Z4691,Z1119,Z1119⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5633,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u49 Z2531 49),Z6464,(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨(R (R Z352 u79 79) u103 103),Z3856,(R (R Z7484 u16 16) u80 80),(R (R Z352 u79 79) u103 103)⟩,⟨(R u56 Z1214 56),(R (R Z4833 u8 8) u72 72),(R u56 Z1214 56),(R u56 Z1214 56)⟩,⟨(R u109 Z1917 109),Z6022,(R u109 Z1917 109),(R u109 Z1917 109)⟩,⟨(R u56 Z2796 56),Z6620,(R u56 Z2796 56),(R u56 Z2796 56)⟩⟩,⟨⟨(R Z564 u79 79),Z4062,Z7638,(R Z564 u79 79)⟩,⟨Z1381,Z5005,Z1381,Z1381⟩,⟨Z2133,Z6172,Z2133,Z2133⟩,⟨Z3044,Z6823,Z3044,Z3044⟩⟩,⟨⟨Z936,Z4318,Z936,Z936⟩,⟨(R u93 Z1490 93),(R Z5397 u84 84),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u109 Z2324 109),(R (R Z6320 u16 16) u80 80),(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3366,(R (R Z7173 u16 16) u80 80),Z3366,Z3366⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3463,Z7246,(R u65 Z20 65)⟩,⟨Z991,Z4432,Z991,Z991⟩,⟨(R u62 (R u29 Z1510 29) 62),Z5464,(R u62 (R u29 Z1510 29) 62),(R u62 (R u29 Z1510 29) 62)⟩,⟨(R u109 Z2364 109),Z6364,(R u109 Z2364 109),(R u109 Z2364 109)⟩⟩,⟨⟨(R Z189 u72 72),Z3679,(R (R Z7426 u16 16) u80 80),(R Z189 u72 72)⟩,⟨Z1146,(R (R Z4756 u8 8) u72 72),Z1146,Z1146⟩,⟨Z1753,Z5732,Z1753,Z1753⟩,⟨(R u49 Z2588 49),Z6516,(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨Z488,(R (R Z3976 u8 8) u72 72),Z7517,Z488⟩,⟨Z1311,(R (R Z4869 u8 8) u72 72),Z1311,Z1311⟩,⟨Z1967,(R Z6066 u99 99),Z1967,Z1967⟩,⟨(R u56 Z2856 56),Z6704,(R u56 Z2856 56),(R u56 Z2856 56)⟩⟩,⟨⟨(R (R Z616 u80 80) u108 108),Z4130,Z7706,(R (R Z616 u80 80) u108 108)⟩,⟨Z1407,Z5096,Z1407,Z1407⟩,⟨(R Z2188 u108 108),Z6218,(R Z2188 u108 108),(R Z2188 u108 108)⟩,⟨(R (R u62 (R Z3179 u61 61) 62) u64 64),(R Z6851 u99 99),(R (R u62 (R Z3179 u61 61) 62) u64 64),(R (R u62 (R Z3179 u61 61) 62) u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3517,(R (R Z7305 u16 16) u80 80),(R u1 Z37 1)⟩,⟨Z1007,Z4512,Z1007,Z1007⟩,⟨(R u29 (R u15 Z1567 15) 29),Z5526,(R u29 (R u15 Z1567 15) 29),(R u29 (R u15 Z1567 15) 29)⟩,⟨(R u49 Z2496 49),Z6404,(R u49 Z2496 49),(R u49 Z2496 49)⟩⟩,⟨⟨Z247,Z3741,(R (R (R Z7444 u16 16) u80 80) u99 99),Z247⟩,⟨Z1174,(R (R (R Z4793 u8 8) u72 72) u84 84),Z1174,Z1174⟩,⟨Z1824,Z5962,Z1824,Z1824⟩,⟨(R (R Z2677 u84 84) u120 120),Z6552,(R (R Z2677 u84 84) u120 120),(R (R Z2677 u84 84) u120 120)⟩⟩,⟨⟨Z507,(R (R Z4006 u8 8) u72 72),Z7568,Z507⟩,⟨Z1341,(R Z4941 u84 84),Z1341,Z1341⟩,⟨(R (R u39 Z2001 39) u47 47),Z6108,(R (R u39 Z2001 39) u47 47),(R (R u39 Z2001 39) u47 47)⟩,⟨Z2946,(R (R Z6787 u16 16) u80 80),Z2946,Z2946⟩⟩,⟨⟨(R (R u15 (R Z745 u13 13) 15) u16 16),Z4168,(R (R Z7740 u64 64) u99 99),(R (R u15 (R Z745 u13 13) 15) u16 16)⟩,⟨Z1430,(R Z5327 u84 84),Z1430,Z1430⟩,⟨(R u44 Z2243 44),Z6252,(R u44 Z2243 44),(R u44 Z2243 44)⟩,⟨Z3259,(R (R Z6935 u16 16) u80 80),Z3259,Z3259⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3575,Z7348,(R u65 Z69 65)⟩,⟨Z1096,Z4588,Z1096,Z1096⟩,⟨Z1637,Z5593,Z1637,Z1637⟩,⟨(R u113 Z2518 113),Z6440,(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨Z300,Z3826,(R (R Z7464 u16 16) u80 80),Z300⟩,⟨Z1197,(R (R Z4816 u8 8) u72 72),Z1197,Z1197⟩,⟨Z1860,(R Z5994 u99 99),Z1860,Z1860⟩,⟨Z2770,(R Z6588 u99 99),Z2770,Z2770⟩⟩,⟨⟨Z541,(R (R Z4029 u8 8) u72 72),(R Z7601 u99 99),Z541⟩,⟨Z1359,Z4970,Z1359,Z1359⟩,⟨(R (R (R Z2080 u72 72) u103 103) u120 120),Z6140,(R (R (R Z2080 u72 72) u103 103) u120 120),(R (R (R Z2080 u72 72) u103 103) u120 120)⟩,⟨(R Z3020 u60 60),Z6807,(R Z3020 u60 60),(R Z3020 u60 60)⟩⟩,⟨⟨Z905,(R Z4277 u84 84),Z7843,Z905⟩,⟨(R u29 Z1469 29),(R Z5357 u84 84),(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R (R (R u45 (R Z2312 u13 13) 45) u47 47) u61 61),(R (R Z6296 u16 16) u80 80),(R (R (R u45 (R Z2312 u13 13) 45) u47 47) u61 61),(R (R (R u45 (R Z2312 u13 13) 45) u47 47) u61 61)⟩,⟨Z3326,(R (R Z7074 u16 16) u80 80),Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3620,(R (R Z7409 u16 16) u80 80),(R u65 Z117 65)⟩,⟨Z1125,(R (R (R Z4735 u8 8) u72 72) u84 84),Z1125,Z1125⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5662,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2551 113),Z6476,(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨(R u65 Z434 65),Z3868,(R (R (R Z7488 u16 16) u64 64) u80 80),(R u65 Z434 65)⟩,⟨(R (R Z1249 u84 84) u120 120),(R (R Z4840 u8 8) u72 72),(R (R Z1249 u84 84) u120 120),(R (R Z1249 u84 84) u120 120)⟩,⟨Z1936,Z6030,Z1936,Z1936⟩,⟨Z2828,Z6654,Z2828,Z2828⟩⟩,⟨⟨(R u44 Z569 44),Z4074,(R Z7643 u99 99),(R u44 Z569 44)⟩,⟨Z1385,Z5020,Z1385,Z1385⟩,⟨(R u44 Z2150 44),Z6180,(R u44 Z2150 44),(R u44 Z2150 44)⟩,⟨(R u124 Z3082 124),Z6829,(R u124 Z3082 124),(R u124 Z3082 124)⟩⟩,⟨⟨Z945,Z4328,Z945,Z945⟩,⟨(R u93 Z1494 93),(R Z5407 u84 84),(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨Z2329,(R (R Z6332 u16 16) u80 80),Z2329,Z2329⟩,⟨Z3401,(R (R Z7191 u16 16) u80 80),Z3401,Z3401⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3488,(R Z7261 u99 99),(R u65 Z24 65)⟩,⟨Z995,Z4466,Z995,Z995⟩,⟨(R u93 Z1531 93),Z5472,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨Z2435,Z6380,Z2435,Z2435⟩⟩,⟨⟨(R (R Z193 u72 72) u84 84),Z3706,(R (R Z7431 u16 16) u80 80),(R (R Z193 u72 72) u84 84)⟩,⟨Z1154,(R (R Z4761 u8 8) u72 72),Z1154,Z1154⟩,⟨Z1760,Z5754,Z1760,Z1760⟩,⟨(R u113 Z2602 113),Z6524,(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨Z495,(R (R Z3980 u8 8) u72 72),(R Z7530 u64 64),Z495⟩,⟨Z1318,(R (R Z4883 u8 8) u72 72),Z1318,Z1318⟩,⟨Z1973,Z6078,Z1973,Z1973⟩,⟨(R (R u56 Z2865 56) u64 64),(R (R Z6749 u16 16) u80 80),(R (R u56 Z2865 56) u64 64),(R (R u56 Z2865 56) u64 64)⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z4144,Z7719,(R u109 (R u93 Z664 93) 109)⟩,⟨Z1411,Z5120,Z1411,Z1411⟩,⟨(R u44 Z2198 44),Z6226,(R u44 Z2198 44),(R u44 Z2198 44)⟩,⟨(R u62 (R Z3183 u61 61) 62),Z6859,(R u62 (R Z3183 u61 61) 62),(R u62 (R Z3183 u61 61) 62)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3528,(R Z7311 u99 99),(R u1 Z41 1)⟩,⟨(R u29 Z1044 29),Z4519,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨(R u93 Z1581 93),Z5535,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u113 Z2506 113),Z6412,(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨Z282,Z3762,(R (R Z7449 u16 16) u80 80),Z282⟩,⟨Z1181,(R (R Z4800 u8 8) u72 72),Z1181,Z1181⟩,⟨(R u44 Z1829 44),(R (R Z5970 u16 16) u80 80),(R u44 Z1829 44),(R u44 Z1829 44)⟩,⟨(R u113 Z2713 113),Z6560,(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨Z511,(R (R Z4011 u8 8) u72 72),Z7576,Z511⟩,⟨Z1346,(R Z4947 u84 84),Z1346,Z1346⟩,⟨(R u39 Z2032 39),Z6116,(R u39 Z2032 39),(R u39 Z2032 39)⟩,⟨(R Z2970 u60 60),(R (R (R Z6792 u16 16) u64 64) u80 80),(R Z2970 u60 60),(R Z2970 u60 60)⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R Z4254 u84 84),(R Z7762 u64 64),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1440,(R Z5334 u84 84),Z1440,Z1440⟩,⟨(R u44 Z2249 44),(R Z6260 u99 99),(R u44 Z2249 44),(R u44 Z2249 44)⟩,⟨(R u124 Z3296 124),(R (R Z6942 u16 16) u80 80),(R u124 Z3296 124),(R u124 Z3296 124)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3586,Z7375,(R u1 Z89 1)⟩,⟨Z1106,Z4620,Z1106,Z1106⟩,⟨Z1647,Z5601,Z1647,Z1647⟩,⟨(R u49 Z2523 49),(R Z6448 u64 64),(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨(R u15 Z317 15),Z3843,(R (R Z7474 u16 16) u80 80),(R u15 Z317 15)⟩,⟨Z1201,(R (R Z4821 u8 8) u72 72),Z1201,Z1201⟩,⟨(R (R Z1868 u99 99) u108 108),Z6006,(R (R Z1868 u99 99) u108 108),(R (R Z1868 u99 99) u108 108)⟩,⟨(R Z2783 u120 120),(R Z6596 u99 99),(R Z2783 u120 120),(R Z2783 u120 120)⟩⟩,⟨⟨Z548,(R (R Z4045 u8 8) u72 72),(R Z7626 u64 64),Z548⟩,⟨Z1365,Z4980,Z1365,Z1365⟩,⟨(R u45 Z2084 45),Z6152,(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨(R u124 Z3029 124),Z6812,(R u124 Z3029 124),(R u124 Z3029 124)⟩⟩,⟨⟨Z926,(R Z4288 u84 84),Z926,Z926⟩,⟨(R u29 Z1477 29),(R Z5372 u84 84),(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u109 Z2316 109),(R (R Z6304 u16 16) u80 80),(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z3337,Z7091,Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R Z139 u99 99),Z3637,(R (R Z7413 u16 16) u80 80),(R Z139 u99 99)⟩,⟨Z1133,(R (R Z4739 u8 8) u72 72),Z1133,Z1133⟩,⟨Z1723,Z5667,Z1723,Z1723⟩,⟨(R u113 Z2555 113),Z6486,(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨(R u65 Z447 65),Z3876,(R Z7492 u99 99),(R u65 Z447 65)⟩,⟨(R (R (R Z1253 u72 72) u84 84) u120 120),(R (R Z4848 u8 8) u72 72),(R (R (R Z1253 u72 72) u84 84) u120 120),(R (R (R Z1253 u72 72) u84 84) u120 120)⟩,⟨Z1943,Z6038,Z1943,Z1943⟩,⟨(R (R Z2836 u103 103) u120 120),Z6664,(R (R Z2836 u103 103) u120 120),(R (R Z2836 u103 103) u120 120)⟩⟩,⟨⟨Z579,Z4083,(R Z7654 u99 99),Z579⟩,⟨Z1390,Z5028,Z1390,Z1390⟩,⟨Z2161,Z6188,Z2161,Z2161⟩,⟨(R u124 Z3089 124),Z6834,(R u124 Z3089 124),(R u124 Z3089 124)⟩⟩,⟨⟨Z959,Z4345,Z959,Z959⟩,⟨(R u93 Z1498 93),Z5424,(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u45 Z2333 45),(R (R Z6340 u16 16) u80 80),(R u45 Z2333 45),(R u45 Z2333 45)⟩,⟨Z3417,(R (R Z7198 u16 16) u80 80),Z3417,Z3417⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3452,Z7210,(R u1 Z9 1)⟩,⟨Z981,Z4374,Z981,Z981⟩,⟨(R u29 Z1503 29),Z5436,(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u45 Z2338 45),Z6350,(R u45 Z2338 45),(R u45 Z2338 45)⟩⟩,⟨⟨(R Z164 u8 8),Z3647,(R (R Z7419 u16 16) u80 80),(R Z164 u8 8)⟩,⟨Z1138,(R (R Z4745 u8 8) u72 72),Z1138,Z1138⟩,⟨Z1735,Z5708,Z1735,Z1735⟩,⟨Z2575,Z6496,Z2575,Z2575⟩⟩,⟨⟨Z471,Z3881,Z7501,Z471⟩,⟨(R u93 Z1287 93),(R (R Z4854 u8 8) u72 72),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z1951,Z6050,Z1951,Z1951⟩,⟨(R u56 Z2843 56),Z6676,(R u56 Z2843 56),(R u56 Z2843 56)⟩⟩,⟨⟨Z594,Z4098,Z7678,Z594⟩,⟨Z1396,(R Z5078 u84 84),Z1396,Z1396⟩,⟨Z2180,(R Z6198 u99 99),Z2180,Z2180⟩,⟨(R u124 (R Z3101 u108 108) 124),Z6840,(R u124 (R Z3101 u108 108) 124),(R u124 (R Z3101 u108 108) 124)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3496,(R (R Z7296 u16 16) u80 80),(R u65 Z29 65)⟩,⟨Z1000,Z4488,Z1000,Z1000⟩,⟨(R u29 Z1554 29),Z5510,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R (R Z2483 u80 80) u108 108),Z6390,(R (R Z2483 u80 80) u108 108),(R (R Z2483 u80 80) u108 108)⟩⟩,⟨⟨(R u1 Z213 1),Z3729,(R (R Z7436 u16 16) u80 80),(R u1 Z213 1)⟩,⟨Z1164,(R (R (R Z4785 u8 8) u72 72) u84 84),Z1164,Z1164⟩,⟨Z1789,Z5778,Z1789,Z1789⟩,⟨(R u113 Z2616 113),(R Z6534 u99 99),(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z500,(R (R Z3992 u8 8) u72 72),Z7552,Z500⟩,⟨Z1328,(R (R Z4897 u8 8) u72 72),Z1328,Z1328⟩,⟨(R u39 Z1983 39),Z6088,(R u39 Z1983 39),(R u39 Z1983 39)⟩,⟨(R u113 Z2921 113),(R Z6778 u64 64),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z714,Z4155,(R Z7729 u64 64),Z714⟩,⟨Z1416,(R Z5314 u84 84),Z1416,Z1416⟩,⟨Z2231,Z6238,Z2231,Z2231⟩,⟨(R (R Z3237 u47 47) u61 61),Z6879,(R (R Z3237 u47 47) u61 61),(R (R Z3237 u47 47) u61 61)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3540,Z7326,(R u65 Z62 65)⟩,⟨(R u93 Z1076 93),Z4551,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1606,Z5558,Z1606,Z1606⟩,⟨(R u113 Z2511 113),Z6426,(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨Z293,Z3769,(R (R (R Z7455 u16 16) u80 80) u99 99),Z293⟩,⟨Z1187,(R (R Z4806 u8 8) u72 72),Z1187,Z1187⟩,⟨Z1834,Z5980,Z1834,Z1834⟩,⟨Z2734,(R Z6570 u99 99),Z2734,Z2734⟩⟩,⟨⟨(R u15 Z524 15),(R (R Z4022 u8 8) u72 72),Z7583,(R u15 Z524 15)⟩,⟨Z1352,Z4956,Z1352,Z1352⟩,⟨Z2041,Z6126,Z2041,Z2041⟩,⟨(R u124 Z2988 124),(R Z6797 u99 99),(R u124 Z2988 124),(R u124 Z2988 124)⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R Z4263 u84 84),(R Z7783 u99 99),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u124 Z1449 124),(R Z5343 u84 84),(R u124 Z1449 124),(R u124 Z1449 124)⟩,⟨(R u44 Z2260 44),Z6278,(R u44 Z2260 44),(R u44 Z2260 44)⟩,⟨Z3317,(R Z7030 u64 64),Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3596,(R (R Z7401 u16 16) u80 80),(R u1 Z100 1)⟩,⟨Z1116,Z4671,Z1116,Z1116⟩,⟨(R Z1656 u80 80),Z5618,(R Z1656 u80 80),(R Z1656 u80 80)⟩,⟨(R u49 Z2528 49),(R Z6458 u99 99),(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨(R (R Z349 u72 72) u103 103),Z3852,(R (R Z7481 u16 16) u80 80),(R (R Z349 u72 72) u103 103)⟩,⟨(R u56 Z1208 56),(R (R Z4829 u8 8) u72 72),(R u56 Z1208 56),(R u56 Z1208 56)⟩,⟨(R u45 (R u39 Z1886 39) 45),Z6016,(R u45 (R u39 Z1886 39) 45),(R u45 (R u39 Z1886 39) 45)⟩,⟨(R u56 Z2792 56),Z6612,(R u56 Z2792 56),(R u56 Z2792 56)⟩⟩,⟨⟨(R Z561 u79 79),Z4051,(R Z7634 u99 99),(R Z561 u79 79)⟩,⟨Z1376,Z4995,Z1376,Z1376⟩,⟨(R u109 Z2116 109),Z6164,(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨(R u124 Z3034 124),Z6819,(R u124 Z3034 124),(R u124 Z3034 124)⟩⟩,⟨⟨(R Z932 u84 84),(R Z4312 u84 84),(R Z932 u84 84),(R Z932 u84 84)⟩,⟨(R u93 Z1487 93),(R Z5383 u84 84),(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u109 Z2321 109),(R (R (R Z6314 u16 16) u80 80) u99 99),(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3355,(R Z7141 u99 99),Z3355,Z3355⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3458,(R Z7229 u99 99),(R u1 Z16 1)⟩,⟨(R Z986 u84 84),Z4418,(R Z986 u84 84),(R Z986 u84 84)⟩,⟨(R u62 (R u29 Z1507 29) 62),Z5457,(R u62 (R u29 Z1507 29) 62),(R u62 (R u29 Z1507 29) 62)⟩,⟨(R u109 Z2359 109),Z6358,(R u109 Z2359 109),(R u109 Z2359 109)⟩⟩,⟨⟨Z176,Z3672,(R (R Z7423 u16 16) u80 80),Z176⟩,⟨Z1143,(R (R Z4753 u8 8) u72 72),Z1143,Z1143⟩,⟨Z1750,Z5716,Z1750,Z1750⟩,⟨(R u49 Z2579 49),Z6504,(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨Z478,Z3885,Z7512,Z478⟩,⟨Z1304,(R (R Z4862 u8 8) u72 72),Z1304,Z1304⟩,⟨Z1962,Z6058,Z1962,Z1962⟩,⟨(R u56 Z2850 56),Z6694,(R u56 Z2850 56),(R u56 Z2850 56)⟩⟩,⟨⟨(R (R Z613 u80 80) u108 108),Z4120,(R Z7699 u99 99),(R (R Z613 u80 80) u108 108)⟩,⟨Z1403,Z5090,Z1403,Z1403⟩,⟨(R Z2185 u108 108),Z6210,(R Z2185 u108 108),(R Z2185 u108 108)⟩,⟨(R u109 (R u93 Z3147 93) 109),(R Z6847 u64 64),(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3503,(R (R Z7301 u16 16) u80 80),(R u65 Z34 65)⟩,⟨Z1004,Z4496,Z1004,Z1004⟩,⟨(R u29 Z1564 29),Z5522,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R (R Z2487 u80 80) u108 108),(R Z6398 u64 64),(R (R Z2487 u80 80) u108 108),(R (R Z2487 u80 80) u108 108)⟩⟩,⟨⟨(R u65 Z227 65),Z3735,(R (R Z7441 u16 16) u80 80),(R u65 Z227 65)⟩,⟨Z1171,(R (R (R Z4789 u8 8) u72 72) u84 84),Z1171,Z1171⟩,⟨Z1821,Z5956,Z1821,Z1821⟩,⟨(R Z2652 u60 60),Z6546,(R Z2652 u60 60),(R Z2652 u60 60)⟩⟩,⟨⟨Z504,(R (R Z4002 u8 8) u72 72),(R Z7563 u64 64),Z504⟩,⟨Z1335,Z4911,Z1335,Z1335⟩,⟨(R u39 Z1993 39),(R Z6098 u64 64),(R u39 Z1993 39),(R u39 Z1993 39)⟩,⟨(R u113 Z2934 113),(R (R Z6783 u16 16) u80 80),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R Z721 u80 80),Z4165,(R Z7736 u99 99),(R Z721 u80 80)⟩,⟨Z1424,(R Z5320 u84 84),Z1424,Z1424⟩,⟨(R (R Z2239 u99 99) u108 108),Z6246,(R (R Z2239 u99 99) u108 108),(R (R Z2239 u99 99) u108 108)⟩,⟨Z3246,Z6927,Z3246,Z3246⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3566,Z7341,(R u65 Z66 65)⟩,⟨(R u93 Z1088 93),Z4572,(R u93 Z1088 93),(R u93 Z1088 93)⟩,⟨(R (R Z1630 u16 16) u64 64),Z5588,(R (R Z1630 u16 16) u64 64),(R (R Z1630 u16 16) u64 64)⟩,⟨(R u113 Z2515 113),Z6434,(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨(R Z297 u72 72),Z3797,(R (R (R (R Z7460 u16 16) u64 64) u80 80) u99 99),(R Z297 u72 72)⟩,⟨Z1194,(R (R Z4813 u8 8) u72 72),Z1194,Z1194⟩,⟨(R u44 Z1838 44),Z5988,(R u44 Z1838 44),(R u44 Z1838 44)⟩,⟨(R u62 (R u56 Z2749 56) 62),(R Z6582 u99 99),(R u62 (R u56 Z2749 56) 62),(R u62 (R u56 Z2749 56) 62)⟩⟩,⟨⟨(R u15 Z530 15),(R (R Z4026 u8 8) u72 72),(R Z7588 u99 99),(R u15 Z530 15)⟩,⟨Z1356,Z4965,Z1356,Z1356⟩,⟨Z2067,(R Z6134 u99 99),Z2067,Z2067⟩,⟨Z3012,Z6803,Z3012,Z3012⟩⟩,⟨⟨Z894,(R Z4270 u84 84),(R (R Z7793 u64 64) u99 99),Z894⟩,⟨(R u124 Z1458 124),(R Z5352 u84 84),(R u124 Z1458 124),(R u124 Z1458 124)⟩,⟨(R (R u44 Z2267 44) u60 60),Z6286,(R (R u44 Z2267 44) u60 60),(R (R u44 Z2267 44) u60 60)⟩,⟨Z3323,(R (R Z7070 u16 16) u80 80),Z3323,Z3323⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3617,(R (R Z7406 u16 16) u80 80),(R u1 Z104 1)⟩,⟨Z1121,Z4692,Z1121,Z1121⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5637,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u49 Z2532 49),Z6470,(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨(R u1 Z408 1),Z3857,(R (R (R Z7485 u16 16) u64 64) u80 80),(R u1 Z408 1)⟩,⟨(R u56 Z1216 56),(R (R Z4837 u8 8) u72 72),(R u56 Z1216 56),(R u56 Z1216 56)⟩,⟨(R Z1920 u103 103),Z6024,(R Z1920 u103 103),(R Z1920 u103 103)⟩,⟨(R u56 (R u39 Z2797 39) 56),Z6624,(R u56 (R u39 Z2797 39) 56),(R u56 (R u39 Z2797 39) 56)⟩⟩,⟨⟨Z565,Z4063,Z7639,Z565⟩,⟨Z1382,Z5006,Z1382,Z1382⟩,⟨Z2136,(R (R Z6174 u16 16) u80 80),Z2136,Z2136⟩,⟨Z3051,Z6824,Z3051,Z3051⟩⟩,⟨⟨Z941,Z4320,Z941,Z941⟩,⟨(R u93 Z1491 93),(R Z5398 u84 84),(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u109 Z2325 109),(R (R Z6326 u16 16) u80 80),(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3372,Z7177,Z3372,Z3372⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3464,(R Z7247 u64 64),(R u65 Z21 65)⟩,⟨Z992,Z4447,Z992,Z992⟩,⟨(R u93 Z1527 93),Z5466,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u109 Z2409 109),(R Z6366 u99 99),(R u109 Z2409 109),(R u109 Z2409 109)⟩⟩,⟨⟨(R (R Z190 u72 72) u84 84),Z3682,(R (R Z7428 u16 16) u80 80),(R (R Z190 u72 72) u84 84)⟩,⟨Z1147,(R (R Z4757 u8 8) u72 72),Z1147,Z1147⟩,⟨Z1755,Z5733,Z1755,Z1755⟩,⟨(R u49 Z2589 49),Z6518,(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨Z489,(R (R Z3977 u8 8) u72 72),Z7518,Z489⟩,⟨Z1315,(R (R Z4870 u8 8) u72 72),Z1315,Z1315⟩,⟨Z1969,(R Z6068 u99 99),Z1969,Z1969⟩,⟨(R u56 Z2859 56),(R Z6708 u64 64),(R u56 Z2859 56),(R u56 Z2859 56)⟩⟩,⟨⟨(R (R Z617 u80 80) u108 108),Z4132,Z7708,(R (R Z617 u80 80) u108 108)⟩,⟨Z1408,Z5101,Z1408,Z1408⟩,⟨Z2189,Z6220,Z2189,Z2189⟩,⟨(R (R u62 (R Z3180 u61 61) 62) u64 64),(R Z6852 u99 99),(R (R u62 (R Z3180 u61 61) 62) u64 64),(R (R u62 (R Z3180 u61 61) 62) u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3519,(R (R (R Z7306 u16 16) u64 64) u80 80),(R u1 Z38 1)⟩,⟨Z1008,Z4513,Z1008,Z1008⟩,⟨(R u29 Z1568 29),Z5531,(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u49 Z2498 49),Z6406,(R u49 Z2498 49),(R u49 Z2498 49)⟩⟩,⟨⟨Z267,Z3756,(R (R Z7445 u16 16) u80 80),Z267⟩,⟨Z1175,(R (R (R Z4794 u8 8) u72 72) u84 84),Z1175,Z1175⟩,⟨(R u44 Z1826 44),Z5964,(R u44 Z1826 44),(R u44 Z1826 44)⟩,⟨Z2681,Z6554,Z2681,Z2681⟩⟩,⟨⟨Z508,(R (R Z4007 u8 8) u72 72),(R Z7569 u99 99),Z508⟩,⟨Z1342,(R Z4942 u84 84),Z1342,Z1342⟩,⟨(R (R u39 Z2002 39) u47 47),(R (R Z6110 u16 16) u80 80),(R (R u39 Z2002 39) u47 47),(R (R u39 Z2002 39) u47 47)⟩,⟨(R u62 Z2953 62),(R (R Z6788 u16 16) u80 80),(R u62 Z2953 62),(R u62 Z2953 62)⟩⟩,⟨⟨(R (R (R u15 (R Z747 u13 13) 15) u16 16) u47 47),Z4172,Z7742,(R (R (R u15 (R Z747 u13 13) 15) u16 16) u47 47)⟩,⟨(R Z1436 u60 60),(R Z5330 u84 84),(R Z1436 u60 60),(R Z1436 u60 60)⟩,⟨(R u44 Z2244 44),Z6254,(R u44 Z2244 44),(R u44 Z2244 44)⟩,⟨Z3260,(R (R Z6936 u16 16) u80 80),Z3260,Z3260⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3581,(R Z7352 u64 64),(R u65 Z70 65)⟩,⟨Z1099,Z4595,Z1099,Z1099⟩,⟨Z1641,Z5597,Z1641,Z1641⟩,⟨(R u113 Z2519 113),Z6442,(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨(R u15 Z314 15),Z3827,(R (R Z7465 u16 16) u80 80),(R u15 Z314 15)⟩,⟨Z1198,(R (R Z4817 u8 8) u72 72),Z1198,Z1198⟩,⟨Z1863,(R Z5996 u99 99),Z1863,Z1863⟩,⟨Z2779,(R Z6590 u99 99),Z2779,Z2779⟩⟩,⟨⟨Z542,(R (R Z4030 u8 8) u72 72),(R Z7602 u99 99),Z542⟩,⟨Z1360,Z4973,Z1360,Z1360⟩,⟨(R (R (R Z2081 u72 72) u103 103) u120 120),Z6146,(R (R (R Z2081 u72 72) u103 103) u120 120),(R (R (R Z2081 u72 72) u103 103) u120 120)⟩,⟨(R Z3023 u60 60),Z6808,(R Z3023 u60 60),(R Z3023 u60 60)⟩⟩,⟨⟨Z906,(R Z4280 u84 84),(R Z7847 u64 64),Z906⟩,⟨(R u29 Z1470 29),(R Z5362 u84 84),(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u109 Z2313 109),(R (R Z6298 u16 16) u80 80),(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z3327,(R (R Z7078 u16 16) u80 80),Z3327,Z3327⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3632,(R (R (R Z7410 u16 16) u64 64) u80 80),(R u65 Z125 65)⟩,⟨Z1127,(R (R Z4736 u8 8) u72 72),Z1127,Z1127⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5663,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2552 113),Z6478,(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨(R u65 Z440 65),Z3873,Z7489,(R u65 Z440 65)⟩,⟨(R (R (R Z1250 u72 72) u84 84) u120 120),(R (R Z4842 u8 8) u72 72),(R (R (R Z1250 u72 72) u84 84) u120 120),(R (R (R Z1250 u72 72) u84 84) u120 120)⟩,⟨Z1937,Z6032,Z1937,Z1937⟩,⟨Z2831,Z6656,Z2831,Z2831⟩⟩,⟨⟨Z573,Z4078,Z7646,Z573⟩,⟨Z1386,Z5022,Z1386,Z1386⟩,⟨(R u44 Z2151 44),Z6182,(R u44 Z2151 44),(R u44 Z2151 44)⟩,⟨(R u124 Z3083 124),(R Z6830 u99 99),(R u124 Z3083 124),(R u124 Z3083 124)⟩⟩,⟨⟨Z955,Z4334,Z955,Z955⟩,⟨(R u93 Z1495 93),(R Z5411 u84 84),(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u45 Z2330 45),(R (R Z6334 u16 16) u80 80),(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨Z3410,(R (R Z7192 u16 16) u80 80),Z3410,Z3410⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3489,Z7284,(R u65 Z25 65)⟩,⟨Z996,Z4467,Z996,Z996⟩,⟨(R u93 Z1532 93),Z5474,(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R (R (R Z2459 u16 16) u47 47) u64 64),Z6382,(R (R (R Z2459 u16 16) u47 47) u64 64),(R (R (R Z2459 u16 16) u47 47) u64 64)⟩⟩,⟨⟨Z194,Z3710,(R (R Z7432 u16 16) u80 80),Z194⟩,⟨Z1155,(R (R Z4762 u8 8) u72 72),Z1155,Z1155⟩,⟨Z1761,Z5768,Z1761,Z1761⟩,⟨(R u113 Z2603 113),Z6526,(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨Z496,(R (R (R Z3986 u8 8) u72 72) u84 84),(R Z7533 u99 99),Z496⟩,⟨Z1321,(R (R Z4884 u8 8) u72 72),Z1321,Z1321⟩,⟨Z1974,Z6080,Z1974,Z1974⟩,⟨(R (R u56 Z2866 56) u64 64),(R Z6755 u99 99),(R (R u56 Z2866 56) u64 64),(R (R u56 Z2866 56) u64 64)⟩⟩,⟨⟨Z671,Z4147,(R Z7722 u64 64),Z671⟩,⟨Z1412,Z5128,Z1412,Z1412⟩,⟨(R u44 Z2199 44),Z6228,(R u44 Z2199 44),(R u44 Z2199 44)⟩,⟨Z3211,(R Z6862 u64 64),Z3211,Z3211⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3530,Z7314,(R u1 Z42 1)⟩,⟨(R u29 Z1056 29),Z4527,(R u29 Z1056 29),(R u29 Z1056 29)⟩,⟨(R u93 Z1583 93),Z5541,(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨(R u113 Z2507 113),(R Z6414 u99 99),(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨Z283,Z3763,(R (R Z7450 u16 16) u80 80),Z283⟩,⟨Z1182,(R (R Z4801 u8 8) u72 72),Z1182,Z1182⟩,⟨Z1830,(R (R Z5972 u16 16) u80 80),Z1830,Z1830⟩,⟨(R u113 Z2714 113),Z6562,(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨Z512,(R (R Z4013 u8 8) u72 72),Z7578,Z512⟩,⟨Z1347,(R Z4951 u84 84),Z1347,Z1347⟩,⟨(R u56 (R u39 Z2033 39) 56),Z6118,(R u56 (R u39 Z2033 39) 56),(R u56 (R u39 Z2033 39) 56)⟩,⟨(R u124 Z2975 124),Z6793,(R u124 Z2975 124),(R u124 Z2975 124)⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R Z4256 u84 84),(R Z7765 u64 64),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1442,(R Z5339 u84 84),Z1442,Z1442⟩,⟨(R u44 Z2251 44),Z6264,(R u44 Z2251 44),(R u44 Z2251 44)⟩,⟨(R u124 Z3297 124),(R (R Z6944 u16 16) u80 80),(R u124 Z3297 124),(R u124 Z3297 124)⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3589,Z7386,(R u1 Z90 1)⟩,⟨Z1107,Z4649,Z1107,Z1107⟩,⟨Z1650,Z5602,Z1650,Z1650⟩,⟨(R u49 Z2524 49),Z6450,(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨(R u39 (R u15 Z318 15) 39),Z3847,(R (R Z7475 u16 16) u80 80),(R u39 (R u15 Z318 15) 39)⟩,⟨Z1202,(R (R Z4825 u8 8) u72 72),Z1202,Z1202⟩,⟨(R (R Z1869 u99 99) u108 108),Z6008,(R (R Z1869 u99 99) u108 108),(R (R Z1869 u99 99) u108 108)⟩,⟨(R (R Z2784 u120 120) u126 126),(R (R Z6598 u64 64) u99 99),(R (R Z2784 u120 120) u126 126),(R (R Z2784 u120 120) u126 126)⟩⟩,⟨⟨Z554,(R (R Z4046 u8 8) u72 72),Z7628,Z554⟩,⟨Z1368,Z4985,Z1368,Z1368⟩,⟨(R u45 Z2090 45),Z6154,(R u45 Z2090 45),(R u45 Z2090 45)⟩,⟨(R u124 Z3030 124),Z6813,(R u124 Z3030 124),(R u124 Z3030 124)⟩⟩,⟨⟨Z927,(R Z4292 u84 84),Z927,Z927⟩,⟨(R (R u29 (R Z1483 u13 13) 29) u61 61),(R Z5373 u84 84),(R (R u29 (R Z1483 u13 13) 29) u61 61),(R (R u29 (R Z1483 u13 13) 29) u61 61)⟩,⟨(R u109 Z2317 109),(R (R Z6306 u16 16) u80 80),(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z3339,Z7095,Z3339,Z3339⟩⟩⟩,⟨⟨⟨Z141,Z3639,(R (R (R Z7414 u16 16) u80 80) u99 99),Z141⟩,⟨Z1134,(R (R Z4740 u8 8) u72 72),Z1134,Z1134⟩,⟨Z1729,Z5671,Z1729,Z1729⟩,⟨(R u113 Z2556 113),Z6488,(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨(R u65 Z452 65),Z3877,Z7495,(R u65 Z452 65)⟩,⟨Z1254,(R (R Z4849 u8 8) u72 72),Z1254,Z1254⟩,⟨Z1945,Z6040,Z1945,Z1945⟩,⟨(R (R Z2837 u103 103) u120 120),Z6666,(R (R Z2837 u103 103) u120 120),(R (R Z2837 u103 103) u120 120)⟩⟩,⟨⟨(R u44 Z580 44),Z4084,(R Z7658 u99 99),(R u44 Z580 44)⟩,⟨Z1391,Z5036,Z1391,Z1391⟩,⟨Z2170,Z6190,Z2170,Z2170⟩,⟨(R u124 Z3091 124),Z6835,(R u124 Z3091 124),(R u124 Z3091 124)⟩⟩,⟨⟨Z960,Z4350,Z960,Z960⟩,⟨(R u93 Z1499 93),Z5430,(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u45 Z2334 45),(R (R Z6342 u16 16) u80 80),(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨Z3422,(R (R Z7199 u16 16) u80 80),Z3422,Z3422⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p39305 ok39305)
