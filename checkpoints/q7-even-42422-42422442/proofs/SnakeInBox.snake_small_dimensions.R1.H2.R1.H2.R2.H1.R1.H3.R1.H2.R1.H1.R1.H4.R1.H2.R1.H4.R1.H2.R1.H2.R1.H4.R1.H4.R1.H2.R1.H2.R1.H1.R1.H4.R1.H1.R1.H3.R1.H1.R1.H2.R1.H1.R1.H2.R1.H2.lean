import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H4_R1_H1_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1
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
private def s27956 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 94569275613228) (lf 90117) (lf 90117)) (node (lf 8560118009301034123400) (lf 112161729380396) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 100344827939109294114947084) (lf 828752501791981604) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 2023543) (lf 7674728322658879438870) (lf 2023543) (lf 2023543))) (node (node (lf 11342520455) (lf 954863182198366262) (lf 11342520455) (lf 11342520455)) (node (lf 16308920467) (lf 1144014369366655030) (lf 16308920467) (lf 16308920467)) (node (lf 12618104422856248672278) (lf 1071964473856475204) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 3293443) (lf 140751448047696) (lf 3293443) (lf 3293443))) (node (node (lf 99516339626117) (lf 1144006674798854172) (lf 99516339626117) (lf 99516339626117)) (node (lf 499755) (lf 1153059502443986952) (lf 499755) (lf 499755)) (node (lf 1585337444088905808) (lf 101164197019656) (lf 1585337444088905808) (lf 1585337444088905808)) (lf 3350935)) (node (node (lf 8191210140077751713934) (lf 94569274867756) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 869299194305118384) (lf 1130512368053829652) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 16040911047) (lf 96766553096206) (lf 16040911047) (lf 16040911047)) (lf 3228021))) (node (node (node (lf 1335443) (lf 1376419) (lf 1335443) (lf 1335443)) (node (lf 90673421238057828838834188) (lf 918839882200645678) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 8707854109071898083468) (lf 1130511269750145062) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 16577896633) (lf 108862657576996) (lf 16577896633) (lf 16577896633))) (node (node (lf 13758472331) (lf 13087801408) (lf 13758472331) (lf 13758472331)) (node (lf 101716973625493) (lf 15033172040) (lf 101716973625493) (lf 101716973625493)) (node (lf 1810587) (lf 1130537660177088582) (lf 1810587) (lf 1810587)) (node (lf 3424537) (lf 7305793448880598712356) (lf 3424537) (lf 3424537))) (node (node (lf 100615985488019) (lf 105563585773596) (lf 100615985488019) (lf 100615985488019)) (node (lf 2056371) (lf 936833944040112140) (lf 2056371) (lf 2056371)) (node (lf 1925351) (lf 8560117987306438590472) (lf 1925351) (lf 1925351)) (lf 3375437)) (node (node (lf 95119098552453) (lf 954862088324022324) (lf 95119098552453) (lf 95119098552453)) (node (lf 46734412161093) (lf 1130504671606538262) (lf 46734412161093) (lf 46734412161093)) (node (lf 16040960235) (lf 9445408587055846572052) (lf 16040960235) (lf 16040960235)) (lf 3539325))) (node (node (node (lf 11074084997) (lf 11544059948) (lf 11074084997) (lf 11074084997)) (node (lf 8707709974640019669132) (lf 7084369478396991160372) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 6510223433) (lf 882802294390292528) (lf 6510223433) (lf 6510223433)) (node (lf 2056435) (lf 114361021104176) (lf 2056435) (lf 2056435))) (node (node (lf 86871016292486) (lf 13691805772) (lf 86871016292486) (lf 86871016292486)) (node (lf 65424633159703) (lf 137998775836694) (lf 65424633159703) (lf 65424633159703)) (node (lf 6241820749) (lf 1130537662458789992) (lf 6241820749) (lf 6241820749)) (node (lf 3260709) (lf 7305793459875714990136) (lf 3260709) (lf 3260709))) (node (node (lf 253979) (lf 7527046288075924013086) (lf 253979) (lf 253979)) (node (lf 12953559221) (lf 738675560569667598) (lf 12953559221) (lf 12953559221)) (node (lf 7852630117) (lf 8707800026287440527368) (lf 7852630117) (lf 7852630117)) (lf 3490135)) (node (node (lf 127005875314855) (lf 11274993736) (lf 127005875314855) (lf 127005875314855)) (node (lf 98531217821732469624815622) (lf 11007123492) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 1067481769849749676) (lf 9445480644649884631060) (lf 1067481769849749676) (lf 1067481769849749676)) (lf 819744752848519196))) (node (node (node (lf 4764917767) (lf 918833290969448500) (lf 4764917767) (lf 4764917767)) (node (lf 167129056133164) (lf 116560312827956) (lf 167129056133164) (lf 167129056133164)) (node (lf 14295916741) (lf 891813891691561016) (lf 14295916741) (lf 14295916741)) (node (lf 9445881521099197104318) (lf 127556503011396) (lf 9445881521099197104318) (lf 9445881521099197104318))) (node (node (lf 114361021595784) (lf 15033172035) (lf 114361021595784) (lf 114361021595784)) (node (lf 1515577) (lf 1130504670667014152) (lf 1515577) (lf 1515577)) (node (lf 6510338079) (lf 6789032397843495747592) (lf 6510338079) (lf 6510338079)) (node (lf 3506479) (lf 9002902928456405270596) (lf 3506479) (lf 3506479))) (node (node (lf 990895282651873428) (lf 9371765731446508404766) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 8523341871) (lf 1071941932995690510) (lf 8523341871) (lf 8523341871)) (node (lf 1892455) (lf 130851279847436) (lf 1892455) (lf 1892455)) (lf 3195235)) (node (node (lf 128105521160359) (lf 1144008871808188460) (lf 128105521160359) (lf 128105521160359)) (node (lf 12101424440460528091144) (lf 16846028880) (lf 12101424440460528091144) (lf 12101424440460528091144)) (node (lf 7986913395) (lf 9003074038853966594068) (lf 7986913395) (lf 7986913395)) (lf 819744752982736926)))) (node (node (node (node (lf 1106053) (lf 98967322124340) (lf 1106053) (lf 1106053)) (node (lf 15772000427) (lf 139649520484396) (lf 15772000427) (lf 15772000427)) (node (lf 130305886871693) (lf 1130512369127571492) (lf 130305886871693) (lf 130305886871693)) (node (lf 65427854778423) (lf 8560181045397803286550) (lf 65427854778423) (lf 65427854778423))) (node (node (lf 9597722763) (lf 1008906383028650038) (lf 9597722763) (lf 9597722763)) (node (lf 64324987412517) (lf 918839882871832640) (lf 64324987412517) (lf 64324987412517)) (node (lf 1835220) (lf 1107993270875504708) (lf 1835220) (lf 1835220)) (node (lf 3482023) (lf 140753058660456) (lf 3482023) (lf 3482023))) (node (node (lf 810733704834072708) (lf 864776894657445916) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 11584834534455200006170) (lf 698140415009931276) (lf 11584834534455200006170) (lf 11584834534455200006170)) (node (lf 17248821469) (lf 127552476479496) (lf 17248821469) (lf 17248821469)) (lf 3506497)) (node (node (lf 352291) (lf 11544100908) (lf 352291) (lf 352291)) (node (lf 1153027620231119024) (lf 1062934734143586324) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 15503777959) (lf 127552879132686) (lf 15503777959) (lf 15503777959)) (lf 3252619))) (node (node (node (lf 872488965) (lf 107213926809644) (lf 872488965) (lf 872488965)) (node (lf 130304007577771) (lf 1144019866924613678) (lf 130304007577771) (lf 130304007577771)) (node (lf 7449698375) (lf 1130517866820010022) (lf 7449698375) (lf 7449698375)) (node (lf 2023657) (lf 135250937036836) (lf 2023657) (lf 2023657))) (node (node (lf 13758472325) (lf 5771952195) (lf 13758472325) (lf 13758472325)) (node (lf 6936804533563976614036) (lf 9371900864724097204300) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 1826971) (lf 1044949473161969744) (lf 1826971) (lf 1826971)) (node (lf 3473693) (lf 6789194543922755797030) (lf 3473693) (lf 3473693))) (node (node (lf 100066162565266) (lf 954848888681562140) (lf 100066162565266) (lf 100066162565266)) (node (lf 9224227824150015983770) (lf 1130533258238197772) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 1990891) (lf 7674728314962298044424) (lf 1990891) (lf 1990891)) (lf 3490125)) (node (node (lf 6641602578041397330052) (lf 100066833006646) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 125908377247941) (lf 1130512368188047382) (lf 125908377247941) (lf 125908377247941)) (node (lf 16040943787) (lf 101165002326036) (lf 16040943787) (lf 16040943787)) (lf 3473791))) (node (node (node (lf 13221601413) (lf 100066497314862) (lf 13221601413) (lf 13221601413)) (node (lf 26941189316623) (lf 9371765743541136310324) (lf 26941189316623) (lf 26941189316623)) (node (lf 5839167571) (lf 936845489918836784) (lf 5839167571) (lf 5839167571)) (node (lf 1711438234930348092) (lf 134152230699056) (lf 1711438234930348092) (lf 1711438234930348092))) (node (node (lf 11879440521) (lf 14227767363) (lf 11879440521) (lf 11879440521)) (node (lf 105015777091751) (lf 1130481580922486792) (lf 105015777091751) (lf 105015777091751)) (node (lf 6241755165) (lf 1071986461069115419) (lf 6241755165) (lf 6241755165)) (node (lf 3211559) (lf 9445615772429915291704) (lf 3211559) (lf 3211559))) (node (node (lf 1302683) (lf 864777994169073694) (lf 1302683) (lf 1302683)) (node (lf 12685058205) (lf 1130500273023090702) (lf 12685058205) (lf 12685058205)) (node (lf 7852564517) (lf 78074720927756) (lf 7852564517) (lf 7852564517)) (lf 3473755)) (node (node (lf 1035927981128999074) (lf 13691584588) (lf 1035927981128999074) (lf 1035927981128999074)) (node (lf 126457193447558) (lf 11811553307) (lf 126457193447558) (lf 126457193447558)) (node (lf 1957999) (lf 9445561709443177447444) (lf 1957999) (lf 1957999)) (lf 954852741669879836))) (node (node (node (lf 10134560903) (lf 1008905283517022260) (lf 10134560903) (lf 10134560903)) (node (lf 11879686313) (lf 139650057355316) (lf 11879686313) (lf 11879686313)) (node (lf 14832803989) (lf 1130533261190987832) (lf 14832803989) (lf 14832803989)) (node (lf 8658083905) (lf 140750642741316) (lf 8658083905) (lf 8658083905))) (node (node (lf 12013723795) (lf 17047249022) (lf 12013723795) (lf 12013723795)) (node (lf 4362543157) (lf 1130512367248523272) (lf 4362543157) (lf 4362543157)) (node (lf 1040479) (lf 7674512142180183867400) (lf 1040479) (lf 1040479)) (node (lf 3162419) (lf 9002947964452679057476) (lf 3162419) (lf 3162419))) (node (node (lf 34636696838159) (lf 918821190503039006) (lf 34636696838159) (lf 34636696838159)) (node (lf 17114341567) (lf 1130485979774369812) (lf 17114341567) (lf 17114341567)) (node (lf 7047274535) (lf 8707601870102859120652) (lf 7047274535) (lf 7047274535)) (lf 3178857)) (node (node (lf 128104984289445) (lf 8264952087519248678956) (lf 128104984289445) (lf 128104984289445)) (node (lf 15772262603) (lf 16846258284) (lf 15772262603) (lf 15772262603)) (node (lf 16577880243) (lf 108861718052886) (lf 16577880243) (lf 16577880243)) (lf 107212987498526)))) (node (node (node (node (lf 1597573) (lf 11275624520) (lf 1597573) (lf 1597573)) (node (lf 59926403964941) (lf 12080021550) (lf 59926403964941) (lf 59926403964941)) (node (lf 130306960629957) (lf 1071946881670430756) (lf 130306960629957) (lf 130306960629957)) (node (lf 16577880247) (lf 8707800033984021921814) (lf 16577880247) (lf 16577880247))) (node (node (lf 7453250302387237781643) (lf 1144014371850010678) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 64325255864357) (lf 116561118134336) (lf 64325255864357) (lf 64325255864357)) (node (lf 778323) (lf 1130517868967493702) (lf 778323) (lf 778323)) (node (lf 3178761) (lf 140753327095916) (lf 3178761) (lf 3178761))) (node (node (lf 7822230220957683957892) (lf 810733700605444124) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 1548443) (lf 738675560435449868) (lf 1548443) (lf 1548443)) (node (lf 876647) (lf 140746616209416) (lf 876647) (lf 876647)) (lf 3195205)) (node (node (lf 1400995) (lf 11274879022) (lf 1400995) (lf 1400995)) (node (lf 581699) (lf 1130538756333289492) (lf 581699) (lf 581699)) (node (lf 1621353597059760200) (lf 140747018862606) (lf 1621353597059760200) (lf 1621353597059760200)) (lf 3187075))) (node (node (node (lf 1409392645) (lf 878307491996762156) (lf 1409392645) (lf 1409392645)) (node (lf 103915728511117) (lf 1008918473160097838) (lf 103915728511117) (lf 103915728511117)) (node (lf 12322920488879407054918) (lf 1130533259983028262) (lf 12322920488879407054918) (lf 12322920488879407054918)) (node (lf 17248985273) (lf 108862791794726) (lf 17248985273) (lf 17248985273))) (node (node (lf 95118293049477) (lf 139651063988296) (lf 95118293049477) (lf 95118293049477)) (node (lf 9002857884217955877012) (lf 14227783764) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 2056395) (lf 1071971070926241872) (lf 2056395) (lf 2056395)) (node (lf 3408159) (lf 8707691961886615994416) (lf 3408159) (lf 3408159))) (node (node (lf 1543675913) (lf 123155772080156) (lf 1543675913) (lf 1543675913)) (node (lf 4362575901) (lf 1130537656284774412) (lf 4362575901) (lf 4362575901)) (node (lf 1990819) (lf 9445615746041636225032) (lf 1990819) (lf 1990819)) (lf 3457359)) (node (node (lf 1368103) (lf 1008906383364194358) (lf 1368103) (lf 1368103)) (node (lf 1026932878448541828) (lf 1130531059885998102) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 7315742765) (lf 127553281785876) (lf 7315742765) (lf 7315742765)) (lf 123158389325859))) (node (node (node (lf 1105927) (lf 13086818350) (lf 1105927) (lf 1105927)) (node (lf 34637770711055) (lf 105565196386356) (lf 34637770711055) (lf 34637770711055)) (node (lf 1089987672217763986) (lf 1062946279485440048) (lf 1089987672217763986) (lf 1089987672217763986)) (node (lf 70927023792239) (lf 108863999754296) (lf 70927023792239) (lf 70927023792239))) (node (node (lf 14026907785) (lf 1144030866671910996) (lf 14026907785) (lf 14026907785)) (node (lf 105015642742935) (lf 10402988040) (lf 105015642742935) (lf 105015642742935)) (node (lf 15101304989) (lf 1130537662727225452) (lf 15101304989) (lf 15101304989)) (node (lf 3326247) (lf 8560226100085774745656) (lf 3326247) (lf 3326247))) (node (node (lf 10478164980977407000588) (lf 7084360459103108497438) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 4362592311) (lf 891797947900542990) (lf 4362592311) (lf 4362592311)) (node (lf 15638241477) (lf 90169349013516) (lf 15638241477) (lf 15638241477)) (lf 3375457)) (node (node (lf 97318121824421) (lf 139649252048982) (lf 97318121824421) (lf 97318121824421)) (node (lf 40136939708425) (lf 16845832248) (lf 40136939708425) (lf 40136939708425)) (node (lf 8523735087) (lf 7674737328758622568468) (lf 8523735087) (lf 8523735087)) (lf 13087506460))) (node (node (node (lf 11208351879) (lf 12080144436) (lf 11208351879) (lf 11208351879)) (node (lf 1466419) (lf 9371810780636921724982) (lf 1466419) (lf 1466419)) (node (lf 121510330671253) (lf 891820488761327684) (lf 121510330671253) (lf 121510330671253)) (node (lf 17249067201) (lf 130855172161606) (lf 17249067201) (lf 17249067201))) (node (node (lf 1946329107) (lf 86871887822876) (lf 1946329107) (lf 1946329107)) (node (lf 106115288719529) (lf 1062934733338279944) (lf 106115288719529) (lf 106115288719529)) (node (lf 15101321375) (lf 6124994647185017716744) (lf 15101321375) (lf 15101321375)) (node (lf 3408183) (lf 9002947965552190685254) (lf 3408183) (lf 3408183))) (node (node (lf 10551960982613777399822) (lf 112160789856286) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 1581121) (lf 738675560972320788) (lf 1581121) (lf 1581121)) (node (lf 7986798663) (lf 8707754992490189996044) (lf 7986798663) (lf 7986798663)) (lf 3342697)) (node (node (lf 101716705222793) (lf 9371765739143089799212) (lf 101716705222793) (lf 101716705222793)) (node (lf 42336231399437) (lf 16509747227) (lf 42336231399437) (lf 42336231399437)) (node (lf 7852679221) (lf 135249997512726) (lf 7852679221) (lf 7852679221)) (lf 86867190505502)))) (node (node (node (node (lf 1597575) (lf 116559508168788) (lf 1597575) (lf 1597575)) (node (lf 59926403915789) (lf 100061329932334) (lf 59926403915789) (lf 59926403915789)) (node (lf 8117504253868195217548) (lf 792724804284579878) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 140204310323383) (lf 9445795897723312766998) (lf 140204310323383) (lf 140204310323383))) (node (node (lf 42334217805837) (lf 107215269314624) (lf 42334217805837) (lf 42334217805837)) (node (lf 93091568025198314593337364) (lf 139650862661696) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 12765570287955020955674) (lf 1130533262130511942) (lf 12765570287955020955674) (lf 12765570287955020955674)) (node (lf 3195149) (lf 140753863966836) (lf 3195149) (lf 3195149))) (node (node (lf 5838725143) (lf 100066027552796) (lf 5838725143) (lf 5838725143)) (node (lf 1564827) (lf 1130500272888872972) (lf 1564827) (lf 1564827)) (node (lf 1925349) (lf 9445525674049088651272) (lf 1925349) (lf 1925349)) (lf 3162439)) (node (node (lf 10773348923200854310916) (lf 1376302) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 1630403) (lf 747682760361295894) (lf 1630403) (lf 1630403)) (node (lf 15638257833) (lf 82473304375316) (lf 15638257833) (lf 15638257833)) (lf 3416479))) (node (node (node (lf 4630683653) (lf 954857689941966892) (lf 4630683653) (lf 4630683653)) (node (lf 6936768500368374268044) (lf 704558) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 12322920488879407022094) (lf 1130538757541249062) (lf 12322920488879407022094) (lf 12322920488879407022094)) (node (lf 2105529) (lf 140748629475366) (lf 2105529) (lf 2105529))) (node (node (lf 1171471) (lf 1008918477656555596) (lf 1171471) (lf 1171471)) (node (lf 31339772698647) (lf 15033172054) (lf 31339772698647) (lf 31339772698647)) (node (lf 6510321749) (lf 1062977065811017832) (lf 6510321749) (lf 6510321749)) (node (lf 3522847) (lf 9445615768031868780592) (lf 3522847) (lf 3522847))) (node (node (lf 153933104447496) (lf 864783498035593246) (lf 153933104447496) (lf 153933104447496)) (node (lf 499765) (lf 698140415144149006) (lf 499765) (lf 499765)) (node (lf 7315726437) (lf 8781541966586139164680) (lf 7315726437) (lf 7315726437)) (lf 3359063)) (node (node (lf 10847144907794593103878) (lf 954868685393788992) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 5839069255) (lf 1098963531296833558) (lf 5839069255) (lf 5839069255)) (node (lf 13429720636300764741676) (lf 135249863294996) (lf 13429720636300764741676) (lf 13429720636300764741676)) (lf 774708756574732316))) (node (node (node (lf 4764803079) (lf 548910) (lf 4764803079) (lf 4764803079)) (node (lf 91277957943850287122169870) (lf 918833285802065972) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 64327135043605) (lf 1130538758212337712) (lf 64327135043605) (lf 64327135043605)) (node (lf 14093884494345342271550) (lf 135252279214136) (lf 14093884494345342271550) (lf 14093884494345342271550))) (node (node (lf 114358739894408) (lf 139646433148995) (lf 114358739894408) (lf 114358739894408)) (node (lf 9076653869361651925142) (lf 1130494775062216712) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1826911) (lf 1130538762373087342) (lf 1826911) (lf 1826911)) (node (lf 3506477) (lf 7674737355146901635140) (lf 3506477) (lf 3506477))) (node (node (lf 103914386137229) (lf 819741998432305182) (lf 103914386137229) (lf 103914386137229)) (node (lf 4228309039) (lf 1044920335231418382) (lf 4228309039) (lf 4228309039)) (node (lf 15906676901) (lf 108861046964236) (lf 15906676901) (lf 15906676901)) (lf 3490145)) (node (node (lf 101716705222823) (lf 810742494416715820) (lf 101716705222823) (lf 101716705222823)) (node (lf 57729796874309) (lf 13288128539) (lf 57729796874309) (lf 57729796874309)) (node (lf 17047609578) (lf 9445624759837960749076) (lf 17047609578) (lf 17047609578)) (lf 878296495940796446))) (node (node (node (lf 13356032135) (lf 878307492667850806) (lf 13356032135) (lf 13356032135)) (node (lf 12282405043) (lf 112162400469046) (lf 12282405043) (lf 12282405043)) (node (lf 47834326425623) (lf 1044942876092203076) (lf 47834326425623) (lf 47834326425623)) (node (lf 3162371) (lf 127557308317776) (lf 3162371) (lf 3162371))) (node (node (lf 46732801187861) (lf 92369446305820) (lf 46732801187861) (lf 46732801187861)) (node (lf 12953526453) (lf 1098963530357309448) (lf 12953526453) (lf 12953526453)) (node (lf 1585320401457348688) (lf 8559964864919107715080) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 3391803) (lf 8781713137456840015942) (lf 3391803) (lf 3391803))) (node (node (lf 855771350710796430) (lf 1144001175227121694) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 11806492703664705601592) (lf 1130504671472320532) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 16577798375) (lf 81373390077966) (lf 16577798375) (lf 16577798375)) (lf 3285391)) (node (node (lf 6789194545579406164104) (lf 918828887084433452) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 59928820162573) (lf 17181925504) (lf 59928820162573) (lf 59928820162573)) (node (lf 16443662517) (lf 9445525681745670045718) (lf 16443662517) (lf 16443662517)) (lf 13087522846))))) (node (node (node (node (node (lf 90119) (lf 107213927809068) (lf 90119) (lf 90119)) (node (lf 8560118009301034107016) (lf 116559775957036) (lf 8560118009301034107016) (lf 8560118009301034107016)) (node (lf 114912724082829) (lf 1130504672546062372) (lf 114912724082829) (lf 114912724082829)) (node (lf 69826975260759) (lf 8560172038198548529174) (lf 69826975260759) (lf 69826975260759))) (node (node (lf 11342520453) (lf 100066497577014) (lf 11342520453) (lf 11342520453)) (node (lf 8929043885775664726162) (lf 123157516910646) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 12618104422856248573974) (lf 1130534361507938372) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 3350935) (lf 129757942218856) (lf 3350935) (lf 3350935))) (node (node (lf 117108525670533) (lf 7527046286976412385308) (lf 117108525670533) (lf 117108525670533)) (node (lf 516147) (lf 698136016963354636) (lf 516147) (lf 516147)) (node (lf 15101321425) (lf 107761266884616) (lf 15101321425) (lf 15101321425)) (lf 3375425)) (node (node (lf 1335331) (lf 918828893258481708) (lf 1335331) (lf 1335331)) (node (lf 9445602264933595545776) (lf 936833944576983060) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 16040911015) (lf 107761669537806) (lf 16040911015) (lf 16040911015)) (lf 3277173))) (node (node (node (lf 1597587) (lf 1597608) (lf 1597587) (lf 1597587)) (node (lf 90673421238059478307602444) (lf 105558888153134) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 7449747527) (lf 891803996086911014) (lf 7449747527) (lf 7449747527)) (node (lf 17249001705) (lf 114360215797796) (lf 17249001705) (lf 17249001705))) (node (node (lf 112710479093899) (lf 1144019866924638272) (lf 112710479093899) (lf 112710479093899)) (node (lf 134702591025317) (lf 17046683720) (lf 134702591025317) (lf 134702591025317)) (node (lf 1827027) (lf 1107994370387132486) (lf 1827027) (lf 1827027)) (node (lf 3375389) (lf 8560172045895129923620) (lf 3375389) (lf 3375389))) (node (node (lf 100615985488007) (lf 9371810766343270563868) (lf 100615985488007) (lf 100615985488007)) (node (lf 1400987) (lf 1044920335097200652) (lf 1400987) (lf 1400987)) (node (lf 1990887) (lf 8707691939896383438856) (lf 1990887) (lf 1990887)) (lf 3391821)) (node (node (lf 99517145063557) (lf 1008905283852566580) (lf 99517145063557) (lf 99517145063557)) (node (lf 97926681079912863791333380) (lf 882790749182656534) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 15906726091) (lf 90169885884436) (lf 15906726091) (lf 15906726091)) (lf 3359103))) (node (node (node (lf 13221568645) (lf 13087637548) (lf 13221568645) (lf 13221568645)) (node (lf 8707709976289488437388) (lf 7527091336166825705524) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 15101206733) (lf 1130511270421233712) (lf 15101206733) (lf 15101206733)) (node (lf 2056427) (lf 127555160834096) (lf 2056427) (lf 2056427))) (node (node (lf 9597722761) (lf 1144026466477916236) (lf 9597722761) (lf 9597722761)) (node (lf 93694038668630720082395158) (lf 137999849668635) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 761941) (lf 1108013062084804712) (lf 761941) (lf 761941)) (node (lf 3309861) (lf 7674728341350577111096) (lf 3309861) (lf 3309861))) (node (node (lf 221203) (lf 774706003098042398) (lf 221203) (lf 221203)) (node (lf 12953559213) (lf 747682759824424974) (lf 12953559213) (lf 12953559213)) (node (lf 7315693637) (lf 9002947931467330224136) (lf 7315693637) (lf 7315693637)) (lf 3359067)) (node (node (lf 127004935774343) (lf 1376328) (lf 127004935774343) (lf 127004935774343)) (node (lf 15436669122) (lf 16845668388) (lf 15436669122) (lf 15436669122)) (node (lf 130307833036972) (lf 8707655917696434176020) (lf 130307833036972) (lf 130307833036972)) (lf 878307490923020316))) (node (node (node (lf 4765048839) (lf 954862087988478004) (lf 4765048839) (lf 4765048839)) (node (lf 167130062790702) (lf 12080300084) (lf 167130062790702) (lf 167130062790702)) (node (lf 16443416787) (lf 1130512370469748792) (lf 16443416787) (lf 16443416787)) (node (lf 9408965512754617893054) (lf 129755526299716) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 1543675923) (lf 15033983072) (lf 1543675923) (lf 1543675923)) (node (lf 35737953558581) (lf 882790748243132424) (lf 35737953558581) (lf 35737953558581)) (node (lf 778327) (lf 81372987424776) (lf 778327) (lf 778327)) (node (lf 3178801) (lf 9445624786226239815748) (lf 3178801) (lf 3178801))) (node (node (lf 990895282651873420) (lf 7527136360068471586846) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 8523341855) (lf 1130534357884059662) (lf 8523341855) (lf 8523341855)) (node (lf 7449944167) (lf 135249326424076) (lf 7449944167) (lf 7449944167)) (lf 3260771)) (node (node (lf 128104447402121) (lf 7084360466799689891884) (lf 128104447402121) (lf 128104447402121)) (node (lf 1663051) (lf 15570526312) (lf 1663051) (lf 1663051)) (node (lf 7852679219) (lf 9445795896623801139220) (lf 7852679219) (lf 7852679219)) (lf 819741998096760862)))) (node (node (node (node (lf 1138821) (lf 107214464679988) (lf 1138821) (lf 1138821)) (node (lf 1053936882281627786) (lf 864790088797028398) (lf 1053936882281627786) (lf 1053936882281627786)) (node (lf 130306155323589) (lf 1044925283906158628) (lf 130306155323589) (lf 130306155323589)) (node (lf 13798732086116386390102) (lf 8707754997987748134934) (lf 13798732086116386390102) (lf 13798732086116386390102))) (node (node (lf 13624254603) (lf 12215148598) (lf 13624254603) (lf 13624254603)) (node (lf 64324987412501) (lf 8265060184905422045248) (lf 64324987412501) (lf 64324987412501)) (node (lf 778333) (lf 1130538759554515012) (lf 778333) (lf 778333)) (node (lf 3514795) (lf 130857722298476) (lf 3514795) (lf 3514795))) (node (node (lf 954848892909928580) (lf 10469359644) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 1564861) (lf 1130485979237498892) (lf 1564861) (lf 1564861)) (node (lf 17248821457) (lf 129751499767816) (lf 17248821457) (lf 17248821457)) (lf 3522881)) (node (node (lf 417827) (lf 1144008874627416108) (lf 417827) (lf 417827)) (node (lf 1153027620096901296) (lf 1130533258775068692) (lf 1153027620096901296) (lf 1153027620096901296)) (node (lf 9076870068535266164902) (lf 129751902421006) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 3277175))) (node (node (node (lf 1409359877) (lf 810742501865848876) (lf 1409359877) (lf 1409359877)) (node (lf 103915728511141) (lf 112155286896686) (lf 103915728511141) (lf 103915728511141)) (node (lf 5033746447) (lf 1044926383417786406) (lf 5033746447) (lf 5033746447)) (node (lf 2023609) (lf 140748495257636) (lf 2023609) (lf 2023609))) (node (node (lf 11611119757) (lf 13086933064) (lf 11611119757) (lf 11611119757)) (node (lf 9002857885867424759972) (lf 13690912844) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 1728715) (lf 1130531063778312272) (lf 1728715) (lf 1728715)) (node (lf 3490077) (lf 9445525690541763067942) (lf 3490077) (lf 3490077))) (node (node (lf 100065692762246) (lf 116558702215196) (lf 100065692762246) (lf 100065692762246)) (node (lf 1548349) (lf 1071941932861472780) (lf 1548349) (lf 1548349)) (node (lf 1925315) (lf 8560172030501967134728) (lf 1925315) (lf 1925315)) (lf 3539277)) (node (node (lf 8412490009117514285188) (lf 918834390816620598) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 125907840311429) (lf 936833944711200790) (lf 125907840311429) (lf 125907840311429)) (node (lf 9224444023324234301610) (lf 107762072190996) (lf 9224444023324234301610) (lf 9224444023324234301610)) (lf 3506559))) (node (node (node (lf 11074183301) (lf 105564055535662) (lf 11074183301) (lf 11074183301)) (node (lf 61026184060967) (lf 7822284277342989189172) (lf 61026184060967) (lf 61026184060967)) (node (lf 7718232147) (lf 1130517867491098672) (lf 7718232147) (lf 7718232147)) (node (lf 1711438234393477180) (lf 135251742343216) (lf 1711438234393477180) (lf 1711438234393477180))) (node (node (lf 14026924169) (lf 14228676692) (lf 14026924169) (lf 14026924169)) (node (lf 101717107859607) (lf 698139315229851656) (lf 101717107859607) (lf 101717107859607)) (node (lf 761885) (lf 1071986464089030764) (lf 761885) (lf 761885)) (node (lf 3227943) (lf 8560181064089500958776) (lf 3227943) (lf 3227943))) (node (node (lf 1269907) (lf 86867190333470) (lf 1269907) (lf 1269907)) (node (lf 12684992669) (lf 1130504671069667342) (lf 12684992669) (lf 12684992669)) (node (lf 6778560549) (lf 8707502790911056789516) (lf 6778560549) (lf 6778560549)) (lf 3490139)) (node (node (lf 1035920284480454790) (lf 14228455508) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 126457193447558) (lf 11812429872) (lf 126457193447558) (lf 126457193447558)) (node (lf 8523735147) (lf 7305793440084505690132) (lf 8523735147) (lf 8523735147)) (lf 85767678877724))) (node (node (node (lf 11208302727) (lf 1008913530995081268) (lf 11208302727) (lf 11208302727)) (node (lf 12953460909) (lf 7527136373262611120182) (lf 12953460909) (lf 12953460909)) (node (lf 16443416773) (lf 1130534360702631992) (lf 16443416773) (lf 16443416773)) (node (lf 70927023611969) (lf 114362497499206) (lf 70927023611969) (lf 70927023611969))) (node (node (lf 14161207443) (lf 756691609286066204) (lf 14161207443) (lf 14161207443)) (node (lf 106115288719541) (lf 936833943771676680) (lf 106115288719541) (lf 106115288719541)) (node (lf 778271) (lf 8559955857719852957704) (lf 778271) (lf 778271)) (node (lf 3375413) (lf 9445669822222513602628) (lf 3375413) (lf 3375413))) (node (node (lf 10551816850382935736334) (lf 86867190546462) (lf 10551816850382935736334) (lf 10551816850382935736334)) (node (lf 12819292319) (lf 9932333076) (lf 12819292319) (lf 12819292319)) (node (lf 7986864231) (lf 7305739392490930634764) (lf 7986864231) (lf 7986864231)) (lf 3211625)) (node (node (lf 101716168319113) (lf 98967589650476) (lf 101716168319113) (lf 101716168319113)) (node (lf 13758980235) (lf 15973179502) (lf 13758980235) (lf 13758980235)) (node (lf 16309182643) (lf 114359276273686) (lf 16309182643) (lf 16309182643)) (lf 918821190502998046)))) (node (node (node (node (lf 1138823) (lf 11274879043) (lf 1138823) (lf 1138823)) (node (lf 26941055082509) (lf 864791188308672558) (lf 26941055082509) (lf 26941055082509)) (node (lf 121509793800333) (lf 1098968479434702884) (lf 121509793800333) (lf 121509793800333)) (node (lf 17114783927) (lf 8781587010278994346006) (lf 17114783927) (lf 17114783927))) (node (node (lf 1155085) (lf 107215269199936) (lf 1155085) (lf 1155085)) (node (lf 64325255864341) (lf 12885606464) (lf 64325255864341) (lf 64325255864341)) (node (lf 778315) (lf 1044943975603830854) (lf 778315) (lf 778315)) (node (lf 3211529) (lf 135255903092846) (lf 3211529) (lf 3211529))) (node (node (lf 954862087519248516) (lf 98966515908636) (lf 954862087519248516) (lf 954862087519248516)) (node (lf 2056381) (lf 1130493675819008012) (lf 2056381) (lf 2056381)) (node (lf 942187) (lf 7305649318299359805448) (lf 942187) (lf 942187)) (lf 3227973)) (node (node (lf 1466531) (lf 112161460944942) (lf 1466531) (lf 1466531)) (node (lf 614467) (lf 10403102742) (lf 614467) (lf 614467)) (node (lf 1621353597059760200) (lf 8781388847497343172622) (lf 1621353597059760200) (lf 1621353597059760200)) (lf 3219847))) (node (node (node (lf 2483134469) (lf 107213927022636) (lf 2483134469) (lf 2483134469)) (node (lf 130304812916909) (lf 13690830894) (lf 130304812916909) (lf 130304812916909)) (node (lf 12322848423588385046542) (lf 1071947981182058534) (lf 12322848423588385046542) (lf 12322848423588385046542)) (node (lf 2007273) (lf 129753513033766) (lf 2007273) (lf 2007273))) (node (node (lf 112710479093893) (lf 954875282128011340) (lf 112710479093893) (lf 112710479093893)) (node (lf 9002857885867424645268) (lf 1144030862041071700) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 1663131) (lf 1130534362313244752) (lf 1663131) (lf 1663131)) (node (lf 3440927) (lf 9002839867066505691184) (lf 3440927) (lf 3440927))) (node (node (lf 3825393685) (lf 139648446742556) (lf 3825393685) (lf 3825393685)) (node (lf 532541) (lf 1107970729880502284) (lf 532541) (lf 532541)) (node (lf 1597603) (lf 7674737322161552801800) (lf 1597603) (lf 1597603)) (lf 3375445)) (node (node (lf 56628540203047) (lf 12215189558) (lf 56628540203047) (lf 56628540203047)) (node (lf 1026937276495052932) (lf 1130533258909286422) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 7315693645) (lf 129752305074196) (lf 7315693645) (lf 7315693645)) (lf 711654507528044572))) (node (node (node (lf 1006706695) (lf 112163272884270) (lf 1006706695) (lf 1006706695)) (node (lf 61026049777679) (lf 9371810779537410097204) (lf 61026049777679) (lf 61026049777679)) (node (lf 1744981) (lf 1130533260654116912) (lf 1744981) (lf 1744981)) (node (lf 14093889002893308969022) (lf 114361557975096) (lf 14093889002893308969022) (lf 14093889002893308969022))) (node (node (lf 14027202701) (lf 704579) (lf 14027202701) (lf 14027202701)) (node (lf 135801968320663) (lf 16845438984) (lf 135801968320663) (lf 135801968320663)) (node (lf 14832804045) (lf 1153051255569743899) (lf 14832804045) (lf 14832804045)) (node (lf 3375405) (lf 8707800052675719594040) (lf 3375405) (lf 3375405))) (node (node (lf 10478164998020038606868) (lf 7527082316872943042590) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 4362592303) (lf 1130512367651176462) (lf 4362592303) (lf 4362592303)) (node (lf 15638241445) (lf 96766418878476) (lf 15638241445) (lf 15638241445)) (lf 3408225)) (node (node (lf 101716168335525) (lf 15033761888) (lf 101716168335525) (lf 101716168335525)) (node (lf 57729796874311) (lf 13153894427) (lf 57729796874311) (lf 57729796874311)) (node (lf 139654017663206) (lf 8560181044298291658772) (lf 139654017663206) (lf 139654017663206)) (lf 1144000075715338268))) (node (node (node (lf 13355835527) (lf 13087703092) (lf 13355835527) (lf 13355835527)) (node (lf 3691421747) (lf 100061330079798) (lf 3691421747) (lf 3691421747)) (node (lf 134704470204565) (lf 1130512371275055172) (lf 134704470204565) (lf 134704470204565)) (node (lf 141304358772929) (lf 134153707094086) (lf 141304358772929) (lf 141304358772929))) (node (node (lf 3557007381) (lf 810740302372831260) (lf 3557007381) (lf 3557007381)) (node (lf 12953526455) (lf 1130533257969762312) (lf 12953526455) (lf 12953526455)) (node (lf 17114587295) (lf 7231799291609604079624) (lf 17114587295) (lf 17114587295)) (node (lf 3424567) (lf 9445669823322025230406) (lf 3424567) (lf 3424567))) (node (node (lf 86441664369572064459407374) (lf 116558836432926) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 70922862534705) (lf 1130493676355878932) (lf 70922862534705) (lf 70922862534705)) (node (lf 7986798631) (lf 8781541968785162420236) (lf 7986798631) (lf 7986798631)) (lf 3195245)) (node (node (lf 128105521225897) (lf 864785692227010604) (lf 128105521225897) (lf 128105521225897)) (node (lf 59928551710733) (lf 16510050422) (lf 59928551710733) (lf 59928551710733)) (node (lf 7852564533) (lf 140747555733526) (lf 7852564533) (lf 7852564533)) (lf 1008893184392585246)))) (node (node (node (node (lf 1204363) (lf 116561320149076) (lf 1204363) (lf 1204363)) (node (lf 90673421238059478307651620) (lf 1008906378532012078) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 8707800064226900869260) (lf 1130500274633703462) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 1144050111280365750) (lf 96768029491236) (lf 1144050111280365750) (lf 1144050111280365750))) (node (node (lf 9887797121270128132100) (lf 1008911880586788928) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 101716973740197) (lf 13690830920) (lf 101716973740197) (lf 101716973740197)) (node (lf 1827037) (lf 1071965573368102982) (lf 1827037) (lf 1827037)) (node (lf 3244301) (lf 140753998184566) (lf 3244301) (lf 3244301))) (node (node (lf 5838921751) (lf 9371765730346996776988) (lf 5838921751) (lf 5838921751)) (node (lf 2056383) (lf 828747552983023628) (lf 2056383) (lf 2056383)) (node (lf 1990885) (lf 7231952413996934955016) (lf 1990885) (lf 1990885)) (lf 3293511)) (node (node (lf 10773348927598900822020) (lf 139649252048942) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 1663171) (lf 1130494776001740822) (lf 1663171) (lf 1663171)) (node (lf 15638241449) (lf 7231799298206673846292) (lf 15638241449) (lf 15638241449)) (lf 3441021))) (node (node (node (lf 4630814725) (lf 1008900885470511148) (lf 4630814725) (lf 4630814725)) (node (lf 8707709976289488486564) (lf 15033172014) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 1712209) (lf 1153012772662198299) (lf 1712209) (lf 1712209)) (node (lf 1908921) (lf 101166881374256) (lf 1908921) (lf 1908921))) (node (node (lf 3154370575) (lf 1008918479804039244) (lf 3154370575) (lf 3154370575)) (node (lf 65424767508519) (lf 17046683734) (lf 65424767508519) (lf 65424767508519)) (node (lf 6510321741) (lf 1130533264412213352) (lf 6510321741) (lf 6510321741)) (node (lf 3178789) (lf 8560181059691454447664) (lf 3178789) (lf 3178789))) (node (node (lf 153935386165268) (lf 92369580523550) (lf 153935386165268) (lf 153935386165268)) (node (lf 4094009373) (lf 1130485979371716622) (lf 4094009373) (lf 4094009373)) (node (lf 7852597349) (lf 9002902895471056437256) (lf 7852597349) (lf 7852597349)) (lf 3408215)) (node (node (lf 10847144912192639614982) (lf 105564391260224) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 6912925767) (lf 1130537656955863062) (lf 6912925767) (lf 6912925767)) (node (lf 130307497500845) (lf 140747421515796) (lf 130307497500845) (lf 130307497500845)) (lf 107212853067804))) (node (node (node (lf 2617368583) (lf 1597486) (lf 2617368583) (lf 2617368583)) (node (lf 91277957943849737030778894) (lf 8265060178308352278580) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 12544308438262509879364) (lf 1153018270220419099) (lf 12544308438262509879364) (lf 12544308438262509879364)) (node (lf 9445881521099734106334) (lf 140749837434936) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 936845489046913160) (lf 139651063988310) (lf 936845489046913160) (lf 936845489046913160)) (node (lf 9076626847213796245654) (lf 792718755695558664) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 6510338135) (lf 1153059509289091182) (lf 6510338135) (lf 6510338135)) (node (lf 3522861) (lf 8560181070686570725444) (lf 3522861) (lf 3522861))) (node (node (lf 121506572181645) (lf 7527091324072197799966) (lf 121506572181645) (lf 121506572181645)) (node (lf 4228309023) (lf 1130531059349127182) (lf 4228309023) (lf 4228309023)) (node (lf 16443547845) (lf 114358605185036) (lf 16443547845) (lf 16443547845)) (lf 3514795)) (node (node (lf 97318121824393) (lf 918828887084220460) (lf 97318121824393) (lf 97318121824393)) (node (lf 44535120437257) (lf 13288824902) (lf 44535120437257) (lf 44535120437257)) (node (lf 17047609574) (lf 8560226080294565445652) (lf 17047609574) (lf 17047609574)) (lf 89620801241118))) (node (node (node (lf 7305658333200028598407) (lf 107214598111286) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 12148170899) (lf 116560447045686) (lf 12148170899) (lf 12148170899)) (node (lf 65426780905495) (lf 1130531062973005892) (lf 65426780905495) (lf 65426780905495)) (node (lf 3187075) (lf 129756331606096) (lf 3187075) (lf 3187075))) (node (node (lf 99516339626131) (lf 954855490448949276) (lf 99516339626131) (lf 99516339626131)) (node (lf 12416622761) (lf 1130537656016338952) (lf 12416622761) (lf 12416622761)) (node (lf 1585337444088922204) (lf 8707538817509052563464) (lf 1585337444088922204) (lf 1585337444088922204)) (node (lf 3473723) (lf 9445777915210640457808) (lf 3473723) (lf 3473723))) (node (node (lf 999886538786652302) (lf 123155906297886) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 11806492703664705601584) (lf 882790749048438804) (lf 11806492703664705601584) (lf 11806492703664705601584)) (node (lf 15638257863) (lf 82472901722126) (lf 15638257863) (lf 15638257863)) (lf 3482023)) (node (node (lf 8560118009301034123428) (lf 11543314476) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 59928551661581) (lf 747687708499165220) (lf 59928551661581) (lf 59928551661581)) (node (lf 16443547829) (lf 7305739397988488773654) (lf 16443547829) (lf 16443547829)) (lf 1144003926154002462))))) (node (node (node (node (node (lf 548875) (lf 11275624494) (lf 548875) (lf 548875)) (node (lf 3154485291) (lf 11543429164) (lf 3154485291) (lf 3154485291)) (node (lf 130305886871749) (lf 882795697320525860) (lf 130305886871749) (lf 130305886871749)) (node (lf 69826975162455) (lf 8707745990788493377558) (lf 69826975162455) (lf 69826975162455))) (node (node (lf 92368171745412) (lf 100061330038838) (lf 92368171745412) (lf 92368171745412)) (node (lf 1482805) (lf 139650191573046) (lf 1482805) (lf 1482805)) (node (lf 103367511432038389123694614) (lf 1098986071620747332) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 3416479) (lf 130857453863016) (lf 3416479) (lf 3416479))) (node (node (lf 117110136348821) (lf 94568469331996) (lf 117110136348821) (lf 117110136348821)) (node (lf 516123) (lf 698139315498287116) (lf 516123) (lf 516123)) (node (lf 17248821471) (lf 108860778528776) (lf 17248821471) (lf 17248821471)) (lf 3408193)) (node (node (lf 303139) (lf 954857690277511212) (lf 303139) (lf 303139)) (node (lf 1153027620231151800) (lf 1130517865612050452) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 16577781959) (lf 108861181181966) (lf 16577781959) (lf 16577781959)) (lf 3342709))) (node (node (node (lf 7158066364012550996100) (lf 139649252352126) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 97318390292645) (lf 1008911876090232878) (lf 97318390292645) (lf 97318390292645)) (node (lf 5436399631) (lf 1130512369261789222) (lf 5436399631) (lf 5436399631)) (node (lf 2105591) (lf 129753378816036) (lf 2105591) (lf 2105591))) (node (node (lf 10537246853) (lf 112163272884296) (lf 10537246853) (lf 10537246853)) (node (lf 103915996881045) (lf 954875276960628812) (lf 103915996881045) (lf 103915996881045)) (node (lf 1827019) (lf 1130538759688732742) (lf 1827019) (lf 1827019)) (node (lf 3391773) (lf 8560181053094384680996) (lf 3391773) (lf 3391773))) (node (node (lf 819742003734659206) (lf 10469572636) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 2056363) (lf 1130531059214909452) (lf 2056363) (lf 2056363)) (node (lf 1892547) (lf 9445561702846107680776) (lf 1892547) (lf 1892547)) (lf 3440973)) (node (node (lf 99517413499013) (lf 12080971828) (lf 99517413499013) (lf 99517413499013)) (node (lf 97926681115941660810297348) (lf 1130511268676403222) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 15906726059) (lf 91269397528596) (lf 15906726059) (lf 15906726059)) (lf 3383707))) (node (node (node (lf 10000375941) (lf 1144008874291871788) (lf 10000375941) (lf 10000375941)) (node (lf 26941189349415) (lf 819754093999734836) (lf 26941189349415) (lf 26941189349415)) (node (lf 15034097868) (lf 891809493645049904) (lf 15034097868) (lf 15034097868)) (node (lf 8658002029) (lf 129754184122416) (lf 8658002029) (lf 8658002029))) (node (node (lf 11879440525) (lf 1144026463994478659) (lf 11879440525) (lf 11879440525)) (node (lf 93696104730989123407855638) (lf 138005084799003) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 6241820701) (lf 1130538761970434152) (lf 6241820701) (lf 6241820701)) (node (lf 3326245) (lf 8560172056890246201400) (lf 3326245) (lf 3326245))) (node (node (lf 221195) (lf 94568603549726) (lf 221195) (lf 221195)) (node (lf 12953559197) (lf 1130494775464869902) (lf 12953559197) (lf 12953559197)) (node (lf 7315693605) (lf 9445669789237164769288) (lf 7315693605) (lf 7315693605)) (lf 3391835)) (node (node (lf 127005875298439) (lf 139649252048968) (lf 127005875298439) (lf 127005875298439)) (node (lf 13356253318) (lf 11141341222) (lf 13356253318) (lf 13356253318)) (node (lf 1067481769849749676) (lf 7674674278363839266836) (lf 1067481769849749676) (lf 1067481769849749676)) (lf 85766739353628))) (node (node (node (lf 79187223900077411688054791) (lf 98961818288163) (lf 79187223900077411688054791) (lf 79187223900077411688054791)) (node (lf 167130062790700) (lf 1144013269855027252) (lf 167130062790700) (lf 167130062790700)) (node (lf 14295916693) (lf 1130517868027969592) (lf 14295916693) (lf 14295916693)) (node (lf 2105473) (lf 130855037943876) (lf 2105473) (lf 2105473))) (node (node (lf 10134659219) (lf 17046986878) (lf 10134659219) (lf 10134659219)) (node (lf 3825655861) (lf 1130511267736879112) (lf 3825655861) (lf 3825655861)) (node (lf 8523604055) (lf 7231790284410349322248) (lf 8523604055) (lf 8523604055)) (node (lf 3211569) (lf 8560226106682844512324) (lf 3211569) (lf 3211569))) (node (node (lf 8117414155484147122316) (lf 864777995645616158) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 12953575607) (lf 1098963530759962638) (lf 12953575607) (lf 12953575607)) (node (lf 7986815079) (lf 140746884644876) (lf 7986815079) (lf 7986815079)) (lf 3309923)) (node (node (lf 101716705222821) (lf 7527082324569524437036) (lf 101716705222821) (lf 101716705222821)) (node (lf 630859) (lf 16846225512) (lf 630859) (lf 630859)) (node (lf 16443662547) (lf 101165136543766) (lf 16443662547) (lf 16443662547)) (lf 864777994370547742)))) (node (node (node (node (lf 1204357) (lf 100066833752118) (lf 1204357) (lf 1204357)) (node (lf 1417261) (lf 98960878764078) (lf 1417261) (lf 1417261)) (node (lf 114912724033677) (lf 1062939682415673380) (lf 114912724033677) (lf 114912724033677)) (node (lf 13798700558169410289718) (lf 8781541974282720559126) (lf 13798700558169410289718) (lf 13798700558169410289718))) (node (node (lf 11476787339) (lf 12214362166) (lf 11476787339) (lf 11476787339)) (node (lf 33538930286629) (lf 112163071557696) (lf 33538930286629) (lf 33538930286629)) (node (lf 761939) (lf 1153059506470518852) (lf 761939) (lf 761939)) (node (lf 3547567) (lf 134156257230956) (lf 3547567) (lf 3547567))) (node (node (lf 954862087519248530) (lf 1144000075715166236) (lf 954862087519248530) (lf 954862087519248530)) (node (lf 1548467) (lf 10403020812) (lf 1548467) (lf 1548467)) (node (lf 1153045214564942032) (lf 130851011411976) (lf 1153045214564942032) (lf 1153045214564942032)) (lf 3547567)) (node (node (lf 1351843) (lf 100066832859182) (lf 1351843) (lf 1351843)) (node (lf 1597507) (lf 1130534358286712852) (lf 1597507) (lf 1597507)) (node (lf 1908841) (lf 130851414065166) (lf 1908841) (lf 1908841)) (lf 3342711))) (node (node (node (lf 2483101701) (lf 810742495423397932) (lf 2483101701) (lf 2483101701)) (node (lf 97318390243469) (lf 589870) (lf 97318390243469) (lf 97318390243469)) (node (lf 7449862215) (lf 1130531060959739942) (lf 7449862215) (lf 7449862215)) (node (lf 17248985321) (lf 96768163708966) (lf 17248985321) (lf 17248985321))) (node (node (lf 13758603405) (lf 1597512) (lf 13758603405) (lf 13758603405)) (node (lf 9002857885867424759956) (lf 123158993305676) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 2056403) (lf 1062963871671484496) (lf 2056403) (lf 2056403)) (node (lf 3522845) (lf 8707691956389057855526) (lf 3522845) (lf 3522845))) (node (node (lf 100066162565254) (lf 10469687324) (lf 100066162565254) (lf 100066162565254)) (node (lf 4362575925) (lf 1130534357749841932) (lf 4362575925) (lf 4362575925)) (node (lf 1925283) (lf 8707745983091911983112) (lf 1925283) (lf 1925283)) (lf 3359055)) (node (node (lf 8412526037914533249156) (lf 954863187835650102) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 1026937276964839618) (lf 1130517865746268182) (lf 1026937276964839618) (lf 1026937276964839618)) (node (lf 1941613) (lf 108861583835156) (lf 1941613) (lf 1941613)) (lf 3539327))) (node (node (node (lf 13221666949) (lf 107215269134382) (lf 13221666949) (lf 13221666949)) (node (lf 61026184060943) (lf 864790090273521716) (lf 61026184060943) (lf 61026184060943)) (node (lf 14295916691) (lf 1044931880975925296) (lf 14295916691) (lf 14295916691)) (node (lf 1711431637323710524) (lf 140749300564016) (lf 1711431637323710524) (lf 1711431637323710524))) (node (node (lf 14027202703) (lf 1144030864524427348) (lf 14027202703) (lf 14027202703)) (node (lf 135802102669463) (lf 1130484879457419272) (lf 135802102669463) (lf 135802102669463)) (node (lf 15101305045) (lf 1130534364192292972) (lf 15101305045) (lf 15101305045)) (node (lf 3260711) (lf 8707755016679445807160) (lf 3260711) (lf 3260711))) (node (node (lf 1269899) (lf 10603577374) (lf 1269899) (lf 1269899)) (node (lf 864795044384964764) (lf 882790748645785614) (lf 864795044384964764) (lf 864795044384964764)) (node (lf 15906709733) (lf 5534689831825006821388) (lf 15906709733) (lf 15906709733)) (lf 3539291)) (node (node (lf 8486322021408760414342) (lf 123156577386582) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 44535120453701) (lf 16845766704) (lf 44535120453701) (lf 44535120453701)) (node (lf 69826438324271) (lf 7674728321559367811092) (lf 69826438324271) (lf 69826438324271)) (lf 10940022812))) (node (node (node (lf 13355786375) (lf 12080021539) (lf 13355786375) (lf 13355786375)) (node (lf 12953460905) (lf 864791189785149494) (lf 12953460905) (lf 12953460905)) (node (lf 14295802005) (lf 1130537659237564472) (lf 14295802005) (lf 14295802005)) (node (lf 8657838145) (lf 127556637229126) (lf 8657838145) (lf 8657838145))) (node (node (lf 7748434236364146507923) (lf 711654506118758428) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 101717107974313) (lf 1130517864806744072) (lf 101717107974313) (lf 101717107974313)) (node (lf 8523603999) (lf 9445399573259522048008) (lf 8523603999) (lf 8523603999)) (node (lf 3424565) (lf 8560226107782356140102) (lf 3424565) (lf 3424565))) (node (node (lf 10551960965571011592206) (lf 10603790366) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 17114325175) (lf 10403086356) (lf 17114325175) (lf 17114325175)) (node (lf 7449927751) (lf 8707691942095406694412) (lf 7449927751) (lf 7449927751)) (lf 3228009)) (node (node (lf 128105521160357) (lf 9371756731943835041836) (lf 128105521160357) (lf 128105521160357)) (node (lf 1053954476615417994) (lf 16846274670) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 9224480056519836713138) (lf 129752439291926) (lf 9224480056519836713138) (lf 9224480056519836713138)) (lf 954852741804097566)))) (node (node (node (node (lf 1204359) (lf 13087604808) (lf 1204359) (lf 1204359)) (node (lf 59926672416805) (lf 100060390408238) (lf 59926672416805) (lf 59926672416805)) (node (lf 130305886822541) (lf 1130537657895387172) (lf 130305886822541) (lf 130305886822541)) (node (lf 16577781943) (lf 8707908120375079010326) (lf 16577781943) (lf 16577781943))) (node (node (lf 42333143932939) (lf 918841539252813888) (lf 42333143932939) (lf 42333143932939)) (node (lf 64324987297813) (lf 123158187999296) (lf 64324987297813) (lf 64324987297813)) (node (lf 778267) (lf 1130531063107223622) (lf 778267) (lf 778267)) (node (lf 3293449) (lf 140753461313646) (lf 3293449) (lf 3293449))) (node (node (lf 1237015) (lf 9371756723147742019612) (lf 1237015) (lf 1237015)) (node (lf 1564851) (lf 747682759690207244) (lf 1564851) (lf 1564851)) (node (lf 106994141370981130044981282) (lf 7305658325498614562824) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3293509)) (node (node (lf 1351717) (lf 11274993710) (lf 1351717) (lf 1351717)) (node (lf 680003) (lf 16845553686) (lf 680003) (lf 680003)) (node (lf 197919140266056) (lf 8707754993589701623822) (lf 197919140266056) (lf 197919140266056)) (lf 3375485))) (node (node (node (lf 4630618117) (lf 918828892922937388) (lf 4630618117) (lf 4630618117)) (node (lf 130304007577741) (lf 1144026463994478638) (lf 130304007577741) (lf 130304007577741)) (node (lf 12322920481182422974478) (lf 1130534359494672422) (lf 12322920481182422974478) (lf 12322920481182422974478)) (node (lf 2007225) (lf 130853024677926) (lf 2007225) (lf 2007225))) (node (node (lf 112711552966797) (lf 112155958018083) (lf 112711552966797) (lf 112711552966797)) (node (lf 1499191) (lf 123159530176596) (lf 1499191) (lf 1499191)) (node (lf 9224371956932425629850) (lf 1130537660848177232) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 3473695) (lf 9076626843361478115376) (lf 3473695) (lf 3473695))) (node (node (lf 3825393673) (lf 92369580310558) (lf 3825393673) (lf 3825393673)) (node (lf 4094074925) (lf 1130538755796418572) (lf 4094074925) (lf 4094074925)) (node (lf 8929278100447367282850) (lf 8560181037701221892104) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3391829)) (node (node (lf 56628003266567) (lf 1144014372185554998) (lf 56628003266567) (lf 56628003266567)) (node (lf 8412670172895966150788) (lf 1071941933532561430) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 7315693613) (lf 130851816718356) (lf 7315693613) (lf 7315693613)) (lf 92369916755996))) (node (node (node (lf 1543577607) (lf 123156241842222) (lf 1543577607) (lf 1543577607)) (node (lf 91276186993368266130636814) (lf 12080185396) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 64327135158341) (lf 1071953478740197424) (lf 64327135158341) (lf 64327135158341)) (node (lf 14093889002893308837950) (lf 129754720993336) (lf 14093889002893308837950) (lf 14093889002893308837950))) (node (node (lf 14027202697) (lf 1597526) (lf 14027202697) (lf 14027202697)) (node (lf 7010591510958326464662) (lf 738675560167014408) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 14832803997) (lf 1099009161364930670) (lf 14832803997) (lf 14832803997)) (node (lf 3391789) (lf 8707908139066776682552) (lf 3391789) (lf 3391789))) (node (node (lf 10478164998020038606860) (lf 8264952079822667284510) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 4362592287) (lf 936833944174329870) (lf 4362592287) (lf 4362592287)) (node (lf 16443613413) (lf 101164465455116) (lf 16443613413) (lf 16443613413)) (lf 3440993)) (node (node (lf 92919941079177) (lf 1144037461929738336) (lf 92919941079177) (lf 92919941079177)) (node (lf 44535120453641) (lf 13154607172) (lf 44535120453641) (lf 44535120453641)) (node (lf 139654017663206) (lf 8707754996888236507156) (lf 139654017663206) (lf 139654017663206)) (lf 107213659291678))) (node (node (node (lf 11208417415) (lf 1144013272338382900) (lf 11208417415) (lf 11208417415)) (node (lf 7717969971) (lf 12214403126) (lf 7717969971) (lf 7717969971)) (node (lf 9003002017000365523092) (lf 936856485035114564) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 17248821441) (lf 135253218738246) (lf 17248821441) (lf 17248821441))) (node (node (lf 5704491029) (lf 819747501627588636) (lf 5704491029) (lf 5704491029)) (node (lf 12416639145) (lf 1071941932593037320) (lf 12416639145) (lf 12416639145)) (node (lf 1843297) (lf 7305586267904576503816) (lf 1843297) (lf 1843297)) (node (lf 3473719) (lf 8707908146763358076998) (lf 3473719) (lf 3473719))) (node (node (lf 105014031999119) (lf 1008893184392740894) (lf 105014031999119) (lf 105014031999119)) (node (lf 11806208975238779568176) (lf 747682760227078164) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 6912794663) (lf 8707908114877520871436) (lf 6912794663) (lf 6912794663)) (lf 3244397)) (node (node (lf 128104984289417) (lf 8265006130714777223212) (lf 128104984289417) (lf 128104984289417)) (node (lf 59928820162629) (lf 16846340214) (lf 59928820162629) (lf 59928820162629)) (node (lf 7852433461) (lf 7305658333195195957270) (lf 7852433461) (lf 7852433461)) (lf 10940039198)))) (node (node (node (node (lf 1335435) (lf 11275624534) (lf 1335435) (lf 1335435)) (node (lf 90673421184014633310388236) (lf 12214255662) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 8707854109071898132620) (lf 1130504672680280102) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 17249001717) (lf 101166076067876) (lf 17249001717) (lf 17249001717))) (node (node (lf 10537246859) (lf 12886237248) (lf 10537246859) (lf 10537246859)) (node (lf 99517816152213) (lf 14227767368) (lf 99517816152213) (lf 99517816152213)) (node (lf 1810635) (lf 1130534361642156102) (lf 1810635) (lf 1810635)) (node (lf 3293453) (lf 6789194542823244169252) (lf 3293453) (lf 3293453))) (node (node (lf 47832446984211) (lf 7822284264148849655836) (lf 47832446984211) (lf 47832446984211)) (node (lf 1466539) (lf 882790748511567884) (lf 1466539) (lf 1466539)) (node (lf 1876163) (lf 7305739390291907379208) (lf 1876163) (lf 1876163)) (lf 3342663)) (node (node (lf 88255274414894044026257412) (lf 819754099502661684) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 1728707) (lf 1130500273559961622) (lf 1728707) (lf 1728707)) (node (lf 128108541542568) (lf 7674521155976508391444) (lf 128108541542568) (lf 128108541542568)) (lf 3473789))) (node (node (node (lf 9463472261) (lf 1008913530458210348) (lf 9463472261) (lf 9463472261)) (node (lf 8707655931444491223180) (lf 1144037459110920238) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 5436448841) (lf 828759092217905179) (lf 5436448841) (lf 5436448841)) (node (lf 1153056760913526968) (lf 107763951239216) (lf 1153056760913526968) (lf 1153056760913526968))) (node (node (lf 10671480971) (lf 13691543628) (lf 10671480971) (lf 10671480971)) (node (lf 65424767508503) (lf 139653010145376) (lf 65424767508503) (lf 65424767508503)) (node (lf 794717) (lf 1071984265065775208) (lf 794717) (lf 794717)) (node (lf 3195173) (lf 8781541988576371720240) (lf 3195173) (lf 3195173))) (node (node (lf 1269787) (lf 11275583518) (lf 1269787) (lf 1269787)) (node (lf 499757) (lf 10403037198) (lf 499757) (lf 499757)) (node (lf 7047258181) (lf 9445624753240890982408) (lf 7047258181) (lf 7047258181)) (lf 3424599)) (node (node (lf 88859811120685952352403462) (lf 1008911880922333248) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 5839052807) (lf 1107970730551590934) (lf 5839052807) (lf 5839052807)) (node (lf 130307833233612) (lf 6493992585651732906004) (lf 130307833233612) (lf 130307833233612)) (lf 810733698323603484))) (node (node (node (lf 4764852231) (lf 139648916504622) (lf 4764852231) (lf 4764852231)) (node (lf 1450033) (lf 112162266251316) (lf 1450033) (lf 1450033)) (node (lf 12544200348022960848916) (lf 882806692436803640) (lf 12544200348022960848916) (lf 12544200348022960848916)) (node (lf 9445881521099734106302) (lf 108864805060676) (lf 9445881521099734106302) (lf 9445881521099734106302))) (node (node (lf 114361021612172) (lf 15033172003) (lf 114361021612172) (lf 114361021612172)) (node (lf 9076653869361651826838) (lf 1130500272620437512) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 794719) (lf 5460866824533992112136) (lf 794719) (lf 794719)) (node (lf 3359023) (lf 8707755023276515573828) (lf 3359023) (lf 3359023))) (node (node (lf 846763051944411276) (lf 8264961087021922041886) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 8523341879) (lf 1062927584632987662) (lf 8523341879) (lf 8523341879)) (node (lf 16443547813) (lf 127552744914956) (lf 16443547813) (lf 16443547813)) (lf 3539297)) (node (node (lf 128104984289447) (lf 94563771727916) (lf 128104984289447) (lf 128104984289447)) (node (lf 57729259970569) (lf 16845946950) (lf 57729259970569) (lf 57729259970569)) (node (lf 139654017663206) (lf 8781587009179482718228) (lf 139654017663206) (lf 139654017663206)) (lf 810737553727979550))) (node (node (node (lf 1122313) (lf 918834390481076278) (lf 1122313) (lf 1122313)) (node (lf 16308936883) (lf 1008906378532274230) (lf 16308936883) (lf 16308936883)) (node (lf 12618104422856248672326) (lf 1062957274601717828) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 3195139) (lf 130855843250256) (lf 3195139) (lf 3195139))) (node (node (lf 117108525670547) (lf 92369446420508) (lf 117108525670547) (lf 117108525670547)) (node (lf 12953526441) (lf 1130538755527983112) (lf 12953526441) (lf 12953526441)) (node (lf 12987084341976450695248) (lf 9445408580458776805384) (lf 12987084341976450695248) (lf 12987084341976450695248)) (node (lf 3506491) (lf 8781713142954398154832) (lf 3506491) (lf 3506491))) (node (node (lf 999903581552459926) (lf 139648580960286) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 11806492703664705568816) (lf 1130511268542185492) (lf 11806492703664705568816) (lf 11806492703664705568816)) (node (lf 15638257831) (lf 90169483231246) (lf 15638257831) (lf 15638257831)) (lf 3178869)) (node (node (lf 8560081976655523119240) (lf 918828887755554860) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 100344827939109294114947140) (lf 792723704772952100) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 16443416757) (lf 7674674279463350894614) (lf 16443416757) (lf 16443416757)) (lf 1144001175226966046))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 13087604782) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 11611234443) (lf 123156845821996) (lf 11611234443) (lf 11611234443)) (node (lf 112713566560397) (lf 891802896575283236) (lf 112713566560397) (lf 112713566560397)) (node (lf 69826975031351) (lf 7674737329858134196246) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 1006739467) (lf 107214598225974) (lf 1006739467) (lf 1006739467)) (node (lf 31339638579237) (lf 12885491776) (lf 31339638579237) (lf 31339638579237)) (node (lf 1843413) (lf 1130537660042870852) (lf 1843413) (lf 1843413)) (node (lf 3449251) (lf 135255500439656) (lf 3449251) (lf 3449251))) (node (node (lf 117110136283269) (lf 9371720694350722990108) (lf 117110136283269) (lf 117110136283269)) (node (lf 417835) (lf 1130484879725854732) (lf 417835) (lf 417835)) (node (lf 15101305041) (lf 114358336749576) (lf 15101305041) (lf 15101305041)) (lf 3440961)) (node (node (lf 319523) (lf 1008900885806055468) (lf 319523) (lf 319523)) (node (lf 1153027620231151792) (lf 1044920335634071572) (lf 1153027620231151792) (lf 1153027620231151792)) (node (lf 16577781927) (lf 114358739402766) (lf 16577781927) (lf 16577781927)) (lf 3211639))) (node (node (node (lf 1089541) (lf 94568939110444) (lf 1089541) (lf 1089541)) (node (lf 97318390292621) (lf 12885426222) (lf 97318390292621) (lf 97318390292621)) (node (lf 7449747471) (lf 936839992360697894) (lf 7449747471) (lf 7449747471)) (node (lf 17249001657) (lf 130852890460196) (lf 17249001657) (lf 17249001657))) (node (node (lf 11610988677) (lf 116561319460936) (lf 11610988677) (lf 11610988677)) (node (lf 134702322458773) (lf 116561923440716) (lf 134702322458773) (lf 134702322458773)) (node (lf 2056415) (lf 1153059506604736582) (lf 2056415) (lf 2056415)) (node (lf 3440925) (lf 8781541981979301953572) (lf 3440925) (lf 3440925))) (node (node (lf 86871553228934) (lf 112160655638556) (lf 86871553228934) (lf 86871553228934)) (node (lf 2056347) (lf 1062934733606715404) (lf 2056347) (lf 2056347)) (node (lf 1892515) (lf 7305793433487435923464) (lf 1892515) (lf 1892515)) (lf 3457357)) (node (node (lf 125906229502117) (lf 864791195288076342) (lf 125906229502117) (lf 125906229502117)) (node (lf 97926681115943859833552900) (lf 891797948437413910) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 16040943819) (lf 96766955749396) (lf 16040943819) (lf 16040943819)) (lf 3408255))) (node (node (node (lf 11074117765) (lf 98966985670702) (lf 11074117765) (lf 11074117765)) (node (lf 26941189349391) (lf 100067638165556) (lf 26941189349391) (lf 26941189349391)) (node (lf 1728595) (lf 1130512369932877872) (lf 1728595) (lf 1728595)) (node (lf 1711438234930479164) (lf 130853695766576) (lf 1711438234930479164) (lf 1711438234930479164))) (node (node (lf 14026924173) (lf 1144026468625399884) (lf 14026924173) (lf 14026924173)) (node (lf 101717107957927) (lf 698134917183275016) (lf 101717107957927) (lf 101717107957927)) (node (lf 761933) (lf 1153059508886437992) (lf 761933) (lf 761933)) (node (lf 3162407) (lf 8707746009480191049784) (lf 3162407) (lf 3162407))) (node (node (lf 1286299) (lf 9371720695450234617886) (lf 1286299) (lf 1286299)) (node (lf 12685058221) (lf 792718756098211854) (lf 12685058221) (lf 12685058221)) (node (lf 7852564549) (lf 9445777875628221857800) (lf 7852564549) (lf 7852564549)) (lf 3440987)) (node (node (lf 819747502366670982) (lf 1008918477992099916) (lf 819747502366670982) (lf 819747502366670982)) (node (lf 126457193447558) (lf 16845684774) (lf 126457193447558) (lf 126457193447558)) (node (lf 130307430383788) (lf 8707691946493453205524) (lf 130307430383788) (lf 130307430383788)) (lf 918820090991370268))) (node (node (node (lf 9597689991) (lf 98961818411060) (lf 9597689991) (lf 9597689991)) (node (lf 106114751766697) (lf 123157382692916) (lf 106114751766697) (lf 106114751766697)) (node (lf 117112149942421) (lf 1130531062167699512) (lf 117112149942421) (lf 117112149942421)) (node (lf 8658083937) (lf 135253084520516) (lf 8658083937) (lf 8658083937))) (node (node (lf 14161191059) (lf 17046683715) (lf 14161191059) (lf 14161191059)) (node (lf 4362543159) (lf 891797947497889800) (lf 4362543159) (lf 4362543159)) (node (lf 6376054815) (lf 7305577260705321746440) (lf 6376054815) (lf 6376054815)) (node (lf 3244337) (lf 8707800059272789360708) (lf 3244337) (lf 3244337))) (node (node (lf 1302559) (lf 105563719991326) (lf 1302559) (lf 1302559)) (node (lf 12953575583) (lf 1130538755930636302) (lf 12953575583) (lf 12953575583)) (node (lf 7047274567) (lf 6789140486433576091660) (lf 7047274567) (lf 7047274567)) (lf 3342691)) (node (node (lf 97318121808009) (lf 7822230229749414133804) (lf 97318121808009) (lf 97318121808009)) (node (lf 614411) (lf 15838961772) (lf 614411) (lf 614411)) (node (lf 16577880275) (lf 107762206408726) (lf 16577880275) (lf 16577880275)) (lf 878307491057238046)))) (node (node (node (node (lf 1335429) (lf 107214598897718) (lf 1335429) (lf 1335429)) (node (lf 59926403964965) (lf 1008905279020367918) (lf 59926403964965) (lf 59926403964965)) (node (lf 130306155323533) (lf 1130533259848810532) (lf 130306155323533) (lf 130306155323533)) (node (lf 17114783987) (lf 8560226081394077073430) (lf 17114783987) (lf 17114783987))) (node (node (lf 13624270987) (lf 13087719478) (lf 13624270987) (lf 13624270987)) (node (lf 31339638464533) (lf 954868679890862144) (lf 31339638464533) (lf 31339638464533)) (node (lf 761883) (lf 936857584546742342) (lf 761883) (lf 761883)) (node (lf 3358983) (lf 135255768875116) (lf 3358983) (lf 3358983))) (node (node (lf 954862087049461892) (lf 7084360458003596869660) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 1548459) (lf 16845471756) (lf 1548459) (lf 1548459)) (node (lf 843877) (lf 135249057988616) (lf 843877) (lf 843877)) (lf 3178821)) (node (node (lf 1368227) (lf 105564391079982) (lf 1368227) (lf 1368227)) (node (lf 565315) (lf 1130537656821645332) (lf 565315) (lf 565315)) (node (lf 197919140266084) (lf 135249460641806) (lf 197919140266084) (lf 197919140266084)) (lf 3449251))) (node (node (node (lf 4630585349) (lf 819749701120606252) (lf 4630585349) (lf 4630585349)) (node (lf 130304007577765) (lf 112155958018094) (lf 130304007577765) (lf 130304007577765)) (node (lf 7449665551) (lf 1062940781927301158) (lf 7449665551) (lf 7449665551)) (node (lf 2105589) (lf 107763280150566) (lf 2105589) (lf 2105589))) (node (node (lf 13758734477) (lf 139646433034307) (lf 13758734477) (lf 13758734477)) (node (lf 9002839869819446395028) (lf 139651667968076) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 1728667) (lf 1130533262801600592) (lf 1728667) (lf 1728667)) (node (lf 3359007) (lf 7305739412282139934768) (lf 3359007) (lf 3359007))) (node (node (lf 819742003734659206) (lf 1144000075715493916) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 4362575917) (lf 1098963530625744908) (lf 4362575917) (lf 4362575917)) (node (lf 1990851) (lf 9002893888271801679880) (lf 1990851) (lf 1990851)) (lf 3408207)) (node (node (lf 8412526040113556504708) (lf 100066833121334) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 954875284410613892) (lf 1044920335768289302) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 7315742797) (lf 114359142055956) (lf 7315742797) (lf 7315742797)) (lf 100066497421366))) (node (node (node (lf 13221798021) (lf 10939334702) (lf 13221798021) (lf 13221798021)) (node (lf 25841409253391) (lf 8265006135112823734324) (lf 25841409253391) (lf 25841409253391)) (node (lf 16309182611) (lf 1130531061630828592) (lf 16309182611) (lf 16309182611)) (node (lf 2089087) (lf 107764488110136) (lf 2089087) (lf 2089087))) (node (node (lf 11879424137) (lf 1144030862041055299) (lf 11879424137) (lf 11879424137)) (node (lf 100617327796375) (lf 1130485978969063432) (lf 100617327796375) (lf 100617327796375)) (node (lf 15101305037) (lf 1099008061853302892) (lf 15101305037) (lf 15101305037)) (node (lf 3309863) (lf 9445624779629170049080) (lf 3309863) (lf 3309863))) (node (node (lf 1286173) (lf 1144001175226794014) (lf 1286173) (lf 1286173)) (node (lf 1564735) (lf 1130511268139532302) (lf 1564735) (lf 1564735)) (node (lf 16443580645) (lf 6493920523659648335884) (lf 16443580645) (lf 16443580645)) (lf 3318163)) (node (node (lf 1035927981061849222) (lf 1376342) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 57729259987013) (lf 12349300792) (lf 57729259987013) (lf 57729259987013)) (node (lf 69826438291503) (lf 8560172037099036901396) (lf 69826438291503) (lf 69826438291503)) (lf 10469531676))) (node (node (node (lf 10134610055) (lf 12080930868) (lf 10134610055) (lf 10134610055)) (node (lf 105564995944616) (lf 105565330604086) (lf 105564995944616) (lf 105564995944616)) (node (lf 16443416725) (lf 1130538758749208632) (lf 16443416725) (lf 16443416725)) (node (lf 17249067233) (lf 129755660517446) (lf 17249067233) (lf 17249067233))) (node (node (lf 1220629) (lf 7084261378811794538524) (lf 1220629) (lf 1220629)) (node (lf 12416639157) (lf 1130531058946473992) (lf 12416639157) (lf 12416639157)) (node (lf 17114603743) (lf 82472499068936) (lf 17114603743) (lf 17114603743)) (node (lf 3359031) (lf 8707800060372300988486) (lf 3359031) (lf 3359031))) (node (node (lf 10551960982613777399830) (lf 918821191174160414) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 17114325151) (lf 16845537300) (lf 17114325151) (lf 17114325151)) (node (lf 7449927719) (lf 8707745985290935238668) (lf 7449927719) (lf 7449927719)) (lf 3309929)) (node (node (lf 128104447385737) (lf 100067101294636) (lf 128104447385737) (lf 128104447385737)) (node (lf 1679437) (lf 16846323828) (lf 1679437) (lf 1679437)) (node (lf 2007157) (lf 130851950936086) (lf 2007157) (lf 2007157)) (lf 954849988058832926)))) (node (node (node (node (lf 1335431) (lf 112163273637964) (lf 1335431) (lf 1335431)) (node (lf 59926672416781) (lf 918834384642424878) (lf 59926672416781) (lf 59926672416781)) (node (lf 8707854109071898132676) (lf 1153011673150554139) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 140204310421687) (lf 8781695096670051434518) (lf 140204310421687) (lf 140204310421687))) (node (node (lf 42333143932933) (lf 954870336271843392) (lf 42333143932933) (lf 42333143932933)) (node (lf 93089501971846011145191444) (lf 9371954901322555981888) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 680011) (lf 1062958374113345606) (lf 680011) (lf 680011)) (node (lf 3326217) (lf 135256305746036) (lf 3326217) (lf 3326217))) (node (node (lf 3691241495) (lf 819740899860201500) (lf 3691241495) (lf 3691241495)) (node (lf 1564843) (lf 792718755963994124) (lf 1564843) (lf 1564843)) (node (lf 1892581) (lf 7305703361494888349704) (lf 1892581) (lf 1892581)) (lf 3342661)) (node (node (lf 10773348927599370608674) (lf 123156577386542) (lf 10773348927599370608674) (lf 10773348927599370608674)) (node (lf 1614019) (lf 738675561106538518) (lf 1614019) (lf 1614019)) (node (lf 197919140249672) (lf 8781713106670514438158) (lf 197919140249672) (lf 197919140249672)) (lf 3391869))) (node (node (node (lf 2483200005) (lf 918841537910636588) (lf 2483200005) (lf 2483200005)) (node (lf 130303739076749) (lf 14227767342) (lf 130303739076749) (lf 130303739076749)) (node (lf 12322920488879407054862) (lf 1130537658029604902) (lf 12322920488879407054862) (lf 12322920488879407054862)) (node (lf 2105577) (lf 135251071254566) (lf 2105577) (lf 2105577))) (node (node (lf 7527046286980775231620) (lf 112155958018115) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 34638441930791) (lf 139652204838996) (lf 34638441930791) (lf 34638441930791)) (node (lf 1810525) (lf 1130538760359821392) (lf 1810525) (lf 1810525)) (node (lf 3490079) (lf 9445561724836340236336) (lf 3490079) (lf 3490079))) (node (node (lf 3825377289) (lf 819747501761806366) (lf 3825377289) (lf 3825377289)) (node (lf 4094074909) (lf 698139315632504846) (lf 4094074909) (lf 4094074909)) (node (lf 1876069) (lf 8707754990291166740488) (lf 1876069) (lf 1876069)) (lf 3424597)) (node (node (lf 10847144912193109418018) (lf 105564391145536) (lf 10847144912193109418018) (lf 10847144912193109418018)) (node (lf 1630279) (lf 1130534358420930582) (lf 1630279) (lf 1630279)) (node (lf 7315497005) (lf 134150351650836) (lf 7315497005) (lf 7315497005)) (lf 107213659275292))) (node (node (node (lf 2617319431) (lf 1335342) (lf 2617319431) (lf 2617319431)) (node (lf 91277957943850287122169894) (lf 1144013269854912564) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 64327135158293) (lf 1130534360165761072) (lf 64327135158293) (lf 64327135158293)) (node (lf 14093889002892771967038) (lf 130854232637496) (lf 14093889002892771967038) (lf 14093889002892771967038))) (node (node (lf 96766553849992) (lf 139648916504662) (lf 96766553849992) (lf 96766553849992)) (node (lf 9076653869361651925158) (lf 1130493675550572552) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 14832738461) (lf 1130537662861443182) (lf 14832738461) (lf 14832738461)) (node (lf 3457325) (lf 9445795916415010439224) (lf 3457325) (lf 3457325))) (node (node (lf 85837127663780156267462668) (lf 98966650126366) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 8523358271) (lf 1130517865209397262) (lf 8523358271) (lf 8523358271)) (node (lf 15906676933) (lf 107761535320076) (lf 15906676933) (lf 15906676933)) (lf 3473761)) (node (node (lf 128104447402149) (lf 17047027838) (lf 128104447402149) (lf 128104447402149)) (node (lf 57729259986953) (lf 16845930564) (lf 57729259986953) (lf 57729259986953)) (node (lf 16040935654) (lf 8781541973183208931348) (lf 16040935654) (lf 16040935654)) (lf 774708756708950046))) (node (node (node (lf 13355901063) (lf 864791188510081078) (lf 13355901063) (lf 13355901063)) (node (lf 92487031301390908245950482) (lf 918834385313693750) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 65426781003847) (lf 1130517868833275972) (lf 65426781003847) (lf 65426781003847)) (node (lf 141304291655872) (lf 140750776959046) (lf 141304291655872) (lf 141304291655872))) (node (node (lf 5704687637) (lf 864783497901375516) (lf 5704687637) (lf 5704687637)) (node (lf 106115288703145) (lf 1130534357481406472) (lf 106115288703145) (lf 106115288703145)) (node (lf 12987084341976450695248) (lf 7674521149379438624776) (lf 12987084341976450695248) (lf 12987084341976450695248)) (node (lf 3359035) (lf 9445777909713082318918) (lf 3359035) (lf 3359035))) (node (node (lf 122606218043535) (lf 10603905054) (lf 122606218043535) (lf 122606218043535)) (node (lf 96718788228421268288241712) (lf 1130494775867523092) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (node (lf 16040927463) (lf 8781713105571002810380) (lf 16040927463) (lf 16040927463)) (lf 3309933)) (node (node (lf 128105521160329) (lf 105564659515436) (lf 128105521160329) (lf 128105521160329)) (node (lf 44535388872717) (lf 17181139072) (lf 44535388872717) (lf 44535388872717)) (node (lf 13724904574675183108148) (lf 9445480645749396258838) (lf 13724904574675183108148) (lf 13724904574675183108148)) (lf 10603749406)))) (node (node (node (node (lf 1597579) (lf 13087604822) (lf 1597579) (lf 1597579)) (node (lf 90673421238059478307651596) (lf 1144014369366392878) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 8707854107422429315212) (lf 882796796832153638) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 2023669) (lf 107763145932836) (lf 2023669) (lf 2023669))) (node (node (lf 11610988683) (lf 12885450816) (lf 11610988683) (lf 11610988683)) (node (lf 103916265447589) (lf 704584) (lf 103916265447589) (lf 103916265447589)) (node (lf 2056413) (lf 1098987171132375110) (lf 2056413) (lf 2056413)) (node (lf 3408153) (lf 8707691955289546227748) (lf 3408153) (lf 3408153))) (node (node (lf 47832447049751) (lf 864776896133988380) (lf 47832447049751) (lf 47832447049751)) (node (lf 1466523) (lf 891797947766325260) (lf 1466523) (lf 1466523)) (node (lf 1876131) (lf 7674674271766769500168) (lf 1876131) (lf 1876131)) (lf 3457353)) (node (node (lf 99517413531813) (lf 98967321378868) (lf 99517413531813) (lf 99517413531813)) (node (lf 1613893) (lf 828747553654112278) (lf 1613893) (lf 1613893)) (node (lf 7449976939) (lf 8707538824106122330132) (lf 7449976939) (lf 7449976939)) (lf 3506557))) (node (node (node (lf 10000343173) (lf 11543085091) (lf 10000343173) (lf 10000343173)) (node (lf 8707709976289488486540) (lf 17046683694) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 6510223437) (lf 1130504673351368752) (lf 6510223437) (lf 6510223437)) (node (lf 2089211) (lf 108863462883376) (lf 2089211) (lf 2089211))) (node (node (lf 10671480967) (lf 13690830915) (lf 10671480967) (lf 10671480967)) (node (lf 65424633258023) (lf 137998641618964) (lf 65424633258023) (lf 65424633258023)) (node (lf 6510321693) (lf 1130534363923857512) (lf 6510321693) (lf 6510321693)) (node (lf 3227941) (lf 9445624775231123537968) (lf 3227941) (lf 3227941))) (node (node (lf 237595) (lf 1144006674933071902) (lf 237595) (lf 237595)) (node (lf 499741) (lf 16845488142) (lf 499741) (lf 499741)) (node (lf 7047258149) (lf 8560226073697495678984) (lf 7047258149) (lf 7047258149)) (lf 3473751)) (node (node (lf 100616656707719) (lf 12886278208) (lf 100616656707719) (lf 100616656707719)) (node (lf 56630687883271) (lf 1130538756467507222) (lf 56630687883271) (lf 56630687883271)) (node (lf 130307833233580) (lf 8707601874500905631764) (lf 130307833233580) (lf 130307833233580)) (lf 810737553593761820))) (node (node (node (lf 2617434119) (lf 819754099167117364) (lf 2617434119) (lf 2617434119)) (node (lf 35737416622125) (lf 954862082821095476) (lf 35737416622125) (lf 35737416622125)) (node (lf 12544308438262509879316) (lf 1130511270958104632) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 9445881521099733975230) (lf 114362363281476) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 114361021612168) (lf 15033720928) (lf 114361021612168) (lf 114361021612168)) (node (lf 9076653868811560468630) (lf 828747552714588168) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 8523620447) (lf 76974940848136) (lf 8523620447) (lf 8523620447)) (node (lf 3457327) (lf 8781541999571487998020) (lf 3457327) (lf 3457327))) (node (node (lf 990878240020267148) (lf 100066161770526) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 4228243487) (lf 1062934733740933134) (lf 4228243487) (lf 4228243487)) (node (lf 15369543845) (lf 129751768203276) (lf 15369543845) (lf 15369543845)) (lf 3162467)) (node (node (lf 101716168335497) (lf 11543101484) (lf 101716168335497) (lf 101716168335497)) (node (lf 57729796874249) (lf 13959913552) (lf 57729796874249) (lf 57729796874249)) (node (lf 1990771) (lf 9445669795834234535956) (lf 1990771) (lf 1990771)) (lf 810734798842003486))) (node (node (node (lf 1188989884648439812) (lf 954863187500105782) (lf 1188989884648439812) (lf 1188989884648439812)) (node (lf 12282388627) (lf 12214517814) (lf 12282388627) (lf 12282388627)) (node (lf 12617996332616565440534) (lf 1130533261996294212) (lf 12617996332616565440534) (lf 12617996332616565440534)) (node (lf 3219847) (lf 135253889826896) (lf 3219847) (lf 3219847))) (node (node (lf 117110136283283) (lf 11275567132) (lf 117110136283283) (lf 117110136283283)) (node (lf 516157) (lf 1153006725885853704) (lf 516157) (lf 516157)) (node (lf 1585337444088922192) (lf 96766150443016) (lf 1585337444088922192) (lf 1585337444088922192)) (node (lf 3522875) (lf 9445804950002544263272) (lf 3522875) (lf 3522875))) (node (node (lf 999903581552459918) (lf 94569274654764) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 11806492703664571351088) (lf 891797948303196180) (lf 11806492703664571351088) (lf 11806492703664571351088)) (node (lf 16577847527) (lf 91268994875406) (lf 16577847527) (lf 16577847527)) (lf 3195253)) (node (node (lf 8560118005452542083208) (lf 8265060173910305767468) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 100344237589254090412032012) (lf 1130500274499485732) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 1103514964915290292) (lf 9445561710542689075222) (lf 1103514964915290292) (lf 1103514964915290292)) (lf 1144021518340046878))))))
set_option maxRecDepth 524288 in
private def p27956 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1a5c7f38590a09b3f9c34b504b8da214543808766a09301dc7b7446588ca12d23c6c57b05bb0e6416e457380ae15cc3c650478aee16723b9c7930ee541160218084a087151c22c85f6a083085c2a183fb204d40fe3638260a07b006c0604263830e098a81dc03f010940e62a89018a06f1b442fb87010f0940d6277850ca03311b480c46f78f4a1bdc1845015830e4052819c54d203d40c629485d6a05f0ae480b478d9fb61784306878d0da140b61a1823887670e5c1d9502b89aa057a371c5190bad098e0dc82630d8f1b8c3635029857206ea209c39708253f6e0c38fdaa04f167c2dc50258a4a149c012500d87220b042b89017201a1c6a209c049082a0ec2203c413080e12d21e4c3990af20f22811c229011a082a3c6c7010f1907360c781cca043061c02b8fdb8ae63f6a80fc5a10b8140761c7802f0749406e2d085d6a0330e5c80c47898d4a1ac2388c7890e21406602683b2a02f061c2ba81baa02b09240dc5013808a3eaa808c7690b21403e1b784f302f91dc63b886d0846311b408542278462089c194500d8e9e1b3a805c4a5082d402629c85929e8315fc7a0861aa00f092c0dc500580f23d72801c55b08d63eea78ec3971e391e1e16087868ee31c043b8858e8ae315c423d83c08d2b1d3c34a500180d202127ffc58505bb01b41e442db85b60c5416e4fad830a3eb23c3c1870f0d3ff6006800902493fee00481269eab14c4291807103951e1e2b4805f03750f0e1cc83c2878f01cc1e342b38346041c157c2b3061a0aba3b0c0791ea9182e28a860b0ec21e4c3c34ff986660cf44f1412d893e126c1b6865e825304b400a81289fef184c7c44ff59d3238ac14a8dba9fe70d542708f9e8b8f039408440a38036028c79245c38b8e14642e14ff18f3a1b5e3bd86d68db71c3436d4fef8ace164a7f6c55f035d119e23384b482ff0c4418584f102fd073e1b581ce9fd703940934fe98c7e17623d4c7a904b13f9e380877083330614019821903313f96072810e9e63052479884b49fc7161c0e74fe185fa0e2237fc3090e1a1bfa379c78f0de5058e0a381628eff1e4c3bf4fdf8322081c0124fdd9e1204227edc2bb03753f260168fc89fb30e4403183c08f071de43c14fd786220c8c11c4fd5809a042a7e9c18f0b0614d27e8c5db0d213f3e07584509f9b077c2c1806b03953f2e2308fba9f9306141ea805703323f1e03f86bd8d7a1e263c986928dcf1e243734fc58b2206e47e1c5db0ed11b8e3c886e29f830f7c1e98ae89f7f31b41478b8e9f7b1e6c39bc78f0e6d3eee1cb804307653ee629a86410bce12d27dbc0070d761e4433c479786a60dda342c7970d0a1d4c27d46478666191a1d1c38f07451c663c887189f6b0aec4d44fb3830a06622f2c6410bc93ec61c7853d07b20e8a7d7c69b0d7d17962f284b49f5b0a3c29f803703353eae072810a9f5313cc1b786609f3f3e7c27d4fa782820d6c08b816e9f4b05041af80bb02e13dfe1a98f7e9f470cf42db864a9f4313f47cfc37b1f3b1d643ad870882fb05240be4f9b89de18fc33983690cc13e66240838b8d0e1aca089ca950cd22af2086c10d001a044a1c4c38b06160e2233fc04d075d19f6003867f0cf93e5e2d383ec879701dc1e544a38c7e183c32f84a30bd93e5627e8f938cae3e463d187508d431e3c35043cb873216141e54f8f8aa20eb27c6c55303ae16727c5c53f03313e261b6865c9f0f063c2be81dd03953e162b185949f0709e416b4f81809a043a7bfc33306f53df6072812a8cc718fc3314f7b872e063402780249ef3155c20883ac9eef3dd42c94b6196c62d8425a4f759ee21daa7b9c55f009e0ec238ac74f0e293dc63c986bc9edf15ec7af4f6381ca1b1602582a7021d1a0e34186c48123053404843c587320f12357cf630d5d3db62198f6b8d121ad27b4c5a10ba53d9e31f81cf0b06161c3314f65831e073a7b1c7a50ea13d8608180fd00493d7e1cc83ca9ea73d4c27e4f5d873216241e54f51828e3d427adc345070d1a6e3c4869a9e9f051c7a7472d8f4a1cb23bac7890ee93d6626784189eaf1e4c3884f558b12073239cc7a50e713d0e7a187388e631a943a946898d121cc236ac7990da93d4e78a87528e831d6c3a046878d0e1cf27a8c4d71e9f0d140b14f4d8e2a1d3c361437f89ae0dfa32ec63f0cb93d2e2c98f498e221e4c3b54f478b4216fa7a2c6ed0f1e1e6a7a1c7a50dd53d0629485d29e7f145c28c85d29e7b0df43cf4f3b8322064c1944f2186a23c8279ccf2706f13cde38286a58f321a9279acf2706ed3cce0cf834704713cc6075817c9e5f0e6c1ce84b49e5b112422f4f2b88921202794c13f0996054a793cf150e093c960b1815f0692043a791c259060e0b12790c27305893c7e26586489e3b156c1d9475f8d76176e3c886c68bb3176429085da8e171eb41bb868d8d1a1c2a33dc67b0ebe14523d4c7a90cad3c6e12c87a98f521b7e3bd86de8dbb1e9436e4f1981ca009278bc14902fd3c563cc87969e271c0c788c7a50d5d3c3e3d586b78eb61ada3d1c7a50f453c36049823e9e170c3416b4f0985ee3c1e1a083808d170dec3d187a50e050dfe0a380b50696058a1bec68b0d5505860a3816085ff0dfc17f837c9e0b04fc25f833102a514060a084e106aa05ba27fc3e9082d122e280848b09fd3c0e173835106f93c062d583230969) (q (ReplayFast.packedGroup 6 0x1b4c10f50318a4640c2885c55f221543f602590fca0c3152c83051278e7611f2892c049075d448e03f86950ede4202890c53f1fdd447e29f90eaa23b022c7cb511b80fe428634a90a0a233159c1eb802d222f14fc7f351158b52082a889c4b501ce1142888c53f0ac63ddc875510f80524436029807e8ec3074c3b0510b809e0eca7f3cfe700fd4426236867ea20f157c20651058aa21032239c04d08e51036024840ca2070e941d184c10892440620090ff8e4e1bea869c1d721a5401e2b79006a1fb07b42a982a1035943de14890f6a1f7152c1d150f98af60f1a87bc549033542162a590848b570fa42d550f584f20b62879c56f037126a616d82b9135143c62b7805704a601fc7e881b88f1f15ec2ce429b853e1e3c28b81ad03560a6c11283290592071a14fc22b053e06a2877c589039543b61e98590a1d700cc1098fb2a1d300e4147819aa1cf01040f79000a1cb017c15c9028a1c71cdc37e50d980760f3c86c819aa18b43143b550e18a2e3d7a86fc249132143760f7806b21a5436e2a981aaa1b33dc43b58feea1af1c5c341819a84c7016c124856904c543567bb8748a1a715f40e550d18abe06b2867c55f035543367d690cb8a7e3dda864cf71218f1dac2c750c59ee2066a861c2e105b60ae44d7509f8572427a860c53f0b25418601d83a50336114c8304ea38ad23a8a210c6f10589106e20d849d0841090e07282431fd511a61b582d888cb11a423250bf89f61ba43a950bd81ca3e0285dc587039542e629085bca16f0d9c1c350b58aee406a859c3f51f6142c6229810aa15f0db419450ad8d4a3c12855c30f02c5408e02f90229d473a8c82945958b2a414a854c36f214f13cc78b50a5899e105a851c7691fdd42863b7850e8b2b176c2ca509f8a7a06ea84ec0ff01d941f629d859294e700d483e496b8a8e0e924acc95912d6045c5394959823604644ac509b82360f0284cc1e30109425e021855107614256252850ca1270d140b0507b86ce05e26bec1db00d61e922cbcd7d1c46423483d45958ed2143e2cb850f0b294246278817aa11f038c01880870cf911ce2398f1ca11b01b41e2508b89e60602844c3eb0121421e6038c09096942161fb83a29f8715342ce4ea39f864202750cea31d4a0f64750505380b6414a841c5690371420629e8590a0ff1da42c74f0b9e160e0a83ec3f71f6141ee2128e209d470f4c1e68ea2a0f3155c1d850778b3618a431985ed0a69416e2bb859d0cde3cfa817c09d004940361b58fc589e23c5a7c5c67507113d9e268834902c53d2e1b58f169e4b0fdc01a853d1e963ec2790c4d102bd364e21284231b253c06277866f099e14323d2c58303951e6629c858e8f2718b41c44791897e13ea238cf2f08e11e3e0ec81ca8f17051c792477b8ad23f123bcc5690b291d9e2b4905a8ecb063c7b347638c863c02206c39708191d6e02990528ae70aec2b9475980ae40523a7c063201915c61c885708e9b018c8174749830a3e2a0a9c13f02a505ae0a0816a82e305040b84197830a065a0cec1850339066e0c2819a82ab04fc0aa4157827e055a0a8c13f02a10e9e1c783a68e1b0b8c7904173828205ca0b7c14102dd05b60a0816c837b061c0de43c187220f020dcc187037106de0c381b68d731c3435c46ad8e1a1ab2394c75b0eb11c063ad87288d2f1c0434b46818e9e1a0238dc74f0e351a763a7869c8e4f1dec393471f8ef61c7a376c78f0dd91ba63cc86e88cf31e6433c47238f321c8a37cc7a50df101963d280648ddf1e9437747478ef21e2a34cc7930d3109de3c88276800f1e4400345158ece14523a2c7650a291d0e3b1851489331d3424c46fd8e8e126237dc74909311be63a184988dd31d1424c43098dfa0c22347c6fb061119e637c830884ef1ba413b40658d1e0192003c679000d1a063408006a0eb14a42df502b828e40aa839c5810785405e0319016878f0e641e341cf831e073a7f6c18d1fd906662a281989f9f0e747e74f9787363e5a7d2c4eb1f4919fe1cb867ea0e301dc1e24f79872e3de27c7c3971f1d41be03b8f5e9f1b15f47c640ed829603b22f6c6410bd9082e0c8820a8cb718fc32d465f8c7e197a330c63f0cc107260c781c887db0e6c1f6415d828e05720afc14702bd05960a38164835f06340d741ad831a06b20d5c18d0355071e0c781c6875f0e5c1d743b5872e0ed22d5c6430b550a0e0c9828288a30e7422841a9831a06a20bdc14902f506060a4818082f305240bc4f1f867e3c7a1d8c39707610eb61cb83ac8b4b06442d2506d80e23e1a7d4c63f1f513dce1cb8f72881b10341d85065863a0c5c16b4243817a00920ddc569030e41640dd423d847a0c3c121474b89320c24832874aa0d701b4834c5811ebd3ffe1cc8ffea0cf16842de44138aae104a355c6ab061241963ad86fc9f9b063c7e650638b06174a830c285021d1b4638086d0a0bf0fac20e42c7858e0ca27e2c18704963f1282ec04320013e5626f8f94a0b73f6c82ccfc30b25072e0c781ca8147135c05147358f321cd282bc1d90ec1415679b83748bcb01dc7ae44718bca3f3c25a446788e2119a1d2c38f074940a60c381baa047061c2b490288b4b16948114fe380ea063c1698fe28ec3063c3b05007830e401a39ec4990e7a1e3c3a3476185961d82829c5692029414629e85630b21413e29d8fee9fcf) (ReplayFast.packedGroup 6 0x1bcc38351af8c86169c25a51ad897e43fa8d5c2a7234146a61cb839b082d45e625d9178886710cc8d3c6890e7d46961b085d10f513bb61b5812302f13b9639884fa816702cc0b2430182e2088e35784fa843b088c180821c9a7f3b9469f83d11dd9468e26185f50c9a3ef479651a18aba06ba7d1c4bb1ea63e8a8cfc4490df144062609100a33b02ec2e88258a33702b40af4f1b8ba23c6c32c519189da0d8c3039190a2ef45dc3cd519986c613b432b5197850e1bda8cac559035544de0779136a2ab0cec8aa85f50d5a1e848c0514d89a2453481a519386820e128c8c11f0cb23c3c0b950358ce640d28c7d18704b1463617c8384a31701d40e3514f85fa453a8c4c6130cbd1bc633c86f10585461e35b86e0a30b0d145ae518381de057236cc3450709055e36c837d02ad3d460568f50a30316dc263864ca2ff131c7d1517d8bea45628bdc0ef08b945e61f28400a2ef1cdc22f517586ae19528a1c443228545ce21f84f6a2e30ce42fa8648a2df1d04240516d814e027c012516b84d2067c0fc516984f20ab28b3c4a5083945961cf8418a2c710648b0c5570765457e300811505b545761bb915b9e4e192a8acc339053219228abc6f30d65454e1a5915281db1134076515389a245027a1c4eb1e8545462ac81aca2970cfc26585ad0c9544e60cf82aaa26f17bc1564ff187ca10da7b6c0ef055d3dae03380c09e8b1ca427b4f43817605ca6fac671070d36567b584369a930d94179838099933fc410d4b5d86ca0bcc1c246eb8b0a0f0a110c5070cea08821fec5d10cad08865ae8221068645041358cc91a92110c21d86eb070e0d3c1fe8aaf15462a1451f897d07ca02ec55d84eb023e0ee47b6817287fb0d0c1c3834f199217646ca812907fa255c478833901e613a47a143fd89da37d435886b30d4a1a1c7a2833921fe24641fe81171bdd43fe07981529e8b13b452a8a4714c6045c1dc860709053d0e0a986a31e221ce46fa895f12da25dc1dc86070236120a6facfa702de046453f4d95898e132c49342999e8a0a626a5c31d047533261b48673070d2d76110826b08af19d422b42218cea0882380c10502c11bae1b38387019a3f12110c48704410ff62e8890a844308841a08d4908860ff453c8a9b14662a9c555835909c60be41c28369155e174466486070e82196222bc2f907110ff62218d4904420d042e182f907120e1406680d306ce0da489a85d907fa1bac5018a370b6e115a375c701098e2d742db89ef13f628141f284e90dd52d76263870107ca13a422b8a1d147228b4375c4490e7a332222bc5d11b2e35dc05d913887fb25f45048a3f126602ec6a542219a92110c8a583fd044229e454d8a5d155e09cc33a915316ba115c3758739090e2a9c5558cc989d20ee4303844908f92d762fa872b890e2a9a22bc33522a20a6449380ef09a2424a183c6070ca908861f283fd229610ec26385b7067a088453484e9060e244c09f809908021c8439587270df21ab43ce81570c9a115c36dc48714c10c1e8a583fd044216dc26383e50886170c21d84d1068a058c04980c701a61004393879d1f4619941c38367226e255a110c33d0b6e131c1f284430b86352421d83071bea0884326879d0e4e100404c8cc8844308841028487146d088619e85b7098e0f945ae8d950132100439586ad0db6055c14a82209b2b24641ac890a96bb0f945ae8cc9890e24aa5aec33d0b6e131c09f809908021c8439586f70d5a0a2c0ab4701827e05044784307867a16dc263843b09a20d140b18093018e034c200872b0e4e1c0436d879d0c9a3e8c332838707120d3c2ec8b5d060e0a241104b5d9b2a0814184821f199209345ae4d9585fa26621fed14d06d213bc339865f0c023e6c2bf914b0886170c6a4843b0786121c7a183fd153a2ac42db8d9507723b3417e89ca87fb0f942608df514aa244c53183a1027e16dc271844921fe0ff26fac4c1066a16dc2fa864d0f3a1e7c393837d07fa45541d089249b2b0da427786730cbe3e6c2bf83c305c20e24066826d1f8a270c49e89cf1bea16dc1dc8d94a2ab0cd4260809901f2055a7a1ca791536249c52e8aab04e60ee42719153154e17d422491511e8611f28a9c2e10712272613689c8a2a30cec0798298a29f09b41c4514d8ce60da4268834502c6034c1c3514b9312452613686751fc1451e79f90468d531c9c3545145808202123a0c7410f55450e1f684b4a28302ac0b1513f847244f610485bc9e0f0d941758f069a9335241798f8aa277045430082d8a273251404c88f0a26f17645348a1113d602ec2e885b71b2d35261b280cd04da3f1449e80d3226a09b447f826d1bea09b422189c904da09ac4c480d3019a02646a4513589a23d3a6a5c0990b6e352a6fac0bb13313456268816299e337d468a806300c233c268acdf51a2a017c67a4df580aa015c02c8df4a1d7152c875415b808a04440a3815b09693c660378f18a26715d40dc51319f8e43aa362c46f0d8940f6037903d025d1a3e12c86df0d1d43062b490c0a25f01fc34a876f1fdd44b61b98389136d44ae277865e92d701cc83446fb88b225aa33ec6950ede43b21f3cf5700ae061c017853d0cfa0e941d183e7098210dc34486faa25301c43d246d38ad2164a128c53f005a15a402986930d223dc42ed874903361d6c841902904e60cd412782510dee))) (q (q (ReplayFast.packedGroup 6 0x44c27d7cfaf01352bae02591aa90f30aec1b9887895c72b8c1ee83df18e92b8e57583d915c53ff60988b82999712cc25484a1095e421c64d85630a7e432488f4cb9885e2d3259cc05300aa41bc59c4b878aae2e1a64bc40b08d60eb263ecb5f174530be6388c05181b016488c4af580fe01645ed4ae795ce2bd42118aea972f018c3bd4b898cbe174a5c3c40b203d2dd602c83c096bf052c0a48126964f15942c94af18aae2b2e20583b0958f10642e049e782960534812460f8c1e2d7c2f649e5968e10bc62a49db885e2d1a42dc85b1889267662284231891216e6248425168d20b614782bb13391f6631982ac87932f2c1e48be6886f021c04d43c986220c8c11f8437079220b456887d900862f5425084b30086107c10b885a93b32f6c1e78be28fb3009c5638043008200fc58e91b9162227645918633160a2c4458e831109420c7c2578b2f056211d43ec49d98a861d247b8876b20d22c7c4bfc3cf1fdd240e02c853907ae44ba42dc3fb1401214e1ef896b192520d631d81f8905b46fc414c07d01ad1f6622c829513cd1b967b886e48ec70b2c7fe456f8296052409b813118022e5c1658124879315bc5e083c90ade2fac8dc81990d7e1b9c419814d0292030459e45dfa37e035a1e4c7d906220c8c11f84370ade2fac8dc84a1095212cc2578763004e2c4456385451f661aec2ed882907922c542e7c057200d0f262cf8b110a8a009c7d98f710ed61aec0c2800f00220c4418f8835164615f40f08f651636173c58e838f079219ec2ef85350a9e2cbc155829113d50f262b5856d16660f2458f45cf96362c440c2800f00220c4418f804d0aa22c141548535051e177c41689d90cf615ac2e78b330c2e27b241ac5630b220f5c7ae8b1e90530c44191823f029a05248e5897e8fb32c3425084b3086e010c20f8311064608fc2b78beb0b3e46e43ec854503321afc3ba86e7208216e4414883301962d32419c24d04c11f660218c0507f6020c4c147bb81e21a022b7cbeb094212cc0a6814b1ef6107c21b804b00820c44191823f0ade1eec10b89888adf012c020814d02963dec01381a30fb2085c4198ae316f620d460f824b0ade015c13086c7037120d60a6814b1ef6074c09b8c5c9067085c0a383fb0a8641044ed890313ca1ddc125871507460e9c07c8b751596075c1ee8b868fb3012c02087bb958e2c140a6814901822c0c2178b1f026241c4584443786220c8c11f814b029a10dc3ec818d032a3dec65691c9004a2e243dd8217237a2cac58a824b10b51eee1cc84a10966107c0a38b27199631f464b8833185e092c42980990f7520ce2b6803503aa075c5788cb907a2016489147d9886e0c44191823f106a47148dc814b029a46ec8e687d9199630341258c2f031e20cc01247d9a37605340a480c102960534628818f004a0e5c3ec51cda37605340a48b2b239709340608b02a373472c8dc8b26a38b20d421b8311064608fc259814b0942053420f8397004a063c8df8c512376472c8e28b26a397084c10b8c0c98a3314412682491865314625984a9094212bc5a1824b16c120d621b8311064608fc259814b094205340a48c51162e31545fe88350432107c1cb8025031e30648dd825301822d1a21bc311064608fc259814b094205340a4843718a22c5c8e48bfd043220d420f8397004a063c29387d718323d7c0cc8c450d7615d403185db0372030405d8b46906b2ff410c814b029a20d41fd8c41072e009428f83b0a3932c5c6288311064608fc259814b094205340c68f7b195a009420f8c4107320fec62288a5079e0f4462681ef15b5471e60f82491699471658a8b031622092410a91ba995b052c0a68cac886f10dc0a5814d1712085410b8b11031a00948e0c52b0a4a175a8dfc14d02920302667cfd100fd32b60d5818d0a3a00925c4c311064608fc0a5814d1082210c012483786aa0de241ac14b029a20d441b8024905320a41fc83f5163920a659083fb18e91f660a488370fb202ec5a683fb16051446288858e886f052c0a68b27086e00940c68c0d042620a25afc62d0cbd20a61888323047e210221bc311064608fc8df8c2f164e17240a68149072e0e6463e8c97006a15d40318437181a084c2a58fb310521aea21bcc2f0732325c0318575072e31f401a851d029a05240d581af086e32e40f78af107a201fc34888298bb640540608b5e886f30bc1cc8c9700c615d41cb8c7d006a04f40a383cf0a7a2e2465687150e360e941d18a73078213041f8844909c61ba4397843704921eec04c8828995b15d4367876f20a643b45af80cb19592e261cb8c7d0732325c1e7858d185e018c01a8af104020a84151807f1712333c3498f570df546fe0a5814d031e00941cb83990a3a47045938c7d192e00d48df8c0d035607540eb8af119720f748e1c0590ace448a8dfc213106720cc65c839718fa152c10980350732325c40181e315e20f448df48338732325c1cb8c7d079e20ca8e0d1bd042a210a8dfc059226146f628e8399072e46f410b8842a37b052c0a38b1d163e2c442a181ab03a607540eb8b1b158e2c8c01783dd0ace16443b58f57074a114c09b810b160946ee0a5814d1052209c01251b9842a2c420b6c11902d946de2c48079039545e604c81548d5310fc25d809902aa1aa48bc51b58cda12f479c864aa3670d4416183792363) (ReplayFast.packedGroup 6 0x32a41eb8c8ea3cf2f9c59980292236332c6158baf0e9e330a88dc3d722352cce5918b09162a2ccc1eb874ea3cb0f7c64783dd23b231c27ebc53d07452e1e2ba875893b33f5c088800913b22e1c1eb8ccb98f20f546544b8799262c7c1ef83dd191e31c45c38cca98f30f5c1e88af118f127964f28c44a3c731341ee8c40a3c3094c5a351df985630cc8288c1ea3bb04440398828a3b73d4c32551d988163dca8ebc5df17cd475617781289303011c4c051d3809e43ba8e7c0c101b147360268230a397160c80d49818ab208dc0d54811902226042178cb0a38b030c06481108f1f15343c751a382160ac2413c14b029a209a8cac14b029a14ac2968024a24715fc2eb50ef845e4652875c63b0559432e0a5814d031e01e40124fc78a9600ec7e38fb2a07f13b40b84c0b80e646fa429c3d510a52d6600480c0962301c40604b0395c6448c63a4acb89960cfc32549f9823e181c5de49e79e260de24eccc4d07ae31124c1c991017624ea4c0c427084a326a408c4b3095212842578b5516c2108c5a842318296051c11846e5a23e1b9413046c7849640fc80345df8b02406a1f8c21704c10f261f886f882230f242ef8111104620445e5814b029a1b1c0c6804103aa07bc01283991046032c59e8985178a092451646c78792177c088882317aa2f2c2ef81110d8e2c341f780351782084c87586bf0d3610dc0658b3c8d8f0f242ef86c70222208c04188108d8f052c0a686c7104f147428f80248d8f0f242ef811110462044191814b0622053441380250a561b1c0f791ca8d8f05340a58827004a14ac1e486c70b8120ce608842f16811b1e0a6814b104e00941cc89e70792177c088882310222f2c1918311041a08e40ea88330d8e31c480d8c81019632e2419d01b0732324c65e80cb085e2d62363c3991302032c6288851079e308c5a88c9b20a61b1c419498193ce406a413c3c906460c440c6852d2395208e2ab8043159520464c181110bbe2f2c19183111046063411c880123a6204410980cb031e2c54581824910092046293818d1ebe27e4408482386220c8c2ef8823008208e44c1882717962c445868bd50426447c35f86e71302276483491bf17d620cc59e4b1180822f02411c14d0296208c01249f9879e301a4c2c9d917a9260e5f188278bbe0f2419183110a9a167429089e7008208e42df41118bbe0f2425984a1104e063c8e8841902222c444c189f91951260e2ef8827031e47445888c75029605346058983008200941cc8c8f079e20524c1cb111796209c0888c0b0bbe063c8e88c750792168425984a108320c8c18884af047247548e68983007e26041d085c1130a155423a4c0b8bbe209c0c791d1079204442d084b309421064191814b062205340ea82390106009428e85c09623177c413818f23a22f2c0a5814d161a2c440f181d518160e6404180249817432c63c8c0b19260fdc01a82130a963ecc1e68f4d0745432e25984a9094212bc58e90cb14e63c9438b85670d06447c84350cb98e230142b38cada196447a58ec3d307b231c2588c827022244a406e49f98b4215342de41118bbe209c0c791d11796052c0a391a3195a077c0ea90ef13f22c445918b2b163a2c6c01d853f07b241443b58f571ee20e940cd8fad08a60a14582803f022127e65e585df104e063c8e891a3195a07548778f5d13f2475c42749f989662f2c2ef88270942063c8e88419234632b4188832303aa08e48778f5d13f143be5908c75196232a471190eb0ac614f48644cad97be177c413818f029605346568041004a0e648e74cad9796177c41391a3195a063c8e88323062208e487784b3094210644fcd1c5237a0fdc4fc83cd07b2324a8ded1bd18e132b61068cad23b24752656c041195947668ec8f5d109d47661db91c523af084c2118c10a3ab2c841098e22a3a7475458e51cf97be2f6c8e3c42317d5468e413857d0bbe078c7e183c89b2703dc8d148a597ee0dcc5e74827a37e209a427c4b3095212842578b1f0426421a413c84f114a2f7c2ef8bcb0792364c4138c51216a264c0198213239e447c35f86c30d361c548e98a73238d474e2ab804307620fbc21b8b5100862b1a8e7cb59049230aa4c9cbfb04922d02413cbcb1b260c8c4278311114a08e44c98527104e084c7af8c0693272f7c42785df029605348e78993004947460a5814d072e010c0124d93909e2f7c2ef8bcb163e2c54581824913262b1e4f38f5e932712cc25080430832020c4c8843d1325213e5ef91bf23a20c8c8df84b3158e0c44452823917be177c5e584a11b26213c20c91d307ee475c10989f8909f364c0a5814d0086279c012852d109e175c62851d7884a2d026c9c14b029a0f348e9804313ce009429685d718a2209c1098d92958f0c4419188a504720f2425984a1072e14742958ac6a3ab084c60251d3884a2d328e8c425160522965ef814d02963dec25984a1083206342ef8041004a473c586814d0296063402080251ef62f541fb83cd1149473e1cc8bdaa39b052c0a68801100600928e5c2390b8147168e28b1ea39315347a351c588462caa8dec423190146ae1ed91aaa37701fc7e89006a37332c41ed8c80a35743ac7a69084a25f30cc611842f168544662a690b90b394096014802f163933565ea83d117b52d9664f8cd5085e2d92600cb1b18c2317460080590a96)) (q (ReplayFast.packedGroup 6 0x475c08e823109420e6412890cb00920114023867c84a3047411883e7094209445f3814b029a15bc7bd875b1c4632c46248c270a7e1d3a2b7cc1f0c42015c2b7807e8eb7155c206456f988231443b1425197ce214c049813d028e0534004805100f201cc05b875b046e2bc4602807f183e09445a644a187ce08c408e8be7028e05341cf856f0942002402880730eb6103c2ef80b7041a08dc03f8fc717fa264c3b1475b98921d6c61344a18462475c250475b96aa333c3ad44a18ade14f41cf83e704620e6408e807d094230646248c5500ae20a402381fd237e47844c8482997ce103c0a58147029a009405b818d041a3f1c5fe44a18c423144250805300fe1d8e34886950bb61dbc84191de89432d0c250874f80ae1dea310c07d017212840638563184e015c581459580f241a22b7c11d04620e648658047008a01e41f38be70ade2dc45c1840f237e2cdc0298fc7041a170a2b7c231023a14f42ca86931eae3dc41d280790732432c023853d0add16562c4807900fe46fc59c44a1896612a425084af16c2031c65843e787ce00248df86208adf16542b7467d829230145bd853f1902158c2c8876b1ee23eb40988c5d0ec62e8a310c43b00fa037a2cac0f7033511e629e86d287cf0f9c1188399023a2f9c0a5814d219616541f784150cfa1d3c03f86930d223d5c2ed84791f62301460f818d0eb6009403986208e9f052c0a6805100ae00940c68bfa8cfb04741f3859504620e64865867d17ce10541f786930d2a3d5c3b78fb12182307a2cac2310732432c1f3811d028e053405b820d0b2a1d2436186950cfb01fc02b8bc48b2b2f9c0a68147016e08dc1cc90cb17fa2fec02b856900fe1a4434a85db0ede1d6c840867c87cf08c41cc811d00fa2f9c0a3814d004e00bc016802b07ce432c1da8415016e08dc5fd85950cfb302c31043b5980a2dec2ac8981046e06bc1508200846304745f382310cfa009c017802d00560ed435ec41517a90ed60a3814d016e08dc6028b710aae11b41da467d8cfa20a45f386bd00b201fc3498f570e9e0fbc7eb88528e9f016403f86931ee23d5c5f38093028e053405b820d046e1d243a78e2315e2301235ecbe7028e0534647840f018e02dc5a8820d046e014c603807f0d7a1d2233ec8290cfa1a4c57a467d81262f9c259814709521284257814d1eae3dc433e8bd51f620fbc05b820d046e1d243a790868cfb2f9c259814709521284257814d0aae10541da80b708d6083411b8749210e304c02c85670a7619f403f482997ce168405380a9008e01140248093029220a4349807f00b2015c02a8b7f18462e9c09b876318c120a65f38f7110522dec602853f0336170414a8555190920a67ab874f16fe04dc37d8c610c6a327a3a7c13d00b2159c03f86910d2a1c643b78b09078111e61f7840f082a31247d88c4087cf051c0a683e6846304740a58147029208c40c788290e9e326c2b1847920a214f43b5876f1eae1a541d2807f08a6014402a8ba7024a0b2c630813720262dfa23ccbe70296053463883970092009423c8051222d1d3e0498be7027a051c0a680590ace01fc34986910d2a3d5c7b887190ede0f044ec8b0d161232043a784150e92083405b4b0989c6159c29e90ed16120e8a586c4e30ace024c09e8049008e3204608853d21f643b4584c3e5220527665f3842f0846414460689d90092011c61749d990a6051c0a68621016e031c4cec2371c45214e207841518e920a60c78be70296051c0a68027005e00b43a78479085e18840388025072e30bc11b80b7081e108c63a44798966051c25484a1095e0534843847918e11d3e0a3814d190211e46084621828e05345a6847916810f9e0138620846304741188c4518aa10bc1f38b468c4300bc0168c4117fa11e620a8237016d0f9e063899c846308c408e8beb00ae2f9c0a3814d200e1dec36386cf0a7a083434a807f004e02dc2078415237a31d2118c11d17ce051c0a68c23186630345fd8237008e02dc2078423184d04765f38111001201448ee882900e208c43a7811d162a308c6198029084601fc61386950ede2bc48ef411d822220a4038823117ce47743a7885300de04740148b17163e2c245998b2b172e04d429d8b1b0c422cba08ec569022201440048be700fe1a4434a85db0ede420c08e824b133a2bc48408c40823b0444028856900fe1a442ed90290e321a4c03780b9001201f45f3813d19362ed41c883c109c611e408e80e108762bc41f38c8090a704440288c4d164630ac65e802923751d3e088800913b21d3c6658c928e9f0f5c8f24231a3ba04440048be704621d3c4ec8c7923ca324a3a7c82917ce1684088806f00e24774028874f10a62c7c6118ba7005201fc34885db0f0e448c6514853822201448ee882900e201bc5f385a104621d3c0048b0d17ce168405c802900fe1a4c34886950bb61c643b788531732448c5de904f1fb62ee431a8b9e90a7159c1e084e3072210ec5f385a10b9204f42b8847910a6405c08e912307ce2bc4644485397ce2bc48408c1e84632f9c2d08111105201bc03891dd10a608c43a7cc9318562ebc3a79123198508c68ee882910a60444028800919521b3c34a807f204a00a40158231160932a68ee882917ce1684088806f00e2448c6548c23174e1e1c6514ca9822220a4037807100a200248f3485390a6) (ReplayFast.packedGroup 6 0x1d40e54bab81f604040124ba7893605925d1c4eb1f4d2e7e79b837a973304ac0be47658eca01c48534b979efe2e263818b839e223e92371c5170dc52dfe18e830f055529f60be8f310255257653e811912b92dee08d8de4907b20ec41e853491bf0b9c54144a391c6237c29a427d84fa17e42514b718c4a2cda5b2c27b00492d862fd863c96bf3e941af918e96ab135c0b246198bde0ac230bc6190c2d0fae1f483eb04152d4602390da94370d4c50d4b4d9e6e0bfa50dc35114352d1e59182b096870ca479d82090a692d067898374967b006c09545e78bce14d259cc83522463ea259bc4f306de198a082c10502c9185e30b8534932713544c94b3386a23ce2597c68d06f12cae1b5832890671ae4419470186921c02593c11f09ce05ba591c31d0481184630886150a6911a613c846896430d240b0429b83a60a6a58fc56920112c7619991b48d530cec3544b1b8a96436258bc56721d92c561ec8f248147002c051484d86ce2132586c4db1e552c2629d8b268adf15242b74b05805a46aa581c3391b2505b6273816c95ff0cdc87f4af9868e44e257ac03321092b9e02d901484ef062c13b499b8676266a4c2c4ed13090c1e1ae8306900f0cfc4034ae3807643ea56fc06322652b6e03b8b5e95ab130c8b846fb80721bea563c0691fd527e619e918093cb0d2c8a0470189aa1c0214fc1e5053d15c6030857093b70d9c7e242378ab208da4ecc04f219d26760278fec933713248bc4995899241548bc499382c2058c0448f60930b0d8c32a4983867e132c3528f1502a644dc78f4981898603d419f8152860f1394183493589de0db432f48a58cd6137c27d485b8c260b62429c4db0f21194e7cc816e892b1e8c32b8653092a0afe15f86f6909f139c08c816e909b09ac1c3484b89f63e4432a483589e60dbc32f483387ca130424c4829863a0c340cf823a90230d1c17d819f1a9644e2403c4cb02a9119e026846722c1201626b81628ec70dbc84544118082079c8774237808e08dc0d74405880a104425a475b839e05f2219c4e3089210cc23f475980ae420a3a7cf571ee2418235ec06b03c6411233ec03b0a960e92310c0691ef9183e2c085d28adf0a540cd456d8aae325a216c1e505590ed615c81ba84c301bc060413d8a9600ec09e40db885a036c03683b5158d047605785bc81b7036c568811d04c22f6c5ef8425238a2cf2130c11d076a15b45f38311063e052403580670ade18846118c8f16a2414c12486cb0c1e1b9c58e82610aae400c7dd8413041a213c23681ab035e07ac156462180ce2cf42b6811d0ade01ac03480510292183c1c88be7079e0f4c63a8c271756155c7dd8413030e414c2368b210d92423c5c1460f8102260a2b7c06710b5047608e8be710460344088860f0ade2f2a307c067167915be0358985178a020486f456d823a2f8a1dac009007a044209ec6fb052a435a08ecbe70a9a036c1888319063e04742be8f8d0b3a18cc0f181e10c6e0aac56d8af915aa2bfc56f838305220dcc528411d97ce12a418c811d0b4215dc3148637171104765f380db09520c6418f83b5023a10b4033806918a202047e185790c76198c16b813c894314842df442d81b62b421f3c03b0a963eca08ec0db17ce044408e803d07ce2b9a08ecbe70222153406d91950c6e16f4207811c876b2b6c6228c550c42311462a806713b504f60a48935133626544fc898c823b46fc4f291bf063204440a58311029a2b9c628803d070e04740fb88a510962134012411d8296053440288070049036e5f3813d085a047403e84a1076a104c81c811101b601bc2b683d516fe04c45d3456d9ffa2eaa250cbe7094204f42168af119a910b68ee811d21f22f9c08e842d027a2f9c209856d23722f7c1ed8427169915b65f383990942432c08e857b0a9a01f40a3814d081e19f42ce413d979612845f3811d027a0e6486590f90bbe3144516413d827a2f6a216c57b203504f608e813d005200ac216902520722c12216cbe7027a00b4017842d08263012216cbe7094204f40178147029a08dc35e80b6827b01642508be7028e05343078759027a2bc420780c7016e083411b88331f8e15ba09ec7590c1e0edc5e584a1023a1d3c4088be70eb6063c049814b029a01c40128397238e016403f86910e321a4c7ab813d196231d4711856d21f6152c1e083e5085a440a3adc1d713011d3e02c807f0d22176c3a7475997ce42d408e460f80b201fc34885db02222f2c08e807d17ce183c3ad875901b51d6e5f3811d0222183c02c807f0d22176c5e584a10a9a2bc43ad87630afa016403f8f8d10661a4c7b883b70b3a078460090f70c662d923b1c3b7225e3144899475b80b201fc34885db02221d66038874f97d6401c5e2460f802e00642a685a10aee14d42e984a906320c7c257860e8cfb02dc31d823703f118868df89da8adf32e464044a18012044405380a90b862f9a1f3c0090222011c207883522310ed61da83d107b6323a1dacc7107aa31d2128c54b21d108c641a8fc2823b01f45f3811d0462104c8f18be307ae0f7c1ee8ae310a631c41288009008a2dec0988c7c84a30e645f38147029a432c05b8c1f018e083411b8569169a30143ac802d0ebe1d22118cbe3023a01f45f38147029a08c41cc83e704a2009c017802d0056432c42983b5016e1d6c4ce42518462)))) (q (q (q (ReplayFast.packedGroup 6 0xd6c111520d993e1e240b7520b95fe1e2442752098af60f0a8d6c0bb1b2945de56a85f522ed31e61778c788147051c0514ca9868a32a21fec36107f915be01b856e909b0d0c426444f866e46b2140c281089d430e08a90c2848701bc12150778b3241da4cac33b1329284e1ae8a12a3ff0cc48ff4f9389be3e4c27d520786ae0d4c1a88a1ea40b0cf4324520386760552900cf7f129d2ee61998bb88027004c00480b6a3ff333c0aa51fd89be138426d8978a3f711ac15651f99e7a45fa8fbc355109d47d6352880701260d1c11f831d13053c364c18807063a3c328f9c75309f947c68dd84fca3df162429a4d1d9a360f3c68e4ecb9d8a0f447654b47968e0eba7a2cf450f5547b618a830b055547ae1fd8d5aa3d3039c08551e3831a478a226c3571f2904161a4810484f7113413d4b2b82922caa8f3c10b055d47961988154a3c7064411d4f9986663e628f0c7470c1947768ee83aea3bf15441d941a3834601341574f2586ae3c925a3c04f168d212e26f884aa3bb0d24080804902b9475e1a48c0d055a0aac0c68baa9287250c2db896ea13b02a4012427b84f642724c7c35f131d471e1aa837aa38b2cdc1b783cb02f92d0e1a38b42a37f155c1d651bd862a0c2c15851bb8d5e05ba111c4e1044605ba857c63f04f242ba8dcc4db09f546d602f83b4968f0d1c024804d168d46ce1a4814716cb3cec5b28328a36309341248e349e4b0ccc7928c2a900b02b440251ab9e2a45fa8a8c9e702e10c06270835506012cf60098b3ca22f13544f2424f86be050412750ff93363cdc82850df8616197a7a6c26b1eb52ef611f804b22a10b0e19f86a51e2a201c5de8093222d089e11386d4849f3c4437786f702d6093c16149758a9a155431e495d92ea2572128cf4d04a1237e62e812a8bd343fc46f8a4e859b0d4486f4227906a0d14654836f09e605f41668c8f21523ea40a3863f0bd20ca404682271efa05722f3cf2f0bce12d2141c283065117a607485e90505465616c811502e5433e1ad90ce8e171c2c1834b5586962d5232cc35d0cb144ee1a18b5c9c3304cc70c50b786ca44ea2eac3330c950a6614c85d4848b09141614fb98b0a3ee27d8c0f71e59315610283350cf11b561a290b68c9b09cc1728c548bab0ce432642898bb2162a10dc6d50cf20a2410d45a19e8e16842ea42558d621ad433c86df04e23ec412a5087a10e281a5a6c2e9169a2bfa8c7c2e91b5146262659156a3030fa489150df85c6437a8bcc6130cc50b1617282c4a2e319c45ae42678686099c84251178b5a08f214bc33701e60a5c57f508586d219c488b45ed86ae4212227c44f0bd9459e13982e3236545662fa84c301ee456232cc4e50cb1436686c8f3d15a9455e1748ccf15fd330e66185b8a28306340c781faa2770bcc1c14f29957a174451d45d58a2e1752145c7950d460cdc794828b1e3d44e608c813aa26f0bd416b513385d22a52897c57b0a6909665f18258a22f0bf41c14fe18cca3f8288ac36d0c26440e338865e9e170d9433886131e1522ee45d86a6a1ff2a0c1718a9485ff43a4352870505d20bfa87dc553035943b62a9823ca1bf437c38650e989962bfa86fd1b106e9436619b84c501f2054a86bc70521a30d441bc4b2786b62c9a376c04f21a10a5e35386ed052d433e08f84e7058a455c0b750cb8c020b12216c42d05614306004810aa14f0ab402582aaa11f13b41b1816ea07f0d8c81f44ab89a6107c2558474a117409402082a8a10f16dc5564f6d8bde3db24bac11b022e25d2842cc1f0cad409615490250355420e2ac85be8cb3181c32c506182460484012408d811a4452059c4d7069202ca613c3490202309a828c32f06f522ee350813a917322e445d8024982713b41b18f110f46304a822c36d23114096154855d055940561b582d6a02701dc0954b2b84f22caa804c6010c793c6e2748f1a9ffb07ec101806b1ec90fae1f583289fdb00fc0854fb183620b5a24ac3610dba12527ccc3570cd20dea7c8c67118b93c96793837a9e473c9c78f4e4787ea2b8a716c3671e2d364e1be87aa9b03045409d4d4b89e63cba699c2fb15f1333e79b837899971124329c4e70ca532e62628cb899871dd43b64cbd898a0cc465cc0f502a532c60088023021532a61b3838499470c541c24c9f867e3ca264dc5ef0555325e71c82bb1cb5324e1e78d32988b0cfc6224c8f82fa01bc78b40b1868e0404058815c99131e543d18306990b38b46c082531c8d30662738363060e047c60c429d853a0ca2640c6ef0d4531f64c187a698f309e430982d69883310463ac069025531c603a87a48d3f1cd434f4c619e1e466262ec6131069315608b82c4820b13540824c5189da3e9a626c4c707f2192a624c35105ce0de2622cf291e3e186607786188ecb13cc1b78764988309ec07282a898670c741584c2f89e63ea441a817d1e2e1724300811501723c8a615c3330c91309e0d182a898470c5c12043fd89d20ff260fcb2f0f593066787816e9827261489d816e98231c141bd4c0d83262d92605cf3d100d301e08a82d8980b126c8b342098c86082419445fb868e069c2fd82aa98032be40e54495892a095a5aac0b516a92ff65cf8f2897f7180441a4be386de02e48534bc5834e17ec1574bbd8996192a5dccf150c952ed6265833f176a054a059c10101652ed679e8f1e975f) (ReplayFast.packedGroup 6 0x176c3b48799076a2fa2307cc291842476461843b58c860ed22eec6430c7e183a214c1e900be2bbc56c8acf0f0e176c3b4856900be163c29e853b15ca2bec235910a876b08bc84142b9835e07a4190831b05aa017c320863f05720ed49308afc876b190431f83b524c230e21dac3b50b0a10a21dac0570732190c320863f031a494429a85370bba21e430d83b5177d21e6320863f10f11776320863f0bba21e630d8cc48bbb190431f83dd0c36322a15cc1af03d20c8418d82d500be0ae492885dd249621e41eb83dd18e521e602f887915d1177667885dd110e2bbc56c909f15c9221e09a85dd8c8218fc30d8bbe8573017c15c8ad90ae704d45cd42b980be0ae42bf8afd085304d45df42b980be33c40d781e906420c6c16a858b0ae60ae45678ac117622ea45db83d70bba1dac3b48f570e323f642718429110e2e94885813708da2da2443c3d70a7a00bc1d283a3089221ee79584c10e7921e602f8aef159e0f3c0998ae50eda2b322b9c5612052176c3b481e90ae6017c64a8c9d1f0a2ba47e083dd192231cc0278af10c4a187c64c8615994e1914650457383d2017c2b945dd959e2ec45db83d71f0915ce31f8a8506260c6c53a86250ae619a41c28a6e8ae7331c1eb8b00835f017c1008599035d098e160847b18ad06be0c6832106360b5402f82010aa618a432186410626494429a83990c6618dc1c181af04c617742b98c63188e21e465345738c2a0f445d28c5f190e11ec2b9461595c22b3c15d847b110d177657e8ca507a2322a131cad9184a0f4461041af86420c6c16a863f10f622ac458860718de30e415c8bbe80bf07540f381eb00be177413181af1ffe1854928910b08da2e3c631901917512e3e7ff861508da400c1e98c1b0afe493c2c787690bb62e3c61f8c1d18d631648034b8f971e2e6c0998b76971f018c3a68b9d200e2eda30ad24f0c2a0f3c5d28c2118be408c2ed87690c3e1b36924858e8c2b493c30a41af84c6177402f81eb03aa423492781af0d9a18566318c25175231cc30a9022948b0e0433b491788a61222366c3cf17ad06be02083130642157c88583b12006114c23682ad035e2d543668c6f177e04cc5c846cd86260c84156831b05aa1b3460e8ba118c62de4160847b148a03cc48b46cda49e1b345cd8c2516ee30dc15e847b05262912366c2bb0d9a2eec5b48ba90a760a4c2f09037202d1b3681186cd0e8e2e3c23d901982662e025c7c2bb0266291430685f1171d315e1258a188edb157c80c46158bb614f483f4263a0e2079c0ea81eb00be177418d832104c60b5c31081290c2a1db450aca1507a60f646394a1599220f3c63b476d894e0c6c0658f168c2b493c020832506260c842af910b0762400c22982ad035e02bc11f85ad104618541e98cb71836493462b8c29170a32d415d85e120520a4c81b461586260c84156831b05ae318c6128ca51702328415d8293148d098e3b68c63188e3094131857f193a092c6238c6306260c6c19086250c3e18541c18ca7194218841b98b81055a2852131d25118e618941ec8ca719220dcc065826316a51db692786410c7e0f3c1e9876d24a2186c61082b50c3e405c60d87708edb18542bf851700820c9418983210c42189430f82ad035e083460d876d1886312c411840d047d1db6927858f0eda1b9c13290e506e62fe2872cc1d18d631643634c1b8a7214ec9248cb51046334250ac293141517760f78be480bf07ac0f381d503de0c6c19092550bb6306c6338c2d189e017c5d885dd192a3ffc66282d7142a41ba2eecc1b03de49542ed81d5185a079c627863f00c6405c80382b524ba3d0465f405f8c8618fc02f90e5200e15842ee8cbe983749542ed81eb03ce075418d83211836495c16a925b20a615a492c8ba11676497c5df82bb202e06dc5d4824b12d62eda92fc63f1ffe2ea403190071e822eda92cc5690c8618fc02f90e50f0e401c635925318dd495e0ea850f0ed63d5c92b85610ad24964927525783aa079c0f592551836495c92d925f24b949862c2861aa4bf176c8039029056a190431f861b0afe2fb292ec1eb17a249542ed8fdb17e9496e0ea8bc6a4b30c8418d81d503d63ffc16b83990c8619040c692510a6a30842ae8c370df618845bb525783aa42345ee8063178d316663180631839315e61480631921306e2ed8c1b187e315c62c82bb202e42346234c578bb618fc7ff8c47202e0ad47a08c57085e108c5a480cb189549560f787690a1e2f92929c57f0bb949463218641031a0e5c2af8534942b30b415d8581197e092c50a524f8ace15a4612524d98d2208c632524b992a31ec1e88aeea49314f429d8c86a48f15d4573875f07cd491610a8fb2a4871dc482952419f2e12d23adc2cb0eb525fe29e897ea47f0d140ae424f86aa0cb41398375049e1c0a91ec0f5117632e291dc7090e521e4291cc0f5193e48de3988852a2070da4881523589e20d9c0be5233805e150c1d2419d806e15240ce5231868e08242eb522f863e0c6416a522d95ce10dc34d86ca8a2717dc28985b8a45702b420d5229805201fa910c1e92441489e016807ea44b08b44ec522380ae01fa910c22d16a1487e39e84849fb315d47ec521d86de05f290dcf4522e9486650185b7154d485e1c28b5d06d2186a90ac06b0395430600a90c0a4270d048f68384a4231cc427c520f822e)) (q (ReplayFast.packedGroup 6 0xc9c253831b093e18fc190818d071e0a9c29e83dd05a6070c7dc85350ac21604287805100ee01cc0368acf05be2b2456c8afd15ee0b0412981871432287c0de85cb0c06412a287c2a707ba063416981c307962b643218399094e127c25883271f722bf402f831b064241c456782df058226ca100caf715b2080456e43cb80be4512169c2a707ba15742ac85170a7a0e3c18d8321078e4384028807700f201b45678ad915e62bec56485690bba2bdc2cf825305a62bf431582d502850b4e0c385e10582145436881bc854f2f940a2c18d0aa60512100c24b1319050e320863f24c1017e0a1900500be2f720e1c6430c820e648f741b78c7e174a02fc05f15a606dc0a181d717c906ee321863f20c506de1eb850f028606dc92885870386070432186410abe0e5c7e983d70ed21c643b786950376108c5f641bb80b201fc014802b0402045409581bb01ca441c5c2420184022cd42b88b0a840308042b89107196d08068838bac83772c1c7be8b0a836f0f5c02c814303a606dc62f897f005e06ea0dbc20107ae159c169802f054e2b1409b81b6854f0f2c153802f07ae159c09b8abf036f25fc3b587691eae1c640db8fd716ea1304224845f07ca138c87143cb8aba19042ff845312fe3d240db42d38402321c09b813516fa2e942378f628573190431f858705a6186a100cbd707ae0164017904f03771dbc34a807e82872f1c0a1805f15a506de29e83dd2039050e0dd85db0ed21b3c34a81b70ad2050c31a82010b1e015c29c853b054233441ef922908262cc2100c1430c6a06ec2ed8769036e15a436641bb80ae06dc0a181e504020f7c1ee83d705f606ea151cc4b20a6401c15141bb8572310c0dd8c4a8573414c80382a3037631cc2ee8c82837706ec4ce42a3996632444b58b568377013c192831303750a8629c853b19a2476465a4201836e050c10082a107961de2150c02f054108060db820105460ae41e5c057028607940db8201179a1dbc34a900720a615a481482b5169e0f2c3c38ba500de3df403f802b16f90f2e64186430c7e494c64542b9836e0804151876f0d2a00bc91142a3a4921b4a150c53d0c820a8c2ae85ff08a60e947a486d28403050c0f28bcd00ae06dc2b4814303da401c7f4820105460a8466b8b8d0a7600ac11bc591209a488a100c057200e414c5b1855f072e15a4814864309620c9c253849f031a0ae466c8fb9193a42849148b2d046e333458f87690e323f6408d8bb700de080215cc057200e414c5b192510c021e1c2c58bb700e6080459690a12451080602b8237011233347bd8b1f01ca1dbc5c68695005601fa0ddd10715e208fa0dbc14303da2f920d7d2510b0232fc10680570d8e313a0a1c1af02862f920d7c599031a154c0a281b717a2190c320831b0642494429a81af184a18a416b8ca50576223a0d7c1af07a222b20d7c1af0c52322a0d7c1af184106de0a18bd100be063457785530b32190c3208535036e18a457e41b795b206be18d83210c020aec16b888e828b190c3208399225d050e5e881af00be163410081b702862b64572814520e22ba20a2c05f12fe14f41e780630ece2bf42b4863f0ed2176c81482b51e822bdc2178423159203345764143836e2f440d7811503760e442b3805907ae2f5c017853d12fe1dac3b4876f1eae176c38c901d07460f04260844907ca138c0a186fd0d0e12048108bc68287050c0a28ac3030e1a020ddc1b7035e06ec8388c7283772f440d7853d07ba0ae430a81bb1eae1dac2c986d30796493a0ddc1af17a20ae430a83dd10f216140dd8c370df62dda0ddc3dd0a7a190431f805703760ad409b9261170121e629e83dd035e2f4415c861501ca21e402b81bb056a404c5ee4879984a0f2e1e58c388c2b0f7429e831b064218042b282d70b261dac3b48f570bb640846128c3700ee1bec7be8b7685730f7429e86410aba18542b285930ed61da47ab85db203a408422985ff054e0ae230ac55d07ba14f432184b10c820c9c253849f031a18541cc85351f7215842c9876b1eae40742c28453054e17fa30ac61f1949161609b8b90885b190c2588327094e127c6458c7307323ee215cc13716ed06de02f858d040206dc30f831306421db4216826913390a2609b8b8c836f06dc1db92510b1a18fc14441b7a4a215842af839700be16341008bd10c8612c419384a70636127c31f8321031a0ae456c8ae91f72160416b8afd15ee0aec1da8a8515e61e643b485db0ba206da15cc58517a2017c2c6820106260c843b6910b08d610b44ce822f057116160d790710a722f449288561184a15cc652861f0c4a18522b9c77120410ae609b8b8a835f017c320831b0c7e0c8416a81af03d20ae45708c1d18ce2e842b4857318de161443c8c5f2102221c9308c62910f15a402b888690f3017c57081e918ce16142b480570c8612c419384a7093e06341cb855f1f72318c43c88878ed2176c38c909b202d21e602f8ae103d2319c2c288790c3e31b243cc56920f916161ee83d718be318c2c292508ae7017c15c8ae1183a2e840d781e918ce0c4c19087870bb61da42b9887907ba317c3b6899d23f6442a43ccb0918da2bac0988b788ae706bc0f482b918ce30745d087870bb61da42b4822f0f3231a2214c3fb07450ae60d781e9057210a42b98135176115ce0d782b9085215cc2b284292042) (ReplayFast.packedGroup 6 0x1e06270835b23e1172e02e87d08acb13443e8445988463a4a1cec4cf23510e3645681858732061202ec399115a01740c2c185073a0e345ed83cd0b950e761cc8bdd079e1d7c5f2438d8efe1e042e54185872e2f5c7348bd50efd01764568399072e21e43af84591cba397c73083d71a0615941ce848b0ea61a9464f8031072e0e6472e838d0032004404280d5019638f46c1805d010e22e43dd8187030a221a1cec56508b20e5c1cc8e5d115a21e43af8e6107ae340c72f838d003200443d880d5019638f46c1805d010e021445c839d1b5600c43dd439d80220064456839708b20e6472e88790ebe39841eb8d0310f6397c06a808510d61594049814f196211bc1ce48b98d9e1b0c829911f110f38bc0ea8e1e90f711641cb814f050a21ec0798daa90f7008c00881088acb11641cb83991cba22b443c875f1cc20f5c6818e5f01a2355a22cc8ad10f21d7c2b283d1079e39e468480d1115a21e43af8565079e35741e88d091cf214ac28e80d51c86116410682170b7e3a0a22cc8ad0aca0f3c43c875f07a2342473c80cb1b12357443d80350a56149428e852f086e1a6c38984590ea6122c25144599e2a116478f8547074d21ee295851d07de0fec2de8e828acb22b41cc88791cd61d7c7368e7707ba34141cc80190022189431c862f1cea394473980850bc2159429e814f073221ec71081e703aa38fc718853d0732032c9218d8490f70e64011801100760a4487b86c10f06410c2fb90b11b591d7e1cc875f0c6e39da3afc87b0a4a14741e886371a2218a4319863b1d363a642ce8e5b03de078c7158e39192e00ec80b875f21ed21ee1cb86371cd121e645687810c6e20f61cc8397107a39741e98e60907b0f341ec8e6c8f030e641cb8e69079a39da20fc3dd19250e7629585250a3a008c00c80110a5e007c1ce88b9083e1e7c1be8c9f133603bc41e8347033e30cc799441f8a56149428e852f159645fc2d6878110790e761cd8397073a134c23a841f01de16b4307c60f193d1e1e8fc899a8b97172c5ef8be10efe3a023c0c269033e08f23bfc5090a0a3cba3bcc6a70e6e11723b9c7530d991b461a083868d9b137427d464386ae0de21fcc3f91cc5190619f86a51e2a31344034615887e2302307cf3d159511663528f15193e116478f45dd8bde03bc5da45cb8a162fdc28585030a0e2fe4797459f98162b2a164c459074d094601c854b04a20e9a163c2c9058d144e29d82170b1e1dac3b9877f0a25162e07b80f311f5161e4d080f511e5161602983df00fd15e61a289928ae308f44fd43b58a860ed228ac4251b1d038e0718fb68a1f1514922442d9ee602bc4ec42bb867e3ce4565420195fa0aec10044299b260ff21dbc3b7074508de2b482368797092c3ac43b78e22488a0dbc6430aee06da1dac03508510b4e2e889d6857b112427182a787ca21ea151c2d71f69017e1b98a98800b017c00289c284c7174455141af97da10bc59f4145828a0f541e88c76828b2bb41e68ae4800b06bc002805f0dda442c81c8262800b051400282a197ba2b4c1e88bd684c70c4c19085fd21d506be0d78be4837b06f45ee41c39f822bb41eb8c90835f05140d781bd87ae2b4a0d7c00517b9051600283cb028a019c31f85d9035e32445a98427193906be31f85d9035e2d5c2118b62835f18fc2ec842f084a32ca0a2c00500be0c9418980d101aa2f740a283cf17ae2764411823e828b00141e5806700d601a402f80d517ba00643218641031a06bc5d88b9d0aa614d42bc85770c7605120d7cbdd0c8619040c681af185a2d142a985350aee10bc61a41af97ba0c6c3218641064206340d78b5b1692154c29a85790aee0b7c5b3826316c506be5ee86430c8206345f285530a6a15dc2178bec828b0c6c19082df028a2edc2178b3a828b06bc5a28b4b028a2d9a0d7c1af183a30e461a847b057a093450c41af885e31ac66c814588f6430a0a1cc9518f60f346554005800a0a9c02f8041005301b40424005837a051402f814318f63dcc88581af23a600a465d80050a8211ac66041af828a06342af81c3185a017c0d789d88053017c258849f23a6489420e4005828605140de8c7b0abe1034592802924a2160465f91d91976167c02f89d9031a070c6168187094e0e6424f864309620c9c7dc8cc52216114c7b983ef0ac21bb4142820d08d633042f085f70efa1e0433d869b000a026a0a1c1bd07be0a841cc805f0c8612c419384a7093e06340a189d90abe1bb49288f73221608340e18fb9050a15842c083ef08a60b4c1518cd908d6335c2f085f70efa176c3c39071176d0a8e92885610b1e015c7b983ef00be2764106876b0ed21dcc2ed9027076e017c1da8caf23a60a8a1dac4a70732063424f864309620c9c2af8fb923b23a3c3c3907117650b4e3078c350b3e330c3cc41438286401461041438ad2015c2c787690bb640a415a907102862e941608c8a854306f41cc83b700be190c25883270626129c18d849f0642063429b853903863ee430782a1249210b463f86350c5e0ed416b8c5f191a0e0c62182bb06e6269a150c05f0dda442c2fe82a0854f06f40a2805f15de2b94376910b054e14ec2fe8afa854f06340de8ae50abe129c1cc849f0c8612c41938fb915fa0514577910b08a649442b0805f0dda0a142358afb0bc217dc3bf90c6837b0e6432184b10c82))) (q (q (ReplayFast.packedGroup 6 0x194e10a82131651179e31c8bf88b83150c01d821521a9161e10b8b128acb28e42e88aba84c7098c5164533938a2644105893a8a5701ac0ed903a85470c6c1908601054514960738f310616058228ec2e90b95054607a8150873b0c7418782a88737084c37243999d42388a050c011014242721cbc011014a40ba1c6cde51a0204c46d443018b16161a11ac00d1ff5082e1fe8f0f1f49061639b8724828b122c3a887a307f9008e8568752803f0cb4174837880330c047f9824d1f25004600f838d0022238c105880b0cee1d7a008c38d2382121c00c8b5b072e00444798023099e141c2b28145046a19a40c24145830a05146d7423581ea23420a2c6691005008e1c6801909e208d2008c01909e205241c6848700460044268878b1e5e0c6c7e280c7018605121cbc01909e20524243801f0a5614740118011072e0e6426891530f163cbc41880ad112a21e42e285b718fd0e66243801f112e13c40a4839911e61f0c07a839b10f2133c797888f17010e6e00f8399072e223c6e54019890e007c0118019024e0e6c44c88970fce04641ce88f311821f0a1cec01f073622643f381190046006409384870a561474008839709a2454c3c58831015a225443c85c50b6e38121cdc38d090e061429285e7046a140c295851d07360e5c29988d5073908d60c286650a56147400c82350a1a034406a84430222205c79785c110862fa22f3c4cf0a6719a43ff4525830a19948e085330a56149428e839b0c7e13bc330865b0632179c314850710790e3600f91c10046006442888e3090e224c45588a708920e343f4812706aa04643298b931bde2e54300877f1be6194445888a189de196a1c6c01f112647045ad838d1161214642888a091ab106405785be90a3082c00f88d5116221441ab8ae9897a17447c946438662190a0a2c399072e0512450c01f114123a624f84a70a1922b61b686608fa302e43e8481586ca2052435c2eb1f05094e71b8e9304a6363a3e8d1b119091e0605582388a5f045c3c0405d8cce45fa00fc01f11c614bc405805c8a5f14bc3e8481585d643d2405c20b10d514be7a8852e8d0b0d8c427452f8a5e007c222452f915a14bc41e8637229d14be292851d0b3a20f20d7c6850c9504be0d78bdc803f19d48a7812f0a0e007c31d8814803f04bc26884cf099a14ac292851d0a5e0d9c1c283430b8a1674421801e8a5f149428e859d00460064093880b23823e6c292852f0c7a186c90b8365061a072c16a480b825e0e2426888f3099a1474008852f0bfe0d041c2831504d64092150c3d307be349a0a2c14519222ba41ed8c72825f04bc28188e9115a08d61cc83970542202c797412f890e149428e8023003214342788127115a20f42ce863b0c520e2411a81dd05b604ba5a0c0af083123ce0118011090e042a46dc8f30b79231e243810e9037130c22480f722ed0e36334838c902b20f440a473d8e7a3caa3ffc8c711b6234441987fe902f00640888f2f06260c9400282389007231c21e88b08f6f0dcc72a401f8022007c05b851d03560e641cb88170f6e206c4019155013235d46b78d69163635c259dc13f061121e643c8892889b19ac2264b359a9a0fdc6cd4b31968247da55fc35d1f292356449866b1161232e1fb83f51abd21ce337850c901f397c8f58e7a90170e641cb880a8fab0cec10b815485070d141c0420b8046006410584f306de0a0c3388b4e85072284105880f096e0dbc279863f0a4a006446a84db05063174309866509f60ccc5a587531662135478a88cb0c92192c56a85ef108621cc1778f8304f23002141c20b06de13cc01180191731082e10582828c2b12fc59a45cba3ee3c4c41b42838faa172c26e861507360e5c05684d7083210ec141483d907a0e641cb8e5f1cd60f3c73c48c181ea36623fcc33124791f5633688a08c2b1854141c7f91142235425e8b3a841719c41b48abf0ce2453c1b488c10c7e1f5429580230a5e007c0a383451eb60e1413582f904160a0a460c6710a5614942eb8ff6911f2d7c44c412f80460064097839711aa232c3fc88c1111e047c1d08de68ebf0e5c3af8e6896971f445a588a096bf0ee44494b5b96e23ea25abc3d71a512d4e31b862910692d3e46f817c969719b402e47278e4e1d5a5a4c8df24392d161dc843096771abc8fb4b0b8cda30aa40fcf9d06f1203e0a48b0a9017335456847d58faa12f43db880f103e0d6c905880a966b13e4398844e8d5f1abc27c4b31828e135c7974b2d86be482a592c11b24792c7e0499202961718fc6a54475821211d2577caef1d963482583c5f51b6d2c0612f8afd840a02ec5af4afb822e3662419c4eb0282112441991f695ef09b417b838882cb135c056816495b30d0456c4af389ae466a42dc27906da216a577cd1d07ae0f747604aed87a23422575c3391e6a2b52572c82915f12b7679b815295b309e417582ac95930ccc6244ac584f20bac1b282d49587137421f8fa295830d9c8c64abf85f2464a3afc3991cee1d7c1e78e8894330bec0cf82ae934f1cc424546a986c23e4a20bc5b70d5108d6295851d07360e5c20b8419046a16fa4d0c36d18f1263677e8ef9084a365a479c37f0b7d210e46085b7108523a600c8011229e021245cc1ef0b39221e1b98e3e90f7393c1b98e3c90f322541d0889690d7199c47447bb84d220423d8c6711099) (ReplayFast.packedGroup 6 0x4cc0988d1e961f04644e74af59176327a4f3c9e702dd29ee26186e894af13c43ff499f86a6097c87f485194de19b45418a6f14fe257c0828919090e47dc53d86b10d4a32f21c3cb830d45041652b899f070e29bc57a8a7b020a291c428801f15af0d4c50e485190a22a0c52b87090e522b5a57ac8511506295c26e880b0ea21d4c78887a31e2a2b545238349143a3e941fe895f150a0dbc57a880514f12c2608c822295c33d141fe499f943a0e1c537899f04be02ac4f7499f90a22a0c0568a7909760e1c5378353015627bc197899f150a19ac26f843f1f41267e4cf895f10a22a0c85480c7018a10fc7204add8b6e28324cfc38714de2b7426b8a79015627bc2db899e95bb2144541838714de279433680ad14f227bc56e91ab0ea52b764288a83097613848b94a5790a22a0c1c3866d14dd21ce27788729327097c3cb48519326295c579880501de0d24523848714fe214453d4a5794f229d452b848714f5295e4c9915313de45fc3cd87370b6e131c26883a114fe2c0c2248a4708ba03bc59049938cca454c4f7838714de222c3348a85090e13bc53f8a7b0ffe264c53c895f0b6e48745818a57148d0e1e5708a83070e2b744af914d150a082c50e4ae195c210fc7a88a7895c32b744af838709161d447888fa514390e1e1a28f5114f20e1c1b48a8515c2199c54191531a2a088424389ef0b86011453d8a75075e16dc21e83a11dcd0e1e33283451ea229e41c3826b13de170c2db8add12be29fc09481191bd92bd64458ad522fe291c4f789e5015602c424d815d1e2e05f405e801095bb2b744458a1515062bd456b87510f46287433883fd15092b764458a1515062bd456b87531e2a2b7453d834515aa2b045234af59116285454183450cca199c5428ac1044d28561a284d11a2a28540b04ae182c213443338a8295bb0d9c1a2888b15ba13cc2788a851506199c56b87510f460ff450e4add9e2e323c2b94ad794fe2b3625e91b894af0d242688d15164222548544a45803600543b343e188820ee41f04a15a46a22544ed4a0d8666456c1bd49c58cd6007a455cf2d1156213a460c66b1181267e25b84d109ae2a0c53c843f09ba19b419991da932729fc53a899189ce47dc08c84490d661a1c49ac3b908fd197e277867306d2197a321c33115ba190a479c0ef0d4a327a471c357065a132c334915691ab13c47e2801102f923468d68fa491830d5c42548b18232332a455c7370d65229e4df866913ad22662ab90791f9610121dbc02f07b60eda44bc2170135225604480450021224e78b888f8616058a43cc9d30cda26fa41ec2af13b212aa416c6131269205e03983c4901712e427d47ff899e110c28647e989c246ec27c42c78b060b1c0e447718b46022c1f6401180223c622bcc0110af11d9e00891d68dcb00445a146d380223032329c01116c9185e00891b28c2300445d545e7802241822c6c0110c2d15ce00889928a6b0044308453380223d821d2c01122d9090e00882428573004483b42a380223f7a144c0110a690096008802484030f6c72341c78ad2015c29f802d038e40a417290c50da5071e2b481c38a7e41620dec0e5202601dc7f5836b0bca04bc0ddc2ef1f0506be0e891b682870e8c88083a4825f11b485e405b97f2189402d81430bce1ffc097858d000a0c4c18d832105ae06bc0fd81bb178e06f4033903b05522dbc5e18bd1105a2fd20dec569000a070c4b581bd07be31947118cb70a7e15ca0dec0050b1a07ec190831b05ae080457041bb97f2142c2f387ff0286016c0d7831b062618fc52241af819a21e45f083df211a2b4a02dc5e70ffe04bc5fc862f0dca18945e38bd1167e2fd42b4805b0ee23f6a0a1c12f0ffe179c5fc8143000a2f1c5e18bd1167e14fc02d8767035d050e2f387ff025e1634002814303fe2fe45e38bd1054606be3128bf4830312f426f81ae8287179c3ff812f0b1a2fe400283130642019c06481fb20760aa44cf862f0fd104be09787ff0b1a179c00281bb040606045d78583028618fc4e289910ba22fb20c0c12f0ffe16342f380050376080c0a184a7063618fc19081c700e2060429941bb825e050c3ff90050b1a06ec0de80d117ba2fb42118be0837b194c5e6412fa00a06f46be80c9025d06f62f381bd02862fe43ff90050c5e0014190831305521fa4506863f14ae202c15c828890172e54569813116dd0a26002828918c630246508ca51702205c58442898dca00147f7876b1ee20a2456b8ae11f5a2b32144c5d103760a2463541bd97f2179c0028313064206f431782aa837b2fe42f387ff037a18bc802800517ba2f0c5eb880b163506f618d8321009a11b41d985171f0200540728f650c4a0b620a1c5e70ffe40142c6883d037a0c6c190806b03b6071c82e80d5028520f65fc87ff200a20f42858878907b0c4c2f3831b070220f243ccbdd07a62f82428c4491087130c8bb483d97f218fc33b483180860eba0e3d0bb05b2071a3a7c0e5007e1d3a40bcf751f59202e5e8829117dd200e4f585b714b91ffe5f2863717f11fa600287e9180630541498b728fd33efc148829516f11f9e2a685be8b0f00142c38bff1632086462947c380d6078c81d471195ea1c44914477f80ae489a3afcc550e091b96002853f0a7630520a1ca150285194e0028bc317da2f948888b0e8b0f00143298587181d)) (q (ReplayFast.packedGroup 6 0xc2c1a382d5024e0b04422801d0132094446142c186e217143e6818d058100765a58347001e007412880b71aa90b061ab8331099619a42f142bf86e2171416082fb0042005c15f812b0f9a0cc42ff861916e2209433483790e061e8c18385cb0fc1186627883710b8a1f340be9207061620941988193031a132c33487930c32190a2ffc3710b8a0b0417d881c8583008400b83710b8a0afc09587cd06620634160888311ae132c33483510bc71e4c7b68642874f13c40be42c185822dec44842c18cd20d5c19883790e061e8c183888a857f063c1778b7905b509460078021031a295c31c84870c5e479a107c6f7031e003c010818d003a0afc084820f1c5638e47268dbb16860b0401b8213042a114c6b28e91016e103c20a83ef1d0239a42a583b704a20e9c6888e5b0e1e07dc06185db1d12414c6c8420f857e0d3c3fd820e8a9318e43eb420f841e39221a7c62d0c624502107c6f700ba008400781091b4e0b042298b431796063470d8bc9179a17fc2a482950ade1efc36087830bee2c642f1834d1c8a2ca479d820f100e0d3c35545bf8d4a113a15fc6f705f645043fd852d0a3e2d2c2df832b06160a140c7800f0042063440c862d0c460abc7c1810b1002114c4068eb31d620ddc61e8e9d1d523ad42a487030bc217dc3c28683032e222c10782be90332d2c185818f1d6e20343148f82901b0b9c44547fb80ba060a3eecb290ff6357a37bc00f002e007437b82fb228218cc3b346f780ba17140c687dd107621a417486f705ea38ec70e821510191bde02e85c510d20ba441d85ff111209cc37b8855100243445e4875e901b14b48a087e71ca91f763ee886e8ff72c6c3fd480186a20d4c42447dd85d214b428f818d0b7e1f748a082f510822ca44008b1d10130d4456b4801831a203405687fb9aa208546a947dd8c7618dc72d47db96ce0c0c8ac47d78c6e45023e4c18f03260db489b47c1897a2c2a3d7c25f06e91e4e79183788dff0cc46678cbc8def20ec12f88548cab045423f45ff865a0cbc41545f389be195a2e6c44f0f990df6315883485ef36f46a782191b850b065b187c910c5060e42b884104be227202ec193031a0df4185805d05f20aac410879305ed01761be83651116060c02e837d06d20d3c47288570b160504420886f04e60ce429685270a3e14c410286ff0f42128c25e86672409060e1be83670fe904962e880bb232101762ff837d06ca0da41a786f70282138402e8875108a224442e8339040a09cc33c86b11f4d017637b88010bfe0df4333805d06ca21241b380170042049408b8df280bb17fc33386f709c2200425e837d06ca0d9c1a78183002e008402e8655233217842b585cd10de17cc09282c10f5e1d0c58491e08583063c3e08eab058237e23e0c18f0496045c6fb405d8dee17fc1be83650f561adc02e8c5110bd01763d38f150d4a0df41b287d7105e017443e8f51089e1f023ebc7ab0d6e314237bc8010bfe12f41be836506d20d9c1a7818f031a1f5c3ee87fb0fc21f6c19e84df0cce09cc10286f70f2a192c2e886570f4e315460b821518b51bde3d186f70cae316c1258c3a90030df41b387f5108221bc1be836911ca0df41b2888b02820df4332885704e60d3c62a87a707f917fe2c585fe86fb20041be831307010bde17b91408f6b0be41c0437d86fa2024420881906820d1417e87b4903321041be819103260ca40c68bc1042a2f2a404c84110120e02406c5b7117920261be8341068a003c010818d10de1f34084880c8f6b00840078109031a1ed4404880d81e6369c10a8da290030bf4410437d81b60df479d47b99d3e3ac41098d6c86fb0df43dc800f002e02123f6cdc71bc20a446df47b986820bf4296818f031a45041c487ed0c5a1f9c0618e451caa38947198e8d1b160a44124884686fb0d141a0800f00420df441588010f723f74406437d831e06341be82fd03f12036296851f01e616fc6d9437d868a0d04195800f002e00843da880906fa0e241798109101a03cc095881d023636621bec4cb0a5a147c0c6866515961e7c1be8b3f02a91fb629687e7031a357c72a83891c4a2ca4316882b05223a322ffc52d0a4e147c29884a28b17171400780210b16134446390928b17171433a914f090e008400781090a3e14c42ff88191012162c583411da3c6047411c45c5913a14b428f800f004214c40c687ed09a221bc24385ff021e05841a58af30b8a218443f88b30b6e03dc41c48b381ee22ca43fce25052a3a32430cdb31b6e17d443085b710711fb628f800f004214c408484870bfe21bc3f680f70f9303cc3e447ed802e00846db85f5119a19bc4168b49024a21fc57d87ec96f3063c00b80210326049c80a812a96ef399472e842f1b052d2600b802109e22d225b2cb6511390b0e17182c296eb14b428f837f069616f48f142c38586435a466c7c911c623325b9c60705892dc61aa83570ff52da61ab866916cf2b54793801e96cb19a44724b6381ea03dc3df4b5f8a5a00742819142969f2d3c5af8dd107b6372a5afc3d107aa37325a7cce719ca0f346744337866e455a5a5c00f0042064c0c682ab055217f40854b43905603cc3dc4b3f8b7e2ca658d8e250426391258dc219042e386a58cc52d0a3e16fa430c8610bea22ca162c27305892c4e5898cf71bfa04dc6ce4b13962633a409a8dc49627) (ReplayFast.packedGroup 6 0x9360e68e29009e36e42ba8423026239d46f881370ec239620e6c0311b1e018c7438db9006e00cc29f8e37039a343c1658e8f0aae09343b58f71223e1d246b1820d082a031c80f8e7f00aa3a4a126cd0f1d0e0e6c1268e74873700cc0e98e368597343c0198e371d0e00dc2878f710ed609340e98e74849b0f5c89041cd806638dc74381cd1ee21dac0e9824d1ce9074e0388f5c839b447c4204031806238a40198e371b7200dc0e68e8f0a1e3dc43b580631d0e074c126c53f0ace163a0e6c0311c5200cc71b80631d0e36e401b81cd049a3a4c2c1853f04ba155c2098d63010e084c2e683ef0762002402181cb1eca343c1018131059637c20e6c0331c6e0e6c6b181cd03a7401473a41cd8ace14fc2098e8f2192143a018cdb90abe0734018802b1ac6343c8468e75084a103473f41cd839a343c0e981d500d646dc2ef81ca83a70734687855f00c63a1c71b90530d921a648468e75084a39fc4118f73081a3a3c1f78d63010e225a0e6c0631d0e36e409b81311cb237c40e68e3720a61b3c34a922307ae41c473a41cd8596074c3b08075039a177e73a85830d8d15d65788e7e80c736e40318e750f1a343c7b780770ac304c46f840638ac2392c0318d8f1b72177c73f91051ac600c435e91051ac615d40198e2923b23dcc74783ef042e48b22efc0630a2915860318d8f0ac239fc2ef8d0f0f1a1d622efc0631b1e158473f85df0c6e3a6c2128e750f1e18cc74786451d2d1d662128e748ac318ec72c80d50ac2343a363c42f1d2515c673a84251cfd018e6dc806300de019c0f6cdf10262343a031c7591c52018c0f781ed0ae2343a031c7591c52013c885846b1d2e211c72590d31c6e3dbc73a806321b6083442486c71d2521262a89046908f07a487786371d1e1dee3228e9a8eb31d6435ece370d7a21223acc75921f239d23acc0331c961d640668e7e8eb300cc72580c91a1e0f54062877f0846358c3498e931ee242d40cc8e8e8bbf07cc2b8ce590ac304dc81c8db880fb15c46f8403380fa343c0198231a11a39d203ec0331cea00b41188e670ac23a1c87c807d1b1d15861188e670a96015c0198e750ad20f742e0877b1d1e177c749423180ae00cc73a82311d0e158480390531d2625ac6c74561805a1b247b8911f0a1e358c2098e8e8a8b43e46c74231806639d42bd906f1be204d40e1c63b1cb101f612480331cea15142878e8f038601f474341c38ad20f740e1875880fb01f40198e7504ba06540d8857b0461151612480570d76176c0dc8561078500ce42385450066343c1e88e67109340e46dc882d8c76343c132c1371cb100ce2a282651cce0f340194265908e15d40318043200640e474b8db90ade1aec35f85db0dce2b9c8148d8f0186019c6b18213010a07dc72c82e704c91c3e72c8571826636e22a2c5451a1e15c40194545908e018c4248e7f0e1e358c3608545105a3a3c85a8e92909300b442384231d261dfc2bb86931ee2143c80d8e8e8e1f00b442391051cce152c42486bb0e1e143c7d98ae31d1e08341f785c2909315d42ed8ae710a9211e743853f1092211c687802d046d211e74388490aea15c473f8cad108d212674383d707a6343c019c0331cfd211e743884707ae00cc68748479ac615d44238d0f1092176c5c38855818e363a424c53f2021211e29f90a3108b176c06190531b1d15c62ba84251b1e15c47438cad108115c62128d8f0ae221060618d628ae3108c749825d032a024c10990b50ae100ce2ba80d10196358c6c7821300662b9c91692470d920fbc7338f71212e1d24743483b827a20e63198e96905f3dbc73a482d8efe3f442e740558ac60f7c2118fe71cea01542f28df08e9f36e43a7876a905739647258e9b07120dcc543482580120f1240fc08b08063e5a40ec17b02f2126c4474819801a0024095480da46e113a160c2c10b151476196851c82a313140a8480186822b02164c03905911fee29c9026883f0f6420f47998ac61e623e4c6130f911f860068a448faf0d94435429585de216a0cec29503391f4608289188ee319bc416440988121dc23dfc359185d086e19a821a8f0b323c53e4783a37e2d1a166c32d05991e0619691668def0d8478d46c1806644c214dc00505351aae27991c48d071c048ee464d86b61932321c2f31e1516f640f84fa86570d544c742d597061d4208ec841023a14b428f825d0686478c0c8818d047216f412e8191031a0d0c11c809323c616b4161c59f0f990476420889d04ba06340c8861b023a1f34195834710de0b0c1a991888587097408e8347031a064430d801d0f9a215416182d5109118c61708b2e8b7b02d42de462397721c12161c3310585186e1a587808c3340fc12691988bff174474a411d8a5a147c0c8818d0239178e17d858a8b9b00cc7d78fb284971f446428d8d049635fa0a9c3310992054a16ac86f0f9a0b5433688e3089e48dc46b45c581e62bd216ac86f0f9a184c3e482d50eba19b4429881c85ab1ab42e6401d803a0dc42e282c18cde13bc16a90df05810b560078021031a121c085818285832d2c007802103260634243863523450afe15886350551060e315861f055d007647283710b8a00741708b4b068e1f340c681830cd2132c7928f990bde1c1447982ae84a30ff442b401d86e217143e68527031e005c010853103260afc30d82ef1696))))) (q (q (q (ReplayFast.packedGroup 6 0xde01584791ccd00a601c8e37006e343c02080511c5200cc72580291b7203246c7903b01aa0732014c0511c5200a4015883b1ccd014631d80371a1e439c6f8870f006e343c8738df10052010401c8e3721fa26a472c40298052010601b8d0f007201e471b4029806e343c0288e290082018c0148e7480c700dc68780511c52154c0158e67079a39fc82380cb01c5014631d8e59006e343c01c8e370056399c0198e4b00a239d41e6817680a300dc687806d209240ec03e4037838600e471b802b1cce00bc5f880631c52014401b86c90d9e3d5c38d8137026a36e46f880e520921b1473a8e971fb2151c27183a3203a0f9426084550e7900de01c8e3700ae00ac733802f006e061c38b4037806e00e471b80570056399c017813d0e3a061e34b807e827b00e471b9017056a2b7c3a68df100c638a47ec813d1d1e42d474982530b9e174481e8e4b166e07a44eb413d89c600ac733802f17e2150c91983a308920a9a031c0391c6e015c0158e67005e2fc42a5805100c61a4c3488f571ee2176c38c8ae30cfa0f9c0cd90f709820834143828d027a39fc0c390f91cea2b7c80b8fd9040a0adc22484e307ca1d2a0c3ce970a9e08340158e6715c60fbc2ed80391c6e00cc7258187203e3a3c1da81ea830f38dc749825321e504f60158e6715c60fbc01c8e370066392c02b802f0e2208046b18e8f2066031474990f11b1d018e01c8e3700ae00ac7338051005e01fa028c02b00c6399a01cc02b1cce00e40f181e11a1e3964028806387a200de73a9049006d01460318db90056399c01c81d71c52152c0f18d0f005e078472c81dd1c96063c09e8e7500b21b046b180510d263d5c7b88ae30a1e0f9c0c383ef1d1e083473f903308b101460158e67005e443409a8050830f00ac733803903ae38a42a581dd1c96078c687813d1cea01643608d63005e143c1f38e8f041a103c2e1413d8056399c01c81e31a1e00bc0f08e5903ba075c714813d0d263dc487b8e970c5a20aa09ec02b1cce00e40f18d0f005e44342a240638072078c68781e104c900e60318db9105a018c6dc857d21ba38a409e8d63030e363c7e18e8f043200ac73383fb007210dc34e86c30c66067474b4187827a358c0158e6721ba38a42a5857d00c636e483691291c963a4c7e18e8f07f641043bb87150c660b2474b413d81a201ac73f882f21ba38a40318db9107200ac73383cd0279038e3638d8e80c718ec3e18d0f1cb215f45d78037826a37c2015c02b006e018a03cc1f503de392c0198e2880c740e474340519be222546c74037805601342398e970a7600dc02880631a1e01e4714802d21ee3dc43b580e322c23a3c3cc8e93032e3fbc0c3419787ae061e2ca8e7481c711b401540798eda00aa031c051005611cc74b80370a760134236852b0cfe442c8b08e4b07de38a474782150522065c35f8f710eea1dac28885b880a300ac2398e97006e14ec71b846d221638a403191b5038e37c40288d0e80c700ac236910b1c5238dc01b84731d2e018c68783d7005a39d487b81bd0d7637c42ed902280c738dc015846d221638a40198e4b009a4584747803700a237c481186c91ee206640678d6280a301341d9851f01ca01a4012804d0cfe028c7d540379cb200ac2398e97009a11b48b08e8f0c721dea015c02b1be200dc387402b806e39646dc802b1d2e400c09b8d0e805700dc72c80631d0e36e40718e291f5a3dc43b580791cea01440158e4b026e41f468783d302ef035473f40e3806e39640158e4b1b7204dc68781e720b901e601b8e591b7204cc8388df080a300ac72580631d0e36e42b385690ac639d471b8e930bca35f40f640378056392c0318e87006e159c03c8e74806f00ac7258bf317ea00dc71b81d900a238a4027855f053e06bc14d81ab1cea01c41128d8f058e1b1a028c0510c6a3a5a028c02b1c9600dc71b81d900c63a1c6dc805101c6343c02181d281c70f5c73a90570ac100de6dc818702ee38a40dc80371a1e18d474b856f0d861a543bf405180c63a1c29f8db91eee15ba01bcdb9006e00ac7258043200607c4064905d010a033c4098e971b1e37c40288d630ade021c07141b982ee38a40158e4b00c63a1c0dc8d0f008607c40e941b980c63a1c0d8802b1c96015c1eb83df1cea39fc0f28009009241a46b1824d0d76176c0dc80cd04a509366dc856f033209320f2c02b1c962bc474781e5043207ae0698d6283cb2bc474780631d0e36e401b81b10e921aec35f85db0eea06e48398e9304a61fec1e383ef0a2e0ec20bbc02b1c96018c7438db9009e07940bb81d31a1e0f5c73a90710ac1074e04280d500da39fc1e98e74839b01b42b841778056392c0f289c280f315a42b18e371d2601e40ec87a480cf145473f4031a00a38da015c1d31cea00ac0188d8f00c63a1c0658e7f07a6018c743802b20063a5c29d81d31cea159c2c881cd1c5200ac0188d8f00ce013c3b480850bb6018c743802b20063a5c29d81cd1c523dcc1f7855f1f76114c0e98e750ace013c0188d8f1b722fcc5fa81eb03aa396471b8293236a211480b8df11ac60ad428981291d1e05dc44c41d38062205c6c7402b8062363c01588171ce900ae68781d31c6e015c0318e871b7200ac88d424d9d2e15b474741d380c63a1c6dc802b049a3a3c0e989031ce9074e01881d31b1d093612691cb1d25) (q (ReplayFast.packedGroup 6 0x1ecc32a9234858b07b40f3838f07260b12163c2c311a607b40f3838f07260ae439082c587fe024c89a87ce8587130c14f41ed853e130c0f38675087607b445482c3115e0b1c45484e509a20b143e242c383da22a421d81e70cbe40d430084d10f8a04fc271825283db10ec0f382c3206a239c21d82c30a1a13c40f682c78a1a13c426c81e7053e0e3c1ca8391058a0b1c849834501de2d7422e87330e720ae423e81410c0e1f8a163c7b3056f050415b42c5853e0e3c1ca8393027e0b1a0f6c1e70fe210f445b8f5103da1f2a161c2c509a2133c16181e70592138c21e88c50cbe180412942c9887a22da162c4d1099e0b0c27481e7053e0e3c1ca83930dfa1cdc22e82c5022a48d416487cb02321eca164c29f072a0e3c1c982c78dfa1cdc07a845c858b0a7c14d80f50f950b0e09f843d0f8d0a9e2e48601054d0b0608a80b908650ae61ca839309ca1be215bc119041d0a9e1ca83910726138c21891a708f9094e1ca839104a50a7e24388c883db0d8c276813f072a0e4c374849903da1e9c3568115022e2bfc442886706ca205417583410c020e14332898485371394107429384d63c1a0c2c4c107fe061422e4291a332109c81f41e783ce227a146c1e70cea227a107c3950722083a144d0a912d61aaa143c0bd027a2bca109c66f14ad079e0f3821284cb139c121c11f164e0e2c23f41e7890e090c46981e70fed090e27884d104860e3c1c888bf015a2bcc40280a311260c2c0cd80bf009a0f1472e425186163452121c2510486239a129c1d7224d09461288213890e084a128c66f09a213bc31f83ef11a641140f387f716b60dbc126d00f0f0a2cf47cb421384261f3a121c4870cd20d5c1f7838f072a0e4c46988c9042613942608b670f9e21c42688b210d0603bc5e990e308b9084e10988c883cf139c0f3838b23ed08de3378fa884631804867421986620ba482a8afe84270e3c1ca84c501ea1de465e420f83ae1cec23f42018e6a11720f7c4f109a214320f5c4e702820e541c98a7b03d507b60a083950726126435c816e83d71cec0f3c3950722046423f41e58c96131c2618aa883c33c443d1861883b32bfc64082c483af0e4c1ca86e883ab2b54421879f09221ca4405409186662ccc6154055832e42ac048405180a201520e9c4f1031e05f20e6c40b237d070e5cf8154837b051c29284b48373269c4c041af8696058a0d5c27322f9067633788a0801f003c44a419b801e23520ccc00f1429065e00783968143003c0504011801e00420c9c00f0af106460078610831f003c2f3418d801e16320c3c00f0ae505de00785348287003c8e8413d801e14ca08ec00f07490426007824281c7003c15c407d801e0a22012c00f004900ee1b681c8803b126c0be40178ba22bf2007c01d1042003c00b84f50075007600e800e80bb0d843d4401d803a227200bc821001e017400b818f032606342c585e306920aac31981fa80bb007444d803b803a005c5ba803b041d00862db8e8e803b005c5ba805c801f208400b800f00ba01f41a1809323c616b416180171fc1003e3e6801d113a208400b818d001e00847268e2b01c60472010c01703260d3c699820e801f00744108017001e0084084886f0a9203cc6dd401d8076007444e40e3842608542cf407d802e06440c6902d00b901e638185d10929018e1a48804802f018c00b406789ba3e7a00bc01710410186199923b06f5005e44e806104ba005c47282510f5a1a347cc401780ce403c00b80210f9204aa033c857113a018412e8b970fe90186030806316c90186030806384da2082030c665004214c401d848708a2018431f85070582051c5af406189de143426882c080ab232c6ab403b8a5a149c28f85310076128a028c80f11960fe2020c33d22fe16dc664403b8cda2272018c7a31e2213b4018816e807312f47a98ad4806f0d1c85740338c3e0aaa018d15f130900ae16882cf065100a60148e870056399c01883dd1a1e0f3c1184031806200dc73a802b1cce00cc687802f00523a1c29e876f0d2a00e473f85851b1e25ac749823700aa38da01cc0391ac600ec0698e4a80771dbc34a87690bb600dc73a802b1cce00cc687802f00523a1c8868d8f12d60f1c7498589079638da01cc02b1cce00cc687802f0ede1a5401b8e75221e363c1e38589244638da01bc02b1cce00cc687802f0052470c74340318056399c0148e870a7a3fbc2c98e7500523a1c2b48030806700cc71b806b007640ec6dc80371c9600e473a80291d0e00ac733897f0ed63d5c37d8e970c6a18bc72c912d1d3500ee01b8e4b00523a1c01c8e750ace00cc71b802b1cce07540ef8e291cb200ec4bf90cd0e9d00ee0ea8e291be201840148e870ace00ac73385c1007614f45f8897f0ed61da47ab8f710e322b8c33e911f07820f942248d6309c6030c28a8142806f00e473a80c9006d00e60198030806f03540334033806638a40158e6700523a1c01b8e8f0822392c01c8ea31b1d00e601b8e8f006638a42088e4b211a39d401c80cb1cfd00e60148e870ad200ac733853d162e1da458a88451ac500de0158e6700523a1c2b4853d0b221dac7ab83b51ac61da442280cf1c9500ce0148e8700661dac01b40338056399c01d80291d0e3d5c7b88fd70e920fbc10680330b863a3a019c0291d0e00ac733803b1eae00cc72590b302ed) (ReplayFast.packedGroup 6 0x15e22dcc0f32419167e21f8a8c87f316bc2d983f88b2b0ba419685ec8797201c5658097012a16bc2d983ca8b272404483891b122a30ac0cf82fb04f20d1c64d42c589760b122c8c8ef15fe25422c7c99b15fe278a2c6c33306f1162e56487d08b130d1c1a9833106f23e84170825d086516161a9825f20a115e619890d08aeb03d45254573865e264a27bc4dd0aaa1a243ab84f682030d24080815c8ae30ce47fc456f866616f2219cf15229610ca21bc4371bfd155626e8ff085631554158456d897a483a2b4c54d21d9159e24d900a8ac7260c4804561860236ea2acc6671545152e33389d68a9304d467141fb834207ea2a3c5172171151678887510f21150e89f823c8a7f067c5bf8f328a7708fc2ac82388a6b19b43338a988a671a846c0451f8a3e3a22298c7530d4a14b64908981152114ae40587311301149e1d6855b0f0514961ab835112c112e625f84b91239147e1e78e768a2b137c90d45118a22144e28983cf15d9144e73683dd1a09144672e8e6107ae340a287c23f047a012c15144a38b4e023c1f642dfa2520b7a24cd00f022a460c09d4491887613f216fc27905bd119e1ab89c488331064233841c855b18bc31c82ac891f187431382ac890b17ec372429d800a0a7223ecd3f083e2d5c76c447986ae0d84509447385ce0ba452441d581ee0752236c2e70b79116e17485bc88b3199c4be403989ba10fc01c4455847208f42a6913c88a70054004810e886f04c46e441c38662070a1ffc51b20e90f2e1e583fe88671a947864415844a08ac194441189d217b2207c35706a22a021fcc5e10c1a1d1c1fc440b87fa2aea00ec6691575001e00e800687ff00743a243f9803a1d0a1f3c01d0cf50f2e00e86808783007430543b1840e063a1d2c35506a6252a1d1cfa514710146028880e873703cc07a8a5e872f03d490643958a9a236a1c9d1250cfe3c821c8c3490111086e78a85d50c8e123c10d438f8cda2a4a1c5c3670daa18e4141438594c6113c496434f8cce2aea19ec3690ce24632182c27913050b0e17582c283cf19c40f3405d8ba20172044c4d11a2a0584022836b03a602247e242cb868a37d2163c36505e20a0a122c6b10d6619e43798244802f097c00b40e9859e03a416342c986ae0cbc1fe825f0d150b1e03a812a858b10fc2e8844c85170a2c62a42c3868209e44c181848583132c35187950faa2b2a15bc4bb22e5075e18b8c12830b1ac43d38985211e180408a8814823f19d45ae401d823e00740eb84bf027e0e541c98185217d064e35187510f2a201c62684fc823f075c333811f11cd061626e81d6823f0b040eb88d309b6064c300811f0fee061415b411f83ae136c1ca8391023d064e0eb88d309b60b04332883503261fda160c665003a075c25f813f072a0e4c446904518ba136424c86b90fee3e9442c42b983d63c5a15bc01d099604fc1ca83910726487a153c18f02f10a36311801e823f047c593838b09090246171809080bb081402e42438d3e04ea113c4c308b9007600e88d2841f07ac40e41ed88b63ef44fc41eb817e02f40124193872a0e4412140f9868a45c202ac07106d613540bc8f17024212940cb8055050d01c605f8eec803b1f3c0eb84db041e089c08c811b003a064c1c78395072612f43368333217e01c407c8bd3026611b45b54193822a1f9443b900f06d6228c0bc8667097a0e541c88393217e205c5ec4071872a0e4c2de8305217d00761a28119022a00740b084d503da1fba00ec11502320a3426d838f07263d4400e87ef0fd6135425d8f4f012607ac153401d822a046400e834502360d9c83d817d00e2126c0c98f4f1102040e0628d48803b0d1408180450fde058c1b3801c854f13ec39383fe80e3045400a807300e20a9c0878ac511010a9e1c78391054d0a361c783910fee0d9c0bc900f02fa126c849828d032601cc153c46d1cb90a3633388ce841f075c153820f0f9e0a343fb82b70cce239a15bc66503cd083e15381d7051a0e441ca84db08fe1a1c3aa829b09b60e443f284bd0cce083c451828917b10a9e0eb8391072a136c23f86870eaa12f427d429f84a642a214dc4bd0cda13ea146c4db028212f41074287827a40aa129c0bf050d089e22980f981f212220f6c367003a424a0f5c0f9087e1fca0f3c801044d075e07c88e0830b045480740f983ce0a3407c81eb030a23643e5865f06d2094a0c2c1eb01f207b40f3829f03ae1f4c268913521260d1404980ef030a20144624185871e0e541c9818483af07b40eb81e684a718ac36c41eb84a60a7c262838f072a08040f5425381ea0a7a0f5c25303d6079c07c88d91f3617240f6872f07220e4c21a84eb017242a43f8425383d6079c07c88d91f36172409f81ed053e0e541c8839314f61cbc21841eb83d6139c08c829f098a04fc10741eb81f207b40f381eb03da079c14f83910726276c160923483d71ff40ebcf9b054e197a07cc1e7053e0e3c1ca88d309ca07ac09f84c505721ccc0eb829b04a6117422d81150c0e03bc07c85ef246a1f8c56c87de83af07ac1b188d309ca0a7c262813f03ae1ac442741eb91a6139414682c303d60b1415b8a570f650b160f58f5103cd07ae46981e7053e0b143e3819903d61faa162c2c311a613940f3829f071e0e541638141058a1c8439287390e6e0b24268917b21250b260f383950722))) (q (q (ReplayFast.packedGroup 6 0x44e450580f3121106be36488f08303188c25d87530d4a05140afc34304d619c485b4145923e2bfc52640b18bc6007a032c0650302051425d815f01622aec26d84fb0eba1a3490381b913e2161450f40b1897606bc90380b08373136c173856e81630d2c05581b909b62c2427d875d0d1a25f405889e502ba126c07d81eb0c4209741348f03136906e6055834b15021c6417380b102ba2b2407780fb0e0e14cc10741afa40e11cc25d81af09b615ba0d7ca65222e1554559415f80ca06040a282a3035e12ec55d84db09f61d443a9875d1e223c5434691f7037201c413c867f0b0a262c3e08f7f05da309c2f7825d0ece02f40af42a3828a060403281af09762aec26d84fb0ea61d7478a868d0cfe0d4c2c2801f13d906e64a38585129d06be25d8abb09b613ec3a88f1123ee06e40da893f01560d2c05881af02ba01c424f80fb05462caa0dcd1170d8506d6055826905da067c799839d040e064404081bf22d501960c08933030205140328abb0976136c27d87530d4a06044cd8a08800f136c27d87531e2a1f043ae868d0e521d441a98f7f06f204dc099800680cb12ec03281b51576136c0dc890d0662481c27d875d0d1a1d4c1bc8f9f05ce097418b41b989b606e41988932837313ec3ae868d06a60de41738a84836b11cc0da84db09f61d4c35281b906a21b1c48d41b989f61d74346801f0b7a0cc448a41b5881e0b12032c065036a12ec26d81b9121a12ec26d84fb0ea609e41a382ef130506e613c82b509f60d4c3a98f15050a08342c984fb0ea61a941a383311e0a16f407782e10552067c2b141b5925e10fc13c81b915660bbc2fe8af913a1019603284bb09b613ec3a986a5036909de1de83bb08960f2a0daca69089e24ca032c4bb14ca24bc34a8afe800f17dc3be83e704ee001c18483bf036a091c03242c594ca0cdc4974181828a12ec45287531e2a45fc0a28181058a277a11fd17f13b9062e496899b140906060c58145030212ec11f88c1114a181c3ae868d0a1e0414233423f8976145411f814f0b1508fe26f84bb14fe0b9c22687050e121ca427e8641125906060c58145097622943ae868d047e06021d8c3b108d1060625d88a50eba1a343a98f1506ae137c1998f9903021f042de825d0b5a17bc17091f515ca23fa11fc0ab114a1d4c78a88c10c020d5c26f8f9904ba08fa28ac7090e522292287c25d1f31119e25d88a50ea62304303835709be0c5e78a83330f82192c2de85ef0b5a0b8457291f511e908fe1a383330f82192c2de85ef0b5a0b848b487e1047e143c18b906500ea43d2226c3570b190fe63848729056d062e0a284bb07f223043018605097622943ae868d08ce1d4c78a84f506660604324886d0b5e16cc1f3877d122e17da0c4c18903162cec3de43f9887e137c25d851509fa11342b587530eba3c54346846710ca0ccc564864b07f219221e4c3c908b9102e303916e834308fc11e831d040e06840c782d8828b051437c8a990e3a102c39087248817102c392cac3141114be4b2852f14d91be637c84df0e4d1c861b380ab13ca48fc24d8c8f1efa05f237cc1450df212ec082835d0e4a1be408284bb0e411be620584df097613ec3a98f150df245fc4ef47258c0e212a355d17f14090b1e13682c688170d143554145828a102c3928a9909b612ec27d87530d4a0d9c4998aff133629a4504834104d61ed2392c40b0e4a136c393c6f9144d1c9626d84bb09f61d443d183070e4a1be450e472589b61c9437c890a8e4b12ec26d84fb0ea61a944cd84db0d721be44ef440b88162aea390c43f0aca2afa205c4df056e1d443d1840b147105160a2871d957625f425d8715147d064e53f8fa71e22064c496471b925a1e1c502414589760514549871b12cd11de23b8430828b1c7421f814509761c6c4a6471d89761c744bb920f14fd1c768fe84bb09f61d443d1871d04d6170c2ec85651d1646644a1471d897647f427d87530d4a3c1c1c2462182f6188406b415f86d63c5c0bc849b02bd1be625d843f15c1057e03880550242065c3c580d7007e057a23bc4770df11c6e1b18b088e332a0490789788e2b0d7c58442c18e060b0482846fd85d21bf2388c35106aa256a387c4bd241e29aa011c331097e13841aa84fb0b7a008c11146fd85ce290a37dc5b712891b662cf8fa313ed1b3e56189448d932bfc4ab462d8ea21d4c78886a51f4e18b2152c5c90549064e19f84bb03251b1e57f8a488d8b2b0c48246c3956e00e453446c18cce28fa35ed14f0a95186e18b914f0c351aee21f92108c370d14055861b177a48fa35cc3430d5709ac6a446a9897a1a7e2e886a88d3b3f940ae46818ea2172434046998b86014234ac4dd0e620ada348c5d112f91a2e8bf89448d031cb4152467fa2fe278233eca11089e242a33dc4bb0c3919563a88f111f4a24f2323c26d1e1118b63e8899b13dd189e4a2899b11e1188e26e82b68c3b483c50e461997c60a92011c1330045145633585148aab0ba43ed42a5887e155214ec2a50539074e1b581d28bcf0d742f341138a6a044a292c3550a490cf61a0833c8c230dbc3df424f85c6093a306c3310f25182e1aa89e68bcf046c5b941818cce06022f2c35306a2285a2f1c35306ae0d544a745e186a60d544a645df897a15ba2edc3570ba212fc7c945cf86a60d5c51a45c1897e0cc42de457985ce) (ReplayFast.packedGroup 6 0x25201bc153000e12ec1c784db124200dc4fb899b0d4a1d4c09e4037800e1994010815309ea044c41a8601071e31744908a6f023600dc2968a910d461ce458640378cca13d40898c5d14de0e3c08d803714a2136c25d85fd027a1d4c3528c9f01de286443c41878d46046c39c8f2a82a70084003815303ce199465482fd0a95054e0c58021000e19940c381fb087e136c25d84f90ea21cb40a98fa883f724b420b8a048317001c010843f069e136c0c481870cca20041034187800e0084332884c827b167c27c4021800e061c010818b12ce0e3c08c8665097604f4537835b0b3e1fa20c5c18b12ee07ec2e180070cca07ec4a285b7230a04a4082811b1bd907ee133893c831710fc003818b09c20d1433284bb09f22d74316418b86d2001c3328f4c827b184c7fb813d005100860c3802112ce001c0c38021071e046425d859f0fd20d7c513402183f6170c003818b09b612ec01086bb0c4d00860c5843f0cca008209ec5c90279008625d84db09f218b43098ff70b920cf426d8207120a04f40104207897613e43a986a50c2a266c4f541fb800e062c332913b067a07ec47889570072257a0fdc4bb023210fc3f4835f06b628720c5c36912ee07ec0c5843f09c212ec90841fb92ee1994135913b0da207ec3c4838483f713847d38a7e835303cc45d418d86822d720c3c007030e0d3a0c4c6671265061e22c8119097610fc3f4835f06c628fa09ec14109b612ec1f2843f09f21d44396847681db046c3038f2a80ab01c402a80bd030e0a1c09e830d014a065c0c780ec82a3181c458410786be22aa078c2db05ae09fc09340978bea3ec2032c34702920dac177827922d2429c15582090bf60a740bb83b08073046c01bc2e50b89001e01b80650072001c04b815101e212ec8dc87510e5a053c083858a82a7172430c41518072025c25d80f123721d4478891f70d9d03c631187531e2a1aaa04bc065000e03c404b4107a152184c05c82a5166d03c604a90a90c2602e426e82b70d022cda04bc007007200dc25d809709b613ec3a88f1123ee253425d84db09f61d4478891f7029e0d4c00f858b12ae06d449e40979472137415b87511e223e944bb4095869602ac083403789ba0fe2003c0070d8a001c01c80650e36025425d88530ea61a940a980f106661d743468c4913361d4439684db087e27bc3098b370b921a948f2899b1e2a04fc2ea83f3107e00dc37440958e36214c3a986a51336008c4a240078072019400381a8806f09dc21840078976136c27d87531e2a1f042f7875d0d1a2b240c68007006e162c50e86410b1100de0a4803705de06045bf40078976136c27d87531e2a17542d787c10a820ccc3ae868d15921cd435287290ea219f41a9801f0312244c1f2813f02a23c148f28097012a42fc0788006831b12ec26d84fb0ea63c543e085ef0eba1a3456487511e2247dc0c6895f129a0bbc13c8af90ca906be1a9801e800f112c00341a989ba0adc3ae81a90d1a09747bf8a3883531d4c3528f1509761f042ea8385139e17bc2d68810828b448c2eb85830fad00e60a2803909762a4c26d84fb0ea63c548bf89f6828b05140fd8039035206bc26d86d883f700e40d48a93035f01940f381af0976136c27d87531e2a1a2c38a843f1f46277a0d7c4dd056e1d443a98f111e2a08fc7d2868a835300e425d81af03f60194279836f201e323c2e186711f22453c88188df1d2220640d480e50c3e3fd440141fb9526136c27d87530d4a163c49041af807206ba0e2c71511e106be38d84db0976063438a84fb0ea61a9478a890b15fe200c565415f8736244407b8928820f403c85488190212057201cc039020e0514032815f201e06bc13489be835f0d1c3b289bf033e0bec0d741b98c720df20d7cc4103f1057e16a815e828b0cf403241078072019408381450976064c537920f12cd064e055834b201e445c40c869c82bf12ec21f852e828b12ec0a284db09f61d4c35282a2820f0194083836904d60b2a083c03900ca041c0af87b1031b12ec26d84fb0ea61a940d7415f89761c5433d410786d209ac16581070f6225da083c4e1032500e601c8107036a01941b6863f068e09e40a38329040e057c177829513420aa45d781c50321057e0da80ab06da18fc1a38279028e0ca41038209034e063417790f51f062ebc0e2858303222e9c331410782be00e454980650976136c27d87530d4a0d1c31f82d516560604103852d04f2041c17782a8834b3c543528c4483431c544b34181833e0602083c10701fe063c0f58762830318fc1a38b2b040e0db413c81490412069c0d2818d031e2cdc16f876282bf0a4c01c414589761a540a2403980ca00e40c081a10c26057c59b85c900ca12ec2cf90a9017213da0afc2d502bd0686170806506da09ac141415f86960b841b6815f144602ac4dd8613056a09a44b2900f166e068485a81212152472c0fd81ea830312ec0c084db09f61d4c352820f054506060c08064807301940dc820f007212ec26d84fb0eaa1a841a580ab09320b5625d82c592ce1c545134039949a445c01c42b589c20b5415b403980722a3a107c15f00c906e6032820f0976136c27d87530d4a06e47c882a394a2113c4904151827e11240a880f50791083e549836d068609ac1c082f1139d06e625d818102be136c27d87550d421d4c35285910e2a)) (q (ReplayFast.packedGroup 6 0x3d1a0f8c3551661076e3328c5d022506e6139835918aa1082078c4cb043101061af8f42807703c454a8a6705d200ec02081b904ba076c17f893083b70cb451d83530f2e2bac3818ab50f460a7c1fe8abc83730eec020ca670226199412e887904d201048078fa9106a317408a85c90c02286c5038a3b1506081438686f50dbe0962020c87904d20cb4089866504ba281c4bd8a3b0bc20504102804105ea0db412a404190f209a4158403b81e2299c01d81130cee09744e98269073a421c66981b905d227d45458a25152e010419a917f040a0d8416a41b9a10e044c0dc89ff15160ccc51885cf069e081410d87048373421c0898339098e192c3d0868d069e2a52020c9f500822a2a01dc03b16a600ec0e489d304da09a41ce81b903a20e1480781db0eca07047f18b370eca052431f85d70b5200ac1a680550911076e84384f303fe26740ed85e902460c148348aa108fa10f454a82e914b5076e6918ed51ada3b4c7568ec70a7a0fdc1db41b9837200ea0e8c0cd2151072606490a8807700ec078c26d13a500ee01d80cf01a6274c134839d210e03c40f981dd03b6184c16d8aa12092342c73d83d51cdd00ee078830704ba00ec13481f303ba07d484381c90c260b6c2228aa1209207c40e886651f12172489983be83e3348c76983d51d99072684381da807707c4078830704de09047c3857d175e00240e4803b21f6184c16c830d1645090613781f101e20c1c147836d0c26419416b82db061a090411a90fa851f097454a8a3b12f6299c541824f822e093a0f8c63b01e303c413489d281e3111407841db8bd23952078c1f1210e0c1c12e80f10cca39540e8d133076101de03b812681e307c4137830703a202040ed828f06da184c078428fa10e25740948dec83a32a840f8826f0792184c31e848908d611bc14781d1234208d416d428f83fe40141cc8aef08fa2d3c21e828f14b507c622281f087932a54158c2b112f507c613782f503e2421c1838aa112ba04a47088e1507be33ea020ca25040a01021e0c00b0012473a1dfc9e9141e2bf44aa43bd80162d621ddc97b0a3a2ae21d8ca0f149e2e5c4aa439d84d2170a183c5ad04ba170c1348879137a268c4e3899706a60ccc1748306873703947ea40ed81da1d0432c4385818a42a21bec8190b8d0a8e1aa82a3003d075e264833680633c440eb8031207e06fc05c80a121120092076c4e501d90d761b0919c854f0dac153434f86ee1e5c1ab8a3c862f0b9c18b43439e222e8a158c1410561062e0c58fa4862f0d5c38541c38992070a184c5d90bfd0ac651d8a0714ce0ac454141d7863a075a183c4c722b90c161b6917885e31edc72242558c263fdc82285c909b202ec347825504e24652175c36d1f0643d4638866285c7081412f91a485bf32248bf42d5a32e1e52166c4e3233d083e3b8820e8597138c1f2843d16890ade0cf8f330a7e17741ce41e186ae1a8c35281e118210ad61a48b2101f6065c0b1424d898e0932158c35305c609cc3af8152854b19a410542a383c21c0a143cc1f22e909fe26491e484ef150c18e82b0849b097c1a98adc841f19bc7d484d1041d079e0d480f9047e001c0f3836903ce19944e48f5a841f13cc1b7863f049906a607c80070352079e3368a8c8367199462e41a981f219940d48801035208fc807811501f2199425e800718ba453c0d989aa835308fc1b480f90cca001c0d489c90da106ce4938a5d034b0b940d241a9800e2aac25e892714ba25c45968a32834b06a457f408d869218fc1b784f3012a403c64790a9167a20643698617032202347d4848f166d03e610784bd032603e48dc875d0d1a001c5648a8c81f3001c07c8a78832702440c0c33d047d024607c823f030209fc0c9900f022a03e411f864f000e079c04884db151a1bf42f285de812322d453b8a59151227f451784bd05ca0d6458e80910f02097c2da85b10be206cc1e082cc830303e4094823f000e069415182a5030209dc38886fd050d0a9608d811912b50a8e521856d12a50a1e26d832d097a16f213bc70f12c5069653b896f14b20ce408b82e509c2182c54481818ce237ca07cc23f030203e40d28101a01e01c48548121032e04040f541a5834a03e40c0800704ee2b343ae868d050e2a3214ec4bd0ba90a1e52e801f06a628ca13bca5900aa075455241a5847e3e4407c41458ce23fdc2d4814481f312f4003823f03022aac07c829c8303001c49384bd000e08fc1438aab23720a8c13b875303022a343ae868d14021614519418184f206041a381a484ef12f40038aab23721d4c3528276854712f4003828715560a768dc87511e2225c48fb8a8c8527184c59b89a10b0609e40a4836d24610a1e0038aab04fe0bac13c8341097a46e43a98983124d09fe25e8007155646e43a986a5097a249c13bcaff14b908fe003823f155d099e26f835d0c0e081c246884a82a30d8c0a8423f897a001c333869f1465083e0038aaa840f0c1c08d840a80430bbc1824007800e19b401041fb85d20cb41ba418b9e26054e19783530f5d04f61738b24806f014c7e34021800e00840a980370b3e0e3c09e89f70b6e053c33284f5022631743e8811b106a180426d8fa909e618fc0a484bb09f21d443a987390e463cac2408a91092e111c26a8401096a024c2518892827b001c0a980370cca13d4089802118ba) (ReplayFast.packedGroup 6 0x79c7a884f50226041c14f80b3023219b4071410783ce3d4427a81130032199414580b3097a19b45138a51152203dc2fa81068517403c62e8af304cf20647f241ed8bea07b2071c96709b6199407184bd150e1fa427c83b906b61d44428872d0e723fdc23f85c9092e10c20b2c007101a136c07c890b02ca18fc279836f103624ac269828904ce2482144c2e906a6177a0b2c007101a242c49984bd02c9099e7c8878507d219c459c40fd900a0c2c57980ad01f9096e09f87a70f460a2a12cc0bb22a10956279830484a71a444a64247888228b2122c47914520d6453842418ba2289a111c35506e9081e27282068357130c0d5421b89d623420e0c0050829025e261809683430d541b1835f1451061e35186a5030e47ca0c4c44114a9061e78887a3052105960b2892482e316dc4934091896602420b4c169085611fa0a2c4ff0ba500661428018816b18cc157408d830e0232018c1330a91006600380310042006419e81e708b23d440c484bf0382156200cc019004205c40188007004202d401186a912f9008e1a0863f004502d6018800700320cf44af826712f900c600c8021000e00c40a280b306be19b4059884f0d621a9408c81e7016a248429685fd193e03bc50c89be816b1cd4059814109b61c0405a84d716aa12f407787e908762a442248a7b08ba0f8c8b241458342086c0b88353097a46e43ae868d1efe23c412e8144834312f40d0421b86fe079a018c0190042001c01880b306be046433680b3097a038c3f44031897a1c540184171897a1c52018c03123721d743468f7f12cd00660038021003225dc0b886650682199c55d82f906d20e0c13689ce82e303e40b88f51125905c61af84e1017615140b841c189c23e9422086ae830331f41fe416589be11045704145868e0ccc3a9875d0c6210ca06ec0dd1ed6038200cc38f003102ce3368966803300840038a9312ee0ccc25e8353241e088c00c8a7f022a0a5455d4067815e08f2030c44112d900c64b3825f1289008e14a911513420514254802a804328440118021067a1b02011c021000e0cf44a684bd241e138425e84fb0ea23c4451f83631096423c3008115102a2872010c0210cda289a010c0070042253451380231215008607c80070042253425e834902ca03ec05984e109f61d449078a1d05de28fc4cc83630061008600384bd129a138427d87511e22187414a81150a02289a003c02100ce28440308181000d01865138063067a0d9c1a082f9070209ac48584bf100219943238a3f09be14ac51b85fd00c2091a003c007144105560e081ba80cf055410d80670ce208668a789a482ab086c033821902aa29a453183fd0f561ca4429891281fb015412980fd02f231d406c421b80ce008452842198cce29a20c3c437026e04d46d040ff86ce0a0a046ccfd1a4a04cc676406780ce00840c38347201e42a405e836f09e6323c0a4808d0526206409586d304122ce433280ff067a086a0c3c33d09e60dbc31f84f5011a06a45498921030e134c10c866503b63ea441a91810f09086642987530d4a3c5414484bf13ee2a1c565844107721f5473581d11c7d061e27a82190cca076c5fd81868437248454992391521061e26d8a6f0a5a061c5484219897214c48dc40e388822a1a033c02100ce038c10c83670c8e23fa10cc0e3031f3d440f341559ea208fa071c23f00c62482033c0670cca200429a40678042019a050c1b104b5024625883ea80cf12fc033869f1531019e25f869f01f21374033852b156d019e1a0836705f20e0413586470bfa137425f84fb0ea6018678a86a5067e201c64f864b012603bc2d6883c80430084508802100c219b404840618cda01840108353097a0ccc489837f09ba3e7c12f89ea80c319b401080a106a61374531885300c217043a9875704be1a9478a871f13d63c143e0829d015e03bc09b85ef0b5a12ac0338a548143298c91c8a6080cf0e7c1f040218042086411f40218042019c031890a80cf0084071866d02aa13cc2fe866d00ce0a544d0861305de0c1412281230b060bac05085d7056616a412a818e80cf019c3ae868d0435038e12080e302ab019c3a986a5197a28da071c331097e0dc427a85fd0bb214d412c827905de019403387530d4a3c540aa8f05012603bc8b482af0cee0c3c14e85ad095616ac1d4846113b205dc071863c84b3019c90383310eba1a341bc82e71439091e25f8772848319ac51f421b8af22872033c4bf0d9900860338021043302340d440218042086c14983530cda08643e8421b8cda0a4c0578241139e086c4d9421985ce0862120c2fb04810086010866d01f10236080808c804319b40318021048e3dfc384872909ba0a6a123c25f1209008626e82470bfa12fc1a9806109f6170412f875305c20b9c4c486a5056627bc8f28295004204840c78093061e09560f59088848f0cc425f83530a563e7c12f8a02848b048413d406786e214d4033424184d20ada033c067048209140f3837f126509161208067048a17f40328a8504362aea122cab709ba14aa07fc0ff0559019e336806684830dc427a86770611019e0338349100a079a033c35300ce0904164893284832ba448340678666019c2ed8a0880cf097c25f835300cd086e26d8351066619b425e846c843313742ef416b8282045c122816b0492091c37841f392ea)))) (q (q (q (ReplayFast.packedGroup 6 0x6242438a03089227ec26280f5193e1a9c39b845d074228040c48487140603d464f86a30f46295c4ef86650cde0ff450441d5822a075214cc675100106ae07781aa843f19c400f41578676055c10f428f8a2e1282146cde31c323b5a09bc38d19de04dc6cc41459ed205120ccca09032316dc557418d8df625c20b8c1711209040e08c811b12bd03fe5b68ad102622e4a072c2e504e617d414c40a59caa342c09b8db280230d1400880a50206058c24d8e2d019a3522008c011032241ea008c0110e423d440cc81911c5a42a424d909301ca404c15380d301fe1b5433282fd051e063414642a78bb2001c14e85c31319064600880c5071500461b3834502ba058c24d8e2d02fa02f440c801082070d9c0cc834500e202940ae8163093638b40be80bd0212064401f803b01c102961a280a5013a040c15342b18bb2001c74a42ad9f4a02c210cc4251ce1076e05c84e905c5061e0c3848714c629840ed8a6909ca112410c8957030e0ab40cc8a510cd2081c523836b01123f141a580b913d60b8c50842ad94c2244c08680f503b629a453181870432255c2788a11055a291c1b5817d0bb217448388a550772375a156ca1103b629a453185d101d9076e53184c3030e08644ab84f10c7e0dbc3378fa90b92403c64788df01ca295c1568a5d14aa076c48942ad89e213440f781bd103e3c8211fc4e702320e5a10cc21914a20d5400b891314c6061c42786b10d4a32f436d4219847e0862003c0071e5100ee003803a853b001c8434297800e2372149c00715710a3e00389cc851b001c4c34289800e2ab212cc0071505091e0038aa0802f005c528824714d2284405d85d114c646444d282c7148d005e508800714ce13444f289eb048e005c5344247800e299c8a68a5109de19bc3ff848714ba29844198a62847f001c33a8a66842f36bc6d883d31b59082e54386691545076e07a81da83e718bc7be82ae83ab138c2248934838b09743dc8215042e359a0d7c553117106a62688b208327001c498418f899e2d020c6c0071362275416f89c68313001c5034187800e299a0b6c00713a505a6272917482cb19a44be40f9800e25ea058c007147500e60038ab48043081437b401f800e2af200cca95000f008426f8019000e00e40c380b1031e007c00c80070042137c5138357097a05a2058c01f1215008607c801f897a00e434f8021003e2aea010c019004200e40b24021803e08fc7a884bd003e00640038039031206bc384872923722aea00cc01f007202c400c8021129e137c0b688ed030f12fc772844e82db02c400f8019129e137c01c8021031e252419682e90bda007c1294019816200644ab818702da0d84058801f0072094c2f987a70b7e23c20c3c0190162255c0b684df016200e40c3818f12cd061e2e8859482db02c400f897c816306340c3802109c200e405884bf02d902c60588187121502c60c380210072007c0c980b10e121ca401c82470915064e0c78a26831b03e40c3c039041600640c3818d003e29a20c6c387089d061e0c3801f1265061e01c820b030d05a61968168830f063c00c801f030e062600f8a98830f29a401c835f09c20cb4174825882db061c22741698072116a07cca3f003f007c003801912ae00e400c801f004212f438a8a62803f00e407c801f097e203422786ad0f4205a41748337169a0c0c12e8297032a2b2c2d6821500ce28120b4c01f007220340b48a92803f05b401c801f02ca24b20b6c01f11e2007c0c4832d05d200e425e84e1106e1c24394816d09f906260b48921003f00e407c80ad03120a1425e81d5031a0a7c8078a3715e63f941a9804d003e0a3438485ad09ba1ca4248841a831b0624174803909ba06341d285de831b00e426e81890a3a0a244a64189807203e427a8189053e12220c4c169152605a401c84bd0589043e073810e82db11044924169803205a40038021097a298c01c871512ad05a601c81931ea205a4496803903263d4400c80f30ce205b462e900f06fa36ea0b6c44f0d463c440b483a312ed05a601c81931ea20da431f880d103605a4279867118ba3ea48a78b390b4e1e1426988fa82d300e425e880d03263d4401c81c51215038e332818c816703dc49540a180d2049a01cc039014219948a789ce814300e41c74061867e046409f844901ea32e490686a31e221ce4166816902d900e601c80b30cca1af201cc0390166038c3328f9122760bcc7fb90450c26126c25280610042006426d86651226255c0f984bf035204641af816f0fd21ac421d89eb0d4a2c7c20e406181c602cc01c80a1097e3e4426d861500c22cb4123406189b60182050c6651fee172489d8f9112162414478820515fa0d7c7d280bb04ba1ad432186df014100e600c8039148e00e40108359000e00640718913097e046c4ab81890fd100e60718039051e02cc0718665229e0a4a14dc35f023216e2149c8ff097e2cb449e428f81660da431f80e30cca13cc41a8fa9201e2ce48a78601022a169c3c2828f0073287401c890a851f12dc4d9835903b223fa030c0610c290806603804083b7112416583a104021cba059c0e30526006425f84f50cda289c528828f165a29bc0ed80b2852719b44904179852215d2039c3c520e201cc0bc429181e603dc48e428f82360692145cc550d6201020f3d08d078a041e03980d681c7) (ReplayFast.packedGroup 6 0xb4c4cc4001805a00041348003006a013c0298e850c520672029c43b04d21b8c8238f0120ce3a0c1fa8078809f399473080378dc6411a01ac003006a0f6402b403580060004732800104d2270c1ef83d31a0641ac72e4003800209a40018e651cbe1b8c06a9047138641cc28840038002013c02986e304d2000c8238e788007000c1ee83cf1a0e41ac73540038dc6083401b8d5b006a01647eb87130e2e1a6c34b809b0006021c6c380c900fe341a02cc3ef20ce014201bc20d019e08b40628d071c4600dc6c34053809e1b8c06a8269208e014c02bc2691385014e8398512809f00b42778e7d01aa034c066844303a234346b08d8d009e0f7474286290a16196a027c053041a013c1fd8e8b045e015a027ca2b017625a2017c443031d00b62ec800104d208347328beb005a013c73e80d5019a34346c6907100a639c41e8802f1c6a462c16782d10382015a027cbeb04d208340278d0d07b600bc71a91b723160b3c1688e710382016402bcfc71c4d00be017820d00ae01fc7e386931c4e3d5c116822f1ac20ed4745404f819e0324032402d80021764732820d1bde023472b802d009e0334848408d826a343406a80cf019239f4032cd611b1a00d41fb808701361a6c3898a731d0a1e3410c404f8bb237bc0008e6522a600b406a8d0d0c7604c474283dd090e04341778958805b17640008e6504d639f431c8e950c763a141ec820a804f090454c4001890e009c01680cf00860ebc0ec86651f761544134808522a64304036800104d6097431c8bc50602085c162402d809e009c000915304d2121c885802d015e133c15980d90c6e0ef41d991610a2e417c1e380c11622430431c8bc50602071a027c027000209a482e804f0a12121c01680af01b20ef4130916120bd013e134905d004e000424382b3005b0ebc89283c0804f121c0138443000208d41d740278a06110c884850b1ee6034c06a915304d209ac24381cd075a149c15386e30cc2229c166808c800313c400080d3019a110c7e2817b1ee60a9c1b5881920f10006000804f090e0eb42ab8027013e02f41538fc4804f13c42438001009e05248a9826904d6083429b851b0a2e14642ad83ed004e01c40e9877100ca3d7c0e5800d009a010c22888a70602016c25a8da30a1237046768dd91f92377a013c557009e13c401380a7054e20640be4027890e0ebc000c04f09e2454c134820d07de02bc52b82df0c6e036405e80bf004e14dc28b86e30b760ea41d583c7054e074c0cd817d0c7202940f98301044a00046d185cd005a3372013c4cf10e602bc13484f105be036405f8a570c6e19941f7804f0292454c10685d9090e18e4317805b07660f140068027009a0abc11280a50452101422885eb1eaa0c040e3823302ea0ca20e3cda31b620e346718da5042e071a112c3011b4636c43a486bf044a1dd43fd8dd6844b14e435f8f710eea1dac3fd8fef07a63772027c4f1029209a4002822d044a08ac2af804f0dda0b7c06c80bd017e07ac329817504f60eca16fc0c920ba05ea16ac4871f760f041d942a78616308a150c2a708fa107c15042cd821a18e4453856085972b6c07f41319bde04c46da42c799ca33a41ec8cea847f0b2c16388f7127226e411f89ba858f0b9c16342cb91ea26b44d78937047f0cac11f42c7858e0cc449e81f1139d0b1e47e88eb066607c2162c8f9127626dc1aa82c482e7259c54c835f09d602ec0b985d118c10b161998bfc8567110c0578a5701b20ef40ec42a788fa0a9c1ed83cd1a690a9e69583d51db50a26375907311410a1e0f5909084cb02ec6ca804083b7127484a41d9899e1ffc60284a522c50696134816c80f30a2403c8a8d034a2abc0ec83411556076c4b8867516ba29e40928a3283b7076403c8a8d05320a220ecc28903b201e45468115246a25c408c8aaa83b301e454682890cea069455781d912e213b41b1818700f22a342dc8927068a423c35986f3155606945578079151a179c5ae8a7883b3061c1448079151a004449390e90d4e1cdc2438aa7012e2aaa0d2c1d9030e01e4546828903b648d408a914d124e132c13281a514f1099603c8a8d1f22076e1448079151a4534493865f0c0225c40ec818721d21a8c377864d0ee229e20ecc079067a2a320eac4cb03b101e6144872b03b601e45578cbd0d463c4439c8aab23ee25c480781d51535076e4938079155e0a243b88487041e2aac53c8aa712e22a6c22483b904c901e6144807912e2121c5558aa713222a6a03cc079124e0cc40ed8a7905ce28cc2e884e90cd217b20edca330c9e0dac2ec85d115562a6c03983b91ce101e61448a3322a62804334807914f20dac0ed8fc480f30b9c1448a3322a62804102825f065e0d5c03c8376844f0f0c37585810339084e8d783ec816702cc0c3420986ae0a1a0bbc4cb2415047e1a2811e82ab05ac127415189960cda09cc2ed04f20dac0a4834700ca08242fd85f902ee05543724017940a062424389fb14060a9c4a28061120a062409c80ef01ee06a400b413989ce04642248061120a05444fb91f70d661a1c23f86a10d621cd409c83d1044d05460c48675068a45345ae8a0902a227ba030c4e7098a0182107c213041d0a9e0c484f1090e280c50282a7120a00444fb82071412083c1b78771201e323c7be8af2840f11243348b69040e061c1c88104854f)) (q (ReplayFast.packedGroup 6 0x302078ca2701c605ca01cc10d00a600e2071c96702322a4a01cc01100723dbc5a740b38022147c73440b18aae3eea055c3b90021026e275920c812f10b45a880958542004202ac3a1002100ee139835505d20cb40aa401180aa021c01d8011124a260454e403b812a295400186a31e22025c01d809a813f115c001409b853225b204bc0030cea453c4e0403b964e1a1401d409580061a9c39b8487153e025c54e403b807629d2046c6750005015602a8a868023015454380030022453408f85d904c604a44ac8dee80ab000c2438a9f00aa0234001877114ea02548a9820f13f625b419782e703e102560468a9d00061dc453a8925066204f202ac003145a097c19989fb090e454c54e892500060154551877114ea04f454f408d80aa2a8a043c487000501563278371041601544b682a5145901560018487153a2a7c0018a2d0666081c49284291971013e27786730ffd00ee3b88aa280730b1c01c8dcd07be373a01cc3dd07b6376a018c38d006204da011cdad1af210bc6da401f966a367200cc0bb06ba1bdc37086010d6e0802003d00f00de42a2001c0070312000c12c801901f2045c1ad8141007209cc14580b0800f007c003821f003e199400182590032021a00fc00304b2006407c811706b6001c01c8285007613ac2dc81930c363d6a00cc0070032007c4268188803300643388006803f00640038011032604fc001825900720b9441a860100aa06e40584019800e0064332914f02d9006600f80070022064c05883fd0f4e1a948748038800f02c401c8019065a000c12c82e5009e03e4011801f0226001c208404f80720cb4001825906a20b9413981548047013c001825900320d4401c80230cca20d414980950c02046c0ea81928047000c12c835100720b940a88022809f000c12c801906a200e4142818904be093c07c804f011a03c40c9900f15e60a7c133408d8032000c12c803904be081419682e5003e044c2b98703000e1252027c0190312097c01c8285053a170c0274039830e00e4046866515ee05b2046c341000609640b6826d210a007c3238367010f03e460c829280ab000c12c811b052500e60c380190666021c14980550006096408d82e706a20a5c01c8ac9011a1c0c382819302da1ce409f84cb0dfe18348ff82bb0bde16b42a087bb031208442d88679048e09d427183b90bee120c3be860907cd00e600c83330526015400182590236199401c827101360624001825905ce0d44058815303161c0c07c86ef219620d204dc00304b20064173829306660154332803904e20c54055831d061a046c04d809e8157000c12c8fa90cba08c407c409f80020c740b6882920ce02bc799409b800214ec5e280ab01de2bd40c940398cca0064199829300aa18fc001825905ce02c401c87031e221b7437791f701f205241b78fa9106a09f42bf84850312097c30840398162000c12c829302360064173815302da062457c8347033e17bc2fe82a9007203bc26182431e590236199800304b20b9c56485cb0e0a03e478a8063012a01e48bf8188810f061c17d816c80ab000c12c801905ce007c089860709ca0822011c193000609640559117069605740d580388007008c0c3805500320cb400180f9010e027c1748115013501560468365004600ec1418193099602c400180f9030e2cb4149400380063e4405880870046061c00c83530aaa054401c80550325000e00180230076007c1b58087030e023414186b90162001c0c984e903120d8412d8656810f008c04686650076021c0d983890225021e011803b030e023407c80b3010e044a059c0f9004600ec0c3808d06da0a4c27380b3050602c414d81928167199407c80230032184c7fb812d0b9202cc4f280e2816700641aa8293030e05dc0c9402384f2008c00c80b30cca044c0d98ff7208a0db44d080f90b92160c254923101c7062458080b08167008c059819301c603e40808677056102ce05980e301f102ce14980b10046006413c808d06a602cc07986010c2605a400f40f382da02341b58f83036211a40918121004600641a9811d03120b0412f82050dba095c2e4825501e50476000811d056d02ce3d387a3016503ce0118677003e006400385d90592336c09c818881c7008c00c833304f202341aa81310326038c079801f0cee423c72d8133193e078405841318046006414991f71e221c0c0b681b50312161405840f3804600641aa8295022a09e404680e309d605ba071c6b11e2202ce4c182c1068e0622011c023003e038c058834104f2023405980f9002206040c940b39e0e00040c482c3030a064c78a8f5122fe01e204fc08d030e00ec04f80f90166021e1b28283032643a404386a28167027c07c81870076023400c82e90166184c14982db023240146fd83b9048d02ce00c82e9011a007c33b81131d6e0a8c058409f813e403c001409f86d600ec0c3808d0506064c0588389201e43a43328429003d026e275860a811b0bd40b640879e220ab203fc487075d0196140812680b301e42db898880af05e4148890e80a7061c07980b2809f00ec7224035868e08f413b82388007001c2ec867702263a52000c1a5000209a401a85c9046e000a01ac48704d2000400180010b92454c134826b04ba13bc182823e805b178419883750e061c1478886a5197a25cc7d28a368007) (ReplayFast.packedGroup 6 0xec07481ab08860264439866501e100ee00184d1003200ec01580010b860a3c22180ad15e621cc2d0802701b207d416e8ac71c2e38340b58e1281b300ac00180d901e60ef446340e98006006401d8091023200ac043811309de19bc3b887ff051204a407483931c1633ec0b48e048227006412e80910126009c2ec8e8a81d3000c01580cf01aa07d47908ac71c2238540b5908d1c15024e1998092819b0d8c49085b9030d032600c80010006243c4f18a5306761dc40438a4114963e9c3c48cb88127044c0f84091819a00ac47880010056024c048818d030e2c0c04389728123000c268802b088621cc4be800301321994268844310e60244199825d06ae13940c382e906ee1c0c3d180c90cad024e015801912ce0334015800301d204bc13c877102ca23c4015800100060974031870103520d247b3818d12e603bc0498449098617543cd879d0e6e1b5c22f845d0bde0aac0ca821d00aa2502097c02b0002000c12e88f109a2018c3808f67031a25cc06984c310e614940b28a0c81d3006417d803a819b024400c833f0056000c12e848712e6131407a8cb9027a1a9c35287370e0a3cb47cc80cd12be19143b89200819b183c0b2877110a1032601582528133110c57980ad02390246015801912cd022e045815502da34c2045cd3d02ea3b8a01cc0391de2350c0b48ee880e7342c73181691cdd01766888e6902d239da01cc0391dc205b4697403982ea0172015c073005601e400c80390002097404580d303a204dc06489f701320242064c0790192026400b40c98b8601e40e18d5f0cd20662045c073005601e401c800304ba121c0458099019a202413f899501921a9417383850e0a3e6454240cd807200ac03c80990992006412e8a27152206ac1028156819300e401580790116026406680c901b103360018487005601e400088310d3103260018d5b090e00ac0648cdf02ea054c6ab8f8f1ab901ce01580790072000c000836b002e3f1404c80cd019203140398d591ab605b466f4091800200ac2e185d90032009c0d58d76805700e40a7800309e2052400c800104ba133c22187ff0cca022c43984870c6e18e4317803b00b604bc1b58fc502fa01cc06480c5017a02540e9910b034607fc1a680e9005602442d2841c825f0cec09b812f01db29bc0138a91152603b454c412f86f61c143528cbd146e0b2455b408b8002005a01cc001002e000c27881490072133c22187ff0cca016c04581b515e6018c0569071025e10640d8922b07d20e52045c00309e200e43ff86650116006412e890b124224cc496832f062e007c3e880b91e9500e6045803912660064490890b00f219a41264039800613c4268803903de06d42438637072641c404a80c9019e224a045c00303a2022a0d8c1b5000620145798063036205fa0dac00321220e9c062825083673434738816f02d23a14732848723bd022e0e4900f046e1dc41138b530dc6206404541b1819204bc04a41ab803200044fb85b700f1016602c8d06834b0bbc13c81e903ba47b489b419f9cd23a040aa8e76833b449441880e082cf059c0ce8e6102aa39b20cec17302d639720c7c1691a49062e75c8ebf02d234620b3ce6b1cbe057473c411f9a8a05a4779411d899e14340ed8c051eb201340c241058a9a025205fc0ab1c7d025e31d8d008117025424383b2809f022c02740599cf2004472f405180a2016202ecd3b02aa350a02ccd031a120574682405180a239840b48e6c80a305bc0088e5c809f100c1f64041a11a205c06f40398006134427880d3019a224a01bce571a1a04d46f7401f89d2017200cc18f04da000c000825d0cea005c00f8a57009e081433a803706ca0bcc5ae830d127a00644eb4037840a00dc020401f8006088433a818f04da007c0f7914d023e041401bc93d023a275a00fc003044201e40008675090e09b401b80cf01920214080883113b63fb400f834105f2328c845401f80a6007c587893c806f000c110848704da000401b912500260f1404b8095031600e201bc003044200042e18675090e09b406c803713b20eb41d791090ab60ef491a88011032061c02982f300b21fb201bc00304da088433a80010b8603640288817090e063c04a8037100202fc01c40378b86063401b405180f2121c0b383bd075e014201bc0371f361a447454193899e110c7ac841d0aae0b52020ca7f150a257c08c8040831f09b44cc418b8cea0be43199212831300745494185890e4582020c041230e0d720c0c0cf0129055e07a815682f305944b3401187ba00420bbc43d002105d61ed801082e70f64008416f87ae00420b6c3d5002105ae1e9801082d30f44008415d879e00420aac3cd0021054e1ef801082a313040f6414189d6099209cc3552419019e0008066826f481c122402d92ee24b453f802d152504c6548818721b22482096c439092610d204dc3bd01e6042a01dc00104dd00b60168003007632f424389ca80770d0c351402d8006121c1738167005a0cc4173811706b604c451b812d007605ac0c3827105f60d1c0cf82a901de026a098c2e7022e1fe2096c12d04be005a096c33105ce2e241114125849628fa091c4870a0e140c889411d824a273a08dc4cf0005044e1748186820301a463a900d024d023e20483ed011e035a042c00d002a021207cc25302321592079c01b002a))) (q (q (ReplayFast.packedGroup 6 0x5340a380c5016e08ec0a583270026154c0d3855d08ea056c04ec00500260344165805080270314000840d224a3dcc02484130a32027402780bd08c2004c002c4b506260012009c14706220c8c413823b002504de6f58de902aa379a097ce831cf605ac737412186d6048415c412d99ee33cc0b98cf88257151c2e19119035e07d422a41239cde39dc3228e7281172a4402a80788007022c001411f8366000a04cc099000504760c28002822f064c00141018202000a08ac1230005044e8528002821f4524001407f80fe000a084c2870005041e0ec8002820b076c001402f805e000a07ec393000503ee439800281f3228400140f7a256000a079ca57000503c63ff800281df3f1400140ed8442000a075d091000503a67c5800281cb3c8400140e182fe000a06ec505000502f62818002813b1334001408f89de000a044c4f1000501c6337800280b71434001404b8a0e000a01dc17700f100ce0ae887a801f168c04740078006003c3b88006805b028c04a400f810e00b4001892115262a442248a9909ca000407a80ed00e20dac2ec8027078a0e9c7e280ab022a048405c847f1d7a375c0f5873f1fda0e6c007804b0d1234e476f8d731d4e2c14096402d80062a4c548844922a600b44fb807900aa05440c3839101d9001e0018237000642a405e8007201e18fc278814910320424095803301d624842688af3042606f2019c003201e045409f84f1152619bc24388350ffe2a4430082bd00f100ae7418d5d07f63982002c003000a00ac243810d00a62dba002c0030056142c0028325094e0c8424382bf218200043ff9109078a00cc06882390b86161c00b403397ae2b4c0b48bdc8057000c285831b00564634001849f02c203ec044805b0c7e06240bc803b02322e54002831b064201d48ea8129006606ea044c003094e0c6c044817d191e04aa015c003093e058c0b080450a160c6c31f8001100a02740688f5b221200ac02d8179090e06242298fe502320f145678ba902d22e9206cc4b508ca043a06ac00300b6199447440d38b0201b67af800100da041a034c06901ad033e0008040819b477c051c00100860332045c001088602b405180dc806f022c01b40cd8092038205ac42f1cca057474240579d9e063c764402180020e2200fc25f003e00843329008807f00fc1b9805c807f062c01f887b02d233fa01fceaf110e3afa016c001088602b440280fd15e6038418580a3007e066a015c4d106360c4c0cd8160803b0074016401b8a16000a00cc003003602d42bb81af20d6034401581f70c6e17640158577229206dc81885d70b4e18a424387710886000411e8be71d1e44ac18a830b1a2a048c15f828d0ae20bc402b80191b3e11ec6ea402b8aee16748a3905b0c5200aa00dc0b5000606dc22180cb17ce140c2838101003603ac92040c98ee2000a062c443000502d683580a99cc63a0c0ae8e6e814b0004070406399c205a46b54037823e3baa016cee71dde05a46a0402b8dc6228200ec01d02aa05b4696401d9dba05d469b401993e62a245478a6d149a03dc26085b701c90006043803700322a4c0008037005625da000c003005a00747b380d300c600dc0158019000209741aa84d110e6062400b832f20a21c0c3828f110f463c54052908f01f24662052c19103c900760c380a501ee0ba412e835503f61c1c350813b022e00dc0018a7f0ee200742aa40a5806e2ac2016c0a5005600dc1d280190006097455880a90ee200b2054c33303120dec38286a5197224b2052c03700322a4a049cd0302e63422048cceb02d6339a03ecdaf1b62054c671407780fa01dc0ba81731a4101f67618d1f00223b4203bcd1b02a63b12039c1751cc1018670781751c0500ee26882b4806f000412e8091012600dc01d81ab033247dc00b8f11065e1c0c33491c6807701840018487000200ec01b85c30122046401580731bda08d48ea8fab014901ce015800303521a0c07d8ded00ee01ca030c003090e000401d80370b86024408c802b019e03544188f6700c237b473d8e63046a40040b981f51d05018601b8091000206ac0b891f7002e1ac4352899b00f100de04380030076018c22180930122046400080a90192033403e80c500c20f0c14785670ffe41c431c83c5006e430458984271af5018600180010076110c05480cd00fa024c03180910232139c00c825d012a488403091f706663c440f8870305ce471c45386690c5218cc05a81a501de04e448d40cd8152000c2218001019e106c7ac908d07d21f9c0b340c98006110c26780011e7e05147a385810aee060420d40a981520f0c28b8825076502a6001803b00c6110c0488119221602a43128183023a0e6c0678de91bd605b467740a9800600ec0318443012200ac12e806123ee0ccc0f88f1105c21c0c8e3866503b6064c05483b323be2d82030c091003224840308a9080fb106c7ac828f07fe0fa41e1810500f902d631d80b48127000c277866f0ffe00ac00187710252024408c80010b86024c0d58dec8127000401d85c3019200ac00187710252021c0488119012637b2064c00309a23d9c0698872812747dc35886a502e232f490c403b81220464273825d012600ec06c80190342033400c80c90b72248a06cc02b0032000c3b880870252043402b8d988077097404880030032024c08c802b09a2) (ReplayFast.packedGroup 6 0x458403380cd011203c40388019002e008400385171e3a3ff4012817b0172275c00f89988007021c013800301f900ae024804d01c900a608c8178804f00840048001010e067405191611e3a442c03380d5004e008433280dd002e1f7420391e9055e061c029918f0261009e01391cd029204a45c98b6d02662f3a013c14b06320c7c0a48087221600840648029046a028409391df00ea07fc16b8625004d00a606491cd06320c7c010922f05b21894014814301fd00a60df8027914e2fda010c08d0041005667c816b19ed004e00980151ba605b46ed4015802600540a98dd0804b008c82e8087014a01241d9851b1f9e4494012800101be03540378827080e023c06e8413001d009683785170031008e8388166802304b4030801102a6380200ec05902a601ca00dc16d02de383a006c01d001a006c0b68d46803b3bec779816f1a89006e0b5800c8033001405183b2802702446744009801200140008041010e067c0b3863b002600ec00280011cbe390472983730115004e0028001008200240b38629005218ec0cf810502360264089802f239203ec0098e7d1c82394c328805e80130014043800100120672009c00500020104043801300762a440038a9301c624840048137015603d411a8fab1b59004e0028001008205dc03c80130012067c0b3863b10f50026002811b01f600040208087014604741d98009020d004e0028001073e05540cf8167110e18ec728400b9e7e145c16e8005010e0004005819d00020e2431d800502cd002e00082dd000a021c08280f31ea2027c08b80c3021a014c0114009801e00f40618009000a041479f80010026044c057855f0b2e04bc0058189002e085405f400b800a39dc0058e8080270014007803d01860024043912502cd00260028087020a3cfc00085510b3618ec089900101d201e407580090061003e002800f0aa2153c01b801d0c8a00e2007c005010e004c00080df1e7e02540ce80f3015a003c04d809f00a601f200ac16f02d633a2007c005005a047c00780ab0312108c740400f800a003c7354013a216154c04a400f800a02540008087224a02bc00b800f02a63bd475d82151d49003e68b8d37042a344a006cef702a634f2005c16b08463bfa004c06b2131001606280050026002c00480c500f2003c000801b001a005400c8577035e08f401340198012004c000800f018a01e4005801b001a005400c8035004a00ac019804e806b0024000800f018a01e400580130036003400a8019019600ac027815d1c7a355c6c180351f9a38ba01ad05304921b2c37383f0802b005431d8050802b00fc02b82f110f60fec0314013818a00242a3901a801b003c069400b81da001c4b3843b018a01e41f280090b92086c513400980120314002c00f0002021c00240098002004c022805d00a2032c006800f00160024023400b8002004c005804500ba005402880cb001a02f4332824b00d648547b281df115a21ec01a80430d2202d473840438026011402e80010016005402880cb001a092c90a81df10f602ec01acd8502ba362200ac00d008a017400980ed000e259c05d8051019636140258d88801b011402e8013018a01e402880cb16ee01540438a3680170194006800f00020054005804301ae03040078065002a01340728001002601140628f73008600340768079000e01a44cc88ff06a6267c0eb8989006a061a034c08903fa080c3ad8f64808f011c1254015818a01fc032400980120054000810903d601a2006c0c5001201fa002c3ad075e146c28c800d08a20012032c0450026017400d80b280bb003c0364045818a01142a3801300f20174007800103cd0176007802b00a202a4065804b009f35641fd8e5c8097057405a8d82804b00ac73b815d1cd1004e012857d0002004c06580ed018a01e42cc8087010a04040758030802700942bd80ed018a00042cc8013137d001605e804b001600241f681110009011628b80870759009601280710c5203e2012c0250b3a000400785690aa6031488c800f0002009e3ee8016804b03b4062807900020094065808103ee020c0f181af0c66021c01380318496289c4a68a39106628da013c087017a012c06580ed001e031400080e102f603bc003812111263df48de84550256061c029801705d2071417b402581da031403c843b004a001c4b38027144e0f940718140804b003c00080d721f20314009c01b010e18ec7c7803f00ae394443d8169012d003e05e804b004a013c29083c3004a006c02785210a32031488e800101a2003c009805100ba1674319810f0c5203e40c480ab0245009606d80250026034406380012412006c018809d00ba021c31d86291f9e00a428d85230a5202dc2ce85d3008a01d40328047839e03ba022c1f9008e0494328811e8063034406d9209004a12bc25680c7010e18ec3198031014e0114073810b01b205642f5819705563e3403d40db804a004c06880db00a1027625784ad0139036e1e183c50a4600540438450816f40c407c40a7810e12bc25681151f9e00c204ec46308e10096000800501b616b4000800501b60094053804717962f0410a8016804b021c09c8001000a0c44191814d028e031405b823b02960094068810b01fe027403a813b035a0c6418f81490c5244dc094413b8c760c4418f87d88273000400283110646)) (q (ReplayFast.packedGroup 3 0x4c043910b0c72003431a862b046a000c00382f905e6040c0af400780a600548de80f68007000c003400b80120014000863b010e02c40b34009801e000431d8011000a021c00b811b000a000431c863b010e059c07d80190016002200bc83102cd003e0028011000218ec04a8087001e4494052400f800a000431c8105002218ec04a80870236107407d8049001e0eca008c005019d000600280010c6e008400440018002006c01180170021006e000908d02cd005e03b81350126341a00ac0290311001e00a8cf48007006c70481531c0d000600280030112028c000836b024205f2000c0030002021c0ce910b0146) (ReplayFast.packedGroup 1 0x280010c76021c0048003104a45848468059003a024a001c009000a000431c863b010e002c04a91611ef200ac02d8089000a000431d8095009a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok27956 : (runProg 6 (evenMask 217) (s27956,get4 s27956 0) p27956).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H4_R1_H1_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1.H2 := by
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
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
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
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z113 := (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))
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
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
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
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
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
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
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
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z955 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1120 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1174 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1239 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1318 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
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
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1443 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1448 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1454 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1457 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1475 := (m.upC 28 0 [30, 12] (by decide))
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
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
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
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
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
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1994 := (m.upC 38 0 [34, 46, 54] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2000 := (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2305 := (m.upC 44 0 [46, 12] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [45, 46] (by decide))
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
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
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
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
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
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2751 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2752 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3019 := (m.upC 58 0 [50, 42, 26] (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3034 := (m.upC 58 1 [59, 50, 26] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3043 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3079 := (m.upC 59 1 [58, 57, 63] (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3169 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3216 := (m.upC 62 0 [63, 58, 54] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3340 := (m.bitC 2 0 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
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
  have Z3493 := (m.bitC 17 3 (by decide))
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
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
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
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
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
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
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
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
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
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3927 := (m.poolC true [26] [16, 32] 1 0 (by decide))
  have Z3954 := (m.poolC true [47] [16, 32] 0 1 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4137 := (m.poolC true [13, 25] [16] 0 0 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4151 := (m.poolC true [13, 35] [32] 0 0 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4175 := (m.poolC true [13, 55] [32] 0 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4203 := (m.poolC true [14, 25] [32] 0 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4207 := (m.poolC true [14, 26] [32] 0 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4226 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4235 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4239 := (m.poolC true [14, 55] [32] 0 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4264 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4268 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4274 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4275 := (m.poolC true [19, 35] [32] 0 0 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4286 := (m.poolC true [19, 41] [16] 1 0 (by decide))
  have Z4288 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4290 := (m.poolC true [19, 42] [16] 1 0 (by decide))
  have Z4292 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4298 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4319 := (m.poolC true [21, 25] [32] 0 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4342 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4353 := (m.poolC true [21, 55] [16] 0 0 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4382 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4407 := (m.poolC true [22, 55] [32] 0 0 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4434 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4445 := (m.poolC true [25, 42] [16] 0 0 (by decide))
  have Z4447 := (m.poolC true [25, 42] [32] 0 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4453 := (m.poolC true [25, 55] [16] 0 0 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4455 := (m.poolC true [25, 55] [32] 0 0 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4471 := (m.poolC true [26, 31] [32] 0 0 (by decide))
  have Z4472 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4478 := (m.poolC true [26, 37] [16] 1 0 (by decide))
  have Z4486 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4487 := (m.poolC true [26, 41] [32] 0 0 (by decide))
  have Z4490 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4491 := (m.poolC true [26, 42] [32] 0 0 (by decide))
  have Z4492 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4499 := (m.poolC true [26, 55] [32] 0 0 (by decide))
  have Z4500 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4539 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4540 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4567 := (m.poolC true [35, 42] [32] 0 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4594 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4597 := (m.poolC true [37, 42] [16] 0 0 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4602 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4606 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4607 := (m.poolC true [37, 55] [32] 0 0 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4618 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4659 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4660 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4670 := (m.poolC true [41, 62] [16] 1 0 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4672 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4679 := (m.poolC true [42, 55] [32] 0 0 (by decide))
  have Z4680 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4690 := (m.poolC true [42, 62] [16] 1 0 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4692 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4693 := (m.poolC true [47, 55] [16] 0 0 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4695 := (m.poolC true [47, 55] [32] 0 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [32] 0 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5886 := (m.poolC false [9] [12, 60] 0 1 (by decide))
  have Z5890 := (m.poolC false [10] [12, 60] 0 1 (by decide))
  have Z5902 := (m.poolC false [18] [12, 60] 0 1 (by decide))
  have Z5942 := (m.poolC false [57] [12, 60] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 15] [12] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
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
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 53] [12] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 54] [12] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 57] [12] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 63] [12] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 10] [12] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 15] [12] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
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
  have Z6102 := (m.poolC false [6, 9] [12] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 10] [60] 0 1 (by decide))
  have Z6110 := (m.poolC false [6, 15] [12] 1 0 (by decide))
  have Z6112 := (m.poolC false [6, 15] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 23] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [6, 27] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 39] [60] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6149 := (m.poolC false [6, 53] [12] 0 0 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 57] [12] 1 0 (by decide))
  have Z6164 := (m.poolC false [6, 58] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6173 := (m.poolC false [9, 15] [12] 0 0 (by decide))
  have Z6174 := (m.poolC false [9, 15] [12] 1 0 (by decide))
  have Z6176 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6180 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [9, 39] [12] 1 0 (by decide))
  have Z6204 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6214 := (m.poolC false [9, 53] [12] 1 0 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6220 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6234 := (m.poolC false [10, 15] [12] 1 0 (by decide))
  have Z6236 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6250 := (m.poolC false [10, 27] [12] 1 0 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6254 := (m.poolC false [10, 33] [12] 1 0 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6262 := (m.poolC false [10, 39] [12] 1 0 (by decide))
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
  have Z6301 := (m.poolC false [15, 23] [12] 0 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [12] 1 0 (by decide))
  have Z6304 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6306 := (m.poolC false [15, 27] [12] 1 0 (by decide))
  have Z6308 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6309 := (m.poolC false [15, 33] [12] 0 0 (by decide))
  have Z6310 := (m.poolC false [15, 33] [12] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6313 := (m.poolC false [15, 34] [12] 0 0 (by decide))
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
  have Z6340 := (m.poolC false [15, 57] [60] 0 1 (by decide))
  have Z6341 := (m.poolC false [15, 58] [12] 0 0 (by decide))
  have Z6342 := (m.poolC false [15, 58] [12] 1 0 (by decide))
  have Z6344 := (m.poolC false [15, 58] [60] 0 1 (by decide))
  have Z6346 := (m.poolC false [15, 63] [12] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 53] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 57] [12] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6397 := (m.poolC false [17, 63] [12] 0 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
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
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6445 := (m.poolC false [18, 63] [12] 0 0 (by decide))
  have Z6449 := (m.poolC false [23, 27] [12] 0 0 (by decide))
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
  have Z6488 := (m.poolC false [23, 58] [60] 0 1 (by decide))
  have Z6489 := (m.poolC false [23, 63] [12] 0 0 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [27, 34] [12] 1 0 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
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
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [39, 53] [12] 1 0 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [39, 54] [12] 1 0 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [51, 58] [12] 1 0 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6673 := (m.poolC false [53, 54] [12] 0 0 (by decide))
  have Z6674 := (m.poolC false [53, 54] [12] 1 0 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6678 := (m.poolC false [53, 57] [12] 1 0 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6685 := (m.poolC false [53, 63] [12] 0 0 (by decide))
  have Z6690 := (m.poolC false [54, 57] [12] 1 0 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [54, 63] [60] 0 1 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 63] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 58] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 58] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 58] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 10, 53] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 58] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 18, 63] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [10, 15, 53] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 15, 58] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [10, 33, 53] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [10, 34, 53] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [10, 39, 53] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [10, 39, 54] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [10, 51, 53] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [10, 53, 63] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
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
  have Z7439 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 58] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 34, 53] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 34, 57] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 58] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 51, 58] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 53, 57] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 53, 58] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 54, 58] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 57, 58] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 58, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 58] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  intro h12 h16 h20 h39 h56 h62 h72 h76 h80 h87 h100 h103 h107 h108 h120 h124 h126
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u39 := posOk (f:=f) (i:=39) ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mpr h39)
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u8 := (R u72 Z353 72)
  have u29 := Z1466
  have u93 := Z1467
  have u44 := (R u108 Z2242 108)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u60 := (R u124 Z3052 124)
  have u61 := (R u62 (R u45 (R u29 Z3115 29) 45) 62)
  have good : Claims4 f s27956 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z4254 u20 20),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z1040,(R (R Z5477 u56 56) u120 120),Z1040,Z1040⟩,⟨Z1948,Z6358,Z1948,Z1948⟩,⟨Z2999,Z7354,Z2999,Z2999⟩⟩,⟨⟨(R u72 Z173 72),Z4487,(R u72 Z173 72),(R u72 Z173 72)⟩,⟨(R u93 Z1299 93),(R Z5697 u107 107),(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨(R Z2212 u44 44),Z6554,(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨Z3325,(R (R Z7467 u16 16) u80 80),Z3325,Z3325⟩⟩,⟨⟨Z502,(R Z5087 u20 20),Z502,Z502⟩,⟨(R u29 Z1470 29),Z6028,(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R (R Z2461 u16 16) u44 44),(R (R Z6782 u16 16) u80 80),(R (R Z2461 u16 16) u44 44),(R (R Z2461 u16 16) u44 44)⟩,Z3613⟩,⟨⟨Z776,(R (R Z5317 u20 20) u100 100),Z776,Z776⟩,⟨(R Z1653 u80 80),Z6200,(R Z1653 u80 80),(R Z1653 u80 80)⟩,⟨(R u113 Z2613 113),(R (R Z7070 u16 16) u80 80),(R u113 Z2613 113),(R u113 Z2613 113)⟩,Z3845⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R (R Z4298 u20 20) u56 56) u120 120),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1120,(R Z5533 u87 87),Z1120,Z1120⟩,⟨Z1976,Z6412,Z1976,Z1976⟩,⟨(R u124 Z3082 124),(R (R Z7402 u16 16) u80 80),(R u124 Z3082 124),(R u124 Z3082 124)⟩⟩,⟨⟨(R u72 Z277 72),(R (R Z4540 u56 56) u120 120),(R u72 Z277 72),(R u72 Z277 72)⟩,⟨Z1347,(R (R (R Z5779 u56 56) u100 100) u120 120),Z1347,Z1347⟩,⟨(R u109 Z2317 109),Z6592,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z3434,Z7522,Z3434,Z3434⟩⟩,⟨⟨Z550,(R (R Z5144 u56 56) u120 120),Z550,Z550⟩,⟨(R u93 Z1495 93),Z6070,(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u113 Z2511 113),Z6833,(R u113 Z2511 113),(R u113 Z2511 113)⟩,Z3671⟩,⟨⟨Z921,(R Z5345 u20 20),Z921,Z921⟩,⟨Z1723,Z6252,Z1723,Z1723⟩,⟨(R u113 Z2708 113),Z7187,(R u113 Z2708 113),(R u113 Z2708 113)⟩,Z3879⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R Z4354 u56 56) u120 120),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1146,Z5587,Z1146,Z1146⟩,⟨(R u39 Z2035 39),Z6454,(R u39 Z2035 39),(R u39 Z2035 39)⟩,⟨(R u109 (R u93 Z3150 93) 109),(R (R Z7426 u16 16) u80 80),(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨(R (R Z352 u87 87) u103 103),(R (R Z4608 u56 56) u120 120),(R (R Z352 u87 87) u103 103),(R (R Z352 u87 87) u103 103)⟩,⟨Z1380,Z5890,Z1380,Z1380⟩,⟨(R u45 Z2334 45),Z6664,(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨Z3493,Z7688,Z3493,Z3493⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),Z5213,(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R u93 Z1527 93),Z6114,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u49 Z2527 49),Z6858,(R u49 Z2527 49),(R u49 Z2527 49)⟩,Z3722⟩,⟨⟨Z971,(R (R (R Z5376 u20 20) u100 100) u107 107),Z971,Z971⟩,⟨Z1789,(R (R Z6294 u16 16) u80 80),Z1789,Z1789⟩,⟨(R Z2783 u120 120),Z7226,(R Z2783 u120 120),(R Z2783 u120 120)⟩,Z4142⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4434,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R (R (R Z1224 u8 8) u20 20) u56 56),(R (R Z5634 u56 56) u120 120),(R (R (R Z1224 u8 8) u20 20) u56 56),(R (R (R Z1224 u8 8) u20 20) u56 56)⟩,⟨(R u108 Z2164 108),Z6498,(R u108 Z2164 108),(R u108 Z2164 108)⟩,⟨Z3261,(R (R Z7447 u16 16) u80 80),Z3261,Z3261⟩⟩,⟨⟨(R (R u72 Z405 72) u80 80),(R (R Z4695 u56 56) u120 120),(R (R u72 Z405 72) u80 80),(R (R u72 Z405 72) u80 80)⟩,⟨Z1413,Z5988,Z1413,Z1413⟩,⟨(R u45 Z2386 45),Z6720,(R u45 Z2386 45),(R u45 Z2386 45)⟩,⟨Z3542,Z7738,Z3542,Z3542⟩⟩,⟨⟨(R Z720 u80 80),Z5257,(R Z720 u80 80),(R Z720 u80 80)⟩,⟨(R u29 Z1568 29),Z6154,(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨Z2575,(R (R Z6942 u16 16) u80 80),Z2575,Z2575⟩,Z3767⟩,⟨⟨Z1024,(R Z5430 u87 87),Z1024,Z1024⟩,⟨(R Z1840 u44 44),(R (R Z6320 u16 16) u80 80),(R Z1840 u44 44),(R Z1840 u44 44)⟩,⟨(R u49 Z2895 49),Z7284,(R u49 Z2895 49),(R u49 Z2895 49)⟩,Z4206⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z4262 u20 20),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u93 Z1077 93),(R (R Z5505 u56 56) u120 120),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1960,Z6368,Z1960,Z1960⟩,⟨Z3019,Z7364,Z3019,Z3019⟩⟩,⟨⟨(R u65 Z221 65),Z4494,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1316,(R Z5719 u107 107),Z1316,Z1316⟩,⟨(R u108 (R (R (R Z2290 u76 76) u100 100) u107 107) 108),Z6562,(R u108 (R (R (R Z2290 u76 76) u100 100) u107 107) 108),(R u108 (R (R (R Z2290 u76 76) u100 100) u107 107) 108)⟩,⟨Z3335,(R (R Z7478 u16 16) u80 80),Z3335,Z3335⟩⟩,⟨⟨(R Z506 u76 76),(R Z5104 u87 87),(R Z506 u76 76),(R Z506 u76 76)⟩,⟨(R (R u29 Z1483 29) u61 61),Z6038,(R (R u29 Z1483 29) u61 61),(R (R u29 Z1483 29) u61 61)⟩,⟨(R u108 Z2473 108),(R (R Z6787 u16 16) u80 80),(R u108 Z2473 108),(R u108 Z2473 108)⟩,Z3618⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R (R (R Z5323 u20 20) u56 56) u120 120),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R Z1657 u80 80),Z6214,(R Z1657 u80 80),(R Z1657 u80 80)⟩,⟨(R u113 Z2617 113),(R (R Z7076 u16 16) u80 80),(R u113 Z2617 113),(R u113 Z2617 113)⟩,Z3854⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4316 u87 87),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1125,(R Z5541 u87 87),Z1125,Z1125⟩,⟨(R u39 Z1989 39),Z6420,(R u39 Z1989 39),(R u39 Z1989 39)⟩,⟨(R u124 (R u108 Z3086 108) 124),(R (R Z7409 u16 16) u80 80),(R u124 (R u108 Z3086 108) 124),(R u124 (R u108 Z3086 108) 124)⟩⟩,⟨⟨(R u72 Z286 72),(R (R Z4567 u100 100) u107 107),(R u72 Z286 72),(R u72 Z286 72)⟩,⟨Z1354,Z5801,Z1354,Z1354⟩,⟨(R u109 Z2321 109),Z6606,(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3455,Z7567,Z3455,Z3455⟩⟩,⟨⟨(R (R Z561 u76 76) u107 107),(R Z5172 u107 107),(R (R Z561 u76 76) u107 107),(R (R Z561 u76 76) u107 107)⟩,⟨(R u93 Z1499 93),Z6084,(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u113 Z2515 113),Z6840,(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3677⟩,⟨⟨Z930,(R (R Z5353 u20 20) u100 100),Z930,Z930⟩,⟨Z1755,Z6260,Z1755,Z1755⟩,⟨(R u113 Z2720 113),(R (R Z7191 u16 16) u80 80),(R u113 Z2720 113),(R u113 Z2720 113)⟩,Z3884⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4374 u87 87),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1154,Z5597,Z1154,Z1154⟩,⟨(R u45 Z2084 45),Z6462,(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨(R u62 (R Z3181 u61 61) 62),(R (R Z7431 u16 16) u80 80),(R u62 (R Z3181 u61 61) 62),(R u62 (R Z3181 u61 61) 62)⟩⟩,⟨⟨(R u72 Z385 72),(R (R Z4659 u56 56) u120 120),(R u72 Z385 72),(R u72 Z385 72)⟩,⟨Z1391,Z5960,Z1391,Z1391⟩,⟨(R u45 Z2338 45),Z6673,(R u45 Z2338 45),(R u45 Z2338 45)⟩,⟨Z3500,Z7696,Z3500,Z3500⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),(R Z5224 u87 87),(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u93 Z1532 93),Z6124,(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u49 Z2531 49),(R (R Z6886 u16 16) u80 80),(R u49 Z2531 49),(R u49 Z2531 49)⟩,Z3738⟩,⟨⟨(R Z984 u87 87),(R (R (R Z5386 u20 20) u56 56) u120 120),(R Z984 u87 87),(R Z984 u87 87)⟩,⟨(R (R Z1815 u100 100) u107 107),(R (R Z6301 u16 16) u80 80),(R (R Z1815 u100 100) u107 107),(R (R Z1815 u100 100) u107 107)⟩,⟨Z2787,Z7247,Z2787,Z2787⟩,Z4162⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4450,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u72 Z1239 72),(R (R Z5649 u56 56) u120 120),(R u72 Z1239 72),(R u72 Z1239 72)⟩,⟨(R u108 Z2175 108),Z6516,(R u108 Z2175 108),(R u108 Z2175 108)⟩,⟨(R u62 Z3268 62),(R (R Z7452 u16 16) u80 80),(R u62 Z3268 62),(R u62 Z3268 62)⟩⟩,⟨⟨(R u65 Z446 65),(R (R Z4720 u56 56) u120 120),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u12 Z1425 12),Z5996,(R u12 Z1425 12),(R u12 Z1425 12)⟩,⟨(R u45 (R u39 Z2396 39) 45),Z6756,(R u45 (R u39 Z2396 39) 45),(R u45 (R u39 Z2396 39) 45)⟩,⟨Z3553,Z7745,Z3553,Z3553⟩⟩,⟨⟨Z741,(R Z5268 u100 100),Z741,Z741⟩,⟨(R u93 Z1583 93),Z6172,(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨(R u49 Z2579 49),Z6954,(R u49 Z2579 49),(R u49 Z2579 49)⟩,Z3793⟩,⟨⟨Z1028,Z5438,Z1028,Z1028⟩,⟨(R u109 Z1905 109),(R (R Z6332 u16 16) u80 80),(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨(R u113 Z2934 113),(R (R Z7298 u16 16) u80 80),(R u113 Z2934 113),(R u113 Z2934 113)⟩,(R Z4216 u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z4274 u20 20) u100 100),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1105,(R (R (R Z5517 u56 56) u87 87) u120 120),Z1105,Z1105⟩,⟨Z1967,Z6386,Z1967,Z1967⟩,⟨(R u124 Z3029 124),Z7372,(R u124 Z3029 124),(R u124 Z3029 124)⟩⟩,⟨⟨Z244,Z4510,Z244,Z244⟩,⟨Z1322,(R (R Z5734 u56 56) u120 120),Z1322,Z1322⟩,⟨(R u45 Z2302 45),Z6572,(R u45 Z2302 45),(R u45 Z2302 45)⟩,⟨Z3351,(R (R Z7482 u16 16) u80 80),Z3351,Z3351⟩⟩,⟨⟨Z510,(R Z5121 u107 107),Z510,Z510⟩,⟨(R u93 Z1487 93),Z6046,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u49 Z2495 49),(R (R Z6792 u16 16) u80 80),(R u49 Z2495 49),(R u49 Z2495 49)⟩,Z3633⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R (R (R Z5330 u20 20) u87 87) u100 100),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z6228,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R (R Z2651 u20 20) u56 56),(R (R Z7081 u16 16) u80 80),(R (R Z2651 u20 20) u56 56),(R (R Z2651 u20 20) u56 56)⟩,Z3866⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4328,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1135,(R Z5554 u87 87),Z1135,Z1135⟩,⟨(R u39 Z1998 39),Z6432,(R u39 Z1998 39),(R u39 Z1998 39)⟩,⟨(R u124 Z3091 124),(R (R Z7414 u16 16) u80 80),(R u124 Z3091 124),(R u124 Z3091 124)⟩⟩,⟨⟨Z290,(R Z4588 u100 100),Z290,Z290⟩,⟨Z1358,(R (R (R Z5839 u56 56) u107 107) u120 120),Z1358,Z1358⟩,⟨(R u109 Z2325 109),Z6614,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3462,Z7638,Z3462,Z3462⟩⟩,⟨⟨(R u12 Z567 12),(R (R Z5183 u56 56) u120 120),(R u12 Z567 12),(R u12 Z567 12)⟩,⟨(R u29 Z1503 29),Z6092,(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u113 Z2519 113),Z6847,(R u113 Z2519 113),(R u113 Z2519 113)⟩,Z3684⟩,⟨⟨Z936,(R Z5358 u20 20),Z936,Z936⟩,⟨(R Z1761 u100 100),Z6272,(R Z1761 u100 100),(R Z1761 u100 100)⟩,⟨(R u62 Z2743 62),(R (R Z7196 u16 16) u80 80),(R u62 Z2743 62),(R u62 Z2743 62)⟩,Z3954⟩⟩,⟨⟨⟨Z88,(R (R Z4384 u87 87) u100 100),Z88,Z88⟩,⟨Z1165,(R (R Z5604 u56 56) u120 120),Z1165,Z1165⟩,⟨(R Z2133 u107 107),Z6474,(R Z2133 u107 107),(R Z2133 u107 107)⟩,⟨Z3216,(R (R Z7435 u16 16) u80 80),Z3216,Z3216⟩⟩,⟨⟨(R u72 Z392 72),Z4672,(R u72 Z392 72),(R u72 Z392 72)⟩,⟨Z1403,(R (R Z5970 u16 16) u80 80),Z1403,Z1403⟩,⟨(R u109 Z2359 109),Z6680,(R u109 Z2359 109),(R u109 Z2359 109)⟩,⟨Z3506,Z7706,Z3506,Z3506⟩⟩,⟨⟨(R Z693 u16 16),Z5236,(R Z693 u16 16),(R Z693 u16 16)⟩,⟨(R u29 Z1554 29),Z6134,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u113 Z2551 113),(R (R Z6932 u16 16) u80 80),(R u113 Z2551 113),(R u113 Z2551 113)⟩,Z3758⟩,⟨⟨Z1016,(R (R Z5407 u20 20) u107 107),Z1016,Z1016⟩,⟨Z1822,(R (R Z6308 u16 16) u80 80),Z1822,Z1822⟩,⟨(R u39 Z2807 39),Z7257,(R u39 Z2807 39),(R u39 Z2807 39)⟩,(R (R Z4176 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R Z4455 u56 56) u120 120),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1254,Z5662,Z1254,Z1254⟩,⟨Z2180,Z6534,Z2180,Z2180⟩,⟨(R u124 Z3297 124),(R (R Z7457 u16 16) u80 80),(R u124 Z3297 124),(R u124 Z3297 124)⟩⟩,⟨⟨(R u12 Z460 12),(R (R Z5069 u56 56) u120 120),(R u12 Z460 12),(R u12 Z460 12)⟩,⟨Z1444,Z6010,Z1444,Z1444⟩,⟨(R u109 Z2412 109),Z6766,(R u109 Z2412 109),(R u109 Z2412 109)⟩,⟨Z3574,Z7773,Z3574,Z3574⟩⟩,⟨⟨(R Z748 u16 16),(R (R Z5281 u56 56) u120 120),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨Z1606,Z6178,Z1606,Z1606⟩,⟨(R u49 Z2589 49),Z7004,(R u49 Z2589 49),(R u49 Z2589 49)⟩,Z3800⟩,⟨⟨Z1032,Z5453,Z1032,Z1032⟩,⟨Z1931,(R (R Z6341 u16 16) u80 80),Z1931,Z1931⟩,⟨(R u62 Z2953 62),(R (R Z7305 u16 16) u80 80),(R u62 Z2953 62),(R u62 Z2953 62)⟩,(R Z4231 u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z4286 u20 20),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1114,(R (R Z5526 u87 87) u107 107),Z1114,Z1114⟩,⟨Z1972,Z6402,Z1972,Z1972⟩,⟨Z3043,Z7391,Z3043,Z3043⟩⟩,⟨⟨Z267,(R Z4532 u107 107),Z267,Z267⟩,⟨Z1330,(R (R Z5749 u56 56) u120 120),Z1330,Z1330⟩,⟨(R (R u45 Z2312 45) u61 61),Z6584,(R (R u45 Z2312 45) u61 61),(R (R u45 Z2312 45) u61 61)⟩,⟨Z3373,(R (R Z7487 u16 16) u80 80),Z3373,Z3373⟩⟩,⟨⟨(R u12 Z519 12),(R (R Z5134 u56 56) u120 120),(R u12 Z519 12),(R u12 Z519 12)⟩,⟨(R u93 Z1491 93),Z6056,(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u113 Z2507 113),Z6828,(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z3642⟩,⟨⟨(R Z906 u20 20),(R (R (R (R Z5336 u20 20) u56 56) u87 87) u120 120),(R Z906 u20 20),(R Z906 u20 20)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z6242,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u124 Z2663 124),(R (R Z7173 u16 16) u80 80),(R u124 Z2663 124),(R u124 Z2663 124)⟩,Z3875⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4342,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1142,(R (R (R (R Z5573 u56 56) u87 87) u107 107) u120 120),Z1142,Z1142⟩,⟨(R u39 Z2002 39),Z6444,(R u39 Z2002 39),(R u39 Z2002 39)⟩,⟨(R u124 (R u108 Z3097 108) 124),(R (R Z7422 u16 16) u80 80),(R u124 (R u108 Z3097 108) 124),(R u124 (R u108 Z3097 108) 124)⟩⟩,⟨⟨Z300,Z4602,Z300,Z300⟩,⟨Z1368,(R (R (R Z5853 u56 56) u107 107) u120 120),Z1368,Z1368⟩,⟨(R u45 Z2330 45),Z6654,(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨Z3467,Z7651,Z3467,Z3467⟩⟩,⟨⟨(R (R (R u12 Z587 12) u16 16) u44 44),(R Z5197 u20 20),(R (R (R u12 Z587 12) u16 16) u44 44),(R (R (R u12 Z587 12) u16 16) u44 44)⟩,⟨(R u62 (R u29 Z1507 29) 62),Z6106,(R u62 (R u29 Z1507 29) 62),(R u62 (R u29 Z1507 29) 62)⟩,⟨(R u49 Z2523 49),Z6852,(R u49 Z2523 49),(R u49 Z2523 49)⟩,Z3716⟩,⟨⟨(R Z959 u20 20),(R Z5366 u20 20),(R Z959 u20 20),(R Z959 u20 20)⟩,⟨(R u39 Z1770 39),Z6282,(R u39 Z1770 39),(R u39 Z1770 39)⟩,⟨(R Z2757 u56 56),(R (R Z7200 u16 16) u80 80),(R Z2757 u56 56),(R Z2757 u56 56)⟩,Z4130⟩⟩,⟨⟨⟨(R u1 Z92 1),(R (R (R Z4407 u56 56) u87 87) u120 120),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1172,(R Z5619 u107 107),Z1172,Z1172⟩,⟨Z2156,Z6488,Z2156,Z2156⟩,⟨(R Z3237 u61 61),(R (R Z7442 u16 16) u80 80),(R Z3237 u61 61),(R Z3237 u61 61)⟩⟩,⟨⟨(R (R u72 Z401 72) u80 80),(R Z4691 u107 107),(R (R u72 Z401 72) u80 80),(R (R u72 Z401 72) u80 80)⟩,⟨Z1409,Z5980,Z1409,Z1409⟩,⟨Z2382,Z6696,Z2382,Z2382⟩,⟨Z3533,Z7733,Z3533,Z3533⟩⟩,⟨⟨Z714,(R Z5248 u100 100),Z714,Z714⟩,⟨(R u29 Z1564 29),Z6146,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u113 Z2555 113),(R (R Z6937 u16 16) u80 80),(R u113 Z2555 113),(R u113 Z2555 113)⟩,Z3762⟩,⟨⟨Z1020,(R Z5418 u87 87),Z1020,Z1020⟩,⟨Z1830,(R (R Z6313 u16 16) u80 80),Z1830,Z1830⟩,⟨(R (R (R Z2837 u87 87) u103 103) u120 120),Z7264,(R (R (R Z2837 u87 87) u103 103) u120 120),(R (R (R Z2837 u87 87) u103 103) u120 120)⟩,Z4196⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4472,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u93 Z1281 93),(R (R Z5676 u56 56) u120 120),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z2204,Z6546,Z2204,Z2204⟩,⟨Z3317,(R (R Z7462 u16 16) u80 80),Z3317,Z3317⟩⟩,⟨⟨Z478,(R (R Z5078 u20 20) u100 100),Z478,Z478⟩,⟨(R u124 Z1452 124),Z6018,(R u124 Z1452 124),(R u124 Z1452 124)⟩,⟨(R (R Z2457 u16 16) u44 44),Z6773,(R (R Z2457 u16 16) u44 44),(R (R Z2457 u16 16) u44 44)⟩,⟨Z3591,Z7787,Z3591,Z3591⟩⟩,⟨⟨(R Z771 u80 80),(R Z5302 u107 107),(R Z771 u80 80),(R Z771 u80 80)⟩,⟨(R Z1629 u16 16),Z6192,(R Z1629 u16 16),(R Z1629 u16 16)⟩,⟨(R u113 Z2603 113),(R (R Z7038 u16 16) u80 80),(R u113 Z2603 113),(R u113 Z2603 113)⟩,Z3823⟩,⟨⟨Z1036,(R Z5464 u100 100),Z1036,Z1036⟩,⟨Z1940,(R (R Z6348 u16 16) u80 80),Z1940,Z1940⟩,⟨(R u124 Z2976 124),Z7342,(R u124 Z2976 124),(R u124 Z2976 124)⟩,(R (R Z4240 u56 56) u120 120)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),(R Z4256 u20 20),(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z1041,(R (R Z5490 u56 56) u120 120),Z1041,Z1041⟩,⟨Z1954,Z6360,Z1954,Z1954⟩,⟨Z3011,Z7356,Z3011,Z3011⟩⟩,⟨⟨(R u72 Z179 72),(R Z4490 u107 107),(R u72 Z179 72),(R u72 Z179 72)⟩,⟨Z1304,(R (R Z5698 u56 56) u120 120),Z1304,Z1304⟩,⟨(R Z2214 u44 44),Z6556,(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨Z3328,(R (R Z7474 u16 16) u80 80),Z3328,Z3328⟩⟩,⟨⟨Z503,Z5093,Z503,Z503⟩,⟨(R u29 Z1473 29),Z6030,(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u108 Z2466 108),(R (R Z6783 u16 16) u80 80),(R u108 Z2466 108),(R u108 Z2466 108)⟩,Z3614⟩,⟨⟨Z830,(R Z5318 u20 20),Z830,Z830⟩,⟨Z1654,Z6202,Z1654,Z1654⟩,⟨(R u113 Z2614 113),(R (R Z7072 u16 16) u80 80),(R u113 Z2614 113),(R u113 Z2614 113)⟩,Z3847⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R (R Z4300 u20 20) u56 56) u120 120),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1121,(R (R Z5536 u87 87) u107 107),Z1121,Z1121⟩,⟨(R u39 Z1983 39),Z6414,(R u39 Z1983 39),(R u39 Z1983 39)⟩,⟨(R u124 Z3083 124),(R (R Z7403 u16 16) u80 80),(R u124 Z3083 124),(R u124 Z3083 124)⟩⟩,⟨⟨Z282,Z4551,Z282,Z282⟩,⟨Z1348,(R (R (R Z5785 u56 56) u100 100) u120 120),Z1348,Z1348⟩,⟨(R u109 Z2318 109),Z6594,(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨Z3451,Z7525,Z3451,Z3451⟩⟩,⟨⟨Z555,Z5147,Z555,Z555⟩,⟨(R u93 Z1496 93),Z6078,(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u113 Z2512 113),Z6834,(R u113 Z2512 113),(R u113 Z2512 113)⟩,Z3672⟩,⟨⟨Z923,(R Z5347 u20 20),Z923,Z923⟩,⟨Z1735,Z6254,Z1735,Z1735⟩,⟨(R u113 Z2713 113),(R (R Z7188 u16 16) u80 80),(R u113 Z2713 113),(R u113 Z2713 113)⟩,Z3880⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z4356 u56 56) u120 120),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1147,Z5589,Z1147,Z1147⟩,⟨(R u72 Z2071 72),Z6456,(R u72 Z2071 72),(R u72 Z2071 72)⟩,⟨(R u109 (R u93 Z3151 93) 109),(R (R Z7428 u16 16) u80 80),(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨(R u72 Z380 72),Z4618,(R u72 Z380 72),(R u72 Z380 72)⟩,⟨Z1381,Z5902,Z1381,Z1381⟩,⟨(R u62 (R u45 Z2335 45) 62),Z6666,(R u62 (R u45 Z2335 45) 62),(R u62 (R u45 Z2335 45) 62)⟩,⟨Z3495,Z7689,Z3495,Z3495⟩⟩,⟨⟨(R u45 (R u29 Z637 29) 45),(R Z5216 u107 107),(R u45 (R u29 Z637 29) 45),(R u45 (R u29 Z637 29) 45)⟩,⟨(R u93 Z1528 93),Z6118,(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u49 Z2528 49),Z6860,(R u49 Z2528 49),(R u49 Z2528 49)⟩,Z3733⟩,⟨⟨Z972,(R (R (R (R Z5378 u20 20) u56 56) u100 100) u120 120),Z972,Z972⟩,⟨(R (R (R Z1812 u100 100) u103 103) u107 107),(R (R Z6296 u16 16) u80 80),(R (R (R Z1812 u100 100) u103 103) u107 107),(R (R (R Z1812 u100 100) u103 103) u107 107)⟩,⟨(R (R Z2784 u120 120) u126 126),Z7233,(R (R Z2784 u120 120) u126 126),(R (R Z2784 u120 120) u126 126)⟩,Z4148⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4442,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R (R (R Z1226 u8 8) u20 20) u56 56),(R (R (R Z5639 u56 56) u107 107) u120 120),(R (R (R Z1226 u8 8) u20 20) u56 56),(R (R (R Z1226 u8 8) u20 20) u56 56)⟩,⟨(R u108 Z2165 108),Z6500,(R u108 Z2165 108),(R u108 Z2165 108)⟩,⟨Z3263,(R (R Z7448 u16 16) u80 80),Z3263,Z3263⟩⟩,⟨⟨(R u1 Z408 1),(R (R Z4696 u56 56) u120 120),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1414,Z5990,Z1414,Z1414⟩,⟨(R u45 (R u39 Z2393 39) 45),(R (R Z6749 u16 16) u80 80),(R u45 (R u39 Z2393 39) 45),(R u45 (R u39 Z2393 39) 45)⟩,⟨Z3545,Z7740,Z3545,Z3545⟩⟩,⟨⟨(R Z721 u80 80),Z5259,(R Z721 u80 80),(R Z721 u80 80)⟩,⟨(R u29 Z1569 29),Z6156,(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨(R u49 Z2576 49),(R (R Z6944 u16 16) u80 80),(R u49 Z2576 49),(R u49 Z2576 49)⟩,Z3771⟩,⟨⟨Z1025,Z5432,Z1025,Z1025⟩,⟨Z1871,(R (R Z6326 u16 16) u80 80),Z1871,Z1871⟩,⟨(R u49 Z2902 49),Z7286,(R u49 Z2902 49),(R u49 Z2902 49)⟩,Z4207⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4264 u20 20),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R Z1091 u87 87),(R Z5510 u87 87),(R Z1091 u87 87),(R Z1091 u87 87)⟩,⟨Z1962,Z6378,Z1962,Z1962⟩,⟨(R Z3020 u60 60),Z7365,(R Z3020 u60 60),(R Z3020 u60 60)⟩⟩,⟨⟨(R u65 Z227 65),(R (R Z4498 u56 56) u120 120),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1317,Z5720,Z1317,Z1317⟩,⟨(R u45 Z2297 45),Z6564,(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨Z3337,(R (R Z7479 u16 16) u80 80),Z3337,Z3337⟩⟩,⟨⟨(R Z507 u76 76),(R (R (R Z5111 u56 56) u87 87) u120 120),(R Z507 u76 76),(R Z507 u76 76)⟩,⟨(R u93 Z1484 93),Z6040,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u108 Z2478 108),(R (R Z6788 u16 16) u80 80),(R u108 Z2478 108),(R u108 Z2478 108)⟩,Z3619⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R Z5326 u20 20),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R Z1658 u80 80),Z6216,(R Z1658 u80 80),(R Z1658 u80 80)⟩,⟨Z2626,(R (R Z7077 u16 16) u80 80),Z2626,Z2626⟩,Z3855⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4318,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1132,(R (R Z5542 u87 87) u100 100),Z1132,Z1132⟩,⟨(R u39 Z1990 39),Z6426,(R u39 Z1990 39),(R u39 Z1990 39)⟩,⟨(R u124 (R u108 Z3088 108) 124),(R (R Z7410 u16 16) u80 80),(R u124 (R u108 Z3088 108) 124),(R u124 (R u108 Z3088 108) 124)⟩⟩,⟨⟨(R u72 Z287 72),(R (R Z4568 u100 100) u107 107),(R u72 Z287 72),(R u72 Z287 72)⟩,⟨Z1355,(R (R (R Z5803 u56 56) u107 107) u120 120),Z1355,Z1355⟩,⟨(R u109 Z2322 109),Z6608,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3456,Z7577,Z3456,Z3456⟩⟩,⟨⟨(R (R Z562 u76 76) u107 107),(R (R Z5174 u56 56) u120 120),(R (R Z562 u76 76) u107 107),(R (R Z562 u76 76) u107 107)⟩,⟨Z1500,Z6086,Z1500,Z1500⟩,⟨(R u113 Z2516 113),Z6842,(R u113 Z2516 113),(R u113 Z2516 113)⟩,Z3679⟩,⟨⟨Z932,(R Z5354 u20 20),Z932,Z932⟩,⟨Z1757,Z6262,Z1757,Z1757⟩,⟨Z2731,(R (R Z7192 u16 16) u80 80),Z2731,Z2731⟩,Z3885⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4378 u87 87),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1155,Z5601,Z1155,Z1155⟩,⟨(R u45 Z2095 45),Z6464,(R u45 Z2095 45),(R u45 Z2095 45)⟩,⟨(R u62 (R Z3182 u61 61) 62),(R (R Z7432 u16 16) u80 80),(R u62 (R Z3182 u61 61) 62),(R u62 (R Z3182 u61 61) 62)⟩⟩,⟨⟨(R u72 Z386 72),(R (R Z4660 u56 56) u120 120),(R u72 Z386 72),(R u72 Z386 72)⟩,⟨Z1394,Z5962,Z1394,Z1394⟩,⟨(R u62 (R u45 Z2339 45) 62),Z6674,(R u62 (R u45 Z2339 45) 62),(R u62 (R u45 Z2339 45) 62)⟩,⟨Z3501,Z7699,Z3501,Z3501⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),(R (R Z5229 u87 87) u107 107),(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u93 Z1534 93),Z6128,(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u49 Z2532 49),Z6896,(R u49 Z2532 49),(R u49 Z2532 49)⟩,Z3739⟩,⟨⟨(R Z985 u87 87),(R (R (R Z5399 u20 20) u56 56) u120 120),(R Z985 u87 87),(R Z985 u87 87)⟩,⟨(R (R Z1817 u103 103) u107 107),(R (R Z6302 u16 16) u80 80),(R (R Z1817 u103 103) u107 107),(R (R Z1817 u103 103) u107 107)⟩,⟨(R u39 Z2801 39),Z7248,(R u39 Z2801 39),(R u39 Z2801 39)⟩,(R Z4167 u107 107)⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4452,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u72 Z1241 72),Z5654,(R u72 Z1241 72),(R u72 Z1241 72)⟩,⟨(R u108 Z2176 108),Z6520,(R u108 Z2176 108),(R u108 Z2176 108)⟩,⟨Z3274,(R (R Z7453 u16 16) u80 80),Z3274,Z3274⟩⟩,⟨⟨(R u65 Z447 65),(R Z5057 u20 20),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1440,Z5998,Z1440,Z1440⟩,⟨(R u45 (R u39 Z2397 39) 45),Z6758,(R u45 (R u39 Z2397 39) 45),(R u45 (R u39 Z2397 39) 45)⟩,⟨Z3563,Z7747,Z3563,Z3563⟩⟩,⟨⟨(R Z745 u16 16),(R (R Z5271 u100 100) u107 107),(R Z745 u16 16),(R Z745 u16 16)⟩,⟨(R u93 Z1591 93),(R (R Z6173 u16 16) u80 80),(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u49 Z2586 49),Z6983,(R u49 Z2586 49),(R u49 Z2586 49)⟩,Z3794⟩,⟨⟨Z1029,(R (R Z5439 u56 56) u120 120),Z1029,Z1029⟩,⟨(R u109 Z1906 109),(R (R Z6334 u16 16) u80 80),(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨(R u113 Z2939 113),(R (R Z7299 u16 16) u80 80),(R u113 Z2939 113),(R u113 Z2939 113)⟩,Z4219⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R Z4275 u20 20) u100 100),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1107,(R Z5521 u87 87),Z1107,Z1107⟩,⟨Z1968,Z6390,Z1968,Z1968⟩,⟨(R u124 Z3032 124),Z7373,(R u124 Z3032 124),(R u124 Z3032 124)⟩⟩,⟨⟨Z247,(R Z4516 u100 100),Z247,Z247⟩,⟨Z1323,(R (R (R Z5739 u56 56) u107 107) u120 120),Z1323,Z1323⟩,⟨(R u45 Z2303 45),Z6578,(R u45 Z2303 45),(R u45 Z2303 45)⟩,⟨Z3352,(R (R Z7484 u16 16) u80 80),Z3352,Z3352⟩⟩,⟨⟨(R Z511 u76 76),(R (R Z5123 u56 56) u120 120),(R Z511 u76 76),(R Z511 u76 76)⟩,⟨(R u93 Z1488 93),Z6048,(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u49 Z2499 49),Z6797,(R u49 Z2499 49),(R u49 Z2499 49)⟩,Z3635⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R (R Z5331 u20 20) u87 87),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R Z6234 u16 16) u80 80),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R (R Z2652 u20 20) u60 60),Z7091,(R (R Z2652 u20 20) u60 60),(R (R Z2652 u20 20) u60 60)⟩,Z3868⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4332 u100 100),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1136,(R (R (R Z5555 u56 56) u87 87) u120 120),Z1136,Z1136⟩,⟨(R u39 Z1999 39),Z6434,(R u39 Z1999 39),(R u39 Z1999 39)⟩,⟨(R u124 (R u108 Z3092 108) 124),(R (R Z7418 u16 16) u80 80),(R u124 (R u108 Z3092 108) 124),(R u124 (R u108 Z3092 108) 124)⟩⟩,⟨⟨Z291,Z4594,Z291,Z291⟩,⟨Z1359,(R Z5842 u107 107),Z1359,Z1359⟩,⟨(R u109 Z2326 109),Z6616,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3463,Z7640,Z3463,Z3463⟩⟩,⟨⟨(R u12 Z568 12),(R (R Z5189 u56 56) u120 120),(R u12 Z568 12),(R u12 Z568 12)⟩,⟨(R u62 (R u29 Z1504 29) 62),Z6094,(R u62 (R u29 Z1504 29) 62),(R u62 (R u29 Z1504 29) 62)⟩,⟨(R u113 Z2520 113),Z6848,(R u113 Z2520 113),(R u113 Z2520 113)⟩,Z3707⟩,⟨⟨Z954,(R (R (R Z5359 u20 20) u56 56) u120 120),Z954,Z954⟩,⟨(R Z1762 u100 100),Z6276,(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨(R u62 Z2751 62),(R (R Z7197 u16 16) u80 80),(R u62 Z2751 62),(R u62 Z2751 62)⟩,Z4123⟩⟩,⟨⟨⟨(R u1 Z89 1),(R Z4388 u87 87),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1167,Z5607,Z1167,Z1167⟩,⟨Z2136,Z6476,Z2136,Z2136⟩,⟨(R Z3233 u61 61),(R (R Z7436 u16 16) u80 80),(R Z3233 u61 61),(R Z3233 u61 61)⟩⟩,⟨⟨(R u72 Z395 72),(R (R (R Z4679 u56 56) u107 107) u120 120),(R u72 Z395 72),(R u72 Z395 72)⟩,⟨Z1406,(R (R Z5972 u16 16) u80 80),Z1406,Z1406⟩,⟨(R u109 Z2360 109),Z6685,(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨Z3527,Z7707,Z3527,Z3527⟩⟩,⟨⟨(R Z694 u16 16),Z5238,(R Z694 u16 16),(R Z694 u16 16)⟩,⟨(R u29 Z1555 29),Z6136,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u113 Z2552 113),(R (R Z6934 u16 16) u80 80),(R u113 Z2552 113),(R u113 Z2552 113)⟩,Z3759⟩,⟨⟨Z1017,(R (R (R Z5408 u20 20) u56 56) u120 120),Z1017,Z1017⟩,⟨Z1824,(R (R Z6309 u16 16) u80 80),Z1824,Z1824⟩,⟨(R (R Z2834 u103 103) u120 120),Z7259,(R (R Z2834 u103 103) u120 120),(R (R Z2834 u103 103) u120 120)⟩,Z4187⟩⟩,⟨⟨⟨(R u65 Z127 65),(R (R Z4456 u56 56) u120 120),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u29 Z1255 29),(R (R Z5666 u100 100) u107 107),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z2182,Z6536,Z2182,Z2182⟩,⟨Z3300,(R (R Z7458 u16 16) u80 80),Z3300,Z3300⟩⟩,⟨⟨(R u12 Z471 12),(R Z5075 u20 20),(R u12 Z471 12),(R u12 Z471 12)⟩,⟨(R u124 Z1446 124),Z6012,(R u124 Z1446 124),(R u124 Z1446 124)⟩,⟨(R u109 Z2424 109),Z6769,(R u109 Z2424 109),(R u109 Z2424 109)⟩,⟨Z3575,Z7775,Z3575,Z3575⟩⟩,⟨⟨Z750,(R (R Z5294 u56 56) u120 120),Z750,Z750⟩,⟨Z1624,Z6180,Z1624,Z1624⟩,⟨(R u49 Z2590 49),Z7005,(R u49 Z2590 49),(R u49 Z2590 49)⟩,Z3811⟩,⟨⟨Z1033,(R Z5458 u107 107),Z1033,Z1033⟩,⟨Z1934,(R (R Z6342 u16 16) u80 80),Z1934,Z1934⟩,⟨(R u62 Z2964 62),(R (R Z7306 u16 16) u80 80),(R u62 Z2964 62),(R u62 Z2964 62)⟩,Z4235⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z4288 u20 20),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1117,(R Z5527 u87 87),Z1117,Z1117⟩,⟨Z1973,Z6404,Z1973,Z1973⟩,⟨(R Z3051 u107 107),(R (R Z7399 u16 16) u80 80),(R Z3051 u107 107),(R Z3051 u107 107)⟩⟩,⟨⟨(R Z270 u8 8),Z4534,(R Z270 u8 8),(R Z270 u8 8)⟩,⟨Z1335,(R (R (R Z5757 u56 56) u100 100) u120 120),Z1335,Z1335⟩,⟨(R u109 Z2313 109),Z6586,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z3375,(R (R Z7488 u16 16) u80 80),Z3375,Z3375⟩⟩,⟨⟨(R u12 Z522 12),Z5137,(R u12 Z522 12),(R u12 Z522 12)⟩,⟨(R u93 Z1492 93),Z6058,(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u113 Z2508 113),Z6829,(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z3649⟩,⟨⟨(R Z907 u20 20),(R (R Z5339 u20 20) u87 87),(R Z907 u20 20),(R Z907 u20 20)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z6244,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u124 Z2669 124),Z7178,(R u124 Z2669 124),(R u124 Z2669 124)⟩,Z3876⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4350,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1143,(R (R (R Z5577 u56 56) u87 87) u120 120),Z1143,Z1143⟩,⟨Z2030,Z6445,Z2030,Z2030⟩,⟨(R u124 (R u108 Z3098 108) 124),(R (R Z7423 u16 16) u80 80),(R u124 (R u108 Z3098 108) 124),(R u124 (R u108 Z3098 108) 124)⟩⟩,⟨⟨(R u39 Z320 39),Z4604,(R u39 Z320 39),(R u39 Z320 39)⟩,⟨Z1369,(R (R (R Z5859 u56 56) u107 107) u120 120),Z1369,Z1369⟩,⟨(R u45 Z2331 45),Z6656,(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z3488,Z7654,Z3488,Z3488⟩⟩,⟨⟨(R (R (R u12 Z588 12) u16 16) u44 44),(R (R Z5198 u20 20) u100 100),(R (R (R u12 Z588 12) u16 16) u44 44),(R (R (R u12 Z588 12) u16 16) u44 44)⟩,⟨(R u29 Z1508 29),Z6108,(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u49 Z2524 49),Z6853,(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3718⟩,⟨⟨(R Z960 u20 20),(R (R Z5367 u20 20) u107 107),(R Z960 u20 20),(R Z960 u20 20)⟩,⟨(R u39 Z1782 39),Z6284,(R u39 Z1782 39),(R u39 Z1782 39)⟩,⟨Z2779,(R (R Z7201 u16 16) u80 80),Z2779,Z2779⟩,(R Z4136 u87 87)⟩⟩,⟨⟨⟨(R u1 Z100 1),(R (R (R Z4408 u56 56) u87 87) u120 120),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1174,Z5620,Z1174,Z1174⟩,⟨(R Z2157 u44 44),Z6489,(R Z2157 u44 44),(R Z2157 u44 44)⟩,⟨Z3258,(R (R Z7443 u16 16) u80 80),Z3258,Z3258⟩⟩,⟨⟨(R u72 Z402 72),(R Z4692 u107 107),(R u72 Z402 72),(R u72 Z402 72)⟩,⟨Z1410,Z5982,Z1410,Z1410⟩,⟨(R u45 Z2383 45),Z6700,(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨Z3534,Z7735,Z3534,Z3534⟩⟩,⟨⟨Z715,Z5249,Z715,Z715⟩,⟨(R u29 Z1565 29),Z6148,(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u113 Z2556 113),(R (R Z6938 u16 16) u80 80),(R u113 Z2556 113),(R u113 Z2556 113)⟩,Z3763⟩,⟨⟨Z1021,(R Z5422 u87 87),Z1021,Z1021⟩,⟨Z1831,(R (R Z6314 u16 16) u80 80),Z1831,Z1831⟩,⟨(R (R (R Z2838 u87 87) u103 103) u120 120),Z7266,(R (R (R Z2838 u87 87) u103 103) u120 120),(R (R (R Z2838 u87 87) u103 103) u120 120)⟩,(R Z4198 u87 87)⟩⟩,⟨⟨⟨Z139,(R Z4476 u100 100),Z139,Z139⟩,⟨(R u93 Z1286 93),(R (R Z5689 u56 56) u120 120),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z2209,Z6548,Z2209,Z2209⟩,⟨Z3318,(R (R Z7463 u16 16) u80 80),Z3318,Z3318⟩⟩,⟨⟨Z491,(R Z5081 u20 20),Z491,Z491⟩,⟨(R u124 Z1454 124),Z6020,(R u124 Z1454 124),(R u124 Z1454 124)⟩,⟨(R (R Z2458 u16 16) u44 44),Z6774,(R (R Z2458 u16 16) u44 44),(R (R Z2458 u16 16) u44 44)⟩,⟨Z3594,Z7807,Z3594,Z3594⟩⟩,⟨⟨(R Z772 u80 80),(R (R Z5303 u56 56) u120 120),(R Z772 u80 80),(R Z772 u80 80)⟩,⟨(R Z1630 u16 16),Z6194,(R Z1630 u16 16),(R Z1630 u16 16)⟩,⟨(R u113 Z2604 113),(R (R Z7053 u16 16) u80 80),(R u113 Z2604 113),(R u113 Z2604 113)⟩,Z3830⟩,⟨⟨Z1037,(R (R (R Z5469 u56 56) u100 100) u120 120),Z1037,Z1037⟩,⟨Z1943,Z6350,Z1943,Z1943⟩,⟨(R u124 Z2987 124),Z7344,(R u124 Z2987 124),(R u124 Z2987 124)⟩,Z4250⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z14 1),(R (R Z4258 u20 20) u87 87),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u29 Z1044 29),(R (R (R Z5495 u56 56) u107 107) u120 120),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1956,Z6362,Z1956,Z1956⟩,⟨Z3016,Z7357,Z3016,Z3016⟩⟩,⟨⟨(R (R Z191 u76 76) u100 100),(R Z4491 u107 107),(R (R Z191 u76 76) u100 100),(R (R Z191 u76 76) u100 100)⟩,⟨Z1307,(R (R Z5704 u56 56) u120 120),Z1307,Z1307⟩,⟨Z2215,Z6558,Z2215,Z2215⟩,⟨Z3331,(R (R Z7475 u16 16) u80 80),Z3331,Z3331⟩⟩,⟨⟨Z504,(R (R Z5098 u56 56) u120 120),Z504,Z504⟩,⟨(R u29 Z1475 29),Z6034,(R u29 Z1475 29),(R u29 Z1475 29)⟩,⟨(R u108 Z2467 108),(R (R Z6784 u16 16) u80 80),(R u108 Z2467 108),(R u108 Z2467 108)⟩,Z3615⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R Z5320 u20 20),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R Z1655 u80 80),Z6204,(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨(R u113 Z2615 113),(R (R Z7073 u16 16) u80 80),(R u113 Z2615 113),(R u113 Z2615 113)⟩,Z3849⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4310 u20 20),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1122,(R Z5537 u87 87),Z1122,Z1122⟩,⟨(R u39 Z1984 39),Z6416,(R u39 Z1984 39),(R u39 Z1984 39)⟩,⟨(R u124 (R u108 Z3084 108) 124),(R (R Z7406 u16 16) u80 80),(R u124 (R u108 Z3084 108) 124),(R u124 (R u108 Z3084 108) 124)⟩⟩,⟨⟨(R u72 Z284 72),(R Z4556 u100 100),(R u72 Z284 72),(R u72 Z284 72)⟩,⟨Z1350,(R Z5796 u107 107),Z1350,Z1350⟩,⟨(R u109 Z2319 109),Z6596,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3452,Z7533,Z3452,Z3452⟩⟩,⟨⟨(R Z559 u76 76),(R (R (R Z5153 u56 56) u100 100) u120 120),(R Z559 u76 76),(R Z559 u76 76)⟩,⟨(R u93 Z1497 93),Z6080,(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u113 Z2513 113),Z6838,(R u113 Z2513 113),(R u113 Z2513 113)⟩,Z3674⟩,⟨⟨Z926,(R (R (R Z5348 u20 20) u56 56) u120 120),Z926,Z926⟩,⟨Z1736,Z6256,Z1736,Z1736⟩,⟨(R u113 Z2714 113),(R (R Z7189 u16 16) u80 80),(R u113 Z2714 113),(R u113 Z2714 113)⟩,Z3881⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4366,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1149,(R Z5592 u107 107),Z1149,Z1149⟩,⟨(R (R (R Z2077 u100 100) u103 103) u120 120),Z6458,(R (R (R Z2077 u100 100) u103 103) u120 120),(R (R (R Z2077 u100 100) u103 103) u120 120)⟩,⟨(R u62 Z3169 62),(R (R Z7429 u16 16) u80 80),(R u62 Z3169 62),(R u62 Z3169 62)⟩⟩,⟨⟨(R u72 Z382 72),Z4619,(R u72 Z382 72),(R u72 Z382 72)⟩,⟨Z1383,Z5942,Z1383,Z1383⟩,⟨(R u45 Z2336 45),Z6668,(R u45 Z2336 45),(R u45 Z2336 45)⟩,⟨Z3496,Z7691,Z3496,Z3496⟩⟩,⟨⟨(R u45 (R u29 Z638 29) 45),(R (R Z5218 u56 56) u120 120),(R u45 (R u29 Z638 29) 45),(R u45 (R u29 Z638 29) 45)⟩,⟨(R u93 Z1529 93),Z6120,(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R u49 Z2529 49),Z6862,(R u49 Z2529 49),(R u49 Z2529 49)⟩,Z3735⟩,⟨⟨Z982,(R (R Z5381 u20 20) u100 100),Z982,Z982⟩,⟨(R (R (R Z1813 u100 100) u103 103) u107 107),(R (R Z6298 u16 16) u80 80),(R (R (R Z1813 u100 100) u103 103) u107 107),(R (R (R Z1813 u100 100) u103 103) u107 107)⟩,⟨(R Z2785 u126 126),Z7240,(R Z2785 u126 126),(R Z2785 u126 126)⟩,(R Z4151 u100 100)⟩⟩,⟨⟨⟨Z113,(R Z4445 u107 107),Z113,Z113⟩,⟨(R (R (R Z1227 u8 8) u20 20) u56 56),(R Z5642 u107 107),(R (R (R Z1227 u8 8) u20 20) u56 56),(R (R (R Z1227 u8 8) u20 20) u56 56)⟩,⟨(R u108 Z2166 108),Z6504,(R u108 Z2166 108),(R u108 Z2166 108)⟩,⟨Z3264,(R (R Z7449 u16 16) u80 80),Z3264,Z3264⟩⟩,⟨⟨(R u65 Z434 65),(R (R Z4718 u56 56) u120 120),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u12 Z1416 12),Z5992,(R u12 Z1416 12),(R u12 Z1416 12)⟩,⟨(R u45 Z2394 45),Z6754,(R u45 Z2394 45),(R u45 Z2394 45)⟩,⟨Z3546,Z7742,Z3546,Z3546⟩⟩,⟨⟨Z722,(R Z5262 u107 107),Z722,Z722⟩,⟨(R u93 Z1580 93),Z6158,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u49 Z2577 49),(R (R Z6945 u16 16) u80 80),(R u49 Z2577 49),(R u49 Z2577 49)⟩,Z3773⟩,⟨⟨Z1026,Z5434,Z1026,Z1026⟩,⟨(R u45 (R u39 Z1873 39) 45),(R (R Z6328 u16 16) u80 80),(R u45 (R u39 Z1873 39) 45),(R u45 (R u39 Z1873 39) 45)⟩,⟨(R u113 Z2927 113),(R (R Z7296 u16 16) u80 80),(R u113 Z2927 113),(R u113 Z2927 113)⟩,Z4211⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4266 u20 20),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1095,(R (R Z5511 u87 87) u100 100),Z1095,Z1095⟩,⟨Z1963,Z6382,Z1963,Z1963⟩,⟨(R Z3023 u60 60),Z7366,(R Z3023 u60 60),(R Z3023 u60 60)⟩⟩,⟨⟨(R u65 Z232 65),(R (R Z4499 u56 56) u120 120),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1318,(R (R Z5721 u56 56) u120 120),Z1318,Z1318⟩,⟨(R u45 Z2298 45),Z6568,(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨Z3339,(R (R Z7480 u16 16) u80 80),Z3339,Z3339⟩⟩,⟨⟨(R Z508 u76 76),(R Z5114 u87 87),(R Z508 u76 76),(R Z508 u76 76)⟩,⟨(R u93 Z1485 93),(R (R Z6042 u16 16) u80 80),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R Z2485 u80 80),(R (R Z6789 u16 16) u80 80),(R Z2485 u80 80),(R Z2485 u80 80)⟩,Z3620⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R (R Z5328 u20 20) u87 87),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1659,Z6220,Z1659,Z1659⟩,⟨Z2628,(R (R Z7078 u16 16) u80 80),Z2628,Z2628⟩,Z3857⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4319,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1133,(R (R (R (R Z5547 u56 56) u87 87) u100 100) u120 120),Z1133,Z1133⟩,⟨(R u39 Z1994 39),Z6428,(R u39 Z1994 39),(R u39 Z1994 39)⟩,⟨(R u124 Z3089 124),(R (R Z7411 u16 16) u80 80),(R u124 Z3089 124),(R u124 Z3089 124)⟩⟩,⟨⟨(R u72 Z288 72),(R (R (R Z4576 u56 56) u100 100) u120 120),(R u72 Z288 72),(R u72 Z288 72)⟩,⟨Z1356,(R (R Z5807 u56 56) u120 120),Z1356,Z1356⟩,⟨(R u109 Z2323 109),Z6610,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3458,Z7583,Z3458,Z3458⟩⟩,⟨⟨(R (R Z563 u76 76) u107 107),(R (R (R Z5179 u56 56) u107 107) u120 120),(R (R Z563 u76 76) u107 107),(R (R Z563 u76 76) u107 107)⟩,⟨(R u29 Z1501 29),Z6088,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u113 Z2517 113),Z6843,(R u113 Z2517 113),(R u113 Z2517 113)⟩,Z3680⟩,⟨⟨Z933,(R Z5356 u20 20),Z933,Z933⟩,⟨(R Z1759 u100 100),Z6264,(R Z1759 u100 100),(R Z1759 u100 100)⟩,⟨Z2734,(R (R Z7193 u16 16) u80 80),Z2734,Z2734⟩,Z3886⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4380 u87 87),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1158,(R Z5602 u107 107),Z1158,Z1158⟩,⟨(R u109 Z2116 109),Z6470,(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨(R u62 (R Z3183 u61 61) 62),(R (R Z7433 u16 16) u80 80),(R u62 (R Z3183 u61 61) 62),(R u62 (R Z3183 u61 61) 62)⟩⟩,⟨⟨(R u72 Z389 72),Z4670,(R u72 Z389 72),(R u72 Z389 72)⟩,⟨Z1396,Z5964,Z1396,Z1396⟩,⟨(R u109 Z2356 109),Z6676,(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨Z3503,Z7700,Z3503,Z3503⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(R (R (R Z5231 u56 56) u87 87) u120 120),(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R Z1552 u126 126),Z6130,(R Z1552 u126 126),(R Z1552 u126 126)⟩,⟨(R u113 Z2549 113),Z6901,(R u113 Z2549 113),(R u113 Z2549 113)⟩,Z3741⟩,⟨⟨Z986,(R (R Z5403 u20 20) u107 107),Z986,Z986⟩,⟨Z1819,(R (R Z6304 u16 16) u80 80),Z1819,Z1819⟩,⟨Z2802,Z7249,Z2802,Z2802⟩,(R (R Z4174 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u65 Z118 65),(R (R Z4453 u56 56) u120 120),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u72 Z1244 72),(R Z5657 u107 107),(R u72 Z1244 72),(R u72 Z1244 72)⟩,⟨(R u108 Z2177 108),Z6524,(R u108 Z2177 108),(R u108 Z2177 108)⟩,⟨(R u62 Z3280 62),(R (R Z7455 u16 16) u80 80),(R u62 Z3280 62),(R u62 Z3280 62)⟩⟩,⟨⟨Z455,(R Z5059 u87 87),Z455,Z455⟩,⟨Z1441,Z6000,Z1441,Z1441⟩,⟨(R u45 Z2398 45),Z6763,(R u45 Z2398 45),(R u45 Z2398 45)⟩,⟨Z3566,Z7770,Z3566,Z3566⟩⟩,⟨⟨(R Z746 u16 16),(R (R (R Z5273 u56 56) u100 100) u120 120),(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R u93 Z1592 93),(R (R Z6174 u16 16) u80 80),(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u49 Z2587 49),Z6987,(R u49 Z2587 49),(R u49 Z2587 49)⟩,Z3795⟩,⟨⟨Z1030,Z5442,Z1030,Z1030⟩,⟨(R Z1920 u103 103),(R (R Z6336 u16 16) u80 80),(R Z1920 u103 103),(R Z1920 u103 103)⟩,⟨Z2942,(R (R Z7302 u16 16) u80 80),Z2942,Z2942⟩,Z4226⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z4276 u20 20) u100 100),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1108,(R (R Z5522 u87 87) u100 100),Z1108,Z1108⟩,⟨Z1969,Z6392,Z1969,Z1969⟩,⟨(R u124 Z3034 124),Z7383,(R u124 Z3034 124),(R u124 Z3034 124)⟩⟩,⟨⟨Z256,Z4520,Z256,Z256⟩,⟨Z1327,(R (R Z5743 u56 56) u120 120),Z1327,Z1327⟩,⟨(R u45 Z2305 45),Z6580,(R u45 Z2305 45),(R u45 Z2305 45)⟩,⟨Z3357,(R (R Z7485 u16 16) u80 80),Z3357,Z3357⟩⟩,⟨⟨Z512,Z5126,Z512,Z512⟩,⟨(R u93 Z1489 93),Z6050,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u49 Z2505 49),Z6809,(R u49 Z2505 49),(R u49 Z2505 49)⟩,Z3639⟩,⟨⟨Z883,(R (R (R Z5334 u20 20) u87 87) u107 107),Z883,Z883⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R Z6236 u16 16) u80 80),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R (R (R Z2653 u20 20) u56 56) u60 60),Z7140,(R (R (R Z2653 u20 20) u56 56) u60 60),(R (R (R Z2653 u20 20) u56 56) u60 60)⟩,Z3873⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4334,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1137,(R Z5558 u87 87),Z1137,Z1137⟩,⟨(R u39 Z2000 39),Z6436,(R u39 Z2000 39),(R u39 Z2000 39)⟩,⟨(R u124 (R u108 Z3094 108) 124),(R (R Z7419 u16 16) u80 80),(R u124 (R u108 Z3094 108) 124),(R u124 (R u108 Z3094 108) 124)⟩⟩,⟨⟨Z293,(R Z4597 u107 107),Z293,Z293⟩,⟨Z1360,(R (R Z5843 u56 56) u120 120),Z1360,Z1360⟩,⟨(R u109 Z2328 109),Z6620,(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z3464,Z7641,Z3464,Z3464⟩⟩,⟨⟨(R u12 Z573 12),(R (R Z5194 u20 20) u87 87),(R u12 Z573 12),(R u12 Z573 12)⟩,⟨(R u29 Z1505 29),Z6096,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u113 Z2521 113),Z6850,(R u113 Z2521 113),(R u113 Z2521 113)⟩,Z3708⟩,⟨⟨Z955,(R Z5362 u20 20),Z955,Z955⟩,⟨Z1763,Z6278,Z1763,Z1763⟩,⟨(R u62 Z2752 62),(R (R Z7198 u16 16) u80 80),(R u62 Z2752 62),(R u62 Z2752 62)⟩,(R Z4126 u20 20)⟩⟩,⟨⟨⟨(R u1 Z90 1),(R Z4402 u87 87),(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z1169,(R (R (R Z5613 u56 56) u100 100) u120 120),Z1169,Z1169⟩,⟨Z2144,Z6478,Z2144,Z2144⟩,⟨(R Z3234 u61 61),(R (R Z7439 u16 16) u80 80),(R Z3234 u61 61),(R Z3234 u61 61)⟩⟩,⟨⟨(R u72 Z398 72),(R (R (R Z4680 u56 56) u107 107) u120 120),(R u72 Z398 72),(R u72 Z398 72)⟩,⟨Z1407,Z5974,Z1407,Z1407⟩,⟨(R u109 Z2362 109),Z6690,(R u109 Z2362 109),(R u109 Z2362 109)⟩,⟨Z3528,Z7718,Z3528,Z3528⟩⟩,⟨⟨(R Z695 u16 16),Z5242,(R Z695 u16 16),(R Z695 u16 16)⟩,⟨(R u29 Z1556 29),Z6138,(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u113 Z2553 113),(R (R Z6935 u16 16) u80 80),(R u113 Z2553 113),(R u113 Z2553 113)⟩,Z3760⟩,⟨⟨Z1018,(R Z5411 u20 20),Z1018,Z1018⟩,⟨Z1825,(R (R Z6310 u16 16) u80 80),Z1825,Z1825⟩,⟨(R (R Z2835 u87 87) u120 120),Z7260,(R (R Z2835 u87 87) u120 120),(R (R Z2835 u87 87) u120 120)⟩,(R Z4192 u20 20)⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4466,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u29 Z1267 29),(R (R (R Z5668 u56 56) u100 100) u120 120),(R u29 Z1267 29),(R u29 Z1267 29)⟩,⟨Z2187,Z6538,Z2187,Z2187⟩,⟨(R u124 Z3309 124),(R (R Z7459 u16 16) u80 80),(R u124 Z3309 124),(R u124 Z3309 124)⟩⟩,⟨⟨(R u12 Z472 12),(R Z5076 u20 20),(R u12 Z472 12),(R u12 Z472 12)⟩,⟨(R u124 Z1448 124),Z6014,(R u124 Z1448 124),(R u124 Z1448 124)⟩,⟨Z2435,Z6770,Z2435,Z2435⟩,⟨Z3577,Z7782,Z3577,Z3577⟩⟩,⟨⟨Z767,(R Z5298 u107 107),Z767,Z767⟩,⟨(R Z1627 u16 16),Z6182,(R Z1627 u16 16),(R Z1627 u16 16)⟩,⟨(R u49 Z2591 49),Z7022,(R u49 Z2591 49),(R u49 Z2591 49)⟩,Z3813⟩,⟨⟨Z1034,Z5459,Z1034,Z1034⟩,⟨Z1936,(R (R Z6344 u16 16) u80 80),Z1936,Z1936⟩,⟨(R u62 Z2965 62),Z7323,(R u62 Z2965 62),(R u62 Z2965 62)⟩,(R (R Z4238 u56 56) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R (R Z4290 u20 20) u107 107),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1118,(R (R (R Z5528 u56 56) u87 87) u120 120),Z1118,Z1118⟩,⟨Z1974,Z6408,Z1974,Z1974⟩,⟨(R u124 Z3079 124),(R (R Z7400 u16 16) u80 80),(R u124 Z3079 124),(R u124 Z3079 124)⟩⟩,⟨⟨(R u72 Z275 72),(R (R Z4538 u56 56) u120 120),(R u72 Z275 72),(R u72 Z275 72)⟩,⟨Z1341,(R (R (R Z5770 u56 56) u100 100) u120 120),Z1341,Z1341⟩,⟨(R u109 Z2315 109),Z6588,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3378,Z7501,Z3378,Z3378⟩⟩,⟨⟨Z528,Z5141,Z528,Z528⟩,⟨(R u93 Z1493 93),Z6062,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u113 Z2509 113),Z6830,(R u113 Z2509 113),(R u113 Z2509 113)⟩,Z3651⟩,⟨⟨Z908,(R Z5340 u20 20),Z908,Z908⟩,⟨(R u113 (R u65 Z1705 65) 113),Z6248,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R (R Z2677 u100 100) u120 120),Z7180,(R (R Z2677 u100 100) u120 120),(R (R Z2677 u100 100) u120 120)⟩,Z3877⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4352,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1144,(R Z5580 u87 87),Z1144,Z1144⟩,⟨(R u39 Z2031 39),Z6449,(R u39 Z2031 39),(R u39 Z2031 39)⟩,⟨(R u124 Z3100 124),(R (R Z7424 u16 16) u80 80),(R u124 Z3100 124),(R u124 Z3100 124)⟩⟩,⟨⟨(R u72 Z328 72),(R (R Z4606 u56 56) u120 120),(R u72 Z328 72),(R u72 Z328 72)⟩,⟨Z1370,(R (R Z5865 u56 56) u120 120),Z1370,Z1370⟩,⟨(R u62 (R u45 Z2332 45) 62),Z6658,(R u62 (R u45 Z2332 45) 62),(R u62 (R u45 Z2332 45) 62)⟩,⟨Z3489,Z7656,Z3489,Z3489⟩⟩,⟨⟨Z618,(R (R (R Z5204 u20 20) u56 56) u120 120),Z618,Z618⟩,⟨(R u62 (R u29 Z1509 29) 62),(R (R Z6110 u16 16) u80 80),(R u62 (R u29 Z1509 29) 62),(R u62 (R u29 Z1509 29) 62)⟩,⟨(R u49 Z2525 49),Z6855,(R u49 Z2525 49),(R u49 Z2525 49)⟩,Z3719⟩,⟨⟨Z962,(R Z5368 u20 20),Z962,Z962⟩,⟨(R u39 Z1783 39),Z6286,(R u39 Z1783 39),(R u39 Z1783 39)⟩,⟨(R (R Z2781 u120 120) u126 126),Z7203,(R (R Z2781 u120 120) u126 126),(R (R Z2781 u120 120) u126 126)⟩,Z4137⟩⟩,⟨⟨⟨(R u1 Z101 1),(R Z4418 u87 87),(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z1201,(R (R Z5621 u56 56) u120 120),Z1201,Z1201⟩,⟨(R Z2158 u44 44),Z6494,(R Z2158 u44 44),(R Z2158 u44 44)⟩,⟨Z3259,(R (R Z7444 u16 16) u80 80),Z3259,Z3259⟩⟩,⟨⟨(R (R u72 Z403 72) u80 80),(R (R Z4693 u56 56) u120 120),(R (R u72 Z403 72) u80 80),(R (R u72 Z403 72) u80 80)⟩,⟨Z1411,Z5984,Z1411,Z1411⟩,⟨(R u45 (R u39 Z2384 39) 45),Z6714,(R u45 (R u39 Z2384 39) 45),(R u45 (R u39 Z2384 39) 45)⟩,⟨Z3536,Z7736,Z3536,Z3536⟩⟩,⟨⟨(R Z718 u80 80),Z5253,(R Z718 u80 80),(R Z718 u80 80)⟩,⟨(R u29 Z1566 29),Z6149,(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u113 Z2557 113),(R (R Z6940 u16 16) u80 80),(R u113 Z2557 113),(R u113 Z2557 113)⟩,Z3764⟩,⟨⟨Z1022,(R (R Z5425 u87 87) u107 107),Z1022,Z1022⟩,⟨Z1834,(R (R Z6316 u16 16) u80 80),Z1834,Z1834⟩,⟨(R (R Z2839 u87 87) u103 103),Z7268,(R (R Z2839 u87 87) u103 103),(R (R Z2839 u87 87) u103 103)⟩,Z4202⟩⟩,⟨⟨⟨Z141,Z4478,Z141,Z141⟩,⟨(R u93 Z1287 93),(R Z5693 u107 107),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R Z2210 u44 44),Z6550,(R Z2210 u44 44),(R Z2210 u44 44)⟩,⟨Z3319,(R (R Z7464 u16 16) u80 80),Z3319,Z3319⟩⟩,⟨⟨Z492,(R (R Z5082 u20 20) u107 107),Z492,Z492⟩,⟨(R u124 Z1457 124),Z6024,(R u124 Z1457 124),(R u124 Z1457 124)⟩,⟨(R Z2459 u16 16),Z6778,(R Z2459 u16 16),(R Z2459 u16 16)⟩,⟨Z3595,Z7808,Z3595,Z3595⟩⟩,⟨⟨(R Z773 u80 80),(R (R Z5309 u56 56) u120 120),(R Z773 u80 80),(R Z773 u80 80)⟩,⟨(R Z1631 u16 16),Z6196,(R Z1631 u16 16),(R Z1631 u16 16)⟩,⟨(R u113 Z2605 113),(R (R Z7068 u16 16) u80 80),(R u113 Z2605 113),(R u113 Z2605 113)⟩,Z3842⟩,⟨⟨Z1038,(R Z5475 u107 107),Z1038,Z1038⟩,⟨Z1945,Z6354,Z1945,Z1945⟩,⟨(R u124 Z2988 124),Z7345,(R u124 Z2988 124),(R u124 Z2988 124)⟩,Z4251⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),(R (R Z4260 u20 20) u87 87),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u93 Z1076 93),(R (R Z5499 u56 56) u120 120),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1957,Z6366,Z1957,Z1957⟩,⟨Z3018,Z7362,Z3018,Z3018⟩⟩,⟨⟨(R u1 Z195 1),(R Z4492 u107 107),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1309,(R (R (R Z5713 u56 56) u100 100) u120 120),Z1309,Z1309⟩,⟨(R u124 (R u108 Z2280 108) 124),Z6560,(R u124 (R u108 Z2280 108) 124),(R u124 (R u108 Z2280 108) 124)⟩,⟨Z3333,(R (R Z7477 u16 16) u80 80),Z3333,Z3333⟩⟩,⟨⟨Z505,Z5101,Z505,Z505⟩,⟨(R u29 Z1477 29),Z6036,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u108 Z2472 108),(R (R Z6785 u16 16) u80 80),(R u108 Z2472 108),(R u108 Z2472 108)⟩,Z3616⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R Z5322 u20 20),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R Z1656 u80 80),Z6210,(R Z1656 u80 80),(R Z1656 u80 80)⟩,⟨(R u113 Z2616 113),(R (R Z7074 u16 16) u80 80),(R u113 Z2616 113),(R u113 Z2616 113)⟩,Z3852⟩⟩,⟨⟨⟨Z35,(R Z4314 u87 87),Z35,Z35⟩,⟨Z1124,(R (R (R Z5538 u56 56) u87 87) u120 120),Z1124,Z1124⟩,⟨(R u39 Z1987 39),Z6418,(R u39 Z1987 39),(R u39 Z1987 39)⟩,⟨(R u124 Z3085 124),(R (R Z7407 u16 16) u80 80),(R u124 Z3085 124),(R u124 Z3085 124)⟩⟩,⟨⟨(R u72 Z285 72),(R Z4564 u100 100),(R u72 Z285 72),(R u72 Z285 72)⟩,⟨Z1353,(R (R Z5798 u56 56) u120 120),Z1353,Z1353⟩,⟨(R u109 Z2320 109),Z6600,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3454,Z7535,Z3454,Z3454⟩⟩,⟨⟨(R (R Z560 u76 76) u107 107),(R (R Z5161 u56 56) u120 120),(R (R Z560 u76 76) u107 107),(R (R Z560 u76 76) u107 107)⟩,⟨(R u93 Z1498 93),Z6082,(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u113 Z2514 113),Z6839,(R u113 Z2514 113),(R u113 Z2514 113)⟩,Z3675⟩,⟨⟨Z927,(R Z5352 u20 20),Z927,Z927⟩,⟨Z1737,Z6258,Z1737,Z1737⟩,⟨(R u113 Z2719 113),(R (R Z7190 u16 16) u80 80),(R u113 Z2719 113),(R u113 Z2719 113)⟩,Z3882⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4370 u87 87),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1151,(R (R Z5594 u56 56) u120 120),Z1151,Z1151⟩,⟨Z2083,Z6460,Z2083,Z2083⟩,⟨(R u62 (R Z3180 u61 61) 62),(R (R Z7430 u16 16) u80 80),(R u62 (R Z3180 u61 61) 62),(R u62 (R Z3180 u61 61) 62)⟩⟩,⟨⟨(R u72 Z383 72),Z4620,(R u72 Z383 72),(R u72 Z383 72)⟩,⟨Z1388,Z5954,Z1388,Z1388⟩,⟨(R u62 (R u45 Z2337 45) 62),Z6672,(R u62 (R u45 Z2337 45) 62),(R u62 (R u45 Z2337 45) 62)⟩,⟨Z3498,Z7692,Z3498,Z3498⟩⟩,⟨⟨(R u109 (R u93 Z654 93) 109),Z5221,(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨(R u93 Z1531 93),Z6122,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u49 Z2530 49),Z6873,(R u49 Z2530 49),(R u49 Z2530 49)⟩,Z3737⟩,⟨⟨(R Z983 u87 87),(R Z5385 u20 20),(R Z983 u87 87),(R Z983 u87 87)⟩,⟨(R (R Z1814 u100 100) u103 103),(R (R Z6300 u16 16) u80 80),(R (R Z1814 u100 100) u103 103),(R (R Z1814 u100 100) u103 103)⟩,⟨(R (R Z2786 u120 120) u126 126),Z7243,(R (R Z2786 u120 120) u126 126),(R (R Z2786 u120 120) u126 126)⟩,Z4155⟩⟩,⟨⟨⟨(R u65 Z115 65),(R Z4447 u107 107),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1238,(R (R Z5643 u56 56) u120 120),Z1238,Z1238⟩,⟨Z2171,Z6512,Z2171,Z2171⟩,⟨(R u62 Z3267 62),(R (R Z7451 u16 16) u80 80),(R u62 Z3267 62),(R u62 Z3267 62)⟩⟩,⟨⟨(R u65 Z441 65),(R (R Z4719 u56 56) u120 120),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u12 Z1419 12),Z5994,(R u12 Z1419 12),(R u12 Z1419 12)⟩,⟨(R u45 Z2395 45),Z6755,(R u45 Z2395 45),(R u45 Z2395 45)⟩,⟨Z3547,Z7743,Z3547,Z3547⟩⟩,⟨⟨Z724,(R (R Z5264 u56 56) u120 120),Z724,Z724⟩,⟨(R u93 Z1582 93),Z6164,(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u49 Z2578 49),Z6948,(R u49 Z2578 49),(R u49 Z2578 49)⟩,Z3774⟩,⟨⟨Z1027,Z5436,Z1027,Z1027⟩,⟨(R u45 (R u39 Z1886 39) 45),(R (R Z6330 u16 16) u80 80),(R u45 (R u39 Z1886 39) 45),(R u45 (R u39 Z1886 39) 45)⟩,⟨(R u113 Z2933 113),(R (R Z7297 u16 16) u80 80),(R u113 Z2933 113),(R u113 Z2933 113)⟩,Z4212⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4268 u20 20),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1102,(R Z5516 u87 87),Z1102,Z1102⟩,⟨Z1966,Z6384,Z1966,Z1966⟩,⟨(R u124 Z3026 124),Z7371,(R u124 Z3026 124),(R u124 Z3026 124)⟩⟩,⟨⟨(R u65 Z233 65),(R (R Z4500 u56 56) u120 120),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1321,(R Z5732 u107 107),Z1321,Z1321⟩,⟨(R u45 Z2301 45),Z6570,(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨Z3340,(R (R Z7481 u16 16) u80 80),Z3340,Z3340⟩⟩,⟨⟨(R Z509 u76 76),Z5116,(R Z509 u76 76),(R Z509 u76 76)⟩,⟨(R u93 Z1486 93),(R (R Z6044 u16 16) u80 80),(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u49 Z2490 49),(R (R Z6791 u16 16) u80 80),(R u49 Z2490 49),(R u49 Z2490 49)⟩,Z3632⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R (R Z5329 u20 20) u87 87),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z6224,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R (R (R Z2650 u20 20) u56 56) u60 60),(R (R Z7080 u16 16) u80 80),(R (R (R Z2650 u20 20) u56 56) u60 60),(R (R (R Z2650 u20 20) u56 56) u60 60)⟩,Z3861⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4322,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1134,(R (R Z5553 u87 87) u107 107),Z1134,Z1134⟩,⟨(R u39 Z1996 39),Z6430,(R u39 Z1996 39),(R u39 Z1996 39)⟩,⟨(R u124 (R u108 Z3090 108) 124),(R (R Z7413 u16 16) u80 80),(R u124 (R u108 Z3090 108) 124),(R u124 (R u108 Z3090 108) 124)⟩⟩,⟨⟨(R u72 Z289 72),(R Z4587 u100 100),(R u72 Z289 72),(R u72 Z289 72)⟩,⟨Z1357,(R (R Z5813 u56 56) u120 120),Z1357,Z1357⟩,⟨(R u109 Z2324 109),Z6612,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3460,Z7634,Z3460,Z3460⟩⟩,⟨⟨(R Z564 u107 107),(R Z5182 u107 107),(R Z564 u107 107),(R Z564 u107 107)⟩,⟨(R u29 Z1502 29),Z6090,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u113 Z2518 113),Z6845,(R u113 Z2518 113),(R u113 Z2518 113)⟩,Z3682⟩,⟨⟨Z934,(R (R Z5357 u20 20) u107 107),Z934,Z934⟩,⟨(R Z1760 u100 100),Z6270,(R Z1760 u100 100),(R Z1760 u100 100)⟩,⟨(R u62 Z2742 62),(R (R Z7194 u16 16) u80 80),(R u62 Z2742 62),(R u62 Z2742 62)⟩,Z3927⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z4382 u87 87) u100 100),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1160,Z5603,Z1160,Z1160⟩,⟨(R u109 Z2128 109),Z6472,(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨Z3211,(R (R Z7434 u16 16) u80 80),Z3211,Z3211⟩⟩,⟨⟨(R u72 Z391 72),Z4671,(R u72 Z391 72),(R u72 Z391 72)⟩,⟨Z1400,Z5968,Z1400,Z1400⟩,⟨(R u109 Z2357 109),Z6678,(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨Z3505,Z7704,Z3505,Z3505⟩⟩,⟨⟨Z671,(R Z5234 u87 87),Z671,Z671⟩,⟨Z1553,Z6132,Z1553,Z1553⟩,⟨(R u113 Z2550 113),Z6905,(R u113 Z2550 113),(R u113 Z2550 113)⟩,Z3756⟩,⟨⟨(R Z988 u87 87),(R (R (R (R Z5404 u20 20) u56 56) u107 107) u120 120),(R Z988 u87 87),(R Z988 u87 87)⟩,⟨Z1821,(R (R Z6306 u16 16) u80 80),Z1821,Z1821⟩,⟨Z2805,Z7251,Z2805,Z2805⟩,(R (R Z4175 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u65 Z125 65),(R (R Z4454 u56 56) u120 120),(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R (R Z1249 u87 87) u120 120),(R (R Z5659 u56 56) u120 120),(R (R Z1249 u87 87) u120 120),(R (R Z1249 u87 87) u120 120)⟩,⟨(R u108 Z2178 108),Z6528,(R u108 Z2178 108),(R u108 Z2178 108)⟩,⟨(R u124 Z3296 124),(R (R Z7456 u16 16) u80 80),(R u124 Z3296 124),(R u124 Z3296 124)⟩⟩,⟨⟨Z459,Z5062,Z459,Z459⟩,⟨(R u124 Z1443 124),Z6008,(R u124 Z1443 124),(R u124 Z1443 124)⟩,⟨(R u109 Z2411 109),(R (R Z6764 u16 16) u80 80),(R u109 Z2411 109),(R u109 Z2411 109)⟩,⟨Z3572,Z7771,Z3572,Z3572⟩⟩,⟨⟨(R Z747 u16 16),(R Z5279 u107 107),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R u93 Z1595 93),(R (R Z6176 u16 16) u80 80),(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨(R u49 Z2588 49),Z6996,(R u49 Z2588 49),(R u49 Z2588 49)⟩,Z3799⟩,⟨⟨Z1031,(R (R Z5450 u56 56) u120 120),Z1031,Z1031⟩,⟨Z1924,(R (R Z6340 u16 16) u80 80),Z1924,Z1924⟩,⟨Z2946,(R (R Z7303 u16 16) u80 80),Z2946,Z2946⟩,Z4227⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z4280 u20 20),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1111,(R Z5523 u87 87),Z1111,Z1111⟩,⟨Z1971,Z6397,Z1971,Z1971⟩,⟨Z3038,Z7384,Z3038,Z3038⟩⟩,⟨⟨Z265,Z4528,Z265,Z265⟩,⟨Z1328,Z5746,Z1328,Z1328⟩,⟨(R u45 Z2306 45),Z6582,(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨Z3359,(R (R Z7486 u16 16) u80 80),Z3359,Z3359⟩⟩,⟨⟨(R u12 Z518 12),(R Z5132 u107 107),(R u12 Z518 12),(R u12 Z518 12)⟩,⟨(R u93 Z1490 93),Z6054,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u113 Z2506 113),Z6820,(R u113 Z2506 113),(R u113 Z2506 113)⟩,Z3641⟩,⟨⟨(R Z905 u20 20),(R (R Z5335 u20 20) u87 87),(R Z905 u20 20),(R Z905 u20 20)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z6238,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R (R (R Z2654 u20 20) u56 56) u60 60),Z7163,(R (R (R Z2654 u20 20) u56 56) u60 60),(R (R (R Z2654 u20 20) u56 56) u60 60)⟩,Z3874⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4336,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1140,(R (R (R Z5568 u56 56) u87 87) u120 120),Z1140,Z1140⟩,⟨(R u39 Z2001 39),Z6440,(R u39 Z2001 39),(R u39 Z2001 39)⟩,⟨(R u124 (R u108 Z3095 108) 124),(R (R Z7421 u16 16) u80 80),(R u124 (R u108 Z3095 108) 124),(R u124 (R u108 Z3095 108) 124)⟩⟩,⟨⟨Z298,(R Z4599 u107 107),Z298,Z298⟩,⟨Z1365,(R (R Z5849 u56 56) u120 120),Z1365,Z1365⟩,⟨Z2329,Z6624,Z2329,Z2329⟩,⟨Z3465,Z7642,Z3465,Z3465⟩⟩,⟨⟨(R u12 Z579 12),(R Z5196 u20 20),(R u12 Z579 12),(R u12 Z579 12)⟩,⟨(R u29 Z1506 29),Z6102,(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨Z2522,Z6851,Z2522,Z2522⟩,Z3710⟩,⟨⟨(R Z958 u20 20),(R (R Z5363 u20 20) u100 100),(R Z958 u20 20),(R Z958 u20 20)⟩,⟨Z1765,Z6280,Z1765,Z1765⟩,⟨(R u62 Z2754 62),(R (R Z7199 u16 16) u80 80),(R u62 Z2754 62),(R u62 Z2754 62)⟩,(R Z4128 u20 20)⟩⟩,⟨⟨⟨(R u1 Z91 1),(R (R (R Z4406 u56 56) u87 87) u120 120),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1170,(R Z5616 u100 100),Z1170,Z1170⟩,⟨Z2146,Z6480,Z2146,Z2146⟩,⟨(R Z3235 u61 61),(R (R Z7440 u16 16) u80 80),(R Z3235 u61 61),(R Z3235 u61 61)⟩⟩,⟨⟨(R (R u72 Z400 72) u80 80),(R Z4690 u107 107),(R (R u72 Z400 72) u80 80),(R (R u72 Z400 72) u80 80)⟩,⟨Z1408,Z5976,Z1408,Z1408⟩,⟨(R u109 Z2364 109),Z6692,(R u109 Z2364 109),(R u109 Z2364 109)⟩,⟨Z3531,Z7726,Z3531,Z3531⟩⟩,⟨⟨Z696,(R (R Z5243 u56 56) u120 120),Z696,Z696⟩,⟨(R u29 Z1557 29),Z6140,(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u113 Z2554 113),(R (R Z6936 u16 16) u80 80),(R u113 Z2554 113),(R u113 Z2554 113)⟩,Z3761⟩,⟨⟨Z1019,(R (R (R Z5414 u20 20) u56 56) u120 120),Z1019,Z1019⟩,⟨Z1828,(R (R Z6312 u16 16) u80 80),Z1828,Z1828⟩,⟨(R (R (R Z2836 u87 87) u103 103) u120 120),Z7261,(R (R (R Z2836 u87 87) u103 103) u120 120),(R (R (R Z2836 u87 87) u103 103) u120 120)⟩,Z4194⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4471,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1278,(R Z5674 u107 107),Z1278,Z1278⟩,⟨Z2203,Z6540,Z2203,Z2203⟩,⟨(R (R Z3314 u120 120) u126 126),(R (R Z7460 u16 16) u80 80),(R (R Z3314 u120 120) u126 126),(R (R Z3314 u120 120) u126 126)⟩⟩,⟨⟨(R u12 Z475 12),(R Z5077 u20 20),(R u12 Z475 12),(R u12 Z475 12)⟩,⟨Z1450,Z6016,Z1450,Z1450⟩,⟨(R Z2456 u44 44),Z6771,(R Z2456 u44 44),(R Z2456 u44 44)⟩,⟨Z3589,Z7786,Z3589,Z3589⟩⟩,⟨⟨Z768,(R (R (R Z5299 u56 56) u107 107) u120 120),Z768,Z768⟩,⟨Z1628,Z6184,Z1628,Z1628⟩,⟨(R u113 Z2602 113),Z7027,(R u113 Z2602 113),(R u113 Z2602 113)⟩,Z3816⟩,⟨⟨Z1035,(R (R Z5460 u56 56) u120 120),Z1035,Z1035⟩,⟨Z1937,(R (R Z6346 u16 16) u80 80),Z1937,Z1937⟩,⟨(R Z2970 u60 60),Z7331,(R Z2970 u60 60),(R Z2970 u60 60)⟩,(R (R Z4239 u56 56) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R (R Z4292 u20 20) u107 107),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1119,(R Z5531 u87 87),Z1119,Z1119⟩,⟨Z1975,Z6410,Z1975,Z1975⟩,⟨(R u124 (R u108 Z3081 108) 124),(R (R Z7401 u16 16) u80 80),(R u124 (R u108 Z3081 108) 124),(R u124 (R u108 Z3081 108) 124)⟩⟩,⟨⟨(R u72 Z276 72),(R (R Z4539 u56 56) u120 120),(R u72 Z276 72),(R u72 Z276 72)⟩,⟨Z1344,(R (R (R (R Z5775 u56 56) u100 100) u107 107) u120 120),Z1344,Z1344⟩,⟨(R u109 Z2316 109),Z6590,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z3433,Z7517,Z3433,Z3433⟩⟩,⟨⟨Z531,(R Z5142 u107 107),Z531,Z531⟩,⟨(R u93 Z1494 93),Z6066,(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u113 Z2510 113),Z6831,(R u113 Z2510 113),(R u113 Z2510 113)⟩,Z3656⟩,⟨⟨Z920,(R (R Z5342 u20 20) u100 100),Z920,Z920⟩,⟨Z1712,Z6250,Z1712,Z1712⟩,⟨(R u49 Z2682 49),Z7183,(R u49 Z2682 49),(R u49 Z2682 49)⟩,Z3878⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z4353 u56 56) u120 120),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1145,(R (R (R Z5583 u56 56) u87 87) u120 120),Z1145,Z1145⟩,⟨(R u39 Z2032 39),Z6452,(R u39 Z2032 39),(R u39 Z2032 39)⟩,⟨(R u109 (R u93 Z3147 93) 109),(R (R Z7425 u16 16) u80 80),(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩,⟨⟨(R u72 Z331 72),(R (R Z4607 u56 56) u120 120),(R u72 Z331 72),(R u72 Z331 72)⟩,⟨Z1375,Z5886,Z1375,Z1375⟩,⟨(R u45 Z2333 45),Z6660,(R u45 Z2333 45),(R u45 Z2333 45)⟩,⟨Z3491,Z7659,Z3491,Z3491⟩⟩,⟨⟨(R u45 (R u29 Z628 29) 45),(R Z5207 u20 20),(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨(R u62 (R u29 Z1510 29) 62),(R (R Z6112 u16 16) u80 80),(R u62 (R u29 Z1510 29) 62),(R u62 (R u29 Z1510 29) 62)⟩,⟨(R u49 Z2526 49),Z6857,(R u49 Z2526 49),(R u49 Z2526 49)⟩,Z3721⟩,⟨⟨Z970,(R (R (R Z5369 u20 20) u56 56) u120 120),Z970,Z970⟩,⟨Z1785,Z6288,Z1785,Z1785⟩,⟨(R (R Z2782 u120 120) u126 126),Z7210,(R (R Z2782 u120 120) u126 126),(R (R Z2782 u120 120) u126 126)⟩,Z4138⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4422,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z1203,(R Z5632 u107 107),Z1203,Z1203⟩,⟨(R Z2159 u44 44),Z6496,(R Z2159 u44 44),(R Z2159 u44 44)⟩,⟨Z3260,(R (R Z7445 u16 16) u80 80),Z3260,Z3260⟩⟩,⟨⟨(R (R u72 Z404 72) u80 80),(R (R Z4694 u56 56) u120 120),(R (R u72 Z404 72) u80 80),(R (R u72 Z404 72) u80 80)⟩,⟨Z1412,Z5986,Z1412,Z1412⟩,⟨(R u45 Z2385 45),(R (R Z6716 u16 16) u80 80),(R u45 Z2385 45),(R u45 Z2385 45)⟩,⟨Z3540,Z7737,Z3540,Z3540⟩⟩,⟨⟨(R Z719 u80 80),(R (R Z5254 u56 56) u120 120),(R Z719 u80 80),(R Z719 u80 80)⟩,⟨(R u29 Z1567 29),Z6150,(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u113 Z2558 113),(R (R Z6941 u16 16) u80 80),(R u113 Z2558 113),(R u113 Z2558 113)⟩,Z3765⟩,⟨⟨Z1023,(R (R (R Z5427 u56 56) u87 87) u120 120),Z1023,Z1023⟩,⟨Z1837,(R (R Z6318 u16 16) u80 80),Z1837,Z1837⟩,⟨Z2893,Z7271,Z2893,Z2893⟩,Z4203⟩⟩,⟨⟨⟨(R (R Z164 u8 8) u20 20),Z4486,(R (R Z164 u8 8) u20 20),(R (R Z164 u8 8) u20 20)⟩,⟨(R u93 Z1292 93),(R (R (R Z5694 u56 56) u107 107) u120 120),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R Z2211 u44 44),Z6552,(R Z2211 u44 44),(R Z2211 u44 44)⟩,⟨Z3320,(R (R Z7466 u16 16) u80 80),Z3320,Z3320⟩⟩,⟨⟨Z495,(R (R (R Z5084 u20 20) u56 56) u120 120),Z495,Z495⟩,⟨(R u29 Z1468 29),Z6026,(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R (R Z2460 u16 16) u44 44),(R (R Z6781 u16 16) u80 80),(R (R Z2460 u16 16) u44 44),(R (R Z2460 u16 16) u44 44)⟩,⟨Z3596,Z7839,Z3596,Z3596⟩⟩,⟨⟨(R Z774 u80 80),(R (R Z5313 u20 20) u87 87),(R Z774 u80 80),(R Z774 u80 80)⟩,⟨(R Z1632 u16 16),Z6198,(R Z1632 u16 16),(R Z1632 u16 16)⟩,⟨(R u113 Z2612 113),(R (R Z7069 u16 16) u80 80),(R u113 Z2612 113),(R u113 Z2612 113)⟩,Z3843⟩,⟨⟨Z1039,Z5476,Z1039,Z1039⟩,⟨Z1946,Z6356,Z1946,Z1946⟩,⟨(R Z2997 u126 126),Z7352,(R Z2997 u126 126),(R Z2997 u126 126)⟩,Z4252⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p27956 ok27956)
