import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1_H1_R1_H1_R1_H4_R1_H4_R1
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
private def s30820 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 13087801408) (lf 57349) (lf 57349)) (node (lf 466981) (lf 7084360466799689891884) (lf 466981) (lf 466981)) (node (lf 15772246155) (lf 1044936279022436408) (lf 15772246155) (lf 15772246155)) (node (lf 139104127393965) (lf 1098987168514752544) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 9731907719) (lf 1135030262339436640) (lf 9731907719) (lf 9731907719)) (node (lf 4362461201) (lf 864791189248278582) (lf 4362461201) (lf 4362461201)) (node (lf 8117540287063797563540) (lf 7969624018563054534664) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 9298262528114529304756) (lf 8707691956389057855526) (lf 9298262528114529304756) (lf 9298262528114529304756))) (node (node (lf 2214731789) (lf 1080943082922950672) (lf 2214731789) (lf 2214731789)) (node (lf 9076653869361651925142) (lf 1130538755527983112) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 6510321741) (lf 9076626823570268815372) (lf 6510321741) (lf 6510321741)) (node (lf 3547567) (lf 9076861052532334362712) (lf 3547567) (lf 3547567))) (node (node (lf 14563844233) (lf 138551351017536) (lf 14563844233) (lf 14563844233)) (node (lf 12953575607) (lf 1044920335768289302) (lf 12953575607) (lf 12953575607)) (node (lf 6778560549) (lf 7305649324896429572116) (lf 6778560549) (lf 6778560549)) (lf 3424599))) (node (node (node (lf 1335435) (lf 918841536971112478) (lf 1335435) (lf 1335435)) (node (lf 15772016811) (lf 1080958476085739564) (lf 15772016811) (lf 15772016811)) (node (lf 1062970472097415308) (lf 1062957274601717828) (lf 1062970472097415308) (lf 1062970472097415308)) (node (lf 1080995317913796782) (lf 140753863868448) (lf 1080995317913796782) (lf 1080995317913796782))) (node (node (lf 9887797105876965343236) (lf 6420178585559972954128) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 12148170899) (lf 1135012667535769664) (lf 12148170899) (lf 12148170899)) (node (lf 135804116164807) (lf 972852292208558088) (lf 135804116164807) (lf 135804116164807)) (node (lf 7986913385) (lf 9076870032243798425638) (lf 7986913385) (lf 7986913385))) (node (node (lf 12013707411) (lf 117658348077086) (lf 12013707411) (lf 12013707411)) (node (lf 12953526455) (lf 972862741059141644) (lf 12953526455) (lf 12953526455)) (node (lf 778327) (lf 7969660050658608447502) (lf 778327) (lf 778327)) (lf 3440927)) (node (node (lf 86441664369572614550798350) (lf 123159664394326) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (node (lf 565315) (lf 138004682096672) (lf 565315) (lf 565315)) (node (lf 7449927751) (lf 1107967979624333334) (lf 7449927751) (lf 7449927751)) (lf 3195245))) (node (node (node (lf 13221568645) (lf 107214061289518) (lf 13221568645) (lf 13221568645)) (node (lf 846771849111306380) (lf 7896071250339426730030) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 7584096273) (lf 1130538759688732742) (lf 7584096273) (lf 7584096273)) (node (lf 132507192107241) (lf 9002839860469435924516) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 17043571204107) (lf 8855211853688846254096) (lf 17043571204107) (lf 17043571204107)) (node (lf 103916265447589) (lf 1080987063388209230) (lf 103916265447589) (lf 103916265447589)) (node (lf 14564384981) (lf 8707610875103090622472) (lf 14564384981) (lf 14564384981)) (node (lf 2056435) (lf 9002983986652628320312) (lf 2056435) (lf 2056435))) (node (node (lf 14295670933) (lf 100067235512366) (lf 14295670933) (lf 14295670933)) (node (lf 2056383) (lf 828747553117241358) (lf 2056383) (lf 2056383)) (node (lf 1153045214564942040) (lf 8560027918612425900046) (lf 1153045214564942040) (lf 1153045214564942040)) (lf 3391803)) (node (node (lf 1400995) (lf 7822203200455068467230) (lf 1400995) (lf 1400995)) (node (lf 117111747289221) (lf 1062939682415673380) (lf 117111747289221) (lf 117111747289221)) (node (lf 16175145189) (lf 9076897045045469675542) (lf 16175145189) (lf 16175145189)) (lf 3391869))) (node (node (node (lf 4764917767) (lf 1135014321366990912) (lf 4764917767) (lf 4764917767)) (node (lf 131404458746023) (lf 7527091336166825705524) (lf 131404458746023) (lf 131404458746023)) (node (lf 64327403610181) (lf 140754334580840) (lf 64327403610181) (lf 64327403610181)) (node (lf 2007157) (lf 9002983975657512042532) (lf 2007157) (lf 2007157))) (node (node (lf 711647915559436422) (lf 819734302253563920) (lf 711647915559436422) (lf 711647915559436422)) (node (lf 30239992635415) (lf 828747552714588168) (lf 30239992635415) (lf 30239992635415)) (node (lf 1810643) (lf 1044912086343483404) (lf 1810643) (lf 1810643)) (node (lf 210014640521278) (lf 9002983993249698086980) (lf 210014640521278) (lf 210014640521278))) (node (node (lf 14429642887) (lf 131953475846196) (lf 14429642887) (lf 14429642887)) (node (lf 12953559213) (lf 882790749048438804) (lf 12953559213) (lf 12953559213)) (node (lf 1990887) (lf 8781623034677966864398) (lf 1990887) (lf 1990887)) (lf 3211591)) (node (node (lf 127005875298439) (lf 8855301933377975222302) (lf 127005875298439) (lf 127005875298439)) (node (lf 15637995657) (lf 1130522264866586662) (lf 15637995657) (lf 15637995657)) (node (lf 68726792233005) (lf 1107976775717404704) (lf 68726792233005) (lf 68726792233005)) (lf 878307490117713936)))) (node (node (node (node (lf 90119) (lf 1597518) (lf 90119) (lf 90119)) (node (lf 7046897701) (lf 7084369473998944649260) (lf 7046897701) (lf 7046897701)) (node (lf 7315497029) (lf 1071957876786708536) (lf 7315497029) (lf 7315497029)) (node (lf 9298240007368015970476) (lf 1098997064119549984) (lf 9298240007368015970476) (lf 9298240007368015970476))) (node (node (lf 1122437) (lf 95667175669776) (lf 1122437) (lf 1122437)) (node (lf 368657) (lf 918834384776822838) (lf 368657) (lf 368657)) (node (lf 9003002018649834291348) (lf 639585916024897544) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 974903) (lf 7969876236634862157862) (lf 974903) (lf 974903))) (node (node (lf 2214731785) (lf 8265105194513416765456) (lf 2214731785) (lf 2214731785)) (node (lf 1515577) (lf 1130481581190922252) (lf 1515577) (lf 1515577)) (node (lf 8389369933) (lf 9002983962463372509196) (lf 8389369933) (lf 8389369933)) (node (lf 3326217) (lf 1153056759033544792) (lf 3326217) (lf 3326217))) (node (node (lf 118757323341960) (lf 123158993305676) (lf 118757323341960) (lf 118757323341960)) (node (lf 12819292319) (lf 1130534358420930582) (lf 12819292319) (lf 12819292319)) (node (lf 15638241445) (lf 9076536755975767752724) (lf 15638241445) (lf 15638241445)) (lf 3359067))) (node (node (node (lf 1089541) (lf 1135014319085289502) (lf 1089541) (lf 1089541)) (node (lf 24741897609229) (lf 8265105209906579554348) (lf 24741897609229) (lf 24741897609229)) (node (lf 7449731087) (lf 1098986071620747332) (lf 7449731087) (lf 7449731087)) (node (lf 131407344877742) (lf 7969741127546529169444) (lf 131407344877742) (lf 131407344877742))) (node (node (lf 112709673787531) (lf 7526983229984559317008) (lf 112709673787531) (lf 112709673787531)) (node (lf 16308920467) (lf 8855446067257749012544) (lf 16308920467) (lf 16308920467)) (node (lf 8191327264458147414166) (lf 6125057697579801018376) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 7986815033) (lf 7305793459875714990136) (lf 7986815033) (lf 7986815033))) (node (node (lf 14161436819) (lf 95669054717996) (lf 14161436819) (lf 14161436819)) (node (lf 499763) (lf 1062934733606715404) (lf 499763) (lf 499763)) (node (lf 778271) (lf 891790796242812942) (lf 778271) (lf 778271)) (lf 3244321)) (node (node (lf 999903581552459926) (lf 138553498501216) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 1630403) (lf 138005219033120) (lf 1630403) (lf 1630403)) (node (lf 16577798375) (lf 7305649325995941199894) (lf 16577798375) (lf 16577798375)) (lf 3244399))) (node (node (node (lf 11074183301) (lf 954870335466537012) (lf 11074183301) (lf 11074183301)) (node (lf 8707709974640019669132) (lf 7822338317239982850094) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 12396716473472877428752) (lf 1130533263338471512) (lf 12396716473472877428752) (lf 12396716473472877428752)) (node (lf 1153054011731837160) (lf 7969876235535350530084) (lf 1153054011731837160) (lf 1153054011731837160))) (node (node (lf 43433863667727) (lf 7084333429808762830864) (lf 43433863667727) (lf 43433863667727)) (node (lf 134702591025301) (lf 9298239993616737894484) (lf 134702591025301) (lf 134702591025301)) (node (lf 1777879) (lf 8560117987306438590472) (lf 1777879) (lf 1777879)) (node (lf 1711436585663037500) (lf 9003056044246666379320) (lf 1711436585663037500) (lf 1711436585663037500))) (node (node (lf 47832447049751) (lf 116559910174766) (lf 47832447049751) (lf 47832447049751)) (node (lf 1400987) (lf 1130512367651176462) (lf 1400987) (lf 1400987)) (node (lf 140752589668568) (lf 9076536752677232869390) (lf 140752589668568) (lf 140752589668568)) (lf 3375425)) (node (node (lf 99517413499013) (lf 7084360459103108497438) (lf 99517413499013) (lf 99517413499013)) (node (lf 12027736550504854511682) (lf 1130537657895387172) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 7449960523) (lf 972867685371379744) (lf 7449960523) (lf 7449960523)) (lf 3506557))) (node (node (node (lf 11208302727) (lf 1080976073842098252) (lf 11208302727) (lf 11208302727)) (node (lf 1071961176664260774) (lf 7822284277342989189172) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 64327135043605) (lf 1130537662727225452) (lf 64327135043605) (lf 64327135043605)) (node (lf 7852433461) (lf 8781695104366632828964) (lf 7852433461) (lf 7852433461))) (node (node (lf 783713206178758790) (lf 7822284257551779889168) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 93696104703966975552176150) (lf 891797947497889800) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 1827027) (lf 140746883858444) (lf 1827027) (lf 1827027)) (node (lf 141304224686273) (lf 9076861041537218084932) (lf 141304224686273) (lf 141304224686273))) (node (node (lf 118209782145171) (lf 12214452278) (lf 118209782145171) (lf 118209782145171)) (node (lf 16980091053) (lf 1130531059751780372) (lf 16980091053) (lf 16980091053)) (node (lf 1925315) (lf 9076861011850404134926) (lf 1925315) (lf 1925315)) (lf 3293515)) (node (node (lf 1035927981061849222) (lf 1080950779504345118) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 15638143113) (lf 1130533259983028262) (lf 15638143113) (lf 15638143113)) (node (lf 132507057873069) (lf 1044936275599491104) (lf 132507057873069) (lf 132507057873069)) (lf 1135014318145765392)))) (node (node (node (node (lf 1204357) (lf 14362894422) (lf 1204357) (lf 1204357)) (node (lf 860169) (lf 8265006130714777223212) (lf 860169) (lf 860169)) (node (lf 100344827939107644646129676) (lf 140749837656120) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 7584211023) (lf 1099005860212703264) (lf 7584211023) (lf 7584211023))) (node (node (lf 11476770955) (lf 112159850332176) (lf 11476770955) (lf 11476770955)) (node (lf 7583670289) (lf 8265105215404137693238) (lf 7583670289) (lf 7583670289)) (node (lf 65426915254295) (lf 7969633025762309292040) (lf 65426915254295) (lf 65426915254295)) (node (lf 7986667575) (lf 8560262118987189125158) (lf 7986667575) (lf 7986667575))) (node (node (lf 79724123619464) (lf 94568603549726) (lf 79724123619464) (lf 79724123619464)) (node (lf 4362543159) (lf 738675560435449868) (lf 4362543159) (lf 4362543159)) (node (lf 14832804045) (lf 9003056020057410568204) (lf 14832804045) (lf 14832804045)) (node (lf 3244303) (lf 9076897090125446414440) (lf 3244303) (lf 3244303))) (node (node (lf 118759605043336) (lf 14362001486) (lf 118759605043336) (lf 118759605043336)) (node (lf 11806208975238779568160) (lf 91269867290656) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 16443547845) (lf 9076626827968315326484) (lf 16443547845) (lf 16443547845)) (lf 3375457))) (node (node (node (lf 4630585349) (lf 918841537910636588) (lf 4630585349) (lf 4630585349)) (node (lf 7315234829) (lf 7084360467899201519662) (lf 7315234829) (lf 7315234829)) (node (lf 7583948877) (lf 1130522267014070342) (lf 7583948877) (lf 7583948877)) (node (lf 7584211053) (lf 9076545771971115532324) (lf 7584211053) (lf 7584211053))) (node (node (lf 112711552868493) (lf 9297870661063897497616) (lf 112711552868493) (lf 112711552868493)) (node (lf 64324987297813) (lf 8855401037858544992332) (lf 64324987297813) (lf 64324987297813)) (node (lf 9076798001593970114710) (lf 8560027915313891016712) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 7852466233) (lf 8781532985775163473976) (lf 7852466233) (lf 7852466233))) (node (node (lf 46732801122309) (lf 112161729380396) (lf 46732801122309) (lf 46732801122309)) (node (lf 1564861) (lf 1130538755796418572) (lf 1564861) (lf 1564861)) (node (lf 123160269340830) (lf 1098956382188863502) (lf 123160269340830) (lf 123160269340830)) (lf 3375413)) (node (node (lf 53328528793617) (lf 7084324430306089467934) (lf 53328528793617) (lf 53328528793617)) (node (lf 11953940565911115702338) (lf 1130494776941264932) (lf 11953940565911115702338) (lf 11953940565911115702338)) (node (lf 16040911047) (lf 8781388851895389683734) (lf 16040911047) (lf 16040911047)) (lf 3252619))) (node (node (node (lf 1105927) (lf 1135006073083625524) (lf 1105927) (lf 1105927)) (node (lf 7449468967) (lf 1008901980485697582) (lf 7449468967) (lf 7449468967)) (node (lf 5839167571) (lf 1130538760896692312) (lf 5839167571) (lf 5839167571)) (node (lf 140753663525096) (lf 8560181053094384680996) (lf 140753663525096) (lf 140753663525096))) (node (node (lf 87420906365067) (lf 8855220860888101011472) (lf 87420906365067) (lf 87420906365067)) (node (lf 6936804533563976614036) (lf 698136016694919176) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 1843417) (lf 9003056017858387312648) (lf 1843417) (lf 1843417)) (node (lf 141304224719037) (lf 9076861034940148318264) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 10256777044239291965446) (lf 138550143057966) (lf 10256777044239291965446) (lf 10256777044239291965446)) (node (lf 1548349) (lf 1071941932995690510) (lf 1548349) (lf 1548349)) (node (lf 876647) (lf 7231952417295469838350) (lf 876647) (lf 876647)) (lf 3547567)) (node (node (lf 1026915284114751620) (lf 9297969747952281223198) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 15503909063) (lf 140754334023716) (lf 15503909063) (lf 15503909063)) (node (lf 16040943819) (lf 1098968476816801824) (lf 16040943819) (lf 16040943819)) (lf 3408255))) (node (node (node (lf 13355835527) (lf 131948912164899) (lf 13355835527) (lf 13355835527)) (node (lf 8781505959233624260750) (lf 7896125296833490157620) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 102762974726248130400518164) (lf 1099009161364930670) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 134706483601589) (lf 9076861023945032040484) (lf 134706483601589) (lf 134706483601589))) (node (node (lf 1140973581) (lf 918813494055895056) (lf 1140973581) (lf 1140973581)) (node (lf 105015777091751) (lf 1044920334828765192) (lf 105015777091751) (lf 105015777091751)) (node (lf 1728715) (lf 9002758782482003574796) (lf 1728715) (lf 1728715)) (node (lf 141304157569216) (lf 9076843028238220197958) (lf 141304157569216) (lf 141304157569216))) (node (node (lf 7896026205551422750854) (lf 131953610063926) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 4362592287) (lf 1130534358286712852) (lf 4362592287) (lf 4362592287)) (node (lf 1597603) (lf 9076897040647423164430) (lf 1597603) (lf 1597603)) (lf 3178833)) (node (node (lf 2617548809) (lf 9298122870339612098590) (lf 2617548809) (lf 2617548809)) (node (lf 1044953874094915720) (lf 1130538757541249062) (lf 1044953874094915720) (lf 1044953874094915720)) (node (lf 132507057823949) (lf 891820483057057824) (lf 132507057823949) (lf 132507057823949)) (lf 13087637548)))) (node (node (node (node (lf 1204359) (lf 16107724912) (lf 1204359) (lf 1204359)) (node (lf 11745468587) (lf 8855355984270085161004) (lf 11745468587) (lf 11745468587)) (node (lf 990904631520952460) (lf 972885282054144068) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 110620845065368920025317422) (lf 1108015258624950304) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 13624500363) (lf 123154966773776) (lf 13624500363) (lf 13624500363)) (node (lf 7583834129) (lf 8855355995265201438784) (lf 7583834129) (lf 7583834129)) (node (lf 103367511432038939215151126) (lf 6051198663690790535176) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 135805928259766) (lf 8781695105466144456742) (lf 135805928259766) (lf 135805928259766))) (node (node (lf 9731948680) (lf 105563719991326) (lf 9731948680) (lf 9731948680)) (node (lf 466997) (lf 1130504670935449612) (lf 466997) (lf 466997)) (node (lf 6510338135) (lf 9076861010750892507148) (lf 6510338135) (lf 6510338135)) (node (lf 3162391) (lf 1153056760375722092) (lf 3162391) (lf 3162391))) (node (node (lf 1269899) (lf 117661971955796) (lf 1269899) (lf 1269899)) (node (lf 1153027620231151800) (lf 138001997414432) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 1892455) (lf 738672804677025814) (lf 1892455) (lf 1892455)) (lf 3514795))) (node (node (node (lf 4630814725) (lf 1135001675037114412) (lf 4630814725) (lf 4630814725)) (node (lf 103915460010125) (lf 8264961095818015064110) (lf 103915460010125) (lf 103915460010125)) (node (lf 7583948817) (lf 1130533262130511942) (lf 7583948817) (lf 7583948817)) (node (lf 7584194665) (lf 7969822192339821985828) (lf 7584194665) (lf 7584194665))) (node (node (lf 918828891648401546) (lf 774698305979777040) (lf 918828891648401546) (lf 918828891648401546)) (node (lf 101716973740197) (lf 1080980466318344270) (lf 101716973740197) (lf 101716973740197)) (node (lf 6510288983) (lf 1153011673687425032) (lf 6510288983) (lf 6510288983)) (node (lf 1693418338862694456) (lf 8560181064089500958776) (lf 1693418338862694456) (lf 1693418338862694456))) (node (node (lf 14295408787) (lf 123156845821996) (lf 14295408787) (lf 14295408787)) (node (lf 2056381) (lf 85221680873486) (lf 2056381) (lf 2056381)) (node (lf 6510288929) (lf 6789140487533087719438) (lf 6510288929) (lf 6510288929)) (lf 3424567)) (node (node (lf 10625756967207516225552) (lf 9297933719155262193694) (lf 10625756967207516225552) (lf 10625756967207516225552)) (node (lf 14295867589) (lf 1130512369127571492) (lf 14295867589) (lf 14295867589)) (node (lf 15503777959) (lf 8560181045397803286550) (lf 15503777959) (lf 15503777959)) (lf 3539321))) (node (node (node (lf 1543626759) (lf 918841539252813888) (lf 1543626759) (lf 1543626759)) (node (lf 91277957943849737030778894) (lf 8855392014166615818286) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 14430134419) (lf 1130534363923857512) (lf 14430134419) (lf 14430134419)) (node (lf 16577880275) (lf 9076689887159191650340) (lf 16577880275) (lf 16577880275))) (node (node (lf 96217938927759) (lf 810727102998806544) (lf 96217938927759) (lf 96217938927759)) (node (lf 9002857884217955877012) (lf 85221278220296) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 778267) (lf 1153056753664835592) (lf 778267) (lf 778267)) (node (lf 9445872513899808129212) (lf 1153056756886061112) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 10671546503) (lf 12080234548) (lf 10671546503) (lf 10671546503)) (node (lf 4094074925) (lf 140754333843470) (lf 4094074925) (lf 4094074925)) (node (lf 1990885) (lf 9002839848374808018958) (lf 1990885) (lf 1990885)) (lf 3260741)) (node (node (lf 3691372583) (lf 8264961087021922041886) (lf 3691372583) (lf 3691372583)) (node (lf 15637995717) (lf 1130511269750145062) (lf 15637995717) (lf 15637995717)) (node (lf 68726792478797) (lf 972868784883023904) (lf 68726792478797) (lf 68726792478797)) (lf 3539327))) (node (node (node (lf 7305658333200028598407) (lf 963886881576763476) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 7583686701) (lf 1135006070466002996) (lf 7583686701) (lf 7583686701)) (node (lf 119311307415701) (lf 1130538762775740532) (lf 119311307415701) (lf 119311307415701)) (node (lf 1135041812513980628) (lf 1153055656032239652) (lf 1135041812513980628) (lf 1135041812513980628))) (node (node (lf 2214731791) (lf 8855355968876922372112) (lf 2214731791) (lf 2214731791)) (node (lf 135801968418983) (lf 1071941932593037320) (lf 135801968418983) (lf 135801968418983)) (node (lf 1663131) (lf 8560117989505461846028) (lf 1663131) (lf 1663131)) (node (lf 3187075) (lf 9003056061838852423768) (lf 3187075) (lf 3187075))) (node (node (lf 12416376969) (lf 116561118134336) (lf 12416376969) (lf 12416376969)) (node (lf 516151) (lf 828747553654112278) (lf 516151) (lf 516151)) (node (lf 7047258181) (lf 972858889278324756) (lf 7047258181) (lf 7047258181)) (lf 3375445)) (node (node (lf 860199) (lf 783720898397323308) (lf 860199) (lf 860199)) (node (lf 5302231115) (lf 1130511270958104632) (lf 5302231115) (lf 5302231115)) (node (lf 132507057627309) (lf 1107993268392067104) (lf 132507057627309) (lf 132507057627309)) (lf 13087703092))))) (node (node (node (node (node (lf 90117) (lf 13691543628) (lf 90117) (lf 90117)) (node (lf 303113) (lf 7896017206044386557996) (lf 303113) (lf 303113)) (node (lf 1053954476615417994) (lf 1130531062167699512) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 9298240007368016167116) (lf 1107994367903711264) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 1122439) (lf 1135039058432458864) (lf 1122439) (lf 1122439)) (node (lf 7583834159) (lf 7896071254737473241142) (lf 7583834159) (lf 7583834159)) (node (lf 9003002018649834406036) (lf 8559919828922833928200) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 1135041811574325428) (lf 9002839861568947552294) (lf 1135041811574325428) (lf 1135041811574325428))) (node (node (lf 2214731789) (lf 1134986279256702992) (lf 2214731789) (lf 2214731789)) (node (lf 9076626847213796245654) (lf 140747891343368) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 8389402717) (lf 7969876222341210996748) (lf 8389402717) (lf 8389402717)) (node (lf 3178761) (lf 9076870059731589120088) (lf 3178761) (lf 3178761))) (node (node (lf 14564139157) (lf 13690847308) (lf 14564139157) (lf 14564139157)) (node (lf 12953575599) (lf 1130531059885998102) (lf 12953575599) (lf 12953575599)) (node (lf 15906709733) (lf 8560027921910960783380) (lf 15906709733) (lf 15906709733)) (lf 3490135))) (node (node (node (lf 1597579) (lf 107212987547678) (lf 1597579) (lf 1597579)) (node (lf 15771984011) (lf 1135001672419491884) (lf 15771984011) (lf 15771984011)) (node (lf 5302214727) (lf 1130533261996294212) (lf 5302214727) (lf 5302214727)) (node (lf 1080995317913796782) (lf 6789149506826970382372) (lf 1080995317913796782) (lf 1080995317913796782))) (node (node (lf 81000834017446539126980612) (lf 6641539514444890226704) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 16308936883) (lf 8855392024062220468288) (lf 16308936883) (lf 16308936883)) (node (lf 135804653068487) (lf 1044909887320227848) (lf 135804653068487) (lf 135804653068487)) (node (lf 7986913369) (lf 1153052357631524902) (lf 7986913369) (lf 7986913369))) (node (node (lf 14161191059) (lf 123155906297886) (lf 14161191059) (lf 14161191059)) (node (lf 12953526453) (lf 1130522263121756172) (lf 12953526453) (lf 12953526453)) (node (lf 6376054815) (lf 6051207674188580175886) (lf 6376054815) (lf 6376054815)) (lf 3490079)) (node (node (lf 86441664369572064459407374) (lf 131955757547606) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 581699) (lf 134150821412896) (lf 581699) (lf 581699)) (node (lf 7986798663) (lf 6125057705276382412822) (lf 7986798663) (lf 7986798663)) (lf 3244397))) (node (node (node (lf 10000375941) (lf 918833290969448500) (lf 10000375941) (lf 10000375941)) (node (lf 1062952877763674276) (lf 8265006131814288850990) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 1513271053890732108) (lf 140754334302278) (lf 1513271053890732108) (lf 1513271053890732108)) (node (lf 141303419363565) (lf 9076626836764408348708) (lf 141303419363565) (lf 141303419363565))) (node (node (lf 25840603766799) (lf 9297933711458680799248) (lf 25840603766799) (lf 25840603766799)) (node (lf 103916265447573) (lf 8855401042256591503444) (lf 103916265447573) (lf 103916265447573)) (node (lf 14564384981) (lf 9002758780282980319240) (lf 14564384981) (lf 14564384981)) (node (lf 2056427) (lf 9076770962947600744504) (lf 2056427) (lf 2056427))) (node (node (lf 954862087049461892) (lf 105564793733166) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 1466539) (lf 1130504671069667342) (lf 1466539) (lf 1466539)) (node (lf 123709958095064) (lf 8707601871202370748430) (lf 123709958095064) (lf 123709958095064)) (lf 3440955)) (node (node (lf 1466531) (lf 7895990176750040891422) (lf 1466531) (lf 1466531)) (node (lf 8412670172895966150788) (lf 1130533259848810532) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 131957033582820) (lf 747687700647411744) (lf 131957033582820) (lf 131957033582820)) (lf 3416479))) (node (node (node (lf 4765048839) (lf 112161125417036) (lf 4765048839) (lf 4765048839)) (node (lf 131403384938639) (lf 8264961099116549947444) (lf 131403384938639) (lf 131403384938639)) (node (lf 48933972254741) (lf 1071986464089030764) (lf 48933972254741) (lf 48933972254741)) (node (lf 68727329415253) (lf 9076770951952484466724) (lf 68727329415253) (lf 68727329415253))) (node (node (lf 783705509597364358) (lf 7822239221555506102288) (lf 783705509597364358) (lf 783705509597364358)) (node (lf 65424633159703) (lf 1130504670667014152) (lf 65424633159703) (lf 65424633159703)) (node (lf 1810635) (lf 1062926485121400844) (lf 1810635) (lf 1810635)) (node (lf 210014103650366) (lf 8707908145663846449220) (lf 210014103650366) (lf 210014103650366))) (node (node (lf 14429905047) (lf 138550545711156) (lf 14429905047) (lf 14429905047)) (node (lf 16980123837) (lf 891797948303196180) (lf 16980123837) (lf 16980123837)) (node (lf 1892547) (lf 9002983963562884136974) (lf 1892547) (lf 1892547)) (lf 3227975)) (node (node (lf 819750800901554310) (lf 8265060166213724373022) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 15638143173) (lf 1044926383417786406) (lf 15638143173) (lf 15638143173)) (node (lf 110016824881924623630630988) (lf 140748628738080) (lf 110016824881924623630630988) (lf 110016824881924623630630988)) (lf 918841536031588368)))) (node (node (node (node (lf 155659) (lf 14228414548) (lf 155659) (lf 155659)) (node (lf 7046733833) (lf 864785691690139692) (lf 7046733833) (lf 7046733833)) (node (lf 5167947789) (lf 1130534360702631992) (lf 5167947789) (lf 5167947789)) (node (lf 9298226494919463764140) (lf 1108004263508508704) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 1187977) (lf 98965710602256) (lf 1187977) (lf 1187977)) (node (lf 925741) (lf 7822338321638029361206) (lf 925741) (lf 925741)) (node (lf 1761367) (lf 6051171642093026263048) (lf 1761367) (lf 1761367)) (node (lf 7986798679) (lf 8560172046994641551398) (lf 7986798679) (lf 7986798679))) (node (node (lf 139273) (lf 8855401004873196158992) (lf 139273) (lf 139273)) (node (lf 35737953558581) (lf 698139315498287116) (lf 35737953558581) (lf 35737953558581)) (node (lf 15101305045) (lf 9076770938758344933388) (lf 15101305045) (lf 15101305045)) (node (lf 3195149) (lf 8781713156148537688168) (lf 3195149) (lf 3195149))) (node (node (lf 118759605059732) (lf 131955086458956) (lf 118759605059732) (lf 118759605059732)) (node (lf 12819226783) (lf 1130537656955863062) (lf 12819226783) (lf 12819226783)) (node (lf 16443613413) (lf 8560036929110215540756) (lf 16443613413) (lf 16443613413)) (lf 3391835))) (node (node (node (lf 872488965) (lf 810742501865848876) (lf 872488965) (lf 872488965)) (node (lf 59926403964965) (lf 8855401020266358947884) (lf 59926403964965) (lf 59926403964965)) (node (lf 61028197523471) (lf 1130537660042870852) (lf 61028197523471) (lf 61028197523471)) (node (lf 1974385) (lf 8560036937906308562980) (lf 1974385) (lf 1974385))) (node (node (lf 112711552835723) (lf 711647911196475408) (lf 112711552835723) (lf 112711552835723)) (node (lf 8929043885775664726162) (lf 1080976068271784012) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 9076798002144061571222) (lf 6789140484234552836104) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 7986683961) (lf 7969876246530466807864) (lf 7986683961) (lf 7986683961))) (node (node (lf 7748434236364146507923) (lf 98967589650476) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 516147) (lf 1071941932861472780) (lf 516147) (lf 516147)) (node (lf 15101321431) (lf 972855590743441422) (lf 15101321431) (lf 15101321431)) (lf 3277089)) (node (node (lf 999903581552459918) (lf 138554572243056) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 1663171) (lf 17181138976) (lf 1663171) (lf 1663171)) (node (lf 15638257863) (lf 7969732112650693017622) (lf 15638257863) (lf 15638257863)) (lf 3285391))) (node (node (node (lf 13221666949) (lf 963869287243235380) (lf 13221666949) (lf 13221666949)) (node (lf 1062952877763625100) (lf 8855355985369596788782) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 1513271053890732048) (lf 1130534362850115672) (lf 1513271053890732048) (lf 1513271053890732048)) (node (lf 132507124990184) (lf 8560172045895129923620) (lf 132507124990184) (lf 132507124990184))) (node (node (lf 81604190059559036492267526) (lf 7527055287578597376016) (lf 81604190059559036492267526) (lf 81604190059559036492267526)) (node (lf 103915996881045) (lf 9298240000213807661152) (lf 103915996881045) (lf 103915996881045)) (node (lf 15101272277) (lf 8707691939896383438856) (lf 15101272277) (lf 15101272277)) (node (lf 1711436585662906428) (lf 9076843020541638803512) (lf 1711436585662906428) (lf 1711436585662906428))) (node (node (lf 10256632915856606773254) (lf 117659421818926) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 2056363) (lf 1044920335231418382) (lf 2056363) (lf 2056363)) (node (lf 140752589652184) (lf 8560036925811680657422) (lf 140752589652184) (lf 140752589652184)) (lf 3408193)) (node (node (lf 125906229502117) (lf 7527082316872943042590) (lf 125906229502117) (lf 125906229502117)) (node (lf 12027664488512300269574) (lf 1107975678689460260) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 16040960235) (lf 1044925280483049504) (lf 16040960235) (lf 16040960235)) (lf 3539325))) (node (node (node (lf 13355786375) (lf 1135019267223158860) (lf 13355786375) (lf 13355786375)) (node (lf 1071952929991475342) (lf 8265006135112823734324) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 102762974726248130400632900) (lf 1108015261108060268) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 68727329169461) (lf 9003056033251550101540) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 1187857) (lf 7896071233846752313360) (lf 1187857) (lf 1187857)) (node (lf 93696104730989123407757334) (lf 1130512367248523272) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 1827019) (lf 7969732107153134878732) (lf 1827019) (lf 1827019)) (node (lf 141304224555201) (lf 8560262136579375169606) (lf 141304224555201) (lf 141304224555201))) (node (node (lf 100615985488007) (lf 116560447045686) (lf 100615985488007) (lf 100615985488007)) (node (lf 1135012671898681516) (lf 1062934734143586324) (lf 1135012671898681516) (lf 1135012671898681516)) (node (lf 1925283) (lf 9003083042754686468110) (lf 1925283) (lf 1925283)) (lf 3391821)) (node (node (lf 8486322024707295297670) (lf 1134993975838097438) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 127557845958852) (lf 1071947981182058534) (lf 127557845958852) (lf 127557845958852)) (node (lf 139104127639757) (lf 1062950674377408544) (lf 139104127639757) (lf 139104127639757)) (lf 10940039198)))) (node (node (node (node (lf 1335429) (lf 15033720928) (lf 1335429) (lf 1335429)) (node (lf 7046897673) (lf 918828887218683948) (lf 7046897673) (lf 7046897673)) (node (lf 130306960629957) (lf 140754334187576) (lf 130306960629957) (lf 130306960629957)) (node (lf 7584210991) (lf 1108013059601661984) (lf 7584210991) (lf 7584210991))) (node (node (lf 13624254603) (lf 9664315408) (lf 13624254603) (lf 13624254603)) (node (lf 532497) (lf 8855401025763917086774) (lf 532497) (lf 532497)) (node (lf 47834326425623) (lf 8559928836122088685576) (lf 47834326425623) (lf 47834326425623)) (node (lf 135805995245751) (lf 8707836071577133973542) (lf 135805995245751) (lf 135805995245751))) (node (node (lf 79724123619464) (lf 95668115193886) (lf 79724123619464) (lf 79724123619464)) (node (lf 4362543159) (lf 747682759690207244) (lf 4362543159) (lf 4362543159)) (node (lf 16980353237) (lf 9076842996352382992396) (lf 16980353237) (lf 16980353237)) (node (lf 3260687) (lf 1153056760107286632) (lf 3260687) (lf 3260687))) (node (node (lf 253979) (lf 15033172046) (lf 253979) (lf 253979)) (node (lf 141300197744825) (lf 101165472088096) (lf 141300197744825) (lf 141300197744825)) (node (lf 16443547813) (lf 9002902902068126203924) (lf 16443547813) (lf 16443547813)) (lf 3408225))) (node (node (node (lf 2483134469) (lf 94568939372588) (lf 2483134469) (lf 2483134469)) (node (lf 95119232770189) (lf 7084369475098456277038) (lf 95119232770189) (lf 95119232770189)) (node (lf 5302231057) (lf 1044943975603830854) (lf 5302231057) (lf 5302231057)) (node (lf 7584211049) (lf 1153012775078117412) (lf 7584211049) (lf 7584211049))) (node (node (lf 112711552835717) (lf 6420241635954756255760) (lf 112711552835717) (lf 112711552835717)) (node (lf 93091568025198314593337380) (lf 8855446073854818779212) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 1777753) (lf 8707601867903835865096) (lf 1777753) (lf 1777753)) (node (lf 7047159865) (lf 9002893914660080746552) (lf 7047159865) (lf 7047159865))) (node (node (lf 1243039680132456466) (lf 11543363628) (lf 1243039680132456466) (lf 1243039680132456466)) (node (lf 1548467) (lf 140746883817484) (lf 1548467) (lf 1548467)) (node (lf 1843297) (lf 1107963581577822222) (lf 1843297) (lf 1843297)) (lf 3391797)) (node (node (lf 53330676293663) (lf 7822194193255813709854) (lf 53330676293663) (lf 53330676293663)) (node (lf 11953868503918561476612) (lf 828752501791981604) (lf 11953868503918561476612) (lf 11953868503918561476612)) (node (lf 16040911015) (lf 9002749780780306956310) (lf 16040911015) (lf 16040911015)) (lf 3375481))) (node (node (node (lf 1543577607) (lf 1135014320561684532) (lf 1543577607) (lf 1543577607)) (node (lf 7449468943) (lf 1080959575597367342) (lf 7449468943) (lf 7449468943)) (node (lf 14430150867) (lf 1062977065811017832) (lf 14430150867) (lf 14430150867)) (node (lf 7986913395) (lf 8707755005684329529380) (lf 7986913395) (lf 7986913395))) (node (node (lf 96216999387275) (lf 9297942718657935556624) (lf 96216999387275) (lf 96216999387275)) (node (lf 9002857885867424759972) (lf 1130481580922486792) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 778333) (lf 9076861008551869251592) (lf 778333) (lf 778333)) (node (lf 141304224653533) (lf 9003083065844430651448) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 10671546515) (lf 100067638165556) (lf 10671546515) (lf 10671546515)) (node (lf 4362575925) (lf 1130534357884059662) (lf 4362575925) (lf 4362575925)) (node (lf 106994141370981130044981282) (lf 7969822180245194080270) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3178821)) (node (node (lf 1026919682161262724) (lf 7084369466302363254814) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 14430036103) (lf 828753601303609382) (lf 14430036103) (lf 14430036103)) (node (lf 15772246187) (lf 1107975676205760544) (lf 15772246187) (lf 15772246187)) (lf 3441023))) (node (node (node (lf 11208417415) (lf 131954482479182) (lf 11208417415) (lf 11208417415)) (node (lf 385069) (lf 8265060178308352278580) (lf 385069) (lf 385069)) (node (lf 119311307530437) (lf 1130537662861443182) (lf 119311307530437) (lf 119311307530437)) (node (lf 139104664461525) (lf 1153051257985663012) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 1140973577) (lf 7822338300747308433424) (lf 1140973577) (lf 1140973577)) (node (lf 135802505339063) (lf 1130531058946473992) (lf 135802505339063) (lf 135802505339063)) (node (lf 2056403) (lf 9076545758776975998988) (lf 2056403) (lf 2056403)) (node (lf 141304157438144) (lf 9076861042636729712710) (lf 141304157438144) (lf 141304157438144))) (node (node (lf 10134659209) (lf 138550679928886) (lf 10134659209) (lf 10134659209)) (node (lf 532543) (lf 738675561106538518) (lf 532543) (lf 532543)) (node (lf 8929278100447367282850) (lf 6051207677487115059220) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3211601)) (node (node (lf 7046750245) (lf 8855446048566051340318) (lf 7046750245) (lf 7046750245)) (node (lf 127557845958792) (lf 140748629696550) (lf 127557845958792) (lf 127557845958792)) (node (lf 132507057823917) (lf 972885277557686304) (lf 132507057823917) (lf 132507057823917)) (lf 11678277678)))) (node (node (node (node (lf 1335431) (lf 16912769148) (lf 1335431) (lf 1335431)) (node (lf 11611234443) (lf 954857684640317484) (lf 11611234443) (lf 11611234443)) (node (lf 1062962225558880396) (lf 1130522266879852612) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 132507192090799) (lf 1108016358136594464) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 7453250302387237781643) (lf 131951059927056) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 1466419) (lf 954868679756595264) (lf 1466419) (lf 1466419)) (node (lf 103367511432038389123694614) (lf 738665108095631368) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 135805928128694) (lf 9003056034351061729318) (lf 135805928128694) (lf 135805928128694))) (node (node (lf 9731932296) (lf 112160789856286) (lf 9731932296) (lf 9731932296)) (node (lf 532537) (lf 882790748511567884) (lf 532537) (lf 532537)) (node (lf 6510338127) (lf 9076897039547911536652) (lf 6510338127) (lf 6510338127)) (node (lf 3277079) (lf 9076897093423981297774) (lf 3277079) (lf 3277079))) (node (node (lf 1302559) (lf 123159530176596) (lf 1302559) (lf 1302559)) (node (lf 140750441922748) (lf 118757658394656) (lf 140750441922748) (lf 140750441922748)) (node (lf 7449944167) (lf 891795194289324054) (lf 7449944167) (lf 7449944167)) (lf 3539297))) (node (node (node (lf 9463472261) (lf 810743601377476654) (lf 9463472261) (lf 9463472261)) (node (lf 130304812884133) (lf 7527136368864564609070) (lf 130304812884133) (lf 130304812884133)) (node (lf 7584096333) (lf 1130534361642156102) (lf 7584096333) (lf 7584096333)) (node (lf 7584194665) (lf 8560118002699601379364) (lf 7584194665) (lf 7584194665))) (node (node (lf 918828891447050372) (lf 7822194185559232315408) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 134702591025331) (lf 1135023662652096590) (lf 134702591025331) (lf 134702591025331)) (node (lf 6510288981) (lf 6789149491433807593480) (lf 6510288981) (lf 6510288981)) (node (lf 1693418338057388088) (lf 9002902921859335503928) (lf 1693418338057388088) (lf 1693418338057388088))) (node (node (lf 117110136283283) (lf 131952938975276) (lf 117110136283283) (lf 117110136283283)) (node (lf 1564851) (lf 738675560569667598) (lf 1564851) (lf 1564851)) (node (lf 12986944728738600517664) (lf 7231862345302922264590) (lf 12986944728738600517664) (lf 12986944728738600517664)) (lf 3506487)) (node (node (lf 319523) (lf 6715398556030482104350) (lf 319523) (lf 319523)) (node (lf 13758931077) (lf 972867689868099620) (lf 13758931077) (lf 13758931077)) (node (lf 1908841) (lf 8560262110191096102934) (lf 1908841) (lf 1908841)) (lf 3187075))) (node (node (node (lf 2617368583) (lf 107215269249088) (lf 2617368583) (lf 2617368583)) (node (lf 96218744414351) (lf 8855401021365870575662) (lf 96218744414351) (lf 96218744414351)) (node (lf 16309182611) (lf 1130537662458789992) (lf 16309182611) (lf 16309182611)) (node (lf 16577880243) (lf 8560262117887677497380) (lf 16577880243) (lf 16577880243))) (node (node (lf 96217938911371) (lf 7822230214356251344912) (lf 96217938911371) (lf 96217938911371)) (node (lf 9002857885867424645268) (lf 738675560167014408) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 680011) (lf 639588115048153100) (lf 680011) (lf 680011)) (node (lf 9335178535360133824700) (lf 8560181070686570725444) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 12282224791) (lf 116560312827956) (lf 12282224791) (lf 12282224791)) (node (lf 8389107765) (lf 738675560972320788) (lf 8389107765) (lf 8389107765)) (node (lf 1876163) (lf 9076626824669780443150) (lf 1876163) (lf 1876163)) (lf 3293509)) (node (node (lf 88859811120685952352403462) (lf 9297978755151535980574) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 13356277897) (lf 891803996086911014) (lf 13356277897) (lf 13356277897)) (node (lf 68727060930637) (lf 1044926379994693664) (lf 68727060930637) (lf 68727060930637)) (lf 10939924496))) (node (node (node (lf 1122313) (lf 1135023665269669972) (lf 1122313) (lf 1122313)) (node (lf 532527) (lf 8265096207105371308084) (lf 532527) (lf 532527)) (node (lf 121510330671253) (lf 140754334679156) (lf 121510330671253) (lf 121510330671253)) (node (lf 1135041812513980596) (lf 1153056755543883812) (lf 1135041812513980596) (lf 1135041812513980596))) (node (node (lf 139279) (lf 9298077826646756917264) (lf 139279) (lf 139279)) (node (lf 135801968320663) (lf 1130534357481406472) (lf 135801968320663) (lf 135801968320663)) (node (lf 9224371956932425629850) (lf 8707691942095406694412) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 3416479) (lf 9076843038133824847960) (lf 3416479) (lf 3416479))) (node (node (lf 14563860617) (lf 117660629778496) (lf 14563860617) (lf 14563860617)) (node (lf 4228243487) (lf 1130511268676403222) (lf 4228243487) (lf 4228243487)) (node (lf 7852630117) (lf 1098959680723746836) (lf 7852630117) (lf 7852630117)) (lf 3391829)) (node (node (lf 3825524745) (lf 7822203208151649861676) (lf 3825524745) (lf 3825524745)) (node (lf 99740291179273090748661770) (lf 891813891691561016) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 139104127590605) (lf 972886377069330464) (lf 139104127590605) (lf 139104127590605)) (lf 12215148598))))) (node (node (node (node (node (lf 155653) (lf 13691805772) (lf 155653) (lf 155653)) (node (lf 860197) (lf 8264952087519248678956) (lf 860197) (lf 860197)) (node (lf 1679437) (lf 1062950677531951160) (lf 1679437) (lf 1679437)) (node (lf 9298240007368016167084) (lf 1044953867785797664) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 9731907717) (lf 86871082516496) (lf 9731907717) (lf 9731907717)) (node (lf 7583686673) (lf 8265006136212335362102) (lf 7583686673) (lf 7583686673)) (node (lf 9002984002601856041108) (lf 9002641686692668473352) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 2023543) (lf 9076626837863919976486) (lf 2023543) (lf 2023543))) (node (node (lf 139277) (lf 8855391997673941401616) (lf 139277) (lf 139277)) (node (lf 9076653869361651826838) (lf 140754333794312) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 6241820749) (lf 8560262104693537964044) (lf 6241820749) (lf 6241820749)) (node (lf 3211529) (lf 9076897081329353392216) (lf 3211529) (lf 3211529))) (node (node (lf 14564139145) (lf 116561923440716) (lf 14564139145) (lf 14564139145)) (node (lf 12953575583) (lf 1062934734277804054) (lf 12953575583) (lf 12953575583)) (node (lf 16443580645) (lf 8781388850795878055956) (lf 16443580645) (lf 16443580645)) (lf 3211609))) (node (node (node (lf 1335443) (lf 963877533244899358) (lf 1335443) (lf 1335443)) (node (lf 8633859947400709554314) (lf 8855392013067104190508) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 7449731143) (lf 1071964473856475204) (lf 7449731143) (lf 7449731143)) (node (lf 131957436268718) (lf 7231871364596804927524) (lf 131957436268718) (lf 131957436268718))) (node (node (lf 9887797121270329483268) (lf 6715326490739862650896) (lf 9887797121270329483268) (lf 9887797121270329483268)) (node (lf 12282388627) (lf 9298113881832055013440) (lf 12282388627) (lf 12282388627)) (node (lf 135804116066455) (lf 1098953083653980168) (lf 135804116066455) (lf 135804116066455)) (node (lf 7986913337) (lf 1153055656166457382) (lf 7986913337) (lf 7986913337))) (node (node (lf 12013723795) (lf 131951999451166) (lf 12013723795) (lf 12013723795)) (node (lf 105565532897460) (lf 1044920335097200652) (lf 105565532897460) (lf 105565532897460)) (node (lf 778319) (lf 738668406630514702) (lf 778319) (lf 778319)) (lf 3178785)) (node (node (lf 855771350710796430) (lf 138552827412566) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 614467) (lf 138005084799008) (lf 614467) (lf 614467)) (node (lf 6912794663) (lf 6789140491931134230550) (lf 6912794663) (lf 6912794663)) (lf 3309933))) (node (node (node (lf 11074117765) (lf 107214463942708) (lf 11074117765) (lf 11074117765)) (node (lf 1062944631225090188) (lf 8855301942174068244526) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 1513262256589733904) (lf 1130531064315183192) (lf 1513262256589733904) (lf 1513262256589733904)) (node (lf 141303419363561) (lf 1153022670682914852) (lf 141303419363561) (lf 141303419363561))) (node (node (lf 43432789811215) (lf 6641611572038928285712) (lf 43432789811215) (lf 43432789811215)) (node (lf 101716973625493) (lf 8855446078252865290324) (lf 101716973625493) (lf 101716973625493)) (node (lf 15101272279) (lf 9076545756577952743432) (lf 15101272279) (lf 15101272279)) (node (lf 2072701) (lf 8707908139066776682552) (lf 2072701) (lf 2072701))) (node (node (lf 1237015) (lf 112161863598126) (lf 1237015) (lf 1237015)) (node (lf 1466523) (lf 882790748645785614) (lf 1466523) (lf 1466523)) (node (lf 1153045214564942040) (lf 8781388847497343172622) (lf 1153045214564942040) (lf 1153045214564942040)) (lf 3522875)) (node (node (lf 1351717) (lf 8855220868584682405918) (lf 1351717) (lf 1351717)) (node (lf 1630279) (lf 1071946881670430756) (lf 1630279) (lf 1630279)) (node (lf 1925227) (lf 828752495148040224) (lf 1925227) (lf 1925227)) (lf 3441021))) (node (node (node (lf 9597689991) (lf 112163272900684) (lf 9597689991) (lf 9597689991)) (node (lf 131404458745999) (lf 7527136372163099492404) (lf 131404458745999) (lf 131404458745999)) (node (lf 64327403610133) (lf 1130534364192292972) (lf 64327403610133) (lf 64327403610133)) (node (lf 8389566549) (lf 1153040262869221412) (lf 8389566549) (lf 8389566549))) (node (node (lf 783713206245908618) (lf 7527136352371890192400) (lf 783713206245908618) (lf 783713206245908618)) (node (lf 93696104730989123407855654) (lf 882790748243132424) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 2056413) (lf 1098955282677235724) (lf 2056413) (lf 2056413)) (node (lf 1720439936224313406) (lf 9003056050843736145988) (lf 1720439936224313406) (lf 1720439936224313406))) (node (node (lf 100615985488019) (lf 105565330604086) (lf 100615985488019) (lf 100615985488019)) (node (lf 12685058221) (lf 1130512368053829652) (lf 12685058221) (lf 12685058221)) (node (lf 1892515) (lf 9076770939857856561166) (lf 1892515) (lf 1892515)) (lf 3260743)) (node (node (lf 1035927981531652258) (lf 9298077834343338311710) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 14564237449) (lf 1130531060959739942) (lf 14564237449) (lf 14564237449)) (node (lf 110016382146554406048989228) (lf 882806686598234144) (lf 110016382146554406048989228) (lf 110016382146554406048989228)) (lf 107212048023568)))) (node (node (node (node (lf 1106053) (lf 14228676692) (lf 1106053) (lf 1106053)) (node (lf 466953) (lf 7822284272944942678060) (lf 466953) (lf 466953)) (node (lf 7315496973) (lf 1130537659237564472) (lf 7315496973) (lf 7315496973)) (node (lf 9298240007367613317292) (lf 140751984590880) (lf 9298240007367613317292) (lf 9298240007367613317292))) (node (node (lf 1006739467) (lf 100065222246416) (lf 1006739467) (lf 1006739467)) (node (lf 4362444817) (lf 963870381587415094) (lf 4362444817) (lf 4362444817)) (node (lf 65426915254343) (lf 6124958618387998687240) (lf 65426915254343) (lf 65426915254343)) (node (lf 7986667575) (lf 8560181054193896308774) (lf 7986667575) (lf 7986667575))) (node (node (lf 270353) (lf 8855446040869469945872) (lf 270353) (lf 270353)) (node (lf 3825655861) (lf 1130484879725854732) (lf 3825655861) (lf 3825655861)) (node (lf 15101305037) (lf 1153040261258608652) (lf 15101305037) (lf 15101305037)) (node (lf 3244301) (lf 9076861061328427384936) (lf 3244301) (lf 3244301))) (node (node (lf 972878684649324680) (lf 138552156323916) (lf 972878684649324680) (lf 972878684649324680)) (node (lf 1581121) (lf 90170355646496) (lf 1581121) (lf 1581121)) (node (lf 15906676933) (lf 8560117993903508357140) (lf 15906676933) (lf 15906676933)) (lf 3490139))) (node (node (node (lf 1409359877) (lf 819749701120606252) (lf 1409359877) (lf 1409359877)) (node (lf 3020201997) (lf 8855446056262632734764) (lf 3020201997) (lf 3020201997)) (node (lf 100949364644899552838074382) (lf 1130538759554515012) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 62129856946281) (lf 8707610890496253411364) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 95117487743109) (lf 7822131135164449013776) (lf 95117487743109) (lf 95117487743109)) (node (lf 1482805) (lf 8265096220299510841420) (lf 1482805) (lf 1482805)) (node (lf 9076770979996205891734) (lf 7231862342004387381256) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 7852597337) (lf 8560172056890246201400) (lf 7852597337) (lf 7852597337))) (node (node (lf 1220629) (lf 100067101294636) (lf 1220629) (lf 1220629)) (node (lf 417835) (lf 1130534357749841932) (lf 417835) (lf 417835)) (node (lf 15101321375) (lf 1044913185855111182) (lf 15101321375) (lf 15101321375)) (lf 3162407)) (node (node (lf 8191210140077751713934) (lf 6420241643651337650206) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 1728707) (lf 17181925408) (lf 1728707) (lf 1728707)) (node (lf 15638257831) (lf 8560027923010472411158) (lf 15638257831) (lf 15638257831)) (lf 3309935))) (node (node (node (lf 13221798021) (lf 1008905283517022260) (lf 13221798021) (lf 13221798021)) (node (lf 1433647) (lf 954858784151945262) (lf 1433647) (lf 1433647)) (node (lf 1513271053890715664) (lf 1130537661385048152) (lf 1513271053890715664) (lf 1513271053890715664)) (node (lf 140753663541484) (lf 1153029267752779812) (lf 140753663541484) (lf 140753663541484))) (node (node (lf 81605370723237347941498886) (lf 783705505234534416) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (node (lf 134702859460757) (lf 698134917183275016) (lf 134702859460757) (lf 134702859460757)) (node (lf 15101272277) (lf 1153040260990173192) (lf 15101272277) (lf 15101272277)) (node (lf 1711436585126035516) (lf 8781713129760258621496) (lf 1711436585126035516) (lf 1711436585126035516))) (node (node (lf 10256777031044682629126) (lf 123156980039726) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 2056347) (lf 1130531059349127182) (lf 2056347) (lf 2056347)) (node (lf 843877) (lf 8781397854696597929998) (lf 843877) (lf 843877)) (lf 3506497)) (node (node (lf 810742502000967812) (lf 7822230222052832739358) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 12027736546106338197510) (lf 1130538757407031332) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 15906726091) (lf 1062939679260966944) (lf 15906726091) (lf 15906726091)) (lf 3359103))) (node (node (node (lf 10134610055) (lf 116561319460942) (lf 10134610055) (lf 10134610055)) (node (lf 1071961176664260750) (lf 9298023803242437673012) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 102762089264516544363790356) (lf 1130538762238869612) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 139104664576213) (lf 9076843009546522525732) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 18143082831885) (lf 8265006115321614434320) (lf 18143082831885) (lf 18143082831885)) (node (lf 101717107957927) (lf 972862740790706184) (lf 101717107957927) (lf 101717107957927)) (node (lf 2056415) (lf 8560027917512914272268) (lf 2056415) (lf 2056415)) (node (lf 141303419248833) (lf 8707836089169320017990) (lf 141303419248833) (lf 141303419248833))) (node (node (lf 118208171532423) (lf 117659958689846) (lf 118208171532423) (lf 118208171532423)) (node (lf 1564735) (lf 1130533258775068692) (lf 1564735) (lf 1564735)) (node (lf 1990851) (lf 9076870019049658892302) (lf 1990851) (lf 1990851)) (lf 3457357)) (node (node (lf 319525) (lf 7896161313535881281566) (lf 319525) (lf 319525)) (node (lf 118760544960648) (lf 1130534359494672422) (lf 118760544960648) (lf 118760544960648)) (node (lf 139104127639725) (lf 1098979471933243424) (lf 139104127639725) (lf 139104127639725)) (lf 13087522846)))) (node (node (node (node (lf 1597573) (lf 15033983072) (lf 1597573) (lf 1597573)) (node (lf 1400875) (lf 7822338316140471222316) (lf 1400875) (lf 1400875)) (node (lf 130305886822541) (lf 891820488761327684) (lf 130305886822541) (lf 130305886822541)) (node (lf 62129856700463) (lf 1071986461069115424) (lf 62129856700463) (lf 62129856700463))) (node (node (lf 11476787339) (lf 116557896908816) (lf 11476787339) (lf 11476787339)) (node (lf 925761) (lf 8855446061760190873654) (lf 925761) (lf 925761)) (node (lf 65426780905495) (lf 9002650693891923230728) (lf 65426780905495) (lf 65426780905495)) (node (lf 135805189939383) (lf 9076770953051996094502) (lf 135805189939383) (lf 135805189939383))) (node (node (lf 79724123619464) (lf 98966650126366) (lf 79724123619464) (lf 79724123619464)) (node (lf 466999) (lf 1130494775330652172) (lf 466999) (lf 466999)) (node (lf 16980353229) (lf 1153049057351761932) (lf 16980353229) (lf 16980353229)) (node (lf 3326223) (lf 9076870070726705397868) (lf 3326223) (lf 3326223))) (node (node (lf 1302683) (lf 16107044942) (lf 1302683) (lf 1302683)) (node (lf 141300197728441) (lf 138001057775648) (lf 141300197728441) (lf 141300197728441)) (node (lf 15369543845) (lf 8707908119275567382548) (lf 15369543845) (lf 15369543845)) (lf 3440993))) (node (node (node (lf 4630618117) (lf 107213927071788) (lf 4630618117) (lf 4630618117)) (node (lf 130303739125925) (lf 819750794927980590) (lf 130303739125925) (lf 130303739125925)) (node (lf 7584096335) (lf 1130531063107223622) (lf 7584096335) (lf 7584096335)) (node (lf 7584211049) (lf 7231952429390097743908) (lf 7584211049) (lf 7584211049))) (node (node (lf 774698310208405636) (lf 7084324422609508073488) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 93091568025198314593337364) (lf 9298167931624653324364) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 53332287348821) (lf 9002749773083725561864) (lf 53332287348821) (lf 53332287348821)) (node (lf 1693418338862825560) (lf 9076680890955053170744) (lf 1693418338862825560) (lf 1693418338862825560))) (node (node (lf 1243039680132456452) (lf 116559775957036) (lf 1243039680132456452) (lf 1243039680132456452)) (node (lf 1548459) (lf 140754333827084) (lf 1548459) (lf 1548459)) (node (lf 6510321753) (lf 140747018076174) (lf 6510321753) (lf 6510321753)) (lf 3424565)) (node (node (lf 53330676293649) (lf 7895981169550786134046) (lf 53330676293649) (lf 53330676293649)) (node (lf 11953940561512599404548) (lf 882795697320525860) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 16577781959) (lf 9076536757075279380502) (lf 16577781959) (lf 16577781959)) (lf 3424633))) (node (node (node (lf 2617319431) (lf 878307492667850806) (lf 2617319431) (lf 2617319431)) (node (lf 61026049810471) (lf 1135002771931119662) (lf 61026049810471) (lf 61026049810471)) (node (lf 14295916691) (lf 1130533264412213352) (lf 14295916691) (lf 14295916691)) (node (lf 16577896691) (lf 8781541981979301953572) (lf 16577896691) (lf 16577896691))) (node (node (lf 87420906365063) (lf 6715425569931664982032) (lf 87420906365063) (lf 87420906365063)) (node (lf 9002857885867424759956) (lf 698139315229851656) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 761939) (lf 9076870015751124008968) (lf 761939) (lf 761939)) (node (lf 9445872513900345131196) (lf 9076870042139403075640) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 12282159251) (lf 105565196386356) (lf 12282159251) (lf 12282159251)) (node (lf 4362575917) (lf 1130537656418992142) (lf 4362575917) (lf 4362575917)) (node (lf 1892581) (lf 8560117990604973473806) (lf 1892581) (lf 1892581)) (lf 3195205)) (node (node (lf 8412526040113556504708) (lf 7822239229252087496734) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 1035945575395639430) (lf 1130504672680280102) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 9224444023324234301610) (lf 140748494503968) (lf 9224444023324234301610) (lf 9224444023324234301610)) (lf 3473791))) (node (node (node (lf 13355901063) (lf 138549404860494) (lf 13355901063) (lf 13355901063)) (node (lf 4362461229) (lf 963869282075787316) (lf 4362461229) (lf 4362461229)) (node (lf 117112149942421) (lf 1130538762373087342) (lf 117112149942421) (lf 117112149942421)) (node (lf 139104664461493) (lf 9076870031144286797860) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 1140973577) (lf 7896125277042280857616) (lf 1140973577) (lf 1140973577)) (node (lf 101717107859607) (lf 1062934733338279944) (lf 101717107859607) (lf 101717107859607)) (node (lf 1728667) (lf 7231952416195958210572) (lf 1728667) (lf 1728667)) (node (lf 1157563658807279808) (lf 9076870049835984470086) (lf 1157563658807279808) (lf 1157563658807279808))) (node (node (lf 12416376981) (lf 112163071557696) (lf 12416376981) (lf 12416376981)) (node (lf 4228309039) (lf 747682760361295894) (lf 4228309039) (lf 4228309039)) (node (lf 1876069) (lf 738671705165398036) (lf 1876069) (lf 1876069)) (lf 3244369)) (node (node (lf 466983) (lf 7084333445201925619756) (lf 466983) (lf 466983)) (node (lf 127557845942408) (lf 140754334040102) (lf 127557845942408) (lf 127557845942408)) (node (lf 139104396091597) (lf 1071964470836232224) (lf 139104396091597) (lf 139104396091597)) (lf 13087653934)))) (node (node (node (node (lf 1597575) (lf 16913031292) (lf 1597575) (lf 1597575)) (node (lf 15772000427) (lf 963864884029276204) (lf 15772000427) (lf 15772000427)) (node (lf 1062970472097464460) (lf 1044942876092203076) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 132507192058031) (lf 140753461166112) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 1155085) (lf 138548129792016) (lf 1155085) (lf 1155085)) (node (lf 3691421747) (lf 963875879145553984) (lf 3691421747) (lf 3691421747)) (node (lf 135804250415303) (lf 747672307484590088) (lf 135804250415303) (lf 135804250415303)) (node (lf 1112522164304265398) (lf 1153049059096592422) (lf 1112522164304265398) (lf 1112522164304265398))) (node (node (lf 1543675923) (lf 10603839518) (lf 1543675923) (lf 1543675923)) (node (lf 106115288719541) (lf 1130511268005314572) (lf 106115288719541) (lf 106115288719541)) (node (lf 794719) (lf 1153056753933271052) (lf 794719) (lf 794719)) (node (lf 3359007) (lf 1153056760509939822) (lf 3359007) (lf 3359007))) (node (node (lf 18144022421519) (lf 131955623329876) (lf 18144022421519) (lf 18144022421519)) (node (lf 140750441922744) (lf 127553751547936) (lf 140750441922744) (lf 140750441922744)) (node (lf 7047274567) (lf 972859988789952534) (lf 7047274567) (lf 7047274567)) (lf 3162467))) (node (node (node (lf 10000343173) (lf 819750800632234030) (lf 10000343173) (lf 10000343173)) (node (lf 130303739076749) (lf 864786791201767470) (lf 130303739076749) (lf 130303739076749)) (node (lf 6510190609) (lf 1098987171132375110) (lf 6510190609) (lf 6510190609)) (node (lf 925805) (lf 8707691955289546227748) (lf 925805) (lf 925805))) (node (node (lf 918828891648401540) (lf 7895981161854204739600) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 99517816152213) (lf 1008923970718318670) (lf 99517816152213) (lf 99517816152213)) (node (lf 1549291054346977364) (lf 7969741112153366380552) (lf 1549291054346977364) (lf 1549291054346977364)) (node (lf 1693417238545760312) (lf 8560262128882793775160) (lf 1693417238545760312) (lf 1693417238545760312))) (node (node (lf 12147925125) (lf 138550008840236) (lf 12147925125) (lf 12147925125)) (node (lf 1564843) (lf 747682759824424974) (lf 1564843) (lf 1564843)) (node (lf 141302345490649) (lf 7305649321597894688782) (lf 141302345490649) (lf 141302345490649)) (lf 3522871)) (node (node (lf 1351843) (lf 7084333437505344225310) (lf 1351843) (lf 1351843)) (node (lf 15369674949) (lf 1044925283906158628) (lf 15369674949) (lf 15369674949)) (node (lf 925801) (lf 9076843001849941131286) (lf 925801) (lf 925801)) (lf 3219847))) (node (node (node (lf 4764852231) (lf 954870336271843392) (lf 4764852231) (lf 4764852231)) (node (lf 131403384971431) (lf 8855446057362144362542) (lf 131403384971431) (lf 131403384971431)) (node (lf 1744981) (lf 1108013062084804712) (lf 1744981) (lf 1744981)) (node (lf 16309182643) (lf 8707836070477622345764) (lf 16309182643) (lf 16309182643))) (node (node (lf 96217938911367) (lf 9297969740255699828752) (lf 96217938911367) (lf 96217938911367)) (node (lf 1499191) (lf 747682759421771784) (lf 1499191) (lf 1499191)) (node (lf 12765570287955020955674) (lf 9076473701182937939980) (lf 12765570287955020955674) (lf 12765570287955020955674)) (node (lf 210014640652382) (lf 8560262135479863541828) (lf 210014640652382) (lf 210014640652382))) (node (node (lf 14429708439) (lf 117659824472116) (lf 14429708439) (lf 14429708439)) (node (lf 8389107757) (lf 747682760227078164) (lf 8389107757) (lf 8389107757)) (node (lf 1876131) (lf 7969876223440722624526) (lf 1876131) (lf 1876131)) (lf 3342661)) (node (node (lf 100617059360903) (lf 864777995108745246) (lf 100617059360903) (lf 100617059360903)) (node (lf 15638143175) (lf 1130512369261789222) (lf 15638143175) (lf 15638143175)) (node (lf 68727060930605) (lf 1071947978161569824) (lf 68727060930605) (lf 68727060930605)) (lf 13087408144))) (node (node (node (lf 1188959098322862084) (lf 1135023667417153620) (lf 1188959098322862084) (lf 1188959098322862084)) (node (lf 385041) (lf 8855446060660679245876) (lf 385041) (lf 385041)) (node (lf 134704470204565) (lf 5239505895649074839560) (lf 134704470204565) (lf 134704470204565)) (node (lf 1135041812513849524) (lf 7231952430489609371686) (lf 1135041812513849524) (lf 1135041812513849524))) (node (node (lf 1140957193) (lf 954842291477528592) (lf 1140957193) (lf 1140957193)) (node (lf 7010591510958326464662) (lf 1130537656016338952) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1810525) (lf 8781478918390379118604) (lf 1810525) (lf 1810525)) (node (lf 3449251) (lf 8781713147352444665944) (lf 3449251) (lf 3449251))) (node (node (lf 14564139159) (lf 123158187999296) (lf 14564139159) (lf 14564139159)) (node (lf 516143) (lf 891797948437413910) (lf 516143) (lf 516143)) (node (lf 7315693637) (lf 1107966880112705556) (lf 7315693637) (lf 7315693637)) (lf 3424597)) (node (node (lf 7046897703) (lf 7895990184446622285868) (lf 7046897703) (lf 7046897703)) (node (lf 15772262603) (lf 1130512370469748792) (lf 15772262603) (lf 15772262603)) (node (lf 139104127590573) (lf 1062958370958917664) (lf 139104127590573) (lf 139104127590573)) (lf 13087719478))))) (node (node (node (node (node (lf 286725) (lf 1335374) (lf 286725) (lf 286725)) (node (lf 3825508361) (lf 9297969755648862617644) (lf 3825508361) (lf 3825508361)) (node (lf 5167996997) (lf 1130533261190987832) (lf 5167996997) (lf 5167996997)) (node (lf 8855504637150434525356) (lf 1062968266563715104) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 9731907717) (lf 94567664025616) (lf 9731907717) (lf 9731907717)) (node (lf 532525) (lf 8855301946572114755638) (lf 532525) (lf 532525)) (node (lf 9003002017000365523092) (lf 9076428662987640897544) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 974935) (lf 7305793449980110340134) (lf 974935) (lf 974935))) (node (node (lf 2214731785) (lf 9298113855443775946768) (lf 2214731785) (lf 2214731785)) (node (lf 9076653868811560468630) (lf 698136016963354636) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 8389369941) (lf 8707836057283482812428) (lf 8389369941) (lf 8389369941)) (node (lf 3227913) (lf 1153055659521900632) (lf 3227913) (lf 3227913))) (node (node (lf 101165137297544) (lf 117661435084876) (lf 101165137297544) (lf 101165137297544)) (node (lf 12819292335) (lf 1071941933532561430) (lf 12819292335) (lf 12819292335)) (node (lf 15638241477) (lf 9002749779680795328532) (lf 15638241477) (lf 15638241477)) (lf 3277145))) (node (node (node (lf 7158066364012550996100) (lf 1008913529518686238) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 1417261) (lf 9298113870836938735660) (lf 1417261) (lf 1417261)) (node (lf 5302181903) (lf 1130534361507938372) (lf 5302181903) (lf 5302181903)) (node (lf 131957436235950) (lf 7305658340891777351716) (lf 131957436235950) (lf 131957436235950))) (node (node (lf 95117487743115) (lf 7084261372214724771856) (lf 95117487743115) (lf 95117487743115)) (node (lf 16308953267) (lf 8855401031261475225664) (lf 16308953267) (lf 16308953267)) (node (lf 9076798002144061571270) (lf 1107960283042938888) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 7986815065) (lf 1153056755678101542) (lf 7986815065) (lf 7986815065))) (node (node (lf 14161207443) (lf 138549069316126) (lf 14161207443) (lf 14161207443)) (node (lf 516157) (lf 1130531059214909452) (lf 516157) (lf 516157)) (node (lf 6375989279) (lf 747675606019473422) (lf 6375989279) (lf 6375989279)) (lf 3211553)) (node (node (lf 999886538786652302) (lf 131956428636256) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 1614019) (lf 135250333057056) (lf 1614019) (lf 1614019)) (node (lf 16040927463) (lf 7231862349700968775702) (lf 16040927463) (lf 16040927463)) (lf 3162479))) (node (node (node (lf 13221601413) (lf 954862087988478004) (lf 13221601413) (lf 13221601413)) (node (lf 1062952877763674252) (lf 918829986730311726) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 1513271052682756112) (lf 1062968269717995608) (lf 1513271052682756112) (lf 1513271052682756112)) (node (lf 141303419347177) (lf 7305793448880598712356) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 43433863553039) (lf 6715398548333900709904) (lf 43433863553039) (lf 43433863553039)) (node (lf 134702591025317) (lf 9298167936022699835476) (lf 134702591025317) (lf 134702591025317)) (node (lf 15101272279) (lf 1153012773199069192) (lf 15101272279) (lf 15101272279)) (node (lf 1711436585663037532) (lf 8781695115361749106744) (lf 1711436585663037532) (lf 1711436585663037532))) (node (node (lf 47830836371463) (lf 11677581358) (lf 47830836371463) (lf 47830836371463)) (node (lf 2056371) (lf 1130511268139532302) (lf 2056371) (lf 2056371)) (node (lf 140752589668572) (lf 9002749776382260445198) (lf 140752589668572) (lf 140752589668572)) (lf 3350935)) (node (node (lf 3557138469) (lf 9297942726354516951070) (lf 3557138469) (lf 3557138469)) (node (lf 47834057990151) (lf 1130534359360454692) (lf 47834057990151) (lf 47834057990151)) (node (lf 7449976939) (lf 891802890870751264) (lf 7449976939) (lf 7449976939)) (lf 3473789))) (node (node (node (lf 10134560903) (lf 963882483530252364) (lf 10134560903) (lf 10134560903)) (node (lf 855780147877691534) (lf 864790089736650804) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 64327672045589) (lf 1099008061853302892) (lf 64327672045589) (lf 64327672045589)) (node (lf 8389566517) (lf 8707908128071660404772) (lf 8389566517) (lf 8389566517))) (node (node (lf 783713206245908614) (lf 864770298527350800) (lf 783713206245908614) (lf 783713206245908614)) (node (lf 93696104730989123407855638) (lf 1130511267736879112) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1810587) (lf 1107962482066194444) (lf 1810587) (lf 1810587)) (node (lf 141304224686305) (lf 9076843027138708570180) (lf 141304224686305) (lf 141304224686305))) (node (node (lf 118208171532435) (lf 112162400469046) (lf 118208171532435) (lf 118208171532435)) (node (lf 16980091061) (lf 1044920335634071572) (lf 16980091061) (lf 16980091061)) (node (lf 1990891) (lf 9003056021156922195982) (lf 1990891) (lf 1990891)) (lf 3293511)) (node (node (lf 1035923583015338118) (lf 1008893184392675358) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 15637979273) (lf 1062940781927301158) (lf 15637979273) (lf 15637979273)) (node (lf 132507057873101) (lf 972878680487821344) (lf 132507057873101) (lf 132507057873101)) (lf 954870333050617872)))) (node (node (node (node (lf 1138821) (lf 14362632278) (lf 1138821) (lf 1138821)) (node (lf 860217) (lf 7896071249239915102252) (lf 860217) (lf 860217)) (node (lf 59928551661581) (lf 1130538758749208632) (lf 59928551661581) (lf 59928551661581)) (node (lf 1957999) (lf 1062977062656868384) (lf 1957999) (lf 1957999))) (node (node (lf 9597722763) (lf 105562780467216) (lf 9597722763) (lf 9597722763)) (node (lf 7583834157) (lf 1080963973643878454) (lf 7583834157) (lf 7583834157)) (node (lf 48934106488855) (lf 6789041405042750504968) (lf 48934106488855) (lf 48934106488855)) (node (lf 7986798679) (lf 9076689888258703278118) (lf 7986798679) (lf 7986798679))) (node (node (lf 79724190736521) (lf 9298239956233342550032) (lf 79724190736521) (lf 79724190736521)) (node (lf 3825655861) (lf 85221546655756) (lf 3825655861) (lf 3825655861)) (node (lf 16980386013) (lf 8707908114877520871436) (lf 16980386013) (lf 16980386013)) (node (lf 3162383) (lf 9076870068527682142312) (lf 3162383) (lf 3162383))) (node (node (lf 118759605059720) (lf 14227767374) (lf 118759605059720) (lf 118759605059720)) (node (lf 4362543137) (lf 137999715434528) (lf 4362543137) (lf 4362543137)) (node (lf 15906676901) (lf 8707691946493453205524) (lf 15906676901) (lf 15906676901)) (lf 3318163))) (node (node (node (lf 2483101701) (lf 918828892922937388) (lf 2483101701) (lf 2483101701)) (node (lf 7315234853) (lf 9298167914032467279916) (lf 7315234853) (lf 7315234853)) (node (lf 6510207053) (lf 140754334285892) (lf 6510207053) (lf 6510207053)) (node (lf 7584211053) (lf 9002758795676143108132) (lf 7584211053) (lf 7584211053))) (node (node (lf 112709673787525) (lf 8855148803294062952464) (lf 112709673787525) (lf 112709673787525)) (node (lf 64325255864357) (lf 8855392030659290234956) (lf 64325255864357) (lf 64325255864357)) (node (lf 9076798002144061472918) (lf 7969732104954111623176) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 7852597305) (lf 8707746009480191049784) (lf 7852597305) (lf 7852597305))) (node (node (lf 46732801122323) (lf 105564659515436) (lf 46732801122323) (lf 46732801122323)) (node (lf 11584834534455200006170) (lf 1130537656284774412) (lf 11584834534455200006170) (lf 11584834534455200006170)) (node (lf 14967038111) (lf 1071934784021987342) (lf 14967038111) (lf 14967038111)) (lf 3457327)) (node (node (lf 35736342749201) (lf 6715389548831227346974) (lf 35736342749201) (lf 35736342749201)) (node (lf 1613893) (lf 747687708499165220) (lf 1613893) (lf 1613893)) (node (lf 16577847527) (lf 8707601875600417259542) (lf 16577847527) (lf 16577847527)) (lf 3482023))) (node (node (node (lf 7231862348606289805445) (lf 1080962877555081268) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 3154436111) (lf 963865983540903982) (lf 3154436111) (lf 3154436111)) (node (lf 1728595) (lf 1108004263508508699) (lf 1728595) (lf 1728595)) (node (lf 140753663541480) (lf 7969885242734605287460) (lf 140753663541480) (lf 140753663541480))) (node (node (lf 81605370723245044590043142) (lf 7822203192758487072784) (lf 81605370723245044590043142) (lf 81605370723245044590043142)) (node (lf 134702322458773) (lf 1130480481410842632) (lf 134702322458773) (lf 134702322458773)) (node (lf 1777877) (lf 8707908112678497615880) (lf 1777877) (lf 1777877)) (node (lf 141304224719085) (lf 9003074058645175894072) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 10256777044238822162438) (lf 131953073193006) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 9224227824150015983770) (lf 1062934733740933134) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 876645) (lf 1153012773601722382) (lf 876645) (lf 876645)) (lf 3522881)) (node (node (lf 1026919682631049378) (lf 8264952079822667284510) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 12027736550504384708614) (lf 140748495478820) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 15906726059) (lf 1071946878649925664) (lf 15906726059) (lf 15906726059)) (lf 3383707))) (node (node (node (lf 11208351879) (lf 117660831105102) (lf 11208351879) (lf 11208351879)) (node (lf 1071961176664227982) (lf 7822338320538517733428) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 102762974726248130400632852) (lf 140754334613612) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 139104664576181) (lf 1153049058962374692) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 1140973581) (lf 9298023783451228373008) (lf 1140973581) (lf 1140973581)) (node (lf 101717107957911) (lf 1130522262853320712) (lf 101717107957911) (lf 101717107957911)) (node (lf 1826971) (lf 8560036924712169029644) (lf 1826971) (lf 1826971)) (node (lf 141304157569248) (lf 9002983994349209714758) (lf 141304157569248) (lf 141304157569248))) (node (node (lf 118209782210711) (lf 123157516910646) (lf 118209782210711) (lf 118209782210711)) (node (lf 4362592311) (lf 1071941933398343700) (lf 4362592311) (lf 4362592311)) (node (lf 1990819) (lf 1153052356020912142) (lf 1990819) (lf 1990819)) (lf 3457359)) (node (node (lf 3825524773) (lf 9298113863140357341214) (lf 3825524773) (lf 3825524773)) (node (lf 127556637982856) (lf 1130537658029604902) (lf 127556637982856) (lf 127556637982856)) (node (lf 130307900154029) (lf 1107986671322202144) (lf 130307900154029) (lf 130307900154029)) (lf 11544059948)))) (node (node (node (node (lf 1138823) (lf 16107462768) (lf 1138823) (lf 1138823)) (node (lf 3154485291) (lf 8265060173910305767468) (lf 3154485291) (lf 3154485291)) (node (lf 1062970472097464516) (lf 1130512371275055172) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 7449731119) (lf 1099008059235991584) (lf 7449731119) (lf 7449731119))) (node (node (lf 13624270987) (lf 117657408552976) (lf 13624270987) (lf 13624270987)) (node (lf 925713) (lf 918839882334961728) (lf 925713) (lf 925713)) (node (lf 103367511432038939215151174) (lf 9076437670186895654920) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 135805928259798) (lf 8707908129171172032550) (lf 135805928259798) (lf 135805928259798))) (node (node (lf 9731948684) (lf 100066161770526) (lf 9731948684) (lf 9731948684)) (node (lf 4362543157) (lf 828747552983023628) (lf 4362543157) (lf 4362543157)) (node (lf 1826911) (lf 9003074034455920082956) (lf 1826911) (lf 1826911)) (node (lf 3195157) (lf 9076897092324469669996) (lf 3195157) (lf 3195157))) (node (node (lf 1269907) (lf 16912449614) (lf 1269907) (lf 1269907)) (node (lf 106115624304824) (lf 107762541953056) (lf 106115624304824) (lf 106115624304824)) (node (lf 9003074085041038983332) (lf 9076861015148939018260) (lf 9003074085041038983332) (lf 9003074085041038983332)) (lf 3490145))) (node (node (node (lf 4630683653) (lf 1008913530458210348) (lf 4630683653) (lf 4630683653)) (node (lf 130303739125901) (lf 7896026214343152943150) (lf 130303739125901) (lf 130303739125901)) (node (lf 6510206993) (lf 1062958374113345606) (lf 6510206993) (lf 6510206993)) (node (lf 925807) (lf 7305739405685070168100) (lf 925807) (lf 925807))) (node (node (lf 918813498284261508) (lf 7527046280379342618640) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 93091568025198314593222676) (lf 963886874261880910) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 5973401685) (lf 9076536749378697986056) (lf 5973401685) (lf 5973401685)) (node (lf 1693418338862825528) (lf 7969885253729721565240) (lf 1693418338862825528) (lf 1693418338862825528))) (node (node (lf 12147925139) (lf 117659287601196) (lf 12147925139) (lf 12147925139)) (node (lf 1548443) (lf 1130485979371716622) (lf 1548443) (lf 1548443)) (node (lf 6510321697) (lf 6125057700878335901710) (lf 6510321697) (lf 6510321697)) (lf 3359031)) (node (node (lf 1297071879269629968) (lf 8855211861385427648542) (lf 1297071879269629968) (lf 1297071879269629968)) (node (lf 11953940565910645915652) (lf 891802896575283236) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 16577781927) (lf 9076545764274534137878) (lf 16577781927) (lf 16577781927)) (lf 3449251))) (node (node (node (lf 4764803079) (lf 963877534855512118) (lf 4764803079) (lf 4764803079)) (node (lf 61026049777679) (lf 8265096203806836424750) (lf 61026049777679) (lf 61026049777679)) (node (lf 16309215443) (lf 1071984265065775208) (lf 16309215443) (lf 16309215443)) (node (lf 16443662515) (lf 9002902910864219226148) (lf 16443662515) (lf 16443662515))) (node (node (lf 96216999387271) (lf 7084360451406527102992) (lf 96216999387271) (lf 96216999387271)) (node (lf 9002839869819446395028) (lf 698140414741495816) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 761931) (lf 9076897037348888281096) (lf 761931) (lf 761931)) (node (lf 9445872513900345000124) (lf 9076897063737167347768) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 14429642899) (lf 112162266251316) (lf 14429642899) (lf 14429642899)) (node (lf 8389140541) (lf 1130538755930636302) (lf 8389140541) (lf 8389140541)) (node (lf 1925349) (lf 8781478919489890746382) (lf 1925349) (lf 1925349)) (lf 3227973)) (node (node (lf 1368103) (lf 7896026205547059920926) (lf 1368103) (lf 1368103)) (node (lf 14564253893) (lf 882796796832153638) (lf 14564253893) (lf 14564253893)) (node (lf 1941613) (lf 828753594659684384) (lf 1941613) (lf 1941613)) (lf 3506559))) (node (node (node (lf 13356032135) (lf 138551552344142) (lf 13356032135) (lf 13356032135)) (node (lf 3154485265) (lf 1008905279020580916) (lf 3154485265) (lf 3154485265)) (node (lf 134704738771141) (lf 140754334629998) (lf 134704738771141) (lf 134704738771141)) (node (lf 139104664330421) (lf 9076897052742051069988) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 2214731791) (lf 8265060158517142978576) (lf 2214731791) (lf 2214731791)) (node (lf 135802102669479) (lf 1130533257969762312) (lf 135802102669479) (lf 135802102669479)) (node (lf 2056395) (lf 7969822179145682452492) (lf 2056395) (lf 2056395)) (node (lf 141303352131776) (lf 8707908156658962727000) (lf 141303352131776) (lf 141303352131776))) (node (node (lf 14563860629) (lf 12885540928) (lf 14563860629) (lf 14563860629)) (node (lf 4228309023) (lf 1130494776001740822) (lf 4228309023) (lf 4228309023)) (node (lf 7315726437) (lf 882786895388737556) (lf 7315726437) (lf 7315726437)) (lf 3342673)) (node (node (lf 319497) (lf 7527055302971760164908) (lf 319497) (lf 319497)) (node (lf 1663051) (lf 882806692436803640) (lf 1663051) (lf 1663051)) (node (lf 139104396091565) (lf 1098986069003108384) (lf 139104396091565) (lf 139104396091565)) (lf 12080930868)))) (node (node (node (node (lf 1204363) (lf 864780749256523806) (lf 1204363) (lf 1204363)) (node (lf 11745452171) (lf 1008900880974069804) (lf 11745452171) (lf 11745452171)) (node (lf 8707854107422429315212) (lf 1130531062973005892) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 131957436268774) (lf 1108019656671526944) (lf 131957436268774) (lf 131957436268774))) (node (node (lf 42334217707533) (lf 6346391609265000529936) (lf 42334217707533) (lf 42334217707533)) (node (lf 12282405043) (lf 1080969471202017344) (lf 12282405043) (lf 12282405043)) (node (lf 119311441649815) (lf 828737101985218568) (lf 119311441649815) (lf 119311441649815)) (node (lf 135805122822326) (lf 9076861025044543668262) (lf 135805122822326) (lf 135805122822326))) (node (node (lf 10134659219) (lf 116558836432926) (lf 10134659219) (lf 10134659219)) (node (lf 12416639157) (lf 891797947766325260) (lf 12416639157) (lf 12416639157)) (node (lf 6510338079) (lf 6051198666989325418510) (lf 6510338079) (lf 6510338079)) (lf 3408159)) (node (node (lf 86441664369572614550798358) (lf 138552693194836) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 140750441906360) (lf 138004279394336) (lf 140750441906360) (lf 140750441906360)) (node (lf 7047274535) (lf 1098960780235374614) (lf 7047274535) (lf 7047274535)) (lf 3195235))) (node (node (node (lf 11074084997) (lf 918841538044854318) (lf 11074084997) (lf 11074084997)) (node (lf 130304812884109) (lf 7822284274044454305838) (lf 130304812884109) (lf 130304812884109)) (node (lf 7583932433) (lf 1130537660177088582) (lf 7583932433) (lf 7583932433)) (node (lf 925801) (lf 8781478931584518651940) (lf 925801) (lf 925801))) (node (node (lf 1171471) (lf 8264916043329066860560) (lf 1171471) (lf 1171471)) (node (lf 134702322573477) (lf 1080981565829988430) (lf 134702322573477) (lf 134702322573477)) (node (lf 123709622509781) (lf 8560036922513145774088) (lf 123709622509781) (lf 123709622509781)) (node (lf 2072827) (lf 8707836081472738623544) (lf 2072827) (lf 2072827))) (node (node (lf 14295408773) (lf 98967723868206) (lf 14295408773) (lf 14295408773)) (node (lf 1564827) (lf 1130494775464869902) (lf 1564827) (lf 1564827)) (node (lf 141302345474265) (lf 7969732108252646506510) (lf 141302345474265) (lf 141302345474265)) (lf 3359035)) (node (node (lf 1368227) (lf 7527055295275178770462) (lf 1368227) (lf 1368227)) (node (lf 14295801989) (lf 1130531060825522212) (lf 14295801989) (lf 14295801989)) (node (lf 16175145191) (lf 9076861016248450646038) (lf 16175145191) (lf 16175145191)) (lf 3375485))) (node (node (node (lf 2617434119) (lf 963877535526600768) (lf 2617434119) (lf 2617434119)) (node (lf 105015105872015) (lf 7084369478396991160372) (lf 105015105872015) (lf 105015105872015)) (node (lf 46734814781461) (lf 1130538761970434152) (lf 46734814781461) (lf 46734814781461)) (node (lf 9224480056519836713138) (lf 8781623046772594769956) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 6420178585566483398790) (lf 7084369458605781860368) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 31339772698647) (lf 1130494775062216712) (lf 31339772698647) (lf 31339772698647)) (node (lf 1827037) (lf 738667307118886924) (lf 1827037) (lf 1827037)) (node (lf 210014640652350) (lf 8707836088069808390212) (lf 210014640652350) (lf 210014640652350))) (node (node (lf 12282159239) (lf 123157382692916) (lf 12282159239) (lf 12282159239)) (node (lf 12953559221) (lf 1130494775867523092) (lf 12953559221) (lf 12953559221)) (node (lf 1925351) (lf 8560262105793049591822) (lf 1925351) (lf 1925351)) (lf 3162439)) (node (node (lf 127005875364007) (lf 7822284265248361283614) (lf 127005875364007) (lf 127005875364007)) (node (lf 14564253833) (lf 972868789379727398) (lf 14564253833) (lf 14564253833)) (node (lf 62129722466349) (lf 1098969576328445984) (lf 62129722466349) (lf 62129722466349)) (lf 878301992559493136))) (node (node (node (lf 9731907719) (lf 1135024766928781398) (lf 9731907719) (lf 9731907719)) (node (lf 925743) (lf 9298167918430513791028) (lf 925743) (lf 925743)) (node (lf 9003002018649834406084) (lf 630578716770140168) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 1103514964915290292) (lf 8560118003799113007142) (lf 1103514964915290292) (lf 1103514964915290292))) (node (node (lf 1140957193) (lf 963849490866487312) (lf 1140957193) (lf 1140957193)) (node (lf 9076653869361651925158) (lf 1107970729612066824) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 6510321749) (lf 9002839847275296391180) (lf 6510321749) (lf 6510321749)) (node (lf 3482023) (lf 9003074076237361938520) (lf 3482023) (lf 3482023))) (node (node (lf 12416360585) (lf 131954281152576) (lf 12416360585) (lf 12416360585)) (node (lf 516127) (lf 1130512368188047382) (lf 516127) (lf 516127)) (node (lf 7852564549) (lf 140747420729364) (lf 7852564549) (lf 7852564549)) (lf 3359063)) (node (node (lf 7046750217) (lf 8855220876281263800364) (lf 7046750217) (lf 7046750217)) (node (lf 13758980235) (lf 1130522266074546232) (lf 13758980235) (lf 13758980235)) (node (lf 130307497500845) (lf 1071965570347876384) (lf 130307497500845) (lf 130307497500845)) (lf 12886237248))))))
set_option maxRecDepth 524288 in
private def p30820 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1d8a837c58520db16a42e1506b8b8615cc110861b04d941a619a8266a0cf0e0417e8333072d419601b8463023a0edc0a787530e331eec38c50638b8e1792830c58707d9417e08e814ea0bb158c2b280268f3f0bbc1a744a1894213ea2a9c7bd0f3e154a82dc1bf03d11d563aa807ca0b31d9c30c878f0f59415e79e834ea0ab094430c505385ee07a2828c6411f5940fe81f8602a09f195436786789fdb08841a747559fda1d52826c6550d2d412e2d68fc0a093169c31450478c8a170a822c3a30b4612341e7504389d6105a820c5670c5140fe2b38678895f0e842bf8461076d12b625684e9095d40f6261903b88a612aa81cc6550b2215ca81bc463076d05361d183cf029a0b6c3b243058b4612541e7430386060cec18250358f621c4216dc7ab0e350b5e16d833305ad40ce2858f878a56150a6bfc0771f0d281e0ae852f095528065038a6d06ba2802503c35706a60d5450342b19c4237541588d7ea06306f402281cc8d07142c33ec4cb0a85183634185590cf9182630685570c1140be28786e70a8d40b63338669154940ae378854883ab16540ea447588ea13ea814c08f0169409e32a867aa04b19542c8867aa04718a432550218a1e1bc20f5c389071607aa6b3c38705f9357e6af8d66a033406c67b901919f1407e2ab86209acf354c6aa86ad1ab1357e6af86b30d5e358a6afcd5f0d62359a80ec58d082a18327b9c58d1ee5406e80d8d090d5e341280dc6b30d62344280cc6ad19fd405e32a8f62a02b023c0715013811e037a34fc6bf0de51a6e34d85610d3d40462db81eaa01f0e0c7d0454b874e142c28683c28a93152c26f85488e8b1f6419787510e890b9e17387d30e731edc39c500d8a5a150a805c08f016d40260cc80b6a00f023c07050058382086c01350038b4e187a800c383072d3ffe00d85729ffb16941e6c3a307993fee7fd86af0d5a3b0a7fdced70d663c127fcc3a300c60f3a7fbc29f069d3fd635286a31d793fce0df85b30ae53fc62d9806903cd3fbe12788cc91b73fbc46e866511b53fbe3338669120d3fb63de87048f9b3f843b8475f8ebe1eec38147798f9a1f3c3bc4cc583f208446624feb8032007c0704fe98432099a7f3c46b0f8a1df63db877c8cb315cc360865909f51f062d385c28df71f0437d87930a751ed63e286b90dfb1bf43da4fe586ae1b227f1c5030d8d0ed61d083b487930e8c1e44fe18f761d7a7efcfdf1bb607b46e54fdf840a07e46e14fdd89ce13e420c4fdb86b61b227ebcfd70c86162c36786ef1ed2132c33c4fd78c86162c36786050c061bc437783610a1a3f5c2a1823709da13bc3128f691e7a3d7c33d82bb069d2e6e5d38b9b0d4e2e727ecc3a10af20ed27ebc6f106c218947b48f3d1ebe086433d82c704813f5608280fb19b53f4e33b86d6817b057429781ac817302e400780bc8e5b0e243964fd18a220ee420c4fcf83260dec06481a08cdb19cc33685729f9b1a1c36e4fcb86ba1784366474d8f2e1e643a641a9832a06a27e4c4990e431e0439046d98a2a1b627e3c6bf0dae1b6432a858b0ae5028620580a0873f06f401f8593058e074a1cec39f06620e721eac07507a93f163718fc39e5a1e421eac3a9094a16d41ea4fc1837e0bd40f44fbf860212ac14f845302853ef62d681e89f7716142e14fb9854e0d3a7dbc29f05fd3ed61d381bd009a009a7d9c45309f5104e2c6841307851c5e3de87168f4f1eec3d34b5196a62d4427d475b8f1e1d6a7c0c121069d026e0cc809a8f0f1eac3c3471d9f021c727d8c5b10b7209a2340c2bf0b26195c3404fa79f4e1c727d7c60f04d93eb62e5861e9f5716dc0f44fa9837e07aa7d3c7cf0f213e9609c813f004d3e8e2b3867a9f4308641364f9f8a2212027cec3a907a93e6e1d485b907a93e660df85b903d53e5e2fc841a9f2b1d5c386c7b10e193e4e1b1839a8f471ec43d14f918a1e26327c7c6550cf13e3628684189f171afc36c4f898f7a1d527c3c5b903d11dfe3d187b10ead1dbe3e7877e8dff1bfc3b74f859e6e1e4a7c1c77f1f031f3c3df47838f321e0a3c0c6fd0f011cee3c187990e753dfe28a841e9efb0d847ac4f7b8eaa1ef43c24f7982ba063a7bbc195033203827bac66706b61b2a7b9c5cb0c091cc63e687cf0e613dc610c82689edf155434c4f6d9eda1ab43578de69edb37a43588e049ed737b470486b31c213da62b085670c3d3d9e2aa85570c3d3d962928f3e9ec716bc34c4f619e5a1efa7afc361072d3ca61918f289ebb0c1c1a182709eb707040e1834e9eaf3d5c1c84f598432091a7abcf250dc53d5635286a31bcd3d4e35f83690c021b6a7a8c6a30d4238127a7c36f0f393d0e7a183908e671f0c3994f4d87560eb427d4f4b88a212627a4c0b3039209227a3c29f1e8b08641b2834e9e873cdc3a5479d853a0b9a3a7c14103211cb60ca815b0351189e3dd872c8c2b032430a46258c4a157c31346158c2a34ba073c0c51e610396072801701cd1c06380874e8df31be43ce85528e5f1ebc3974f418a521b8a79fc6110dc53cf61c186f09e77047c01341ab832a06aa79cc45309053cde3e187c09e6b1d24799c7cf0e393cc629381930c220dfc37181a11e5f1f5c391c7990e453cb63e787cc9e570ccc17f4f2986be0e5a793c36504853c963e687cf0e913c8e0c9851f06e2067a790c3fd082d3c7e2ea834909f5) (ReplayFast.packedGroup 6 0x16e07d808b00b611140c2817902fe05341f083e70e52109c84c8763206a436c84c87630eea1d847c484271ae51ca607d8da9215a393c6e38d811c8e06742318037112639543e68e5308120ecc85a87288f9b169c8284729889a0ecc14a87570e5206e20a6c44502fe05e404587cd029a36123e6c445030a1f340fc8e5a8f9b11140bc82570f9a07e4725444581f61ec41f483e107ce4274213909921a61d8c3ba844521da14e40fa8e38a1db07d46e24445888a112c204862b03ea18dc71e87bd1c7d436e6e48dab049e43560ce80cea1a707d471a50d18d521abc6d3d0d11a9135ce877844b0c5623fc24790c11ae616a46d385c29b6b117401b83b69b6736cc6da50cd9c5643b471450afa15e3942855c4091fb1361e213808b1b0e3616045805d084e42643b282db1b0a06040c290ab1b5a42946c18e3b023a0b7c0a550ab912603e486d4d859b0a3722844ce2707be38a26c4cd8907be43526c4ce4f07b639222cfc17b02f242aa12bc4b3075e0fac035859f0116095c6c3cd851b85167e21490cd1f3a1a9c2da859e84af022c25983af07d6095c6e58d8581f2224a12bcd8501f2095a6c2c6ad0d4e374c8698dd084af1ab435386b300b614e42de844b0ee61dc47c4870f1e8e36140bf8f4f1c82428c3bb80cf04ae38fa6c2c05b1ae6361c6c4819d0eee033c12b8d848b3f16c473a414da1321d9416d87630eea0f142cf805d084e12cc0a686a70e2a03e46cc90b11aea374c844905e8e2b43bc38a414d9b5a42946c1848f023a0532877c4b911fd43b63598e22a1d7372c3598dc48f9b0f6c7288dc70d4e1ab407c8e591cae1ddc72a808b112511167fe87cd088943a623183b2814300dc07c808d0141439e2c185c2a1cb1dd42264db39b621ddc6d950e38b1a0f0a870c4291f3a16c472f50df87060e6286ec5b11f39436e0fe8dc4a1b3043469250d78a16120286ac3e51c8d434e2da904ca1a31ddc6a350cf8a1a105a866c4291f3a16c473450cb8f9a111a864c13b02553f3601a8fcc8eef19547d5457f8afe0eda38ac5bd0895112631e84488b3f167c2d28e508893033c22487150eed431e0d283890716078a862c3850349369e2c385851b4e36cc257c037095d430e24a8e62a18336ac2468db4a16342c46e350bf8b52413285ec2a502551ec63d88e3b03f2388a85dc54d076942e62758542a16f123c2488e58a16b1dd43ab4f6b9ed638e2859c52d034d42c66e4848f1b3142be3598e36a15b393c29c8dc6a15738e472d81fd1c51395621484271ca93d3e7a78e430d4e38ea854c4271125429e1ff809a97732edc5dc84fa9ebb0e1c7ae50a59b5a06746e550a39b4a06746e250a188160ed284fc3b50a9a0f3284ece2703ea38da7fac62b1fe942067e98ffca07316741e64ff58eea112a7ebc59d0c7e0f347e9c7cd08953f362058fd89e9f1aac7a74f6d8c7e18f47334f6b841e396a7a7c6b31cd93c7e7b48faa8f9f1bb41ce47c38a5a06aa3dec5a71f591ede21384251a891ec610781f51c551ebe2d981e6829b01840a647ab8b963f5a3ccc6c31e3d1e5e7b68f6a8f1f18c4840478d874e40e2182c3a306091e2e3508ff48f131afc7e947518a423f320d0c19303410ec61d083b087670e841d9430b86163d3a0d1c1930345067e0c9819e83b706ec0ed43cf87460f3a1e5c3a307951cf63a8873c8ed31e643b447478f321e5a38ac7470e291c263a3870887f71e3c1fd47678f1e1d9a3b6c7af0ed91cd63db87348e871f0c3a147418f861d023b5c7c30ed513763e784dc8e6f1f3c39b472b8f561caa3bac7b10ee91ca63d887288e171ef438544dd8f1213723b4c78d09b91d0e3c584dc87f71da41fd432f8e860cba3a0c741065d426e2b38604a13316940318427079941de02e9076a06712fc81941eb837e07aa0eac1bd03a93fc60df8ff09ffb018c7fe40bd832a02f236cc6bf0db13f3e2938fce9ebf0e0c7af4413874e104a7c8c50d1f2104ae0cb812a8cbf1b0432f4225838208920f3c1bf03cd07960df81e488070eac2014f2383663c8a0e9c1bd03a5073e0de81ce83a306f40e841e3837e078a1e1c3a70785175636185d48daf1afc36b46d58d7e1b52155c1c3055507360de81cc834f06540d341ad832a06b20d2c19503491b6e35f86da85f701cc17d504b80e6412a7ccc0771f313d4e28a8f52a12f01740318d36a12b0d0c19e82fea127114c253509182a6009a125c54f0c310916122833504951c6e38d87ab0e2540de0358f9c9e8f00dc81b425d870e3d1a0f4c069037e3fc42d9825d04c207a2847c06920a507a60f482ed85da0d3a820c5af20823d8a7d5c5af0d2d0bee0df82fb1f5542360df82f70b6e0792829c1bf20a51dee3e1877aa06f0e842bc903688f701dc7cd447588f611d21dbc3a1076d404603981bf05f64042827c58b209d35fe0df82f51afd422e0388f9ca1130b7434d50538b6e414a843c655210b16dc34b44a189461282841c51109051eee1c083008f431ef43d0470f8f761c3a3d4c7b10f514206118857d081e418a83fc01f01d141f611880a48e7f1f3c39f832ea0f70d9416c50798b06172c3208606a0ef168421583cca0eb195434c4fbd880a402a388c1bf1afd12260df8fbc890b121427084888197161432287c0801701741d1848f033a0f3c0a6876300161ec438880caa0e70f34838c0cd206a)) (q (ReplayFast.packedGroup 6 0x3c3432581e7070e0a9431a830102fe38646cb812b021a118c22a89049213019416d8f1511ea346401d8dbf1e0231b46358061091e16841e787611f12108478683e7117a3ba4738858100723ef41da48f5921235a4032809d1a3e23d477983db07c23ba4786841b0c7e102c47c864b03f20b6c74f48f59e0236fc68f83c5091e12b447a84211e1923d604e83e71dd2106c20588f48843083c10284209a3f040470c4909921203bc05f8083218e069474f838b049e2222484c9091b7d2a766368c6b02fe3b44100820f03ea39c4485cf0d117a3a7a484c0ef1c3223ae0ce8884917b16b42c487b7a0b6079c0e9825d03a11ebe2ca81d28f570d841cb878d867a091a3bbc59503a11d9601f81cc8e573e6c74f472981f2051425983c5084e123c25688fe8e373c040f981fd084339c4768839f0d5a3c5a20dc41b09c6108238ac03721d11c4e2fc864a8b9f098c2d98fa885b7098c3d74261a182123c861405b88b6196c095400b80b6002c86c405b8116002c6a18d3d00b634fc1f481851a8234e486887b71125016e00585cf1a4634940458d431a7a016c03484b30a72123c47f89090f6e15242d981e720b6098416e82db1a821914485828b052a22f447583610d170c841cb42db891e01842ce820f079e34e43b2817f05b6417c68f45cf8016016c0bd817905f634fc69c86ab1a91089611b85cf0449171601a840b0891112e29d87430f25112622387730ee23e247f0909e8373017483b825320e1060614f82d082a316dc0f340cf844215ca005c05b00d21ca41e2842700ba002c84780cf1ba6168c1e6876505b605441f485ad2096416c8588d9905ba417c0bf8d7482a334ec0c28dc8819f016c005908f0e520174213815107d2412c0678763079a0f2c34590c1091e398a067c0690b5a079c126904b01f240d43ba8181019e14e438a844a82a3002c0c280f900161ca402e842700b6054472d859d079a1d8c81a8181049a094c7f88e5e830336040bc8daa82a303e402d800b211e1ca402e84270a723f5c736848d011623fa005c729084e0f1402d8069037e002c6e2815107d216b46e481e720b61ac435583871ba2374c2c2865505f641ac858886e82a337146e586a90d5e374c8438dd080171ca4213805b00d203e400583e90b5a0f9c0f3905b049a0e1c16e85c50d0a0bec86381810c1e1f340a88e491b5639746c084090c7a1c3c3b8844682a303e402e84270a72054471a8e3d21461024224415180ba1ac46d9819d091e360438d815083030934213826d066a0e5c0c08e391b560e3c0ce89dc830303e42138539037206042c187631fea170a2e2c05b0e52002c1f483e70b5a03e402e84270b8a1f343898e491cc639742d184090c7a432c1e647138f9a14e43898e431c6a38f482284090c7a43943b147138d621aac73b8e7b0b0a411a2e2c05b0e52002c1f480690b5a416c0f3838701f20174213826d066a0e5c2e28e391cc60e3c3438a9c8b8b14e42e28e431c7e411431b8fd28b8b0e3c04588e6837303e4213853903021d8c81a87751b02112c6d8862f1b5d060602e90770796123c6d8400b81f21ca402e842700b601a400581b91c76171473685b705f6079c82d8dad214a093416e80cf0e260b6c0a5811d0302360a2e2c3e51c9603e4394805d084e168c35283cd1cd639bc3b187750b8a1eac7b68e670812111a2e2c729084e01742d183cd0ec640d407c8e6904a6033c0bd90a48373016c034872900160f9407c805d084e16741e687630eea171431f820f088e390c71a8e4508121a8471e8e410f5606e22e2c42700ba16741e68763206a03e42db82fb03ce0934067820f214506e6213805d0b3a0f343b1903501f2083c71f8253019e05ec851400b81f2109c2e28f4f0a7216dc17d81e7049a002c71d838f0371002e2ce86b3001636922e2c05d084e0f140df83eb1c72396c35486af0b3a18fc7318e61079a16dc3c687770ec6171472f87a904a618620dccdad214a36040dc872b0e25361e368860c88fb11f41e14d738abe180a394c05b0e5236246b983af0b76361c1f581851c6e1aa43578e59210e395a112c0910449361e31f80fb00b601a41ef85b921c237246c38e391afe423c6d5871103ce398c178824d0d4236047308e650e1e1dc42238405081239743d5858b0d9e09b411082190c15361e35486af1cc64134730472980b6361c6a18e5107ce12cc04587290d621aac72b90bf1cb11ca671b904b02fe1ca26c3c05b0b76350c85786a7211e39626c2d0b71b51360602c90d49ae735cc72883e91c9d35ce1ef83e11cb534ee69d8dca9a8b101c26e4d4380b601a47cd4d3ba1d61a9c8478dd280b7016c86c805b1a6e34ec69f83e91ae534ee02d8d371b0234f46a285a5212e349429c90810f6e36146a083e71a761f346a184090afa11343b987711f123f841d884b7079d361635386ad1b4d351631f863d0c6e35046a187cd1a8936061f08d7383f2350238ac63d0c6e1c546b987cd033a37326b9c7cd1b5d1c566e7819d1b61167e85a8fcc888b15f404680350462028c7ca83b484af142c34184e9090105367b387c080b7022c07d805b029a0fa41f08e291c4e109c47f848f091a368c71881791c461ac485f8e2e829b016c07d808b1c560534213805d0b3a0f343b187750e2a167c6c3414d80b6389c84483df07b64334712817904ad) (ReplayFast.packedGroup 6 0x91c8af8be722c607b45e051638ab607428afc197033206fc013855b22be2ca48b181d11781458e11687f0a2bf457c27384f9074e107c117883122c310342048b1aa2bf156c8af82310fe1457e0e88b10a2bb08bc58847898a260d9c3c45135836a44d28adc2c7039d179e2f385f10ae545662818f430d99455e36185d109f505b60b3816d004d45562fa851508a613041dc913f08fe3c84336515388a613042405151843e09b28a7c3a70756105a8a6c66f0cea15ca8a5c51d21d63f0c29d5149871214bc0b781a88cff15842aa867ea28f0fd41f685ab1f3945161c4815b0349450e297815d034d4506297815d035105ae1c4816b034944fe2df913d87a20faa89dc4f109d612aa89cc1a11f4f3e9c29d5137911e44d60d88918a2670e1437b510d86fe4432203ccb31cce07fc716426f89b6101c236426b84de0cf413551318bea105a870c52321c144be3088f1ca12b4254134512d82c2063a82fc6e11d3e0c5c82f4e7b8d0e43fa282c68708a20fe42828e7b0dc144ae29584c70a853e1e2868f86a227143c88951298b6e0792893c5031ee9173e2e78118a24b1164095512386c61bac1cc512186c63e2a88fc3630dd60e6a372c52906fe1a44372511d80de078a88dd0fd0f893d061bf8f40a2330d640e38319056d445e2c781d0a22b0e0c79451138dd63e2a3a2c689053a1d1437051118cb634fa887c6b91d3e1b82372c1490dca443679781a29f5f02fc7d7510b8b1e073a724c50b1c91442614e830f0565441e374839ca20b073c2c9858f0db5440e191839c9f9714247e55101896e199435c50ff88a212dc24c50fd8efa11ba87dc1dd1acd43e62f990f78bd215ca87ac085023543ce1b9909f8a42427a878c68721df0dcc370468b87021a2a876cf2d21d7147472c50e98d121ae23bcc451096e1a1c23787790dc143962918f2d21c30dfc84f4fc186d23f0286dc50d0a85435605690d49e7f149c1bf8f3ea1b3184c37150d5814e009a869c0b10c023fc2868c4eb08394336203846aa1970a7433582b4a18f1efc79690c38a523962860c0b1023542fe0eb82e4856b0d6c15a4fc18a1e3f0285bc06f04d942c62a98760a15f1a243708e9f0d6d42b633385090d95429622a812aa147077406b82669f831b9c7e050a18dce152284fc6870dc142763df8f74a133149c06481a2a1130904840c58f03a50ad615a873520ff1f14365507786c239c2838c4530951417e33486b8a08f07641725045853a1a240ec82e50e721f4c72c4ff58d1212cc35c4ff1a17210727f1c14105a93f5e2de86b69fa701bc0134fc18bee3e2a7dec6891da239627d4ce590cca1f4479b8fe29f3717e405882469f2b141c7ba4f6d859218327a7c52d0e5939de348829d1ced3cee1b18e709ca70e2c7294f1986fe1b8479781a09e2f185c3714f158fa23bce79b8f748ba73bcc4ca40998132174c2014f0d8a0e19943654f018d123c72779c617129d3ba67b086ca9da31ae474fc6fd0fa539ee3b487d69cef1d143724e7187060e6a736c38304d939a634886e09cc7149472cc3790d121b8272ac4e908fd39262958e489ca703643e14e49897e151271fc0d904d938e62f089aa8f071e0c3eb4e358b26073a713c40309f53866120821d0c0537262b386029b7f01240e64db386fe068c3708db1828a1a141804d1799f6341c3588d169b5f16240e7439987020c841cc4dab8b12362601f81d09aeb01b479d4d3f82420aaa2e7c06f0b9d334e047811a98db01b483f81708aff11a42bf42db80de0b6a38ac0491ae9017e69f8f0d1b12017c669871518da16243e04da98086050a6d3c1e704ba416a6d2c0731f81368e0248593059e074a6ccc595009a0f0a6cbc3811e51362638a8d3f1e1a191478c4d8185ba1c4245ec04d1179053e0a7848b1f3935d62c48d69858a074a6a4c581076934662c090a087fb0ff42ea4c6b853e0c0238acf1500be334c63587151a32011463647159a7e3c34014805f19a607dc106820301fa3a7c7688e71209601340248dbf1dd2365c029807d0e0a3e2402f8cd31a763bcc1ee840b0e2a3c026a1c073117934fe02f821119a534f62dc81e69a77168402b802b084a03fc692c75f079931ae02f8cd318d631b61018e7098d7017c6698c6d1da231ac0fb8e9e98db017c1068cd298d73c5402f8cd318da31ac08582111e1a162445e81d300a201dc03782c51de635a46cb802d20ee1d7e3af807c84730b0411c405f80be34940c28ed09a4b34941078f0c9a4b0fa402f4d238b26074a68fc29f070e0c0254ec47f1217137c25549098b62192a482c3651eb123d6058841a8e57050479c472982ae04aa38dc03f00d222f2257c58903a110862138fd680bf022c02f43cf89d2150a02fc05f00ce31b463583cf1ce200fc0bc8ed1041e07d448543cf840a07b41008f0d1d3e412c768405f879e3bcc02f83e11e1908e611c81cc80bf0f3c779806b00be122c38d872a80bf017c38d8e9e80bf0f3c779806b1b7e017c6b4805911ea346401d8f0107b63ba41d085790e220b748328a9d1b2d0f3e02f8f011b7e35a43948e1880bf36fc78089051d3e017c4848ef3091e16941e787611f1207d4768817f1b2e07b42108e711e1a0e7c1f38f17095e3ba2484c3e103f23c32482c06511ea346401d808f1e0206fc16d8f1512123bcc1d483db07c216e438880271dd2))) (q (q (ReplayFast.packedGroup 6 0x13e427784e709ea01545dc8057041a1d7c182405580aa042c31a8029029e029401581f7041a2f6c5fd904b17be2df2052c0550056042c1ee80a50ec11d56612875516890f7602a810b0c6a00a40a78799041a0f723aac2db17ad0f7602b8199032e3ed401583dd0eaa2d9c5b98ffd079a42ec5eb4b73884a109c3e684f9069213bc19f84e709ea06640ca826923092d9e02b8199032e3ed401585832096462c315864116c617142128bdf170d2d8e69d8c248eab015c3aa43dd80ae06640cb8fb500562fdc0fb8bd307ba1c1403e454d8c6e109422343dd9f121c2c1da8a150a9a2d041e682db084a302202ac02b02161e6431a8029029e160c27c819709ce0664113822d00aa1c1438187071f123f843ba820d060a3ed420c90790332065c7da916d00920f7431b8447084a2fec60a8b6322b615fc61e43dd984a0f74604857f22b631c2182c4f909de139c27a8bb91766015c8b2904b20a62dcc1828bca80ab18d4014814f16ce015c02a805317b62df48258b6f841a2fea5b3c02b15ab042c03e43dd978a302438a8b6e829f2bc40cb8199040645fc5de411d84062ef2014c63507ba2bc40858199032e0ea456a81bf004e00a42dc8203177a01245b3814f1702360408e414f9afe300208ec053023a01f43818719029d2f7e029807d0e0a029638580a487bb2b5427784f507b22f7c6bf83dd20a612ac8a34bdf8f322f7c8c88647041a30428c8cad50b72439c3cc4bdf8f32160c56a85b916bb170c576c64716052b565ae8add159a46443cc84f90692065c19f84e709ea06640fa916515c23ed438a83dd08322b9456a848115da102c23187cd04d22be41288a4896bb464427c819709ce13d40cc810b03ee08348b28b1317a63ed438a83dd08322f5c2408b5d17be102c231811b11e5464631a8af103ee2f8a600c20d1801463e134916ea31b00ac0188b1aa31716b42e14fa39f461812017c02f00562c4231ac2110c6945fe7da83eea2f7133c3064635a2fe2be431a917b15ca2b347e6840b020a1d5c3ba844708522b4408d8f7683730234077842b037145fe3cc85cb1606190c0fc8add0b66187a8bdc19703323ed48bbc20515b545d62e58ff2a2c30724120515f8816201282ec19703324172835c5ab07d92c2e1a4833f033206542d385ad04d203a24fbc087020a45823ccc799066e0d24123915f161630844fb8af5007e457427384f9083e2ca48358b4f01de021c8b0c40b116d41ae0cc8195010e03824fbc799066e0d24123915f002600544fb8b178422314a4fbc2031782162427c8349067e07dc1068be7180a16b40f389f70ae6175416d906a9617010457a804d04062f0250ac08d01de028a3ccc3370692091c8af8799142a08c427c84e716161074206810522f52c2e50a823100822c2c5cb8101010a221a585c4e709f2010420f9176942b13e42738acd008200fc01e841f22ba2c441028b2522c20fa45858b1b09ce13d4590848108c628523ccd17f0f3246241088b250b4e2c948af8013002a0cdc1a48247067e07dc101820d16262c4458b81e70b1245d28c4c199032a03a413181f71625460607e8444a2ff103427c84e7083a03f4118807b066e0d24123917b823622da8bac56720d51116207844494270cdc1a4824709f2139c20e8115081a22da4fbc34509ea414c8bd4799a2be004c00a83370692091c27c84ef067e139c1a284f50f3227dc1348a13040608441068b1722ea2f1462b917f18112c5e1a284f516222c9458b917f8b1216b4829917ea2eb139c27c915f0692284c101821122ea107c19b824722c246028c1c7a50eb60ed28bfc57322f7456c32f5175809a2c445de83d91a762eda509c349067e27dc13484ef09ea457c19b824722f645fc566823122ea0ebc509820504022bc4570904b20a62b5c57f83d907c62ba42548495084a28728bad17f159a08c419b8349048e13e4273841f22ea2b928bfc3370692091c8af84f909ce010401f841f22ba4584498517b89f2139c5958af9046201048c14a13942601340208ada94272b9401f8bb493ef45ec4fb8a1322fd461e28f9138a2ff2b6c8b2821103ce16b45de4a1393ee45ec8b28203040a079c2d68af093ef45ec4fb8b11040a07b4592917d162527de27384f922be010420f83370692091c8bd917f22ba01044fb8a13176927de020820503da27dc2078c1d22fa2f5a8bfcbc5040a07b48bf518581d22d428c1c41f22ea30928bdc3370692091c27c819709ce06647da841f22f630948bb8b2aa30308c4498517f97d6315c8bec5ad03cd45ee27384f90332065c7da841f22be00fc19b8349048e45ec56681f71626079c2d68211164945ee118917b1427103c4fbc9f70c2e284a8bdcae503ee2f5c0f385ad22f3084460e5177846245d62078930a2bb45cc8ae8b28a2e708b41188bc0a2e345c4129824f17d545c627c84ef09ce13d459e825116a145be0cc819501d145b60cb819922d945a658981ed03f22c442578b24a2bf457c19b8349048e065c0cc9169045e08c4588916d83a206f42ad8026a2d30cdc1a4824722d145ae1b88390905f065c0cc882f1062009a8b4c19703321fbc3f88026a2cf458c1f39165a2ca07b41018adca2cb2ebc0fb8adaa2c7458c10281f9175d458e5de81ed17c5457e0cb81991652457c01381bd178208b419b8349048e1fba8afc3370692) (ReplayFast.packedGroup 6 0xcfc01480a104da053c0348115105e222427c84ef09ce13d40ca827b114e032430b8b50905f233413d88e6829f0d243aa833f04da02844178101022a07dc8b88b3d029e2faa417c08300511d563aa81170eaa190c32080a1005213bc2738547105e0404385807704222d2c8548c32905f0654034888f0ebe1ef644281b311311d7e5ce81f917211d56320802900de0194080870b83ee08445f1459f805200340fb820304222ef45f18b2518a61ddc037917923022d2a2cec101014200a400682030b3e12bc5888bc100de284a182c20d17a50406014800d02022b44037859d066e0d2418282470b3f12bc8b243058b3a00a40808ad100e201bc036858315ba0d2419f87cd15f209a412883050b522d722cec02902022b44037854d95ba07e4578430595ae2b7457484ef067e0d1427a8aff060e12c424a82e3146d053e21488cc820300a4080807315ae02fc0508195022223ac56c4101817e0d2419f8add04ce093c0508111111102860508029020e040407b8acd00ca2c1a050c029161e03bc07e8b3900ca2b62043d13711d901566cb905a805302840438055029e16cc0f3824d060a04143078029037e02940eb854d182a1d542ce805d011a109c839454d8332065c02a81bf0a9a009c0a782db060a041427c84e70052029420c840b022e1f8a2a6c0a1010e18fc3cc8055005206fc052814f0f9a0b6c1828105007e15342058fcd0eae1dd422382051676109c5db40a1810e1e6402a8029037e02940a787cd05b60c140cb81990752009c01f803d0a9a3f343ab870d040a2cec5ad80a11719153601f87bc810f1e6402a84f909ce00a40df80a50832053c3e682db060a04141a48197066e066460e840b010e0ea4013803f04822ef41168930810f2d2c0cb81991866109c43288f1010e009a182c14f0f320c143e68b24860b01540a782db160e03ec01481bf032e0664182803f004e0ea458f8427022e1f92182c2051621053e0148055037e02940cb8199029e00fc01383a90a9a167c20583051011167e1d4875f1011153627c84e7083220120a7c02900aa1c2c0a784f909ce06fc05284190f320d2419b82410a9a167c4fb87bd983a08145da475f982a1094612454d832e0664013882f0ab615a43058607106a193c21786e7106d053e113814f049700fc8b6414f837e13bc27a814f049616e42cf822d177a083c5d98d7f20a63e741ef84aa829f02940a7854d0b3f2c441028b248a9b0414116840b177a2f142cf854c829f053c58d470b86920cfc02a85ad0052079c13684f909ce06fc0528419032e13bc0cc819501c2021c1f480270a860f7231ac4250013102c00446238c8e170a1eec805102a10bc404438f971a08045c9424b89f213bc27384f5163e08b45dc40a5832e06641d38041004d01560528055005213e427784e709ea458c1f08bdb03da2ee2052c05504960cfc1a4838f04ce13e4052833700aa090401484e722ce10641ee840b0c4618d411689f68c6b04145d7909716761694213808d049e41ca311c1970332009c4178863045a109c59d43dd976a2d145eb822d084e093c4fc438f80aa0e3c8b18799066e0d2402a8241005241e41f38fdc871f0d2419f918e84972c4c0f68b10814b029419b834900aa09043cc84f909ce0e9c20c833f22de092c134414f845a2ed2052c33706920154120879909f2139c1d38419067e099c052814f22e2092e83c9162829f20fc420840b084e2d12052cb13160e028e213824f108101560cc81971f6a13e42738419037a00a401f80270f32015458980a307d207e459240a3961e13bc2738b210a8614e440a40558332065c0de803f004e3ed42c7915f17ae00fc27384f500aa0e7c61481d3058a2d84243880d03f2119460e83e9183101565cb8337067e0e5c5fb838f100100be0de803f004d00a6051802f00aa18d4014814f0f32092c1ee862308162c7c05283048c4730542128427184a2d142e586410b4e188c13181f717ad0f7602a80a3005e092c20286350052053c3cc84f90692065c19b84ef09ce13d40cc8fb5048241e41ee820317710f7621283dc860b0c1458f402f832e06640178fb52319092e051802904962c7c08587990c6a053c38585990b424144595470b80ae3492125c6350052053c02a840b04961c2c0518c1502161e643af864116c51d7e3cc86350052053c2c18901022a2c2c2e1470b8f3218ac31b87bd1849092e0518055080a18d4014814f0f320d240cb833703323ed412090790496265431b83dd84062f12125c6470332065c7da824b045a2f3a125c199032e3ed41d384ef09ce20cc01383e3077e150450d8203143e12ec5dd40a380aa101431a8029029e1e641a48197066e06645668ae908162b947da824115b641e41168af90c6e10945768a2080ab1e6431a8029029e065c0cc8055159a0f7456d8fb515ca1f341254009806a111c2e2877300121c2c051424b95d200d40828199032a2be431b84250b4206e42a68ad10ee61dc40748f890f4e093412583b487bb0154566802915d218d40a7879906920cdc27784f5038a08b4120820122ca2b84825905315ae12c457f84950f9a28742128af880ab042c3cc86350052053c2c181970332015458f805703ee080c5898b111f6a462c8c68b1b0c5619042248305884a2caa052c42723122c1a02ac2030056042c31a8029029e)) (q (ReplayFast.packedGroup 6 0x27de28e853a90c73f240cf483f8dd23e4a413c53b1f861b82383c4b51e95188e0ad838905f91676134826d011e3f4a23ec3571e190bae30086d885d30bac19582e883d707ac0d4423b8b1e08ec0e8438f809611f2182cc8d03da322a046c197033202320f2c58b207d05ee0368170829f01b4074411d8162180a080c5f9016d028e00e8ffe811b06f4022802680f300347bb402f814600ae03c802f0e160234125802900ee01e4017808d049600a40a7870b00de01cc1a484ef067e13d41088c3317022d2c080802b02f609b462b84b118ba094c4314101884e30ca046c211023900be03c802f02022bc412591768057172c03c834509ea1c2c0a78211040630cc5a58bbd00ae03cc2c7824b00522c9400e800d005602347f981d3058e197c846824d019a40d4383807c829f084460040798f9a0e3c125802f020201e40a7820d1811053e017838f0496040403c8029060a01dc5b7806f03ca10ac0a741e5841a2d020a7c38f049600a4017810100f20c1403780a1022a224a03cc07903ca160c1c7824b005200340e98051005e040405084ef09ea1f34836817b13ee18ac0a7831d0d360f4c2548a1b07c607dc5898bdb0b8a2f5a03cc07903cb00bc1c7824b020200a4039807500da1f344fb859d03ca07dc5ed459d83ee2cf20f2c02900da0cfc039834904ce028421591710222233203cc38f049600a40178349067e06540f285ab0b5a169c03c8269107d0c160fb830483cb0e3c1258029001a12bc2c181d3003a00bc080833f068a167418081e50b86191c50941e586920cfc03781e50f9a09b22cec1bd0b060d1427a82c70cbe43dc2e1424b808a092a1c7c02f22ca16b41c7831116050e3e0179165040616b45e783118b06188a0bdc349067e423485b9052810f058c0c5402f871e00bc1a4833f032a05ec043806500d2099c03f831116f22d045e980f7033a093c4504311810e01fc0178345067e05ec03482fd00ca0e3c19b83970b3a209c0ca819d01f2229c18888a4904f07d459e424b8b1e08f40e84087805200ec125838f067e00bc19b8397032e06644138027037e458c1f48086904f0e3c19f802f066e0e5c4138ad181161f72417c80103662052413c19515a105ee033802900760e3c19f802f066e0e5c0bd8087832e13bc2738199032a022c2a18087105e204c0138a1f104d0e3e56b8b9100d200bc014824b071d2b5e01781f5172516760fa8b74805f020c017859d037e414c0c2819703320654045808920ba009c82d832117361f74568c7ed143f06bc400482f832a44d4043459d86920cfc0ca85830b5a416c0f383210b861f342ce808b200e09b2017c82f07c2020c41783a9005e458a417c083105e3ddc0878028905f020c417808b011241742c18199143e00a2417c08302f2061404584ef09ea12a40cb819907d63ed4005882f16ea07cc5c0424b847a092a566c3e9094d20be56b8195159a2b64568882f17b52b665a581f316792b5e27784f909ce13d40ca8bb916762e34568c427033a03e44554acd972207cc5ce4a1f8b8640242fc80b490c71254527482f986607cc5db459f86920cdc0cc80b70172011412140a5808602d2051c0a5105e028c5e083e7040a314a052c863014602945948349066e090c08c859e905f028c5e080a5165213e42738417105e0d2419b81990076090c05d486381462f040528b2906920cdc121859f021e20be1018af48b3f13e42738199017202d402384168147029459484f9032e139c0cc8045105e2f9c2cf8fb5082e4024051810f10c5028e0528b29033201140cb859f037a009c1d48c37105e2f9c1a4833f169e099c051459f8b3e2b445c2459f943e30dc4178be706920cfc0a2859f169e109c13380fb159a3fba2cfc0650b3d2b464178be700ce218a566c0bf010201e250fc06b0b3f2bd42cf882f814a2ca4022882f00de01a403b8073169e2bd461b8427143e16240e98acd15a208346024ad1970a30dc27784e709ea1c5416383e316d6319c2418c470952123c2328ab6959b029459484f9008a139c20b81192011287e58b8af4905f20bc0cc8197037a02945948045004e0ea461b8b4f084e2022417c0a5165206640228197037a009c1d48c3705b6318c3ccc4251011029604e80a5169e20bc3cc886383ee2bd2417cbe700de00a23ccc0a5169e027450f402f832e066401740a5832e06644178af50f322f9c0528427186e0ea403583e118a6218c01381bd1599218e01f8acc814b20bc57a80f1014a020444940a5905e2bd427c84e7013a10740528c210816260a052c80701491e664178af5013a01a43cc482f81e202fc04e807b0b3e00a408a8077215230da2cfc1f717cd16764318117005200340a783370692091c050886309f2139c20e833f0b3a01a4035826722d220bc2cf8b4f081a08c445b459f884e30dc5ed840d049e232a2cec1010052003419b8349048e167c2ce84af22b9218e0a78349066e00a4123806500de218a566c1f31781288629481a0943f01943cc4a1d801a03a2431c029001a45a40808029001a218c8b984af0b3d218e080859d0b3d1ef685a83b48eab01bc0744087832a1ef40ca8086829f053c3aa8862943707dc2128bda942707dc5f949f783ee2faa475cf350721218e1a4833f005201bc1348065032a20fe08d80e4906f01dc69e4833a0a612aa0a7c7550692) (ReplayFast.packedGroup 6 0x15ac30f90a8a3a703ec69a42a98d820aa41a751d18aca15ac30f51cf803e004405b4bdb9e663cb45ed4abd8a42149455e51cd8dde41da8e5c353237d095614e8254a393155c3144a518c2229425e7c5bb179d471e01d80b6a38b0a9418051c3870a47061b0839a84ab1a2412a51bf86e646ca8dec74923773cb484f42158d12085285fc33522bd08561bc830f053a064c2948ad707f61d143e980bf042a1ce485f8266a37316ac2b951b786660c02531c31314c505be1c4816ea36b0e1441f51b3862e0e428d8c335072d46be0219028a35b056c8334fa386f21a441738a128b17162c7d14fc3a28a056c7e18622a357077413351a9854a0d3a8d3c2191eb2469612191a3808a2ba28d0c1552149467e7998f2d17be0d0c5ed519d9ec2427a8cdc5850b86158433d51998b1209128cbc2071a81465639982b2a3270dbc1c84bdb86fe2f6a588c377162146462aa867aa31f3c5486147af809a1eba8c6c5850cf546261238243230b011469151818042004c05b517f8e6e1bda7a5cf4b1bd145e6022804305a145de4d3843913252a463448a90a2e70e0c41f517186e63d928b7cf2d21dd45b673191698d123b428b1d00700e201941f7501386ce404c36d515f84da09a40379006a2bb008c00a80b4a2b70d9c33b85130db528861bf8a209a7b0a2469e5159a12e00fc16851378cca135a894c585222719e487dc5610b8543de1af9000a1b3178455950d387a20fca868c069091142ee1b9852507223c9472c4f9f8982114c3dcc3b91f3d1cf639e87b8a16f1a24857c0c507f542a60e081bf04d1425e168901503a13fb63618feca123114c2608511077211fa846c55f0c0941e6839807304cd2cee1bb8b3a96c71b045b1507384da099c2d9905a9f6714447d9505d994632740f98c9aa0a300340714d3d9a7a24e281fc6551ede19e281bc6850d692f7e294837f17bd40d63df8f0c97bf3ccc7968bdea02b0b442c982d496370a7c58d501385a6163c5c6500986ba3c327ffc0c307f51cde28a85f50db509561ba8f2d0e6e095439f4ffba02600348144fef88122bc27eec511082d05be297816f03593f4e2da86989f931a3422884b7029212627e3c3851e513f0e63383009f5f32ec6548209197d3ea627984e50901218e29188629f331bdc7c54f778b7e192a7a5c1f31bad3cd6032806904cd35260af90fa857f0d0c15f8242991f0a4c64742b986ca0ae46a44f198786366402382409e2f158c2b4861e98a716a462986989cd3083410881f71cfd36c634383fa9a7b0a4c69e897c95231a1c5484c2986fe30a269ec3231ebe34f26c0c29f05f9352611a834e820304041204d3d84fa2532692cf2d14251c7638e86c695c72b8c1078af29a3319e41694c8f84fa290a638cc8b191e08246494c678b6e01bc0f34c6380ca40525f1c52306fe284c0a48be298bb317410381fb1b85317664e81ef1935315e1be909e98a715642e14c478412370a614c21904ce3dc405f860f1852288261ec06902a130de13682670b6630ce034905a98533cbc7a04b0b8be62c2a612d1291f32078c03984ac98430a8408f82d0983b0d5c3654c198d3e2eb260ac21906ce17dc36d82c70485095612a86de982305740c54c09863e021a602c5f9048930067a68fc6965719dc5954bfb828a061a36cc5f50db12fde2928f1697e7011c2404beb80ca01b40c44be786e22cea09acb1f0fb104ce0b083d30959001609a800502652f8e797819e97bf2b5c6d8819e97b73d047d78a2097af2eac5d6825c97a7137c8684b5d8a522d725e7c60f0c952f2e0ac9090978b054c8524bc18cc2175c3644255865a09541724bbd86f606825ddc19705423d125dcc4c9031d2e4e06e8b92976f072409e82d6976b07248054b518356023c5a8477f8efe17925d9c51116792ebe1dc841a973b172c1214b9b86860cd41a480ce972f0d0c19a82d29727036c0134b91826e009a151c2a30cbd2e3616982d5170f01240e84a178bba285a5c2c50913112e061b28f451eb60a8c2b94b0f8a220ee4587847e96fb025c047841896f305045954b7584d22d9c1364271843e09c25b9c04707e9033e7ad80cf069d2dbe02284ae96d701bc8294b6780de416a5b1c2a3069d2d861d383a907d52d7606181a08493092416c4b5b869e3d6c10e857296530d9459441cb839609125a8c1a9035601b40714b4f808e0f0a5a5c6791c412d161fa903707d52d0603481e2967b0ee420b4b3b818a149c0d04b3983920912595c3b9099e1212594c243164b0ae41a74b21843a0ff258fc70107212c6e1c4834e962f05140c54b13843a1752588c1490a46067a587c4f1082d198e3bb81d1007e0fd2124c3430491154e331855296170d940e58b078432090a581c61b0c3a15ca26bc379215d108607d842084df135c1374aff86ae456257cc51d1f512bd628790d28e0f0df486c44458a321c1a077c0ef08890fee2948f18806700cc68c43a5874a0fea56bc52915ad284e1bc8a1295e300e46a44aed8b26456a2bfc0370afd2ba62c481d28473011411c4631870a1f0a215c42b0c62168412985c70c312b967fd86a10d521a9c760438f8b220e3a3bbc04d0eed2b861b1911283ab01340ea4adb86fe3ccc7968ada95bb0e148a04adb8a522b5c0cf8685028a12aa56cc52d099a151256bc37f0dc1286e1b381410cee0b52509c5211cd1)))) (q (q (q (ReplayFast.packedGroup 6 0x15ca938c57b08c210241d84c0f8d661a9c60751938d5231423dec4090afa1ef4226518586c649c2487d185121e178447c51858bbe177447d4001881215f41e680010769460e82e820b03fe370a3cdc3730a061e6a7fcc5f90c99375e18991929b8b14b41c281a8868b0b1c8c2433f868a0cfc17e45a58b4a3fe23c7c40f006a460c3c74c9f9b8a375c0f88c9e9c9b393473c84611cc949d67b090eea4e701a40f352718dd61b5a79cc50b097e3ce23cdc35713ee209c3c9879b1e6e1c0460e86a50721490614f831f1fc548f63da8c1ca45b0d8434546d986c61ba436c45eb8a661bda052c4ff112a1f6c3ee9241247a13f42f58893086a226c2fa83b91c52106c79084f107fe19b42438f53014917ae920923d0bd617d4324c89b086a224a2f5c5eb0a6e13fc44a87db0fba490491e84d322b6222c4498435113645541dc85bf112e38a41f7841b07fe00ec05a82eb0dd2223c3438353245a46fa2f5c89309fe22543ed87dd248248f427e8435113617d48aa83b908363c842f585b10cda3e747a992508bd717d471484f10836024c79085eb06d2494405a8f9d008616ac24386d10c9117ae2fa87db0fba1cdc33685ab0c950ff62f583fc8ce717ec33986daa3670d4c8d9526f8a6649b637b82eaa4d7146425c853aa2373e54335911aa4d301bc8be4d5586fe068a638cc711aa9499e1be8826a35b0c848d64fc98a463f22595c14116553f560868fd488430174210504586ee411255ec51d15792f1609c8bc4970b140c5c24bf786fa2fda56cc50b15b149962c2918a86930d2401785d7066e091a6d9c5291b651676854859c8ef314843bc4e7786f239da3a2c3790e8941961d09064a0bf0dcc82f526386f228ca154c19705513f1628e8fc50a7549861ae86caa4bf14cc417525d9f9624ba92dca1313a5485e90b87fe98ff072463f5259802e003405d52578976247a394c1370e5120be41787eca4ab2034332881ca4a716441e14c97821203e464b52078186481a5dec0c3177931f6085810518f9494600b800d0169493e2dc8572969f10545a7524d85f6129a644c0fb02163222111c2230ba9324607d810b1921492e1b386daa4931474877524786760cc41695239837a48e25dac36504862ed41235245899e0fca921c1df0d2d4906281889ca47f0044150813b212d432622a90c8a47b14044484b1b832a2c6a5dbc5f722b52b8e571820d0422300a15fc36503922edc15f82d0a4770eb42b685630d3212c291cc1c10485486e28084ff149148269048293243548de2c7860a8e5311643945235a46a0a4c4975235851a48ce13b8942a463058c6c0522f8b0a16241694aa58a0613fc552522d9e4a43ba915c50109fe2612124c04d049148a6344896c93db12e425d89ec857f0d9415f5227a296223290ac367229a1b6a413c51d104d39a60869214999339a466481f9041e32ea664ce69197e07d46644e298a2a105a65ece9f0d7932be7148cbd03da32ba714c20303ee38a2912c0af004d432615090c8a44715742b5860aa443163c6c4472985421ca290fd21f036612e44bd521f8972248290ec5030a02263290dc89f050e482290cc5030a0223ea7a5cf4b1b892d6e1b28b5a8ce319c4241521783661faa902c50309fe267a5c8c04317213ebe4ba81b312352d3e2c68b4e99b70c6c9024c7f827a013a07fc35506ae24f207ac0ff01e203d463f40ff99b603fc6444fa78a3e3e9c0cf4b25813e246a160c2c11649084e0b981a8840f081c109921703e6082c7d74213840e084c0fe8faea42f32ac0ff8e22840f485c90c81ef040e3eba90cce7f03e2332290bce3b1c5607ec658424986ca011c0258248a42b04140858c7ea4270a8409b812aa423057426484a8a41f01b40378d80a26b44d444781b3110922d690788b49bbb094c1278ddc916b22d44fa82891191483e1499202a41b15842aa86789a3306f40e18d18a41717041e148a191420a4c90548a1914209ec453520b84fa26f268cc56f0aba34627a1c47d06ae3d0a4d6d20b135a0a0444f520b84ea0a34450520993620a24453520786f6461a902c31513a5411e1ba9046a273147c1b89138a40709ec14388b2a403146424b48b584fa09cc45a51ff803200340a150458a4605240d1430d861a41128fec777221640c420d501f8f82169c80f50d99ec21b32563c1c71c8129fe2c9867a82f705ec5638a7e82f7199c86c40df81be05ea828c00f20a147ee0bc81a8a3f3003c00680e0a32f074c00c85590555037e00f801901bd31c66388213232d355669c8d55041631c28fbc2ab069d47d632d82aaa3e7078c5a08073030d47c60c98922a13b46543e8425584aa42728f7c97d035e248a8f6ce9f0d75135e33384d6a26f14a489b51eb86420e728f4c1491f454726186837d20892d761be8b5ca33f0e1c8cf50d98cca29ea55ace3522161b5226cc3570d9909561ad8f2d04aa136472c4655a0ea19548c846598b6a1962517c555239128b62848f74942f285c55a8a2f0bbe2b2a50bca2d0bb6285a516d0d914590bae1b482eaa3cf0da41a751e58b1e180a8f1c68d096e1ae28f0c01f0032038a8efc3c1009d2b1e3348ac68caf195c33d465d8cba116415551dd86d2476e30091891ea547662fb91890da92a1679290c294c72a145318a6a950b0c5c1878a84a3af0a741594f5786e63d5a8eac38b0aca) (ReplayFast.packedGroup 6 0x31ba031c6c30d7e1904301403580a200d4204840b00c631541258b2680c7002402880350812102c03180a30496190c59a40a380a200d4204929b041e07e46038be9211e0e7c02f86a118d1018e94b842b0146315201ac009078a00d407880cd00c503c601a80090147028c031c6c306960d0430f86250b66099a01ac0090c5600d4078824b0c862c9c03180a3161103c6315800900a20f140788c5500062d34066c2db17ca07dc0fa8af32546300a001c57d00ba109c07d844708921dcc3b880030f423e247f0870f000203342a882730bc903c6004862b014603c421390390ec61dd407d844681e3079c108820f15a62d0c847839f16ae1a845aa40a3878a0b6c0fc8211041e2b7c9518bd480c7109c81c87630eea111c07c8bac806b018c028862b01e200d404e8009020a194405182111f9a083c0fc87570e1a1dd4223844d0a661a7c2e282db0b664a145a18c33007e0c7494945c5a0fa2fa2051c6c118aa2d342be840f05b61d4c5f28fe10b4a122c3438fab18bd018e0048643252e163c00480a317ea07dc5fa81f915e607e40fa8c03073e35a462d8c6116d2018c62f40f180ba109c07885c483cf2d340fc8b3e81471b0416d917510ca109c5ac400980a24a5c36186bf037a028c0f3862b0bb23194125858f0c162cb4113840b020a00242138b530ece2bec3d48c59041e07e46058bed073e423c94647a98c8e31da3b3c3c50d8213b42798211041a07dc62c8c0b17da412c2d68b6b09622e2487c8c75092a219a2ecc0a300a215f420485d915f6015c01883b50eba1c2456a45d980a210242eb81e701464a5c325862b0d860d2c3608339037a16246d585a3084e2d4c12385a1807e153e087900a83cf028c1e28051252e1b0c36084ed09e606f42158c650812079c62c85890c7a21a42b985a90b5a31d45f681f70d0e2bec5668ab083cf014405192970856319420483c50b7618e4555842707de2d4c01f81e70aaa0744032834b067213b41a08247041e043c80391fb1815079e2dd83c5252e0fbc27684f3041e07e46058bed1b4a423c2588b8918ea125455840a3a52e01441e280a3084a079c3b3842b18aa0fbc1f5820f030a301a215c6c30d7e47920f3d29700a20f1405184250d861b0427286bf09e606f431581e70496163c30582270c9e168421590f910ca0fbc205820f163235a41cf848716da2cbc234886c88570144212824b252e1b0c35f858f0c16089c2d085630856102c107821103f22c645678b15073e16dc59786a1166110ae028842504964a5c36186bf0b1e182c11385a10af20f141f7854f007e0ed40e98f890855168659381050011153e2c7824b006e00d4586929f1ad2083c58c442b884a0d0435f8773088614cc79486f283cf4a5c028864b014710942d086c30d8206f42c485d90ae6028c432840908162d1c315842b1082079c126854f0792122c343908500bd153e204801503a61b0435f87610ec63e243d486190a9e2d9c6348da30cf236d45b64b678d7e21dc2bf866516da0504436484186960d045f4826904a221025a3c63710e517662c484250d861afc2d685bf0c061d9c1a5834104d217623b3c4090c5e2aaa2eccbe90c6e0944529442b84964a72028d2970d861afc5fc8c1f0b12014461186030c8e30ba028cbf9183e1b0c028862b0c5e400c6134051968e309c2128b47184e16842158bf9183e162494b86c30d8206f42d185d9081a1eb458e8767011e3ff41e68bd900a2015c03085ad16ce2b9c5bd810f02b603825a3c42b0bae2fe460f85890d860d2c3608339037a169c2b9801503a2091c5fc8c1f0b1206f436086c30b4e15cc00a81d303a20b6c5ec9297069607dc573810f176917665fc8c1f0b124a5c36186c1037a168c2ec85990b4e16b46138bd90b8e41522ecc6c30d821afc2b980a310ee21cc2ec8c2f0c8a309c2d08619049a09448be8bd88b472aac43285bf0ae510ae5fc8c1f168e109c2d1842b0ec5168e02e86c1079a0f2c2cc85a309161a5c616442b8d861ea42158c270b4e187c3228c2e97f3083c10881f917f22b9c5ec806920a64a82951c18507d540e602e842720714a866158c2ca53f1b0c36086bf037a092c2c78b270ae616fc301440f806a103a94ec64716692db6204840b16da092c58646278d5a189a94dc21115ed189e3598c0c83b712345f84063983e15fc3a986271fc24a6c2cc85b70b5e2f9462c80630b4a3ff424581db0d354a6e36086970d32122c17b85a517c9076e16e861703b53ea62c98fa89ad301246b44c7b8d423ea46264c6198c21a8463d4fa98d821afc6d18fa8a53307dc5fa4fa99f5219e294bc4f709ca10641258416a52b109c07d88cca5270d2c19c81cd03a6163c1235291a37206f42ca924f251f07dc5f24c2b8d521a845fc928118554a3663a86a118e518b62e3862d0bc94a2e23b92898d422bf2943c1f915bd46e60de85892371493e36186c10752493a2a9c7a10aa6178a942c5b30d86109c314826315a542163609084893b1b0424e4fd38d823f4a24ec5b5093a1a5a60dcc2b0d5a306a941cc3f0d423102940c6c10d7e0b1c53f510d8a5244328dcc6c30d820ea48dc527f8d8613dc1a684ed09ca30b460b83a90cb1103e20783b4a4fb1a1c51b48578d0e215a93dc4a90d3547be89a91ef1131464e8c98bfea4f3155434b52778d861b040de83a70b2a)) (q (ReplayFast.packedGroup 6 0x2ada02bc03500060f9c1f28c4524ee300c0fa8be50b6e1aac62f40358006015c01a80632522000c93b8c350b5a07dc5ee4063842200d600187af006a0b1c02b8aeb15fa46e40318af2806b015c0018595037a01dc57591b9006901de02b800300ee4a441068bfc80ef16ec57140578006165403b86c3074e1b0402b8ff324ee16b4051800918aa31641258d3b164d028e1088077878a1b0c00183a70d82165402b8ff324ee16dc2d680090eee2bdc5798afb1602092c31f8425159e041403b85f91b324a2c1f940778236240202bc00324ee015c03b863f0c6e2bcc2d38afa80ef015c31f863700ee000c078927680af000c93b805701460334078c5a7251d033600481f717d22fb41258d3b1629028e1a5834115be2bcc2d3826915f6109412885bf14a5015e1089286806b06ec57940098012028c01a8af3250e028c004803515e6000c3bb85d706960ce412392770b6e2c045718345251100d6051800324ee0f3401a85b300ae033461a4057806a000c3bb85d706960ce4123834d24ee16cc0518057084e079a02bc00324ee00d42d785b30eee175c1a58339048e0f34051834d01160d041a58267067213b4272834709e6015c5a883e5094e150c1718307021a03c446688ff03b21a445f842e382f20e5c8f7405785c605e402b42e386820d2c13384ed068e13cc0d684b1060e03c4171929501f6093c45588ff02922dda171cb3f166e0b8c5ab40f1946a09f4470403580061ddc2eb834b0672091c05180350c960e8c1a680f113290d3600187af009a0e9c1a384f3037a0d321d1c3cd074630ea1e6c3db00050e8e05185d70c9600d4001877706960ce4123859509ca13cc1ed83e5186a30c41d1820f17fa0e7c6b48c3f16ca120c1dac46515710e8e00183db0f5e01341d3834709e606f42148b49069b0194087808f200e3ed45e58b910255028e001800924ee16648dc85a70b5a18f41f380a281e3109c2128b5281472bac57d8adf0b8e109412890591ff900262eb80090146000c93b80f123722422078c00324ee16fc03d83f28147002403d800324ee0844948863d07e6169c2d485ad00ee07dc27684f3094e2f745f0842503b62afa03bc1f717d901466b484828013000c93b80090b660f8c0284057972a2ea43548b9e806b18e43178c588013000c1eb83e300f6175c93b85990eee0d2c19c82470c9618f410881f717ca16dc5718345186a316c62c8c5f0746015c2bd84250b8e194c1e688712161000e0de80030146493c2ba80770b7200248dc803500f603c460f803108120ed4085875d0e123e741fa849f1706014c03e40f1842200d2051c035000646e4028c211251d002600191b9075200d494b86c1037a08440fb8c5517ca10ac00485b921f1000e01a807b07de00d40018c1700624a5c0de8589069a30e42be8409076a1d5c3d18051044e028c61d84470c561f02051c62f20c501460018c17069a30e42048035006215f41da87530b120e8436186c1037a36bc25780150ae616b40518bdd187e07ec1638bfc806b4a5c00186c306961b0419c81bd006a16248dc8c1715d636ac028834d1872091c20484471876168c2d080f0888f1b0c36085a70ae621a43228c42869b000c8dc92970856191c6214051800600d48dc92970c5618f42158c38806b000c01a8aeb000630d402880cc81e310a45a44051800630d4028820f17f901460018050819b07e45ee4035837a00d406680f115ee163c0ddd24f250d03c61ef83a9252e1b040de8fa901e21ab43538c6918f210ac00485b521f103c61d486c309ee0d3427684e5037a3124626858f0d42196462840cd806a0ea494b86c306961b041a081bd18aa307c579824b0b1e2c9c927857308162f942d8810518b209a4128808b119500d61d492970d861b0427284f3037a00d406680f1183e316420485b10ae6164c62d83df188a11fc2308c4509da13945cf85430a722ab2078c0f1184e0f7c0de86c10d860ea42d885730b26306a078c3df037a03c49278593081206ec63982db037a493c2c98b55189a4a5c276834109ca150c5d281ab0a72278c107819d181a35fc5c541bb81e201ac2dc8f9d03761ab41078bfe837713b42798d7f106503c61d486c30d8206f407885b10ae6164c0fc8bef07be1ab45f040f183f22fb2066c03507521b0c36081bd15e62bec2d885730b262bf4031c6a10d5a2c0424e8aee806b00d4573840915e618bc30785d7252e0d2c1a080630c96292c0dd826915c601c4829928125122c0201ac62f0c1e175c94b803f019a15dc32580f108121e3c1ef81bb0a9e00d459185930d5a2cba0ddc60f06960d0413688371496094c0f340f18c5e183c1a5834101e2153c136883703f22f62078c5d706960ce41238b1d081a08c450c4035800606f401a803f03a2089c27683a9037a139436184f7069a19642bb84090c5a1e943ad8fcd16621a9c1ef8c7a819b18bc2eb8c1f0812307c307929709ca13cc32583df188a03342c98c5b08fe118455740cda52e183c1a081bd249e198c5f28f7104a2292a051c5990b4e16a42d68c3b18822f742e3865303761be2031c24d04a220dc56f4051a11e0e7c9414035985649fa004c6c30d7e48da001c051252e1b0c36081bd001200d42c485a70ae6005425780630c3e00541a583390c56191412380a30812000c5ac82db2532153c58240a38c8a) (ReplayFast.packedGroup 6 0x217e058841890bb3d847e5485b840607b41028cbe869b0d3440a885989a2000a42bce2303ee32aa411c40b1a1d20861898fbc8f430c847af43b5802a008c05d434d8ad2158c1a683b50c52168606c87e0876b183c1da834d1e2e0ea41d3808b079a13241f78645023202fc92f91eb0b410ed61a683b50c1e2154410837f0f423f12410c823085e208242ac4b307990d361da834d0fc610bc3f2434d876a10f41a647ed83622d72313c33b1e5115de73781f91c650ed678b860f0ad2158c1d583a7076a189c20b8fdd09be1e9447a880d103a1fc442a862907ae1fb492f8f41222a1f442bb87f890ab13f426f860f0ad2158c314828710020e0c25d8fc506fe21543f643d781b20f5a42ac0d90355189e3138f170bf2175c1da860f103a1fc43f6850306ba43647a046279e2e190432185f90bae0ed430785690ac60ea41d387a5103a1fc4314851d0a060d7406c838b0d9a1efc1f78f2d0dc60dcc40081a502f20e72223c627088d214e344885690930024121484180120d2c19c8242906715a42ad83ab074e457420c841b0a2a1812414c7dd03621fb240cc29f212d202627f880c900b0c5c333868524791fd63a683908fc3022c08c47b79de61e4a3d4ce7903da3a923d2c7dd086e20223d0c50110091e6600487b68ec70ea4297815d229248ea36ac3690bee1b521dac51507690cae0a08762856b0c5c33383571eea0ad43e5832b163d1dfe03b8d788ee7144c37485f722411dc62fb8b068ecf1ba43c4475d86e61d723b1c3a7075a19dc28984868ebb0d4c8de91be8eb70c540ec8e848e1f0c6456347098406335a37cce2f03ee32d2361c33b00ad1a8619d83968cc714bc908465981160642313c6650c4d194e14f831d07020bf2316c37d1f89189e33388488c0f0b640c182d28bcb051434284ac87470e8c40c45c598ba327a2d7c7930aef3cdc7ca4465870247021dac3ab074e44c2001c5770a921b9c1da800310390ed61d483a70aee0fb42a486ed076a119428584df16c21b9c2dd83ad24223d3c2d7881106e60c6c343909f0fa61bf492a86b68b5f216c430885d10be21542928665096e0c547de44658fda287c56843b596c215dc2a486450dce40342a1852b076a16bc32384650dda0f3425885c48bb312dc78245c590b6216421987e0879b0ea41d383cc8b5f000c43b882910fe1a1c70d842907f516863f688110dca1ff224fc50f0d7e0eac1d6849e8b3310942138d4c8af71a1c437457796c215d62ad85630b85127e0ca849e8abf3d8423e4551814636722a7c29d23d1150629584a88a7f0e0c7f444b18fba06bc3f644af8a1e14ac2a0449f8a5a13ea24ec38b2281111e43e866910a50f5e1c581aa874710d4404400380060e8c2868805103210c440443a38d8a111c24e855b0ada0f5c1d184cb0cf249545d243d78006150c29583d6893b15242ad856d099649545a5400380060146268854880071b14223800300a20e8c376855b075200541d383ed07d636ac0e9880910020d5c1b9831b07221d247968bf71cc61fd412e87fc88cb14348a7405187461bb4315853307520e9c02883eb0c8e19146fa8e151b9e00e43de8293100101461d183a9074e1e646f88dc716c2160431586471bfa08bc2048fef0b8e1dfa001c6c50ab60ea42b683a709da000c5d68b99171e01445d084250d0621b433c8665174901463228050888f13bc2ad856d0d06495433c8ba288570c7c918440f9e5a2fda1ebc5630ab60e9c2e18b44879b022c1f643b58ac615b434b43a38a7e14f47a6434d886e21921a3c6870d690d0628d851910dd0bc625c887885db0bb4432843b10e50bb6217843510d10b8e01d8b7283cf0bc417641db8aaa157c30341bb8cee4902078c35d0bba140c36640cd8afa103a051c0a31b36124470140a3891e12346d0407780ee35dc2308d7a80ef11942318df680c7142c2a14057873a0e5c1b186ee80a308145cf40358a1e4612004c003006a0f9402b800324ee002402885b70199014602b8009181e015c8c98009801200d4001859509ca13cc1cf8050801313b40018595006a0f6c1f284f324ee00242db84a70eee015c2dd8d990d860e9c3608ff30e2618fc03180771586028c625820f18160e7c6b48c7308ca2dc2051c003006a0f6c1f29277001216dc02b8063084a30c43538c4080ef083c03b842517fa30c4620849102f22dfa03bcc3b18ea1234625406380ae000c2ca803507b60f946cc9277001216dc36183a70d823fcc27684f3094e18fc3bb85bb0e262afc55c87af00c6077c5478691096e3142031cb4114a609ec6cb8a9e8013000c3bb80570b76366400487130c7e165401a83db07ca07e40668bdd17c22fb41cf8d69084a2fbc1da8b5e8013000c01a83e500ae00240fc8be08013000c2ca8057001201dc0518da31ad2189a004c4ed0006165401a83db07ca13cc93b85af094e366402b80090eee1b0435f867900c501de001859500ae1b0435f84650cf201da066c1f9041e2f52051c1f916bd01de0fc8bee80c71ab463485f90c7e2b0c0fc81db17b9015e01a8009000649dc2ca8777074e13b427284f3079a0f9c1f28c55186a311402b839f1ad2316c2418b691b3211942fc806300ee16bc62f84a7091a266203bcbe506960d041348c590c6e094452c4063988a30d436186c109da13cc7f985b718b2317c2538425091a))) (q (q (ReplayFast.packedGroup 6 0x1ea60df81bd0f51278e3f7839706be06fc2b781bd03a246343fb81c7037a0c6451a8e408b8b0abc2e289e306be293c2ae81bf0ade06f433d86f8949f06fc0de8839045e32e40fb8e3293c70e6c2e2c1c1038617141a78851837a06fc8b245c5872a0d7c0df856f037a07448c681bd037e1be42e281d10aca15742e187cf110214e44f184cf108f211c42849e3837e06f465748478cce211a157c02f1eb60abc52746f993c61be252cc0d904cd293e2b7855d06be19ec3f78a4f146a06fc0de81c70df10ac60de880b038e3932157c2af056115de0df81bd0aed293e1af87f6905739ac0fc8e2e8563022c3ed42af805e3d6c08682af0026008407580b51cd10abe1af81bf037a0ac40e880eb0026008405a856b055d0ac61af855d0ade06f41ca817f0cf60a24158882a855f0e743b1856f037a338c6f58dcd10f6463441582af1c2d292e0708fd4946b199c40d4a1f8026006c01080b5005100ae0e081c306c248e4015834e909f213c3338882910321343338880943318041b4923893c7080c0f68cc282030d8400981c1037a00840809238921f071c73949098a1a3fc247fd18320ba376c0f88dca91d7206c2ee87ee84c309846c28e4e91971ffc0d787da907320ac333883890f708c41168dcc90a32144334887a91870cc417e48478cca211a395c6770e5523062d5908a916f03ec63e48a991523afc3518ece91531a943558efe90ff243c45b88c10bb6230a43ec441086e27a243cc8ab085e22a243bd245078509b613690a910292126004834b10920904321859c90e7005c00680b68f3b0524187868d06ee1e72438c8eb033d21be0a08f3890db0a7c18f82d490d337bc6f386a71bd11f0e1c587c287fb08841fe4867871603640d248658b0a3e3a430c5191069108e21184250e861f4436e46fb8a3a13fc37d8f94875b08641d6485984323e841d6c2671eb20eb4120485586e6209a429c667062e48f2422c0890106009a001c08f0086000a2e5c5cb0b6215ca41ac4ff0a7520ce2959092906305540af83cc905f011c5a783c30b221b6a001c0031ae920a60018b5a904b000c90a482180062e4240ec003179520560018b929023000c5c040cf8006033a406c00317351676001859c9013000c8ba4801800643e23fec003160505b6001816c8ff3000c7d247f1800645522f3c0030bcd1fa6001914c8fcf000c86a47e5800640123f1c0031fe519b6001866c8ae7000c2b940278006009a3efc4510fbb141c88d415182a20c040f147b19ec22b5a3d2c4ed09e63f4c93d478f8c1a409424047638b061c2632386048d7b002410281f91761189e10281ed17c9181e30386170c22296a303ca4f0c262afa2bdc003070e086414f825d177606641a49179004e483c8d544b1874e24e21e6c003015248921d6c0030b1e45d2046c003011a00a2177c19105de06221d5c3ab081a102468143ab9a0e102c76f43a98752328c0fb8dda875308440fc8c9c874f24440d9892e869b0ca41c8432b97ee3cbc7e74023863e347a00ec309233d005625c88268007181c1b98859102a005400183ab079a21542678809104e0cac89c80bf069a15ea001c003002a007401183a701c20d3430382930fc90cae00186871049015624a8dfa800701541958815099a000a195c3a900aa065400a86070f36207435f85131e9a14bc408875d06561fe21d4c3a9075a12e4331881086830e240ad831f18d5015642c8815101200543b1805513ee1e4479683410c0e43c4408449f8d0e417a1d3c4c9079900563038015074e20540da87dc874f181c00a84b10006131c2668f4f093e12cc40887fd24aa148441040158c0e00541d483a7075a022c42c882f0cc620441b9885507de1a1c84f85bb063647b2305c0d92289181e00a88008bcb199428387788b473ccc7968f230bca43ba2bac6171f8915b61c58e3e874714bc1eb4015802a0e8a223c381088d15a618e8fb68ac71474383455b87063dc21eec4bb2295005600a83ab90b21e9440a401590b200541ee83ab074e02c47cb4447863a31aa178c2f11c7a083465942f18402080c66541d18f62080410281ed1cfd015625d82f0802b156c1d480150ada0e9c02a856901160fb41f784b30992133c2dd85750db219e40e8844706be189c303444790b2205440485630d160d4440e84470d961f1437e86bd06321fe22b1c5630ada1a5c00e905b10a6156c2b68679088e1c2437c4575874e0ea42b4808b0aea0fba2b4c0551066216440a83a700aa457428e841b0bae0eac20c84fd09be3f4436c856910521cb408687e90fce2be43ef43a390b20e8c40a4569901a12ec2b4853a869b0d344308425084e34ba2b8d1b70d1515a63c98f37103a1b341ae87f0876b15f43c742ed84b6079a02ac859102a01543f187e5087a219202ac859102a0bb402a856907d20ed408d4569869a15a42ad864f0c961ba4305405590b220541d48015074e008c1f5805506c60bb42b886e90176045c00e80231ce20e6c1c280e880ab15a42ad860b074e0ea41f683eb1b56216440a834d0ae2215402a8867085e20c42d18425045e393a2d1c22f1cbd01561a685630752007477e8eed1cba109441a81c703da211402a8e928ae30bb431585710ad2156c2b687e30b4610f43f247e3885e10dc3f1486790ee21942f0883490930d2c4244861869a0ea469484291bfd) (ReplayFast.packedGroup 6 0xac08e810080371fbc186801b06c248e43b88284849f094c6b7824f1d450a16142836106dd0a160e081bd06c209042ae856f0fe61fdc080811d0162200c51a867b050a204c2178806850b1bb471041018fb60404142881680371fbc00d923906d21ea600287fe80371fbc3ff87a9003600123f5c6bf23cd1ea62fb80048ee317dc00d4565899a40aa186c7710fde06fc2b287ff0ab6202c1b086bf10820474321830c8ad706fc2ad810123a115963f7856b0aca06fc3d4855b0202187a3d4c7ff0ee31fbc0de800506d21dc400d430d837e378c0de81ed1ba904762b5855d038206f4120811d247102de268900c8037006c01587ff016e0c343f986158506205a00dc56b0aca06fc30f801b04d602fc40b88071e621faa010cddd0f51006e00d802101d215ac2b2861f0c2915de0df857703da081474e482d8aca15742e180b7037a20b40fb81ed03f2022c658482d837a06fc4168e2b0422022c654482d837e022c42d462190ae07b41018cba805715942ae81bf037a18842e1802b0e2f0e4c0e8402b8d7e00ac157462186c60e6c79d83810ade159434c856b0c421c5c78087fa816f02dc3ed481b8bee48e205bc0b7102610dc403480f86d21dc2405c38300551ea669382511a5d151e2638c10816f1ea437380b70a1e03ac00d80210a8e14b452547a9902e10e440340b781d6004c01080b5143202da38bc7f30c26205a30ac8170fe61fac30a880686df0c8c1b746bda1da1d2234ed1d104d10dbe0e181bd10710b660f682051d3500163d487fb05b21a2400242d98f5215942b78698800b1a7416c87a90ff60c4c40d836f071a070c0de8e430d7a0ab4405845d0986114c0a08ec305a236441b280050fde1c5c3c2880f140e485c1178afe901f117424584bc9017206c2ae856f101619e4416469d8f521fec18982d90aca15bc34e880f0d1a3b6441a838d0de620f46f746bd8aba15bc33d87f7146a3b5a16cc81b0f521fec1ab86bd101e0b646eb8d250e910b6640d87a90ff60c4c35e880f0d1a211c40581c3037a20f440985030972214c91e87f70cc2050416c8365050e1fba423c5070cca12dc91e483d8f521fec407868d0aca15bc34e838d0aba006c01284cd108605c43f58149107a050433d87f7146a3702421c4cd0a16403241ec01b004a066c46581710f97022c0c446bd90360d5c3d487fb06de0c4c35e814502ba1fac3e588132066202c402d0c708f91f2e1c692170a3e21c235ec81b0f5220f440988050ff61f2c33086651016050426186bd090a0f6c0c447cb86ae0e3438487cb04f60a4c38087f30fb6375c1869216907b14ac3d4881b0aca15742b78805107a19e434c903c907b06fc0e181bd10de202c33282870df21fbc0bf907a900b1ea41c683248f5315740df81c10ade06f4402880f02c620f433d87f7146a0a1c13d8293052a1ea437c87ef0fe61f6c40b838704ce09a40878643048920f60df81c3037a0c7c6c0833110730b440a08d18900b206c0df81c310721fac3118f4f02b60e2418f8813060e1fdc28184b9100920e640d83570aba15bc1b88839063e19ec3fb8a35107a204c421919d0d95210e40d85070a12202c40184cd07721d8a41ec1b30a061c2441dcf8524d520e62ae81bf0ade06f441c867b0fee0c5c51a8e8303da390241cc48b103615742b781bd1072202c33c850708a211f433284b705ae1f1409690fc907315940df856f038606f40a082d106621a5c17f48358ff6203c405881b0aca15742b786790d3a0c4c346882d8cca3b5a3b1c0630a163952118c87b19c608c41178cde8e13140c60e46bd8aca15bc34c84ac8cfb12ec41a46279e6e449a302c5030a750c360df81c107162962157c30d06460abc2b783810aca1a6430281bf037a1a2418a8e8503da390a302c2af07021fea2e2c50324c10c3615783850fd60abc18683830fe513e630b80c90dc90c363fb8529055e0e041b6830d04e620b227bc4cd0a91094e12982511a9d0abe2ae856f055e1afc272833909ee13e433d85c50c0a0e6c313867d108e1af43848b3d10d610bc43a4709855e1afc19c839b0ad61d8c15846bd855e13e42ae856f0d7e19ec2e2833907361814377867d0cce189c281835d108e13dc27284f3037a1af4384883917851af691186bd1fa11c2633386bf108e13dc27287091073178459e88428e1306fc0f68be88d7b06fc0e085d72446190c366841504d21efc23f883b1e5a130462b884a8cfb1afc2b581bd179208bc6348763040a316a313c55d0ade1afc33d81bd109a22040e38bc88c0b0abc19c839b0b8a13e42ae82af0d7e15ac37686050cfa189c31e88828cfb15742b786bf0cf613b42728c690cfa211a313c55d0ade1afc33d81bd0bba213c1178bc88b8b06f427c855d0ade0abc35f867b10722f240df81ed17dd13e61578339072e13e418e82af0ade159434c855d0b8606fc0de85c517ea07b45e845c58d7e15ac2ae81bf038206f4322870904d217145e38bb1179a0944344883c8b8b06fc0f68bf117d21a24117882c89f30abc158c1bf037a1af43138bbe855f07040e182af06c60d3c50f808b10a10abe2ae856f055e17144f187ef09f20d7c1ca867b02fe23ac1f383e9149e0ac43fb48eb8bae19444758816949f0f9c1f4848489f30abc0e081c3069e175c27c801b0052139c00980210176105c0df81bd22cd)) (q (ReplayFast.packedGroup 6 0x1d5e0ec82e888533d042148a208ea7143c375854480c314ac03047178472009c1e084808e2b19dc7a947038a1e1c0a386c66b1fcd1c163348e088e071b9c2a2410585ba041234ec50f016d19ce262866da25640842a44635877e454a082c69b0209171e3a185c68c2b198436685d7161d179e37691c08bc73c840dc45cb817e1f822e3c7d1213d16e679987230e921f5c8b586ab21dd169626e90348b37022c089458f87fe08e22bfc52f20e115ee1af8ff68af315e406380c313d115e652980c5138908ce11981be835b0abc0d6457384320ccc15282431eb2011401345698e2e24522aec50f0db5154e2818f1521d512fe1b983570f36140c1c886ab0d623ba4924445d82b645140c380d101aa08e2221c5f91ef9109e0fb82031c6107ee66a8ed503f63a82203c04915d100160028614879b001434e43cb800a19ca001c00500050f260028844876b001441843b3800a172a1d8c0050af50e8600283cc860b001441242db800a208215cc00510390abe0028814850b0014142425f800a200211dc0050ff905b6002816c847300143fc4235800a1fc2116c0050bcd089e00287e8842700143f341b9800a19b2077c0050ae5009e0138005800a06e407741e98282133c0f2cbb309e21ee2002c2870009070618281f7040634da0dcc2270009042e0fa820119510416346800081df0abc3ff40cda48e084c16b407d880e01f474b81f1199d01f610581f3198101ee343800080d311f43df8f2d21e5019677490e080c3114c25f84aa80bb0e2c3f540598eee012424240338e224932016c5150db5005603a8f9c800f01148054001800e0004653400780660172000c0331c260f2c000805f002a378403480071c3600cc7098ba71752092c2c7803f2442339c0e98799047608d410785b91bde380c0e081e703722d0412f8d32802b00cc0fc8e12800f00cc7098ba7175208440fc8205041e329c6f08dd31bde00fc11d81e8800300cc70980071bf208440fc8205041e329c6f08dd31bde000467380ef076a00546994001873e387c0198e13174e2ea411c81e91c36000470183df005900060198e13000e00046fc40538d9e0792019c0331bc201940298ca70aa6014c65383e11c0600cc6f080071bf2016438a839f1afa387c2bf87531fc216940bc80a280b337bc01981f51bc1014e1d8803380b2329c02980330791014e0858ca680670164653904b1b42014c0038df9074235f401b807d0e0a3e242bf8e1f24ca00cc6738345084d00ce0038df9081600cc06683b31ba6017c22e82c715da17dc3064059800e37e41d08d7d006e2e9c15c8dd300b201846998ce7000e37e4205822d142a1c343ab803280c301646738ba70572374c16d8e1b045a001c6fc81050c6e18d42ae4059800e37e45d382b91ba61604034917d0b5a30cc1c382dd074235f401d805905b6096c2ce83e11c060fa40aa8e0b1b42018422140599a6601ec02c855d87c2380a02ccda100b2001c6fc8ba70572374c2c085ad18660b741d08d7d078a110c2a9c3e91c15110e051906480f72e9c15c8dd3209601ea1d0c3a1088605fc653444387421c54213c2031ba50e861d08ca7079308346f743a1974e0ae41d0407b840237ba003c0071c2601ec1f38ca6800f0f2c00383c900f6329c1f2802c80f7001c1088e130406374c38a8def174e012c03d8da10aba07ec6f0407b800e084470983e30406374c38a807b028a063a032c1ed1ba500b63568e0a800f01941f280071c26019470584271ba600b41cf8442805b00b470944438d5a387a032c065194d109e00382051c250f2e1028dd280cb001c02ec2111c2500b63b88e0a800f001c0328d3300ba35f407d8427078a2e9c1f383e3194e382c01681f71bc201f43818fe10796028c039904b0ad20e866f782011ba501961d0806500de0ec465343a18742374c1f38ca7174e15a41d8c1f71bc10e861f38203194d005616d8e1a800f0f6470140018812171c319859b0af20e842128015000242ac57883b10ec2001c01b8dd30aa635f41e4cda31c3d005621285c70ea61d5c7f087a70f461dd41e486190bc6110c1be850300291dc63598dee8e57140c33387b51ee91c6e190869a8e2f249c7ca891e8d3b029c3f387f9234119ce0cb87e70691197e12286418f5e106a30ac3870432099c0ee86bf06d218543f38197235118561b486bf070e08641a48fb910b115de045818e8adf130c395456b8a3a43c22b4c009117915760048d4286df12fc419434b870215a20ddc36703750c3628a86728583161481342bf8a52355208ec33d02390ae6004871a856317bc59042858d7e3002129c5211ced093e09e82be838706cc89c41c180120ae20dfc009058104761a5880c82030e0441f402b854e197a012d0e50f21006e3fa853a80270a940aa8d66800b1fbc00281c31059001600287ef0036004c1b087a880271ea400980250fe639c41c188491015006e002801b0fde040408e802b0ad61fca015c02b0fe504060df81c106621a743f9402ba3aa0402002c7ef0056001430a87fe800b1fbc00281c386d2206a0dec0b11809001600287ef00561ffa080c8cb000a207a015c3612472175c017802b0202191c0df81c1038606f41588717069d04060de81c106c248e4120802b0bf246041cd83810ff606fc0de81d90aee38cc3208203049e043c663402b86c2) (q (ReplayFast.packedGroup 6 0x34aa414d1870192239a2b7c5130add204621b8441153d1fa63f48aeb13b91fa606280c7137907a6408882905d60ad40f4824f175a2eac12e82930992383428e84bb159e238c3f489068c9f16fc327481183d20a4c15a8365049e14cc2f58c190de6203c15781c9102214540558c1515fd20461b282af0bee2edc052824f0b3e097457d922683d3132415a8829119e17e40f4824f102238341498afa9023233c15a88290526093c29986f3176e20442ff88a5063e0c6c6f348a5814a452c4524811976e093c57d88110d0a04ca467c533049e20a414982b50dee38343128e1d0976233c567c1411f3d233e467861711f917fe56785fe90ab2edc3794829852615fa408c0a510a9186e1c4882882670574485913b0bf204cc20e861b0e520d9405e8aab067a3d2230dc0ab01c515fe45e889284cb16d42d483f281f72eac585864d0c36187407d881104ca34d2260c453094e01d481d416d8a66093c15a8c190bf2144422981950a5e13ec1ff852f15ce05b486481a7004e01c4260857e95f310dc57c4aff8e52271257ec94907ba2502182c51506092be621e89828e9b12ec4c742b58e9a223c57c8aff15fa1d3412782b5113a10d4217889b046a224215ac0a5056a04b47cf88bc95ff1d344494afd8e9a093c449851b15f20d4c0528afb00370c5c1b9801a95f712ec44a4af991161d36579824f086e110421e8959132a260c8e5874b0e9a3cdc4c79127046a265a3a6c4bb09fe1d322e6c4bb00350a162e6828495ef462436d4af3886e25da578d1b312b12bbe281898095db13fc4bc4aeb818628f2573c3c10166106a02ec21900b9197e059865e87e30efc1f84ae38cd2222a56fc04100960622555caab0156009a47ccadf086a10bc47c4adf920210ec4784ad59e6e2ae2536c3f307da161c1e148a591c2237c46388a50192070a526c0c3018a29322e8c5d1012e100a534d02d14da19945344ad3888210f454c4ad18556158482d4acf89762b3647e832b119d238e25d88e291f723ec2178902958f22b47ca88a291e723cc21788fc921713844854abf8baa03ba55cc8ad114e11f445845ff897622b22f7c5ff0bde03ba555caab004d2ac628184ff120d20a614f8695105111be332846e955f0dcc1be9262835b0e2c0d64aad8f5e348c23f4aab8fca429a549c163004528660b08a18951f12ec54d42af8bee3d620d5c2a50fd5059e297838b035606a40b382ae950710dc21e8a96865b12ec4ef4329899204ca127c24f0a660cb48f78329043244543d0888b111a154c44e917323ba28de44d88910862224a194c24f065a14cc8f78329113a28dc4458323220e192251bca37049e2224299832d23de147c1b091c9149f1a2c4464329849e22241968a4f111614cc8f78323014a0d843458f29111a0cec87586890fa21f4c79b873915060ca418a904695071b2c78686611fc62252527c24f065a14cc8f783610d16292e2a9888c946f0cb41278884915710d4455424f865a14cc8f781b1049e21f251ac163088d093e0d88361049e249c514c83f0bee1ba436a833d04860e741639188849f06c41b0868b122e43ac3e88f370a063dd448a83230e5228a448d85f90f56093c05589c4945306c450fc433123928660ab8026942b0f4c1f649f78aa6231a4f4c66913c743ac344830f1da127162648027079244b2475c42f11cd232e0388026865b127419648bd885e2242173c68905ce43aa196cadd065a06d4441c27d12850cb656e832d110309ec444432da28602fc8a0836d2292237c464868921d60c540ec87d30faa1ce43979047065a096430b88e688cb21d4401883306c621c42fb86d508ca22047ac90df068a203a440c881112e24844a592291ffd22064198875238521c6438889690f70d8c3454875900620cc375889713421ba4438c441134521be1448a2890d72f7c3c848598d3648a468e4857847619322cec60f0b3921461dc84cb07d9163e5d78bb303ca49442c7484f9ea6203c1b485f51eb201144008d228e9b1d344fb484d81722054674483d934620ee21a89909007269444b8803107920863448a829007208444b883310760e0c2f3880290973da415548458d122a4a410c897104220f6144893690432684419883b222a0d8441048039006268a41dc89704fa252a41cc1b1124120d613e881a9067225c149897a8e0b12ec38248318ab2426a033c06702e120b626890da904b04fc0c543bb8776106a410c68b12ba154c4b6481f8aa628da40ec35d0fdd206e344927c902f0d7428e87ee902b261c04f893690273cb48b88990901b1b047dc480b8256009a403cbf713211e7e1c1836104321e7c7af480388722642400c38b032a17e41b28219161624145b18841016608ec5dd826c8fff0ebc23547fd8a3626423fdc897086e264230ac6150d951fe62eb8bb28fef0a7c7e141e3a23a078c03990c48feb0e2c3e181a902a60aba3f9c25f0ae51fc67868f6121d51fbe7868f850cf9181679983918e921e443df83910c0a1ac43844059839a38d402c47e986ae39647928dd68fcf08641c3825d18522d8c42081df04bd1f6e19e8bde8f6f0eec8a347b58b821942151c457054517362e68f8a837306e484847a98d461b2a3d3c3711e851e8e047818917d600ec01347998f6e14ea3bac0d501a2009a3b8c38b055e06920b5c0d502d51d86281883b1ee9) (ReplayFast.packedGroup 6 0x12d4430457b870215ea082c48b020923660d78be6855f0da41574465800e1192050c0eb014106fe7af821907060d241b081be8847149421145a38a3a168a466c841165109b61c5826c87630d941d848c7976e255a462c3690bee1b6a43cc42f1239212621d8809885e265232fc9750b3f10bc4bb44f592fe110e21a89768803100454c842f153d100621a843b152d0eb62808944873710d451e42f992a23f2c494424f8426045a111c9010c262332099c613153d03ee47885e1117102ce47588e481571004111401781fe04cc500400781f6005c83b80fb002e0e0c10c8361075a2b7400384430bf202ac420824322be19140598321046614fc8038f35199108ce10c8aea81672b7422182190706457c05980ab14320d842fc8243108244541198feb03a61ebc2ac875f09e908ce322861d06c208642fc8243222a14fc61987af0e220fba003c0fb002e445456e83ad0dd20e0c10c823306c2093c32f859f0642058c40688cf04be21040038243069e14fc53f82f90f5e0e6c22984c315390e6e90c851d07362bec29d459f81f60eb400b865f15ba44541c1821906c2167c7f591f910920d3c15585590ac21fce10c8ae716e9167e07d8017075a197c88a838304320d84807861d0c86291c7be8243008a465c83943ad81f6005c3d0801701f614cc56880fb002e445456e8a5507060d84807853f1ece3da440483ad0b3e0e0c10c83611efa21048e791f68cbf00bc3f9834887371e443c98bdb1e6e23e200bc23301f60e6c00b8add049e2b3c43c85ff91120cac449401781f60d84345824f046603ec00b839b0ee62b7426185ff0bf242441dc8bb30cbe1d7c89f83ff143241d481e45ff8a3a21e447d85ff13ee0cac8e488e08bff231419588d88bdf17bc314439b81f617fc88180fb06c217fc00b88c707360cf48ec48c7846603ec56e8ac68bff03ec1b080170d1608cc56e86e91562093c5668f2906da17fc7e2914b11c2185c4634acd81f6005c1198add0dd22b1e127888506fe2ac444e85ff159a1bec7e288c50c2e236247ccac7116100865728ef8802f03ec56e823301ca2c0426188f9002e0c8461280209603093c11980fb15ba17fc5804b078a3e1fba582c04107852c0628e80a50a762a043c88f331e5a158c5804b039bb207dc6504b01920223447e788ae804308cc127802095ff184c31640218c4a0084540c8d1086a2332119c0fb046641dc5404a8f8e2216b41f74a8181f608cc1b0839b070a093c07291d294a70ac42e145ef843a2e72119c0fb046608641c18add14a62bfc221915f14a603ec1198aff08860d8410c85f9048614cc12785ef222a2b743228a8089eb08647b182ab151e13d41a74aff8a6603ec1198ad114a52a3e26484aa8bdf0e0c10c8361201e14fc2d985ef15a2110c2fc80ab04862a3c575c1dd054e02341a74ad1a22a08648ee86ee94a708cc52987a101f5294e07d82330142445456e838304320d84127853315a247e47f5865d22be294c15585591ed22b9e0e9864304852b46807853f151f16cc6198c8895031ebc8b14a55a3f2402c32e48cf83be233a369c01115a1001e10c8361000d17b636985ed1c4d294e1c182190fd6291c30e86ee948f0e0c10c83611fda0d3c30f86431081028601780a10fe7175c2cf42a7854e077c3f949c58cd227ba00bcf9f027e04e44e28017155506fe0df8240846703ec1198add01c928be2c1919885630f442d484ac846703ec1b0824f086e110421e8fd5191200ec5298a470bf202ac119839706760cf412184c90792286439491252312101c3cb42338bf20d8401d8a55072605e4119864507d217041f385bf056203bc22b875f07c212a23afc4df208508ce7ef875f0e2608cc51781d2948f09f45234a5384fa294a52ac68b1681241e1a1812b0fc9239e1f983ed0b0e1f02471c5591edd237e19191a2919f1a5418148c98b6a41d2452c041007a120242ac9511eea24fa425c343043a0c0434980ee9023404425440f39a6203cc65240079efa001c12142eb81860baa360d1a5048d05b61a7816d23ea12aa2f7c6c10bde21023f1cf4b0fc607f462347e39b9607bc6ed477f8082494a32ec21906c242247be461b886e11044ca45eb8aaa35ca279c4f502d911a63bf8e0908d237ca175c0c514a90ad60cb8f8084bb386412241e987060d84807853f03d23da47b38fed0fc507a61c1821920e6403c00c884a82db13cc32e834e82670d6c4c040fb83d2223c2f5813303d20ad412788cf0bf22eb40b680fb04b905b646785eb02da07a444785eb026607a415a824f0a66233c2fc82eb04ba306407d42eb8266233c175920503d2093c8a4843715022a3c8a545eb83d2223c0f488108aeb12ec4bc425d81ca1fa469a4133856a14cc09988550bd504ce09981e9056a093c2998575014a23a42f584bb04ba2004453851d0de619f48a585150f22237c60a919e84bb07a42ba88e9097614cc34f81330bd6029415a8365049e1bcc8a582af0bee237c2cf825c8aeb04cc15a85330bd62c2c46786f31ea619bc11d82b101de16fc3894133856a14cc2f5885503d2093c09980a5119223a4473837d097615d2099c5eb0a661bcc2fb869f03d20ad412788cf0a2a3d4c3378675099204cc4528437151d04ce2648729032a04cc30d90750b6a099433183c909e202ac20e48cf83d22a0a452c0e50fd2)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x32d473581ff1c5d14c61f7924521c50e7e008800d02e1082610481f30416330a104ce9b03e233420fec39f03fa08240f78e9683fb399c0fe8e2c873f3b1471e81f31d01003e0078a1c84370da405886011eb23e6c10d80818236045c04080e885fb02b459c423d82a20bf20e2c1c5148609fc55441c5852a269a094cb5306d204a40e28f53037a3e6c10e823d044e0b1c2df87130b66022c664423d82522d4c0e281bd0bee23d40268d231ea507165a9812906d228a44be8b53047a2c044918b530252071411e880f176e36641cf872915a2141603f84c914290e7e5a98129038a08f458091f1176e14a41b9898913362684282899285a7022c0c341e1867a0c7c0b187290856212c0f087e48593063c16481888557091412381c9067a086c15c81a9034a13a406a8b49120d07165a98129047a203c0e281e914c62c04155851312fa04a45a988c50cc20e7c4ec89e7139e1494169439f92de257c294812916a6231433082d386a61a248eb873121dd0aae5a9823d160204a40f48a63101e07144be892312be0d4c294896f13361a2414e8669213a43ba0f4c00501ae2b441e581aa82bf057c0f4423d96aa25f20f4c155042504a63ed812916a6180405882451ea61eac1cf811a82532d4c3ed83690d1604a48e19077073a0c8c4f9412996a60da43ed868b025244541918f2906760cf41b68a1b0c4a08f47938d9903d20aac5608a5d1566185c18a8ecd08123ac2155c68914a21b7c3e986fd0d120c542de827f1fae3ac435d846114ad08f61b485fd0d9e3c64169823d0c4a07a441f8ac114ba2acc30b831519fa102c75841e9952a09fc51c412996a60da43ed868b055602b409481e904320e0c12181d3046f15547b38b7483d304a45a980ad014e0da434589f322660ae486281a9021e447426f86db1a462a444d3412996a6029c1b4868b0d7e175c11b823d005e29f458083830fd607a406b810f042604a415a81250bda0624264853094fb02b405389f315ba0ae455e90c5021e447453e8a9195ba1a6c548862514a2109c66a43498a262bda155cb5306d21f6c345834905562d4c1b487db0d162dec56e8abd107e29f652e8a95239229f25bdcb5306d21a2c4f9c83f13e6297454a8a7d16c714a48e4483f84fe25323ffc08b02351f6e5a9926d0fb51d063748345873a20fc1a242ab84320e0c32e87eb00221b4c1558f690ab50b868a187290ee90b6e15c84e109be06a40d3833b01aa1dd416d812a84b30dfc10b861701921d041708258815f02bc08d43f78a4212dc228909f0b8e1f441fb877b0ffe38a25a9cb5312712d86374910296a72d8c5a986e91e762d825bbd159030d094e1ac821704a52dae2898b6a96e7496405d823917e52dc6069915091870ccc4614b6d854a04e48524b6b8bea106a5a9cb5312f9106e1d0841a82cb0e240b5816503492d8e5b189a696d340c43b281108697022c2678190863b0c7414f922f0b86462c2d4834a82cb05941d0811696cf1a6c548800096cb133c5874b63851624e2528c61314a12d86139894c883f0d9c7cc41d583aa442c20f4b5f899e0ee48a345fb8d0a2a4a20dc41b083a0f041ff802683730ff47ae81df03710c162fd83048fef0c7c1c487f68e433f24390904496bb058c5adc08b17712d66289866111892d5e3438ed118ad2d5613d894c96a70a1c49c4635804e08e431a42538c2e094a5a8c23903111f6e3ed8988960308645804b4d814e084c50c807f031d1f6e4d3843113251d5e1a187da8e771a3418a81491f921cec3ab467f8cfe3eea580c60b07162c025a5c07f004d2d2609b813d004d2d1e18782549687148434390ff1f063c325a0c66706b6019259fcb3f0235124e249842c967f496404780e888df114423745a588a2169259ec1c9004d2cde42e909e966b04b409547698326148c25b84510ed12cc62dd83ee85c30b8415f47e78a16120a3ecc21304891c061b287e6869b14a41b8868906260fec87780bf0fa61f6413587390e02075c1a682e48b8f11442e34a85950a472a09ac13521dd2cbe0008f511c121a9c7084af786d22bda596c3690bfa161436d4af7a2b62bda594c21923112c9e6f5863b1bd106ae10c838703552c8e83583f49643183470b472b8d1a1caa26cc50309b1218e1bb868d10c52c7e10f80268ed343343b44b1da4ba260258cc2031cc92ac610f8ab0962b0a544d14b0d86121a1c3954b0b8d22209a584c43b13451ea650987a89603036483c886695f7284c62b894095d71a6c03d479f90ce0f5c27680d90716065429f8fa10f3e01cc30e905a937710bc4c847a998ae26ea3cdcc5712851d2e3439266897f0d5c1b9851d0f3612fc1c8874b1e5a3cdc3d492488d7b1af46eb4ae7886a260a53fc21f14fd2a7e1ae87f08ba3174454f840295a3084c1574acd8c76017a563cf3f11252ac61c38ff68c9f18743274a9f844209a254ec0d301ae009a119c00904652a6614a893a952f10d44994a7f822e046401d80ba8dab10ec49243458dd20d8c36a85f7048e0d141214a55a2d243aa478c8f10f7d291e2ef8e38907f0cf441f4a01912210dc4c149f78a36207247cc42f128d072e2f981ca91e33cb45fb891c813f027c67448119022129a475c7911e5a244c79f8946813f222404f89288c6b144c31a48e5870214cc02b40b3950602ca369c00d0da50b9e1bc82e690c3) (ReplayFast.packedGroup 6 0xe4425d8a269053140c54842fd8a6628542cd82fd06561d322cdc4ff0656263a17ed207038602fc17e81e10162166a194c0c912650bf600388ba83c3070c06482751265072e0b0856f075a23d456785330de61ca441488f106ca17e47cd80b105fa1f947fc81cb03c2410419448f18a3e0cac4784829937e2a9425d882891eb0dec2998a15137e13fc25d88f4937f0cac54d49ad95de0dec47ad187019225da478caa115362074505482986f6481c41441618ade0eb40578160915f02c43ff41619242058448c8927115622bc22981410986420c33088f1183922be48f88f108f922ae2818926865b12ec4d94161865a0582238c4ff123d0cb6196821b04ea2442196c007135905861b387370cc217d48ad89df0a3a0cb427f837d11561b8c31687d10fa644d43bd86fd011613240b08309063e43a44e941618e5206440c7812d027a058450c847107420ffc1d78f7e9157185c4ee48099012262a41dc085004d1eae28184ff13dd15be057856f09ea06cc49284f503661eaa2b7c56f134615bc41d487d89762ada2b7c3ad0ade13d414189f3135515be43e83ad09ea22ac45784bb0ade2672459c4ff133922be4ca88af0192262c28081c2915f265406481c309fe09d44ce8715127522ae1d68435115e15bc21a88ab131d22be2b7874c915713fc57f487d815e206e49287ab886a247238ec87d115622ba1d6c19f127d0e6e14f8b76833f02bc1cd83ad033e0c8c1af875712261a2c4a090c30fa61bf418a82d112920d2e0a0834a85a312ec33290e8833f0eb4191835f0736140c05789130a3e22cc47a8141137e1a2c794833b06da0b4416a881b0392198439484c3169a062c3d581450bae1c740cf49bf864605041af8d971e52206c19d84c322b21d3a47ac35f0a061a2c57e48b3815e0e6c489850311661194012c02524d522ce057839b075a24a448988b31226140c3628889087a251447a926b159e200a47ac35f0a061e443c98f331e6e4984330924112822cec4a348b3937e23d445949bf8a3e0d743f78948937b12e440148eb899219621d6c0af075a0e6c28184bf12850e6e1cd895116c21fda3abc91303622222282c6c314350e6e057839b075b244c0d9894287370e6c4a888eb14e90e6e057839b0a0a25442998757075a28545c947578eae0dc44fc894a8eaf14cc52090e50f2249ac4308501147e285451d4505937a271c4e1837313f214cc28084ff137e28544e0439b873602bc48989510ade147c4a18b930a761e444fb914b172a17dc2b783670e52250418f87571f36091c79382131b3214125cac287125127de00389f6972713fc4a449f791120a34494439b873627dc53ac4b9129527de057839b122625444a1851f13ee0eb429d87911e5a15ac4a549f789b214cc20f48d58292218a1cdc0af122625442b788d5073523ae2b788d48737253c1cd856f243602bc28f88eb0a750e6e299841f129e13641cd48d589762522435c86b0a751366494828f129d02be05784d9127e3f1c4a147f7929e10d44a341e38ac24642057c0af14ae1fdc05784d911aa19044aa838515ba0d84345839703c61a6c184851d06fa27dc34386e10fa61bf425c86bb011633124fbca75085e29c246ac0af11aa27dc8da837d15ba25744b18957166e24aa4fbc8d5236a02bc4fb4b8b80fe035408c49f792b224ac4b18bf70a060d743e88f370d9a1b2c78685d70cc22d944ad48d5815e13644aa47f7815e09f426c88d70fee0d841c28007112e0e5c34583090e3623540f186870972315c0ec87d31d2a1bf40c28cc50d751fde3fb80af11151fde05782771255100663190c485c326044bb892f13ee25e2057c4d917163f1c05742ab84e624da057c53305561bdc3fb8625015e1a6c099c8211e3a185c09940af85560b8404280af08010aae155897690431a1c41042ab885e25d41558273125d2e462fa87370cc20fda5c5c4d917152e3e211849697173f1c5bf4b8992ea2e0e2198976970318544bc4b7f95e6223a5bdce5912d123e662b846489b3136449f88f909b2295e4ac843512c11a36189868c91f3136452b895911f2190413a892a8e9712e43a548f9885e255a26cc27b09b21c2647c894489b31fdc4a08947071a14cc26c895106ce28544a484bb14aa10d43308737129d136687587d11e6e0d5c3f8870909b225245aac6610bae2d9240dc69b103600025a9d0c90276049c8414ae790922b9a59cc99d086a263a568c69b0c4a2b4457bc6250d3648a43038f1c95a31a1c78e86170c26265252ac31314a92b0625c84bb13312af6498842f12652ace4b3842f12d12a5613a8936952309d449e48458d0e211253ec275126919462fc8ff91f36194410e904887770e841dd4a6395f6201a155c0b106ca17e41554a5d900e21744c34a5784f6222413d8437128d294621b89588d1b1a344234a43948649aa45dc0a51176147429d82750f22103c45c48bb871a12e425d88330ade09d445d4a438f223cb42b54515897220ca20fc5150c02107a51cc437126528a601d9028943b10dc4c74a1586ce19dc8bf878893f349ac8dd879093e7140c25f49078d22284c3c1c783088923d621b89f88c8302c42fc86410379212e1bd90988e7b1e7439e91e28e2f144438b483f876a2db41d0480b810a05fc40547dba0620752389c1ff1a6d17f60aa91c48b4b141c2d242098412)) (q (ReplayFast.packedGroup 6 0x461c064832d05c224cc13a89ac865b0ab401181e109720ab4170802303c2122c19685031b2e0d32196c2ad06460d7c1688023033e0dec0a08fa7028a1a845bb42e1855a0b4417081bb0046067c0f0848b065a09d429a892c85c30b44299876706461412168c2ad004602bc0f0851905a20b843d5848b13da0f7429d4329923e244440e892685c30b44156802303c2481425c8329055a008c0cf82d103c2146429d87931e6e115413a82e088ab24f449a847d125d0ca6156802303c212e419482ad05a24814011819f06f6078428c853b1f4e1e4c0a281490ef60b4c0968d9712e611bc4b54329855a0b44902802303c20ca424589bc86530ab4011819f05a2078428c92070ca10b46156802303c202bc194819f05a2247a194c2ad0046067c22a832909fe29f45764329855a008c0f0848b158211540cf837b230e0324194827512ed0ca6156802303c2122c560819f06f60ca48c3465f818636c222ac2ad0046067c1bd81e109160c8c5608b6108aa0a7c1c0865f09fa22cc80986610d0e2f7c2de87b30d69197e15681e1033e0dec22a8381053e122c56083230a3221aa22ac48b158227e426a84ff11aa25aa1eec7911e5a315c0cf42d386460b4a1ddc2ad004607843a5819e84b30dec4fc402384b2008c4dd83bb12220d541ee88ab097e249a1eec1bb0d7a245a1ddc2591376445448c434d92e614d44d2425987760a1c1dd825900460d3453a84bf12790d363c4915b0376190c1a6892c8777008c513911507760a7c0dd831f1a9222ec577892f130225ec1ae926b0f263cdc7e586cb0d9a25d433085d70a22115420d43bb804644540a0832d1f3e197a196c9650a6a25ea12cc259050e2a6212cd11509e9033e4ed8a1313e1008e01183bb1376205c12c89f313620dcc238832d229627e44d780cf136909664dd8023077626dc28e89bb00460eec4d98471102e0d9c35f832d0cfa452c3c88795135e3cb437e831f13de21b43308259136a15ac88a89b084b3096454943bb804628fc011893509fe0dfc41389f907ba1a1454989368047205c01183bb137627cc1438918819f0d9c18f86bf13de21b4337829f202a06046a4838702c6233c04680ce877726ec0118925222a0a3c48c42278bea089c04d80d70776009a4f9c367064627ca011c287004644544bc402389fe44542ba837f104e452c7d3868512ca05140114817902e481454f9115097e24ba54fc93d102f26ec40b8a9f222a0d7428f82870fde25e254fd115050e260254dc4371329205e4938817123d28fe25d8934944f289c51f8a27222a2bca53ac503127928fe88a888e946b19944bc4a278526282e143888687230e4444245ad8e22416c2d683f293ef43dc37949f38dd2437a2dbc7110b6e416a4f7c29f1a922d244efc1991561274e264908b07dd26ee4dd89d30ceb219c0ac81530c1603641c580850ce9274e4dd80d9023126ee1c589bb053e056c1a0831f1a92359c0ef91410e5a451427480db1692061c0958771007e413416b49c3899202240c649bb93760e2c8a089bf95d620ca4ddc38b1e5121364268464920701ec401477797c625aa054cb2307ea170c2c28583161d026e10f80d307fe02a404d461f8e2230cc2dbc5b709590c162aa85570609121e790861e88f3213440144558a22115409d8b53090e1ddc23c82d691eb3ec484548f187e60fd43888777195d23ae0d281a920522f4a44fcbd3008e1d7a431c38b20f2069242bc26b04ce169c08e47b5a45e2e32327cb19199908b6327822d0f6a215a426c48b15d519d658f90728b6310dc4cb43fd88f616c4135422786ce17d439b86750cde08ec1fe826b0c9616b411345b184ce3da47b385b10239212610c836522c11cbe39787a98c36226a397c4350882224a29acb1102923ccc3c8926b09aa14d443142e98f223cb43d442d189fe1d2a12cc5bd206d07861d680af03c20d7c16882e904b22d847948803067a3e6c2cdc9bb130d09665b08d97124224dc4d2896d06ba09644c843a7909a225a174c2d1075a09fc4d142d183c20eb41d3832310921cbc28f8b611b2e10bc5bd899712d21f4c34487390dfa0c540ec82d105d2166c4c7472f815e21e22cdc4c302822c5a1eec92d07ba24d22b7c911124e247c54f8916874f07841d683a706461cbc0d8859b0ade22446cb896721861f5c3918983109605145ad456f83620c8c2b786d906be001c443889d06ba224c12c8a4e8b37166c44f48ad952e24ea44fc1b1000e226c13c88868e5f07842cd872e90fb26141ee8966822f046408b807f07411cbe1d683a703c2147c2ff8bbd0e461f5c5fb8ad716f61a1451a4651913a225440e8886874f07841d680af0b36246c40d86d9124e001c56783a7123918160428b4a8b370c8c2b7c4c911d6022c3ff81190007000c0c743a797ee1f4421b8f37113e40244564391886e247210dc32b130507860b0827b075905860b0865e839710bc4ba4161839605842b783ad015e0e440f081b306f6147c4d283570c0a3f3c4c841e18a6620cc50a821b0366166c0f0832b10f90e460e5897a84b3064c5fb87d10faa1f5c397872304b1072e1d680af039644d445782fd84e60e9a0e5c1cb02c215bc1d6853305fa1bcc3288390917705042618c088e9b032406189028ca30d943288464872320a40f08acf07223f3c3a6439181fe0dec28f8f3304ea) (ReplayFast.packedGroup 6 0x2b7456080570db20eec39691450642056c26f84eb088641448f090290286062c0c383e50831110e39684e902b60c848a28add1006114456080db20020ccc174822d0fba04b40c3812b07910eee36c802305d20e2421b89690aa6265a1c4ca4b11390ba6528888a80af0c1456e812f10e20c1417483850a66015a174c12f05d10c16097830510660e2425d91410662452401184450776111c2a98442888f1cdc33089e2871304bc1828833093a016a182c023025e111425a84510e5e0c14396914502b6137c275838908863e5433587dd0f8a04b43be846b075e106404780b500762c340c34389825e0e22222c88b036a2552221c981036a22721c4c3050712056c2fa8442860b0eec50986910fa21f4c79b87810dfa11140a282fd015e3e542238951060a2602223c5f508860cc439b866107c70c3c8f142fd80460e2c22185d70bea005c366822d8b6222720cdc30f0e55015e1908056825f08b41c680eb033606dc3928719025e044e08980af15ba0bf456083e3078e25ac2a9899e87c7044c1c283210d160ccc7e143c794c61f4479b8f95134a25cc334830f16ad0bf636c82731159052e8e48968825f044c057892906b2252456e894b08a212d44a382fd015e066c1ee89511f2a1f743df812f0aa62d0c343876f02960f1c24b43dd8db21fda1a6c4b50fbd0c764a8894900d2252a182c7d11e6e3e5454842fd8a321ff2116c113045a24bc170c273128508b608981a584f62e520cfc1c71251016e27a827b09b1008e011853700b5044e33a886701b205640a9811282fb2b9c40441138742044a02dc2ad00b602bc2d081a482c3284c4d2405b855a016c01182e105fa067a02dc1a5063a026c02d8161053e0c7c6a48b4903160554113416180b60c7401181a505c2089c00c8729243e022c3ff85ad11e22dbc657405b863a008c0b081a50a660b84258805b02fa0a84113921309e2116c11686f3060a17d411d8e2907c6192a150c28b1249016e0d2831d01360a8414f83871a922d2411387290bfa0554009805b24850a8618e8161034a14cc170822700220a8409b872912421a6c66d909706ce1bcc3438ed8863b008c0b082e10a660c74258432d8116046408d80d701a616b405d80450a7232ba18ecfaf050e10bc4ee426d823a17520fac13d011206420d2c023055a0b8489a80af071645040d2872d053e45141a0831f1a92056c27480db0c462d240ef825b04c609b20d2c2e100460ab489a80af0716450441984b905c2008c89a82ad015e0e2c8a088330d0e1a6c29981a50de63c241dd832d0639069615682e1004644d4057836703ea0c7c0ad81a483eb0b840fa83dd00460ab489a80af07164504419868706990f7601182ad226a02bc1c591410a290d361b3802305c20ab489a80af071614cc1dd83dd0bea110c50a81450699110e0d4889f11d50f760598af914150d3650987d30f020d342228737143a198452a88e8877725940da888c834b0e2c0d280db01ba2d241dd434d81662be41a643bb830e456415083c8869b23cc3c1856a83eb0b8401182ad03ea02bc89a41f585c2008c89a838b228207d4396829f228a0d0418f8d4902b613a406d8f1f0c462d240ef825b04db04ac0c3904d04da00fc16b41f580460b8489a838b228220cc29986f70d3607d4343832d09723c22196c38b030a05f466c81a5042207dc06e8f1309123a9a0fac2e10d3620cc29986f70d0e3b6410681f5041e336475390d11e250c7618a8ed885d31ea422086870b7a10d417488e085c30b84156911504e6067a174d0eb062a47b2170cfc702c22442169c66500c90b4642e8e58844f026c08b80d7074243d40134161844e008c0d9837f0a66066c258816113020d7415682d103c22cdc0328faf0cc219945bc897885a314cc0cd8023096206cc0b0898106ba0b443e88f37163a3c342e28faf12f219845bc42d1a186438456b89650bf625ea113c35f02c2066c15685330646089c0cf81e11e521a2c19d82d105c20b4c4b542e1855a0784245814116ee0e7c84b42d389f2263a168c2ad03c2114425a851f03262bec34381bb0fa625a43c08b8e84df09cc49a4227864627dc1ce41bb8292241a0b0c1bb004606cc0cd853302c2285416941618376008c0d9837f03360d9c28f81930aea25e416881610b8e43843e887d30ef61e047e48e7b12ca051414f831f16ee2e44096826f1f5d05860d9819b226a0ab40b0897b0e52089c0cd81b305a7167c7d742d1804606cc0dd897f0366110a0ddc53306462d842828b6116720ab41709115033e2d84168848b064606ec1b3851f05a60c1462b87d30f0209e473d8fc9028a25c414f8653088e421c5c642d389720ab488a819f06f6147c0c982791316171c87087d10fa61dec3c08e7b028a09bc09682d285c30b441918023036214cc87087d30f020b8444a8a1b0ece1b0a170cfc91b2e2232168c323055a43dc0f041bb86ce008c28f81b1055a0c8c443900116c2067c0f0893b18ae1a1c3e98781087624c40458305165624d487f8fc9028a067449682d3088e194c5c3831d18ce31c2011c2ad004602bc0dd82e111560eea0ddc1bb0a020b4417082ad004602bc595891a83770ab401181e109720ab401180af05c20b440dd81e10a320ba429d42e1855a008c0f084b9069a0cb417082ad0046067c4148aee869b0ab4011819f06f6))) (q (q (ReplayFast.packedGroup 6 0xffc38b401781a2054405e801715ba02e444b880310ea20541b1839910b1005e05e8af9017a015c0a880d11066056490e8023002e14bc0ae903d0d0a23ec05992490fa23cdc36688bd01f5056602b815101a220cc0b580bd817a03441c2815115ba21d47c98802817b015c06881511066450c05e84c308a614bc0ae84a90a2201c407183b916f902f626184530a5e0574254838b017a01c406d815882d714bc0ae903d0986114c25481950d7e144c250816b02de2db403880970c6905ae297815d207a065426184530952144c35f84a10b6a1a642b38403012e450a0a8c15115f203442bf815182d6054436c81d500ae14440688023086e0ba4116819b02b61cb419084e909d6094a0cdc19b12d105460ea8023086e256421b815112ed0756068888701a2015c288816b0046088c36c80a5111622741c48f7502b61cb419087bf09d2224c7968bf7099e07544444253899e3f440c781d50801088e068802304a6088c15280d10446029452142a591ae1d84477422384a6008c02b80d102d614cc29c822311ae23bc37986870cce133c11a8f091e0e17c4813425382d6015c06885f5046b133c2c7422381a2029401183731116427c34387d10fa609d479b873911120bf40a2815b061622320eac18f114a04ca0cfc88b0eba223a0bbc28b110d05ae068872e82b308e43dc41338ee204e40c540d181a205640bb813300ae067c4b6860b03a903460bb8235015e0564099805702d6088c3cd80d115f508d6305815902662aca0acc17702b2154c05741d5926e29744a5415983aa05dc0998057033e008c1eb88670a2e051411a8159140508d60ac82d114e107560bb85a1033602ba0bbc1d502ee04cc02b85a1046a03444bb892f0776250a11ac97312ce259421d91b512e107560bb813302d705ac3848275157905ae3058ab281a345140b5815b064203445b6883b08b905de0998057033e05dc01181d5130e2694152843b12f646d44d1419fa28603540688239033d07561d1886712ba05140ac419f82ba130c3e5417794261f4479b82dd0a3204cc2d080af03aa067c0bb82f8833f015c09983e5015e0b74245869b0046144c1b191b50c4a44141e3819e83ab47244a24159861e0a74173413380ae008c0ac80af03aa04cc11a8253103e154c1828a8c84a7015c01181d50266056412980ae850b088c62b425386b6122c28184250fa23cdc3668b550d950756288872d228a05ac0ad84eb01a220fc5b687db004e08e404291de8267015c09981d5134a08d6297815d0986114c2548a07119242420eac057004605640998951015e14640bbd1c912e504ce02b81d5026646d411a8177152a25ea0bbc057026608d434d91b5004605640578177104225944bb892f0972094c2678c4e82ef04cc0bb8275125905de14280568267008c02b81590a6618941e083dd02662b7415541338dee05dc09943dd8782008c02b81590c4a02bc299848b0d3604cc1b1830d039e0f1c4b88687125a184c0e38e74878f14648e441338d361bdc09943c18046015c0ac8533071a1bdc1e08af702ef1afc288819502ed0f06299838d0dee122c56841d58046015c0ac81d5236a250c011805702b208d44a0894b050b12e452a8b8b0cc22dac39b833317890756011805702b214cc26c81d5050a2b7452d828b13f90a1635f8511032a290437b817683ab015c011815909b21894057853309161a6c0ea8363061a073c0cfc947129e1a1c0cf86111ce90756245869b0c4a1bdc51e8a450d0e44ba0bbc52f2282057426184530952281c7d983310b6a0a120acc51107ae219c33a809b078e13ac0ac8153057205dc1d083c103aa013a1e3c3d710ce026c274815902a61c5a182cbf70447189c3e84151836a1d72097c2230c2e1844468405b8cd20f8a02bc05700b60c1202bc3c702a202bc27f805b00ae14741ee812f15ba2b04221853b0f263cdc7ca887b088a24f2221c05702a2147427f8ac10a761e44796842594c62bec4a543dd89fe224c44788890c2e2b74560862c878f05441b9845482a3016c24e87fb093a015c02d802315d605441748b7f09fe127428e838b158214ec3c98f371f2a056c22887950dfa1e443b78f2d063a1a1436e9201084a265c8b989950cd20c647eb431d864215c20a8c05b00ae008c3ae82e882271d74057405b80b605444a48935131e10bc13a8985022625e20a8c05b00ae1274305896b020a266202dc5a1015e016c56e831d0b3605441e3431d80b62b742d080af00ae044c4a584b50df60f744a8405b8886168427f805700b60c7422d894312ee185c2ba862c88b745041b685a108ab02bc02b83530a3a13fc20ec3170b990c764bd82a5952a252a02dc5a1015e13fc02b848b096a114443087910f263cb43bd8f371f2a2bec396816b02b6016c15285f513022a4418e42a589d6137c274875f083a0ebc1d0846d054a2cd2097d233125d015e0978057088f28042178af91125111644e827712a1066e25c819a825f04bc02b8985085e263a097c4450b4204bc0a8c15b064205ac1c2868b235a0ccc0a8412f8046015c09784450b422b742cd83c795ba12d40be8709236a0f1a1ddc42f0775111602b84438b420f961f28abc883310bc49843e587ca10bc4bb8275128d0f964a283bb84ea25d2097c957085e256202bc537025e015c182ca1d1129015e0978023060a) (ReplayFast.packedGroup 6 0x19ac26480230c1a02f400b92570ade0c8418c8ec085c3045c04f82a505661324011860d002e0a8438242b3802e008c0a382b306ba2c1c48a42b38046258a07dc2a50992027c011860d022e02f400b889d01f619ac7ca87bf1e5a221425d838915ae0c840b18685031e00841f084ac81f7228c28f80fa854b027c08b88030512146427f8017004603ec44e8b411109085e0d887ee81f7051c40e88dc813f0b8408b80fb042e12ec0d880bd0db202e437484ff240e45cc04f8944842f045c17084bb054903ee08b82e101f602f436c80b90dd2005c1598b25166612ec68684c919d20d643748363107245cc1cc8913122e085c14e805b06ea1bf419740fb817a13fc00b8023028e03ec44584bb240e45cc1d642e185c22a6c22082e1822e0b4e145889a8567045c00b8884854b008c05e888b0dd20d8c57189e3111a0c8455a81c706323912150c927036222720a3c14712290a6e6df87650321051e0d8888a822f02f408b84b30046051c04587e1023609bc1908131206209d44ad40038006064213ac1c70a72326c0fb8dc284df022c001865884b7022c59f87e0828f12ec08b413180de16b208bc0bd022e04c40a3422992b61ec47864147828e09bc12d82290aa62aca114c14704de096c08b8229044e055c33391270f8a1cd41ac81c706324464159812d05364492137c1470046258c1ae895b0fe2254a12dc99f13d225ca0b5cf33057d051e05e8363028e45cc345816b045309cc0dbc94113d225220a3c2a50516045c05e899d0cd2278c4b8813186422d7208bc023002e02f40a3811704de0b4c28f8501080a09d4333808b0fc2046c05f808f0176010c0988fcb0f8a1df43df8f330f92064c0db825b045225b415f832117f509d628089a5133e19a487087d10fae1dec3b4426f822e005c43c425b8cca1da20dbcfcb0f7e351412d4147817a005c1b1814722e61ba4345839d061205ac0db826f133227a44b6426f84ea09bc4a442758cd209d45ab8940836f14741508669036e0be2150c9c1239227520dbc66916ae244a0b5c2730759051e05e81170046051c0b58b0906c610ec4ce866904ea25c4190900105c2253a0b5c43b12c1051e08b80170da9045e011801702d60b4c9028117123e267c098cb411331045e0118017017a05ac16981311242261c4d291270f7e3ccc796855312da0c841c0868b06662b5c08b8db28263008c00b816b05420b4c315920501d606dc0c984510a3219a41bf90e10d0e1de43e887d302621dec3c0846b1cf6125c0a38423089106de22885190cd2481407580bd071a005c0118569124e0ca43e2834d036e1df437e81310e4e11ac7c48fd9068d0b4e9028963122a256c4ae835d05a50a8659c883d002e02f40b5802314ae0a8413a82e706422392173c97312e210d40cd416b817a005c011836302d61b6434582e71236259c4c28275130d0b9e53089cb14de06ec538416b82d60a9405e836306aa0c848008377133a266418c85bd05ce43821bbc66906ee268c4a583190b7a32f42b143778cd2438434387d30dfa0c6435c435586aa25ac4cc830f0a9d0d56334835513c625b21aac66909fe147c22890e10d0e1f443e9877b0f021bf4045846b092e1ad41d783c516610be64f189d685c30c645ab42a58046295a08bc0bf0d0a17f408b422989b6064c7e587c70eda1f1439a87bf0bc20d741bb830f053a432c884873f08be08a4208428d8a62192a13ac669061e1cf212dc70d1f95079e34384b910a5072e2e48619074a1eb20dcc5af10c1056619890be82a341b418340bd82a22dfc0a8897702a2072c05e801702a224640dc80bf02b2008c4aa892f06b2288479987910e3e3cdc1bf851f03ce2bbc4c091871f2a12cc5c041e785f219f44bc415982a206e400b8919017a25fc05f8f3112ed02f60a8892f05c209d4011815112aa24bc1ac81b9002e14cc29b8539011647f40e380bd13021bcc3338e7922f6193a05ec08b12320dfc113819703261afc2fa82f912f20c6433483f702b202f44b28163099232bc0c78e651cc2096c36881e684eb054427a425382aa2db20a8c1510372094c0d9851f017e0dc40d08f330e92008c13a842f15e109d601191b312ad094e00b82a502a306e405f80170046054489a82750a3e0dc40d08f330e92094c1aa828d22d60c5c4454275874605460dc83c702a2147c05f837103423ccc3a48023050e094e8d9892a82df25cc7ca896a82a30f1c00b891104ea005c011891504a605bc0a843c7802e14cc14384b08783022c5af41b98fc2111c3f08b7f0fc206e41ddca39110d06e614687e1002e44d41d183550a3a008c052920311160eec44a819f10662a1425f83172396130c229888d113a3d5c3a48adb02c6183c2d184a303710eee011888b014a0dc41aa841c8747005c1c8430b81ce25da182c0e712650bf67998f2d08510be604584cf07722c8c28885f50bc62d92173c68723d9086e10d894485bb0eb419589588557487425f898c854b21e448d41d583aa0eb213ac2751225094e00b8023122a026c3ae89210986088a02bc19900ad088e04583b91f3e0fb41e9823883ab1d744a5416f802e495a0b5c01710350566875873123ad054600b847100370d4c28e801a81f7008c48a40d192b23d944b040b38166255205ec921036625ea059c1b31229013e1df84851c6a013a02bc51109f6)) (q (ReplayFast.packedGroup 6 0x3cdc00d914b02dd006e04f92050036005c06881b90f4225e20dcc01701a21bec3d08980813f039c3ae80d10372070c10d8017080a09344bc809f0c56213c060891883870d8c00b821923b506e6915801b04b2070c40181b904ce0a320dcc1c3100625e40dc898084b3039c3ae922b0a3a14ec3c88f2d01ce284c0688259053e45cc4b2429fa456147429d80e704b21e44796801701a20e1c10c816b055e203c022859d0ea1096612c828d83862baa12cc25904cf03443d0801684b32b4c4474025804a039a119c219070e20347b881df0466097c12141138bee2ca446240d181a2039e00b804f08c90346068801706c2039a068c48b022603420dbcbf71125044e0db8113002e0d84075846501cf039c56e868b15d5044e0db8af301d6005c232811301cd06de1be8017009e06da10dc04f111d039e02780e7072107a621e891a839727b45858916836f072c23240e781ce005c23281b7075a25442818b40836f099c00b846501ce07a40db83ac81cf0964073821b051a119414f428d851a1dcc00b428d8916034210dc0e704360a3414fc29f0dd21b640e183a6853f070c419428d86f6197c0e5421b88ca197c10d846484b317fc00b837f08ca197c5c989f881cf039c38e41cb814a27e2073c28d01ce253a060c37f0a3e064c27f84b508a210dc41391871f8a112c34780c10395039e12c80e7128e0a3612c82678fda1c8c3eb88f9002d0966540821b06562404232832b04f222e210dc0a504b107a6052837b038627e444b41d586ca0c7c4ef82f9053e06046a48b3c818f22c406389c682970bac0a541c3800e005a063c0c7018627aa0dbc76111a506ce8e180168343224c064888882fb1a1c914414b8e9a234a08acc6d0fc103460ea894281670e1c10c808b04a602cc06840d584320e1c00287eb01a6035c11c82ee81a3045413381dd042502ce06b80d30116133c11c8253153a0efc8a3848507ea058c8a982c112150166280921d118e48aa027c059002e05f4045811b0162013c0598975222a0342059c01702fa022c08d80b1160207a448d404f80b2005c0be808b023602c44c1851b128a2fdc3e88f37009e246c10d8faf245a0cb48e48966809f022c08d80a7015a02c43f0804f01aa0ae4893832f131a26148da84bb0cd225d452a82fd12ce45244c3405980b202cc0a591150b3d052e02c801702fa167c068c7e101ae0f2c045811b015a2a7410c80b106c248b4738838301a2187432286431082090c1a782b50f5e04944e9818881a30e0c10c855b16ea1c442df828c816701640db851d002e1f8405f88790b3e48b42178969016643ac4ac87d701a21c8c82240b38296251a02cc1b70a02005c0be808b023602b43f080bf00b2035c54e83cb016610bc48e895906e606cc380872913f248a41fd40b3836e147428087e1017e0d4c217891d06e606cc0e180b3034101661c6851d0a020dcc43c81b30386068425c8f3301a21d248d98058836f022c00b811b014e1f8406a80ad05720cbc580804f0a3a0ca42cf922d15ba0aac0db842f02950cbe2678b508653005c045811b160202c413d8708855712cc5a88ac083d308640d982ab03d20cbc1944347863e0ec2197c5f706910b762ab9022837b17e40de81c90162241202cc01700b2013c16e8914865b0eb44ab898312ce13e4068417d802e22bc0be4329a45621f2186c431128d015e02b871685fb12dc24f42f9863e27ba173c51108350a9e1c3909484eb141c237422383ba0a9a0f0c5211cf5072632091fc835707243694195815a21220b5c197035501760ca805c81a30ab40f040bd8d7e17b2059c5290b71027e937801680b302cc027cb01015d005e00b8933002e106400b809f07761f843ff808f042d005e02c8447013e03440b5835d099e140c30a87c90e8e1efc7968059017a08d42f886c5009e005c011822324d6200c84886571e5a147c17e8ad716f6058c34283210f75088e0d8814707122b5c870832107021a14401909102c6195c180416b80b205ac11680d1017a01640278023044609d48b9843d043509d63748363111617fc1ac8383042a0e644464223836215fa0b5c05901a202f436c822c80b3034404f84cf009e02f400b802301161f8408d80bf011e09bc1908059042e096c05d9173027e011c90e84850312088c330814524c205ac3df42238fc2022c0988963065a09d458142178116133c1dc822301e30fb446083f48153022c26780a881a3013c10b80d10f5203c43df8f2d08822b1a068c2170d8a14cc377809f099e013c011808b00b202a430480d112c2262c523890e81a317740788e730f7e3cb41bf81c701a102a61dc80a8842f085c14589aa842f085c14587a8842f02f404f817d06c6085a170cf751115013e027801705122212027c023013e133c04580bd0fc2046c137804f064204c400b8caf04ea2452027c1cd206236fc02742b39152017a152d0310eca046a10bc08b099e0c341dc81179646170c1fa409f813e24d410b8117013e02f4011892b127a3e543df8f2d06fe427c8618ad7126e24b4342832107021a2c0b191b6842f085c05e8363054a1ba41cc9173022e147c04f8929239224b210bc09f042d0a9604f893b013e2a5a10bc0231255045e00b8911013f027c50e8117013e225207dc61111f9027e152809f022e03ec159835905c20b9c28f821685cf) (ReplayFast.packedGroup 6 0x1c4b741b3800e26a20d8c007134d067e003894c8337001c4a6896f13522d1c4af416f800e25f20b5c431126502ce284852303260fe45fb87d10faa1f5c3a186ff0e4602ca0a3c253044d00161438004814701c486e40558146015400040f1933a1a344b8401b8a1a217a002c005003603c40a389a5028e05ac40987be82d7001c4d0862b1f2a15944cc4147862e0d4c31583730d0e148484f82fd0fa21f4c79b86fd028e001c4cf85651351051e33386c90c761ada078c00712be001400d895d0c56258c034856512b5006e002801b00c6001c4d08373213e1f4479b80071272001c4d489a701ab3dd43208b8480c7001c4af401b800a006c4b0895d06e61a1c290909f0fa21f543eb8f370dfe1c8c0318963125624541ab8641032608a44ab84cd0a161a0c28484e90d96256433083f909061d0c09f8139016624fc064ca9d049e01fc08c40b38a42212c30b80c90925018e296868312c601a44ad401b800a006c49b835306e6148484f82fd0fa23cdc0318935122224f43418b410cce13ac28486c90ff224c2031c52d00571a0c49a401b80c619041a980d5003600ac49089a5130e199c28486cb0f7e3cb456b8f41100e48a4307894b04a608641c38fa104d22dc406b8a9d04460f3487a402b8c8203541a9860d124226644d28987032614a43328507100a1b2c4b687bf1e663cb456b8f410d0a183c268827b129608641c389911f4209a45b883f9017e035c0ef822309ba0afc6d9844f028a00ac405825f0236192c056920b228d006e06a816b0c82006c1b9909f0fa61ce43e88f3706a603c43ce80b3028d05ae1b9909f0fa23cdc320827b10aa25442848944828f25cc856896681e3249c856891a80370dcc84f87d11e6e148417e8569133e006c4c240d5862e3d3c58080d501e2403427e894b12da09544d240f1862e12cc2668999132225b44d2866522d903561b98521213e0bf43e88f37016e13f42858f75133d018e4d1852105fa15944ce400582d6018c0028961000e04a44ac843112ae134457a4005828e2c540038317025203c42668af506e61a1c84f87d30dfa0014141808b0d06152408c811b09d213bc05680d5061a251206ac007025213342878a9d01aa04e434d84830cc21b3c56686b6800b001c18b8129099a24942a7897104a609ec4a78005153a035c04283cb01a90586109811a81e3001c1b481290a1e13440458af50232046c41780f0828f001c34e812880c724ac0b58161000e04a403181471ca605bc0cd4063800e04a428784cd00c6152427484eb07722ecc367847e82c3001c094850f016e05820cdca2b050627f20b7c52105fa289414189fa82c3051c0038129099a143c2a184e90116046408d808f16e5051e0b089b50a42051a0b0c52902c105ae00381291f8240bc8508517099a24ac0b0c93505fa24da0a3c9b505fa26ca099ca6911b606bc083c107139a19944e841078cce2712010c10700422b9476486ab1e21041e330878b15ca3bec3588eca81ef001c508828911d9039e0868e0881a3041c07b8c948183191c36040af800e323a052cb1301dd027e29687f480b3148c0c985a4809f1a1c1bf910e8047001c8bb401b8a122d0200bcc970001001e00d8023036a013c00b838d0a6647bc02c80071116224c32488011179001e00d8023036a013c04f889d014a005c00381e7112d027e00d8023036a013c02c838d112614cc8f780170c92213c45e40598036008c0da804f002e001c44b8059015e030404f8059015e006c01181b5009e005c00388970a32227444482fd09720c5c44a8b5916ad03061428888813f006c01181b5009e2224141889a80b3006c011804f071a44d2012c089031d008e01186c5002e013c0128059222a1e8404f82e9009e1b1400b8007100610dc0cd409f8712222a02cc01b021a008c0128059015e0ab402785031112027c3e88f3705c1027e02781b680b3013c00b86c50036016488a87a1028e0e240d88553122d016600d810d009e006c3ab801706c21b1400388030a06221402c88950d162d04343888d0d36051c191814123e61d6a02cc04f110a005c1b086c5000e200c0dd8a4e804b013c5bf40238036008c075802513020a8400b8361070a06cc56e839710ea1a2c79484b90d0e0c244b9896306f20a740b087d30e721bf417281f90d75009601280170e822bcc01140258c36008e011804f1139008e011821b0dd20d1400b4023809e192200dc01b004603440278219000e00941c5809f06ca2c6c0ad831f068242146c04025804a03040738105122d009602c85030049030600d802301a244542998c19068d016600d8023009e001c07380d1222a05ac02c8927123204cc5db837308e2072a02cc01b0046034431580e7009e09345f18059080a17e4420834712e6223438a80c10eed016600d80e706fe008c156805913f105ae00d804f0046034488a853302d6249c442841f03d105ae00d802301a2445429980e717c605ac20f86f517ae25ca0b5c0e717c605ac4b3843b12e105ae00d802301a204cc4d5843b131904ce35f816b03a9006e02782e9003612e4073401b809e006c281851d0f31006e00d822c82272094099401b8036213400b409f8d3601ec073401b81a2005c3d0801706d2006c28980d1013e044c937409f813e039c3ae8a82813f067c073401b813e481428e853b0f26)))) (q (q (q (ReplayFast.packedGroup 6 0xb0415f86670e3e1c8c79b87d71eea3e5436490e1170a09342eb82e102d20b9a0a6c6ed0516258449282bf0e3e1c8c79b87d71f2a43844ce90331345032e0d986ed13560534065828b137105361458a228197443479f400b873a0e1c800833305fe0c04131800b01360ed42fe86050221002e6cb838720020ccc17f826306c22da41b183a300161bb40cc814d01950666800836306c2002c37683670331032e1d68201041e399a005cd97070e400419982ff04c60d845b48363074e0cb41d182f10602002c06583e90565002e5b4832d00160bc21d3d00106c60d841d18d97070e0ccc17f826316d20c043228119074e002e00583ad9d8a081471e43a78232365c1c38b690602002c07f8e431a7238ec1948e370d4e0f7c7b5400b82c6080400543a5870e428a1d1c6430c110ba62058fcd216a0ba21bdc68912d5094674182511da5071623181c480fb103403e42fd86f6008c17e439b8c56008a1bdc29506f605ba1c8c12903650dee09481b30c561b1437791c306cf0a2c00e434b86963b3431c8ec6869718bc3198ec483e707cc6498d4b03e235020f9c34b191a07cc645434b84161c4a189c48321c61572186c4e1079d0c16246848f1b790ab6156840d081233d2156ceaf081633ea141c3d900ea451a140c83724d20fca0dcc1b9158509560028a68845f138c85c4223921644aa078c97f01e2268a0f0c99d0cca26aa078c1b909160e3407881b10a1e133400281e909d21a0a0dcc1b9124a0784296838d09a202a20f0c129044601a418641b983720dc4245838d133a001484f87d30f023f240f08971028a0c7c2bb41b989a206c2078c9ab03620e34245800501e20c7c1a58069133903c61c6856501e104d61b9813482d714ac263875281ff08bc00e40a98a9240842a1405ba28e00ae023811a803b016c0158255003a24442968f4f125a02a424e892901fe24f486d89310a122d1a07fc01d122202a456e892f093a24a412a805b0a5a1c0c0dc40a9926e00ac00e891104aa3d3c496829d055a14b40548fa3028a37140d4892f0716001491a888680b700ac00e891104aa03fc49a8f4f098e24b449b805b1d3e284a07fc4cb04a900ae07f816b127a24cc4978255003a24442968281110e394c4948bf70fa23cdc23e802a850303fc00e8911246a0a0424e89368503007448882550a5a03fc0b5893d125e01a4015416b926605ac12a801d12221b9c49d82811ca610e44434281925205ac07f892f04aa1b9c0dcc283127505ae07f892f1256095400e89110a5a24cc2928f4f15b224b449a83130d1243bc3e887d31e6e1bf423e893d0a1e0d9c36b85450cc23fd207fc01d12223f1c49540a9803a244412a830f1e9e24b200ec3a304aa03fc49a801d127602a449786eb127a1994283816b125a430c3e887d31e6e1e043638fc906f606ec49b416b81fe24d41d18255015224bc375893d0a0e0e04190816b12563e545a087bf126e3cb429584c702c62b5c043818f0d0a00f42fe8fbe82d702a46cb892e815302a4443801d060a24ea00ec0ff126a0dfc0548887074609541c486e7125e24f40d7880508fa0a047a1892d0f7e007449440ff84aa142c07f912b126d03fe1bf909f0fae1c8c054888701fe24bc1c4893b087224ca07fc0a9074a221a054c3a304aa02a449d83890dce24bc49e837101fe05ac49a850b099a40cc00281410d0624dc274909f09061f443308f3700ca3f9428485d7062e24c20b5c255074602a449d86e7127a0e24497880508fa01a449687bf126e058c79684c722562b5c342890a815309541d180a9064e0d44294816b125e1bac49e835b1256445419189290e0e1f4c3c081b9126e0e4449a85e503c23f240968145073624b21c8c16b125e02a41d182550dd624f41ad892b06460d2a0dcc2550a56131c1c8416b81520d4c495825501fe143c1c683270c56134404586730a8624dc274909f03d21f4c49a878103c23f240a281b9125902a60b5862b04aa143489584d101160e9c0548934874f0e8c1bf8937213e1f4c3c087d11e6e09547e48f0d03c224b449e81450dd6063c497831f00090c160d78304874b236449943a380a209521c8d0db02d705ac498438984aa0df6376805086f724f42ed893086f30a2c0d8418185f2060218bcbb309d61a0a177c555211909667d68486833324ec523898a832f21fc57082ef04b2177c18b408da2ca0de4006808c80f31bb47384029866e0e0c1cb819703320f241908079153a035c014808d008e4594547905a80f30c8c0cb8199079201e4013806f06f34594574870b0a990dde379860d02f638821bac31b02dd0d5631e86370c7e3c2a1a6c179101507167a38f7b05d5001e00381c48253001c0944349800e21ba1a2c00716cd0d0600387bc82f7001c0bd432d800e285a195c0071a790ca60038420862f001c486430d800e2b2a17ec00711d90bbe00388f685d7001c25e42e9800e1132170c00713410b0600389228573001c4ec42ab800e273a150c00715510a7e0038a04851b001c5394285800e29ea133c00714d5096600388be84ab001c49c424f800e2622126c007133508b60038898844f001c4c94223800e2b1210dc00713cd084e0038a7683d3050433b848283cf3a6c73581ef1d91077e268818e839710e44c141c3811e043c8e341bb898a3e1a0dcc31f031d06de198878c836b) (ReplayFast.packedGroup 6 0x21629681a9067642cc0428775061a04aa09ac5210d0e04d215ac24f011608b2159c2d91055093e155824e84f709ec0b742ab85120aa6004801c84f70a4c11640578986015a133c27b04cd098e25b82628447131c11141978bae065a0c0c31f030100c6018834083d3144c0f442a7821e28a2152d0a102510a860d5924a851714845c7427f870e0c72006c00d0f6d055e04b85d08297132c18687b8818f052c063405788a6130481d815700ad09ee1828dbb092a3bea02ac0550aa109d610c836107060d3a133cdb91dd6124477842638bca09d43328507064e1df483f4251833e086e13d816e81b3192c1aa889a817b152c89540a7830a1522001c08b000500d6158913c800700d406c800307ea2cb40948fc1014e16ac2e140a780060fb401ac4d1025100be00f801901d1000e001802f08ee00d2001c003023100d608d80d906d202c44174003806a000c08d40358236036410d8f5306d220bc056802f025204641868313006a04e454e403584360da40178f53015a0364094830d062644ac41780351f820504002897f017a10c405340bd84fe28ea053c27f147900be06c83690db6175c01786d71ea604a429e811b014e20bc23980bc843703641b4821b08ee4304417811a843703641b4811b016220bc1c78677043606240af8324843704a43758548837306e455141ab81b2143c0d540d781161f8426887ff01ae086c8a38b4f008e482c325421b8c8a43741f940c38d0e225a060c5a10182030a10ad0dd1eee3e72109c687042503062d080c08427043400041d780ea43720dbc0630eba05ba0d5c6c5011a07920cdc0971195013e291804e830f1a1c4194161891e3802092c2f500e6416c0bc81252096434a092c47b209605e41f941118d3e304a004c009245a044406140d386c2469c3e6858301a5044600480c1821a08b2046c39b04590026045812903ae1bbc004808d064633249168009222a44743f0408d80123ca419e8361245a18ac0f28fc7222a0c8c0eb86470c8a06dc1218119011a029c0a7818702820b3c0da8315033e0944332824c801348b4094836100124004060862b0c8207945c2819a818304a437781d6811b046c08c80a70ea9002609481d70dde075c1c9922d06c219041098219018202340048241048602b42f987f31f6221dc1f7408d843248b408840098012084c0eb8393245a02342e7800904320d847368b75005215541a781ab03a502361098219160248b431581e50c822e140eb839306120d8429f855b011a035c307834f02c2049415a818909660854294837f0dc61f4479b8f7500c5085610d82ab057214943338fbc842748b431581e50c822e14094819a83af0d84738819f06c20e640da839d0646470c0318b630581030e0da822d0656075c1ba8023051618ac0f280c30cce099c85d82128187075c11680230c560794362832b01861bcc1a283771c4214bc0ae86552079075e0618add0689030e116832b058206d4031826306fe2a1414e830f15ae0fec0b787d301861ce40cf82e5070608540eb83591852007214fc6e7095d06660cc8960851b131c0c441e5836607940d882850e82093c0f2428b80c60d4c0b7428585120072137c219176a218a07bc0eb01ed098e34481b483cb07940d9424f852605ba07bc29301ed083e195822c83cb04a4116413b871a0012091c2fd054101fe1c1800b04320144376823706c201fc88a84d10ffe022c45780ad02323c6454e81d302620fb41548243076609a2088cc37010a043c32e407f80fe086402886ed0706002c26682372066026c045924511ce034e8c5855a813723d41fe407fa0660e0c04d8335072e087c1a1850b099a0c34069807f0699034e10f81190236035c1e08b728137026c28580510dda0e0c88f800b222a133418684830902078c2c8867b1ed22dd204dc50b00a21bb41c1911f0016034c04d8111007a3cd4013813b02460c5c2c581e5099611fa0f2c2ef1ee62dd2088c4cb0221071e31e805e8223034c08c80d702360e84091813b0706142c02886ed223e0c5c80e858b08fd034e1c180d3038e035c79a8110838f0e0c00581c683c30f9c01041c7827204fc54e907281a70e0c005804324b202ec069907282cb08c400e414d8cce032e334899e80f3156493c400b8706032c19087cf1ebe053403c911f0016365c152816503ba071c33389aa83bb078c82641c78e1e00720b2c2a50f9e40cc30681648333199c3348ac882cb00740f0870e80f3365c03c8961029b0c847af836680f3032c1c1911f1ca6002c3428d9700f20d444b1891504520594065414789a21ffc045826f0231032e6cb806301960b046cb814d033219041c8835b028e002c3428ad70fa21f4c3998f370dfa3e541c4824d038e199c15b86c90d7204b42eb84b303c906661278391033228b2065c14d00160e0c06591b1041d066600586850706077419a820f0f7e3cb40cc420f90ce0bec52c41dd8f7e3cb40a6800b0d0a0e0c1cb80cb03332b5c160414d82d205341c8416986f200720a3c3091ebe0e4400586851b2e182c18c82ab053e2b5c3e88f3720123f2c14281470519059637684f681b3143c09440cb81b2032c3cf816514fd053636291cc81970e1c06c90c505ea2962005c3211b2e0e1c00582a703ba0e748008f5f06660d4419a8363060215b47368145017e0074065814d00c6)) (q (ReplayFast.packedGroup 6 0x1861278383223e3ca4091803b00c20d8410c85e701a605ec29584f301b603f40c48033075103f61b08219070613cc0ba91ff095641cc88887a5005209d206dc24f0706036a030c24f0706018406dd033049e447c0bd406180c200ec1278383223e3ca43068179024600440758ca501e603f45f5900719c9018601d824f0706447c79480eb030e01843068ca501e603f48d78ce480c305d401d824f0706447c7948123027204fc0bd852b00c2238c3d290271746036c0794187849e0e0c88f8179030b40cc0bdc0eb08f105e6127911f1e520a5c1be819882c30a5c0cc4123802203ac26884c902c220cc8f7812282c31344155415b8d0e21d209ac0eb10ea200c1ce871b223e448c0008383106904ae0758e691ff63222091c20f036d044e075807780ee25d204dc0eb02ed017648e81af12ed004604d805d06fa0a4c008888281db131c7bc40e7a03633da071ccff1a121acc68840db8a16114c838819b09f502be14b827d051227fa04dc01104fa0a5c4a7405d8022017400480ae80bb004400e8277033d004602e801103620a4414c82a90245004602e80e307163ca404f80110f86036c29691411e9e017407584d1105a0f2404d80dd817239a204dc21906c2034c04d823707de0fc478c405d871603ac086805d228203743e791730e36240a06ec05d071645047a7810d01d626fa02ec49d021a0d14073810d02b6451406e80db01da01740898239020b00ec0c440ed82b6039c24e810d01d6083c0049173064209fc8d683490226077423d817b01d9039e24e810d01d6083c073815b228a037406d84cf020a0174004917304fe05ec30680791bda073c07bc2011ba10176075820f01ee0ddc2fb857300b9041626780e70e5a13a40ad810d01d6083c0c18321217a03dc1bb8771055e011440740e7821a12741a240e3852604aa064c08f200e059c07140a7832a032203bc91b035e224202cc35d00390156207822680770ad401d837d01060224191817f02f20c840c2807700aa05ac0d485b70332183411188e314a6058202ac18502f20ad401d817f01160df403b889b0e36029c0428059021a0152053c08b06fa0c8c0c280a70dd60142053c89b1006066430680e7096e267203bc2b5007616f408280a702f237141908309026a05ac03b8669007606140bc82b5020a0c8c0b5860d0642020c2db8089061a088c2a088e307c205860e982b2826b022c19181791b8a0c840c283090e3605f42a486eb10ea183403b86690bb1029e15a803b06fa0c8c4b085bd00760ad405386eb064605e46e28321061204144ad891512c644dc4a940a7814e0ad2082c08b00760ad40bc818502fe06a438d808500b2099c1f38256810b0f6c12b407792d6247c4cf852909ad016643a85488077021409a805900760ad40bc818502fe0144373830d020a435c0b0831f123e01dc81f8001044605f20b0c60d00ee247a082c185056a04d418680510dce022c044808500b200ec0bc817f07b60674419805500f21a6c2a5831f0f1e1f9c082407780ee11a209ac2b5030a19b4045803b026a061c0004135856a04d47a7869a826b1a6c179908f0116016415a8179030a05fc186804f07923c7c09a80e5012a09a209ac2711141041608380ed9c1205846cf405980760ad4184808b01da20cc02c80510dce0b6409a810512e61d7418f8962826b0d5c09a42d99066223c15cc68705710166045803b00b20b64185808b00b20a6416cc29312fd03b601d82b502f20614076912b12161a1414982b9a15e25da076c17f030a05e415a808b035214ac01d830901da40bc44788950f4e2272076c08b00b3226c14a888e80770ad40bc818502fe021401d808b00b206a40bb80ed056e224444982d90293223c295912b205e242c44e86850abe2b5a076c14911090166042808b00760ad40bc82b900b203b40a4c293123103b641981af12ea0b844c08509035e43843438b410fae2554391831f12ca1a6c0a4904501da3372170c1af12ee10e44bf86e700a101660458833010a00ec15a818502fe224444983f90a92016444e86e705b310c444d4059861a223c44283570a12016416c42b9811620cc042803b056a06140bf80b905722244449888f110a10c444d8fc1061a22741ab850900d20b6603281770cc21f9a15cc03b010a0ae4145891a857300ec15bc1af17110a2e50f81af170506a62859153033b14ac1ed830d095105de4bc891f035e2252062c0c5035e28d44c040c5912a199444e403b811600ea027d213217a0c9201dc185056a00ec02780c5033a226c0bb89090c0240aa0cec1af02570a5c4bf40c5921217e41428a0b111d013e01d8185056a0214484804f0bf24822027c90920561804904403b810a00ec44282b50a1a013c8958832809f061415a803b010a05fc18488930a4e064c041814b200e225422884b7009e1a1c87087d30f0212640ce8d2108ce0a2a01dc2b502fe0c2401d81af12ee03140958833029625e439084b7009e2594334831f12a904ae0dd82b48077061415a850d02f205fc01d831f02560c34895921310661a6c3d1868701f23592095c085056a14340bf912b106612dc0a5891e80770c9401d8185056a02140bc817f21b613a485e87a301062aac904408582fe06140bc82b5010a14b40d4838b02560a4c440412b82fe06140bc82b5010a14b44168b89111d) (ReplayFast.packedGroup 6 0x7cc01d824f010e04d40d9808b0356413c02981cf01fa05dc06d8885111e2274402888c809307cc01d813f031604d40d98221009206ac0db81ad07d6129401041f3827e06dc09a81b3044206240c8815d02c604941328d99169e104c015829123f20a6c19182990c8639a413581f30342228214dc135027e06cc0d581b7053a0a6c304429d839e0c9214dc58d04422d3c6cc829906c2097214cc1e501510a46132858d027e06dc13a81e507b2191c83684a684cb04fc0db8135036606ac1fa81ad8c8e17ac18841838096104a09bc31f030609d4011817503ca12a41e98b49058a04dc09e8323044204d40d58f6d02fe088c132825711c602f41fa831102f61be402b8e69048a007411880d5035a22d206ac0c501aa05da02bc0b901223c9a01ac5b500ad002601a8008804b0094004417982f20022011c02300110a361468008811b0234004419d833a0022042c085001105260a48008851f0df400442898a820022142d0d7001103b607680088297052c00440d781ae00220ddc1bb001109fe867800884fb1f9c004407f80fe002213dc29f0011051e0a380088447088c004416b82d6002213bc317001102f605e800884eb0c34004422f845e0022138c843001102a6054800880a30144004409f813e002200dc01b001109a6416800884cf179c004425f8ce6002212bd0db001109464848008816f02dc004424f8a8e0022126c763001108f679c8008846f371400442338c620022116ce49001108ae815800884533d3c00442278f9e0022110d0330011086e2a5800884274034004420f8d060022106cf8d001108067c8800883cb14ac00441df899600220eec50b0011076e268800883b31b9c00441d18a5a00220e7c6ed001106f63758008836f152400441b58a8600220d9c50d00110416082818a8363076c00185ea835f002408d811907e6436c1fa80710a56105486e835483530a3c00e419f8012142c556419b91b62c82080c0c30201065e4288008832b0e04795868a82171884106810a832717ac873418d996607dc71641878f5e101c1fa4185811628640bdccd30fc100ae020802a823b1a6c10940498b1a2c1201ac52b0992058c2e082b10c8e191401a84ad22760c0c255883708ae047455f40358c8a191c0b184c905621704373869310ca03bc05580350a8213c422c85d516260f241a1833d066a08840c687b523fe08f201ac4c907c2063a012c16309921b9c01a802506061a54349804904be192a0bcc37d02ee06ec26482b702910126325911703a100d60b183030d2a0cfc003837d1e9e13240a38049006a10ac1b6860f0d0a18a42ab8f8f0f2e03946af80f90dbe068456a87d0809314ac229850b22ae18a201ac1d1000e058c01a8049138500d63d78163099200d48408ae905ba074a073c6ad01cd001e003817902f61bc40b181df044630f4833417b86421bc20bcc6ef000f13242a491eb000d05be1fd810682d322dc06c4157820e29a446d815702c30d5c333822882af42bc53c8669157504fe2638008826b44ac004412b9d720f9c754412991b6041c3328a4c822317e400e4101832e182402f40f3906e204206ac6651161032e4118ee2818335943528d62814f2e5c2bd408d89a223041f64063941e283450489b10e7627d202ac0cb12c5008e295871100661502005ca4903b22a2a004c023014e00240b7800b003a094418f834706360442011c08d00c6008c02a819f044e04a40d9800b003a2fdc06087d080ab029c11380550582149c004816f06e2008c09481b30016007410c8387037a0e945c283cb0de63dd43df8f2d0dc6183c5b882330116193411f811a81833cdc06a40a78012094404680c1001205bc0118129036606d402a82c1001600740de8b85100a463c12680632192029a046c009011a05ba060c145004606d411380550582398c3eb87230b960afa046c2950361015601185a1033e002410d4023801209ea005c009050e05ba004c009001604ac0cf400b80aa023401187bf1e5a002c0da8e63044d023602a800900b101560f281b302520232011c2a900460b0400580c080470e0c00581b503263ca4031829d061e199c7ba8fdb09a6430c3a287d104564652005c00b020204a4011822c801706cc005800902d1002e079800b033e0154095c27300390156079800b033e365c0318641170a3dd402a87be81e70024142822c81a303440794123866241a2052c25f0149036e08682930022000448c800112ca42dc4bb4001821a000203dc60d0041018603086ab0d463562030cd710d62356a02bd20d0041000602b824f02460184000812b00f605ac0ab80db01fa44a409f40db849e05ac00880eb064600ec306816101b501ee127806100f604d20abc185049d04ae12780610002015c091801101d61f3c3768323007603940958c911f82055c724890282af183435180f280c3093c1be8057049e048c34d88e318a605ac0308f8f02ae1e5c191839302c238820abc0af06c200440758f29072e058401d80db81ca03ca030d0330d35015e127812307063ca488f80610f9e0e5c19a83370672036c285817b0a56114c27d805711c6314c813879680af114c295836f00ae12ac388815720f104fe7aa8ded0d56382207ec00110d21aac3548e0481ef3fac0a140db849e0e0c88f8f290c1a01847af87cf02460a6c0b080f71bd9))) (q (q (ReplayFast.packedGroup 6 0xec09f800b1bca1acc6f9400b804a16ec09f83eb07a2022401d808b006e03e4081803d001603243598d5c807b33d40648d50806f16ec09f81e5036a06ac27384e5045e004413f81b7044200ec0458891006e0ab47558eaf012618e444d822701aa1a9c7598eb51f1e183483a84a50b26369c0098086806f04fc01b86b303f23a2201bc13f03ca06d4272822f002209fc13a82210076022c61980f3010e00dc8e78da903aa024a01bc8910d660eaa012c13f011208bc008827f0076022c8a180c9004a040c44883ab0d660ab2012ccf500171acc68140078082001c0058edb004a392c01d8ead027e07940da81ab09ca06dc1108037094a062c1458ee50c1a02f401c81ef1d1500e609f803b0316187c17c8c3c806f04fc76e803b006e3ab2012c13f1dba00ec7568025094a00de3558ee6804b04fc01d8ead0316368c1458ee4801704fc13a81e5004a00fc1f0800b094d00961f0813f03ca09d4020803b094e12a47548e4705f607bc7434007827e079404181b50356010413a82210076022c044800707c2129c33184a90d0a21940b9816300160b5c6298227004a055c700402582ee04cc6c984631ddd002e5748589008a0a3c8364007811204fc117801104fe06dc110803b01160fac1e88037000e089c01c9273004a027c12791431b46032401e800b0812032a005c891020633bc6828d1108c2002a04fc13f045e004413f803b0116039404f8891022637a4696831b0fd1027e09f808b044200440534039827e00ec1138089045e004413f82210116027c01c8891014f02ac01d80a68073022404f803b044e00e4053c1731b46059a01ecde91c0a1ac47084039827e00ec04380da800f00dc09f83eb011207940da81ab09ce139400881b7044200ec0458007049e062c25280390042164c69186811b123cf47a2403981ca00e431280d8807300e414b8578807304346964007806e001c008808b0072189406d80d8807304fc01b8da3011208bc008827f0076022c04f80390eca3d7c0bc8a36807304fc0f281b50356139c27281b716920b2c15e821f20ad001e044813f03ca06d40d584e50076021c00380a90f42073416582f8806f04fc04481e5036a06ac27384e50022088401d808b007a00dc1148087000e02a43d080930072029c16682f8807308bc13f81430c1a3fac7ea88db04ca224201bc01101c200f409f83eb045e09fc13a803b0116122c0118037094a0304077846105d61e147c483b724e200e473340ef84ea008c07740c181fe03040fe8e2b1b5a102416f8891131610e454440ff9d8a3b2420490170696262a060c1ef03fa079c2049017131618bc74c4037827e09d4011801101c207940da803b0916242c0b980ef0182118c01b40c19b1a03046c14037806e0edc3ac878705d603be75e8e5b03de3a42070c5810afa399a01ec13f036e00ec11383eb07a202240f281b503561394117801104fe09d411080e102e6088c01e8693002630f40778597017a060430640ef81de08ec1364013918600940c08013028500f60b9813f0076089c0f281b50356088481f803d02cd038601d813f0116021c127802301c202ae2048e0f1b2a02ac77b40e19122014c3f140c183de362a05ec2cd1b0d010611080410182165405e40c183ca04fc1ed83e70182394472782570efe1ab472b40c183ca04fc1ed83af0076030475b812b04ae1dfc3568eba818303041f381e5027e0f6c0ce827502c600cc0f78e8c81831acc0f2813f07b60f9c77582570efe1abc7774093816a02e4049827e808b04fc0f28045015102ae2318176808b04fc0db81e504ae03041f083d907a61ca411080110c8a00245a4802718120624388815d094a02ac02280e10fb232bc075862b02ca03fc0c181f7006238920c1ccb7193232b4231837a82cb063410181ed19810386070816500a632220b2c26b00ae0702055c11b18fe038413588b480af06844424009827e06dc32285c1026a06ac0f2825701820f842d5801102f602ac0778009063e04dc0c4815d094a0a8c1638057048a39a44488893003a48241438981111a149c1684009818216ac2e08011027e06dc32280ab01de0f841108191031e0024252871105460b3c085413d848a0592060c0c10442004409f81e504ea04d425484a7035606cc0ae8865027a0f9c6cc817f0056011c12480331cd2007437c80d5046104f60f2813f04ea129c06088e30442079409f8275094e04d40d588650b5204f406086990cb60fb401d82d705aa0d946c4413d827e079409e8275095205cc1f6817f8b0e02f2060c13f02c609d4144406180c203046a9406b88a607940cf8033040d012615890d2802304fc0db8135035606cc0d68135044201240c181b3027e06dc13a81e507ea022c0bf8173044612a482785b500d607cc0b381a703d6070c008889104ca0a44205901b19f21ab467b4291851639f40fc8eac85171ac43578edc84cb038c2058ee51dc21acc75941f3827e09d40f2804902e612a411185b502fe04d40d981ab044e18247af800711c6372434c4167827e0fd404581350366059c0bcc0530f2d059e09f8797027e0fd404580cd826a06cc44882230d0a06ac11088930862226c0bc8ab9114e1efc292916e80a70a2c03b403d82e605fc0f2808b007a059c0d380cd23c2050a024c135036606ac09f81b7035a012409f81b70442) (ReplayFast.packedGroup 6 0x9541b582ed0df1003e0ed808b02f6003c074802f02862faa002c1db036e08bc13a87ff011605ec0a382a50fc20a3c00381dd04e2085c5b980ad004a17042df808d0c8a029401887af064a00140af82531302024c1978a9d071e01bc37c86671392299453380b3146100c60ee81410ce100960ee81db011605ec3f082170ffe09d4003827116e6083c28b809d017e0a941fa9245075e0f1423d807101460cbc11c80e9042a05142418f710bae19841b68687213e1f443e987d70ed63cdc3c0872309360afc26d84d50d8e10444f2400980122274012889103b614240188357006609d4034806516822254330888b028209f2019c031004a0024003803304522212019c52106ae224428480c321de1f4479b86cb0d9a3f2c2eb801d110a074410788db04de2202012c28f111e00cc01286870636211c44a8141029500ce004889c804b00c40128277050e0442018c28f111d0096147888f0012236c18d83730a421a1c024910e80130764028400783b608840dd8031000e06440c78009094a00941fa804b24a60082012c1db000e00c40c8818f02c609d40f2828f008a061c019810a80130fcc1f6804b02fd001e0ed8275006200fc0db81bb044209ec00881e5051e0224003808b078a0a24253816305f62864342903f11c600e40048b0503a616ec3228025027a01dc156831506320c6c52f4025838602e4048826b04862abc1a8802502ae37440f68dde804b015401281770a4a166437087d10fa63cdc37e8f0d0d6e031c0f78d46807f03b433183c5000d00c60dd822103b600ec01f8223006208a404788e307ea2b7c1e1403183b609ec110803b007e0a347b681b7026e09d40f284a904461a140dd8011051e18ac018807d004a01dc21980aa80fb0a3c0ed827b044206dc01f82230d0a00ec146813700aa01f408d405594d2041c0b080548157088c34281db044209ec147802502ee14940a488a724ea2ae203ec1db036e00ec01f828d026e09d40f284a9078a088c342813509fa06ec110827b00220a3c6d491cf023202fc03e891906e6249c60e87bf1e5a1b84292891c80fb1a1418484fd0a522b5c3e887d30faa3cdc37e86ff00fa30744cb820107f210b45e786b680fb26044ba8a2d12a900c603e8da9239e03ac08c80bf02de329470b80311bee0f646cc8e11040a374203ec11b00fa03d48fc80f6812f02e4021817b017501f646d889103361034672403f8376088401d81db02c6023c1fa8d9907e61294092815d04f60a3c01f82e324a60614597820900a6035201fc03b023606ec11081db02c6023c1fa8d9907e61294092815d00220a3c01f88ff00fa01da01fc1db037608841118163024a023c04b83f51b3200fc6418cef03e233b2047c28f010f0114192403f83b602ac01f80870d4e343464081d90c1a0b1c047408783b602ac01f85bb07e634740ec860d063e1c4404340ab8d521acc685409783b6406401d83f3012e34246428d110d4e346c05e8711015502f601d8c8505ee02ae0ff8cf0812f076c80c809703b6406401d83f31a0a1a8c68a8d1303b200ec6418ce10236042446d831f0d36129409b828c812f076c01d86ad04223202047c20b19d5021e6798c8703fe344a040c1bd036d017e02f88910396262a02fc05f132a10fc449405f886210cc44d405da3363eec191805c809312dc44a4041825e236c78d401b80361f82014c14d12b619944b1401b809200a4072801b001e023c0a78755021e03a40388041012e0c8c11340498052039400d800f011e053c3aa810f01d201c402080b10aaa169c024805f03b6062408b81410785017e0e7864c809302c42df81b0808302c41b08ae9010e0104360828f0361010604385a90aaa15841b0808100060d0c19e8225060e099c33d81db0092017c05580bd0c0e098465781ed008102f673a81ed1d4102ae31e884480bf017c65786a30df1021e0588087067a099c04bc5c303b64182043c08700060d843608583051e180a043c361043a1b042f490e68103169c2f7402980360d8403f8383005208648af80810f9a469a040c219070643dc3e688cc80370d8400d807f043247e412081bf15d1006e1b080e5010228bc08d8097012a091c00d80ab07d2021a055c1b10b85006e1f3801a814f06a4078409f83722a1c553872113c1024e0ed8188810f073c0db4083884e216c65b405d8e9e4832020cdb7091e3a3a01fccf70d4e340201ec28f006e022400383c5027e079413a84a902c600e60f281b504ea0fac10d88e3094d00de00383c5027e079413a84a9094e058c629402580ba224a009c5791135002e00e82791111001e0208083000e002c009813f0b760fac1e881e5036a06ac117801104fe09d4110803b011616f40128227006e224417484090072035401e8163019900f62458023007a3afc77f86a920ea017a01ec5bb038a1acc6c78ecf1b4607f201cc08903ca04fc045872d140e450c81f80c91a2d00de04485bb03ca04fc045810300a61cb45039143207e032407380e2804b022c44d898b08662652009c13f0b760fac1e88089036e07940da81ab09ca08bc008827f044200ec0128b271bd610240094025827e16ec1f583d1011207940da81ab09ca08bc008827f036e08843598e07081218e4009c98b007604fc07e8797094a3e3c30690750316164c16680390025002e00380830082)) (q (ReplayFast.packedGroup 6 0x3e0078005015d003e0088383001a001c01d83971ebe43dc1ce81d10366022c0de8005001e0a9c0ac81231e3e16cc7b38f6904b219ec0f0400f80220034003803b1ebe43dc1ce84eb037a001410682510b1620c4177869703c10036003808b0065001e0098257003e0054009800d000e083c0bd87ff023200ac007807f0175001e00380190022006c00680150f5e008200fc0070032004400d800d002a1ebc11b823302a6007c010c0010d36030c041401f80561dd200cc011000e11ec1f9401586460092009c00707e6006c00f800d06461ebc008869b000a06dc04083950042062456f8015003201c408c814307720ef4009887304b90056006802115be062400f81b7072a0e4c040801b0e220c8c27784ed000e00440028f9d21ba15842aa81e31a7e0d3c00a80270fca05ec04a809105de05a200ac081001a007c19187af0036004434d81d1000e001409c80148043020400d801f0e22003419187af00221a6c0e884df09d2001c0028175073e01d40eb81711f3a15540f18483002b0f0c01087ff035e105400a40219fd609ac011401f83a2006c00380110322063c08f817100ea0fca00dc00700220c840c783f307aa11ec0ca4015908a007a006c00707e900262ac90fa800f004400280150042001c1c083210bfa051c0c88d9700be065c0068142800f005401081b7037a001402e803123160024794801b032e045c3d780070ffe105401440079e52001408b87af0022003413481d10b8615848c587c1036e06f402e800705de094481488570045001e008800501a6001a00dc031000a005401081b7037a00440c9801b03ba29b408b802b008e013412280128037001401881b503a2045c01a80330ffe006c01580ba806b00140bd805e801300441c183930012063a018c01520c100862d48011000a01e42e140158b5600440108015031d0086008828307b20014040805d049a16ac1918011020a47fc7ce401f838e066437c401381ba004a008c2210042001401b816b027e007c0a387ff02320044191832111be04c4629867f00531be465781990d46071a011c1c10df204a40634021807a00a40108323006a1ebc190816b027e079410782750c1a008c01888db041100c609f83f3006a06ec56e817b0ffe046401583d3017601fc0744029806a06ec010832302d607940758029041e39a43068873008e032406840298cc206ec050802106420c8c01a816b00720e541c98029006204fc0f2823d027211d40ba809902d900e61168028806b04fc1fa4021827e0fd40dd813f031e058c0c8838f0096008401a814100d500d602588e30785009687b80248067001402f403189ca04d2017c88d110a015c3724025800a00bc6cb80010646051c01280050646051c7e380e5073a06f46cb8625002e00c481f80571aae35ac3588d6080633ca419d8323073a06f4002862506be005c7818ed50d661ac47878f1b245e444a017c5d30c22184c4a3402586460e740ad801f800a04d40d9805e802f077c00b832303ea1d3c1af8141020a07741098135003e206491f8066803f005c19181df0282077409a81b7020a3d7c916869b0011005e0ef8005036e1bc413a81e88013073c0ed8147004a0022009c1bd039e0402004c01f028e21d40ed82330012064408f817100ea01cc0e781db07da06441198147037a017400983b900bd004e312812d00c2031c009868704c6005c07d81fa803f076c0de801f00ea00bc1198171023e06441ed8085006a2d12017c14703b606f406f81d11f8e083c03d401f828e076c0e7801f004b037c0e8825700bd007e0e786250002030c0978ef51ada0ca47874009828e076c1178067003e05cc093839f037a073c1f3901f050a017c106827f016a08fc12590e718424834003c00101860102002c007051e009448c8031000e0a3c0048005005e03ac029402f804a00ba018c025000e0a3c018891903b606dc0ec822f051e002400280eb000e1a1c0d9802515ae26043e8877b1e6e00cc2fc8277082e026c06283af08a2141c25b846a8067076c13a81b3051e002400280eb003a01648048979077208d45e0847e80630094003828f123200be147800905720012012c00905260012003c0070452002408e800480130a3c0038833028e002411480b7005e0c92004c007051e20cc0a38009063e04ec4bd4009800e0a3c41981db054a24840048999134a25b4402897a8013001c147883303b609d404587e11242051c19287ff017e05ec0ee820f042e2dcc0a084ed09de145c0828483028a31b415d8f4506da068c39187d702fa1b82002c1db051e001c00482a5028e0c240028025063e00c405b80390f661efc019891f007e11f4493403f930220848804033800e0a3c0ed82a5028e0014012831f0fc202fc01987d70e4609d43ff808b02f6411415f81450126484c0218b49153a01c453688af034a018c1398a3280733cb4019d0e1123e033c034925a8063076c004808b0fc2051c0028025036e09d43ff817b051e001c0d980d7005e096c0568a6d00e2009c5a4804f0012001401281db0366051c18f81b7000e035c08a802f8ffe076c045817b1716016c16d40258ffe076c15287e1036e022c14780070c1a00940d9825501ae0a0437c91a31b320fd2012c28f028e0c9411481db054a18343f081b70116001c0da84ed09de003c06b86410392) (q (ReplayFast.packedGroup 4 0x12004c00b0011000e1498002800b00144bf400b852e000a003c43900070014001800b0006001a005c295113500260028994800f0004447400383b60004002822b03b61ffc00382e3011605ec00080050356000c09a80bb035e03c2003c1db011605ec13a81190ffe0004002800703ba085c115800316e5001e0ed808b02f604640a387ff000200140038105008600241648b49058601c41f68a6d169e00b411540098ffe0024005808b0232003c0ed8007020a022c3ff8043028604848ff8147000204640bd822f001a025c13f80e90b0e0c94002838723160542006c00b03b6022c00381050ffe010c08c80b1118229b2005c001000a097a003c1470002001c0b18086800f076c0db81470002001400580070d9e41bc33f81ab00060c7c05b80a70116046405f8001000a027c41081c68017022c08c87ff00160034150800f969e0232006c1db00020014115400b81160464036814702f600041928155004e00ac046400983a2000400281db015100060ed8000800f0014004919b0b0a005c33c4001800e022c00280011136002c345836106cd002e00880070116000401d839d001a001443a812f005e001c01d808b00020014006889b070a0e5c1b0800a801b001c000803b1ebe0074002808b05a5000600681b3036a003c1b0868b0001) (ReplayFast.packedGroup 0 0x2400380010006)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok30820 : (runProg 6 (evenMask 217) (s30820,get4 s30820 0) p30820).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1_H1_R1_H1_R1_H4_R1_H4_R1.H2 := by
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
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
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
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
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
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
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
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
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
  have Z355 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z361 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z362 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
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
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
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
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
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
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z802 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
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
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1088 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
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
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1174 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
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
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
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
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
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
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1422 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1428 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1461 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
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
  have Z1498 := (m.upC 28 1 [12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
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
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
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
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2155 := (m.upC 41 0 [45, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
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
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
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
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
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
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2397 := (m.upC 46 0 [44, 38, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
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
  have Z2520 := (m.upC 48 1 [32, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
  have Z2523 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2527 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2530 := (m.upC 49 0 [48, 57, 33] (by decide))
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
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2587 := (m.upC 50 0 [48, 54, 34] (by decide))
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
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2693 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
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
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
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
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3007 := (m.upC 58 0 [59, 50, 42] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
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
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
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
  have Z3318 := (m.conC 0 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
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
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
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
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z4004 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4220 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4340 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4388 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4434 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4440 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4444 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4446 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4472 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4590 := (m.poolC true [37, 38] [16] 1 0 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4614 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4633 := (m.poolC true [38, 55] [16] 0 0 (by decide))
  have Z4636 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4642 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4644 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4668 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 26, 38] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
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
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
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
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 10] [12] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [12] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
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
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 58] [12] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 63] [12] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [60] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 15] [12] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 43] [12] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 43] [60] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 58] [60] 0 1 (by decide))
  have Z6097 := (m.poolC false [5, 63] [12] 0 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [6, 10] [60] 0 1 (by decide))
  have Z6110 := (m.poolC false [6, 15] [12] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [6, 27] [12] 1 0 (by decide))
  have Z6128 := (m.poolC false [6, 27] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 57] [60] 0 1 (by decide))
  have Z6164 := (m.poolC false [6, 58] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [9, 53] [12] 1 0 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6220 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6250 := (m.poolC false [10, 27] [12] 1 0 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6274 := (m.poolC false [10, 53] [12] 1 0 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [12] 1 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6298 := (m.poolC false [15, 18] [12] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [12] 1 0 (by decide))
  have Z6308 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6310 := (m.poolC false [15, 33] [12] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6322 := (m.poolC false [15, 43] [12] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 51] [12] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6336 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6338 := (m.poolC false [15, 57] [12] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 57] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 58] [12] 1 0 (by decide))
  have Z6344 := (m.poolC false [15, 58] [60] 0 1 (by decide))
  have Z6346 := (m.poolC false [15, 63] [12] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 43] [12] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 53] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6388 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 58] [12] 1 0 (by decide))
  have Z6396 := (m.poolC false [17, 58] [60] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 63] [12] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 27] [12] 1 0 (by decide))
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
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 63] [12] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [27, 34] [12] 1 0 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [27, 53] [12] 1 0 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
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
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 53] [12] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 57] [12] 1 0 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [43, 53] [12] 1 0 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6645 := (m.poolC false [43, 58] [12] 0 0 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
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
  have Z6678 := (m.poolC false [53, 57] [12] 1 0 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [53, 58] [12] 1 0 (by decide))
  have Z6684 := (m.poolC false [53, 58] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [53, 63] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [54, 57] [12] 1 0 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [54, 63] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 58] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 27] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 43] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 57] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 58] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 58] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 58] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 58] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 54, 58] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 57, 58] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 63] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 10, 58] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 57] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 58] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 58] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 27, 58] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 43, 58] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 51, 58] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 57, 58] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 58, 63] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [6, 9, 43] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 15, 57] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 58] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 18, 54] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 27, 33] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 27, 43] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 27, 54] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 27, 57] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 27, 58] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 43] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 43, 54] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 43, 57] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 43, 58] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 51, 57] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 54, 57] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 54, 58] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 57, 58] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 58] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 58] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 27, 58] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [10, 15, 57] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 15, 58] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [10, 17, 53] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [10, 17, 57] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [10, 18, 58] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [10, 51, 58] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [10, 57, 58] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 57] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 58] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 57] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 58] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 34, 53] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 34, 57] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 58] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 43, 53] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 43, 57] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 43, 58] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 51, 57] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 51, 58] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 53, 57] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 53, 58] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 54, 58] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 57, 58] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 58] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 43, 58] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 54, 58] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 57, 58] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 58, 63] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 58] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 34, 58] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 43, 58] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 54, 58] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 58, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 33, 58] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [27, 43, 58] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [27, 51, 58] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [27, 53, 54] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [27, 54, 57] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [27, 54, 58] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 57, 58] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 58, 63] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 54, 58] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [43, 51, 58] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [43, 53, 54] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 53, 58] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [43, 54, 58] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [43, 57, 58] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [43, 57, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [43, 58, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [51, 54, 58] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [51, 57, 58] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [51, 58, 63] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [53, 58, 63] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [54, 57, 58] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [54, 58, 63] [] 0 0 (by decide))
  intro h14 h20 h24 h40 h60 h63 h64 h76 h78 h80 h84 h88 h100 h103 h104 h124 h127
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u40 := posOk (f:=f) (i:=40) ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mpr h40)
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u29 := Z1466
  have u93 := Z1467
  have u36 := (R u100 Z1818 100)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u61 := (R u63 (R u45 (R u29 Z3121 29) 45) 63)
  have good : Claims4 f s30820 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R (R Z4148 u14 14) u78 78),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u24 (R u20 Z1000 20) 24),Z5432,(R u24 (R u20 Z1000 20) 24),(R u24 (R u20 Z1000 20) 24)⟩,⟨(R u109 Z1917 109),Z6510,(R u109 Z1917 109),(R u109 Z1917 109)⟩,⟨Z2780,(R Z7458 u80 80),Z2780,Z2780⟩⟩,⟨⟨(R u100 Z174 100),Z4702,(R u100 Z174 100),(R u100 Z174 100)⟩,⟨(R u24 Z1209 24),(R Z5655 u103 103),(R u24 Z1209 24),(R u24 Z1209 24)⟩,⟨Z2184,Z6724,Z2184,Z2184⟩,⟨Z2997,Z7583,Z2997,Z2997⟩⟩,⟨⟨(R u24 Z367 24),(R Z4879 u103 103),(R u24 Z367 24),(R u24 Z367 24)⟩,⟨Z1409,Z6024,Z1409,Z1409⟩,⟨(R u45 Z2331 45),Z6990,(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z3339,Z7825,Z3339,Z3339⟩⟩,⟨⟨(R u76 Z606 76),(R (R Z5146 u14 14) u78 78),(R u76 Z606 76),(R u76 Z606 76)⟩,⟨(R u93 Z1580 93),Z6270,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u49 Z2532 49),Z7206,(R u49 Z2532 49),(R u49 Z2532 49)⟩,Z3719⟩⟩,⟨⟨⟨(R u65 Z29 65),Z4220,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u93 Z1083 93),(R Z5484 u103 103),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨(R Z1976 u104 104),Z6550,(R Z1976 u104 104),(R Z1976 u104 104)⟩,⟨(R Z2835 u127 127),(R (R Z7487 u64 64) u80 80),(R Z2835 u127 127),(R Z2835 u127 127)⟩⟩,⟨⟨(R Z269 u14 14),Z4770,(R Z269 u14 14),(R Z269 u14 14)⟩,⟨(R u93 Z1286 93),(R Z5730 u103 103),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z2229,(R Z6786 u80 80),Z2229,Z2229⟩,⟨(R u60 Z3054 60),Z7628,(R u60 Z3054 60),(R u60 Z3054 60)⟩⟩,⟨⟨(R u65 Z440 65),(R (R Z5067 u14 14) u78 78),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u76 Z1445 76),Z6074,(R u76 Z1445 76),(R u76 Z1445 76)⟩,⟨(R u63 (R u45 Z2394 45) 63),Z7046,(R u63 (R u45 Z2394 45) 63),(R u63 (R u45 Z2394 45) 63)⟩,Z3463⟩,⟨⟨Z748,(R (R Z5178 u14 14) u78 78),Z748,Z748⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z6336 u80 80),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u49 Z2587 49),(R Z7305 u80 80),(R u49 Z2587 49),(R u49 Z2587 49)⟩,Z3811⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4392 u103 103),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R Z1142 u88 88),Z5536,(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨(R u40 Z2050 40),Z6596,(R u40 Z2050 40),(R u40 Z2050 40)⟩,⟨Z2867,Z7519,Z2867,Z2867⟩⟩,⟨⟨Z302,Z4809,Z302,Z302⟩,⟨Z1344,(R Z5828 u103 103),Z1344,Z1344⟩,⟨(R u100 Z2270 100),Z6813,(R u100 Z2270 100),(R u100 Z2270 100)⟩,⟨(R u109 (R u93 Z3150 93) 109),Z7715,(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨(R u76 Z501 76),(R (R Z5103 u14 14) u78 78),(R u76 Z501 76),(R u76 Z501 76)⟩,⟨(R u93 Z1492 93),Z6126,(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R Z2482 u104 104),Z7089,(R Z2482 u104 104),(R Z2482 u104 104)⟩,Z3591⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z5228,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1756,Z6382,Z1756,Z1756⟩,⟨(R u100 Z2666 100),Z7395,(R u100 Z2666 100),(R u100 Z2666 100)⟩,Z3874⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4548,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z1192,Z5589,Z1192,Z1192⟩,⟨Z2150,(R Z6672 u64 64),Z2150,Z2150⟩,⟨Z2946,Z7549,Z2946,Z2946⟩⟩,⟨⟨(R Z348 u103 103),(R Z4841 u103 103),(R Z348 u103 103),(R Z348 u103 103)⟩,⟨Z1374,Z5986,Z1374,Z1374⟩,⟨(R u109 Z2314 109),(R Z6940 u80 80),(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨(R (R u63 (R Z3234 u61 61) 63) u64 64),Z7751,(R (R u63 (R Z3234 u61 61) 63) u64 64),(R (R u63 (R Z3234 u61 61) 63) u64 64)⟩⟩,⟨⟨(R u76 Z547 76),(R (R Z5123 u14 14) u78 78),(R u76 Z547 76),(R u76 Z547 76)⟩,⟨(R u93 Z1528 93),Z6194,(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u113 Z2512 113),Z7154,(R u113 Z2512 113),(R u113 Z2512 113)⟩,Z3644⟩,⟨⟨Z982,Z5264,Z982,Z982⟩,⟨(R u100 Z1854 100),Z6424,(R u100 Z1854 100),(R u100 Z1854 100)⟩,⟨Z2754,(R Z7421 u80 80),Z2754,Z2754⟩,Z4008⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),(R (R (R Z4160 u14 14) u78 78) u103 103),(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R u20 Z1004 20),Z5443,(R u20 Z1004 20),(R u20 Z1004 20)⟩,⟨(R u40 Z1936 40),Z6518,(R u40 Z1936 40),(R u40 Z1936 40)⟩,⟨Z2784,(R Z7471 u80 80),Z2784,Z2784⟩⟩,⟨⟨(R u100 (R u76 Z182 76) 100),(R (R Z4754 u14 14) u78 78),(R u100 (R u76 Z182 76) 100),(R u100 (R u76 Z182 76) 100)⟩,⟨(R u24 (R u20 Z1213 20) 24),(R Z5672 u103 103),(R u24 (R u20 Z1213 20) 24),(R u24 (R u20 Z1213 20) 24)⟩,⟨Z2188,(R Z6733 u80 80),Z2188,Z2188⟩,⟨(R u63 (R u60 Z3006 60) 63),Z7590,(R u63 (R u60 Z3006 60) 63),(R u63 (R u60 Z3006 60) 63)⟩⟩,⟨⟨(R u40 Z371 40),Z4889,(R u40 Z371 40),(R u40 Z371 40)⟩,⟨Z1413,Z6032,Z1413,Z1413⟩,⟨(R u45 Z2337 45),Z7019,(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨Z3359,(R Z7832 u64 64),Z3359,Z3359⟩⟩,⟨⟨(R (R u76 Z613 76) u80 80),(R (R Z5160 u14 14) u78 78),(R (R u76 Z613 76) u80 80),(R (R u76 Z613 76) u80 80)⟩,⟨(R u93 Z1591 93),Z6280,(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u113 Z2552 113),Z7213,(R u113 Z2552 113),(R u113 Z2552 113)⟩,Z3733⟩⟩,⟨⟨⟨Z35,Z4248,Z35,Z35⟩,⟨Z1101,Z5494,Z1101,Z1101⟩,⟨(R u40 Z1987 40),Z6558,(R u40 Z1987 40),(R u40 Z1987 40)⟩,⟨(R (R Z2839 u103 103) u127 127),Z7494,(R (R Z2839 u103 103) u127 127),(R (R Z2839 u103 103) u127 127)⟩⟩,⟨⟨Z277,Z4775,Z277,Z277⟩,⟨(R u93 Z1299 93),Z5743,(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨Z2237,Z6793,Z2237,Z2237⟩,⟨(R u60 Z3061 60),Z7688,(R u60 Z3061 60),(R u60 Z3061 60)⟩⟩,⟨⟨(R u65 Z452 65),(R (R Z5088 u14 14) u78 78),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨(R u29 Z1469 29),Z6082,(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R u63 (R u45 Z2398 45) 63),(R Z7073 u80 80),(R u63 (R u45 Z2398 45) 63),(R u63 (R u45 Z2398 45) 63)⟩,Z3471⟩,⟨⟨(R Z773 u80 80),(R (R Z5185 u14 14) u78 78),(R Z773 u80 80),(R Z773 u80 80)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z6344 u80 80),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2603 113),Z7311,(R u113 Z2603 113),(R u113 Z2603 113)⟩,Z3821⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4444,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1146,Z5552,Z1146,Z1146⟩,⟨(R u40 Z2054 40),Z6636,(R u40 Z2054 40),(R u40 Z2054 40)⟩,⟨(R Z2887 u104 104),Z7524,(R Z2887 u104 104),(R Z2887 u104 104)⟩⟩,⟨⟨Z320,Z4815,Z320,Z320⟩,⟨Z1349,Z5848,Z1349,Z1349⟩,⟨(R u100 (R u76 Z2277 76) 100),Z6833,(R u100 (R u76 Z2277 76) 100),(R u100 (R u76 Z2277 76) 100)⟩,⟨(R (R Z3180 u61 61) u64 64),Z7720,(R (R Z3180 u61 61) u64 64),(R (R Z3180 u61 61) u64 64)⟩⟩,⟨⟨Z531,(R (R Z5108 u14 14) u78 78),Z531,Z531⟩,⟨(R u93 Z1496 93),Z6136,(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R (R Z2486 u80 80) u104 104),Z7093,(R (R Z2486 u80 80) u104 104),(R (R Z2486 u80 80) u104 104)⟩,Z3614⟩,⟨⟨Z926,Z5236,Z926,Z926⟩,⟨(R Z1786 u36 36),Z6392,(R Z1786 u36 36),(R Z1786 u36 36)⟩,⟨(R u49 Z2693 49),(R Z7404 u80 80),(R u49 Z2693 49),(R u49 Z2693 49)⟩,Z3878⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4608,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R Z1196 u88 88),Z5601,(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨Z2156,Z6680,Z2156,Z2156⟩,⟨(R u60 Z2962 60),Z7553,(R u60 Z2962 60),(R u60 Z2962 60)⟩⟩,⟨⟨(R Z352 u103 103),Z4852,(R Z352 u103 103),(R Z352 u103 103)⟩,⟨Z1384,Z5994,Z1384,Z1384⟩,⟨(R u109 Z2318 109),(R (R Z6945 u64 64) u80 80),(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨Z3305,Z7761,Z3305,Z3305⟩⟩,⟨⟨Z554,(R (R (R Z5130 u14 14) u78 78) u103 103),Z554,Z554⟩,⟨(R u93 Z1535 93),Z6212,(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u113 Z2516 113),Z7165,(R u113 Z2516 113),(R u113 Z2516 113)⟩,Z3668⟩,⟨⟨(R Z986 u84 84),(R Z5288 u103 103),(R Z986 u84 84),(R Z986 u84 84)⟩,⟨(R u100 Z1864 100),Z6432,(R u100 Z1864 100),(R u100 Z1864 100)⟩,⟨Z2764,(R Z7438 u80 80),Z2764,Z2764⟩,Z4044⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z4168 u14 14) u78 78),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u24 (R u20 Z1008 20) 24),Z5459,(R u24 (R u20 Z1008 20) 24),(R u24 (R u20 Z1008 20) 24)⟩,⟨Z1949,(R Z6530 u64 64),Z1949,Z1949⟩,⟨(R u63 Z2795 63),(R Z7476 u80 80),(R u63 Z2795 63),(R u63 Z2795 63)⟩⟩,⟨⟨(R u65 Z226 65),(R (R Z4759 u14 14) u78 78),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R u24 Z1217 24),Z5693,(R u24 Z1217 24),(R u24 Z1217 24)⟩,⟨Z2199,Z6741,Z2199,Z2199⟩,⟨(R u63 Z3018 63),Z7612,(R u63 Z3018 63),(R u63 Z3018 63)⟩⟩,⟨⟨(R (R Z400 u80 80) u88 88),(R (R Z5058 u14 14) u78 78),(R (R Z400 u80 80) u88 88),(R (R Z400 u80 80) u88 88)⟩,⟨(R u20 Z1418 20),Z6046,(R u20 Z1418 20),(R u20 Z1418 20)⟩,⟨(R u109 Z2360 109),Z7024,(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨Z3385,Z7840,Z3385,Z3385⟩⟩,⟨⟨(R (R u76 Z617 76) u80 80),(R (R (R Z5166 u14 14) u78 78) u103 103),(R (R u76 Z617 76) u80 80),(R (R u76 Z617 76) u80 80)⟩,⟨(R Z1629 u64 64),(R Z6298 u80 80),(R Z1629 u64 64),(R Z1629 u64 64)⟩,⟨(R u113 Z2556 113),Z7246,(R u113 Z2556 113),(R u113 Z2556 113)⟩,Z3758⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4336,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u24 Z1111 24),Z5510,(R u24 Z1111 24),(R u24 Z1111 24)⟩,⟨(R u40 Z2033 40),Z6576,(R u40 Z2033 40),(R u40 Z2033 40)⟩,⟨(R u24 Z2844 24),Z7499,(R u24 Z2844 24),(R u24 Z2844 24)⟩⟩,⟨⟨Z289,Z4782,Z289,Z289⟩,⟨Z1327,Z5803,Z1327,Z1327⟩,⟨Z2241,Z6800,Z2241,Z2241⟩,⟨(R u60 Z3068 60),Z7693,(R u60 Z3068 60),(R u60 Z3068 60)⟩⟩,⟨⟨Z479,(R (R Z5093 u14 14) u78 78),Z479,Z479⟩,⟨(R u93 Z1484 93),Z6096,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R (R Z2433 u103 103) u127 127),(R Z7079 u80 80),(R (R Z2433 u103 103) u127 127),(R (R Z2433 u103 103) u127 127)⟩,Z3563⟩,⟨⟨Z786,Z5211,Z786,Z786⟩,⟨(R Z1733 u36 36),Z6352,(R Z1733 u36 36),(R Z1733 u36 36)⟩,⟨(R u113 Z2613 113),Z7316,(R u113 Z2613 113),(R u113 Z2613 113)⟩,Z3854⟩⟩,⟨⟨⟨Z88,Z4462,Z88,Z88⟩,⟨(R u24 Z1155 24),(R Z5561 u103 103),(R u24 Z1155 24),(R u24 Z1155 24)⟩,⟨(R u45 Z2084 45),Z6648,(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨(R (R Z2892 u88 88) u104 104),Z7533,(R (R Z2892 u88 88) u104 104),(R (R Z2892 u88 88) u104 104)⟩⟩,⟨⟨Z328,Z4822,Z328,Z328⟩,⟨Z1354,Z5958,Z1354,Z1354⟩,⟨(R u100 (R u76 Z2286 76) 100),Z6871,(R u100 (R u76 Z2286 76) 100),(R u100 (R u76 Z2286 76) 100)⟩,⟨Z3197,Z7725,Z3197,Z3197⟩⟩,⟨⟨(R Z537 u12 12),(R (R Z5113 u14 14) u78 78),(R Z537 u12 12),(R Z537 u12 12)⟩,⟨Z1500,Z6154,Z1500,Z1500⟩,⟨(R u49 Z2495 49),Z7118,(R u49 Z2495 49),(R u49 Z2495 49)⟩,Z3620⟩,⟨⟨(R Z932 u84 84),Z5245,(R Z932 u84 84),(R Z932 u84 84)⟩,⟨(R u100 Z1799 100),(R Z6400 u64 64),(R u100 Z1799 100),(R u100 Z1799 100)⟩,⟨(R u113 Z2719 113),(R Z7408 u80 80),(R u113 Z2719 113),(R u113 Z2719 113)⟩,Z3882⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z4633 u103 103),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1200,Z5619,Z1200,Z1200⟩,⟨Z2162,Z6690,Z2162,Z2162⟩,⟨Z2982,Z7559,Z2982,Z2982⟩⟩,⟨⟨(R u40 Z357 40),(R Z4868 u103 103),(R u40 Z357 40),(R u40 Z357 40)⟩,⟨Z1391,Z6006,Z1391,Z1391⟩,⟨(R u109 Z2322 109),Z6968,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨(R (R Z3312 u124 124) u127 127),Z7785,(R (R Z3312 u124 124) u127 127),(R (R Z3312 u124 124) u127 127)⟩⟩,⟨⟨Z564,(R (R Z5134 u14 14) u78 78),Z564,Z564⟩,⟨(R u29 Z1556 29),Z6220,(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u113 Z2520 113),Z7170,(R u113 Z2520 113),(R u113 Z2520 113)⟩,Z3689⟩,⟨⟨(R u20 Z992 20),Z5301,(R u20 Z992 20),(R u20 Z992 20)⟩,⟨(R u100 Z1868 100),Z6444,(R u100 Z1868 100),(R u100 Z1868 100)⟩,⟨Z2772,(R Z7444 u80 80),Z2772,Z2772⟩,(R (R Z4132 u14 14) u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z4176 u14 14) u78 78),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u93 Z1070 93),Z5477,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨(R Z1972 u104 104),Z6542,(R Z1972 u104 104),(R Z1972 u104 104)⟩,⟨Z2810,(R Z7481 u80 80),Z2810,Z2810⟩⟩,⟨⟨(R u65 Z239 65),(R (R Z4763 u14 14) u78 78),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R u24 Z1221 24),Z5721,(R u24 Z1221 24),(R u24 Z1221 24)⟩,⟨Z2212,Z6750,Z2212,Z2212⟩,⟨(R (R Z3047 u124 124) u127 127),Z7619,(R (R Z3047 u124 124) u127 127),(R (R Z3047 u124 124) u127 127)⟩⟩,⟨⟨(R (R (R Z404 u80 80) u88 88) u104 104),(R (R Z5062 u14 14) u78 78),(R (R (R Z404 u80 80) u88 88) u104 104),(R (R (R Z404 u80 80) u88 88) u104 104)⟩,⟨(R u60 (R u20 Z1428 20) 60),Z6060,(R u60 (R u20 Z1428 20) 60),(R u60 (R u20 Z1428 20) 60)⟩,⟨(R u45 Z2383 45),Z7029,(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨Z3422,(R Z7848 u64 64),Z3422,Z3422⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(R (R Z5172 u14 14) u78 78),(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R Z1655 u80 80),(R Z6316 u80 80),(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨Z2575,(R Z7293 u80 80),Z2575,Z2575⟩,Z3763⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4362,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1138,Z5527,Z1138,Z1138⟩,⟨(R u40 Z2040 40),Z6584,(R u40 Z2040 40),(R u40 Z2040 40)⟩,⟨(R u40 Z2852 40),Z7515,(R u40 Z2852 40),(R u40 Z2852 40)⟩⟩,⟨⟨(R Z297 u78 78),(R Z4805 u103 103),(R Z297 u78 78),(R Z297 u78 78)⟩,⟨Z1335,(R Z5819 u103 103),Z1335,Z1335⟩,⟨(R u60 Z2248 60),(R Z6805 u64 64),(R u60 Z2248 60),(R u60 Z2248 60)⟩,⟨(R (R u60 Z3075 60) u64 64),Z7699,(R (R u60 Z3075 60) u64 64),(R (R u60 Z3075 60) u64 64)⟩⟩,⟨⟨(R u76 Z489 76),(R (R Z5097 u14 14) u78 78),(R u76 Z489 76),(R u76 Z489 76)⟩,⟨(R u93 Z1488 93),(R Z6110 u80 80),(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u40 Z2453 40),Z7084,(R u40 Z2453 40),(R u40 Z2453 40)⟩,Z3575⟩,⟨⟨(R Z802 u12 12),Z5220,(R Z802 u12 12),(R Z802 u12 12)⟩,⟨(R u100 Z1749 100),Z6368,(R u100 Z1749 100),(R u100 Z1749 100)⟩,⟨(R u113 Z2617 113),Z7364,(R u113 Z2617 113),(R u113 Z2617 113)⟩,Z3864⟩⟩,⟨⟨⟨(R u1 Z99 1),Z4520,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z1174,Z5568,Z1174,Z1174⟩,⟨(R u109 Z2122 109),Z6660,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨(R u113 Z2933 113),Z7537,(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨Z334,(R Z4830 u103 103),Z334,Z334⟩,⟨Z1358,(R Z5970 u80 80),Z1358,Z1358⟩,⟨(R u45 Z2305 45),(R Z6883 u64 64),(R u45 Z2305 45),(R u45 Z2305 45)⟩,⟨Z3208,(R Z7732 u64 64),Z3208,Z3208⟩⟩,⟨⟨(R u76 Z543 76),(R (R (R Z5119 u14 14) u78 78) u103 103),(R u76 Z543 76),(R u76 Z543 76)⟩,⟨(R u29 Z1505 29),(R Z6168 u64 64),(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u113 Z2508 113),Z7125,(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z3637⟩,⟨⟨(R u20 Z941 20),Z5253,(R u20 Z941 20),(R u20 Z941 20)⟩,⟨(R u100 Z1847 100),Z6412,(R u100 Z1847 100),(R u100 Z1847 100)⟩,⟨Z2742,(R Z7416 u80 80),Z2742,Z2742⟩,Z3886⟩⟩,⟨⟨⟨Z139,Z4652,Z139,Z139⟩,⟨(R u24 Z1205 24),(R Z5630 u103 103),(R u24 Z1205 24),(R u24 Z1205 24)⟩,⟨Z2177,Z6704,Z2177,Z2177⟩,⟨(R Z2993 u124 124),(R Z7565 u64 64),(R Z2993 u124 124),(R Z2993 u124 124)⟩⟩,⟨⟨(R u40 Z362 40),Z4872,(R u40 Z362 40),(R u40 Z362 40)⟩,⟨Z1401,Z6014,Z1401,Z1401⟩,⟨(R u109 Z2326 109),Z6986,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3318,Z7820,Z3318,Z3318⟩⟩,⟨⟨(R u76 Z599 76),(R (R Z5141 u14 14) u78 78),(R u76 Z599 76),(R u76 Z599 76)⟩,⟨(R u63 (R u29 Z1566 29) 63),Z6250,(R u63 (R u29 Z1566 29) 63),(R u63 (R u29 Z1566 29) 63)⟩,⟨(R u49 Z2525 49),(R Z7195 u80 80),(R u49 Z2525 49),(R u49 Z2525 49)⟩,Z3707⟩,⟨⟨(R u24 (R u20 Z996 20) 24),(R Z5423 u103 103),(R u24 (R u20 Z996 20) 24),(R u24 (R u20 Z996 20) 24)⟩,⟨(R u45 Z1873 45),Z6496,(R u45 Z1873 45),(R u45 Z1873 45)⟩,⟨Z2776,(R Z7451 u80 80),Z2776,Z2776⟩,(R (R Z4140 u14 14) u78 78)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R (R Z4154 u14 14) u78 78),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u24 (R u20 Z1001 20) 24),Z5437,(R u24 (R u20 Z1001 20) 24),(R u24 (R u20 Z1001 20) 24)⟩,⟨(R Z1920 u103 103),Z6512,(R Z1920 u103 103),(R Z1920 u103 103)⟩,⟨Z2781,(R Z7459 u80 80),Z2781,Z2781⟩⟩,⟨⟨(R u100 (R u76 Z176 76) 100),Z4714,(R u100 (R u76 Z176 76) 100),(R u100 (R u76 Z176 76) 100)⟩,⟨(R u24 Z1210 24),Z5657,(R u24 Z1210 24),(R u24 Z1210 24)⟩,⟨Z2185,Z6725,Z2185,Z2185⟩,⟨(R Z2998 u124 124),Z7585,(R Z2998 u124 124),(R Z2998 u124 124)⟩⟩,⟨⟨(R u40 Z368 40),(R Z4881 u103 103),(R u40 Z368 40),(R u40 Z368 40)⟩,⟨Z1410,(R Z6026 u64 64),Z1410,Z1410⟩,⟨(R u45 Z2332 45),Z6994,(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨Z3351,Z7828,Z3351,Z3351⟩⟩,⟨⟨(R u76 Z607 76),(R (R (R Z5157 u14 14) u78 78) u103 103),(R u76 Z607 76),(R u76 Z607 76)⟩,⟨(R u93 Z1581 93),Z6272,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u113 Z2549 113),Z7209,(R u113 Z2549 113),(R u113 Z2549 113)⟩,Z3722⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z4224 u103 103),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u93 Z1088 93),(R Z5486 u103 103),(R u93 Z1088 93),(R u93 Z1088 93)⟩,⟨(R u40 Z1978 40),Z6552,(R u40 Z1978 40),(R u40 Z1978 40)⟩,⟨(R Z2836 u103 103),Z7490,(R Z2836 u103 103),(R Z2836 u103 103)⟩⟩,⟨⟨Z270,Z4771,Z270,Z270⟩,⟨(R u93 Z1287 93),Z5734,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z2232,(R Z6787 u80 80),Z2232,Z2232⟩,⟨(R u60 Z3055 60),(R Z7629 u64 64),(R u60 Z3055 60),(R u60 Z3055 60)⟩⟩,⟨⟨(R u65 Z441 65),(R (R Z5068 u14 14) u78 78),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u76 Z1451 76),Z6076,(R u76 Z1451 76),(R u76 Z1451 76)⟩,⟨(R u45 Z2395 45),Z7054,(R u45 Z2395 45),(R u45 Z2395 45)⟩,Z3465⟩,⟨⟨Z750,(R (R Z5179 u14 14) u78 78),Z750,Z750⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z6338 u80 80),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u49 Z2589 49),Z7307,(R u49 Z2589 49),(R u49 Z2589 49)⟩,Z3813⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4434,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R Z1143 u88 88),Z5537,(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨(R u40 (R Z2051 u36 36) 40),(R Z6600 u64 64),(R u40 (R Z2051 u36 36) 40),(R u40 (R Z2051 u36 36) 40)⟩,⟨Z2868,Z7520,Z2868,Z2868⟩⟩,⟨⟨Z308,Z4811,Z308,Z308⟩,⟨Z1345,Z5839,Z1345,Z1345⟩,⟨(R u76 Z2272 76),Z6815,(R u76 Z2272 76),(R u76 Z2272 76)⟩,⟨(R u109 (R u93 Z3151 93) 109),Z7716,(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨(R Z510 u78 78),(R (R Z5104 u14 14) u78 78),(R Z510 u78 78),(R Z510 u78 78)⟩,⟨(R u93 Z1493 93),Z6128,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R (R Z2483 u80 80) u104 104),Z7090,(R (R Z2483 u80 80) u104 104),(R (R Z2483 u80 80) u104 104)⟩,Z3593⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z5229,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1763,Z6384,Z1763,Z1763⟩,⟨(R (R Z2676 u84 84) u124 124),(R Z7398 u80 80),(R (R Z2676 u84 84) u124 124),(R (R Z2676 u84 84) u124 124)⟩,Z3875⟩⟩,⟨⟨⟨(R u1 Z104 1),(R Z4590 u103 103),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1193,Z5593,Z1193,Z1193⟩,⟨Z2151,Z6674,Z2151,Z2151⟩,⟨Z2952,Z7550,Z2952,Z2952⟩⟩,⟨⟨(R Z349 u103 103),Z4842,(R Z349 u103 103),(R Z349 u103 103)⟩,⟨Z1380,Z5988,Z1380,Z1380⟩,⟨(R u109 Z2315 109),(R Z6941 u80 80),(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨(R (R u63 (R Z3235 u61 61) 63) u64 64),Z7754,(R (R u63 (R Z3235 u61 61) 63) u64 64),(R (R u63 (R Z3235 u61 61) 63) u64 64)⟩⟩,⟨⟨(R u76 Z548 76),(R (R Z5125 u14 14) u78 78),(R u76 Z548 76),(R u76 Z548 76)⟩,⟨(R u93 Z1530 93),Z6198,(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R u113 Z2513 113),Z7155,(R u113 Z2513 113),(R u113 Z2513 113)⟩,Z3645⟩,⟨⟨(R Z983 u84 84),Z5280,(R Z983 u84 84),(R Z983 u84 84)⟩,⟨(R u100 Z1858 100),Z6426,(R u100 Z1858 100),(R u100 Z1858 100)⟩,⟨Z2755,(R (R Z7422 u64 64) u80 80),Z2755,Z2755⟩,Z4016⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R (R Z4162 u14 14) u78 78),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u20 Z1005 20),(R Z5456 u103 103),(R u20 Z1005 20),(R u20 Z1005 20)⟩,⟨(R u40 Z1937 40),Z6520,(R u40 Z1937 40),(R u40 Z1937 40)⟩,⟨Z2785,(R Z7472 u80 80),Z2785,Z2785⟩⟩,⟨⟨(R u100 (R u76 Z185 76) 100),(R (R Z4755 u14 14) u78 78),(R u100 (R u76 Z185 76) 100),(R u100 (R u76 Z185 76) 100)⟩,⟨(R u24 (R u20 Z1214 20) 24),Z5673,(R u24 (R u20 Z1214 20) 24),(R u24 (R u20 Z1214 20) 24)⟩,⟨Z2189,Z6734,Z2189,Z2189⟩,⟨(R u60 Z3007 60),Z7591,(R u60 Z3007 60),(R u60 Z3007 60)⟩⟩,⟨⟨(R u40 (R u24 Z372 24) 40),Z4890,(R u40 (R u24 Z372 24) 40),(R u40 (R u24 Z372 24) 40)⟩,⟨Z1414,Z6034,Z1414,Z1414⟩,⟨(R u109 Z2356 109),Z7020,(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨Z3373,Z7833,Z3373,Z3373⟩⟩,⟨⟨(R (R u76 Z614 76) u80 80),(R (R Z5161 u14 14) u78 78),(R (R u76 Z614 76) u80 80),(R (R u76 Z614 76) u80 80)⟩,⟨(R u93 Z1593 93),Z6284,(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u113 Z2553 113),Z7221,(R u113 Z2553 113),(R u113 Z2553 113)⟩,Z3735⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4318,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1102,Z5495,Z1102,Z1102⟩,⟨Z1996,Z6560,Z1996,Z1996⟩,⟨Z2840,Z7495,Z2840,Z2840⟩⟩,⟨⟨Z283,(R Z4776 u103 103),Z283,Z283⟩,⟨Z1304,(R Z5792 u103 103),Z1304,Z1304⟩,⟨Z2238,Z6795,Z2238,Z2238⟩,⟨(R u60 Z3062 60),Z7690,(R u60 Z3062 60),(R u60 Z3062 60)⟩⟩,⟨⟨Z455,(R (R Z5089 u14 14) u78 78),Z455,Z455⟩,⟨(R u29 Z1473 29),Z6086,(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u109 Z2409 109),(R Z7075 u80 80),(R u109 Z2409 109),(R u109 Z2409 109)⟩,Z3472⟩,⟨⟨(R Z774 u80 80),(R (R Z5188 u14 14) u78 78),(R Z774 u80 80),(R Z774 u80 80)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R Z6346 u64 64) u80 80),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2604 113),Z7313,(R u113 Z2604 113),(R u113 Z2604 113)⟩,Z3823⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4446,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R Z1147 u88 88),Z5555,(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨(R u40 (R Z2055 u36 36) 40),Z6640,(R u40 (R Z2055 u36 36) 40),(R u40 (R Z2055 u36 36) 40)⟩,⟨(R (R Z2889 u88 88) u104 104),Z7525,(R (R Z2889 u88 88) u104 104),(R (R Z2889 u88 88) u104 104)⟩⟩,⟨⟨Z321,Z4817,Z321,Z321⟩,⟨Z1350,Z5864,Z1350,Z1350⟩,⟨(R u100 Z2279 100),Z6834,(R u100 Z2279 100),(R u100 Z2279 100)⟩,⟨(R (R Z3181 u61 61) u64 64),Z7721,(R (R Z3181 u61 61) u64 64),(R (R Z3181 u61 61) u64 64)⟩⟩,⟨⟨(R Z533 u12 12),(R (R Z5109 u14 14) u78 78),(R Z533 u12 12),(R Z533 u12 12)⟩,⟨(R u93 Z1497 93),Z6146,(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R (R Z2487 u80 80) u104 104),Z7101,(R (R Z2487 u80 80) u104 104),(R (R Z2487 u80 80) u104 104)⟩,Z3615⟩,⟨⟨Z927,Z5238,Z927,Z927⟩,⟨(R Z1787 u36 36),Z6394,(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨(R u113 Z2708 113),(R Z7405 u80 80),(R u113 Z2708 113),(R u113 Z2708 113)⟩,Z3879⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4614,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R Z1197 u88 88),Z5603,(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨Z2157,Z6682,Z2157,Z2157⟩,⟨Z2965,Z7554,Z2965,Z2965⟩⟩,⟨⟨Z353,Z4853,Z353,Z353⟩,⟨Z1385,Z5996,Z1385,Z1385⟩,⟨(R u109 Z2319 109),Z6952,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3306,Z7776,Z3306,Z3306⟩⟩,⟨⟨Z555,(R (R Z5131 u14 14) u78 78),Z555,Z555⟩,⟨(R Z1552 u78 78),Z6214,(R Z1552 u78 78),(R Z1552 u78 78)⟩,⟨(R u113 Z2517 113),Z7167,(R u113 Z2517 113),(R u113 Z2517 113)⟩,Z3672⟩,⟨⟨Z988,(R Z5290 u103 103),Z988,Z988⟩,⟨(R (R u100 Z1865 100) u104 104),Z6434,(R (R u100 Z1865 100) u104 104),(R (R u100 Z1865 100) u104 104)⟩,⟨Z2768,(R Z7439 u80 80),Z2768,Z2768⟩,(R (R Z4122 u14 14) u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z4170 u14 14) u78 78),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u20 Z1009 20),(R Z5473 u103 103),(R u20 Z1009 20),(R u20 Z1009 20)⟩,⟨Z1967,(R Z6532 u64 64),Z1967,Z1967⟩,⟨(R u63 Z2796 63),(R Z7477 u80 80),(R u63 Z2796 63),(R u63 Z2796 63)⟩⟩,⟨⟨(R u65 Z227 65),(R (R (R Z4760 u14 14) u78 78) u103 103),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u24 (R u20 Z1218 20) 24),Z5694,(R u24 (R u20 Z1218 20) 24),(R u24 (R u20 Z1218 20) 24)⟩,⟨Z2204,Z6742,Z2204,Z2204⟩,⟨Z3041,Z7613,Z3041,Z3041⟩⟩,⟨⟨(R (R Z401 u80 80) u104 104),(R (R Z5059 u14 14) u78 78),(R (R Z401 u80 80) u104 104),(R (R Z401 u80 80) u104 104)⟩,⟨(R u60 Z1420 60),Z6050,(R u60 Z1420 60),(R u60 Z1420 60)⟩,⟨(R u109 Z2361 109),Z7025,(R u109 Z2361 109),(R u109 Z2361 109)⟩,⟨Z3386,(R Z7842 u64 64),Z3386,Z3386⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),(R (R (R Z5167 u14 14) u78 78) u103 103),(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨Z1639,(R Z6306 u80 80),Z1639,Z1639⟩,⟨(R u113 Z2557 113),Z7262,(R u113 Z2557 113),(R u113 Z2557 113)⟩,Z3759⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4338 u103 103),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1127,Z5521,Z1127,Z1127⟩,⟨(R u40 Z2034 40),Z6578,(R u40 Z2034 40),(R u40 Z2034 40)⟩,⟨(R u40 Z2846 40),(R Z7500 u64 64),(R u40 Z2846 40),(R u40 Z2846 40)⟩⟩,⟨⟨Z292,Z4799,Z292,Z292⟩,⟨Z1329,Z5807,Z1329,Z1329⟩,⟨Z2242,Z6801,Z2242,Z2242⟩,⟨(R u60 Z3072 60),Z7694,(R u60 Z3072 60),(R u60 Z3072 60)⟩⟩,⟨⟨(R (R Z482 u12 12) u14 14),(R (R (R Z5094 u14 14) u78 78) u103 103),(R (R Z482 u12 12) u14 14),(R (R Z482 u12 12) u14 14)⟩,⟨(R u93 Z1485 93),(R Z6097 u64 64),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨Z2435,(R Z7080 u80 80),Z2435,Z2435⟩,Z3564⟩,⟨⟨Z787,Z5215,Z787,Z787⟩,⟨(R Z1734 u36 36),Z6358,(R Z1734 u36 36),(R Z1734 u36 36)⟩,⟨(R u113 Z2614 113),Z7317,(R u113 Z2614 113),(R u113 Z2614 113)⟩,Z3858⟩⟩,⟨⟨⟨(R u1 Z90 1),Z4464,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R u24 Z1158 24),(R Z5562 u103 103),(R u24 Z1158 24),(R u24 Z1158 24)⟩,⟨(R u109 Z2110 109),Z6654,(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨(R u49 Z2895 49),Z7534,(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨Z329,Z4824,Z329,Z329⟩,⟨Z1355,Z5960,Z1355,Z1355⟩,⟨(R u45 Z2297 45),Z6876,(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨Z3198,Z7727,Z3198,Z3198⟩⟩,⟨⟨(R u76 Z539 76),(R (R Z5115 u14 14) u78 78),(R u76 Z539 76),(R u76 Z539 76)⟩,⟨(R u29 Z1501 29),Z6156,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u49 Z2505 49),Z7121,(R u49 Z2505 49),(R u49 Z2505 49)⟩,Z3632⟩,⟨⟨(R Z933 u84 84),Z5247,(R Z933 u84 84),(R Z933 u84 84)⟩,⟨(R u100 Z1800 100),Z6406,(R u100 Z1800 100),(R u100 Z1800 100)⟩,⟨(R u113 Z2726 113),(R Z7409 u80 80),(R u113 Z2726 113),(R u113 Z2726 113)⟩,Z3883⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z4636 u103 103),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u24 (R u20 Z1202 20) 24),Z5620,(R u24 (R u20 Z1202 20) 24),(R u24 (R u20 Z1202 20) 24)⟩,⟨Z2164,Z6692,Z2164,Z2164⟩,⟨Z2989,(R Z7560 u64 64),Z2989,Z2989⟩⟩,⟨⟨(R u24 Z359 24),Z4869,(R u24 Z359 24),(R u24 Z359 24)⟩,⟨Z1393,Z6008,Z1393,Z1393⟩,⟨(R u109 Z2323 109),Z6969,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨(R (R Z3313 u124 124) u127 127),Z7789,(R (R Z3313 u124 124) u127 127),(R (R Z3313 u124 124) u127 127)⟩⟩,⟨⟨(R u76 Z593 76),(R (R Z5136 u14 14) u78 78),(R u76 Z593 76),(R u76 Z593 76)⟩,⟨(R u63 (R u29 Z1557 29) 63),Z6238,(R u63 (R u29 Z1557 29) 63),(R u63 (R u29 Z1557 29) 63)⟩,⟨(R u113 Z2521 113),Z7174,(R u113 Z2521 113),(R u113 Z2521 113)⟩,Z3690⟩,⟨⟨(R u20 Z993 20),Z5303,(R u20 Z993 20),(R u20 Z993 20)⟩,⟨(R (R u100 Z1869 100) u104 104),(R Z6446 u64 64),(R (R u100 Z1869 100) u104 104),(R (R u100 Z1869 100) u104 104)⟩,⟨Z2773,(R Z7446 u80 80),Z2773,Z2773⟩,(R (R Z4134 u14 14) u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R (R Z4182 u14 14) u78 78),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u93 Z1076 93),(R Z5481 u103 103),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨(R Z1973 u104 104),Z6544,(R Z1973 u104 104),(R Z1973 u104 104)⟩,⟨Z2817,(R Z7484 u80 80),Z2817,Z2817⟩⟩,⟨⟨Z244,(R (R Z4764 u14 14) u78 78),Z244,Z244⟩,⟨Z1254,(R Z5725 u103 103),Z1254,Z1254⟩,⟨Z2215,(R Z6779 u80 80),Z2215,Z2215⟩,⟨(R (R Z3048 u124 124) u127 127),Z7620,(R (R Z3048 u124 124) u127 127),(R (R Z3048 u124 124) u127 127)⟩⟩,⟨⟨(R (R (R Z405 u80 80) u88 88) u104 104),(R (R Z5064 u14 14) u78 78),(R (R (R Z405 u80 80) u88 88) u104 104),(R (R (R Z405 u80 80) u88 88) u104 104)⟩,⟨(R u60 (R u20 Z1431 20) 60),Z6062,(R u60 (R u20 Z1431 20) 60),(R u60 (R u20 Z1431 20) 60)⟩,⟨(R u45 Z2384 45),Z7034,(R u45 Z2384 45),(R u45 Z2384 45)⟩,⟨Z3427,Z7849,Z3427,Z3427⟩⟩,⟨⟨Z724,(R (R Z5173 u14 14) u78 78),Z724,Z724⟩,⟨(R (R Z1656 u80 80) u88 88),(R Z6322 u80 80),(R (R Z1656 u80 80) u88 88),(R (R Z1656 u80 80) u88 88)⟩,⟨(R u49 Z2576 49),(R Z7298 u80 80),(R u49 Z2576 49),(R u49 Z2576 49)⟩,Z3764⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4370,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1139,Z5533,Z1139,Z1139⟩,⟨(R u40 Z2044 40),Z6588,(R u40 Z2044 40),(R u40 Z2044 40)⟩,⟨(R u24 Z2853 24),Z7516,(R u24 Z2853 24),(R u24 Z2853 24)⟩⟩,⟨⟨(R Z298 u78 78),Z4806,(R Z298 u78 78),(R Z298 u78 78)⟩,⟨Z1337,(R Z5821 u103 103),Z1337,Z1337⟩,⟨(R u60 Z2254 60),Z6807,(R u60 Z2254 60),(R u60 Z2254 60)⟩,⟨(R (R u60 Z3077 60) u64 64),Z7702,(R (R u60 Z3077 60) u64 64),(R (R u60 Z3077 60) u64 64)⟩⟩,⟨⟨Z495,(R (R Z5098 u14 14) u78 78),Z495,Z495⟩,⟨(R u93 Z1489 93),Z6114,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R Z2458 u64 64),Z7085,(R Z2458 u64 64),(R Z2458 u64 64)⟩,Z3578⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z5223,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u100 Z1751 100),Z6374,(R u100 Z1751 100),(R u100 Z1751 100)⟩,⟨Z2628,Z7377,Z2628,Z2628⟩,Z3866⟩⟩,⟨⟨⟨(R u1 Z100 1),(R Z4524 u103 103),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1186,Z5573,Z1186,Z1186⟩,⟨(R u109 Z2128 109),Z6664,(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨(R u113 Z2934 113),Z7546,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨Z340,Z4831,Z340,Z340⟩,⟨Z1359,Z5974,Z1359,Z1359⟩,⟨(R u45 Z2306 45),(R Z6886 u80 80),(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨Z3209,Z7735,Z3209,Z3209⟩⟩,⟨⟨(R u76 Z544 76),(R (R Z5120 u14 14) u78 78),(R u76 Z544 76),(R u76 Z544 76)⟩,⟨(R u29 Z1507 29),Z6178,(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u113 Z2509 113),Z7126,(R u113 Z2509 113),(R u113 Z2509 113)⟩,Z3639⟩,⟨⟨Z962,Z5256,Z962,Z962⟩,⟨(R u100 Z1848 100),Z6414,(R u100 Z1848 100),(R u100 Z1848 100)⟩,⟨Z2748,(R Z7417 u80 80),Z2748,Z2748⟩,(R (R Z3978 u14 14) u78 78)⟩⟩,⟨⟨⟨Z141,Z4666,Z141,Z141⟩,⟨(R u24 (R u20 Z1206 20) 24),Z5633,(R u24 (R u20 Z1206 20) 24),(R u24 (R u20 Z1206 20) 24)⟩,⟨Z2180,(R Z6708 u64 64),Z2180,Z2180⟩,⟨(R Z2994 u124 124),(R Z7566 u64 64),(R Z2994 u124 124),(R Z2994 u124 124)⟩⟩,⟨⟨(R u40 (R u24 Z363 24) 40),Z4874,(R u40 (R u24 Z363 24) 40),(R u40 (R u24 Z363 24) 40)⟩,⟨Z1406,Z6016,Z1406,Z1406⟩,⟨(R u109 Z2328 109),Z6987,(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z3331,Z7821,Z3331,Z3331⟩⟩,⟨⟨(R u76 Z600 76),(R (R Z5142 u14 14) u78 78),(R u76 Z600 76),(R u76 Z600 76)⟩,⟨(R u29 Z1567 29),Z6256,(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u49 Z2527 49),(R Z7199 u80 80),(R u49 Z2527 49),(R u49 Z2527 49)⟩,Z3708⟩,⟨⟨(R u20 Z997 20),Z5424,(R u20 Z997 20),(R u20 Z997 20)⟩,⟨Z1894,Z6498,Z1894,Z1894⟩,⟨Z2777,(R Z7454 u80 80),Z2777,Z2777⟩,(R (R Z4142 u14 14) u78 78)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R Z4156 u14 14) u78 78),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u24 (R u20 Z1002 20) 24),Z5438,(R u24 (R u20 Z1002 20) 24),(R u24 (R u20 Z1002 20) 24)⟩,⟨Z1924,Z6514,Z1924,Z1924⟩,⟨Z2782,(R Z7468 u80 80),Z2782,Z2782⟩⟩,⟨⟨(R u76 Z178 76),(R (R Z4751 u14 14) u78 78),(R u76 Z178 76),(R u76 Z178 76)⟩,⟨(R u24 Z1211 24),Z5658,(R u24 Z1211 24),(R u24 Z1211 24)⟩,⟨Z2186,Z6728,Z2186,Z2186⟩,⟨Z2999,Z7586,Z2999,Z2999⟩⟩,⟨⟨(R u40 (R u24 Z369 24) 40),Z4885,(R u40 (R u24 Z369 24) 40),(R u40 (R u24 Z369 24) 40)⟩,⟨Z1411,(R Z6028 u64 64),Z1411,Z1411⟩,⟨(R u45 Z2334 45),Z7016,(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨Z3352,Z7830,Z3352,Z3352⟩⟩,⟨⟨(R u76 Z611 76),(R (R Z5158 u14 14) u78 78),(R u76 Z611 76),(R u76 Z611 76)⟩,⟨(R u93 Z1582 93),Z6274,(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u113 Z2550 113),Z7211,(R u113 Z2550 113),(R u113 Z2550 113)⟩,Z3726⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4232,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1091,Z5490,Z1091,Z1091⟩,⟨(R u40 Z1983 40),Z6554,(R u40 Z1983 40),(R u40 Z1983 40)⟩,⟨(R (R Z2837 u103 103) u127 127),Z7491,(R (R Z2837 u103 103) u127 127),(R (R Z2837 u103 103) u127 127)⟩⟩,⟨⟨(R Z273 u14 14),Z4772,(R Z273 u14 14),(R Z273 u14 14)⟩,⟨(R u93 Z1292 93),Z5736,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z2235,(R Z6790 u80 80),Z2235,Z2235⟩,⟨(R u60 Z3056 60),(R Z7631 u64 64),(R u60 Z3056 60),(R u60 Z3056 60)⟩⟩,⟨⟨(R u65 Z446 65),(R (R Z5069 u14 14) u78 78),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R (R Z1461 u84 84) u124 124),Z6078,(R (R Z1461 u84 84) u124 124),(R (R Z1461 u84 84) u124 124)⟩,⟨(R u63 (R u45 Z2396 45) 63),(R Z7068 u80 80),(R u63 (R u45 Z2396 45) 63),(R u63 (R u45 Z2396 45) 63)⟩,Z3469⟩,⟨⟨(R Z771 u80 80),(R (R Z5181 u14 14) u78 78),(R Z771 u80 80),(R Z771 u80 80)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z6340 u80 80),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u49 Z2591 49),Z7309,(R u49 Z2591 49),(R u49 Z2591 49)⟩,Z3816⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4440 u103 103),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R Z1144 u88 88),Z5538,(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨(R u40 (R Z2052 u36 36) 40),Z6632,(R u40 (R Z2052 u36 36) 40),(R u40 (R Z2052 u36 36) 40)⟩,⟨Z2871,(R Z7521 u64 64),Z2871,Z2871⟩⟩,⟨⟨Z309,Z4813,Z309,Z309⟩,⟨Z1347,Z5843,Z1347,Z1347⟩,⟨(R u100 Z2273 100),Z6816,(R u100 Z2273 100),(R u100 Z2273 100)⟩,⟨Z3158,Z7718,Z3158,Z3158⟩⟩,⟨⟨Z512,(R (R Z5106 u14 14) u78 78),Z512,Z512⟩,⟨(R u93 Z1494 93),Z6130,(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R Z2484 u80 80),Z7091,(R Z2484 u80 80),(R Z2484 u80 80)⟩,Z3596⟩,⟨⟨Z883,Z5231,Z883,Z883⟩,⟨Z1765,Z6386,Z1765,Z1765⟩,⟨Z2681,(R Z7400 u80 80),Z2681,Z2681⟩,Z3876⟩⟩,⟨⟨⟨(R u65 Z115 65),(R Z4592 u103 103),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1194,Z5599,Z1194,Z1194⟩,⟨Z2152,Z6676,Z2152,Z2152⟩,⟨(R u60 Z2958 60),(R Z7551 u64 64),(R u60 Z2958 60),(R u60 Z2958 60)⟩⟩,⟨⟨(R Z350 u103 103),Z4850,(R Z350 u103 103),(R Z350 u103 103)⟩,⟨Z1382,Z5990,Z1382,Z1382⟩,⟨(R u109 Z2316 109),(R Z6943 u80 80),(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨(R u63 (R Z3237 u61 61) 63),Z7756,(R u63 (R Z3237 u61 61) 63),(R u63 (R Z3237 u61 61) 63)⟩⟩,⟨⟨Z550,(R (R Z5127 u14 14) u78 78),Z550,Z550⟩,⟨(R u93 Z1531 93),Z6200,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u113 Z2514 113),Z7156,(R u113 Z2514 113),(R u113 Z2514 113)⟩,Z3647⟩,⟨⟨(R Z984 u84 84),Z5283,(R Z984 u84 84),(R Z984 u84 84)⟩,⟨(R u100 Z1859 100),Z6428,(R u100 Z1859 100),(R u100 Z1859 100)⟩,⟨Z2757,(R Z7434 u80 80),Z2757,Z2757⟩,(R Z4020 u103 103)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R Z4164 u14 14) u78 78),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u24 (R u20 Z1006 20) 24),Z5457,(R u24 (R u20 Z1006 20) 24),(R u24 (R u20 Z1006 20) 24)⟩,⟨(R u40 Z1940 40),Z6524,(R u40 Z1940 40),(R u40 Z1940 40)⟩,⟨Z2786,(R (R Z7473 u64 64) u80 80),Z2786,Z2786⟩⟩,⟨⟨(R u1 Z195 1),(R (R Z4756 u14 14) u78 78),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R u24 Z1215 24),(R Z5681 u103 103),(R u24 Z1215 24),(R u24 Z1215 24)⟩,⟨Z2197,Z6735,Z2197,Z2197⟩,⟨(R u60 Z3009 60),Z7599,(R u60 Z3009 60),(R u60 Z3009 60)⟩⟩,⟨⟨(R u40 (R u24 Z373 24) 40),Z4894,(R u40 (R u24 Z373 24) 40),(R u40 (R u24 Z373 24) 40)⟩,⟨(R u20 Z1415 20),Z6036,(R u20 Z1415 20),(R u20 Z1415 20)⟩,⟨(R u109 Z2357 109),(R Z7021 u64 64),(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨Z3375,Z7835,Z3375,Z3375⟩⟩,⟨⟨(R u76 Z615 76),(R (R Z5163 u14 14) u78 78),(R u76 Z615 76),(R u76 Z615 76)⟩,⟨Z1606,(R Z6294 u80 80),Z1606,Z1606⟩,⟨(R u113 Z2554 113),Z7242,(R u113 Z2554 113),(R u113 Z2554 113)⟩,Z3739⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4322,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u24 Z1107 24),Z5499,(R u24 Z1107 24),(R u24 Z1107 24)⟩,⟨Z2003,Z6564,Z2003,Z2003⟩,⟨Z2841,Z7496,Z2841,Z2841⟩⟩,⟨⟨Z285,Z4777,Z285,Z285⟩,⟨Z1307,Z5797,Z1307,Z1307⟩,⟨Z2239,Z6796,Z2239,Z2239⟩,⟨(R u60 Z3066 60),Z7691,(R u60 Z3066 60),(R u60 Z3066 60)⟩⟩,⟨⟨Z459,(R (R Z5090 u14 14) u78 78),Z459,Z459⟩,⟨(R u29 Z1477 29),Z6088,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u109 Z2412 109),(R Z7076 u80 80),(R u109 Z2412 109),(R u109 Z2412 109)⟩,Z3498⟩,⟨⟨Z776,Z5208,Z776,Z776⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R Z6348 u64 64) u80 80),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2605 113),Z7314,(R u113 Z2605 113),(R u113 Z2605 113)⟩,Z3824⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4450,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1148,(R Z5559 u103 103),Z1148,Z1148⟩,⟨(R u40 (R Z2056 u36 36) 40),Z6644,(R u40 (R Z2056 u36 36) 40),(R u40 (R Z2056 u36 36) 40)⟩,⟨(R (R Z2890 u88 88) u104 104),(R Z7530 u64 64),(R (R Z2890 u88 88) u104 104),(R (R Z2890 u88 88) u104 104)⟩⟩,⟨⟨Z323,(R Z4818 u103 103),Z323,Z323⟩,⟨Z1352,Z5954,Z1352,Z1352⟩,⟨(R u76 Z2281 76),(R Z6868 u64 64),(R u76 Z2281 76),(R u76 Z2281 76)⟩,⟨(R (R Z3182 u61 61) u64 64),Z7723,(R (R Z3182 u61 61) u64 64),(R (R Z3182 u61 61) u64 64)⟩⟩,⟨⟨(R Z534 u12 12),(R (R Z5110 u14 14) u78 78),(R Z534 u12 12),(R Z534 u12 12)⟩,⟨(R u93 Z1498 93),Z6148,(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u49 Z2490 49),Z7103,(R u49 Z2490 49),(R u49 Z2490 49)⟩,Z3618⟩,⟨⟨(R Z930 u84 84),Z5240,(R Z930 u84 84),(R Z930 u84 84)⟩,⟨(R Z1788 u36 36),Z6396,(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R u113 Z2713 113),(R Z7406 u80 80),(R u113 Z2713 113),(R u113 Z2713 113)⟩,Z3880⟩⟩,⟨⟨⟨(R u65 Z125 65),(R Z4624 u103 103),(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R Z1198 u88 88),Z5606,(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨Z2158,Z6684,Z2158,Z2158⟩,⟨Z2978,Z7555,Z2978,Z2978⟩⟩,⟨⟨Z355,Z4854,Z355,Z355⟩,⟨Z1388,Z6002,Z1388,Z1388⟩,⟨(R u109 Z2320 109),Z6953,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3310,Z7777,Z3310,Z3310⟩⟩,⟨⟨Z556,(R (R Z5132 u14 14) u78 78),Z556,Z556⟩,⟨Z1553,Z6216,Z1553,Z1553⟩,⟨(R u113 Z2518 113),Z7168,(R u113 Z2518 113),(R u113 Z2518 113)⟩,Z3675⟩,⟨⟨(R u24 (R u20 Z990 20) 24),Z5292,(R u24 (R u20 Z990 20) 24),(R u24 (R u20 Z990 20) 24)⟩,⟨(R (R u100 Z1866 100) u104 104),Z6436,(R (R u100 Z1866 100) u104 104),(R (R u100 Z1866 100) u104 104)⟩,⟨Z2769,(R Z7441 u80 80),Z2769,Z2769⟩,(R (R Z4124 u14 14) u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z4172 u14 14) u78 78),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1042,Z5474,Z1042,Z1042⟩,⟨Z1969,Z6534,Z1969,Z1969⟩,⟨Z2797,(R Z7479 u80 80),Z2797,Z2797⟩⟩,⟨⟨(R u65 Z232 65),(R (R Z4761 u14 14) u78 78),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u24 (R u20 Z1219 20) 24),Z5698,(R u24 (R u20 Z1219 20) 24),(R u24 (R u20 Z1219 20) 24)⟩,⟨Z2209,Z6745,Z2209,Z2209⟩,⟨Z3045,Z7616,Z3045,Z3045⟩⟩,⟨⟨(R (R Z402 u88 88) u104 104),(R (R Z5060 u14 14) u78 78),(R (R Z402 u88 88) u104 104),(R (R Z402 u88 88) u104 104)⟩,⟨(R u60 (R u20 Z1422 20) 60),Z6052,(R u60 (R u20 Z1422 20) 60),(R u60 (R u20 Z1422 20) 60)⟩,⟨(R u109 Z2363 109),(R Z7026 u64 64),(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨Z3390,Z7844,Z3390,Z3390⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),(R (R (R Z5168 u14 14) u78 78) u103 103),(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨Z1645,(R Z6308 u80 80),Z1645,Z1645⟩,⟨(R u113 Z2558 113),Z7278,(R u113 Z2558 113),(R u113 Z2558 113)⟩,Z3760⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4340 u103 103),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1128,(R Z5524 u103 103),Z1128,Z1128⟩,⟨(R u40 Z2038 40),Z6580,(R u40 Z2038 40),(R u40 Z2038 40)⟩,⟨(R u24 Z2847 24),Z7512,(R u24 Z2847 24),(R u24 Z2847 24)⟩⟩,⟨⟨(R Z294 u78 78),Z4802,(R Z294 u78 78),(R Z294 u78 78)⟩,⟨Z1330,Z5809,Z1330,Z1330⟩,⟨Z2243,Z6803,Z2243,Z2243⟩,⟨(R (R u60 Z3073 60) u64 64),Z7695,(R (R u60 Z3073 60) u64 64),(R (R u60 Z3073 60) u64 64)⟩⟩,⟨⟨(R (R Z485 u12 12) u14 14),(R (R Z5095 u14 14) u78 78),(R (R Z485 u12 12) u14 14),(R (R Z485 u12 12) u14 14)⟩,⟨(R u93 Z1486 93),(R Z6100 u64 64),(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u40 Z2446 40),(R (R Z7081 u64 64) u80 80),(R u40 Z2446 40),(R u40 Z2446 40)⟩,Z3566⟩,⟨⟨Z797,Z5216,Z797,Z797⟩,⟨(R Z1735 u36 36),Z6362,(R Z1735 u36 36),(R Z1735 u36 36)⟩,⟨(R u113 Z2615 113),Z7318,(R u113 Z2615 113),(R u113 Z2615 113)⟩,Z3860⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4472,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1161,(R Z5564 u103 103),Z1161,Z1161⟩,⟨(R u109 Z2116 109),Z6656,(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨(R u113 Z2921 113),Z7535,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z331,Z4826,Z331,Z331⟩,⟨Z1356,Z5962,Z1356,Z1356⟩,⟨(R u45 Z2298 45),Z6879,(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨Z3206,Z7728,Z3206,Z3206⟩⟩,⟨⟨(R u76 Z541 76),(R (R Z5116 u14 14) u78 78),(R u76 Z541 76),(R u76 Z541 76)⟩,⟨(R u29 Z1502 29),Z6160,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u113 Z2506 113),Z7122,(R u113 Z2506 113),(R u113 Z2506 113)⟩,Z3633⟩,⟨⟨Z934,Z5251,Z934,Z934⟩,⟨(R Z1817 u103 103),Z6408,(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨Z2731,(R (R Z7410 u64 64) u80 80),Z2731,Z2731⟩,Z3884⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z4642 u103 103),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u24 Z1203 24),(R Z5626 u103 103),(R u24 Z1203 24),(R u24 Z1203 24)⟩,⟨Z2171,Z6696,Z2171,Z2171⟩,⟨Z2990,Z7562,Z2990,Z2990⟩⟩,⟨⟨(R u40 Z360 40),Z4870,(R u40 Z360 40),(R u40 Z360 40)⟩,⟨Z1394,Z6010,Z1394,Z1394⟩,⟨(R u109 Z2324 109),Z6982,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨(R Z3314 u127 127),Z7792,(R Z3314 u127 127),(R Z3314 u127 127)⟩⟩,⟨⟨(R u76 Z594 76),(R (R Z5139 u14 14) u78 78),(R u76 Z594 76),(R u76 Z594 76)⟩,⟨(R u29 Z1564 29),Z6242,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨Z2522,(R Z7188 u80 80),Z2522,Z2522⟩,Z3691⟩,⟨⟨(R u24 (R u20 Z994 20) 24),Z5420,(R u24 (R u20 Z994 20) 24),(R u24 (R u20 Z994 20) 24)⟩,⟨(R (R u100 Z1870 100) u104 104),(R Z6448 u64 64),(R (R u100 Z1870 100) u104 104),(R (R u100 Z1870 100) u104 104)⟩,⟨Z2774,(R Z7449 u80 80),Z2774,Z2774⟩,(R (R Z4136 u14 14) u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R (R Z4184 u14 14) u78 78),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u93 Z1077 93),(R Z5482 u103 103),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨(R Z1974 u104 104),Z6546,(R Z1974 u104 104),(R Z1974 u104 104)⟩,⟨Z2820,(R (R Z7485 u64 64) u80 80),Z2820,Z2820⟩⟩,⟨⟨Z247,(R (R Z4766 u14 14) u78 78),Z247,Z247⟩,⟨(R u29 Z1255 29),(R Z5726 u103 103),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z2223,(R Z6780 u80 80),Z2223,Z2223⟩,⟨(R Z3049 u124 124),(R Z7622 u64 64),(R Z3049 u124 124),(R Z3049 u124 124)⟩⟩,⟨⟨(R u1 Z408 1),(R (R (R Z5065 u14 14) u78 78) u103 103),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1440,Z6064,Z1440,Z1440⟩,⟨(R u63 (R u45 Z2385 45) 63),(R Z7036 u64 64),(R u63 (R u45 Z2385 45) 63),(R u63 (R u45 Z2385 45) 63)⟩,⟨Z3460,(R Z7851 u64 64),Z3460,Z3460⟩⟩,⟨⟨Z729,(R (R Z5174 u14 14) u78 78),Z729,Z729⟩,⟨(R (R Z1657 u80 80) u88 88),(R Z6326 u80 80),(R (R Z1657 u80 80) u88 88),(R (R Z1657 u80 80) u88 88)⟩,⟨(R u49 Z2578 49),(R Z7300 u80 80),(R u49 Z2578 49),(R u49 Z2578 49)⟩,Z3765⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4374,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1140,(R Z5534 u103 103),Z1140,Z1140⟩,⟨(R u40 Z2045 40),Z6590,(R u40 Z2045 40),(R u40 Z2045 40)⟩,⟨(R u40 (R u24 Z2856 24) 40),Z7517,(R u40 (R u24 Z2856 24) 40),(R u40 (R u24 Z2856 24) 40)⟩⟩,⟨⟨(R Z299 u78 78),Z4807,(R Z299 u78 78),(R Z299 u78 78)⟩,⟨Z1341,(R Z5823 u103 103),Z1341,Z1341⟩,⟨(R (R Z2264 u12 12) u36 36),Z6811,(R (R Z2264 u12 12) u36 36),(R (R Z2264 u12 12) u36 36)⟩,⟨(R (R u60 Z3078 60) u64 64),Z7712,(R (R u60 Z3078 60) u64 64),(R (R u60 Z3078 60) u64 64)⟩⟩,⟨⟨(R u76 Z499 76),(R (R Z5100 u14 14) u78 78),(R u76 Z499 76),(R u76 Z499 76)⟩,⟨(R u93 Z1490 93),Z6118,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨Z2467,Z7086,Z2467,Z2467⟩,Z3579⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z5224,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u100 Z1752 100),Z6378,(R u100 Z1752 100),(R u100 Z1752 100)⟩,⟨(R u60 (R u20 Z2646 20) 60),Z7386,(R u60 (R u20 Z2646 20) 60),(R u60 (R u20 Z2646 20) 60)⟩,Z3868⟩⟩,⟨⟨⟨(R u1 Z101 1),Z4528,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z1187,Z5577,Z1187,Z1187⟩,⟨Z2136,Z6666,Z2136,Z2136⟩,⟨(R u113 Z2939 113),Z7547,(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨Z343,Z4836,Z343,Z343⟩,⟨Z1360,Z5978,Z1360,Z1360⟩,⟨(R (R u45 Z2312 45) u61 61),Z6930,(R (R u45 Z2312 45) u61 61),(R (R u45 Z2312 45) u61 61)⟩,⟨(R (R u63 (R Z3232 u61 61) 63) u64 64),Z7748,(R (R u63 (R Z3232 u61 61) 63) u64 64),(R (R u63 (R Z3232 u61 61) 63) u64 64)⟩⟩,⟨⟨(R u76 Z545 76),(R (R Z5121 u14 14) u78 78),(R u76 Z545 76),(R u76 Z545 76)⟩,⟨(R u29 Z1509 29),Z6182,(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u113 Z2510 113),Z7130,(R u113 Z2510 113),(R u113 Z2510 113)⟩,Z3641⟩,⟨⟨Z979,(R Z5260 u103 103),Z979,Z979⟩,⟨(R u100 Z1852 100),Z6416,(R u100 Z1852 100),(R u100 Z1852 100)⟩,⟨Z2749,(R Z7419 u80 80),Z2749,Z2749⟩,(R (R Z3980 u14 14) u78 78)⟩⟩,⟨⟨⟨(R (R Z163 u12 12) u36 36),Z4668,(R (R Z163 u12 12) u36 36),(R (R Z163 u12 12) u36 36)⟩,⟨(R u24 (R u20 Z1207 20) 24),Z5643,(R u24 (R u20 Z1207 20) 24),(R u24 (R u20 Z1207 20) 24)⟩,⟨Z2182,Z6713,Z2182,Z2182⟩,⟨(R Z2995 u124 124),Z7578,(R Z2995 u124 124),(R Z2995 u124 124)⟩⟩,⟨⟨(R u24 Z365 24),(R Z4876 u103 103),(R u24 Z365 24),(R u24 Z365 24)⟩,⟨Z1407,Z6020,Z1407,Z1407⟩,⟨Z2329,Z6988,Z2329,Z2329⟩,⟨Z3333,Z7823,Z3333,Z3333⟩⟩,⟨⟨(R u76 Z601 76),(R (R Z5143 u14 14) u78 78),(R u76 Z601 76),(R u76 Z601 76)⟩,⟨(R u63 (R u29 Z1568 29) 63),Z6258,(R u63 (R u29 Z1568 29) 63),(R u63 (R u29 Z1568 29) 63)⟩,⟨(R u49 Z2528 49),(R Z7200 u80 80),(R u49 Z2528 49),(R u49 Z2528 49)⟩,Z3710⟩,⟨⟨(R u20 Z998 20),Z5425,(R u20 Z998 20),(R u20 Z998 20)⟩,⟨(R u109 Z1905 109),Z6500,(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨Z2778,(R Z7456 u80 80),Z2778,Z2778⟩,(R (R Z4144 u14 14) u78 78)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R (R (R Z4158 u14 14) u78 78) u103 103),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u20 Z1003 20),Z5441,(R u20 Z1003 20),(R u20 Z1003 20)⟩,⟨(R u40 Z1925 40),Z6516,(R u40 Z1925 40),(R u40 Z1925 40)⟩,⟨Z2783,(R Z7469 u80 80),Z2783,Z2783⟩⟩,⟨⟨(R u100 Z180 100),(R (R Z4753 u14 14) u78 78),(R u100 Z180 100),(R u100 Z180 100)⟩,⟨(R u24 (R u20 Z1212 20) 24),Z5659,(R u24 (R u20 Z1212 20) 24),(R u24 (R u20 Z1212 20) 24)⟩,⟨Z2187,Z6729,Z2187,Z2187⟩,⟨(R u63 (R u60 Z3005 60) 63),Z7588,(R u63 (R u60 Z3005 60) 63),(R u63 (R u60 Z3005 60) 63)⟩⟩,⟨⟨(R u24 Z370 24),Z4887,(R u24 Z370 24),(R u24 Z370 24)⟩,⟨Z1412,Z6030,Z1412,Z1412⟩,⟨(R u45 Z2335 45),Z7017,(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨Z3353,(R Z7831 u64 64),Z3353,Z3353⟩⟩,⟨⟨(R (R u76 Z612 76) u80 80),(R (R Z5159 u14 14) u78 78),(R (R u76 Z612 76) u80 80),(R (R u76 Z612 76) u80 80)⟩,⟨(R u93 Z1590 93),Z6278,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u113 Z2551 113),Z7212,(R u113 Z2551 113),(R u113 Z2551 113)⟩,Z3729⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4236,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1095,Z5492,Z1095,Z1095⟩,⟨(R u40 Z1984 40),Z6556,(R u40 Z1984 40),(R u40 Z1984 40)⟩,⟨(R (R Z2838 u103 103) u127 127),Z7492,(R (R Z2838 u103 103) u127 127),(R (R Z2838 u103 103) u127 127)⟩⟩,⟨⟨Z276,Z4773,Z276,Z276⟩,⟨(R u93 Z1293 93),Z5739,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z2236,(R Z6791 u80 80),Z2236,Z2236⟩,⟨(R u60 Z3060 60),(R Z7632 u64 64),(R u60 Z3060 60),(R u60 Z3060 60)⟩⟩,⟨⟨(R u65 Z447 65),(R (R Z5071 u14 14) u78 78),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u29 Z1468 29),Z6080,(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u45 Z2397 45),(R Z7069 u80 80),(R u45 Z2397 45),(R u45 Z2397 45)⟩,Z3470⟩,⟨⟨(R Z772 u80 80),(R (R Z5183 u14 14) u78 78),(R Z772 u80 80),(R Z772 u80 80)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z6342 u80 80),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2602 113),Z7310,(R u113 Z2602 113),(R u113 Z2602 113)⟩,Z3818⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4442,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R Z1145 u88 88),(R Z5551 u103 103),(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨(R u40 (R Z2053 u36 36) 40),Z6634,(R u40 (R Z2053 u36 36) 40),(R u40 (R Z2053 u36 36) 40)⟩,⟨Z2877,Z7522,Z2877,Z2877⟩⟩,⟨⟨Z310,Z4814,Z310,Z310⟩,⟨Z1348,Z5845,Z1348,Z1348⟩,⟨(R u76 Z2275 76),(R Z6817 u64 64),(R u76 Z2275 76),(R u76 Z2275 76)⟩,⟨(R (R Z3179 u61 61) u64 64),Z7719,(R (R Z3179 u61 61) u64 64),(R (R Z3179 u61 61) u64 64)⟩⟩,⟨⟨Z530,(R (R (R Z5107 u14 14) u78 78) u103 103),Z530,Z530⟩,⟨(R u93 Z1495 93),Z6132,(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R (R Z2485 u80 80) u104 104),Z7092,(R (R Z2485 u80 80) u104 104),(R (R Z2485 u80 80) u104 104)⟩,Z3613⟩,⟨⟨(R u20 Z894 20),Z5233,(R u20 Z894 20),(R u20 Z894 20)⟩,⟨Z1783,Z6388,Z1783,Z1783⟩,⟨(R u49 Z2682 49),(R Z7402 u80 80),(R u49 Z2682 49),(R u49 Z2682 49)⟩,Z3877⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4600,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R Z1195 u88 88),(R Z5600 u103 103),(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨Z2155,Z6678,Z2155,Z2155⟩,⟨(R u60 Z2959 60),Z7552,(R u60 Z2959 60),(R u60 Z2959 60)⟩⟩,⟨⟨(R Z351 u103 103),(R Z4851 u103 103),(R Z351 u103 103),(R Z351 u103 103)⟩,⟨Z1383,Z5992,Z1383,Z1383⟩,⟨(R u109 Z2317 109),(R Z6944 u80 80),(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z3304,Z7757,Z3304,Z3304⟩⟩,⟨⟨Z551,(R (R Z5129 u14 14) u78 78),Z551,Z551⟩,⟨(R u93 Z1533 93),Z6210,(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u113 Z2515 113),Z7160,(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3649⟩,⟨⟨(R Z985 u84 84),(R Z5287 u103 103),(R Z985 u84 84),(R Z985 u84 84)⟩,⟨(R u100 Z1860 100),Z6430,(R u100 Z1860 100),(R u100 Z1860 100)⟩,⟨Z2763,(R Z7437 u80 80),Z2763,Z2763⟩,Z4024⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R Z4166 u14 14) u78 78),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u24 (R u20 Z1007 20) 24),Z5458,(R u24 (R u20 Z1007 20) 24),(R u24 (R u20 Z1007 20) 24)⟩,⟨Z1943,Z6528,Z1943,Z1943⟩,⟨Z2787,(R Z7474 u80 80),Z2787,Z2787⟩⟩,⟨⟨(R u65 Z221 65),(R (R Z4757 u14 14) u78 78),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u24 Z1216 24),(R Z5683 u103 103),(R u24 Z1216 24),(R u24 Z1216 24)⟩,⟨Z2198,Z6737,Z2198,Z2198⟩,⟨(R u63 Z3016 63),Z7603,(R u63 Z3016 63),(R u63 Z3016 63)⟩⟩,⟨⟨Z380,Z4899,Z380,Z380⟩,⟨(R u60 Z1417 60),(R Z6042 u80 80),(R u60 Z1417 60),(R u60 Z1417 60)⟩,⟨(R u109 Z2358 109),Z7022,(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨Z3382,Z7838,Z3382,Z3382⟩⟩,⟨⟨(R (R u76 Z616 76) u80 80),(R (R (R Z5165 u14 14) u78 78) u103 103),(R (R u76 Z616 76) u80 80),(R (R u76 Z616 76) u80 80)⟩,⟨(R u24 Z1623 24),(R Z6296 u80 80),(R u24 Z1623 24),(R u24 Z1623 24)⟩,⟨(R u113 Z2555 113),Z7243,(R u113 Z2555 113),(R u113 Z2555 113)⟩,Z3756⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4334,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u24 Z1108 24),Z5501,(R u24 Z1108 24),(R u24 Z1108 24)⟩,⟨(R u40 Z2032 40),(R Z6568 u64 64),(R u40 Z2032 40),(R u40 Z2032 40)⟩,⟨(R u40 Z2843 40),Z7498,(R u40 Z2843 40),(R u40 Z2843 40)⟩⟩,⟨⟨Z286,Z4780,Z286,Z286⟩,⟨Z1322,Z5798,Z1322,Z1322⟩,⟨Z2240,Z6799,Z2240,Z2240⟩,⟨(R u60 Z3067 60),Z7692,(R u60 Z3067 60),(R u60 Z3067 60)⟩⟩,⟨⟨Z469,(R (R Z5091 u14 14) u78 78),Z469,Z469⟩,⟨(R (R u29 Z1483 29) u61 61),Z6092,(R (R u29 Z1483 29) u61 61),(R (R u29 Z1483 29) u61 61)⟩,⟨(R u109 Z2421 109),(R Z7078 u80 80),(R u109 Z2421 109),(R u109 Z2421 109)⟩,Z3540⟩,⟨⟨Z785,Z5210,Z785,Z785⟩,⟨Z1712,Z6350,Z1712,Z1712⟩,⟨(R u113 Z2612 113),Z7315,(R u113 Z2612 113),(R u113 Z2612 113)⟩,Z3830⟩⟩,⟨⟨⟨Z87,Z4454,Z87,Z87⟩,⟨(R u24 Z1154 24),(R Z5560 u103 103),(R u24 Z1154 24),(R u24 Z1154 24)⟩,⟨Z2083,Z6645,Z2083,Z2083⟩,⟨(R (R Z2891 u88 88) u104 104),Z7532,(R (R Z2891 u88 88) u104 104),(R (R Z2891 u88 88) u104 104)⟩⟩,⟨⟨Z325,Z4819,Z325,Z325⟩,⟨Z1353,Z5956,Z1353,Z1353⟩,⟨(R u100 (R u76 Z2283 76) 100),Z6869,(R u100 (R u76 Z2283 76) 100),(R u100 (R u76 Z2283 76) 100)⟩,⟨Z3195,Z7724,Z3195,Z3195⟩⟩,⟨⟨(R Z536 u12 12),(R (R Z5111 u14 14) u78 78),(R Z536 u12 12),(R Z536 u12 12)⟩,⟨(R u93 Z1499 93),Z6150,(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u49 Z2491 49),(R Z7106 u64 64),(R u49 Z2491 49),(R u49 Z2491 49)⟩,Z3619⟩,⟨⟨(R Z931 u84 84),Z5242,(R Z931 u84 84),(R Z931 u84 84)⟩,⟨(R Z1789 u36 36),(R Z6398 u64 64),(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨(R u113 Z2714 113),(R Z7407 u80 80),(R u113 Z2714 113),(R u113 Z2714 113)⟩,Z3881⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z4628 u103 103),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R Z1199 u88 88),Z5618,(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨Z2159,(R Z6688 u64 64),Z2159,Z2159⟩,⟨Z2979,(R Z7556 u64 64),Z2979,Z2979⟩⟩,⟨⟨(R u24 Z356 24),Z4857,(R u24 Z356 24),(R u24 Z356 24)⟩,⟨Z1389,Z6004,Z1389,Z1389⟩,⟨(R u109 Z2321 109),Z6965,(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨(R (R Z3311 u124 124) u127 127),Z7779,(R (R Z3311 u124 124) u127 127),(R (R Z3311 u124 124) u127 127)⟩⟩,⟨⟨Z557,(R (R Z5133 u14 14) u78 78),Z557,Z557⟩,⟨(R u29 Z1554 29),Z6218,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u113 Z2519 113),(R Z7169 u64 64),(R u113 Z2519 113),(R u113 Z2519 113)⟩,Z3684⟩,⟨⟨(R u20 Z991 20),Z5296,(R u20 Z991 20),(R u20 Z991 20)⟩,⟨(R (R u100 Z1867 100) u104 104),Z6440,(R (R u100 Z1867 100) u104 104),(R (R u100 Z1867 100) u104 104)⟩,⟨Z2770,(R Z7442 u80 80),Z2770,Z2770⟩,(R (R Z4130 u14 14) u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R Z4174 u14 14) u78 78),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u29 Z1044 29),Z5476,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨(R Z1971 u104 104),Z6536,(R Z1971 u104 104),(R Z1971 u104 104)⟩,⟨(R u63 Z2807 63),(R Z7480 u80 80),(R u63 Z2807 63),(R u63 Z2807 63)⟩⟩,⟨⟨(R u65 Z233 65),(R (R Z4762 u14 14) u78 78),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u24 (R u20 Z1220 20) 24),(R Z5717 u103 103),(R u24 (R u20 Z1220 20) 24),(R u24 (R u20 Z1220 20) 24)⟩,⟨Z2210,Z6746,Z2210,Z2210⟩,⟨(R (R Z3046 u124 124) u127 127),Z7618,(R (R Z3046 u124 124) u127 127),(R (R Z3046 u124 124) u127 127)⟩⟩,⟨⟨(R (R (R Z403 u80 80) u88 88) u104 104),(R (R Z5061 u14 14) u78 78),(R (R (R Z403 u80 80) u88 88) u104 104),(R (R (R Z403 u80 80) u88 88) u104 104)⟩,⟨(R u60 Z1426 60),Z6058,(R u60 Z1426 60),(R u60 Z1426 60)⟩,⟨Z2382,Z7028,Z2382,Z2382⟩,⟨Z3413,Z7846,Z3413,Z3413⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),(R (R (R Z5170 u14 14) u78 78) u103 103),(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R (R Z1653 u80 80) u88 88),(R Z6310 u80 80),(R (R Z1653 u80 80) u88 88),(R (R Z1653 u80 80) u88 88)⟩,⟨Z2574,Z7285,Z2574,Z2574⟩,Z3762⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4352,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1131,Z5526,Z1131,Z1131⟩,⟨(R u40 Z2039 40),Z6582,(R u40 Z2039 40),(R u40 Z2039 40)⟩,⟨(R u40 (R u24 Z2850 24) 40),Z7513,(R u40 (R u24 Z2850 24) 40),(R u40 (R u24 Z2850 24) 40)⟩⟩,⟨⟨(R Z295 u78 78),Z4804,(R Z295 u78 78),(R Z295 u78 78)⟩,⟨Z1333,(R Z5817 u103 103),Z1333,Z1333⟩,⟨(R u60 Z2245 60),Z6804,(R u60 Z2245 60),(R u60 Z2245 60)⟩,⟨(R (R u60 Z3074 60) u64 64),Z7698,(R (R u60 Z3074 60) u64 64),(R (R u60 Z3074 60) u64 64)⟩⟩,⟨⟨(R u76 Z488 76),(R (R Z5096 u14 14) u78 78),(R u76 Z488 76),(R u76 Z488 76)⟩,⟨(R u93 Z1487 93),Z6108,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u40 Z2450 40),Z7082,(R u40 Z2450 40),(R u40 Z2450 40)⟩,Z3572⟩,⟨⟨(R (R Z798 u12 12) u14 14),Z5218,(R (R Z798 u12 12) u14 14),(R (R Z798 u12 12) u14 14)⟩,⟨(R Z1736 u36 36),Z6366,(R Z1736 u36 36),(R Z1736 u36 36)⟩,⟨(R u113 Z2616 113),Z7330,(R u113 Z2616 113),(R u113 Z2616 113)⟩,Z3861⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4492,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1167,Z5567,Z1167,Z1167⟩,⟨(R u109 Z2121 109),Z6658,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨(R u113 Z2928 113),Z7536,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨Z332,Z4827,Z332,Z332⟩,⟨Z1357,Z5966,Z1357,Z1357⟩,⟨(R u45 Z2299 45),Z6881,(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨Z3207,Z7730,Z3207,Z3207⟩⟩,⟨⟨(R u76 Z542 76),(R (R Z5118 u14 14) u78 78),(R u76 Z542 76),(R u76 Z542 76)⟩,⟨(R u29 Z1504 29),Z6164,(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u113 Z2507 113),Z7124,(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z3635⟩,⟨⟨Z936,Z5252,Z936,Z936⟩,⟨(R u100 Z1846 100),Z6410,(R u100 Z1846 100),(R u100 Z1846 100)⟩,⟨Z2734,(R Z7412 u80 80),Z2734,Z2734⟩,Z3885⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z4644 u103 103),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u24 Z1204 24),(R Z5627 u103 103),(R u24 Z1204 24),(R u24 Z1204 24)⟩,⟨Z2176,(R Z6700 u64 64),Z2176,Z2176⟩,⟨Z2991,Z7564,Z2991,Z2991⟩⟩,⟨⟨(R u24 Z361 24),Z4871,(R u24 Z361 24),(R u24 Z361 24)⟩,⟨Z1395,Z6012,Z1395,Z1395⟩,⟨(R u109 Z2325 109),Z6985,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨(R (R Z3315 u124 124) u127 127),Z7818,(R (R Z3315 u124 124) u127 127),(R (R Z3315 u124 124) u127 127)⟩⟩,⟨⟨(R u76 Z595 76),(R (R (R Z5140 u14 14) u78 78) u103 103),(R u76 Z595 76),(R u76 Z595 76)⟩,⟨(R u29 Z1565 29),Z6244,(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u49 Z2523 49),(R Z7192 u80 80),(R u49 Z2523 49),(R u49 Z2523 49)⟩,Z3696⟩,⟨⟨(R u24 (R u20 Z995 20) 24),Z5422,(R u24 (R u20 Z995 20) 24),(R u24 (R u20 Z995 20) 24)⟩,⟨Z1871,Z6494,Z1871,Z1871⟩,⟨Z2775,(R Z7450 u80 80),Z2775,Z2775⟩,(R (R Z4138 u14 14) u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4210,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u93 Z1082 93),(R Z5483 u103 103),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1975,Z6548,Z1975,Z1975⟩,⟨(R (R Z2834 u103 103) u127 127),(R Z7486 u80 80),(R (R Z2834 u103 103) u127 127),(R (R Z2834 u103 103) u127 127)⟩⟩,⟨⟨Z263,Z4769,Z263,Z263⟩,⟨(R u93 Z1281 93),(R Z5728 u103 103),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z2224,(R Z6782 u80 80),Z2224,Z2224⟩,⟨(R (R Z3050 u124 124) u127 127),Z7625,(R (R Z3050 u124 124) u127 127),(R (R Z3050 u124 124) u127 127)⟩⟩,⟨⟨(R u65 Z434 65),(R (R Z5066 u14 14) u78 78),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u76 Z1442 76),Z6066,(R u76 Z1442 76),(R u76 Z1442 76)⟩,⟨(R u45 Z2386 45),Z7039,(R u45 Z2386 45),(R u45 Z2386 45)⟩,Z3462⟩,⟨⟨Z747,(R (R Z5176 u14 14) u78 78),Z747,Z747⟩,⟨(R (R Z1658 u80 80) u88 88),(R Z6328 u80 80),(R (R Z1658 u80 80) u88 88),(R (R Z1658 u80 80) u88 88)⟩,⟨(R u49 Z2579 49),(R Z7304 u80 80),(R u49 Z2579 49),(R u49 Z2579 49)⟩,Z3767⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4388,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1141,Z5535,Z1141,Z1141⟩,⟨(R u40 Z2046 40),Z6592,(R u40 Z2046 40),(R u40 Z2046 40)⟩,⟨(R u40 (R u24 Z2859 24) 40),Z7518,(R u40 (R u24 Z2859 24) 40),(R u40 (R u24 Z2859 24) 40)⟩⟩,⟨⟨Z300,Z4808,Z300,Z300⟩,⟨Z1342,(R Z5824 u103 103),Z1342,Z1342⟩,⟨Z2269,Z6812,Z2269,Z2269⟩,⟨(R u109 (R u93 Z3141 93) 109),Z7713,(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩,⟨⟨(R u76 Z500 76),(R (R Z5102 u14 14) u78 78),(R u76 Z500 76),(R u76 Z500 76)⟩,⟨(R u93 Z1491 93),Z6120,(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨Z2473,Z7088,Z2473,Z2473⟩,Z3589⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z5226,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u100 Z1753 100),Z6380,(R u100 Z1753 100),(R u100 Z1753 100)⟩,⟨(R u100 Z2660 100),Z7390,(R u100 Z2660 100),(R u100 Z2660 100)⟩,Z3873⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4532,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z1191,Z5587,Z1191,Z1191⟩,⟨Z2145,Z6668,Z2145,Z2145⟩,⟨Z2942,Z7548,Z2942,Z2942⟩⟩,⟨⟨Z347,Z4838,Z347,Z347⟩,⟨Z1368,Z5980,Z1368,Z1368⟩,⟨(R u109 Z2313 109),(R Z6932 u80 80),(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨(R (R u63 (R Z3233 u61 61) 63) u64 64),Z7749,(R (R u63 (R Z3233 u61 61) 63) u64 64),(R (R u63 (R Z3233 u61 61) 63) u64 64)⟩⟩,⟨⟨(R u76 Z546 76),(R (R Z5122 u14 14) u78 78),(R u76 Z546 76),(R u76 Z546 76)⟩,⟨(R u93 Z1527 93),Z6184,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u113 Z2511 113),Z7152,(R u113 Z2511 113),(R u113 Z2511 113)⟩,Z3642⟩,⟨⟨Z980,Z5261,Z980,Z980⟩,⟨(R u100 Z1853 100),Z6422,(R u100 Z1853 100),(R u100 Z1853 100)⟩,⟨Z2750,(R Z7420 u80 80),Z2750,Z2750⟩,Z4004⟩⟩,⟨⟨⟨(R u76 Z172 76),Z4688,(R u76 Z172 76),(R u76 Z172 76)⟩,⟨(R u24 (R u20 Z1208 20) 24),Z5645,(R u24 (R u20 Z1208 20) 24),(R u24 (R u20 Z1208 20) 24)⟩,⟨Z2183,(R Z6716 u80 80),Z2183,Z2183⟩,⟨(R Z2996 u124 124),Z7582,(R Z2996 u124 124),(R Z2996 u124 124)⟩⟩,⟨⟨(R u40 Z366 40),(R Z4877 u103 103),(R u40 Z366 40),(R u40 Z366 40)⟩,⟨Z1408,Z6022,Z1408,Z1408⟩,⟨(R u45 Z2330 45),Z6989,(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨Z3335,Z7824,Z3335,Z3335⟩⟩,⟨⟨(R u76 Z605 76),(R (R Z5144 u14 14) u78 78),(R u76 Z605 76),(R u76 Z605 76)⟩,⟨(R u63 (R u29 Z1569 29) 63),Z6260,(R u63 (R u29 Z1569 29) 63),(R u63 (R u29 Z1569 29) 63)⟩,⟨(R u49 Z2530 49),(R (R Z7201 u64 64) u80 80),(R u49 Z2530 49),(R u49 Z2530 49)⟩,Z3716⟩,⟨⟨(R u20 Z999 20),Z5427,(R u20 Z999 20),(R u20 Z999 20)⟩,⟨(R u109 Z1906 109),Z6508,(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨Z2779,(R Z7457 u80 80),Z2779,Z2779⟩,(R (R Z4146 u14 14) u78 78)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p30820 ok30820)
