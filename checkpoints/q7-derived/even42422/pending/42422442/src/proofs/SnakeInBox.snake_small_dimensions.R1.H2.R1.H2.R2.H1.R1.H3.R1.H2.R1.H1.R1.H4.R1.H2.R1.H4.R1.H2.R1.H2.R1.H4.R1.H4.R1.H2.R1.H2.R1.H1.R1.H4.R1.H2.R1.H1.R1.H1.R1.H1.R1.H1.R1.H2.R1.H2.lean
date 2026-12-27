import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1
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
private def s28073 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 1335340) (lf 57349) (lf 57349)) (node (lf 97318524510375) (lf 123159664394326) (lf 97318524510375) (lf 97318524510375)) (node (lf 13758980235) (lf 2097307) (lf 13758980235) (lf 13758980235)) (node (lf 139654017630382) (lf 7305793448880598712356) (lf 139654017630382) (lf 139654017630382))) (node (node (lf 110511187370119) (lf 900827139937992756) (lf 110511187370119) (lf 110511187370119)) (node (lf 65424767508503) (lf 9371810776238875213870) (lf 65424767508503) (lf 65424767508503)) (node (lf 12544308438262509764628) (lf 7674737322161552801800) (lf 12544308438262509764628) (lf 12544308438262509764628)) (node (lf 208914457788476) (lf 1062958375522631750) (lf 208914457788476) (lf 208914457788476))) (node (node (lf 117110136283283) (lf 900803493189976088) (lf 117110136283283) (lf 117110136283283)) (node (lf 1564827) (lf 1130517865075179532) (lf 1564827) (lf 1564827)) (node (lf 14832804045) (lf 936830091722489876) (lf 14832804045) (lf 14832804045)) (node (lf 3178809) (lf 127557308317776) (lf 3178809) (lf 3178809))) (node (node (lf 990878240020267148) (lf 9371954881531346681884) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 1663171) (lf 1130504672680280102) (lf 1663171) (lf 1663171)) (node (lf 16443547813) (lf 1044925280483049504) (lf 16443547813) (lf 16443547813)) (lf 3187075))) (node (node (node (lf 7158066364012550996100) (lf 13423370312) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 8781505959783715651750) (lf 1144013269854748712) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 114912724033677) (lf 9002677715489687502856) (lf 114912724033677) (lf 114912724033677)) (node (lf 7852433461) (lf 828759099599945766) (lf 7852433461) (lf 7852433461))) (node (node (lf 10537246859) (lf 954868679756505152) (lf 10537246859) (lf 10537246859)) (node (lf 100617327796375) (lf 7896125296833490157620) (lf 100617327796375) (lf 100617327796375)) (node (lf 135804116164807) (lf 1153052355618258952) (lf 135804116164807) (lf 135804116164807)) (node (lf 17249067233) (lf 1099008063262589036) (lf 17249067233) (lf 17249067233))) (node (node (lf 7822230220957885309060) (lf 9371756720948718764056) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 499765) (lf 16845488142) (lf 499765) (lf 499765)) (node (lf 1585320401457348688) (lf 1062946279015677972) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 3293509) (lf 17181818990) (lf 3293509) (lf 3293509))) (node (node (lf 88255274414891845003001860) (lf 13422362668) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 8412670172896167502018) (lf 138004279984232) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 16040911047) (lf 130853695766560) (lf 16040911047) (lf 16040911047)) (lf 117660831105059))) (node (node (node (lf 13221666949) (lf 10939105320) (lf 13221666949) (lf 13221666949)) (node (lf 1482805) (lf 1008918473160097832) (lf 1482805) (lf 1482805)) (node (lf 1712209) (lf 6125057697579801018376) (lf 1712209) (lf 1712209)) (node (lf 17114783975) (lf 7674737338654227218470) (lf 17114783975) (lf 17114783975))) (node (node (lf 14026924169) (lf 1008918473160097859) (lf 14026924169) (lf 14026924169)) (node (lf 31339772715033) (lf 8265042170506912530496) (lf 31339772715033) (lf 31339772715033)) (node (lf 778315) (lf 6789077437138304417806) (lf 778315) (lf 778315)) (node (lf 3293449) (lf 8560226100085774745656) (lf 3293449) (lf 3293449))) (node (node (lf 1253401) (lf 105563585773596) (lf 1253401) (lf 1253401)) (node (lf 12953575599) (lf 10403102742) (lf 12953575599) (lf 12953575599)) (node (lf 1925349) (lf 936831191234117654) (lf 1925349) (lf 1925349)) (lf 3424599)) (node (node (lf 819750800901554310) (lf 105565196386356) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 8486466154191170060422) (lf 16845930564) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 15906726091) (lf 1071971067906097184) (lf 15906726091) (lf 15906726091)) (lf 954852741401444376))) (node (node (node (lf 10134610055) (lf 123158389325864) (lf 10134610055) (lf 10134610055)) (node (lf 103916265447573) (lf 900825483422728236) (lf 103916265447573) (lf 103916265447573)) (node (lf 5839167571) (lf 891809492369981448) (lf 5839167571) (lf 5839167571)) (node (lf 17248985321) (lf 1153051258119880742) (lf 17248985321) (lf 17248985321))) (node (node (lf 14161191059) (lf 7379400274593406222360) (lf 14161191059) (lf 14161191059)) (node (lf 12953526425) (lf 137997836353544) (lf 12953526425) (lf 12953526425)) (node (lf 1663131) (lf 7305739393590442262542) (lf 1663131) (lf 1663131)) (node (lf 3326247) (lf 8560226106682844512324) (lf 3326247) (lf 3326247))) (node (node (lf 828746454143238280) (lf 7084360458003596869660) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 141300197728441) (lf 138004682096672) (lf 141300197728441) (lf 141300197728441)) (node (lf 7047258181) (lf 8781478923887937257494) (lf 7047258181) (lf 7047258181)) (lf 3195235)) (node (node (lf 1400875) (lf 116561118134336) (lf 1400875) (lf 1400875)) (node (lf 110514274869385) (lf 13959299099) (lf 110514274869385) (lf 110514274869385)) (node (lf 130307833233612) (lf 8707610890496253411364) (lf 130307833233612) (lf 130307833233612)) (lf 878307490923020316)))) (node (node (node (node (lf 1204357) (lf 11677491246) (lf 1204357) (lf 1204357)) (node (lf 97318524477583) (lf 105557411594280) (lf 97318524477583) (lf 97318524477583)) (node (lf 59928820162629) (lf 1130537662458789992) (lf 59928820162629) (lf 59928820162629)) (node (lf 7315726417) (lf 114360215797796) (lf 7315726417) (lf 7315726417))) (node (node (lf 13490135177) (lf 1008905279020490804) (lf 13490135177) (lf 13490135177)) (node (lf 93696104730989123407855654) (lf 9371900848231422787630) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 1098999269653364932) (lf 1153035862943596552) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 1720444884563640382) (lf 1044949474571255888) (lf 1720444884563640382) (lf 1720444884563640382))) (node (node (lf 99516071190661) (lf 783709901133545496) (lf 99516071190661) (lf 99516071190661)) (node (lf 2056371) (lf 1130534357749841932) (lf 2056371) (lf 2056371)) (node (lf 1826911) (lf 1071938082556870676) (lf 1826911) (lf 1826911)) (node (lf 3391803) (lf 17181573200) (lf 3391803) (lf 3391803))) (node (node (lf 53328528777241) (lf 12214255656) (lf 53328528777241) (lf 53328528777241)) (node (lf 55531042086981) (lf 11141341222) (lf 55531042086981) (lf 55531042086981)) (node (lf 7986815079) (lf 96768163627040) (lf 7986815079) (lf 7986815079)) (lf 3416479))) (node (node (node (lf 4630618117) (lf 14228414548) (lf 4630618117) (lf 4630618117)) (node (lf 8781505959233624260750) (lf 900825483422728232) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 8117504253868195217548) (lf 8707538817509052563464) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 16443547861) (lf 1044931881714122790) (lf 16443547861) (lf 16443547861))) (node (node (lf 13758472325) (lf 1144019869408149568) (lf 13758472325) (lf 13758472325)) (node (lf 7010591510958326464662) (lf 9371954894725486215220) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 135804116066455) (lf 882782497342226444) (lf 135804116066455) (lf 135804116066455)) (node (lf 141304291655872) (lf 7305793459875714990136) (lf 141304291655872) (lf 141304291655872))) (node (node (lf 118207768879251) (lf 7822320290746845429784) (lf 118207768879251) (lf 118207768879251)) (node (lf 12953559221) (lf 140747891392526) (lf 12953559221) (lf 12953559221)) (node (lf 1585320401457250336) (lf 108861583835156) (lf 1585320401457250336) (lf 1585320401457250336)) (node (lf 3440973) (lf 1153052362060709992) (lf 3440973) (lf 3440973))) (node (node (lf 125356406513826) (lf 15033172012) (lf 125356406513826) (lf 125356406513826)) (node (lf 8412670172895966150788) (lf 17181311131) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 15503777959) (lf 12348489760) (lf 15503777959) (lf 15503777959)) (lf 10201096216))) (node (node (node (lf 1543577607) (lf 98966985670696) (lf 1543577607) (lf 1543577607)) (node (lf 31339638464533) (lf 1144037459110920232) (lf 31339638464533) (lf 31339638464533)) (node (lf 663625) (lf 8560027915313891016712) (lf 663625) (lf 663625)) (node (lf 16577781943) (lf 8560226090190170095654) (lf 16577781943) (lf 16577781943))) (node (node (lf 14027202701) (lf 1144026468625399884) (lf 14027202701) (lf 14027202701)) (node (lf 35737953443865) (lf 7896161332227578953792) (lf 35737953443865) (lf 35737953443865)) (node (lf 1810643) (lf 792723703900438542) (lf 1810643) (lf 1810643)) (node (lf 3391773) (lf 130854232637496) (lf 3391773) (lf 3391773))) (node (node (lf 18143619768329) (lf 117658213859356) (lf 18143619768329) (lf 18143619768329)) (node (lf 17114325167) (lf 140747891458070) (lf 17114325167) (lf 17114325167)) (node (lf 1925351) (lf 140747554947094) (lf 1925351) (lf 1925351)) (lf 3391835)) (node (node (lf 8486322024707295297670) (lf 117659824472116) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 57729259987013) (lf 1130517868967493702) (lf 57729259987013) (lf 57729259987013)) (node (lf 9224444023324234301610) (lf 16375513120) (lf 9224444023324234301610) (lf 9224444023324234301610)) (lf 1143997876692082712))) (node (node (node (lf 13355901063) (lf 105564055535660) (lf 13355901063) (lf 13355901063)) (node (lf 103915996881045) (lf 963880277192015916) (lf 103915996881045) (lf 103915996881045)) (node (lf 16309215443) (lf 1098975075229401096) (lf 16309215443) (lf 16309215443)) (node (lf 140753999134952) (lf 12349472824) (lf 140753999134952) (lf 140753999134952))) (node (node (lf 1220629) (lf 10200907800) (lf 1220629) (lf 1220629)) (node (lf 516147) (lf 1130512367248523272) (lf 516147) (lf 516147)) (node (lf 6510321741) (lf 114358739402766) (lf 6510321741) (lf 6510321741)) (node (lf 3440941) (lf 17181474884) (lf 3440941) (lf 3440941))) (node (node (lf 101165338624136) (lf 7379517370382741323804) (lf 101165338624136) (lf 101165338624136)) (node (lf 9445602264933595545776) (lf 828752501791981604) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 7315693605) (lf 114359276273686) (lf 7315693605) (lf 7315693605)) (lf 3211625)) (node (node (lf 15771984011) (lf 112163608428616) (lf 15771984011) (lf 15771984011)) (node (lf 128107132035269) (lf 1130534362313244752) (lf 128107132035269) (lf 128107132035269)) (node (lf 8523735143) (lf 11812503588) (lf 8523735143) (lf 8523735143)) (lf 918841536836894748)))) (node (node (node (node (lf 1204359) (lf 12215148598) (lf 1204359) (lf 1204359)) (node (lf 131403519221903) (lf 954858784151683112) (lf 131403519221903) (lf 131403519221903)) (node (lf 100344827939109294114947140) (lf 1108016360619688046) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 202317522337872) (lf 134151425392676) (lf 202317522337872) (lf 202317522337872))) (node (node (lf 13624254603) (lf 963877534855512118) (lf 13624254603) (lf 13624254603)) (node (lf 101717107957927) (lf 7379517383576880857140) (lf 101717107957927) (lf 101717107957927)) (node (lf 9003002017000365523092) (lf 134149546344456) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 141304358953199) (lf 15839133804) (lf 141304358953199) (lf 141304358953199))) (node (node (lf 117108525670533) (lf 963853888912719896) (lf 117108525670533) (lf 117108525670533)) (node (lf 9224227824150015983770) (lf 747682759824424974) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 778327) (lf 7305649324896429572116) (lf 778327) (lf 778327)) (node (lf 3375425) (lf 129757942218856) (lf 3375425) (lf 3375425))) (node (node (lf 319523) (lf 14227767336) (lf 319523) (lf 319523)) (node (lf 97926681115943859833552900) (lf 1130533259983028262) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 7986798663) (lf 1044926379994693664) (lf 7986798663) (lf 7986798663)) (lf 3539325))) (node (node (node (lf 9463472261) (lf 14362001475) (lf 9463472261) (lf 9463472261)) (node (lf 3691421747) (lf 1008911876090232872) (lf 3691421747) (lf 3691421747)) (node (lf 8707854109071898083468) (lf 828737101985218568) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 2023543) (lf 1107982276497424422) (lf 2023543) (lf 2023543))) (node (node (lf 1171471) (lf 954873077803057219) (lf 1171471) (lf 1171471)) (node (lf 9076653869361651826838) (lf 8265006136212335362102) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1108003719927611542) (lf 11812306956) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 3318163) (lf 1153029269094957112) (lf 3318163) (lf 3318163))) (node (node (lf 118209782145171) (lf 7896125281440327368728) (lf 118209782145171) (lf 118209782145171)) (node (lf 1564735) (lf 10403086356) (lf 1564735) (lf 1564735)) (node (lf 1153045214564942032) (lf 130851816718356) (lf 1153045214564942032) (lf 1153045214564942032)) (lf 3408207)) (node (node (lf 1368103) (lf 105564793733166) (lf 1368103) (lf 1368103)) (node (lf 6912925767) (lf 12349300792) (lf 6912925767) (lf 6912925767)) (node (lf 13282128667113555558440) (lf 13153894432) (lf 13282128667113555558440) (lf 13282128667113555558440)) (lf 810737553325326360))) (node (node (node (lf 2617368583) (lf 105564055535656) (lf 2617368583) (lf 2617368583)) (node (lf 64324987297813) (lf 1144009971319816236) (lf 64324987297813) (lf 64324987297813)) (node (lf 6510223437) (lf 6789149491433807593480) (lf 6510223437) (lf 6510223437)) (node (lf 140204310192311) (lf 130853024677926) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 936845489046913160) (lf 1008922877850550356) (lf 936845489046913160) (lf 936845489046913160)) (node (lf 101717107974297) (lf 9371909869724328706120) (lf 101717107974297) (lf 101717107974297)) (node (lf 1827027) (lf 8781388847497343172622) (lf 1827027) (lf 1827027)) (node (lf 3522845) (lf 8707908139066776682552) (lf 3522845) (lf 3522845))) (node (node (lf 31338296188949) (lf 900805692213231644) (lf 31338296188949) (lf 31338296188949)) (node (lf 11806208975238779568160) (lf 101165472088096) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 1990891) (lf 8707610882799672016918) (lf 1990891) (lf 1990891)) (lf 3318163)) (node (node (lf 31338833174537) (lf 109963377180726) (lf 31338833174537) (lf 31338833174537)) (node (lf 57729259986953) (lf 1044943975603830854) (lf 57729259986953) (lf 57729259986953)) (node (lf 893005) (lf 1071986461069115424) (lf 893005) (lf 893005)) (lf 89620666974236))) (node (node (node (lf 9740061028098481635332) (lf 116559171977260) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 9002857885867424759972) (lf 1144026463994478636) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 64327135158341) (lf 7305739390291907379208) (lf 64327135158341) (lf 64327135158341)) (node (lf 140753999036600) (lf 1107986675215024184) (lf 140753999036600) (lf 140753999036600))) (node (node (lf 46732801155093) (lf 105563317338136) (lf 46732801155093) (lf 46732801155093)) (node (lf 11584834534455200006170) (lf 1044920334828765192) (lf 11584834534455200006170) (lf 11584834534455200006170)) (node (lf 761941) (lf 792716007721582612) (lf 761941) (lf 761941)) (node (lf 3408175) (lf 8707800060372300988486) (lf 3408175) (lf 3408175))) (node (node (lf 1269899) (lf 7896071240443822080028) (lf 1269899) (lf 1269899)) (node (lf 1153027620096901296) (lf 11007123492) (lf 1153027620096901296) (lf 1153027620096901296)) (node (lf 15906709733) (lf 17181098006) (lf 15906709733) (lf 15906709733)) (lf 3408241)) (node (node (lf 11068532865973856059428) (lf 139651399532616) (lf 11068532865973856059428) (lf 11068532865973856059428)) (node (lf 1044949476249747652) (lf 16846225512) (lf 1044949476249747652) (lf 1044949476249747652)) (node (lf 909359) (lf 1098975077108449316) (lf 909359) (lf 909359)) (lf 963877533110681628)))) (node (node (node (node (lf 1335435) (lf 12885450816) (lf 1335435) (lf 1335435)) (node (lf 131404458746023) (lf 864790088797028392) (lf 131404458746023) (lf 131404458746023)) (node (lf 100344827939107644646129676) (lf 666607513789169672) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 9224480056519836713138) (lf 8781713118765142343716) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 42333143932939) (lf 918839888039215168) (lf 42333143932939) (lf 42333143932939)) (node (lf 135802505339063) (lf 8265006135112823734324) (lf 135802505339063) (lf 135802505339063)) (node (lf 65426780905495) (lf 1153049057083326472) (lf 65426780905495) (lf 65426780905495)) (node (lf 9445881521099734106302) (lf 1062977067220303976) (lf 9445881521099734106302) (lf 9445881521099734106302))) (node (node (lf 7822122132367603810436) (lf 7084360455804573614104) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 4362575901) (lf 1130511268139532302) (lf 4362575901) (lf 4362575901)) (node (lf 17114603743) (lf 9002758786880050085908) (lf 17114603743) (lf 17114603743)) (node (lf 3522881) (lf 130857722298476) (lf 3522881) (lf 3522881))) (node (node (lf 1466531) (lf 11677319212) (lf 1466531) (lf 1466531)) (node (lf 125908377215173) (lf 138001864065092) (lf 125908377215173) (lf 125908377215173)) (node (lf 16577798375) (lf 114361021104160) (lf 16577798375) (lf 16577798375)) (lf 3441023))) (node (node (node (lf 10000375941) (lf 15033983072) (lf 10000375941) (lf 10000375941)) (node (lf 12282388627) (lf 963880277192015912) (lf 12282388627) (lf 12282388627)) (node (lf 7449747471) (lf 1044909887320227848) (lf 7449747471) (lf 7449747471)) (node (lf 13798732086116386390102) (lf 8560118003799113007142) (lf 13798732086116386390102) (lf 13798732086116386390102))) (node (node (lf 9597722761) (lf 954875276826345539) (lf 9597722761) (lf 9597722761)) (node (lf 31339772813353) (lf 9371846809433940754486) (lf 31339772813353) (lf 31339772813353)) (node (lf 761939) (lf 108861046964236) (lf 761939) (lf 761939)) (node (lf 3514795) (lf 9002902921859335503928) (lf 3514795) (lf 3514795))) (node (node (lf 963870386017198226) (lf 10469343260) (lf 963870386017198226) (lf 963870386017198226)) (node (lf 4228309039) (lf 747682760361295894) (lf 4228309039) (lf 4228309039)) (node (lf 140752589668560) (lf 1153052356423565332) (lf 140752589668560) (lf 140752589668560)) (lf 3424597)) (node (node (lf 88859811120682653817520134) (lf 117659421818926) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 127008023044231) (lf 1130512371275055172) (lf 127008023044231) (lf 127008023044231)) (node (lf 1925227) (lf 1071965570347876384) (lf 1925227) (lf 1925227)) (lf 900803493190197272))) (node (node (node (lf 9597689991) (lf 116559171977256) (lf 9597689991) (lf 9597689991)) (node (lf 93091568025198314593222676) (lf 963869282075574316) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 15101206733) (lf 8707610875103090622472) (lf 15101206733) (lf 15101206733)) (node (lf 16577896633) (lf 8707908129171172032550) (lf 16577896633) (lf 16577896633))) (node (node (lf 1204243) (lf 1144031966183538774) (lf 1204243) (lf 1204243)) (node (lf 12416639129) (lf 9371954912317672259668) (lf 12416639129) (lf 12416639129)) (node (lf 1728715) (lf 91268994875406) (lf 1728715) (lf 1728715)) (node (lf 3309861) (lf 1153055657374416952) (lf 3309861) (lf 3309861))) (node (node (lf 84122774184073) (lf 900805692213264412) (lf 84122774184073) (lf 84122774184073)) (node (lf 1441187619047669792) (lf 2056224) (lf 1441187619047669792) (lf 1441187619047669792)) (node (lf 1990819) (lf 1107982275423682582) (lf 1990819) (lf 1990819)) (lf 3490145)) (node (node (lf 57728185999397) (lf 123157516910646) (lf 57728185999397) (lf 57728185999397)) (node (lf 57729796874249) (lf 1130534361642156102) (lf 57729796874249) (lf 57729796874249)) (node (lf 130307833233612) (lf 792724804888477732) (lf 130307833233612) (lf 130307833233612)) (lf 810737553593761820))) (node (node (node (lf 9740205152083657170950) (lf 139651063988268) (lf 9740205152083657170950) (lf 9740205152083657170950)) (node (lf 9002857885867424645268) (lf 1144037459110920236) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 12544308438262509879364) (lf 8707691939896383438856) (lf 12544308438262509879364) (lf 12544308438262509879364)) (node (lf 2056427) (lf 1062957276011003972) (lf 2056427) (lf 2056427))) (node (node (lf 99516071190675) (lf 117657945423896) (lf 99516071190675) (lf 99516071190675)) (node (lf 1548443) (lf 1130485979237498892) (lf 1548443) (lf 1548443)) (node (lf 761885) (lf 1153003977911222292) (lf 761885) (lf 761885)) (node (lf 3473717) (lf 17181491270) (lf 3473717) (lf 3473717))) (node (node (lf 85837127663781805736280076) (lf 7896125283639350624284) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 614467) (lf 1130537657895387172) (lf 614467) (lf 614467)) (node (lf 16443613413) (lf 747687700647411744) (lf 16443613413) (lf 16443613413)) (lf 3309941)) (node (node (lf 1433647) (lf 139651667968076) (lf 1433647) (lf 1433647)) (node (lf 1044949476249747592) (lf 16846274670) (lf 1044949476249747592) (lf 1044949476249747592)) (node (lf 139654017663206) (lf 101166076067876) (lf 139654017663206) (lf 139654017663206)) (lf 1144021518205829148))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 548908) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 97318524510351) (lf 139652339056726) (lf 97318524510351) (lf 97318524510351)) (node (lf 15772246155) (lf 2097403) (lf 15772246155) (lf 15772246155)) (node (lf 7449976937) (lf 108862657576996) (lf 7449976937) (lf 7449976937))) (node (node (lf 10268778629) (lf 954862087988478004) (lf 10268778629) (lf 10268778629)) (node (lf 30239992635415) (lf 8265060175009817395246) (lf 30239992635415) (lf 30239992635415)) (node (lf 134704470319301) (lf 108860778528776) (lf 134704470319301) (lf 134704470319301)) (node (lf 1711431637323710524) (lf 1071965574777389126) (lf 1711431637323710524) (lf 1711431637323710524))) (node (node (lf 86321931657349) (lf 954846689523728408) (lf 86321931657349) (lf 86321931657349)) (node (lf 2056383) (lf 10403020812) (lf 2056383) (lf 2056383)) (node (lf 14832803997) (lf 9932374036) (lf 14832803997) (lf 14832803997)) (node (lf 3211577) (lf 129756331606096) (lf 3211577) (lf 3211577))) (node (node (lf 990895282651873428) (lf 360488) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 1728707) (lf 891803996086911014) (lf 1728707) (lf 1728707)) (node (lf 15369543845) (lf 1062939679260966944) (lf 15369543845) (lf 15369543845)) (lf 3219847))) (node (node (node (lf 1089541) (lf 13691543628) (lf 1089541) (lf 1089541)) (node (lf 8781442908838841073806) (lf 864791188308672552) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 130306960629957) (lf 1153002877594271752) (lf 130306960629957) (lf 130306960629957)) (node (lf 13724904574675183108148) (lf 891809494383247398) (lf 13724904574675183108148) (lf 13724904574675183108148))) (node (node (lf 13758472331) (lf 954870336271843392) (lf 13758472331) (lf 13758472331)) (node (lf 135801968418983) (lf 8265060178308352278580) (lf 135801968418983) (lf 135801968418983)) (node (lf 118211661586583) (lf 792714907673067532) (lf 118211661586583) (lf 118211661586583)) (node (lf 17249067201) (lf 140753327489132) (lf 17249067201) (lf 17249067201))) (node (node (lf 1237015) (lf 7379517368183718068248) (lf 1237015) (lf 1237015)) (node (lf 4094009373) (lf 1044920335231418382) (lf 4094009373) (lf 4094009373)) (node (lf 12986944728738600452128) (lf 7305739396888977145876) (lf 12986944728738600452128) (lf 12986944728738600452128)) (node (lf 3162439) (lf 17181868148) (lf 3162439) (lf 3162439))) (node (node (lf 88255274414894044026257412) (lf 13690830892) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 7822338331541218279556) (lf 129754184122395) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 16040911015) (lf 17181311008) (lf 16040911015) (lf 16040911015)) (lf 139651063988259))) (node (node (node (lf 13221798021) (lf 13086588968) (lf 13221798021) (lf 13221798021)) (node (lf 31339638579237) (lf 1144026463994478632) (lf 31339638579237) (lf 31339638579237)) (node (lf 6510223437) (lf 792723703497785352) (lf 6510223437) (lf 6510223437)) (node (lf 17114783959) (lf 108862791794726) (lf 17114783959) (lf 17114783959))) (node (node (lf 14027202703) (lf 1008918479804039244) (lf 14027202703) (lf 14027202703)) (node (lf 35737953542185) (lf 7822338327135587500096) (lf 35737953542185) (lf 35737953542185)) (node (lf 778267) (lf 828740400520101902) (lf 778267) (lf 778267)) (node (lf 3178765) (lf 8707800052675719594040) (lf 3178765) (lf 3178765))) (node (node (lf 18143619768341) (lf 109961632350236) (lf 18143619768341) (lf 18143619768341)) (node (lf 17114341567) (lf 16845553686) (lf 17114341567) (lf 17114341567)) (node (lf 1990885) (lf 10066591766) (lf 1990885) (lf 1990885)) (lf 3473751)) (node (node (lf 1035927981531652258) (lf 109963242962996) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 1035945575395639430) (lf 1130531062973005892) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 15906726059) (lf 15570108448) (lf 15906726059) (lf 15906726059)) (lf 1008895936929988632))) (node (node (node (lf 11208351879) (lf 139651063988264) (lf 11208351879) (lf 11208351879)) (node (lf 134702859493557) (lf 918839882200645676) (lf 134702859493557) (lf 134702859493557)) (node (lf 14430150867) (lf 11812274184) (lf 14430150867) (lf 14430150867)) (node (lf 17248985273) (lf 1153052357631524902) (lf 17248985273) (lf 17248985273))) (node (node (lf 12013723795) (lf 7526974227183351070744) (lf 12013723795) (lf 12013723795)) (node (lf 864792845495992472) (lf 738675560167014408) (lf 864792845495992472) (lf 864792845495992472)) (node (lf 9224371956932425629850) (lf 101164599672846) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 3457321) (lf 8707800059272789360708) (lf 3457321) (lf 3457321))) (node (node (lf 84122707067016) (lf 7379508363183486566428) (lf 84122707067016) (lf 84122707067016)) (node (lf 141300197728433) (lf 747687708499165220) (lf 141300197728433) (lf 141300197728433)) (node (lf 7047258149) (lf 1153022669743390742) (lf 7047258149) (lf 7047258149)) (lf 3260771)) (node (node (lf 3154485291) (lf 117660629778496) (lf 3154485291) (lf 3154485291)) (node (lf 128107132035271) (lf 16846028880) (lf 128107132035271) (lf 128107132035271)) (node (lf 15906668748) (lf 1153012775078117412) (lf 15906668748) (lf 15906668748)) (lf 900805692213452828)))) (node (node (node (node (lf 1335429) (lf 12080930868) (lf 1335429) (lf 1335429)) (node (lf 131403519221927) (lf 112155286667304) (lf 131403519221927) (lf 131403519221927)) (node (lf 44535388872717) (lf 1130538761970434152) (lf 44535388872717) (lf 44535388872717)) (node (lf 202317522370664) (lf 127554355527716) (lf 202317522370664) (lf 202317522370664))) (node (node (lf 900803497552822404) (lf 1008913530995081268) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 93696104730989123407855638) (lf 9371909855430677545006) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 990909030104334484) (lf 127552476479496) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 1720444884563509310) (lf 1062963873080770640) (lf 1720444884563509310) (lf 1720444884563509310))) (node (node (lf 117108257235077) (lf 864774695634173976) (lf 117108257235077) (lf 117108257235077)) (node (lf 1400987) (lf 698140415144149006) (lf 1400987) (lf 1400987)) (node (lf 6510338135) (lf 1098959680723746836) (lf 6510338135) (lf 6510338135)) (node (lf 3473723) (lf 8781695128555888640080) (lf 3473723) (lf 3473723))) (node (node (lf 53330676293661) (lf 12885426216) (lf 53330676293661) (lf 53330676293661)) (node (lf 46734412128261) (lf 16845684774) (lf 46734412128261) (lf 46734412128261)) (node (lf 7047274567) (lf 828753594659684384) (lf 7047274567) (lf 7047274567)) (lf 3441021))) (node (node (node (lf 2483200005) (lf 14227767363) (lf 2483200005) (lf 2483200005)) (node (lf 12953460911) (lf 918839882200645672) (lf 12953460911) (lf 12953460911)) (node (lf 8707800064226900869260) (lf 1153003977105915912) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 16443547829) (lf 1062946280223637542) (lf 16443547829) (lf 16443547829))) (node (node (lf 13758603405) (lf 1144019866924638272) (lf 13758603405) (lf 13758603405)) (node (lf 9076653869361651925158) (lf 7379562420672666271798) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1108007568553951430) (lf 6125057699778824273932) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 3162371) (lf 7674728341350577111096) (lf 3162371) (lf 3162371))) (node (node (lf 100615582834823) (lf 7896107267041817853976) (lf 100615582834823) (lf 100615582834823)) (node (lf 12953559197) (lf 1130493676355878932) (lf 12953559197) (lf 12953559197)) (node (lf 1585320401323032608) (lf 8707754996888236507156) (lf 1585320401323032608) (lf 1585320401323032608)) (node (lf 3457357) (lf 1153052362329145452) (lf 3457357) (lf 3457357))) (node (node (lf 125355399856260) (lf 17046683692) (lf 125355399856260) (lf 125355399856260)) (node (lf 1630279) (lf 891813891691561016) (lf 1630279) (lf 1630279)) (node (lf 9076870068535266164902) (lf 1044936275599491104) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 13087473688))) (node (node (node (lf 2617319431) (lf 98960543219752) (lf 2617319431) (lf 2617319431)) (node (lf 64325255864357) (lf 819750793317302316) (lf 64325255864357) (lf 64325255864357)) (node (lf 794705) (lf 8707601867903835865096) (lf 794705) (lf 794705)) (node (lf 16577650871) (lf 8707800042780114944038) (lf 16577650871) (lf 16577650871))) (node (node (lf 14027202697) (lf 963886874261880899) (lf 14027202697) (lf 14027202697)) (node (lf 11511025036863824265240) (lf 8265096213702441074752) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 1810635) (lf 7305649321597894688782) (lf 1810635) (lf 1810635)) (node (lf 3440925) (lf 134152767569976) (lf 3440925) (lf 3440925))) (node (node (lf 31338296188951) (lf 123155772080156) (lf 31338296188951) (lf 31338296188951)) (node (lf 1144019871287656622) (lf 90170355646496) (lf 1144019871287656622) (lf 1144019871287656622)) (node (lf 1990887) (lf 792723704437309462) (lf 1990887) (lf 1990887)) (lf 3440987)) (node (node (lf 31338833174565) (lf 123157382692916) (lf 31338833174565) (lf 31338833174565)) (node (lf 40136939708425) (lf 13288128539) (lf 40136939708425) (lf 40136939708425)) (node (lf 1941613) (lf 16509747232) (lf 1941613) (lf 1941613)) (lf 10940022812))) (node (node (node (lf 13356032135) (lf 105557613084716) (lf 13356032135) (lf 13356032135)) (node (lf 134702859460757) (lf 1008916274136809516) (lf 134702859460757) (lf 134702859460757)) (node (lf 14430134419) (lf 1107982274484158472) (lf 14430134419) (lf 14430134419)) (node (lf 1153056760913526968) (lf 1044936280431722552) (lf 1153056760913526968) (lf 1153056760913526968))) (node (node (lf 46731190509587) (lf 95667712540696) (lf 46731190509587) (lf 46731190509587)) (node (lf 516139) (lf 9127026696) (lf 516139) (lf 516139)) (node (lf 794717) (lf 1153049057485979662) (lf 794717) (lf 794717)) (node (lf 3457325) (lf 1153051260133146692) (lf 3457325) (lf 3457325))) (node (node (lf 237595) (lf 8264961085922410414108) (lf 237595) (lf 237595)) (node (lf 1153027620231151800) (lf 1130504672546062372) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 7852564549) (lf 127553416003606) (lf 7852564549) (lf 7852564549)) (lf 3309929)) (node (node (lf 1053937981793255562) (lf 116561655005256) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 114912455598217) (lf 1130537660848177232) (lf 114912455598217) (lf 114912455598217)) (node (lf 909415) (lf 1044931881579905060) (lf 909415) (lf 909415)) (lf 954852741669879836)))) (node (node (node (node (lf 1335431) (lf 12214362166) (lf 1335431) (lf 1335431)) (node (lf 96218744414351) (lf 1008901980485435432) (lf 96218744414351) (lf 96218744414351)) (node (lf 100344237589254090412032012) (lf 140753998405750) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 202317388120144) (lf 17181212708) (lf 202317388120144) (lf 202317388120144))) (node (node (lf 13624270987) (lf 1008913531129298998) (lf 13624270987) (lf 13624270987)) (node (lf 101717107957911) (lf 8264961099116549947444) (lf 101717107957911) (lf 101717107957911)) (node (lf 1098999269653250196) (lf 135249057988616) (lf 1098999269653250196) (lf 1098999269653250196)) (node (lf 141304358887647) (lf 15973351534) (lf 141304358887647) (lf 141304358887647))) (node (node (lf 117110136348821) (lf 1008889885857513496) (lf 117110136348821) (lf 117110136348821)) (node (lf 1548349) (lf 1130494775464869902) (lf 1548349) (lf 1548349)) (node (lf 8523604055) (lf 90169885884436) (lf 8523604055) (lf 8523604055)) (node (lf 3408193) (lf 130857453863016) (lf 3408193) (lf 3408193))) (node (node (lf 1351843) (lf 14362001448) (lf 1351843) (lf 1351843)) (node (lf 117111747322053) (lf 1071947981182058534) (lf 117111747322053) (lf 117111747322053)) (node (lf 7986798631) (lf 1098969576328445984) (lf 7986798631) (lf 7986798631)) (lf 3359103))) (node (node (node (lf 10000343173) (lf 14362894422) (lf 10000343173) (lf 10000343173)) (node (lf 12282405043) (lf 1144019866924613672) (lf 12282405043) (lf 12282405043)) (node (lf 5436432455) (lf 882780298318970888) (lf 5436432455) (lf 5436432455)) (node (lf 69826975260727) (lf 140749300875302) (lf 69826975260727) (lf 69826975260727))) (node (node (lf 11745222795) (lf 1008916280780783688) (lf 11745222795) (lf 11745222795)) (node (lf 9076653868811560468630) (lf 7527172402059630149686) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1108007568553853078) (lf 7231952416195958210572) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 3416479) (lf 7674737348549831868472) (lf 3416479) (lf 3416479))) (node (node (lf 118209782145159) (lf 9371864807339775852568) (lf 118209782145159) (lf 118209782145159)) (node (lf 4362592311) (lf 16845537300) (lf 4362592311) (lf 4362592311)) (node (lf 123709958095056) (lf 17181081620) (lf 123709958095056) (lf 123709958095056)) (lf 3457359)) (node (node (lf 30239724216359) (lf 109962840309806) (lf 30239724216359) (lf 30239724216359)) (node (lf 5839052807) (lf 16845832248) (lf 5839052807) (lf 5839052807)) (node (lf 15638257865) (lf 1062957271447273504) (lf 15638257865) (lf 15638257865)) (lf 819744752580083736))) (node (node (node (lf 2617434119) (lf 109962102112296) (lf 2617434119) (lf 2617434119)) (node (lf 93089501971846011145191444) (lf 864790088797028396) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 6510223433) (lf 7674593206973476683784) (lf 6510223433) (lf 6510223433)) (node (lf 9372058511608756486326) (lf 134151559610406) (lf 9372058511608756486326) (lf 9372058511608756486326))) (node (node (lf 114361021612172) (lf 1144030864524427348) (lf 114361021612172) (lf 114361021612172)) (node (lf 12416639157) (lf 9371954905720602493000) (lf 12416639157) (lf 12416639157)) (node (lf 1827019) (lf 792724803412082702) (lf 1827019) (lf 1827019)) (node (lf 3178789) (lf 1153051259327840312) (lf 3178789) (lf 3178789))) (node (node (lf 31337759285257) (lf 954848888546983964) (lf 31337759285257) (lf 31337759285257)) (node (lf 1441187619047702584) (lf 138001997414432) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 1925315) (lf 828759098526203926) (lf 1925315) (lf 1925315)) (lf 3375457)) (node (node (lf 57728185999399) (lf 112162400469046) (lf 57728185999399) (lf 57728185999399)) (node (lf 57729796874309) (lf 1130531063107223622) (lf 57729796874309) (lf 57729796874309)) (node (lf 892973) (lf 1099008059235991584) (lf 892973) (lf 892973)) (lf 107212853018652))) (node (node (node (lf 9740205143286557491204) (lf 123156241842220) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 9002857885867424759956) (lf 963886874261880876) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 46734814781461) (lf 7674674271766769500168) (lf 46734814781461) (lf 46734814781461)) (node (lf 140753864818872) (lf 140749837828152) (lf 140753864818872) (lf 140753864818872))) (node (node (lf 46731190509573) (lf 109961363914776) (lf 46731190509573) (lf 46731190509573)) (node (lf 1564861) (lf 1130531058946473992) (lf 1564861) (lf 1564861)) (node (lf 6241820701) (lf 6789077440436839301140) (lf 6241820701) (lf 6241820701)) (node (lf 3457327) (lf 127556637229126) (lf 3457327) (lf 3457327))) (node (node (lf 1286173) (lf 8265006121918684200988) (lf 1286173) (lf 1286173)) (node (lf 1597507) (lf 16845668388) (lf 1597507) (lf 1597507)) (node (lf 16443580645) (lf 8707908120375079010326) (lf 16443580645) (lf 16443580645)) (lf 3457393)) (node (node (lf 11068532857727317475340) (lf 116561923440716) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 936859236700815496) (lf 15838961772) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 8523735087) (lf 1107982276363206692) (lf 8523735087) (lf 8523735087)) (lf 1008895937198424092)))) (node (node (node (node (lf 1597579) (lf 13087801408) (lf 1597579) (lf 1597579)) (node (lf 131403384938639) (lf 900818886352863272) (lf 131403384938639) (lf 131403384938639)) (node (lf 100344827939109294114897932) (lf 6789068426640514777096) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 2007157) (lf 9003074047650059616292) (lf 2007157) (lf 2007157))) (node (node (lf 42333143932933) (lf 918839882200670272) (lf 42333143932933) (lf 42333143932933)) (node (lf 101717107859607) (lf 7527172400960118521908) (lf 101717107859607) (lf 101717107859607)) (node (lf 12618104422856248672326) (lf 8781713103371979554824) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 9445881521099733975230) (lf 1071984266475061352) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 7822230220957885309074) (lf 7379508360984463310872) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 532541) (lf 891797947900542990) (lf 532541) (lf 532541)) (node (lf 17114587351) (lf 828759098391986196) (lf 17114587351) (lf 17114587351)) (node (lf 3547567) (lf 134156257230956) (lf 3547567) (lf 3547567))) (node (node (lf 1351717) (lf 12080021548) (lf 1351717) (lf 1351717)) (node (lf 125907571875973) (lf 138001998282822) (lf 125907571875973) (lf 125907571875973)) (node (lf 15638257863) (lf 1441824) (lf 15638257863) (lf 15638257863)) (lf 3473791))) (node (node (node (lf 11074117765) (lf 17046986878) (lf 11074117765) (lf 11074117765)) (node (lf 16308953267) (lf 1008916274136809512) (lf 16308953267) (lf 16308953267)) (node (lf 7449665551) (lf 1062924286098145288) (lf 7449665551) (lf 7449665551)) (node (lf 17114783987) (lf 8707691956389057855526) (lf 17114783987) (lf 17114783987))) (node (node (lf 11879440525) (lf 954875284275494988) (lf 11879440525) (lf 11879440525)) (node (lf 31339772813337) (lf 8265060179407863906358) (lf 31339772813337) (lf 31339772813337)) (node (lf 761931) (lf 8707800028486463782924) (lf 761931) (lf 761931)) (node (lf 3547567) (lf 9076689898154307928120) (lf 3547567) (lf 3547567))) (node (node (lf 7896026202252887867526) (lf 95667980976156) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 8523341879) (lf 882790749182656534) (lf 8523341879) (lf 8523341879)) (node (lf 140752589652176) (lf 747680004065984534) (lf 140752589652176) (lf 140752589652176)) (lf 3539285)) (node (node (lf 88859811120685952352403462) (lf 123156980039726) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 1035945575462789314) (lf 1130517868833275972) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 7449976939) (lf 140750776483872) (lf 7449976939) (lf 7449976939)) (lf 918823944382414872))) (node (node (node (lf 10134560903) (lf 116561319460904) (lf 10134560903) (lf 10134560903)) (node (lf 101716973740181) (lf 1008905279020367916) (lf 101716973740181) (lf 101716973740181)) (node (lf 15101206729) (lf 1153012773199069192) (lf 15101206729) (lf 15101206729)) (node (lf 17249001705) (lf 1153049059096592422) (lf 17249001705) (lf 17249001705))) (node (node (lf 1543675923) (lf 85772107743256) (lf 1543675923) (lf 1543675923)) (node (lf 106115288703129) (lf 9371954913417183887446) (lf 106115288703129) (lf 106115288703129)) (node (lf 2056403) (lf 11812323342) (lf 2056403) (lf 2056403)) (node (lf 3162407) (lf 7674737355146901635140) (lf 3162407) (lf 3162407))) (node (node (lf 101715094462613) (lf 918820090991181852) (lf 101715094462613) (lf 101715094462613)) (node (lf 1441187618913452064) (lf 127553751547936) (lf 1441187618913452064) (lf 1441187618913452064)) (node (lf 8929278100447367282850) (lf 140749300744214) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3514795)) (node (node (lf 57727112224777) (lf 139650191573046) (lf 57727112224777) (lf 57727112224777)) (node (lf 12101424440460528091144) (lf 1130538759688732742) (lf 12101424440460528091144) (lf 12101424440460528091144)) (node (lf 15906717924) (lf 6789149506826970382372) (lf 15906717924) (lf 15906717924)) (lf 878300893853155356))) (node (node (node (lf 9740205152083657170948) (lf 819754099167117364) (lf 9740205152083657170948) (lf 9740205152083657170948)) (node (lf 1499191) (lf 8264952088618760306734) (lf 1499191) (lf 1499191)) (node (lf 12544200348022960848916) (lf 1153022668803866632) (lf 12544200348022960848916) (lf 12544200348022960848916)) (node (lf 208914994790492) (lf 140750643134532) (lf 208914994790492) (lf 208914994790492))) (node (node (lf 117108257235091) (lf 123155503644696) (lf 117108257235091) (lf 117108257235091)) (node (lf 2056381) (lf 1130494775330652172) (lf 2056381) (lf 2056381)) (node (lf 15101305045) (lf 738671705165398036) (lf 15101305045) (lf 15101305045)) (node (lf 3424567) (lf 1153049061244076102) (lf 3424567) (lf 3424567))) (node (node (lf 85837127663780156267462668) (lf 8265060165114212745244) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 680003) (lf 140748495478820) (lf 680003) (lf 680003)) (node (lf 15906676933) (lf 96768029392928) (lf 15906676933) (lf 15906676933)) (lf 3211639)) (node (node (lf 61026049777679) (lf 117661971955796) (lf 61026049777679) (lf 61026049777679)) (node (lf 1044949476249731208) (lf 16375832692) (lf 1044949476249731208) (lf 1044949476249731208)) (node (lf 1144045712696983726) (lf 8560118002699601379364) (lf 1144045712696983726) (lf 1144045712696983726)) (lf 1335336))))) (node (node (node (node (node (lf 1106053) (lf 1597484) (lf 1106053) (lf 1106053)) (node (lf 131403519221931) (lf 139653010145376) (lf 131403519221931) (lf 131403519221931)) (node (lf 1053954476615417994) (lf 1130533264412213352) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 7449976913) (lf 9002902910864219226148) (lf 7449976913) (lf 7449976913))) (node (node (lf 13490004101) (lf 963877534721294388) (lf 13490004101) (lf 13490004101)) (node (lf 65424633258023) (lf 9371864819434403758126) (lf 65424633258023) (lf 65424633258023)) (node (lf 134705007206597) (lf 114358336749576) (lf 134705007206597) (lf 134705007206597)) (node (lf 2089087) (lf 140750777352262) (lf 2089087) (lf 2089087))) (node (node (lf 99516339658901) (lf 1008889885857480728) (lf 99516339658901) (lf 99516339658901)) (node (lf 1466539) (lf 16845471756) (lf 1466539) (lf 1466539)) (node (lf 14832738461) (lf 1044916484389994516) (lf 14832738461) (lf 14832738461)) (node (lf 3277113) (lf 130855843250256) (lf 3277113) (lf 3277113))) (node (node (lf 990895282651873420) (lf 11677319208) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 1613893) (lf 1130512369261789222) (lf 1613893) (lf 1613893)) (node (lf 9003074085041038983332) (lf 1098968476816801824) (lf 9003074085041038983332) (lf 9003074085041038983332)) (lf 3375485))) (node (node (node (lf 2483101701) (lf 13690830915) (lf 2483101701) (lf 2483101701)) (node (lf 8781505959783715651726) (lf 900819985864507432) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 130305886822541) (lf 6789077433839769534472) (lf 130305886822541) (lf 130305886822541)) (node (lf 16443662549) (lf 936845490657034278) (lf 16443662549) (lf 16443662549))) (node (node (lf 112710479093899) (lf 963877535526600768) (lf 112710479093899) (lf 112710479093899)) (node (lf 105015642742935) (lf 8265096207105371308084) (lf 105015642742935) (lf 105015642742935)) (node (lf 135804653068487) (lf 8707529812508821061644) (lf 135804653068487) (lf 135804653068487)) (node (lf 141304358772929) (lf 140753461706862) (lf 141304358772929) (lf 141304358772929))) (node (node (lf 47832447000599) (lf 8264961083723387158552) (lf 47832447000599) (lf 47832447000599)) (node (lf 499757) (lf 1130531059349127182) (lf 499757) (lf 499757)) (node (lf 1585320401457348640) (lf 7674674278363839266836) (lf 1585320401457348640) (lf 1585320401457348640)) (node (lf 3408201) (lf 8781713156148537688168) (lf 3408201) (lf 3408201))) (node (node (lf 125906229436549) (lf 14227767340) (lf 125906229436549) (lf 125906229436549)) (node (lf 8412634141899923931268) (lf 138004548419692) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 16577781959) (lf 891813885987192864) (lf 16577781959) (lf 16577781959)) (lf 734172511369134104))) (node (node (node (lf 1105927) (lf 95668450738216) (lf 1105927) (lf 1105927)) (node (lf 64325255864371) (lf 1008922871206674472) (lf 64325255864371) (lf 64325255864371)) (node (lf 663629) (lf 6789140484234552836104) (lf 663629) (lf 663629)) (node (lf 17114783927) (lf 8781541983078813581350) (lf 17114783927) (lf 17114783927))) (node (node (lf 11879424137) (lf 1144026466477916236) (lf 11879424137) (lf 11879424137)) (node (lf 35737953542169) (lf 7896125303430559924288) (lf 35737953542169) (lf 35737953542169)) (node (lf 12765570287955020955674) (lf 891790796242812942) (lf 12765570287955020955674) (lf 12765570287955020955674)) (node (lf 3408153) (lf 127555697705016) (lf 3408153) (lf 3408153))) (node (node (lf 13745439023113) (lf 112160655638556) (lf 13745439023113) (lf 13745439023113)) (node (lf 12819292335) (lf 1044920335768289302) (lf 12819292335) (lf 12819292335)) (node (lf 1876163) (lf 1044917583901622294) (lf 1876163) (lf 1876163)) (lf 3490135)) (node (node (lf 1035923583015338118) (lf 112162266251316) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 1646665) (lf 1130533261996294212) (lf 1646665) (lf 1646665)) (node (lf 16040943819) (lf 15838576672) (lf 16040943819) (lf 16040943819)) (lf 1008913529116033048))) (node (node (node (lf 13355835527) (lf 107214463729708) (lf 13355835527) (lf 13355835527)) (node (lf 101716973625493) (lf 1008911876090232876) (lf 101716973625493) (lf 101716973625493)) (node (lf 16309199059) (lf 1044931879700856840) (lf 16309199059) (lf 16309199059)) (node (lf 16443580601) (lf 891813893100847160) (lf 16443580601) (lf 16443580601))) (node (node (lf 14161207443) (lf 8264843990133075312664) (lf 14161207443) (lf 14161207443)) (node (lf 516157) (lf 747682759421771784) (lf 516157) (lf 516157)) (node (lf 1810525) (lf 9076626824669780443150) (lf 1810525) (lf 1810525)) (node (lf 3375405) (lf 127556503011396) (lf 3375405) (lf 3375405))) (node (node (lf 101165338640532) (lf 7822230220953321111580) (lf 101165338640532) (lf 101165338640532)) (node (lf 141300197695665) (lf 1130494776941264932) (lf 141300197695665) (lf 141300197695665)) (node (lf 7852630117) (lf 8707745990788493377558) (lf 7852630117) (lf 7852630117)) (lf 3309923)) (node (node (lf 11745452171) (lf 123158187999296) (lf 11745452171) (lf 11745452171)) (node (lf 114912455614601) (lf 1044949473161969744) (lf 114912455614601) (lf 114912455614601)) (node (lf 1957999) (lf 828759099465728036) (lf 1957999) (lf 1957999)) (lf 900827138327379996)))) (node (node (node (node (lf 1597573) (lf 12080144436) (lf 1597573) (lf 1597573)) (node (lf 105015240155279) (lf 123151745122344) (lf 105015240155279) (lf 105015240155279)) (node (lf 59928820162573) (lf 1130534364192292972) (lf 59928820162573) (lf 59928820162573)) (node (lf 1657385143260479568) (lf 129753378816036) (lf 1657385143260479568) (lf 1657385143260479568))) (node (node (lf 5033271307) (lf 1144013272338382900) (lf 5033271307) (lf 5033271307)) (node (lf 93696104703966975552176150) (lf 9371954891426951331886) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 1098999269653364884) (lf 129751499767816) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 1720444884026638398) (lf 1071971072335528016) (lf 1720444884026638398) (lf 1720444884026638398))) (node (node (lf 117110136316053) (lf 900803493190008856) (lf 117110136316053) (lf 117110136316053)) (node (lf 2056363) (lf 137998239006734) (lf 2056363) (lf 2056363)) (node (lf 794719) (lf 140747420729364) (lf 794719) (lf 794719)) (node (lf 3522875) (lf 8781713142954398154832) (lf 3522875) (lf 3522875))) (node (node (lf 53330676293657) (lf 13422362664) (lf 53330676293657) (lf 53330676293657)) (node (lf 97926681079912863791333380) (lf 1044926383417786406) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 7047274535) (lf 891803990382395424) (lf 7047274535) (lf 7047274535)) (lf 3473789))) (node (node (node (lf 4630683653) (lf 14228676692) (lf 4630683653) (lf 4630683653)) (node (lf 12886352046) (lf 954868679756480552) (lf 12886352046) (lf 12886352046)) (node (lf 8707854109071898132620) (lf 738665108095631368) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 16443416757) (lf 1071953479478394918) (lf 16443416757) (lf 16443416757))) (node (node (lf 112710479093893) (lf 918844288233209928) (lf 112710479093893) (lf 112710479093893)) (node (lf 9076653869361651925142) (lf 7527136373262611120182) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 999917328870719638) (lf 8560027917512914272268) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 3187075) (lf 107764488110136) (lf 3187075) (lf 3187075))) (node (node (lf 118207768879239) (lf 9371846792941266337816) (lf 118207768879239) (lf 118207768879239)) (node (lf 12685058205) (lf 1130504671472320532) (lf 12685058205) (lf 12685058205)) (node (lf 141302345490641) (lf 114359142055956) (lf 141302345490641) (lf 141302345490641)) (lf 3490125)) (node (node (lf 1026919682161262724) (lf 98967723868206) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 5839069255) (lf 1130512370469748792) (lf 5839069255) (lf 5839069255)) (node (lf 1908841) (lf 1062950674377408544) (lf 1908841) (lf 1908841)) (lf 89620398538776))) (node (node (node (lf 4764803079) (lf 107214463729704) (lf 4764803079) (lf 4764803079)) (node (lf 64325255864341) (lf 918829986595848236) (lf 64325255864341) (lf 64325255864341)) (node (lf 53331750395977) (lf 1153011673687425032) (lf 53331750395977) (lf 53331750395977)) (node (lf 135805995245751) (lf 1153035864956862502) (lf 135805995245751) (lf 135805995245751))) (node (node (lf 96766553849992) (lf 963886881576763476) (lf 96766553849992) (lf 96766553849992)) (node (lf 11511056563710483300376) (lf 8265060189303468556360) (lf 11511056563710483300376) (lf 11511056563710483300376)) (node (lf 2056413) (lf 90169483231246) (lf 2056413) (lf 2056413)) (node (lf 3473693) (lf 135252279214136) (lf 3473693) (lf 3473693))) (node (node (lf 31337759301641) (lf 139648446742556) (lf 31337759301641) (lf 31337759301641)) (node (lf 1581121) (lf 91269867290656) (lf 1581121) (lf 1581121)) (node (lf 1892547) (lf 9076536757075279380502) (lf 1892547) (lf 1892547)) (lf 3490139)) (node (node (lf 22542605918217) (lf 139650057355316) (lf 22542605918217) (lf 22542605918217)) (node (lf 57729796874311) (lf 13288824902) (lf 57729796874311) (lf 57729796874311)) (node (lf 893035) (lf 2097184) (lf 893035) (lf 893035)) (lf 10469531676))) (node (node (node (lf 1122313) (lf 109964249595948) (lf 1122313) (lf 1122313)) (node (lf 134702322458773) (lf 1144024264971190316) (lf 134702322458773) (lf 134702322458773)) (node (lf 16309182611) (lf 140749300629512) (lf 16309182611) (lf 16309182611)) (node (lf 140753999134904) (lf 1062950678941237304) (lf 140753999134904) (lf 140753999134904))) (node (node (lf 29139004497941) (lf 98966247473176) (lf 29139004497941) (lf 29139004497941)) (node (lf 516123) (lf 10402988040) (lf 516123) (lf 516123)) (node (lf 6510321693) (lf 8781713106670514438158) (lf 6510321693) (lf 6510321693)) (node (lf 3506477) (lf 114362497499206) (lf 3506477) (lf 3506477))) (node (node (lf 1286299) (lf 7527136358968959959068) (lf 1286299) (lf 1286299)) (node (lf 1153027620231151792) (lf 891802896575283236) (lf 1153027620231151792) (lf 1153027620231151792)) (node (lf 7852564517) (lf 129752439291926) (lf 7852564517) (lf 7852564517)) (lf 3285391)) (node (node (lf 24741897609229) (lf 117661166649416) (lf 24741897609229) (lf 24741897609229)) (node (lf 128106595131529) (lf 15570108443) (lf 128106595131529) (lf 128106595131529)) (node (lf 1040495) (lf 1062946280089419812) (lf 1040495) (lf 1040495)) (lf 954848888547205148)))) (node (node (node (node (lf 1597575) (lf 13087719478) (lf 1597575) (lf 1597575)) (node (lf 131403384971431) (lf 1144009971319816232) (lf 131403384971431) (lf 131403384971431)) (node (lf 100344827885064449117683724) (lf 140754334695542) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 7986913395) (lf 8707908128071660404772) (lf 7986913395) (lf 7986913395))) (node (node (lf 7453250302387237781643) (lf 1144021519950659638) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 135802102669491) (lf 7527136372163099492404) (lf 135802102669491) (lf 135802102669491)) (node (lf 1761367) (lf 17180983304) (lf 1761367) (lf 1761367)) (node (lf 141304358887615) (lf 16510222454) (lf 141304358887615) (lf 141304358887615))) (node (node (lf 117110136283269) (lf 7822203197156533583896) (lf 117110136283269) (lf 117110136283269)) (node (lf 4362575925) (lf 138000521609230) (lf 4362575925) (lf 4362575925)) (node (lf 1040479) (lf 9002749779680795328532) (lf 1040479) (lf 1040479)) (node (lf 3473729) (lf 135255500439656) (lf 3473729) (lf 3473729))) (node (node (lf 1368227) (lf 15033172008) (lf 1368227) (lf 1368227)) (node (lf 125907840344261) (lf 1130534359494672422) (lf 125907840344261) (lf 125907840344261)) (node (lf 6912794663) (lf 140748628738080) (lf 6912794663) (lf 6912794663)) (lf 3383707))) (node (node (node (lf 11074084997) (lf 15033720928) (lf 11074084997) (lf 11074084997)) (node (lf 12148170899) (lf 918844280247222312) (lf 12148170899) (lf 12148170899)) (node (lf 7449747527) (lf 891787497707929608) (lf 7449747527) (lf 7449747527)) (node (lf 65428660084791) (lf 7674674288259443916838) (lf 65428660084791) (lf 65428660084791))) (node (node (lf 11745222791) (lf 1144024264971190339) (lf 11745222791) (lf 11745222791)) (node (lf 1515577) (lf 7896107283534492270646) (lf 1515577) (lf 1515577)) (node (lf 9076798001593970114710) (lf 7674674273965792755724) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 3449251) (lf 108863999754296) (lf 3449251) (lf 3449251))) (node (node (lf 819738705199775878) (lf 8265096191712208519192) (lf 819738705199775878) (lf 819738705199775878)) (node (lf 4362592303) (lf 1130537656821645332) (lf 4362592303) (lf 4362592303)) (node (lf 140752589668572) (lf 9003074038853966594068) (lf 140752589668572) (lf 140752589668572)) (lf 3375445)) (node (node (lf 56628540153895) (lf 112161863598126) (lf 56628540153895) (lf 56628540153895)) (node (lf 98531217821732469624815622) (lf 1130533261190987832) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 15638241481) (lf 936857579513495584) (lf 15638241481) (lf 15638241481)) (lf 864780748853870616))) (node (node (node (lf 4764917767) (lf 112155286634531) (lf 4764917767) (lf 4764917767)) (node (lf 93091568025198314593337380) (lf 918833285130780716) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 123709085556937) (lf 91268592222216) (lf 123709085556937) (lf 123709085556937)) (node (lf 17249001717) (lf 135251071254566) (lf 17249001717) (lf 17249001717))) (node (node (lf 114361021612168) (lf 1144030862041055299) (lf 114361021612168) (lf 114361021612168)) (node (lf 106115288719513) (lf 7896161338824648720460) (lf 106115288719513) (lf 106115288719513)) (node (lf 2056415) (lf 6789149494732342476814) (lf 2056415) (lf 2056415)) (node (lf 3195173) (lf 9076870042139403075640) (lf 3195173) (lf 3195173))) (node (node (lf 31338296188937) (lf 1008892084880736284) (lf 31338296188937) (lf 31338296188937)) (node (lf 11806208975238779568160) (lf 262171) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 1925283) (lf 11812388886) (lf 1925283) (lf 1925283)) (lf 3408225)) (node (node (lf 57727112241161) (lf 116560447045686) (lf 57727112241161) (lf 57727112241161)) (node (lf 44535120437257) (lf 1130533262130511942) (lf 44535120437257) (lf 44535120437257)) (node (lf 7315497005) (lf 140753326932000) (lf 7315497005) (lf 7315497005)) (lf 89620667007004))) (node (node (node (lf 9740205152082650513412) (lf 123158389325868) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 9002839869819446395028) (lf 1008922871206674476) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 64327135158293) (lf 101164197019656) (lf 64327135158293) (lf 64327135158293)) (node (lf 2089211) (lf 891820490170613828) (lf 2089211) (lf 2089211))) (node (node (lf 46732801187861) (lf 112160387203096) (lf 46732801187861) (lf 46732801187861)) (node (lf 1548467) (lf 1130533257969762312) (lf 1548467) (lf 1548467)) (node (lf 761933) (lf 82473304375316) (lf 761933) (lf 761933)) (node (lf 3391797) (lf 129755660517446) (lf 3391797) (lf 3391797))) (node (node (lf 18143888187405) (lf 7822320292945868685340) (lf 18143888187405) (lf 18143888187405)) (node (lf 565315) (lf 1044925283906158628) (lf 565315) (lf 565315)) (node (lf 15638241477) (lf 1153051257046138902) (lf 15638241477) (lf 15638241477)) (lf 3482023)) (node (node (lf 11068532865973856059404) (lf 117661435084876) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 8560226109437932765320) (lf 16846258284) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 140203773485231) (lf 140749300858916) (lf 140203773485231) (lf 140203773485231)) (lf 1008913529384468508)))) (node (node (node (node (lf 1335443) (lf 13423108168) (lf 1335443) (lf 1335443)) (node (lf 131404458745999) (lf 954862082686615592) (lf 131404458745999) (lf 131404458745999)) (node (lf 114912724082829) (lf 81372987424776) (lf 114912724082829) (lf 114912724082829)) (node (lf 7852679253) (lf 1153051257985663012) (lf 7852679253) (lf 7852679253))) (node (node (lf 42334217805837) (lf 918841539252813888) (lf 42334217805837) (lf 42334217805837)) (node (lf 135802102669479) (lf 7822320306140008218676) (lf 135802102669479) (lf 135802102669479)) (node (lf 12617996332616565440534) (lf 9003074032256896827400) (lf 12617996332616565440534) (lf 12617996332616565440534)) (node (lf 9445881521099197104318) (lf 140753059053672) (lf 9445881521099197104318) (lf 9445881521099197104318))) (node (node (lf 7822230218758660702340) (lf 7527082313574408159256) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 4094074925) (lf 1130517865209397262) (lf 4094074925) (lf 4094074925)) (node (lf 1843297) (lf 936845489449074708) (lf 1843297) (lf 1843297)) (node (lf 3178821) (lf 135255768875116) (lf 3178821) (lf 3178821))) (node (node (lf 29140078370853) (lf 12214255660) (lf 29140078370853) (lf 29140078370853)) (node (lf 117111747289221) (lf 1441947) (lf 117111747289221) (lf 117111747289221)) (node (lf 15638257831) (lf 127555160834080) (lf 15638257831) (lf 15638257831)) (lf 3506559))) (node (node (node (lf 13221601413) (lf 17046683715) (lf 13221601413) (lf 13221601413)) (node (lf 16308920467) (lf 1144024264971190312) (lf 16308920467) (lf 16308920467)) (node (lf 12322920488879407054918) (lf 1098953083653980168) (lf 12322920488879407054918) (lf 12322920488879407054918)) (node (lf 16577880279) (lf 1153022670817132582) (lf 16577880279) (lf 16577880279))) (node (node (lf 14026924173) (lf 963882483530252364) (lf 14026924173) (lf 14026924173)) (node (lf 35737953558569) (lf 7896161326730020814902) (lf 35737953558569) (lf 35737953558569)) (node (lf 761883) (lf 8707908114877520871436) (lf 761883) (lf 761883)) (node (lf 3178761) (lf 1153030368606601272) (lf 3178761) (lf 3178761))) (node (node (lf 963870386017198214) (lf 98966515908636) (lf 963870386017198214) (lf 963870386017198214)) (node (lf 8523341871) (lf 891797948437413910) (lf 8523341871) (lf 8523341871)) (node (lf 106994141370981130044981282) (lf 828744798566613014) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3359063)) (node (node (lf 100617059360903) (lf 139649654702126) (lf 100617059360903) (lf 100617059360903)) (node (lf 963880284776317062) (lf 13153894427) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 7315742795) (lf 13959299104) (lf 7315742795) (lf 7315742795)) (lf 918817891968114712))) (node (node (node (lf 11208302727) (lf 117660831105064) (lf 11208302727) (lf 11208302727)) (node (lf 99517816152213) (lf 864791188308672556) (lf 99517816152213) (lf 99517816152213)) (node (lf 123159329734856) (lf 828759097586679816) (lf 123159329734856) (lf 123159329734856)) (node (lf 17249001657) (lf 8781713119864653971494) (lf 17249001657) (lf 17249001657))) (node (node (lf 10134659219) (lf 702645107706527768) (lf 10134659219) (lf 10134659219)) (node (lf 12953526453) (lf 2056219) (lf 12953526453) (lf 12953526453)) (node (lf 1728667) (lf 1044931880103510030) (lf 1728667) (lf 1728667)) (node (lf 3211559) (lf 108864805060676) (lf 3211559) (lf 3211559))) (node (node (lf 101715094462601) (lf 8264925057125391384604) (lf 101715094462601) (lf 101715094462601)) (node (lf 141300197744817) (lf 138004279394336) (lf 141300197744817) (lf 141300197744817)) (node (lf 1876069) (lf 7674674279463350894614) (lf 1876069) (lf 1876069)) (lf 3539297)) (node (node (lf 57728185999369) (lf 109964048269376) (lf 57728185999369) (lf 57728185999369)) (node (lf 114912455614661) (lf 140750777180230) (lf 114912455614661) (lf 114912455614661)) (node (lf 130307833233612) (lf 91270471270436) (lf 130307833233612) (lf 130307833233612)) (lf 878301993364799516))) (node (node (node (lf 10268778631) (lf 864790095440904244) (lf 10268778631) (lf 10268778631)) (node (lf 31339772698647) (lf 9371756733043346669614) (lf 31339772698647) (lf 31339772698647)) (node (lf 12544308438262509879316) (lf 7674728314962298044424) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 208914994790460) (lf 13288996934) (lf 208914994790460) (lf 208914994790460))) (node (node (lf 99516339626131) (lf 139648178307096) (lf 99516339626131) (lf 99516339626131)) (node (lf 1564851) (lf 1130504670935449612) (lf 1564851) (lf 1564851)) (node (lf 15101305037) (lf 747678904554356756) (lf 15101305037) (lf 15101305037)) (node (lf 3473719) (lf 8781713137456840015942) (lf 3473719) (lf 3473719))) (node (node (lf 103914386137229) (lf 7896161312436369653788) (lf 103914386137229) (lf 103914386137229)) (node (lf 1614019) (lf 138000521805862) (lf 1614019) (lf 1614019)) (node (lf 15906676901) (lf 828752495148040224) (lf 15906676901) (lf 15906676901)) (lf 3342711)) (node (node (lf 11142328850567594852390) (lf 123159530176596) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 630859) (lf 16846323828) (lf 630859) (lf 630859)) (node (lf 131407344877742) (lf 8707691955289546227748) (lf 131407344877742) (lf 131407344877742)) (lf 1597480))))) (node (node (node (node (node (lf 1138821) (lf 11678277678) (lf 1138821) (lf 1138821)) (node (lf 105015240155303) (lf 98959536521256) (lf 105015240155303) (lf 105015240155303)) (node (lf 1679437) (lf 1130534363923857512) (lf 1679437) (lf 1679437)) (node (lf 7449944145) (lf 9076689887159191650340) (lf 7449944145) (lf 7449944145))) (node (node (lf 110511187370117) (lf 1008905283517022260) (lf 110511187370117) (lf 110511187370117)) (node (lf 65424633159703) (lf 8265096203806836424750) (lf 65424633159703) (lf 65424633159703)) (node (lf 134704470204565) (lf 8560226073697495678984) (lf 134704470204565) (lf 134704470204565)) (node (lf 1720444884563640414) (lf 13960085584) (lf 1720444884563640414) (lf 1720444884563640414))) (node (node (lf 117108525703317) (lf 1143997876691861528) (lf 117108525703317) (lf 117108525703317)) (node (lf 1466523) (lf 1130531059214909452) (lf 1466523) (lf 1466523)) (node (lf 1008927826794610844) (lf 1062930883167911956) (lf 1008927826794610844) (lf 1008927826794610844)) (node (lf 3359035) (lf 135253889826896) (lf 3359035) (lf 3359035))) (node (node (lf 35736342732825) (lf 12080021544) (lf 35736342732825) (lf 35736342732825)) (node (lf 46734412161093) (lf 936839992360697894) (lf 46734412161093) (lf 46734412161093)) (node (lf 1892455) (lf 140748494503968) (lf 1892455) (lf 1892455)) (lf 3391869))) (node (node (node (lf 4630585349) (lf 13691805772) (lf 4630585349) (lf 4630585349)) (node (lf 8781505959783715618958) (lf 1008906378532012072) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 8707854109071898132676) (lf 82472499068936) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 16443662517) (lf 11812519974) (lf 16443662517) (lf 16443662517))) (node (node (lf 10537246853) (lf 1008913531800387648) (lf 10537246853) (lf 10537246853)) (node (lf 135801968320663) (lf 8265105214304626065460) (lf 135801968320663) (lf 135801968320663)) (node (lf 122609976533143) (lf 8707538819708075819020) (lf 122609976533143) (lf 122609976533143)) (node (lf 17248821441) (lf 140753998577782) (lf 17248821441) (lf 17248821441))) (node (node (lf 100615582834835) (lf 8265006119719660945432) (lf 100615582834835) (lf 100615582834835)) (node (lf 499741) (lf 1130533258372415502) (lf 499741) (lf 499741)) (node (lf 12986944728738600452128) (lf 101165002326036) (lf 12986944728738600452128) (lf 12986944728738600452128)) (node (lf 3375437) (lf 1153051262549065832) (lf 3375437) (lf 3375437))) (node (node (lf 98967120789636) (lf 14362001452) (lf 98967120789636) (lf 98967120789636)) (node (lf 8412670170696942895236) (lf 138004682637422) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 16577781927) (lf 936849882931986464) (lf 16577781927) (lf 16577781927)) (lf 10939990040))) (node (node (node (lf 1006706695) (lf 107214061027368) (lf 1006706695) (lf 1006706695)) (node (lf 64324987412517) (lf 1008923970718318632) (lf 64324987412517) (lf 64324987412517)) (node (lf 6510223433) (lf 90169080578056) (lf 6510223433) (lf 6510223433)) (node (lf 16577781975) (lf 114360350015526) (lf 16577781975) (lf 16577781975))) (node (node (lf 14026907785) (lf 1144026463994478659) (lf 14026907785) (lf 14026907785)) (node (lf 31339638497305) (lf 8265060184905422045248) (lf 31339638497305) (lf 31339638497305)) (node (lf 1827037) (lf 936826793187606542) (lf 1827037) (lf 1827037)) (node (lf 3375389) (lf 129754720993336) (lf 3375389) (lf 3375389))) (node (node (lf 31337759301653) (lf 116558702215196) (lf 31337759301653) (lf 31337759301653)) (node (lf 17114325175) (lf 1071941933532561430) (lf 17114325175) (lf 17114325175)) (node (lf 1876131) (lf 1062931982679539734) (lf 1876131) (lf 1876131)) (lf 3359067)) (node (node (lf 1035927981061849222) (lf 116560312827956) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 44535120453701) (lf 1130534361507938372) (lf 44535120453701) (lf 44535120453701)) (node (lf 16040943787) (lf 15972810784) (lf 16040943787) (lf 16040943787)) (lf 1144003925751349272))) (node (node (node (lf 11208417415) (lf 100066497314860) (lf 11208417415) (lf 11208417415)) (node (lf 134702591025317) (lf 1144019866924613676) (lf 134702591025317) (lf 134702591025317)) (node (lf 14295916691) (lf 1062946278210371592) (lf 14295916691) (lf 14295916691)) (node (lf 17248886969) (lf 936849889374634040) (lf 17248886969) (lf 17248886969))) (node (node (lf 7748434236364146507923) (lf 10200875032) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 499755) (lf 828747552714588168) (lf 499755) (lf 499755)) (node (lf 6510321749) (lf 1153022669206519822) (lf 6510321749) (lf 6510321749)) (node (lf 3391789) (lf 129755526299716) (lf 3391789) (lf 3391789))) (node (node (lf 101165338640520) (lf 8264952078723155656732) (lf 101165338640520) (lf 101165338640520)) (node (lf 869299194305118384) (lf 138000521789476) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 7315693637) (lf 108861718052886) (lf 7315693637) (lf 7315693637)) (lf 3178857)) (node (node (lf 15772016811) (lf 139650862661696) (lf 15772016811) (lf 15772016811)) (node (lf 128106595147913) (lf 1130531063778312272) (lf 128106595147913) (lf 128106595147913)) (node (lf 909419) (lf 891809494249029668) (lf 909419) (lf 909419)) (lf 918820090991370268)))) (node (node (node (node (lf 1138823) (lf 13087703092) (lf 1138823) (lf 1138823)) (node (lf 131404458762415) (lf 819750793317302312) (lf 131404458762415) (lf 131404458762415)) (node (lf 59928551661581) (lf 1130537662727225452) (lf 59928551661581) (lf 59928551661581)) (node (lf 202317522370640) (lf 130852890460196) (lf 202317522370640) (lf 202317522370640))) (node (node (lf 9597722763) (lf 864791194952532022) (lf 9597722763) (lf 9597722763)) (node (lf 93696104730989123407757334) (lf 7084369478396991160372) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 1098995421161226388) (lf 130851011411976) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 14093884494345342271550) (lf 15570698344) (lf 14093884494345342271550) (lf 14093884494345342271550))) (node (node (lf 99516339626117) (lf 918817891967926296) (lf 99516339626117) (lf 99516339626117)) (node (lf 2056347) (lf 738675560569667598) (lf 2056347) (lf 2056347)) (node (lf 8523620447) (lf 792723704303091732) (lf 8523620447) (lf 8523620447)) (node (lf 3350935) (lf 1153051260938453072) (lf 3350935) (lf 3350935))) (node (node (lf 303139) (lf 13690830888) (lf 303139) (lf 303139)) (node (lf 97926681115941660810297348) (lf 1130531060959739942) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 7449927751) (lf 11140382752) (lf 7449927751) (lf 7449927751)) (lf 3506557))) (node (node (node (lf 4630814725) (lf 14362632278) (lf 4630814725) (lf 4630814725)) (node (lf 1466419) (lf 963875879145439272) (lf 1466419) (lf 1466419)) (node (lf 8707854107422429315212) (lf 747672307484590088) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 1103514964915290292) (lf 1098975077242667046) (lf 1103514964915290292) (lf 1103514964915290292))) (node (node (lf 918820095354028164) (lf 954873083104755784) (lf 918820095354028164) (lf 918820095354028164)) (node (lf 9076626847213796245654) (lf 7822284278442500816950) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 1108007568553951382) (lf 891809492638416908) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 3293443) (lf 8707746009480191049784) (lf 3293443) (lf 3293443))) (node (node (lf 118209782161559) (lf 7822338305145354944536) (lf 118209782161559) (lf 118209782161559)) (node (lf 105565801316508) (lf 936833944576983060) (lf 105565801316508) (lf 105565801316508)) (node (lf 141302345474257) (lf 129752305074196) (lf 141302345474257) (lf 141302345474257)) (lf 3359055)) (node (node (lf 1026919682161262724) (lf 100067235512366) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 6912811079) (lf 936849887965347896) (lf 6912811079) (lf 6912811079)) (node (lf 7047028777) (lf 1098979471933243424) (lf 7047028777) (lf 7047028777)) (lf 89620398571544))) (node (node (node (lf 1543626759) (lf 100066497314856) (lf 1543626759) (lf 1543626759)) (node (lf 64325524299813) (lf 1008901980485435436) (lf 64325524299813) (lf 64325524299813)) (node (lf 5436448841) (lf 792724803009429512) (lf 5436448841) (lf 5436448841)) (node (lf 140204310323415) (lf 127554489745446) (lf 140204310323415) (lf 140204310323415))) (node (node (lf 114358739894408) (lf 1008922871206674499) (lf 114358739894408) (lf 114358739894408)) (node (lf 106115288719541) (lf 8265105225299742343240) (lf 106115288719541) (lf 106115288719541)) (node (lf 1810587) (lf 8560027918612425900046) (lf 1810587) (lf 1810587)) (node (lf 3490077) (lf 17181376568) (lf 3490077) (lf 3490077))) (node (node (lf 18143619751945) (lf 864776894657396764) (lf 18143619751945) (lf 18143619751945)) (node (lf 35738356228129) (lf 16845766688) (lf 35738356228129) (lf 35738356228129)) (node (lf 1892515) (lf 792724803948953622) (lf 1892515) (lf 1892515)) (lf 3539291)) (node (node (lf 57727112241189) (lf 105565330604086) (lf 57727112241189) (lf 57727112241189)) (node (lf 44535120453641) (lf 16845946950) (lf 44535120453641) (lf 44535120453641)) (node (lf 893029) (lf 1062977062656868384) (lf 893029) (lf 893029)) (lf 13087506460))) (node (node (node (lf 40134926082057) (lf 112161125400620) (lf 40134926082057) (lf 40134926082057)) (node (lf 6936804533563976614036) (lf 1008918473160097836) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 1744981) (lf 7231952413996934955016) (lf 1744981) (lf 1744981)) (node (lf 135256306679992) (lf 1071957878195994680) (lf 135256306679992) (lf 135256306679992))) (node (node (lf 46731190542357) (lf 100065759117336) (lf 46731190542357) (lf 46731190542357)) (node (lf 417835) (lf 16845438984) (lf 417835) (lf 417835)) (node (lf 6241820749) (lf 1153051256509267982) (lf 6241820749) (lf 6241820749)) (node (lf 3359023) (lf 8560226107782356140102) (lf 3359023) (lf 3359023))) (node (node (lf 1269907) (lf 7822284264148849655836) (lf 1269907) (lf 1269907)) (node (lf 1153027620231119024) (lf 1130512369127571492) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 6778560549) (lf 130851950936086) (lf 6778560549) (lf 6778560549)) (lf 3375473)) (node (node (lf 59926403915789) (lf 123158724870216) (lf 59926403915789) (lf 59926403915789)) (node (lf 128107132035209) (lf 15570526312) (lf 128107132035209) (lf 128107132035209)) (node (lf 8523735087) (lf 1071953479344177188) (lf 8523735087) (lf 8523735087)) (lf 954870333855924252)))) (node (node (node (node (lf 1204363) (lf 12886237248) (lf 1204363) (lf 1204363)) (node (lf 105015105872015) (lf 819754091852234792) (lf 105015105872015) (lf 105015105872015)) (node (lf 100344827939109294114947084) (lf 6051162634893771505672) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 16577896691) (lf 1153049058962374692) (lf 16577896691) (lf 16577896691))) (node (node (lf 1155085) (lf 900825489529700416) (lf 1155085) (lf 1155085)) (node (lf 105015777091751) (lf 7896071253637961613364) (lf 105015777091751) (lf 105015777091751)) (node (lf 65426781003847) (lf 8707908112678497615880) (lf 65426781003847) (lf 65426781003847)) (node (lf 9445881521099734106334) (lf 2097328) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 6641530511650192507012) (lf 9371729699350954491928) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 4362575917) (lf 828747553117241358) (lf 4362575917) (lf 4362575917)) (node (lf 15101321431) (lf 91269397528596) (lf 15101321431) (lf 15101321431)) (node (lf 3506497) (lf 17181769832) (lf 3506497) (lf 3506497))) (node (node (lf 1400995) (lf 17046683688) (lf 1400995) (lf 1400995)) (node (lf 112713432342661) (lf 140748629696550) (lf 112713432342661) (lf 112713432342661)) (node (lf 16040927463) (lf 101166881374240) (lf 16040927463) (lf 16040927463)) (lf 3408255))) (node (node (node (lf 13221568645) (lf 15033172035) (lf 13221568645) (lf 13221568645)) (node (lf 16308936883) (lf 954873077803057192) (lf 16308936883) (lf 16308936883)) (node (lf 5436399631) (lf 9127067656) (lf 5436399631) (lf 5436399631)) (node (lf 69826975031351) (lf 101166210285606) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 95667109314694) (lf 1144024269602144328) (lf 95667109314694) (lf 95667109314694)) (node (lf 35737953558581) (lf 8265042165009354391606) (lf 35737953558581) (lf 35737953558581)) (node (lf 778333) (lf 8707691942095406694412) (lf 778333) (lf 778333)) (node (lf 3482023) (lf 8781541992974418231352) (lf 3482023) (lf 3482023))) (node (node (lf 963853893275631750) (lf 10469310492) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 8523358271) (lf 85222217744406) (lf 8523358271) (lf 8523358271)) (node (lf 1153045214564942032) (lf 1153051256911921172) (lf 1153045214564942032) (lf 1153045214564942032)) (lf 3391829)) (node (node (lf 88859811084653856798556166) (lf 116559910174766) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 118210990497927) (lf 1130537659237564472) (lf 118210990497927) (lf 118210990497927)) (node (lf 128108541542600) (lf 13288128544) (lf 128108541542600) (lf 128108541542600)) (lf 900809545872900120))) (node (node (node (lf 4765048839) (lf 112163272884264) (lf 4765048839) (lf 4765048839)) (node (lf 93091568025198314593337364) (lf 954862082686615596) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 14027432137) (lf 8560036922513145774088) (lf 14027432137) (lf 14027432137)) (node (lf 16577896681) (lf 17181229094) (lf 16577896681) (lf 16577896681))) (node (node (lf 114361021595784) (lf 1008923977362178134) (lf 114361021595784) (lf 114361021595784)) (node (lf 12953526455) (lf 8265096220299510841420) (lf 12953526455) (lf 12953526455)) (node (lf 1826971) (lf 7305658328797149446158) (lf 1826971) (lf 1826971)) (node (lf 3260709) (lf 1153052358839484472) (lf 3260709) (lf 3260709))) (node (node (lf 10330428900450345582600) (lf 864776894657429532) (lf 10330428900450345582600) (lf 10330428900450345582600)) (node (lf 1441187619047702560) (lf 1269792) (lf 1441187619047702560) (lf 1441187619047702560)) (node (lf 1990851) (lf 1062946279149895702) (lf 1990851) (lf 1990851)) (lf 3473761)) (node (node (lf 31338833158153) (lf 117659958689846) (lf 31338833158153) (lf 31338833158153)) (node (lf 57729259970569) (lf 1071965573368102982) (lf 57729259970569) (lf 57729259970569)) (node (lf 7315497005) (lf 140753461166112) (lf 7315497005) (lf 7315497005)) (lf 107212853051420))) (node (node (node (lf 79791760605869319544422404) (lf 139648916504620) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 9002857884217955877012) (lf 1008923970718318636) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 64327135043605) (lf 8560117987306438590472) (lf 64327135043605) (lf 64327135043605)) (node (lf 2056435) (lf 13154779204) (lf 2056435) (lf 2056435))) (node (node (lf 86321931657363) (lf 116558433779736) (lf 86321931657363) (lf 86321931657363)) (node (lf 1548459) (lf 1130481581190922252) (lf 1548459) (lf 1548459)) (node (lf 6241755165) (lf 8707538824106122330132) (lf 6241755165) (lf 6241755165)) (node (lf 3424565) (lf 130855172161606) (lf 3424565) (lf 3424565))) (node (node (lf 85837127663781805736280084) (lf 7896107269240841109532) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 581699) (lf 1130533259848810532) (lf 581699) (lf 581699)) (node (lf 15638241445) (lf 1153052356557783062) (lf 15638241445) (lf 15638241445)) (lf 3277173)) (node (node (lf 11068532865973856010252) (lf 123158993305676) (lf 11068532865973856010252) (lf 11068532865973856010252)) (node (lf 1044945627757707400) (lf 15973179502) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 140203773452463) (lf 7305739405685070168100) (lf 140203773452463) (lf 140203773452463)) (lf 1144000075715338268)))) (node (node (node (node (lf 1597587) (lf 13422362691) (lf 1597587) (lf 1597587)) (node (lf 7010555477762724118670) (lf 1008905279020367912) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 130306155323589) (lf 8707529810309797806088) (lf 130306155323589) (lf 130306155323589)) (node (lf 7852679221) (lf 1153052357497307172) (lf 7852679221) (lf 7852679221))) (node (node (lf 9887797121270128132100) (lf 954868685058244672) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 135802102669463) (lf 7822338320538517733428) (lf 135802102669463) (lf 135802102669463)) (node (lf 12618104422856248672278) (lf 1153051256106614792) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 9408965512754617893054) (lf 1071986465498316908) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 7822230220957683957892) (lf 8264952076524132401176) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 4094074909) (lf 10403037198) (lf 4094074909) (lf 4094074909)) (node (lf 53332689952801) (lf 11812372500) (lf 53332689952801) (lf 53332689952801)) (node (lf 3195205) (lf 17181802604) (lf 3195205) (lf 3195205))) (node (node (lf 88255274378863047984037892) (lf 12885426220) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 125908377182341) (lf 2056368) (lf 125908377182341) (lf 125908377182341)) (node (lf 16577847527) (lf 129754184122400) (lf 16577847527) (lf 16577847527)) (lf 3539327))) (node (node (node (lf 11074183301) (lf 17047249022) (lf 11074183301) (lf 11074183301)) (node (lf 8929043885775664726162) (lf 954875276826345512) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 12322920488879407022094) (lf 140746615422984) (lf 12322920488879407022094) (lf 12322920488879407022094)) (node (lf 16577880247) (lf 107763280150566) (lf 16577880247) (lf 16577880247))) (node (node (lf 11879440521) (lf 1008918477656555596) (lf 11879440521) (lf 11879440521)) (node (lf 35737953558553) (lf 8265096208204882935862) (lf 35737953558553) (lf 35737953558553)) (node (lf 778323) (lf 8781713105571002810380) (lf 778323) (lf 778323)) (node (lf 3211529) (lf 114361557975096) (lf 3211529) (lf 3211529))) (node (node (lf 963870385950048390) (lf 100066027552796) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 12953575607) (lf 10066550806) (lf 12953575607) (lf 12953575607)) (node (lf 1892581) (lf 891795194289324054) (lf 1892581) (lf 1892581)) (lf 3408215)) (node (node (lf 127005875364007) (lf 100067638165556) (lf 127005875364007) (lf 127005875364007)) (node (lf 1035937878814244998) (lf 13154607172) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 16040960235) (lf 1062963868517138464) (lf 16040960235) (lf 16040960235)) (lf 918841536568459288))) (node (node (node (lf 13355786375) (lf 123156241842216) (lf 13355786375) (lf 13355786375)) (node (lf 134702322573461) (lf 1008906378532012076) (lf 134702322573461) (lf 134702322573461)) (node (lf 1728595) (lf 882802293115224072) (lf 1728595) (lf 1728595)) (node (lf 16577798329) (lf 9003074048749571244070) (lf 16577798329) (lf 16577798329))) (node (node (lf 12013707411) (lf 6420169582758764707864) (lf 12013707411) (lf 12013707411)) (node (lf 12416622745) (lf 1130480481410842632) (lf 12416622745) (lf 12416622745)) (node (lf 2056395) (lf 1071953477867782158) (lf 2056395) (lf 2056395)) (node (lf 3309863) (lf 114362363281476) (lf 3309863) (lf 3309863))) (node (node (lf 101715094446217) (lf 9371729701549977747484) (lf 101715094446217) (lf 101715094446217)) (node (lf 106115557171377) (lf 138004547862560) (lf 106115557171377) (lf 106115557171377)) (node (lf 7852597349) (lf 101165136543766) (lf 7852597349) (lf 7852597349)) (lf 3162467)) (node (node (lf 10920724715757726105608) (lf 112163071557696) (lf 10920724715757726105608) (lf 10920724715757726105608)) (node (lf 128106595147973) (lf 140754334302278) (lf 128106595147973) (lf 128106595147973)) (node (lf 15906717900) (lf 8560036937906308562980) (lf 15906717900) (lf 15906717900)) (lf 864780749122306076))) (node (node (node (lf 13490004103) (lf 900818892459933748) (lf 13490004103) (lf 13490004103)) (node (lf 65424767508519) (lf 8265006131814288850990) (lf 65424767508519) (lf 65424767508519)) (node (lf 102762974726246480931749908) (lf 107761266884616) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 208914994659388) (lf 1044943977013116998) (lf 208914994659388) (lf 208914994659388))) (node (node (lf 117108525670547) (lf 864774695634141208) (lf 117108525670547) (lf 117108525670547)) (node (lf 1564843) (lf 936833944040112140) (lf 1564843) (lf 1564843)) (node (lf 15101304989) (lf 828743699054985236) (lf 15101304989) (lf 15101304989)) (node (lf 3506487) (lf 1153051260267364422) (lf 3506487) (lf 3506487))) (node (node (lf 846763051944411276) (lf 8265096193911231774748) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 1630403) (lf 828753601303609382) (lf 1630403) (lf 1630403)) (node (lf 16443547845) (lf 11006148640) (lf 16443547845) (lf 16443547845)) (lf 3449251)) (node (node (lf 11142328850567594852366) (lf 139652204838996) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 15772262603) (lf 16846340214) (lf 15772262603) (lf 15772262603)) (node (lf 139654017663150) (lf 1153022670682914852) (lf 139654017663150) (lf 139654017663150)) (lf 360483))))))
set_option maxRecDepth 524288 in
private def p28073 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x16da841c56b08ee188a840c1d104fe1b6c03d507f83ca087a383c7950e0e0bc283ec57100f141ee2a885fca0f309f482d507786fe166c1f383bea0eb06547cb50738c960aba249c1590115123e24784c9092541c632584b0874f0df41d3506f8a060602836c5410bf941ae26c84d3095541a6182821ea0cf0bdc10f506584fa06e212dc26104b60c4203dc19100f5418e2a6854f0041128625084e2a04704bc0b347218c76156a0e3c195038d1ac635887208787192c1e146bf8d7e01ca03dc593204501e62df85dc800301e4000807aa0c30a740e3505f86ea009c1c7505d8b7e17f238fc1e706211afe35f871ea0b706442ca81b8a0b316747ee501389a6109a259c37f07c2404a258c4b109a212ca82bc06b1f6d415623184ae8ebf0df43af50538b2212641da5051853201343b580770d831d4436042b180b6022a157c2af05fa0ac2015c18f0055413e004800502694136002813687770dfc1dd427980ca0efa13ac27905ea09d2825c4fb2093145c2994f9780d63e5a3c1c1070a0612323bdc4550bc51d8629e86390ec21e0c3bd4a5386360c9452950479b5204f60a98d02827304f400881389fb719147ed5045983230f41288c2ca087064c01d81a6a083340c6d481471a851e1e06e81168bc713ec29945df8bc615042ef46f18f1a1bae3ba86ea8533162c2d841af8b0606ba0ffc1ff0f0e1e24378429585320a54188503f868a0aa281ec0dd026d40ee29f85410bf540c62bd84250bc53d1e7a381fe8dcf40c437350398af63e1a81bc0dd023940d62f68ea4a0673a2c74686031d11404617890110f0940c63c48796a05f03fc813502d8d4e14e2815c6a90cd114ee1be84fb09fa0ea229cc53b098e14e2386c2f10e361c32814c28b0f321bee3bf86faa04f140c1ac418582da0612812c4650c31408e13f81b8a0430d041b3501f8b4617f280ec20b0bf91dde1bb805707691db63b68776a03708cc18850198082046235ec1950b46156a038c19102920a1c03881b90c021af2349c6930bfd1afe3c186be976f18043b347238e461e0435e4b35976e092459a501788f240563c587398efe1ce2809c037074d40463ca8706a01f063c7c581a2a01b0cd41a946b38f0e1acc3aa8524a0170c6c33e438d86ea0e32804c7810e45401e6bd8d9d039e3622802c4cf09c210a2801c27f1449067e0c7819e99e7053c0a4815519e51c06190867c805709242b1802b03411b6e16586db0f021c02800c0dd02313fce7f985249fff14041c984289ffb19d428d86510d353f3e19a8fce9ff70c942eb86809ff3149c7f9c35709771d643ad8716883714647f94415882a12ec20d4ff789ce14827fac4f50ba23cea7f9c6750d4a04861a1869c8237046c004812086e3064c01a858104ce06b21b7c37105e60dba7f8c04107453fbe2e284049fcf01a47f34fed8a4e3fae3468fe99e6e1d4a7f3c37f095216941e14fe586921a7a7f1c57507413f862bb85b69fbb06547ee4fdf832a16a40e24fdd8536071a7edc3470d313f660ca859d03893f5e280842c9fab18b43374fd386fe0f8c2cd83c09fa308cc1554fcf86360d5a381c6d50e053f3600b81368d3f19d434f47058eda1c120e0c19503811de623184e2884715ec21183a88d631ac43bc4fcb8b06010c1d24fc98ea21c8236ac7830da93f1e1f18fc58b363efa7e1c0df062102560b880949f83081c1008310877b0dfc1de4fbf86fe0efa7dec5a904413ede1bf8fb69f77005c09f4f45802e04d2399cf450e653ee62df85f89f6f16a41df4fb58b4e071a0e4c19503913ece07181349f63037409a4faf88aa14ca397c72f0f2a1d4a7d6c11101fe00827d5c0fb021600820c1c50303053ea6280848a9f4f0dfc1e14fa59f22149a7d1c37f0b520f0a7c7c16d1f1d3e860ca85a903913e7e195836c9f1b05b47c64f9d8f2a1cba7cdc4fd08513e663c1871e9f2f16a40e3473d8f2a1cf27cac6c90ea91ade35b87329f271e243734f919e721d523a2c75b0e891ad635a87408dff1d143ad86fe9f1f14147c6c32b03093e2e39087510db11a6633a86989f1306746f54f878b7e176a3c9c7930c1d3e1637b877f0f153e0e2a585510bf13e0629f85410bf13dfe35c878e9efb1e1c2e986b30ee2184a7bdc5ed1ee63de630887938f261e543b74115822a0e742494f779eb2174c3c6860f0ee71adc3b94f5986463d627bacf370f093dce28a85ed0d0d3dc616d8f329edf0acc18282289edb065c0cc83109e6317b47984f6b9ea60d527b4c7130d931e243644f679ea60d4a37ac7890de93d961c0838309c53d8e230847c9ec3118424f4f5f81d2186c2464f5d86fe168403483be9eb7174c0fa4f5989f23d5e2e986809eab05ac27c81769ea73ce43894f51928623cc4e18f4f865a04141ac4f4d830a0604196811c9e9713e433f4f49821a05a23afc57f074d18063c086da8bff17fc2a486008e331e7c1a986bb8d761c62356c6ad0ebe14f27a3cf430d193d163ba879a9e871e6c379c7750de53d063b786ef8f2a1bba79fc0dd00413cf6231848c9e77183c34087711e731e243c34f378f2a1e4a79ac2f505553cce19483669e630cdc28a868d06ae1b3e3c987950e211ae635c86ce9e5f112c1adc50d0a4d060e0b6810703050d660b6818285cb0d6c17283589e5b05ac2768319031605da295c3ff084d14a629584b70a51) (q (ReplayFast.packedGroup 6 0x463e2e88410a2bb0c848ae867ea31b15fc1d2518b8b46070a8c4c4ff06b1461e28c8532a30b119c0735183839a38a239dc6d10e7546062f6868ca2ff15f40d6517d820a09ca8bdc463095945e630d8272851306cc1445177a18e10b28bac5ef0f2545ce170836e8dfb016405b46f38de61bf28b8c78f0e9a14828b7c3430d460db23c9c7930d1933462cf8cd0a2db0cfc16b8366a2d7250c4ee818711e545a62e889e8a2cf174c7ac91658de207c2178c23103660bc437981fca2c70cfc16b836aa2c30cf44d945a58b4a0eea399c733087917ce2f9868ca2bf03b40bb515d9f0a095a8adc09702f545563539154a2b33dd47a5515782260d628aac2dd06dd454e39c8478a2a308ac1a0836ca29f18dc345514d8d4e45128a5c4d10911452628b8534a28f0c74277809d01ea05ea8a2c4fb0a69450e2ce81c28e8b1d143ce51418b4a0efa89fc72d0f1d44f63c6872b082d3cce19f82cf1e6544ee16b836ea27300fc0d3513785ae420289ac577035144ce27f8f8ca26306a40d3853f000a0712897c4ff030944b603483bc85ab0cfc16a836aa2570d1484c8228a253056481e51278aee449601a81aaa17b0f9c85e42cba206092c1654f3f80c23cfa891c595036d448628c869aa1a7019484f471b88ee434a36dc71b04fa1b6a3c4c0630f11447e38386e503e941ee2a5907aa23b00ec0d5511b8b0206a2886c583221944663608074a21700fc88551178b06010c0d55115807e160413681aca2271cfc24d5111807a0e8a253c4a71f4d443e2c18043075101de0138076a21b010c1d343e98aea0fa4210475f80821d7a210c03d08411c8e2ba8722a21715dc884c2650359440e1259102a20f01a47e251058ade0e32880c59b2201440e2b681a08e0708cc15642cb8e060b2a880c3e304f143fe2cd85b68e470f7c1d240738e4601ca87ac02f079243d40d050fd84660d1415650fb898e12ba87cc12901cd43de02d815d011543d636a8769053143ce2688532a1e315dc0d550ef806a069a83bc05f20ed43b608290eb865a10c62828358885710ac26584308f13086c3c450e9867e0da2873c5250e121d52872c23304dd438e2d381c4a1c3079c2ad50df890e0ea286ac5490bb1430e32d8538a183165c82e4e0389a2122a667cccd21aa430c66783e71c05333e6678ccca0cb0d1c1884ccf999e4302668cf830ca5333e02f8e0921be333c30390dd19a1014e0299064a1bf017c70484391f4e168470750dd8b423e9a86dc4fb0915436627e84268203040407350d78abe16c286ac4371c11434e2b5838ea1a300dc867c575074943361958358a19708e40734f4d9e9a3792864c48b09b210a2863c4d30a65431602e8794a187333485f90c19c1210dc701475f890e1d7a85fc05f077942f602f8774a177100404a4b6f96da2dbc2714f6f868a3dba6a6c27d04fe353236fc6af0dbd42e62b885b69e6b3cd41b446178ce6185c33850b78af60e9285ac345055542ce2cb85b70d423e02858cf81210942be0508020a1031a9c1b7507989fe0cb40c250538d4214e2828c4ff03013d6e268848c9e9b37ac0e98dd88f2b082c3c4c5a303891e06330836e8eff16a41e047758b360f023b2c4ed0a4901c602480708ec70f44828475b82da3d3203dc58d00f51d6602590808ea30c947ad442186fa10823a7c37720a51c6e02b9078827b055409e41158a0204520bbc16b02ed068e0c781a28343063c0d0417982d605e20bdc16b02f50e461ba8390837706440dd43b586ee0ed20dbc191036d1b4638d86d08e171d6c385474d8eb61d62396c75b0e591abe3a886ae8e571dd439546e38eea1b8a37bc77f0ded1c263c487088d571e2435547478f2a1d1a001c781000514f63b2853c8e971d8c29e44c58e9e13123a4c74b09891d1e3a384c48e171d3426247098e921312178c70b05e11aae38482f080071aac00146af8d5e000a2a8c5510bb541be0b6906ea15b16841dd505b80ae416a13cc37f04f106be0c981aea04b19dc8124fef87023fba015c1d900553fc61be8ff0824319d4090442386fa108a7f1c37d1fc53f760338fdca15716747f040e782de039a30cc6770c3107ae0cb81ea8d2f19d434b469b8cea1a6a34ec6750d3907160ca81c4838706540e14405870210120bfc16d02fd06060b68180835b064c0d641a9832606a20d5c19303550e8e1be83a287530df41d445c98cf217221e0c37f078108fe0cc823e834f064c0d34f4b864e3d2a1d2c37d07490e861be83a09f6b019c7da44a98b4a12a282cc06720b13ff61a38ffc9f4301ac7d04fcb86fa3f2a210c421074942a618282ff05552ede010854d038906e62c68191176e06e212fc25f0621429e02e819504120712852c05f1f4d428e2d28fbe87870dfc1e150a180be427e2d08fbea13b168c2fc470f80ba4182370c70f0dc141960e99064a1371324255509985220c4284bc51b1fc93fb62878fec8e8313143a0849e80f7074c03d8bb7976e16c27dac195054e3ed284ac195053a169c0e15061832a418239bc7890e6d424e7b48350a12301ac7d1438f86ea0e3a847c191037141960c8858d20c93e5e0ca8f968e831d043bf874a9f2f0a6c7cb508d80ca3e9a845c47b0e6e1e243aa8520a0c3169c83044a58b82138a250c4a5094112a61bf806909520f02844c5010919421e2cd83bf86fe017c1df50858b2e) (ReplayFast.packedGroup 6 0x133c26e807f18022c6c7048b6f16962dd41e686f896372e1c5a686f9163649740e783cd17052d6e5f781cf17112d365a681cf16b52e1e5c381cf17c930063338c00a503167c2fe527f8ae216dc93ec5490bb549ee0658b9ca4f305d446d4bd196e2073c5f74b6d97a2073c5b640718b2601c293bc16f02e206540358020a4e708249394075839a01d293ac005016d49ce0b88063016d49c627c83270d0149be1f5805f24bd2c6e59183cd163549b60b781710df20214044802124d705b4934d2690fbe1e940c687f2a4d3205c933c1870f4d3f7e0358fdea4cb07c4375871497af10e421b8bd6a4c74184257524f802600542cb924ea4a316fc2d18301060e15c492886bd0c7e0ab2930c6430955497e5df8bef07922f3291ac5450a8e00821f5c57b006e0fac91a525d886e2f42917c035245d496e2ce90b8a4b302242db525785b204bc32582ac9ec703c47b1525582de05c41be80370041494e21b8b0ea4a30654927c571060e13742df855b0cca197c30c4b9397262e0c21d8b10a49b12ec797524b8e362cc2924c5710bba15242db52478df22d5a922c5710bb5490e2cb85f8a4832bb45df83cb179948fe1eb8bbe9f7b0c2c1808171016e3ef413c523d80821e1a91dc04d076948e62df86bca46f0df41bf83f68e9f0a6c09f8f97095501ce039874ea46b107c1d2506382de05c4831523387de16da50bc27f142d403e807838ca4630a6c827522f82de05c40d581930a8a0082133c267035148b604e8178a45715ec2bc8488a45319e42e284e2a44f13b48af4eef83ca08923a1c37d0702109a35bc4e923950b9e1fd83f30b363e9a0fbc6b70e8507ce0fb82e703e53b8628789e6990f3b8464383cb1ddd31c61e383d518e13d8e27886210d0640547b152258b821012911c10504e9488618b91d89f0b312c70a81d51bc109667c28258a43f186c23e521d88ba035290dc349044f190c28d869a8447089c17f8222a433041c83751f3865a47ca7fdc4e922e23fea90bc097019d47de32891f6a42b041c2455213825a059a908c5d50f25483e2ea920d888a1e4a905c5190d420d2434e520989fe3d3a367c6cf0d15481e0558180a40b169c0e1520381ee480623580e6a3cb0b848f251ff8d4e14d28fec063038147ee0f185d523f302740fa51c9a3921e2a8fbc12f0559048628d8120a3eb0d041158366a3e704140bf51f18afa06aa8f7c4f90ba64784340517981d245e27b8c3411ee1475e19191470c421b443c891d6a3db13d4340511f83c6447a8f5c29b00ce3ec28f4c32906d51b9638386e503e1477e16e836aa3b7019c0e051b19bea3a8c8b0c57d0351409e0ce81e322cd3d46322869a91e713ec8a446f993423d444ee916123b60ad42e9832505ae0b844e8898d11e608c40ce902704a61be437b86eb0f1646c40fb502781d203b4078894313d60cac81351dd882e130429051db85ba270a8d8c6811eb2025c2758943226627ba8b0c9a10ba60c947a889dd22c20dbc8d8836706620d041a189f123b61e5c79c86811eb2477c4a151db936617bc346850f23b546c67a889dd13420c9419583291286270c7ac87851e6e46c44f8898d033a47748b351e79eb21e1479b91e3867646f28d8cf5113ba4584351836ea2c33d444ee916113e20d0c4c689a10ba60c948f1878d0dd646c41b58329138606740f881e3045626ca8d8cf5113ba45848d851e586560daa8f1c3430ba60c943408f5909d6250c4f7832b0d4a0daa8b0c98d1342174c1928f5113ba08ac4d991610bde47843408f5912860cac8ef51e183c61e143c686ef0dd61dcc0fe81f1039e182a8efc4e509ea061405589e8a3bb0bac8de51db8d4e27ba7c7c0ab1f1d3dc61158f70a3b3078c0fa51d78bae13d434151bf8ba61e4a8b5c5190d4214d28b4c4f51ff53d468df89ef0316250c8b5814113420c5c4c691d713d6140c0838f510302067404b80ab13d245a42758ffb0de207da8ebc9a113de26344a18141062e139c2e986810f161e4437b86bb23ae270c7a88105065a0b7c282817f02d227a42ef80c7018a114474551d7862e0b0c0ce862106a60ba412a51d58cba12c212bc35305d2095a8e9c78f23a31d348e7c44b0a414736074847aa3970ff420b51bf934246fc27e89e909fe250c04e85d709ca0c5c7fd878d0f221bac3b986bb0ea226340fb82eb06a607642228612a37f26848df91cb088211644f485d50f2647328e5d1bf22d626848e591cd8d4227c28e5c33702820c5c8de87971e7214cc26885d31eb219f44a18f510c3618843c189eaa37f268429c844108b227a42ea879313e246ee28c85348f270cdc2f685150f2545ae1a6916b11e606344f789a1237e27c419b83170ba646ec34091c5a38a1e128ddc33709ea27a4055912f065a270c16283530e223cdc8dd51bf89fe1a8428c83170a6e110422c89e9237e3fd28e4c73908f9471e1a98711238b3cdc8de51c3837a40fa8e0c3370d1546fe2f285f10d3a0d244d951bd8a2a46028ddc45909fa14cc2849180a3730b8484051b78f3a1d348dac4430a4146ce19086210cfd1d163a2849ea3631a8c4f851af8bde3fd28d6c06902cd46ae22c84fd0a6546a61618352a34f10a48d2c57b074d468e1189192a3430d4c8cfcf530d0146762f68792a337136421651998d02465e89f8410a32b0ff420851938c4245728c8c10d0919))) (q (q (ReplayFast.packedGroup 6 0x43c01051799ed20d5a3a5c5010e9545d613a9117091d459e19a89baa2bf025c91051578a7e41b28a7c5a32253019c0e2512383660af4710430b860a0bdc1858fa2a20b0c1417b8270a1ff03e401050f5846e1862870c5b520c11ac6358871aa1bf09c413990d1807e06aa853c87310ea156a852c5d314dd25ee27a84f912f5425e3219096a10708d4010506391260af443050618c5619ba5dfc50107262efc24450058c3609da7dec2211ec608927dbc1e504513e9601e83fa9f473db487083109ed70ccc4ec403b807643c27b1c063038d3d5e7b482e4982300f41d44c018ba237525fdc3fb214a0fc23b6c05d03811d2e1c984268c47188c3b6874a97ef174c6cf4bef89e23d5a5f2c31b17612f762fb855a97af0ccc7b54bd19e9603a430d848e979b1bac9104b41865a2d025dfc4d9084d2ec62e891ec975f04342474bab85920b925cbc55b171a06fc1554b938ba637525c6c63f0c92156a376c72d0dd92e261968358970f0cf48ba4b7f864e459a5bdc0c31f7915be2b790f496eb0cf42f94b71868e47da5b7c3211ec52db623192148d6f110c35b4b698312489a5b1c32d22f92d6e18f915e89ef0c8c27b4b2986762ca2588c32716212d3601791049697015c8914b4989e246ca38dc02d0e35129e2d084a6968f056c8f54b4580b644a25a0c50322ad1c067b3870083070cac0c14b0f8afe2c3a3bfc3ed21a106be035877e8087010c0d74b3d89d2114429344f789ee48b259dc4f7212648b259cc50f0896467259bc32709f21b2479c817722f23d2a598c4f101de0c9c0bb4b298a26453a591c519068e1a6a58fc62d09192c1605592189607191415647658a161d92383c44b163d130e5828b0309c50a1679b868d0d12130c1428706963f06342944b1b8a4a3fa434544c587fa13bc2624b178c5a4642588c4f902f11c862828184851f1904390428d851e0ba41464b0f8082437a585c05b01ba056409d4aff8b7e2bc62d085f895db107c2ef4ae784fa06e2572c061016d1afe2b786be8e9f04fc0b246bf805e1afa0cfc02f0ade067a35fc38d1f16067a1e1c18b11b50c0600280ae853f3e94340402380462e72133c03b23e1008e5f9802304ce0f0c35f829f15c6199c18046bf8ae249f48f88047007642e42ef845720090f8e2df924487870f0c5fb859d0f2a082c00a806724a2070a1e1d25b24e60f0c8f8803b008e177c80283e3163e10ec5e643c38b3a49cc13386bf0cbe1d3c03583c320e91d3e27084d7099e137457246bfa4b649cc27084d7099e137435f8b0f0e9e2c3c1f184391c111afe26b859d24b649cc13384dd03ae1afc1bf806b20ea0f8c7d39277095e04bc9188b1708722eba35fc26703ae49cc35f866717ba099c93981d70d7e199c21d8b2895cb1afc0eb8b0f0e9f10ec5b746bf962e10ec5d54267853e2bb2023c04323e1008e5f9829f00462bb45f781d51711008e5f98ae70afa2b9413391f1008600fc011829f0e9e49cc5768b41163e011c5f78bbf16622fec91f81450d7e492a573c29f15da2b9c5f7474f82de135c26e80671f6a1d3a573c1db16e12b9614f8aed17de07745d84ae395fe2b8c57281cb15cd0c065bd81cd172d0be618082f915e11ac6358908295ff2bfc0eb81d116c52bfe5bf81cd16d10c061808b8d039a2dd2180c1d503b62d8a17ccae5039e2b8a14fcb57053e1be417c925b032a017492a8fb724bd0be65c48b0b03960c0214fcb0b17060a7c5c481cb16e10a7e5ce805d078a2d5c14f84d7099e032c57f429f853e0be2585c29f17610be602e82f923ea021483181c495ff14cc936816d060f206c3e7818b10710c065c18b70853f135c26e829f02ba0c04183819520c249542578aff01121dfc5b64aff8b3a0b640e3430786020a7c18380890106418c85c4307860248bc58d4301853e0574040805900ba017c1808aff060e1be257fcb4d17062d2a183c29f02ba020402c805d00be0c04002815f099e1374937925f164646941b8848c8603135c26e84ad06020c1c927865f05662bfc5c98bcd16163044143849913ad2c2e21d8b1e95ff2c2c5888b3c853f2e745c18b71053e2bfc02c805d00be016c5858b39167a073c5a2924f162310ec5a3429f95fe0a7c5888b3716762d2414d8b5a9693135c26e8b45039e498c59c4b3b82de135c26e8135168a073c59c906120ea12d259bc16f026e2d140e78b391f46065492a8b3b218a2d1c59e83c90df22d248538b36969302148314b3788762c2a588c16f0cbe2c4409b866716910a7e5c18aff02de2cdc02d8137026a0a7c14d8b4b16222d325c1c03523e12c4626b84dd16222e1c2554b1189ae13741f384aa95ff2c445ab8b9d15fe032c597c4d7099e14ca57fc031173a00cc01b84e1099e021437c80cb08522e0c5e88b2f028605b493c8afe97a323ec22688f4970f15c487f4b8382862cc25b6d25f248d2c6e5e88b889623048c27084cf24f647c45ce80bf1636022c062906317062c445b684290bba05bc0b8923496db135c26784dd07da49541f084ad0a660654667926b16992c4609184d709ba08ac0e28b6d0bbe40141f084ad199e41745c38bd716212e0e0b781710aa615540104b6d89c2133c1f684290bbd2c8e5f28b87162210dc5b68b8296232c8c0e78b1097cb135c27084cf09ba38249298b6e9637017c02e8b9d017e47c493d84e109ae) (ReplayFast.packedGroup 6 0x734631536385be05a29b0c9a70bae27d29afc0a90041040611a8100a1f308d487c4dab9b5635f2913c98b031624da87fc18b0f954196179869e9c73489c7614dfb9dda3c041e88c849bbf277c0c5894487870f0c478818912810f0e0c683c29bb715ec1d04c118af6304263bc03321fe022a624c67504664192622c50b0a4931066248c77188a073c0ed8c4098ef31240ee81d31881311662281d51bb531266248c770396075c6204c779c72073463b4c499bf6377c0e88c489c9f393c9af81cf03b631529afcc4703aa3772727ce0b19160734727535da6ba388471481dd189d4d769ae8c6503a631729aec1d503a239aa9adc1cb1af5420e196816d1eda420c188535980be03529abcf5305c94a9618d92a524a91c860558720996332c40f78de885130ce414453559cd2318c0a98d1ea6a7355463181451a3d4d460088005023d4a76312929ca69f13dc7b492b08dcf47643738b74a69b0cdc50242f186760c7417841fd83c607f29a5c19d1a1d47be2f7832323dd4d2688b9161208610aa9a3cfab02d14d160ce8df4a687175404e81f2a6832dd47bacf7517614b8627c92e11eb14cfe09581bd055d4cf6821913902fd4cee4e59339935206744ca42a385463f0299bc5d316dd4b2e96589d896db140c5b653358a060612999c06703914cc613e8d5aa65f010c0d6857d084d4b2e96588faa5c74b8c5138a1f056e28c2996c5030915308631080f518414cae32f9006a0db165c836532983963822944d2891b514c9e11f8310a64b0674518532382d6252a056c505020602b28d8c19d23614c8638c8b28a63f3d4c806530fa5163d62386c0ed261d07b618e81ed0496090c386531d833a35ea1b4c33f06d10bc62f781e305e102b60568180a6371c4498ccf3725b51aae18d8680848f3e4c355824703e142962e890a49eaf0b147ab8b5aa62f15f42ec53158c864152145c2bb05154c4e3289054a05308c412a446d88da1862347c33b0d1e18dc0929028a623122c246862907494bfe2a785550bf1457631084f101e24572347c5130d1d3d567aa8f4b01d24bfa987c0f112fd4c361908bb0a6174bac7bf8b48a6130b148498b5aa5e34bc4389436985ae0da2546c5ed0be22a3297dc12525f54c1e11c82ac8dbf0ddc36f5253868e494a982c59b0ab54c0e17a82aca6033cdc5ba46df80ae1b7c5a552ff8c363cf279ac33f0d46191479a52fd856e2762978c32725e14bee19d863720522ca2386c70d0f2219f297cc23b0c4a409297bc20121514bd601a81aca5e7192c09790731fbe12c2978c6c91e723d541268f4aa5df18a43128bdca5db16747b152eb863e13cc07a8176a32713e407a9192a5d3458473652e78066045a972d20523161a7a971d2e315260b0c55852e385720af454c52e18f1e1ae45ad529d8c52156a62bc4f9064e315c5884daba53a36aa96fc4d308514b761c1837d09114b6e19b91bca5b30c5c0f84bdd8bea2f720fac31703e94b5e0028118a5ab09cc01f8270a5a7140421784d9092144fe196913ea55b4af401a826ea27f041495691f2882b105489f9168a4bb49745588927058228c2968c54d0b3e3edc01052cf8f0a3d2a052c1e5014a42ea1a8c33306a14b362bb857304e94b2e0928a00a593118c963c3931f514b162bc85da834b043c0d28274a587065c0ca8220a5831bc433e52bf8a361a7a95ec26f255606aa95dc57d0bb51a3e31b868ea57308cc3158627172d1c7e33c871ea56f118c2808393091130e661c8067043d4ad62808f3c9873089410f8c2f8b46071a3bcc5010ef130b661c8c2f039e30b2959c46b09c54ac618b8356917f22fc4618020a55f144c31b8b2908c204943a241138c5a140c08952ada5564474137523f8c3648fa7a8c3471ea14aae137858104e507861388311033607840f8411382263cf294bc033023146768ce81f48ddf4a5c3404285867a1bbc14252a9866e0d5a953c79723794a967a98356a5473d4c7a5529f8a02109a94bc4b70d194a360ec8e2898af1b449464c51867a2812620cc511882076462b42a98552438c156518389e64a7a6f5d2971bd6460c6325297a52e07540ed8dd8a54313cc18c929f81de05da94ec1cf1b154a6e02c805d043d470e09591c2a53331b471981cd1be94a5e62181cf189d4a562a685530bf14a4e2d185faa5230c9c7aa50f588d218f431390f4a51f17b46eb4c8187923202154c23305514a0e04b9282a51b1e44341528b8f0a3cdc594467ba02a19ea64cc05b0269316e64c8c5aa5134a240eb81d11af14a2661781cb1859097612e8310a50f38f462d81d71bc54a160ec8d78a5071ae4588527b9d9e35c40a68c948df708cc32282aa851b1bec1465279a316481434c5277844a087c2d1927380ba071a937ce931d1e180c748526d878a16c2935d2051f42070403384b0993331340e78c98a4c70ccc15f8354a4bf0c64798500581d2401292ed25d05920afc513525d924a0af44825255863619fa929c6510d3d49462898b74821b18b40868274a49f167c329524b8bee3f92923c5970ab548fe0cd82708be714542f95235a0ea12c2918c12d076e12c2917c4c909b210ba916c1992105489e2078eaaa4433dfc5884285850a07f28fbc5d303c607c28bcd1791ea947b62318782a3d73ce434051b389f20c9c0bb8f7f1e95467637586cca3231854358517d81fa)) (q (ReplayFast.packedGroup 6 0x10ec141868e9d6301f458bcd79078a2c5c1be85450a9a25642db8bf09caf2f0c1e38be6962f0c3426f8e57162e031c06080949caf00d41e2808b05f60c2426d81930042069c63b80e702ba4ab236fc1910dbd2c5e1e28035011635e426684db1cae010c58b910c925b2f3c5f883cd1259395e5e08bcf078e2f8a6bccd711af2395c4a885a117f2180c0238bf49caf2ad45e3860315a22f126bccd7107ae0f4c5778be301962e7a6b8cbf1189b064c2bb8c4c80ef01240a680768db3185436c4ce787921c6a626c6790cee0dfc9824bc9842217fa5dcc67525292bc6207838c95a319e495d4ab58cf22ace33a8af080ef0f5c03b4a918c0217c45a54a6197e20f445774a3d95de2f3c1e58bc094730f0c47d8a2593ca061c4a549778c8e12aa4b4c969079a0f4c5dc496997920f245dd4959979e0f245e049518cf219dc0c9837d0b06156a496cbf507d62f8a495cfef09c5248e22885d1053d24362b083c905311dde195817e8db3093435846cf985a076c0ea8d788d9b0c942e9829e8d7f03bc0c492911f2a1d92249c05b0066124a32bc6571df10e461e281a107211a2694381d10396313232bcc9507963ba2165c1cb059501d60128074872316642db41b58b2a1dda0d0c1a3036a068432d8ef88343196c2ba81a103463ba41e38e9701963c220d1c5750cb63ba432d8c950cb6197c2da81a11d9e068c2bb8657004e0f2c70993c11e460b2c13d8d70834715dc32f865b080e196c32b85710aea3ba41ba85e90aee15742cc8e131e463c7c0c781cb005e092c2e885cd0ba63a5c72b81a3218a49cc36986d91e42192c7e490bd07223be430e858f8b1e1ab230fc3ad190517a632f865b1d9d06d62da9086834306842ba85710aee16d42ae865f0cae196c2d686cd13ba1b3c0da8a1b12b20af454841b58d9e196c32b865f0b6a15dc2b885750342277418d855d0c621afc16181b51d623b647698dff066e0dd430f85d10b9a063c8d48b4d0e221c7479b86ad0bd21a2235fca25056e3ac47698dff0ba2174c35f41b58d9e196c2cc86570cbe16d42bb85710aea06844ee855d058639cc7588ed91da637fc1ba861f0ba217340c78b4d0e3a1ab44918e3d036a243424a897692473d8c83a920519ce3af4105843b1dad24360e6859518f642f475e49018bd21ab2367c5b50c8a192c0d089dd0c6227c437c86cf13d91b3636693cd14c11b36120855d0c621b344ac896912020b24491864b0c8a08cc495892d04e20cdc289890d065a1a2c2e988e10f2e3ce493849018c622404512864b0c8a08cc51c8a3d04e21b3c196818712a125a615e82bf120125667588ed31bfe17442e9802f201d1b3613a80e92706488c366833312b21be418d917892b3254415e8ece8d9b1b344b48f1f0ba625642758f2d031629b63648a698eaa3cba4bbc9770c9619145684977956a190c55c49699e3e174c53546cd8c621b34325864315723c7c2e88ab3277611047bd46cd8d9a2ad44bb864509f22b4437c8337276629a2366ca6d0c8a14644b4869d0bca1b3437c92908d9b0c6c36686d10ee61e443088bb108824eec5594a6d8c621be43678a6d279b174c78f46cf866e144c36792a8a79713f48b54d719df212a483a8d7104fa395a9e4c4fb0911314e0e58c52a78f06741638de4a66b0cac99a53c589b2132c24453c38a2e45ea9dfd3bf189631e40e58c58a77f4efc0eb81d11bc14efe6fe81cd1c754b5e0eb8dec9f1711649dd4d3380ba0712382ced31c3a072c73046d781960dba203cecf0dae384a0d0c1a10cb615dc32f8ecf1c26072c72b8e97080e1b5e0eb8c94880f017411590e2859b004496b41a18cb6195c32f85b50aee15c42ba93bf0aba101c7748f231f1611bc774862108ee3b3c7098407069a00bc0d086d70db21c147e48b4d059a050469993c1192a00cc04580111f1e04629e0c3cb029a3be42548d709f17384c7918ecf005e440c7c58390a77f263c9dec5d11e3d4ee627d93b8a77713f48098530a773122426885348e030c542e98700a76f13ec79e53b589f214847c88f4a894b48ac2ec867909494bee11892faa7670c6c2e9919f25614ec615b8352a75f067470453ad8b360eea9d5c5b307e147265a4862123914ea60318fd8a74f069c0d480050a7e071a37dc2d30df54856281921496f7434c5bd497b89d625ea2f9c33d0be52da618f8b6888db08f423644a780d2129a59dc32316750a7e275829ea74b1f3c0c487aaa747239c0c489369fd7143c7f58524a74331fc1e98c8aa73f23bc0c4893ea73b09c43af826ea7370c9433f5399825e41c29cbc50f132d4e564e78b2913cd43fe87f8816a3d70c6c8f5410d85be0432180c00f06012ede0ca8bb6a1f303e487c53939036062c3e753918a1e142c501538f9efe45a29c6c06720794e2e01e83a49823109460853899f6a12aa9c3c6811e720cdc3898352a6e74dc463f937319150f0629f83c0a70b1364265848ca7070bf41798270a70304140b4537f8a1e0cdc7fc537d89760b929bdc0e102313fb619b8feca0430ca4810410188ce04029bcc467027d4dde1eb8edea6e34dc477283cb1de54dd69b88c7f26e70f24641537187a20f5c76e536f83ae37a2954c31b255143e623590f8a6db3f2c1d08ff10afe09d22b9c5730aee09c29b5c575074d4da619b92a4a6cf3e4433f4b1b8a1e2c6a9b2cde91c4e) (ReplayFast.packedGroup 6 0x3c322dfc22b1e65109e1ad8821064e154c2a68545003e005400685570036109c22b88bf17621e3c35c84f7214d109e1ad846f0906154c2a285c3084e17642e88f028afb0dfc1c1926086b7120c27c835b0b7e15f4410837d0eaa1b2479c8b1124e2025c2e5878988ae10aa2dfc4a50b7e1d543648f391622103c93845bf890613e41ad457d890613e42be85270a121e222bec4a506fa1d542be85bf11751e261bf83830a4e142c28788bd24c223223b1c50125b91d66230882c8907120c41046cb8d961ce423d474186520db22e1c8d1084e230a248c33706a9120e22584410d62120c2e184fd0921170e2a985450bb205cc00f800d0ace046419385c30da21e445d888bb0f7e1af60778d028b872c4404b86bd1662170c3df46bd8b8622ea241c4410aa6151400f8015001a0df400d87c50d7a176445f84830ba23b9a35ec5530a9a15142ab842711a22cc436887911eb2429a358c44106fa0dfc319c08907e5170e241837d0b8610346d945c386fa32a22dfc6c91e722f4494844838816102424145819efe49c22bec6c91e724a4423b8f4a8acf0df41c184fb09de122c30d80e9236513be1be83832791131636884c4896b19d428c8f64894b0df46d8449187020df43a184290b96121604b8483a44249c2213c38106fa0e0c2808489253e10a430d85cb012e315a1c7c0311f490e3674a84991aa90a5e14b9098871716fc2e18224871314fc86a407381e203b44a94049809201ca141c3250ba613ac3404265830e239a0fdcdc31b7a0f346db41b9a44e26520dacd9d03b2365a03dce8903b2399a02cc41f0af20e842428483094a14b422e4055805e0e3a026c3e1217d00d61698fd4805b14cc3544029a22e01340148c4d006a110421386790cea01545ea86050059013601a8029009a2f4c03d860917a901360268bf100b201ec33c8ab3181901ee01a8441084e015202cc607006901365f88609006b00a45f1804d00b201ec5e9803515e501ee626912715d101660268029036a2f4c02c866717bd0166014875900b23f845d68303061216642ce8bdb00f62e120dacd71009b01340148bce809b254455a8bf8806b01641f280cb096900b69218bd8805306d433c8675005a490c0168029174219d45e4804c805300b40dc8b0d006a109c02a80290c122e440ea8af5017e09920dcc035084e01543048ba480ef19e418683030cea17e42ff85a3043d013621b8b24805b10d45fc4029806a00a42138679005a4c5c5e2402d806a00a45dd802d0c122f0a016c577006a00a45dd86790cee064c3028bc70b2e2ee42ad4029806a109c02c86790cee064c14180290aee06d420481b9146900a6141804d01d200d421384cd09b600a42c08491005a18245f5847700ed00b65f38c09081211dc51f40298506159c026802d006a109c1bb80590cf219dc33a819300522f9c204885710aa290c1c685cd0ab61c7430285870c02301c35686bd0b3e2e3c605863320b500a614186090506159c01a8059223a2c040fd8028850700d4213805517e907ee7cc87691219013626684db16664454244804c8373215c0fd404d809a06d601a8be280ef174451f402980522bc202ac679262d01365998035084e19e40da8409009a15dc2ec8bf4809b102c204805900ee06e451b8389071601541418b0715be013448691190ed50a0e1338bb5180a2bd43b18b5e80ab016424986f900aa099c5af405595fa2c1c02a8af8837300d41d583f080ab0154573843503722bec3c48b0884cb10dc59341b9886e2bda03bd115006a0eac02c8ad104ca15f403b8c0e836b00d4213885700b228d41d586790cee064c1f8857703f501de1f88560806b016401a86b112d20a0c5e08bb317fe01dc0ee81d303722bba03bcbb317fe2b742af858b21ae1da43b3876b1f32180480486c119ce01dc5998aef036a06e65c5805d0b4e438c33c86750bf22fe421d8b2104122e7a0dac05700a606e40da8b4304f6125458540778b16009c82f807724760e34230851107fa13bc3a04969806a2ffc5fe865518051ac601a8bff0cba300a2b0ca370c42286a01ac03500b20dc637c8b5885070a0c5f8407b85560744801403592d20a0c1d580590cea2fc45e08bf907ee00d403d837117fa18547c08ad1035a2ccc12086b080f7158402c86790cea2ecc03d909d171501ee02b807a961b19e433a820b25252b4601f91088ec7077401381550ec525a61418bf112a3180c5688bf485070a0c3acc5770cf219dc0c985b30ab600340d542838506030c02c84b58df22d3a141c577210a016437c8b6108762c320fdc5b30ab501660fd84b512a216642ce804304820f1488680590506442c5ff8aef0d1f2d645d98b8b02aa1d6225ac0591af228f2213c4df099a10a413384268507133426d8b1e83f707ec02c8d7914c22f4a0fdcd7900b22bbc1e88bce80b32c5c02c8d79078a07ec1419117096a15dc842868f078e2c7421d8be88d1f2c6421d8bc6896b25a472b428383f635e489285770b0625a45e941fb9af2032c5cd81fb0792445c5cc41fb9af22c5c02c805d00b63ac4065801516862e6c33c8677032607ec5c78b130aee156c2cb843b172907ee58a86790cee064c14181fb17422e9c2bb924685072e6c181830d043e23ac5d08b4f029619d418184d5137a19e433b830909b6064c2bb855b0b320acc25a89af1372)))) (q (q (q (ReplayFast.packedGroup 6 0x4cb242dc2cf21d11f8619487e0909b141490347f584660d1c58147ef86423d9c5a447e9811205a23f2cf6902ed1f8611982cf04e51f6e18d92628fa714343b1c4431ff51d6616e91e88e9f0cf47f546b3987e07346ca46b18d6607ec35888a709d61d3c1be838306b61f8490a88a316921e3c3a68f2f114d1ac63a7824103f61514006855706fa0e0c0d686b110c20d6c3fa921511a218bc3108d85033a21d2358c74f0d620d0c35191e50a8a003412081ad06b6361c3e9819d0fad1ac6275861f0e9e0c843ac87db0a1e0d6c35885270eaa3ce45a4867f0fde186c3b18bb10fd11f6e1ad87f88eb31514006874f048206b4170855706fa0e0c90a862f1b9236a41258d7e8e9f0dcc3a787e506e61d3c44090ed06e622b42a985450bb217446e2474f8d66206c1ad82e10e9e07ec44588910fe91d3e286844b06b61d3c170854d0a8a005400687db011247d49c081c50eb11f6e36687d68eb306b4944884c8e9f0cac19487da8d671d3c18d81fb0d66222c2758759110a142c29287551e721a042e988648d671acc42bc35b0f9d1efe3aa8f3916911ace3df87dd09d61d641be8383242a1fc442e885b0a161acc5a447f185860b923eec1fb10711efe3a781fb06fa0e0c3898f390f7e1f744459215169223423eec7bf0e2e1d343898f390e9e1d641c184eb24aa186c3c185250a1623345a488848f7f1c5c3a6875906b607ec3fa87f109d631123a7c75906b607ec3a787f50fe213ac28588570e9e0d6c3e9831b0f7e0af41a8474f85be1d6400f8015020a22443ee861b16c608cc3a7489183f60dcc44a88b28fbb1d6418d84eb24aa1e3c3c8874d0d761efc1a882bd188a21723dfc2df0f7e0d6c3e78233001a0cb408292bc8df70d1c37d47bf8eb20d6c0fd8545001a224c3ee889109d6142c29287551e72495430d81ab24451d663df837f273215f44528759107d229618d835b03f60dcc1be838311661fd490a906311a20d443898f391692222c44ec2df112b02249c047598eb2225415b82bd1099225628784eb06360d4442bc7170e9a112c29347598a1e13ac2be831b069a0d6c0fd82df0eb2495430d885706a21c4479b91c10c621aa43364857857a1ff23acc37f273215f43c287910d761d643df82bd10c63cdc1bf83830a1e470431884ab098e3d3c3e747bf86fe4e6440a475986a20d5419b88948e873fa429045c389ae14d2277c4991abd07ee0fd905308b6187a0fdc37309de07ec22d86f889df187c29c85530a9a17e42a284ef09fe215c3a185d906fe170c3d08f0d1dfa10dc67647438aa615143a144ef8aa6151427787438bb61d0a2e1c5ed107d13be2a9854d0bf215142ec88270ba213bc2e187f889df1efc2998517114a14e441384f50ba214240b592710f0a198441984ef07fa1d643a347bf83f60dfc1be861f07e614e42a9854509fa176404486a7117a22ec44e81870f7d22f63f488bb8ba2111478145c3888a170a3f2c35b0fc922de28b84aa914b0dfc1be861f08b60fc23e2c4450ba21e4a3d1c62f0ce51e862e888268c3f0dcc410438d871a39f22dec5170959164627f85348b0310ec66c456799b6129621d8e9286e70f142a6854506fe12941b985b71de50dce1bf84a506fa3b741b983d31dda032c73e44a586e60df42b384a501963a3c1e48e76896b10ec66644a5894a3b7c1e48f00894b0f341e38ee486e70f142a6854506fe0df41b985b726e111c673b83cb1cf90ebe092883286e70dfc1be837326ea22dc645437386fe187c45d84a506fe320c648856b0b02164446b88cd08e21e8c28683af0d0a129446b84e70f4212d4220837d06fe4dd46458aeb06e6195c1c88ff70d46324c3a98755114a18543b087471e720c6c2de86808f4723642a9854d0f8916462a6837f1922320c45d8553070622f464984ab0a3617e464786150b2215ac1b985ed0f46179c3b048bd86fa0dfc9ba8391191516062a2837d06fe4dd4645855307061d8c24484c70bb232342c08391095522ee1be8c7e916f198432b45818ba222f22bec51b0af912961be837f147a129425a85810cad21566d88db7079630da3e2c5f90bda323a25ac37f06fa12d463f8c83078e321225ac37f06fa12d41e783d51db912d61bf837d1dbe0f2c77644a586fe0df492041fb86b6154c2a287c503f613f427f85d90fd217442228dbe83f71f141ad853903f6129442a84b51b7a154c2a685f9116e154c2a685f906fe36e421c8cc510ae17b43fc48b7886a371a42bc37d06fe0fc41f9801f001a022405c875b0cc24b7242ac1fb10411d0e27e87428f8b116c0fd835b094a1f9427f84b5116e154c2a687c50b0217e494747c588b607ec1ad84a50fca13fc25a88b70aa615342fc85ed16c112960b687e508b62cba0fdc4a50f8a2d5c0fd47c586fe2d4c1e4856716b907ee6e6858106fe159c0fd458187020e0c296852f09c50d6e1be8db106b6159c2c083c91b8516061bf8db68acf0f142a685450b6d141e1eb8c80890716049484473a71e13da213c4f9232e49c21adc82109060d6c213856708e623440b9837f003e00341be83f301121f1408c80ef1a5911ce1ad8567084e23442528821064e13e40b9816b0aa6151400f8015001a006c22b88bf0a0e17641fe8bb10ba21e143c78bf316be1ae47b292910a1211cc3a345678906208422d8dbc884f159c21345c38bda) (ReplayFast.packedGroup 6 0x6bc184802905f609c4461830386120c0c1558bb3171620545ff41af80520c2417d827109be0c0c266859d018a49cc92d85b7055a15d4249842f035e20845fa482d94ae259404e8a9e9043174c2e88a548adb15b457748158396285a2b6cbf1180600b42b6468f80520c2417d827117662ff40eb88148adb00a45b98661034615b42ba85b70b3a2ecc5fe8bff04961a3a2b6c679104249142b6482183ae2eca2b6c4db0cc21334244802906120bec1388bb317fa00940c78675049615b488185611442212c50e86d3147a187455a8bf517f2173448045b18cc209c22afc02917662dcc1b8c24b17f906be01481af16d62de41268b2a835f2cd41258251165901d62ce9272805b00b44108bf080970df44d4402d973e300c01688c30abe06bc025807501962bba03ac3d107ae2f3c5e08ab517f2180c5768bf48097073c2c685b10ed61b0402586f901962b82025c04b00e906be601802d0cba20841b884d509b62e2c0658a61035e2f3a2afc6630abd00b6601802d173d157e01485630abe2de2413caef07b22f8a016c4d5099a19d401641af9f2e06ba016c365005906be25781ae9043199c6014071804a01c240dc5f10bda2a2a40ac24b1435203e18183090c620aac80147fd86864afa0d1c599034616da1bfc37f13511fe60ce81f28fbb0034051935e8faf003405390ae8f571eac69e8c31028a33fa3d5ccf31836050c61247a180124132358cddf13ed0dfe49c818b133d0df649c818911d106b616890fc801b003435881ac847f12646db41fb862a46a2006c1fb035a20e4006882d107d003641c823f001a06b443a837f06fa0cdc413883301120fdc2d691bd0c6717b47bc4307a3a21e72006c00d03f60c1a30fc78f0e9a3cba2a9c315058a0d522a2c45306e71d0c5ba41ad86e606b43ee43818a321a5a11fc00d103506b611f882110ae06b428e83810aa615142f0800d0d52205211fc00d03f608fc41c438188ae0e02248c3190921155e2f68f208a9b0c9c0bd401b867e006a1c1c2cf1fa102f62878b74801b00342ab81fb10724e9405e435b9a72053c65040bd86b600340fd8839017a06b43fc40bd83f620e400687d70c3e1104464401f8646460a00dc2cf0e0500367c7800c802b39b496b8c66801b1e8405e81fb107206b42a985450bb60e0c2ab861f0882007c00a800d0036032c11580c903561ff45db8777277e0b7408e40bd83f6187c22e854d0706155c30f801f002a003400d80bd0eee047416e9021016d1536195916d0f4207ec41c81ad0706155c30f84410f5615342a2837f003e0054006837d0c660fdc06387770356071c08e822305ba1c143fe4633835a154c2a285db08821eac2a68015001a0fbc87881c704461ff49df86671d450e0e30f85031f1a031c0648f8f06fa0e0c3198489246e19943c0480598b607340ed8e5a8d671acc6c347059e9a222c0e5928c8aaf203c3828365002a007c006801b04562edc30f80cb0a8a06ac22081fb1072154c2a685db0aae1ff462093bf0b6e115c3d047fd9086218c42385d30a1e2e1a382c80f002a007c006801b04562edc170800d0a8a06ac2a985db0ffa2014382469986861a62407c61f101e115c04487a1246e154c2a285db0c3e11040fd88390f5616b40d688cd10da21e2466c6130ee23ce4141486d8bda3a7a407c61f088207ec41c837310da143437c86cc8c67187c0fd845c8c3f0dfc1be861f0c66233440781fb10723e3c9d2480f83f620e422588cd101e1eac1bf8db51b8210ec66380bb1b31203e1be880f085523362a985450bba23343d08f0291a332240e68e4c919b07ec22588389193143c36648c380522dca449c4f108c203c48e4488b9c42073c735485b817e333a419c3730df1209e22188268e0f0ca442d438187020df438348158f423752407c5530a8a176a402c5d310091f3e19a83568f57154c2a685570bf11d6619591f50cce4542383c505111515f619583668aaf07ec0d688388393054c67a41ad839206b4416823f0f56203c40d83af858a4df438341c9905a06b411f81c9003e005416987f50afa04da11fc7ab031a206a0e4c44b0a1a13ac293875d0d761eac40a87db103506b61a186a3035a08ac3a0867506861a8c416801f002a089c09b88331126003408b81ad04561eac3e78815075e203c0768cf0835b1a8c1a187590d4620b41a18227003e005409b88330cea230c2a9854d0bfa1a643d5869d09ae07244498545001a155c11f81ad022e23243fe88cd26560dba466c35f208123262a9801b03d60c42449c553003e155c00d88929187154c00f855700364e94449c16d065645441b582dd10bb07ac99348338686191416b82ad05ea1a8c2a9854d0c8a3f6c16b8369203a0aba416c3730d621be42a9854506fe0df404483f308ae20b441385d9277920b61b986b10df20df41bf808907ee15f43518667272613ac0b4885d270203a4419882d1126203a45fc233257922ce1a188b2917b17c47bb48bb87a231f2459c6a323c910ce2198708915b1cac3ab48a7833a333a397c72f0a4112ee25d8354914b0d1c16b864526060da2451c44507fa44f244ac62d175d224e23091c890bb041c42e473ba5d61cec23e48918c42342a445c0ab085122163108d84910311148e548758aa615141c0837d0a0a02ac2ed842e90cb061c7ab486183c62dfa42ec37d0706)) (q (ReplayFast.packedGroup 6 0x360c18d824b0e311fae34d84ff063621448b5888c8d37214436b8547001600742ac8117115e18bc34d87eb14c2220a3f5c82901e203b43f548299a16188441448af803a1b5c0058117115e1b5c54587a6915f13ec8b592ff10a234346848a1b115e341250dc851032633ec27d86d7032a199c330865b19fe3cf46858a1b1566092c157887a9567004c00e8136915f15542a386070c06340468384590bb121464578ab315de21420fac78d0f221bac35d81f505d60d4a577c80b09fe45ac16283150e332bbc55a871890a32acc27f85550a8e064c43e88690bb6174c8b588a925fe17b470c819d10a12ace45787cb030e205a457c6d70f4d21fe0c98c331832411461e847711051ede005801d023a151c2ac862f0f6e21fc4578a4381e22242446c87d1e62223234dc6d714861f0234bc5550a9e1a6c5598696903b15542a385db03261f6440e87d5033a3872578c337263646a2577cab5237a20ea411cbb110452bb627e91768d9f1b3c6168d91039a3602573d2330ce52b7e0ca8199216922662e98800903b174c3ea46d7903a1b5c57347df85c2214236bc00b08b6151c22c83a50a9e004c7df86d70fbe207444bc85110a61a9c32b46d78fbe207442886a705c21b5a3efc81d0a9e151c005801315da0b8443e88990fbe116c29c866707f20fec29d90491f4d1f7e40e8aed05c221f444c854f0a8e002c00985590b6e225c2d78aef0d4214648b58875228a14ec56f87df1f7e18bc44f9371184122662a78547011216dc44b85af15de1a8428c8875228a14dc3ef889f1132475c4344aef8aaa151c4548aef08b24bfc44c85d90bda17447924aef95de225a576c54f0a8e06540c98aed011216dc38280cb0a7240b435088970b5e2bbe45492ff0bda11247854aed8a9e151c0ca8193188216dc22d8ae7a05a205a56fc00b003a13ec27f811e903b202c18d854f0a8e1fec1618adf10220b64573881d0b6e2ba62d78ec495cf065416c8a37105e0b0c0cc819308b6022429c8c410d4217a455a883b055646a428983450e224c044034ae18a9e151c0ca81930e0a379471085b7039a022462e4adf85860c6c19991a90fde1c444148f3709f645ac8f1883a95bb13ec8b5428b8c6e0a2a55ac33710752ace1a485fc953f2d247a9855295171f2c076880a94c31f2c985880a94871ec498587a4947f03bc07887d8947b0ae4161888e946f04bc8394a358f3a46f236bc6d7205928861f084aa943b146c98a4a1b94360aec15b87b494371ec415f887c84df002c00e8199032609c4137862d023122160ce8884942f06540c9935b1b110a2e118828a940f194428d90250ab63f924b4c59b2119259644a8fcb0219256611982d104e5254e8a6862e92a313c4384445f8756117c255492d8d4221d2486c50b1029240618d919f06ad236628c86a506861a6a3f2c3190fca124246bc6c91e723d52466c0e911931b2494848c3891a48f4244488b830e0c5427c930890f31b2479c92911ebe19fa43ac4ff23751cee27980f50e7521b682c8f9707e1218e14d876c90af14642ff484b850209f471848479ab209fc6a74843888a3fd2040c0870102008241fc08f00720032187c54905a608cc2a5853f061d20e688b8b83085520ce13a911725a5209e3228b22904301941de481589ce149235ec1890d79203e230850b09391da628b846312ed14de27e84590a6d1b767ad91448db7049c09587dc801b003479f46d5801a48b2369c00d268d1a3e00690828b1f003463b4579801a45f22b7c00d2539157e00692b88ab700345ee44c3801a4bba217c00d1f450c2e006830a851f00341474371801a48e2187c00d172d0c260068b8c860700347d54299801a3eb20d7c00d0ab50086006802080930ddc2c74027804e0f2c024419f8a36190c34b405985a63f4202ac46100a713c48e4402d8a1e1d8a015c037074500960128053035e00b401482fb06122dcc5d9856303b201645e782990ed21b540158b330ebe09c41b88a1a804b014c01281af005a2f0482b802916e62ecc0ec85630cee2f3c2b7829904820dc43b48f990daa01545a6819f08de18bc2bc85d517e9016682b802480a700940d78053035e009482b85ad179e2984496860317f22c345cf4053a0ae2562012c1af005a300c2af842f0d1e209c5c58bb3004a2bbc01484df061e0bec26a84cd0612136c1eb8b7317fa2f042bf875f00b210841378b3317ea130c12481ef140d0096577802906120bec30d82710abe0f445b98bcf004a0dc488183030da612a4300805316851a3e0d7802d005210bc2af8c0317662bbc5b98b8b0d1e203c36d455f80521b742af8b6a8dbb00a40ec81d316c9163615b83508adb4504256442f973e06bc0168c03085e230c2b684930abe2ecc5c58b3300561b4c300858d04fe1b6e32a8bfe8b1b2e2c2c6908f00a202fc590456d9186157c33c8bb317162d0c02986dd0daa00ac599875f1782067c96285d317e910be0148b73005a06bc217855f0b5a133433a84db17662e2c1b8858d0cde12a45e780570ade2f0401b82b102b2123459991a500562fd43698601036e180c0fc85ff17f110be01681af085e017c2d690a30cdd10be016842f035d157e0ec81cf170110be5d98b5903b20dc45c58bcf1686052c36d41af805a300c5f886610abe06ba1b8c371176506be5f88c03173e15b432d802d0cc2) (ReplayFast.packedGroup 6 0x199c94442618f96170c1308859069a1a6c13782f304ee061c198834d0d361a8455a882e86630d3434d85170326089c4428537092109de42c87a684c321642e187cb069a09dc318869b05a60cc43d9833324ce0d3434d82d3056a0c64005801d10e20d5408c861b04c10cc613b863110b2170c3e58187069a1a6c16982b500160074438811904c2186c131866323661f94198888284ef21643e59267102221642e182770f950cc628b869684ef0d3434d82d3056a0c64005801d10e20464130861b04c6198c1aa8c13182a0cc47b64261869a1a6c0cc819304ee0bcc345834d0d360b4c1304871869a1a6c28b801309f6118c3168f3d1f6212ba408c8590b861f2c1a6869b05a6190c32c889704c11246462847310ed098615a881104c221bc43b4261856a0cdc3f28491103a098438993b71e723d64438481189f21ecc1998810912f2164446d2670f9521be9ab8f58905f064c442882e90b31f2c18c834d10b21a6c16f8ab5107621bc95348598b86145c35086430d2d1a2e350822683ff078c2f881ff1eb1170e34585190f961a847a885c324ce1fcc27c93b3100120469d987ae8b871a2c3508519102200740098f51027e19d42e1834d0d360b7c2a785470a72059c0b2826b15cd170e7b684cf0b8520461a6869b003a004c35085191ea204fc0ca888d05be059c40888591123032c29c488d85e60d3434d86a10a32002c00e8199032609bc446865904ee451408c488d8d42146434b488589f24da4954861b0e26233413a468b8d1620ea417c4f9276621da345c7cb110a0ad41a6869b06320cdc417868b10de1e5a417c7cb105e2212437c4f903261b2479c867f24e2186c2e5827501d205ec04b88870ba62ec4437488788b22bb2417c2b5069a1a6c0ca8199032620bc289888705562b7c9c188070c3645645ba488790220af43fd468b8c621a2c289882e910b1f2c18c883b066e20047b38f588fcb0cdc3f248838332064c07480ef04ee18b446947e5863206640c984f906aa40143f2487f89d63cba433c5d310cd21ce6ad82871d4d217e2f184fb2295216671993311ce5214e3d3818d1069213e54f82e922b9212e118915c908f13ac92a4355a5460d5240ec31921264a823f9c33310211f56287868c8f6f343c65181ef1a411e061928922849b093419f87d505e606640c982dd04e21edc3c081950fb219541b747b785ba0654009801d032604d43db91728fb31f643f988471aa51fce143884b1c411f66738884b1ab11e0612687d5067e213c17981950332064c16e82710f021c123dbc6610f6d1f561268341100e2004405833f10221fec0ca8193036606746ec436783c64042126c24d05f60db41b3824d0cce1f443fd4367849a0bec1b347d1832a064c5d08b67039e2df23e1c5d30ba221ba3e0c2dd06cd1e9622d85e28d7b1a34302852686c31e94621424d91320932127c00b003a047c1278169027a1f02126cb9d1eda093435e83610ff61ec62aa8547032a064c2ed93be8d7b45cc35e47ad9be238bc0e68c688d7b0ca403986bd06520cac3d6424d973a3db435e832b065209341b0807322e61eb63d687b10fb11eb63ea801d0016045c0c987ad0f86217c3f980ed26951eb63d68189103a1f423d6c193268a1eb23eac7d510e606243d748498aaa151c2d785db1d311ec644381890f611f7e32d82aa849b09342aa85470bb639b2126c195032609343dbc7050ff509361b785550a9e151c2ed866124b2002c00e81171a5e064c0a887b10492093470d47a583a2376236bcde518ba073471046bd8aaa151c2ed8d9e8ab3174c439424f80e6156412786bd0f4e0b8487f88348d7b05a43d344a98a9e151c2db424f8ab2093c35e81931afe06542548d93039a30f235ec84901ea1f42254c19504a221246c781cd186d093e0ca819319f633f468584a90f5a21243e8824b049e4bac67f86c905b21f7c3898351109d156651f855900e6217c35e87d08ab3064c36b855918391b5e0ca8d168ab3073468944a999f6073460c40738dae1a6c2a385590f6e18bc254800b003a047403987b10f821eb431081950326214c27e90cd0f4a308407a8d15039a3462429c5550a8e06540c985d90f76174472f8e1b039a3272254c00b00261fac04540738dae1a6c03985470ab21edc317800b003a04743f583a70fd61a9c1a6854f0a8e06540058013032616dc045866910a212a47278896827b04f463a8151183904f609e814f1a4d21464288149029e33d2428cc1d0286309a414c1550292357a3dbc0130d361a9c479854f1f4e14e403986d70a8e002c3f584590df2022c1d2865680e71a6c35386d70a9e151c0ca800b0026064c3f5808b00e613fc195872122920e947d388550b6e1b3c42940738d361fac36b8547001600742ac8193022e1edc31780730f621ebc3e088850f591ede3f586a70a8e002c27d914d0a72134422c8719874a122a039c01d0016045c2a385590c5e01cc38c87b68fd7116c81647198a8e002c00983c500de022c1d3887e80e7151c2ac862f10b2212403988908d371b5c428869b0e3213ec8b588a925fe17b42aa854710d2176c2e98dd08e331ed443e8547001600742ac862f023a290c44f469b8d361fac42886d70aaa151c2ed871915de1eba38cc4ff22d60c6c2e98dd50e32374c33e86630f2236b435d82c525521f1a38cc5d30326))) (q (q (ReplayFast.packedGroup 6 0x9448c8400b80160a921b0c00b115d0d56005883e8697002c503408180160202187c00b0db50c26005830e8607002c3eb42f980161f72006c00b00190b0600586d28533002c2c7428f801615e2137c00b0add093600587ba8497002c2af41af8016156a0ccc00b0985065e005828e832b002c184419380160c0a039c00b0531008600581ae803b002c010401989fa14cc2698b050156004e8d388868017002c26f86670331002e009800b03320b4c03940138ff6064c0ca801d05f2092c270400b89be06643fd824b05f2064c0058667049a09bc0ca801d06961a84270400b803a1fec26f819904960be433387d105c6065400581970026064c00c868f058109be0ca801d04464b0c17982f904961fec00e81950326401c1b185c30ff615542a387210bb21f0c89780b904dd093612692ff09be06643fd824b05f2199c171801d032a064c26782c18b86401a126c01304961fec005801d09be066417c86670fa20b8c2aa854f032a065c0c980190bf61a8434a868f092106661aa824b003a06540cc84a905560d8412682c0895300740ca87fb03261c1426f866104964e0c039836105f20d8c50b4361803a39a21aac01d032a1fec0c987050cb6137a125c4df0ff600740ca819903261acc382835505e61f7c0c986b30ff600740ca87050aaa0d8492284a901124efc12582bd10cd12a6359801d032a1fec0c984a90e090d8600e87fb0d662b821aac4df049600740ca87fb03261acc382819915c2198416182711015092e00e824d06aa00740ca87fb03261acc38284df0a9e151c43e866124b21fec00e81950326234c3d6824b06c10d561aa801d032a1fec0c986b30e0a137c0cc85b086ab0bcc00e824d06aa21a40ca87fb03261acc38284df0332196c33082ab04ea223c3a585d30f611d2e00e81950d6605643ec43558ff60bcc00e824d10fa064c434819d032a1acc38284df0332196c15583551bf11ace26f87fb003a06540c986b30cce37aa359c4df0cce064c3fd801d032a401c044889910921be2267c00b032e004c00c867506921a3a160c7fb099e223c16087b489c30d8c80344df803a3a5a266c33d1e8d0d8e429881686bb115c06b433189fe412217cc01d049909be0ca8193049f3e14123c2471cb2073464b424783b6073c62c4023865a1c8200ec5550a9e151c0ca8193003a08ac2fe8023048e093c4028a3f0bb616dc52187c30c0a115c4688e08849f008c2aa854f003a08ac2fe8547108221142f885db0d65091e01185550a9e007411585fd0a8e032c05f85db11323c3c795843919dd008e2aa854f003a08ac2fe854706ca0d8c1ae84cd0bb609bc12780cb018a091c0118f6c848f151c2aa85db032a137c198824684df210442285d30be22fcc6068f6c849f151c2aa85db0a9e06540cc819304de0be462093bf1eda16dc33087c309be09c47c784570e96093a011c4e100460cc621687c2803b007440b42618ba6156200ec331003a09843d388348f5f13e4432461f8c3e0a0a3d3c50d08961b34400433186622a2c198801d063622643d787cb0bca1e9a3e5c7fb069222642a385550bb60c6c0ca8197045202fc06180bb1486298415a82d90cba1fcc34f8353098e134c389842d10451ebe40385f10f4f20d42acc44b09d63cea198c7a7031a20d400e8261925a098200ec83b153e205c19b87cb003a1ebc19885590ba62ce2198c7af00e6174c19687210661007640b883b25b61e7c35d92ff153e2acc2f687cb066e15542a3800b003a06342ac807309fe176c18d8b41065a1d6c1a98721018a05543e18c9a956720ec2f692ff1b8d1f2e54f881704c249a441d925f0f952a7e40b8a8b153e156641d92ff0bda15542a385db0d5215647954a9f90760cdc44c8b38951701cc904826094c3151c2aa85db032a064c53042f9832a064c571866705f1298644c93be8d131a2471e8dff039a31ea521c1950326398470e81cd193d28fe0ca81931cc6387c0e68ca0947b0c948b485d722c920164028c5b1bc6075470b47b38ba63cea267c2bd05921eca266c4cd099e3db251bc4eb22e22d22411cf391045095e3c587910dee1aec12b4247848e2e440e58bb48d67174c795426f832a064c13786b2943713ac48048d3832a064c36b48cd829a30da152c56f054900fe88b803f091d0a9628182991e790a8683a938881b70cdc8e3404f854a0a84188400381b6013c00148c584724802457c0330926008407084ae9153160c56848a589e603d423e44158bae10521c8c66d072219ca451c455253d04ee004800502750a4614d829101cd227e19293570d01225e5a48946912b2da47ca8764911b0e1c2134885931e13d42e888a30d01099649b8265131501ee03d8e08910702240b348598a36216243dc33d23dd157e169855e8ecb06243b248778d462292283c3d30a0d21c615d92fa90b304bc989482f85b228da413c18725410e0e19f83828feb0b4c3fa430b85fe0c2a408c06516f51f9635088268f8f15dc97a43e587ca4282123c02916ed07be18e824683db07bc0f647bb8b4e4b422afc3450abd186619291f6861b0b5c79a430b861a0c2a11dc23b0c311a6e1a186a3044d1a5e233848a821b043488b8894897712ec292468b8472049c81f45c3911a205a248d269200d0d5651e887d057a21ea198c7c7241a1eea13bc2d925e509be0ca81930d9e) (ReplayFast.packedGroup 6 0x1ca439c87cd09fe4734866456f89360dd41bc918e8acb13c4145449b8b021a9c2b241f78bca18c40fb43db86f60de4289874685170f6c2b7828b11562b7445043db85160f6c41e8519229907de1bd837706f2144421e81f70935109e1bd83770ddd0f6e14588d507b61fb4352851902d6109c465902d088214d427e88b90a2216621edc28b07b5170e352887487b71a9c43a883c8517160434783db0b861a9c1bd837710561f345a0832b030620348b187a91026049419d828b0dfe1272347c4271061170e213851310610f6e213858107b61424289914d11950f6e1ed858105c21a9c347816b06f60de440f839109f2186c35943db8b0220ac0b584270d1e0dd41bd837706f21a9c8a285390a121104418881f0f5213e42e18709024a1c9440983db05ae053476745c38a261a52213c4270b0315bc40c455b8d4e1642213c6a71b9a145c21384ff0a6a1a9c28b842709fe14cc22086cb0ade226c43585d506ea0de427a919722d1109e2b788190d96156c34d88c70fee1a3c21388b48ab71b2c2c085c30d1e156a2e1c16b05da170c3f3455b8bda14541bb83790ab61cc421e871d88921be2365c5170ade206427e91fe8d2b0dec1bb86948d671d1c96745d9832600741ce848a8adf1acc34785d90ade13fc8b5874906361e9c3658019815a00622b7c73f0add1b2e38e88c68adf1a3c41e856f0e3a1f8a2b7c16b066e13e42b745d98bb21eb43d886cb09fa11648c3883c8d971acc46387e70a321a848a286cb11711ec6347871d103d1eb635987bd08b213f434787b9230e1eb238ec4490e391eb6224871d0f911e9e37c8f311169176627f86b30e7e1d2482485d9104a13fc3a4853309a61344347837701562bb4214922b2072176c2a483bb1dee17b441e45d989fe1cfc3a490490d1e1e9c45888cb11aa144c22485d88f4f1acc4128721065a1dd6278871710191d2e27885d323d61e5a3a4c6b30882116438e88c68e7f1acc28c86a10a6e209239bc02509c51cce7ce843c8e3b14542ecc37706f2176238dc3bb077a14fc00283a48e2f0dd41bd8b490c42405a377c55b22251af61ba83790d79170e1bb8379088a14542e191bc8d671a3c1ba8379103e113c35e456f86f60de428a856e884f17441ba8379089e109a347c68f0c4620f418d86b3104a2ec436dd3190f091ace311883d0d1e0dec1bc858f0a124b6c3cb86b30f9a05ac27c87088d671a3c311883d25b61e5c79c858f09a6116c05588031ffe174c35986aa8db30c6c22285f11fe91b4e0c3881c8d7b0c6c27a86bc8d970dd41bd84f301de1b2c41346bd8ba2466225ac23305a22dc2242c393096a186c5df93c50b9612147ff46b389e220aa34ac55b0e7e1272347c7eb103110668b485d70f1a1cac20c462388b6414a2fdc73f0bcf1cdc23d45d9a5b6170e2f687328b7713fc29945b189ea1744480459986ea0dec1bc84f50e8e1c9c8c7458f89fa3eba2c3c08902c5160627c84f50fcd15e62e892708adf1c2c51a456ba2a61d222b2c4410a710a7614e820b0d3d157e44b893c8ab70de41bd87088a9f0c9c14f44b58a0246cc7a580e90f1e4a0c864449186362f5c92a443980ca1dd220fc0f706050d8e20f8dda85030c5c1a9413b827643da128c347257e1e82024c2870932390a023c4910b6616642ce85970b0e199c330825106ee0a041b1854f087238dc7668d271d92064430a80491d5a011c27080bf0876338a024c1910ad61c6c38e85e70091011e0218047221a0904763846f0aca16ec31144398cce19842a785990b3a165c21c8e551a2e1b6471f91171ca237740eb8c55017e160221cc6670b2e072c2ad84e1087202fc25a455b83a2199c330854f0b32449c6498c1d0db2445c63f454f8b3a394c76581cb03a238448938c908a8f079404a43638b3a389c3338e690922072c0e88c63224e37a2140c667092216cc2cc859d0502151c2a7855b03a209fc1b182af0926318a2adc2810aab199c734454f8a8e0a0433384910b323b342d985990b3a07446358493055e1f641b1454785021674713428184a2199c24885b30b3216742cb853f21a20a042a38493055e02fc1b1854f0aaa3b5421d8ce48aab0a1c6b0843b1981153e0e58d4c89c3138463a81cd1bf113860e581d1188d0a0629f90d104a2199c27082810a8f199c24885b30b3a1be494442818b6616642ce8493055e02fc1b182810df2372a140c28108763352140c2810df234ea270c5b30b2e1be46e344399d92072c707427d8572468a128c5b30b3a166c12886f91b190946128859b0922199c0e88da50b661be2128c59b04a216cc37c8c3484a3199c24885b30b3216742cd84e10a8e094415783630df2369413e8d3e84a3198433385b309260944893827484a316cc24986610cce16642cb859b0a7e1f1c128877f017e00dc1d385011e7a032c2a78ccf0872072c75b454fa6523aca128c2510396381c7028d110db23802128ceb91d76348c6fb82511d5110e62a7843919c1153e0e584391995151e248859b0b2e16742708e45017e335c06584391c811386333859d0b36399471181cb224e379a26fc7170e9a1c4479b83370a1e13ac35e8a1a899f1a8c34c44c38d420e02254c76f0ee23cdc79c86ee892316cc4c643638b662742152c5ed1e5503c615280f111c203d449440f181da03c44ba42a592c6246c0778a9c84a3)) (q (ReplayFast.packedGroup 6 0x22be1928ff486e70dcc4f348ad936217c4130899e91573fec4cf48a18be60c9c7ba489fa1ea18ac010489b8642294a257c65d095d226613b926a912f3f7c84a829b0961223e43e8e088e9f17bc3a74889999233740e78cd290fb38940e78e8890d705346b44869898e404a433c51b24a5214e01b80330915193602d805f22f511a6234864c909704c4462464d8c9a08ea424cde91c4e073c747484598c639a40e88e26908313242638976903f382440f8c73039a38d240fc1d718a51386270881f03ae07446ee44e189c238da41fcdab107e074c942483f9b02072c6c8483d9c1220f40ec81cb1c9120f676081cf1c6920ee75f81cb1c8d20de88384aa906b411c61b48318a9616da415c2d70cba20967ee9234904748bc25547a382de3f0a38cc6290e31185e30b87a2903f138462a481d87f20fcc0d083a8903306f40999072902f3f7c2ce912920e1204e7d0865b0b3a4ccc258480d80661e1a405c3ab07e5202640a8f951661201e5578aad070e2aaa402c3f1006e0fe2401c2330c960d1416987c90e0609cc96a90009003413c80047fd8be20de23fdc463095601a482a47f7866e0ccc4ed47f393c22704975894089cf13b4273896e8fdb12bc255812d213d1f9e0b792b28fc700dc02081628fc3010408f47df8c5e19ba3eec5d10d551f6629f83a88faf16d41d445c58b8a024e04984048fa34e6482b882e8f8f0c6c19987c68f971f2c5b647cd899243ea3e5d18d23d9154e19b855284bb00a412e4507990e141c45d8eda8b6716cc2da80208f9304bc0d6458d862a16323dac12d0f691f1e28682bf09751f0e31089f28f7b114c7fb47bba31648143fe47b9889a3fda3dac12900391e9e27487a6876f0edc1f947b1825203dc0b24081803a020490947ad86423dd405e47a98576212a3d3d1b701791dd6008800502391d8622a839307e518ee31d81ae87b7119c1ed475185a643f23a4c5a70ca50a3614687988aa3150c2a8473f8b9648ba142c5ef03c60a143c247358bda0982397c9c90c4227ea394cf590d5f1bc43a8453d8d5e14f2393cf9122d11c9627886aa8e2f3cdc384d2db1405014e073801c8007014c001453d80a614f2356c0530d591abe02986ae8e03014c3b046ff89fa11548c346ef864a2fba291d1111fe2414225ec4f916b507be79c86ab201612f40f742878636148a0efc28703bd0a26118828884c30c9413046cb8666275a35ec32b22dd1ace1a186a323bd1a561198b368d1f12a4305468d9eb23d4c1404647a38a3d6231ec2c50bf70cdc20c45e78d4645ca2ccc6210e01160616e857c8adf0cdc9d9456b862e3cc22b2c3351ff1137e193937e8967112c2f68fec853f174c192844b053d00fe0d3911b007d0f6e07f92c686f7137c954437986363fd2145c39705cd014e02984b3051613b40b5837b06f20f6a291c50d124512de31692b6896712cc029828b09da05ac1bd8379107a143c385878f1eb2200a259c053051606240c588190f521a8c8b9844b0456202445e88028923191c31e8020884f0e4c22b83fa88334c6c14044138726115c9e2842887bf174c44f4377856e12421bac10521f247cc181812d00fa058a0fbc4470a4d014e3e6805305160dd41bb884d09d607dc213817e83ef213419681f7101a104c415437786ee20ac20987a9020a20321bbc1070f510dd61bb8f8f09d60dd41bc83df012e10621efcf8f104a3e34281850f1056110c2b2437786ee13ac287837b06f20f7a1bbc18d103107de28184eb084e0602029c7cd00a620f40fb88310d3620620fbc1f7106e0ddc22886bc86ef13ac418882506ee0bcc39043778a1a190c28d869f0bca112c397837687b7143487343c1a63e45a21bbc37706f2112c21e40538f9a014c1e083db2432109c0fb84eb09ea230224dc12702560c0a1edc3c100a6126c27284b7097a13ac7a783da893720ac21391f30ee9109e04b837506f21066401841910490f6e0fb88cf07b62222029c3c10a0a2c147a7884d01d20dec41580531019104e278871687b70dd41bd837909e218842b543c18f521f34145850b07820f6c40c818d06f60de427583df96aa439a1edc50b06ea0de47c7882b104a140c2748f8d012e15bc29088ad08250f060fb8837084e0dd41ed8bbd084e0f6c237849506ee0f7c5e583c115d616645aa43df884e0f6c176849b0a260ddc259852307be16045f6459989ce0dd41bd83770292053c2fd880e8b03139c1ba837b0c0e3fac346814f0bce1e5a291c377179512ce5e583e115d50f6e273851306ea0dec1bc83db0d2a1cd423d814321cd0f0602f83c10965126e27384270a260dd41bd85230b020f6c34a8735093516061ba8bbd17c20ddc2c083dd17951606291842709ce144c24a837506f60ddc5e5908b028644b459f4523884e139c28985230ea62d541ed456589ce0dd41bd877701d2422a213c1f706ea0de421388370f9a142c0c684e710323e3c4128565231e15be0fb8443106d15961ba837b06ee1c9c394873d0e72127424dc14308f5109e41e84f103ee0dec1bb88370a161c5c486880d0ea61cf424e8123024a1fd4409428b906e07de347828b0936160441e841b03ee2362145c58105160dd41bd868f0a2615940b584f307b61cd4213847b08f218dc07480f50c36204c3f0880c8acb1f342b28f8f0b01159641285650b020a2c1ba837b0ade) (ReplayFast.packedGroup 6 0x23c42e884f50fba1e3439587fd11d2236c04e88808ffb13d43ee87851e6e0d4447d92db0ba222bc47488fd0fca1ff419988ee8ffb13d43ee87910d761e343b9872b06360a0445a844108b63fd430986f90bca16bc3fe920b120d1ff648b85190d4246548a287fc916b13fc8c38881012e0614483832d05862482457c6d911e122ae09c8d5a898b05ac8a38461098921e6440872b0f1a49c2438c4fb09191cee310873a906b0c9c43c47f98ff20eea40dc32d171203f418181848ffb0e1c48a42799f7e09e49ac47f990421bce2d0905704451bc61fd859b07e513de19e883486a323ec1a885df09ee1a9c5c9890e89ef0d442ef86a718010d4647d88f509ee1f94478831b17621e4435d88ef06a20af4473453d8c86130a27bc8fd11e21f1447a44bb8de607f21a5c34b050e04441b4887113ea142c4ef8a6113a60ece15f84ba86d313dc359849686970a1c1a588710ff90d2e24b84f707660cb40b68c49059e1a8c32283691fb64bdc2e3834a89ef0ecc14381110ffa06344fa89c513be263c44989f3266a268c04b85d305061bc43fc43b3850e234440d43b187620ecc29e4497850e125c4fc44b98a1e0cec31b84f709722c6a438c18d13bd125e14387fd031a125c4ef4307860e2dd224bc7fd050e143c08888d113ea125c4e98b2910e2049431b8799138a1ad45a08f6113e5125e19589a305061e1479b80bd092e26d23fec4eb0ffa0a1c62287551e720a0c4d148358bde478240dc4eb050e1ff44a28c450eaa3ce47ac89a28ffb0a1c08889f489ef2ca409284f68d2b0b4c34a4747865645423a2cfdb0df6453c3fa472d8652458a1c1c3430c8a458c16b9302852704944e7428785260634143434ba50217f42d18382852704443a3829313c6142c45a88aa85270a4c359811105260d2c285872d0887110c2858ffa8e5b13a43a2899a86971acc4d3834b0baa11448b4878b0f1e1ce43a684e90a421cb425f80970eee4cd407489fb0e5e11f23d3c29106051d4628687808e8f1d443a3850b089622aa3a8c7470222278a3a3c2930bbe1a8c600474588a245c498643698d460da2391c1e512510a4e3918293022213a40c68a030a1614943ae86bb031a2eac4cb472392ea0a4a293c315033a4b64177825289ef18dc3a243c3865645b2176c0671fb10a4e1498111272213a422885210eaa3ce4465429385da044428784e908a20a4c4f142ed85da0f0c28784e908a213dc29087531e6e2ca47fd899c89ef044419587a7137208ac8fa82dd134e17444c985df12de27221e1c2ed0656143c27484510a421d4c79b80bd092e114446742ed82220bb445784e9272214943aa86c9118d0bb6088939109d20bb41e189410896149c3aa86c909ee267a176c111272213a41768443052714843a98f371f3a3dcc8de85ed07fa0a4a24bc22b22d90bb6088834b272213a417685250ea63cdc8f189d6869706244a442ed82220bb411585df0bfe206c9b08dd085db13a408893910a4a1d543648f3312922d6c4e442af968a0aba149c43d05da125c3a34111918a23d451a818d142e23143fe87510636044453084eb148504460c681a5022227cc41a89c48223190c84b851b08c6140c50e8199091a12ac3fd84890222427c39183990cde0a4c1a54751918a27e44628a35031a15ac4d14309866e27e20d2c64b068a05b419682d3061208cc87a875110321c7c010813104964aac0d2801d04e2079412e4a618666274a521c50d1fe528fe5368b68942f231450b851d0d620a7c4d14a35942e23144ef4a17942e0cac3fe8341118a08ac2be82dd131e271499e89a30bbe286e0ce85d31bd9285e50b88c511a1285e3fe822b118a177c5fb89a2940f3e4414149e9833a07c24bbc5d512ed26361c283f292eb13a40c684b291ab478c52e48c5918a235447887fd12ea112c84b85e506f125de18b934f05d623324bac8c511aa23c447e8451242223a24b7d33d12dd117e22f843c92df06746f64963933e2eac4c14929868a406a48dc4510a1a1482470c283133d2316470891b031a231248dc8d508a2143445548e189d21d5479c87dd0eaa3ce446a9169133d03fe08880ff11af02cc05a801c91ab1ff411585df0ba23a42469c32b266a40bc18148af831225323fec7fd0d3622ba130c5f104c1234647a8189128907f619c81fc915f22bc46988d11369234e45789f883fb06cc0fe48d18a1e02f43ce874d09d6473a457c8af137a22bc228850f119f3fec4cc48af8f4e22ba396c4e90e9a1cb48ee48af88a226ac2f888ae8f4f143c3d3474391b623b48eb88f68d0f143c3a18686919b13dc04e919c919745a44d548c7935613dc4a648c58a1a2cf244bc5ed1379213e22989e890130624404460f888a183a40bc8171025104e28084128277057409d429d86920a7241ac2c5109d09a644b926a827b04f441a425d84d2097214fc50d053d228e1c988a29183052c4664553831a154a359c3290d650c261a28308917b0c9c46b41f5862e07d236ec4fb0db922e619a8337137912ee275831b097522b615f88ac916b11444ef47fd889622e43fe88bd136a13ac45a48bd91721ff414348bb8ba2286a45cc9b10ffa277c28684e90a4e1d5c3b9860f133d22d6286831b0ac922b618c83508c1f17c4307401f803e2b0a307c5d50c1d1ff6456818d11ea1ff447548b1862e40321e0c31b0781))))) (q (q (q (q (ReplayFast.packedGroup 6 0x174c0e9824303da447a0f9c1f3048b0b0c4ca41f383e609149a6829683e709140f9831503722bc45024245824207cc122831505d60ba41a789a92672174c0f886e90dd61bdc3c682531eb203a4426894a848b0a54322822d062a048412882b515fa0b0c1228905015614140c080ad267e03dc052c01d01660292128c251052f26a40908505062a0d4c38986f50ba60a5c17781ee84a30c541a987130dea3e4c3f781f3052a06e41bf8a39033a174c34682d90a4e25fc074885902d2032c42d41f383e60c5417589a9132a4ce43f885d324c907ce090831506ae1c4c79c8b4903e62bf4161824504a229120f9c31506ae1c4c79c8b490dea3e4c4d48995267227f443785d303e50a5614a89a8852f0c54055818101d24cec12942959ed60c5497183530e261bd47c987ef132a4ce44fe85d30d1a07ce0f985271296025c074906e848b06e44aa92f106ad074e372824503a50946582890483a74b040f841218242074c128822b141a287c5208a1314920c7428a4251824209445518a990f8a2aa2128c12111ba074c8528a0d146229045248afd063a0a5211dc1ef0e25074e09081d3047608ac52d8a6f149e29e419085148477048446e8afd04762a8c54c8aa9063613d42e893868477237457e81d3024242945378a7914ca0c8414a41d38242177c8528251045608ec0e98aa314f62aa419284f722d1074e11590a50bbe067470e829706ca0b1c15281d30cc2386c4fb8a3d0c4245a40f18a870f1a060c375934312b9074e0e9824711322b9211dc1a920762a3411d42979c3a0d946fe4251a14a177c46e86a902822bf476982e304a238740ce8aa315322aa4529829589ea4e1a128d139226a43bc69b8f27193e05140ea8d750536398211dd13521de44c47928c9b03aa39720bec009000a04fa090c17d132a048487780bf01964cec11d41eb83d6074e0e981d9039639620e9ce1503a637820f5ced11bfa073c71d412182fa048489a81eb0bbe429411593bf0b3a070c89486a3070504860be86a30241074657c81d103a6077462c41d19cb2074464b4247848e09440eb81d9192d094663c81db1da104860f5817d214a177c11589952676091c0d481a7227214fc2a08009000a17f40e2869902422be4322813f02c20a9416389ca848f37f470a81dd189507ae85285df267607ac89a8e0c84771a6c66741eb82fa08ac1b2933b132a0d7c85285df03d643bc05f80cb199e3ff43dd82e10d3604e49658ccf1aa2073c6b941eb97e60d0c33a823b048e093c0d481a70a7e150400385fd03d60a5434c42478cea425414b86990b8e407a11dcbf30cea49e41238f850352069c2a18541000e002442e417d91ba0944062809715fa05f401d822d0bbe429414e8313214a177c57e814105c6199c332865f1ea23f6c26885f5047616cc535806f191905f646e8afd028209440628097045a177c852904317e60a745608ec702fa0b8a14ed0a5141a28c450f8a4103ea4c320bec0bb0cea080410581bd053a44ac268832f02fa1e9a560d33b1f09094612885df13ee174489a8ac095cb02fc0658cce80c301847e68ae495f33b4463c81d51c752b369d08c84944b01041d24313a67637f2128d0a50bbe2c0446e8141214a177c1718645159a11040658dc5144a4cec70681a722724cf4428825103020c4c2f28af789ca3cea566c5df159a429457c4acd856a177c8528a6b159a43bc560d33b1c1929ae53586f915812b361168af7159a425a57bc3fb00860fe42ef9091139626a44fb8995033a2bda566c211019d2b065668ac109ea0f7a580c8dd1d8e2bf64e582c513c92bee83d91570c5d2be62248f0295ef38247c2840d195632b40ea8c1695eb001c93a4af38a7e0eea577c08500fe0072575c0dd20312b9e0e78e2c822f001408b4ae38a7e3e047de4ae1878e1be256fc06702cd2b469568160956b3d0c0fe46f38de63efa559c0b31ddd2abe11c80fb2309216e877885a898b14442624aaba08643bc06646e7a35a0fca266c1e3099a02c45c38aab0dcd2ab6173806907e52aae2209216953f0b648114a9d864647ea545d1050451298673591351bc9290e0448457019d28d67f3866e942f115c1c982e692eb0afc497496fa0d20aca499c19d144d237646e89f6926306746f7492f866e4c82494c2bd01b5248616c849b02cd237646e89e4923b4864083849b02c9245684883f6921f265415e89d8920f0af48d048dd854a42944d484f50d561e343c8872b0d76265446e8f6b13b20af414048dd932a13d44d490a50bbe0b6444088dd012e02744e591f31295238e03e801c91bb09040ce82c31bfa234689c90ef02d1233e1a38fd10e06453c34f48c785be1fa23fec0f9021200723a1ca65013a25ca2adc5170ab50a9615288f486a303a48ad42a5918e23ec1a887fd0a2e0a941a0822b0d4e45343a087470e850a962ef86850bfe1a9c15248cb864e0c9446e48c786a21ff434d88fc86a3231c3fe88fb11960d42152c5d10549232e3f586f911ea1a9c3f585df0ba2232c11587f911f20eb477f48cb8ba21a142ff82a4918f1ff447d83510fd61be446389311266243c1d6851911b2170c35985df229a1694471891d0236174c49780f51a55231e47e85190b861acc8a68742916b175c45a9168918b4a2c8b447438e8623a245acbcd0f1922be96d88fc8a2b14549a047fd91ea) (ReplayFast.packedGroup 6 0x3fca0bbc9ab00061d3c42e4003806a0434001409f9272060c4cf4003806a000c0bb8105109a0dd404f843f09d60ec4797443f89d6268c34c89a6813f000c01a8375020a21347b8809f133e27844f1872712190ec63aa875d1e721aec9588333158105e603e86d5255905de082832d02da08cc1a28af912b103ce2e88a7081d70b44529409f9ee2277a046c5b30cdd000e275829f134a00d47b8899f1272000c26f89aa8007143449c832702d61ffc01a89231e5e112c3a987550a9e3e7439e86c91e72173c2e6817702f215bc07480f301d611d430e85f712a2269c04683b1013e127436180030d5a17ac21f45f785be43d432190970bee17d40d7889f259a19ba1abc7f706ad1b3632587c88b4f43d432185a7212d1afe8f189aa8b4f43840d7456f9e964e6c49c44b9a0ea071c2ce83f88767186c9b3426ba0ea169c0e3425f82e21c8a0fbc26b04bd069658b88fd251623ba01ac0350e16142c1a588f50f0223a201acb03006a07dc5a084eb034a143458c87550eba3ce435d828312c506961208757034a0a7c4cf87c7133907de7c78035960607dc01a850d09d61b344d3899f12721d9435f83b30eaa26944ce862d05a61ba201ac4b9113200d42b7829f127115be14f86e5134912e627581f7097225042b78938897313ac0fb84b90f1e0a0c4cf84df8896137a25cc74d10fd07de3598b03065213ac0fb84b90f4e269c49c88dd18891e9e9c884eb0d9912e60fb823305ba0ca412087571132143c25c829f21be24e43168809134912e6325823305ba0ca431585731faa200a0fbc4eb03ee4e4436689a7133a12e44d546cd85061b343d3878f08821d3440a8c4513f6252424289ec83ef13ac44c850f053e24e440489a50c5a140495b8463106a26843aa81f6913313ac44c4b1d91e223a42b588fc9637269c2b58a029633205462289fa962f23d48b488e88e1704443854b1583ca02cc20080a301292c4e22b8aef01aa035c05a82f8961b115c7ff4b0ba536022a2d3c5a709612c2629585f8960f0a0c4c14b03853e23a2014c02904e122062e8888096030f3c7794afd8992466a57cc71f049523862b990de8f3b35a424c8eec892f441410f445f83ca42ea143c307131a1d5c24b82870d6623f492887970f3a3ce43a688e108bd2b4654e88e891c3142c7c784eb236a23d224bc2870a16147442c84eb11e2176447a4287850e125c3598189129a49443cb86539e72184224bc2870d663e3c24b4287831a147442c828713bd150e2a1853f0ca5233619188cc83930724613475791c2263418386b309d631143aa8f390e9e1d5a560c28313392386183898d09d631143aa875d1e721aec7e788e0860f0c1c4c68261134d228645089aa956b1bac54e49b391061be21b9c1231105058687c810523e6028405383030f6a01f40b0430786e60c1c4c647d5867a2ad43ea43078d3614342758307136529ae7be828294d3020c4714a1d84c224e24d9c261135522f63f4845701120d7406a88bb86aa059a28ac0e90a29226608888fd129a22644ff8501117a29a244ccb310da21e443abc28313551abe0f186af05051bf60c589488b8f034c37e80d686e70dcc4c685c713c627d419a84e90e16174445d87dd03161e344a486eb23e6457c4d3470b869623e22e3c373131a278c011856512910dce4c683730b8e04441ba870b0db2377a385c3351365171e2e380230316147442c82df244e226413b893f057a06cc71b4611850624e222fc8db1eb223a21b9c373131900d628d8643143a12dc23185150ff612ac7d88fc500690dce53084eb06e604444ef83750ba22504938816b0f0a1e3c79b8f9d017a279c321851b08a214342f883fd08be1c2a1b9c4eb0a1a112c1b985f10a1a147442c80231282190c16f84eb0a424ed43ab861b0ee619bc2d6861094c314344dac44b0d9a267a4d9c565117625124c6c9ad0d2b1a544c6885c86bb02241ae498d936a1acc4de850f09d60b7c0868999136e0a0c3c2878b0f1e3cdc39e87390e9a25fc4d9808914c21fa40b389b901d2048c230880f0a4211ec1d584411319298604486b3137a0b7c81191e3135d26d64d8818b127643b44cc87d31369294e119832d020a47cc24d8ad092ff13ac141845322e1233e3fe81688d2b26b446788eb06d21a54011885a8d2b1acc4de850f06d213ac1948f8f127620244db85011e5e143c40489b70eaa1a5445e89b9097226ba467c8cf11d5237634a8754919f0d2c28e885910bb0a7c4cc485b831224ea42cc023147120ce28691d28f8b1c14877935c8f7716bc308473f962249c404b873e8f4f114c366478785a6191446746f59fce19c2374cf390d920c9c58892910d02025c07485cb1065159618c818b0ac91b9628688088acb13b4286844b0ac918fe31f92f88d33142c2ecc45122e21f722e3c4eb249a3f3a28ac62d25690ece2858333076513de28088bc88571e1c1afc039006603321a7c5df1bd90296056884d0e4203dc17a91c301490c4e28d90970c8617dc3fd800a85df14042ec429d86564cf2029c08302be014a12cca611bca16b4877913126b907ce5a4862101ea0962090c9cb132a07cc0908f8f045626ec4a589a9052f0c7c81341f383e6279214ad06d2109094e1a3864505b20946093930683db0e4c0f68ffe83e707cc4e5424389f24eca0f6c3ff08564b1420941d383c6)) (q (ReplayFast.packedGroup 6 0x95407c899e84af142c4f140f985021d4407c837706e60ba412a828100062784286897f0df2022454f91690f161bdc4e08621139e095c4c5437384aa278c2858763050309541bb89de84af0c740ce856484ab0954001899b062a0ddc4d184e9176211443c7425584aa1d4414080f904aa0ddc001837307620224226816302ce03a408382b522d2175c3c5878d0dee1bac12b85271321095e18b862104ad11361bb825501f20a0409681290606486426084e912350ec600180f906ee0a0412a837309d20c5c37c83b1000a01f409687cb02c6059c07482b505b211344ea85d708211136274838709010ec612a844d050203e400183b1012e029c050841f06061ed40b19201109602e406280c721de0bf41828e0924ee067445a89848b0f0b0c4c843b181f2095427483770006246c90c83b08a3f0b0c15b89888983000c1d8c7551e72187a1b9c4e922d2175c3c6878f0e561d341b9808909820ec40b344c1862e0ad416c89bf08230ccc8d043b1862e04bc4df8333120e261a1b9c6f906e6271c0838463076641ba1b9c44d09d20e1c3dc84c1082109561bb80f900060a0412a82e9820e2db4837803d01421f2c3da858684ab27144f9861f0f161bdc4c78621062e0674161825505d21fba140c0f906e60ddc00183b113ea272431491690d96275c3c882b70d760a021d8c50b0ec60ddc00189c501f20dcc083906f0c52025c4e982b707620a0a1b9c37700060dcc28f84431392187c3c886bb0fe2264a28fc5cf13e90dce1bb84eb0d2a1abc28f83728d5f14341bb86951ff627d234ac4430d291a6619993b08d2b142c1bb84eb000627144f984610c3e01543108479946e1e2c074873908f20e1422085df109e174c04483fb02d2199478d45cf938a173c4f9462985b2247230fd169108e1f0c4e245cf8f7e24322b2c2b92051138e141878f0e9a13ac32944818c422d2480a848086ef03e458283770a1a1c8417b884d01ee02b405580031382267c4f08b490f1e1d342e7856511ae09844d8437789c603e439082f305ea2c1400184eb0c3e266c4d2862116920ddc3c7899d0e9a495c48689a68c3f13ac30f84e381f22c1400184e31336269430cc50d0b1b112c51b44e381f22c14275872105ee213407b80e9015a02ac27188d7050616343c587390c32188431484bf08f918a607c8b05015a213407b88d70b1a0a0c3c7874d0f7a1be407c80ad109a03dc46b80ab045a0d7230cc2611319173e2208ff689c7290c2b286f90882138a2c6c261136d138e141878f0e9a138c2868ff68acb42ec47180ce89cf17c444b44e389c6264207cc0f914c2139c276851d06fe157e41982828a53037408f44e781f22502271c5af14d511d60938aae817b273405e898c88a31d3448d443f8112285a0b8c17109c50e7632285ea81f303e421f84eb053e268c22885290eaa3ce43ee40f981f210fc1ce831510fe1d7450386bb0f9e26621cec0030aca24f207cc0f9087e112c29484750a522c54503839c8967281c4cd447589da18721cec75d0d761d54001899b12721634259899d13563ce436485010c8a17ac41a839d0e7d10fe21f8ddf0006173c28e837f0baa13a432987550eba3e4c35d9227033a07ec17592d8887f000c28e837f08ea1be4225861881f3157c07c800309ce29b43f940f98abe000c2e7843f01f225022afc55f0d2a13ac34c86291e5d1a6630e8f2e8d2b000c343c29f133515962b2898c8abf13ac329818b00061d5479c855e8c33115c30c46538a1a473a314c7550eba1b2435d92eb0fe2264230ec6530ea918662e7851d06fe4d249d792268b9f173c4e045eb85b24cfc1a282510039173e0c5893c89c71404271840105dd0ece08385030f06122c314938a872313ac2858391076614822c1c10b073a123a270c6a920690b6e22585ed0d0d03e6310850d08964ed2001c4eb01f2000c088834b11d223e422188f48007000c07c851d05b6216226fc0a908ae0214067417991aa299a07cc0f923e6029c0508178893b142c4bf43b18ba607d20bcc105065a0b7c0bc938086e7278c2ec89f481f3000c16d851d06fe090407c82610d2903e628e82db00060dfc1d880f9096a0dcc285849d093f25fc37c449d85a208cc8e1808902d21ff458a87d31bbd03e600180f90df2147416d837f08eb14344bf40f987620b6c001808905be021c2d3816902ce03e409f922700ce01a4270911721e20fda1d8c00305b6489c16f83b10a3a0dfc354897f0ba63c7c37c8089010e47c4203443f928e062c4f043b18a1e3b840c5894c815f05f41808fbb015d0dce37e89e286cb174c4cf40878212021c0b4428d851a2ca2183d36506ca138216dc24105b60a1c19482dd23e9078658a8b12834b0d2c0d240298052078216dc2db000609047b88695060e0ec45a081050eee03ac04b86b30d5e0dca1d8c2411ee20c1c34a82db0652000c359810d076208cc21f850b05061abc3c2878b0f1a3cdc39c86eb16ea18644a689ff033605d4230921f04e110fe001850b127226ac4508b7513461e5c2a28f390df215bc04484570c36437c13888e10b060fea1d8c003021a1acc1208f71060e1a5416d826106e7142c4d5899d134a2dd431b84610f32151435a86f906e6127a0bbc3250f65000e27581770482000c183850b140e14920bbc241000605dc359899f0636217419a83070a16) (ReplayFast.packedGroup 6 0xa7c27685250eaa1b245b48480853f060c287803509d618742924183853e13b451f8182853f00d404f894c806b00d41bd829e806b0ebc240803507b7027c4e643af853e12041d7809f09020a7c16284eb07be26aa1d7d31b0aa50a7e228829f0a1e26d214fc451013e279a141c09f11f9095e0558457053d060e04f802d11f9027e12b8003005a060c04f818d11d9095e00181830d0d027e0c1809f1381060e12b81410306027c28e8a3904ae127c14184eb04ae060c797875d0d762eac49b4283813e060c4a042578306027c28e8481005a28e20c1c257075e06340238183005a213407480ab062a174c14187910d760ba447783b711f2219c2f28558876f00b40238055093a23dc0f686f8875f095c1d7848084af011c12b83b70017190c28d816d0cea118c3bc84ab07fe10043fd800b00e616848328430876f027c286858d13c1095e02380ab013e095c1db83db03da1be44bf899e87b7027c12b89b4876f011c04f884d01d2278c02a89e0853f2c3420092c907260f6c57783b700e5027e00180471f1e00b434d809f04c212cc001829f14b112ce023802d013e3e3c001826109d612cc622409f8d46000c0238f8f013e08ac016851d09760df42e991b106d112ee24084eb093e3cbc0238f8f0c39127e2758a3e84c323b40c4893c830700b4474409f84c205040c1809f1f1e127c49e869b139212cc3b2449f84c2060c7c7849f09761a6c4a444bb84c22da43648755031221fa24fc4eb0ca609840c18f8f0eaa3ce444a861083db115c0f6426189021144016826088a33e3c023426186fa09842284481805a2c0a144c4bb05720a2223cd0432272060223bc7b524060072228c85b11d505d665c81751a510e661cc8bfa889b118439d444b92ae25840ce894e878342fc1de83b380ca03321c8ca5d1446067454741a5824e432a088c3b32431011e023802d02220e44115844b11ea23ac47488e703c6067451e411187820e44226832b0e8e1a8c016804702220692226c02d008e23d446d83270ba22ec43c6872b0d6e02744744391805a044402388f511f223c42858390878300b40888047089623d447c88eb0a160f04986878d0dd62b44190934111b61af447e43c1805a011c47588f5089623c419a831511d217542ef8ba303a60f020d2c8f922da0692225c09f11d905960b2816700fa064a221c617106218ba21fc4d909961c649c244078d221fb21d8d277019905c60b882ee851b18dc146439189ea17621c1c8511a0507ce18f81f286d34e8c4ca434b89e2468a174c3150d310b6e58282e8850f061c456418382820da207cc98d14f500d60a08034813f0904143404782820d2a00cc459003100b604f804701f200b40c182db1272268c419857885b713b4274895a813f011c04f80f9005a060c276844b05b6269c34d82f1135626742f691e30f2e1e6c79c87730ade186c95b89a10f76260a16dc047005a03e4170849505b626841c9808908ae1b9c21f42db808e027c07c802d08961434170800313360c7c27683910d464ed44d5861b05b615142c186310c6e26644ce8b150bd5027e02380f9005a0d3404f43078b5e3e22176c0c124ed011e14f8383008e03e417086a322e608ac176826113090bb600188d1033a384a16ac2ed02cd011e02380f9045600b41c1800305c2234416a850f04560a5c3b1897f131e1be458a87e901f62c4a16ac00301f20b844688383132e0a5e0ce8de8808f03e4016818307060a5c00182e111a20b84287831d07620f14044816705aa067420383071bf2311c89481dd008e382a16ac9850ba60b521d8c50f093d0a5e4a689bd052e265a1c1c00301f200b40c1893d09da157a016c02d134a00b41c180f91f1e268c195800313360b8445991f513561eb44cc4383805a03e4001899b127203d45a480550f0a269c79b82f10d361afc4ce4377a0ee12c21b9c3b113850a066588e9084fb3ab476584771a4d02f645d8168805b03e4140869b01f202f47c785df00060a740168255131e4e5c3b14255833a174c70640bd850202f4178825509d60dcc287876313a625144f9827d131d0bc654f882f2732022482b4255817a0c74275828101f20ddc13b837304aa2c1c4c482851309095612a82f110f626ba178c16b033a0c7415c82f103e626da12ac93b04aa24fa1bbc2e109d60d0411591f5117a0bd41d8925706e6143c4bf4373929a27fc4ed899704fb03d413e40bd800602f4016c9c5005a273205ec0f905c203e400189cd0506143c3c2897f1e6e270c05e822b11790a061b9828101f222cc9c8876286e7000c14083730ec6142c4a491d713f50dce22189c8850303e41408f8f09d6000c4e289f313ea1884230828300aa142c23c42d58bde1332140c0f905c20a0419f83730c8a1a8c7ed917307060b5409582f50f2a0aaa1b9c373050203e417084eb00064e441bb83b10fd202240748167024e047c01c82830f0a1e3c79b874d089a148402a844113fe035c5ba822b136d11364fa8a0306ba2dd411589b886e703e417084eb000627144e489c706e6118414187e908ae02243c2878b01d2059c39e873908f6048c1c2880b101d0a0607c800305020dcc1d882830f161ce44bf84bf0a1625244fd872f11490ec64a189eb0df24c2a1bbd39112fd0dce4e4849d13850a0617087e901124d440b380dd027d09562f787d481f3))) (q (q (ReplayFast.packedGroup 6 0x120c3c880ed0d763f3c07c47558c2e0b0c2a946c38e3225ec35587910d761f6c361875512ee1b6a404c4f9013a202242ec08908b6035a427c84f0bfd0f361e68c8a87b30f64580485b8be2011a428c0470db212ea427d1570c464212423c945030e277a259c4b3106b11144a248339066139c6e3483389ce20c6764814b1add205626490f2901f4694443480b858a261a277cecd09de3ad20a2cd4718760514683467382960554614440b9d5e3b0c2058cb68cdb19b40d18672870721441c18c37028a350a404c5d110f106ce0d881b30df618ea401cfc5220e0044002816702c60b7c08f47ff8bda17c454247f38dee00b23f8c5ed0be22a023f7ca330c6e288a02acac3158a015454a47dd8996431a3eac7cd20911f4e27e92df23551f3e904802305490476231846b02391f2e2e984828f830ca43e047c9a3c61af23e3c73f0bfe3a923e1c09514d111c62388c628f7f174c1928333057e46823dec6a70e591eee16f88ce8f7302e405e47b3a4e62b7c0e347ad9b0636b40ec8dce8f4f1d8c9df46ef8ec607aa345c6ef0c210a8e0b7868b054609423cdc22b008d1e662e985248f2b174c0c6478183a243c49df477b9146134c3bd47798a7e49f23bbc5d30ba229320e4c1c91abd1d967dc8b0881e7174c07947638ba2174c4d1475d9a42367c0a78c668a0f1ea42834031806600c43bb4757848a0b8a361c6c30fb6187a3aac5590fb615923a9c02d097625ec2e88003120115e6177857909750ede9b983b683e70ae40f9405382ba014a3a8cdc31e023bcc5708ee48e9f0c6c8d0474d80fa07123a1c3ed006e0e9a29dc5190a7614ca001c00322cd1c36001870c8e7f000c54641218006048239ec003121d0a9600182a48e77000c3a1473580064b2a397c00325c51c9e001934c8e47000c991471980064292385c00324b91bf60018c508def000c7b546e9800623ea373c00312251b960018a4e8db7000c4b546cf80062a4a361c00315751afe0018ab68d7b000c55846b780062b5a35ac00313f91abe00189348d33000c55f469580062b2a343c003150d19fe0018ad88cef000c53b465380062b3a327c0031401191e0018ada8c77000c4ec46218006249a30fc003158d18760018a5a8c33000c55146178006247a308c003154917660018aa68b9f000c54c458d80062aa22c1c003124915be00188e48acb000c52f455f800629ba2acc00314c9154e00189048a9f000c52345458006287a293c003142514960018a0c8a43000c513451f800628c228ec00312e5143e00189808a1b000c4b3450b80062922283c003148913b6001895489d7000c52044e980062a0a271c00312b913360018a7e8983000c53c44bf80062b4a25dc00313ed12ce00182a5030e11144ef449f8c9e492a185c5170b1d08961858224893b112428344858cee19e401044538d42114c240c3492241114e31d920a88a313fc5c444318d4a14e220cc00313ca09160018249139609241778249048a10460018f6b25fa0dce001868d1351091600182491396000c1248121048a0b64734435180062804502925113750bbe001894a8507000c8de8a048493074c8b586a109fa13ec29c845b08620a0c17789f306a2092437c4351a61636ec55083ad15350bbe14181d30d4245ac27d84e50fca0c6429c845b08820bbc1fe85d1111a0dca177c9c713aa147c2e884108507074c8b584fb0d4214e422d843112920a0c4a14249850627d20e9c351083211442e98f590f161e343c886f70dd61aec12489cd05d2276c0e98b1505de265c4ff82c301ea149a0e9c16b062e22e40e989bc84933d642e984f9139a09244fc445186a21064223c3370c8d106620c894c85df0b641774419866e24f420c82c3126d0bbe22c84750bc60594268812b05dd10c689683bd217e4d440b144018cae0f6e37c8dcc86a326ac1ed8319080213f422c853309a2266c27c92db0f2e1b2479c856f24e22d2430d85cb134a42241a88aec88030cdc20083370db62f9496d879f0d7607ec4c74401938a47142bc43db929a24f418a8af1126d09263c786b90f1a1bac18b809d268605ec12481f483a7074c34643b980ca437211fc23f1b950ede00186f90d9e28ea1d7c00314b61fbc53a437d959a0df478083d51dc90df61ec937686f7000c532932515310c86001933a853f000c4f740818f6a007404084b102ce0ee41df4283875a3be2130c3330b31095e9b98c4114510626001832114be29d453c862109e20622120c0031329063600189a88317000c5024189a51619fa0c1c003139500d60018034813f174c2e88a62808f000c4dd40359266297a016c9e5000700d4001818b031a00b446d8047005a00d4001818d004623b401a8003031a00b404f8047030623e4474861911ee095c37c8447237d060e016803500060634141409f808e00b401a8003031a0d3428e8a39004602ac42688ed01d20edc4744003806a00b4001817306fa027c0c4873511f9000e01a802d053e060c120800304c1090601a837b11b60df404f894d045618442e987851e6e09048f1939e848300d41be82410a3a0b5c1b482c725d24f1a1bdc03511b6287442d429f88a2060e271899e806b000c01a804703060a7c287837b1012271c1d7854f0882114c24289c2875f174c4cd437b805a060c476429f83060f6a01ac183006a24f20c1c1830a1e) (ReplayFast.packedGroup 6 0x2ab2123c45b0112059c3f4836d07f62c3c51a40878242227404485df0e3213b4043824703a2443c48a40878242227427687190bbe022464688ad03ae383404390f08c9715dc86844999ad6126478a423f847e350a09ac0dd026a192c81e447f89e219ec23f46a58a2e22622d4c5ed0a15133e89980ab0549072681984cf2066181c3048e9e80d716a403585171f4d03d6516894f01ea28620a3c169027a0a92072c7ab028e0722070c0e101ca128a263c2cd098d128e0b184c68567137426c84a109460aca343c0090022022a14fc29f1b391a0e631814d1aa9195e4358c84816f005c00880b6817b02f406b437d86fa0fec131444f889e098a329c6531ccd051e0a3814d183910362068e388ca7181c73746518d4e027a30cc187127d18463088459205a267a308c16702d21844131899f0d4e19b45878657220e1bd2308c7eb133d183e09c87351aad0eb61d68262861b012c7ed830d229e21da302c0ed01de295a2dfc89518e231bc1e78ea88b03445c9ce406f80de098a2b7c2c70eaa188215bc583056e185a24ec54320c10db61fc836d04c510262058cb3081232d21fac3f5093a098a286d37304c50e1e1c382628477174c11d434f805a0d3c0118850869f00b451c81ff85de0634058c04703c6000c42d86d903fe3ddc39484bb0162112404b8a4304c50b3e0c6832b0ba60c8499e81211f1e0d3a0f8c1f1008e1e6c1a0858083e306340f8863b16821ad419284f1050a1acc0c541f184660b3c0c681e316821ad41958f8f09761c6427881f10ee2183a14fcd990c0e3682131c2630df23734353829e84c72774286826313e115ae59d82eb1199098e4d086f9053e15ac4a182430666098a2b5c92d053d14364d086f90ad5044600c81108a0321cc71944d38a321a9429b44c787060a9225fc4d30a690b1e25f82c9058e173a25fc51f058a1512146c28d0ade185c07a86ae851b1c34308850c84c7274437c831b0fca3cc44f8413b8276098c82c829b00ce3e5c25c836d053e09a628b88150541098e134813b20b20a6c033815d0e1e218c6178fdd0a7e0a3415084c709aa135c28b904f1f663ec487b886d097e0b7458f83a921d628e4815866304c63f046d144bf82421de4937428d8536019c0ae80e5026909a609d851b05361404134413ba122416414d81b102460ad409d85bf07f2181430c86530d7e0a3425f46198c0a41642df83f902760a6c03386f90a7219746178dcb13da371c30c85ed1571186631b89f08c0b41642df83f902760a6c0338c2f23b6482c14f45bf8536057409c413ba0b20a6c1e2813b06d913b60dc84ec89d313e427184f109ea1a1c58284e88ac3011c2f9818a860f116c18344738e76187a18fc51d0c3e11cc2ac431986360c942ac4315862a173c18c850c862b0c5418f851c806b00d43674501893e10c6321882483e33ce47c983250d0648fc0f843d9865a05b411983471892194443390a9055a168c45d9128879b140430f405380fa014a1b6cdfb07b20f346414221845645cc078c5bf068208ac1b682f700961fac07882210a72116415282ed209e0e0a176c3a5074615fc36e4221806e2c2a078c22b06820db417b804b01e213f422c853710d2461c3bc87651f7903c611585bf06820db417b804b054a03c4571869b02720e0c218927681e3114c11583410e8206a42ef82a50fd616fc1b682f71f3e012c29c860505da0e0c09c8c390a2e452426482a1044242c47c190d326e6393c4a980f10ac2235469a460589f6380c8a245bf868208ac1b682f70e820dbc7cf804b023613ec47987eb0ff245ac29c845915c628949dc866505da0f6e9b983da890b052460f4431886203041c1442f931e260c4048936809708ac89b804a87871214217430790ba02243dc80d4836b18748b48618809708ac1e18241045616fc18382d7009617a430281b511721ba20dac8d1036a35f245cc22b0b7e012c18382d70bd21f141538605036a35f489c90408c0b012c2df82d704560c1c2f488b90dd2181417748b98f8a0a9c0b3808915d21be2302c183064203b43028de4860f22e411582b506de012c2df865b11a2060c120818d0f8a0c1c98e82a7136522e62df818304820b1c3744605a272346a267ce990c0a3a6a025c2d7117208ac02585bf06de22f435384cf031522f62f690810482063449885d322c23a7a45cc22b06de1a9c2df8182809708ac025836e8857185c50d86e6809708ac1a2857d0b7e47d417a82ab055a086c55588bd162a1a9c46e842b06d2012c45c88e30c3a174c6cf8d7b07c606d2471c2c71afa33fc0ce80ed127122e630b931d0dcd012e02586e9278e060a1b4c36911712376187825114d2033245ec6a7117923562e985d1141522f611591f50bbe1c642df834505ea0aac10d8aab1179233e7368ded03b23a6245ec3211c1913b629284ed08e613aa45dc215215122e6292855309da4b842a248b5868a25ba459c5df0e323b0a456c5df0e323b1a452c14f029233e2451cc23028630aa450ce671b32054468e4899a13614d244bcd671d6a053464148959d563acc1e58c72911b0afc16286ce8d2b173c34a87a90d7918460778610850b174c142868090ff173c28e930b0d2921e67568ebf07a63b123edc4f9030e4eca07cc5d301f2138c28682c5047503e60c380f884770cd40f1823b116103e627c831b0d02)) (q (ReplayFast.packedGroup 6 0x98407a87b71411065e06080c714d2025487785df03d216140cb430da0a6077a15bc00b0112077c0ae8303061a022403e80cb01821bcc15b430d83be145c0ae84ad099247548a443038a2e20542b687d485b7132c25f42b789ce08b42ff8e928517235c2a3428784e6077c0ae80892356145c85f828705be0912143c4590a7246ac28b898b13c6199c32e826102ed09de407811884e7077c029c15f09fe0d6417a9051018e028440a805283bf0b6417081de84db123c23190890efd077e01682df0482057409090ef00da18ec19081831a960ad41748df50e2a197437181df1be5098e1e283b480030f1400042618b5e098a12ec3d704c509662248262844f0f5413141e587a6098a0dac3d104c5067e1e7826283330f2c13141858792098a0bfc3c704c505de24c8ef282e3194c73541338d460c32098c8a51145047618e89e8823311643e940f18d4e03c208bc4f5110104162ba874281f30014145408189fe4144019875a80a315d451240118022045a00ac68725cd002e19980510a361a6c321800b212e005407c85cf0a3a020451c862110fe03b40cc905508c6120c46185d107990206178808081f3190c028812100160204082869b002a0c5484b85e503060bbc27c886510861ba425d882f04a61f4458a82f9043629a422b80d081031a6c016801501021044177408180a2060a00ac00b212e17941a4805102421a6c00a808101f20c6408c8719023a029c041810301ae06042208af6823b0144090800b0692005434d9097010203e408c851b0c8619d408e81310166171446b87b50f9a1f9a098c21f060a079423b807d2462487208ec51b093e10c43d94119815602b4426872101ee0bdc46b83b081f303e4089811903061bdc08e85650b321a6208ec7a90d69046608986170dce1abc13085828227223415b40f98d2a1882040d0970bea146c32182db20aa1fec7a28312802b190c02881210016041417890970bea146c24f834924360054331846900420204426884b0e32177c152830302fe060417b84c901f212ac0598fbf15de1d72082c133016a06f445a408181021fec3ba4081a272198c3338121010247542578fbf08d604740f0839b0bbe1612040c1310536020400e88d720fd020601980410b0a177c0f0909f076d005600590970a360d2402881210c86206445d808102620c0c07c88d704360aac17a8721267a05fc38c85df00660054140852481f30c0c06680d307ca41ac255809509922bbc1b0818081030d2415682f504720c0c3e681848017014434d800b04ee1cbc3f981050636020427486e50ba64682040c051020a0c6c34d800b04ee1fcc397851b0c8619d41a987131e72063404081b502e21a2a040c69b04ee0144397823a8017014434d811301020ad40168051008e002c30b823b0dcd002e001869b06320d4c3898f3900a2046430e81b50d16002c07c41198d360c641a987131e722f94028823b11160ebc49c800b0abd044e2a285530a3e149c29282c50475020634d805102420204310837b058e0962040c0510306011c161823b0319014602882d305be0ccc08c8081022618ec35a86e909e21efc0c6416197ca1c6439286b681030ccc177828700a3190c040851b0d3e0bcc02882fd04e6186c0b0811906661a6c0018177069e0bbc27c92a483233d640c64177a1d62142040c33302c2020428d869b0f0e08b48c5870b1c42011c0d9824082c30ccc28d86430b4e425c13185bf0bca063435a84f1089205da08cc333020b1a6c01640818d360ccc040802c81fb0c9c1b38f5881030ccc34d80510bee12d43f9816101021b6c271926b045a448c1204081869e090c0c6405186661a6c07480510b4e020425a81050fe600b4177831b069e45e2040c3330d3600b419980510d3602042d38a39008e3f3c42886e90e2612dc36486b5104e0bba040c33300a21a6c1ec85a7005a044c1a786e90c760afc35a84f107be0632028c51b01fa127c84b85f5113e43d40d7864300a2415c105866f04c615d4136847080a303f4199851b093e425c2fa889f21ea06bc321869b0b7e0d2434286fb00a20ddc87c81090cde235c2bb849680a315740fc8263092a08141088051020a43e4084866f0aea15dc13680811006215458a81b90892117440f40518e16046442c80508233098c224845d116501466618b511b96362c6d7825d0322164c02886150e0218e43be86e1036e173441f83e31b5903f6199869b033e089c07e90570df60d1a05bcaf5016e04621a3ca390e1636a207ec6430a3616fc0cf822709ee089c0cf86430a3616fc16680fd0df60d1c38188670b4604c4575905d05f2208a27bc64309ed16fe2498fd489ef20042584227804603f60cf833308ba1a6c32180fd1faa3fc411383d904c61c2c43c40fd8666067c152845d04c6112428d869b0c86124c7f8822707b203f427b9077220e14f632b8ebe89ef12c464c870b0b7d124e82a8463106d0dde3858e68844f28e43a9419f896a0ccc0cf869b0c86089c409822d04822114136c49306ed089e337826d24d608b43828240833f089c17982fd033e190c33885970ae616da143c69b050e0cce29e86a10c86452435286231eba1f32143c2d305be0ad40b98a39005a18ec3748333050e1b4c38985b10d6a13dc25d417188c61fec82a812902e119ee22d881501120cc43c181030752) (ReplayFast.packedGroup 6 0x77e01486a70456077c0fa821f0412284450a914d10ae155a104c0290fd601bc104421f95ba26da104c02904121a9c115821f151229f40ce8539007e032c623421f80521fac13082090ba61a9c11585ff0bda3cac93f8f28841308ac4cc41f58456224c4d641df80521a9c11583290e5a0b7435981cd06d60bf40ef862d136e07d450a92af141d07d601486b30d4e1cb411581f514a24abc52541f580521fac0378261039a174c0f480cb08b2177c64b41df83be19aa0f4d02d0051077e2a190de839b08ac01487bd22860ca435387eb05ba0dac93f82fd11c2160429c8f8b0196051c88a8777277e2612090c51709f614d423193b7091615fc3318655028e288409041bb8ff63efa058c5d709ea02c437681de8337445c86c82671f3505863b68adf038104861d2875f10a6051a08bc5d50ad503f635a80fd138e269418e811713fe04844f085d30336275419d899102c21a9c11089b70bde1a3a0cdc11713fe26942e9812113c203f44e3831d009626dc19e85ef0952182c4c881618242278435a87eb04c104864d2811713fe17ec07e8587138d045e35a85190d42002c4fd811713c2188c29b89f3089e04844db920b0bca0ff428883ad087a1cc479c8be4824317c408b89e10d6a1a8428c86230a6e27cc2278378822f1ad43f289d50d42269407e89c70836236411085e50c62264414489b6822b14dc2ef40fd932203f408b89e1022a269435a85d3024227cc8b481f5012e027483c8946824303f49e586b4822f1acc07ec117128e03f44f089ff134a264443d89b70096479c4ea41178d6a03f44f089a51f1e44cc4f9809722d21e34395811681fb27fc4d280fd128e008c90789f2822b1ad415e87e513a903f622389a481d7113c8d740b1864647e2043c44108b6066a02bc7d705cd00a609081bb00520b4407580fd069a02c402b846f022a1b3438c816109da021c3c6877303710456058871901fa015c27886ab0f1a1bac1a681bb024200a407580b100062404358818d05de2a74023402980ae03f4058846f054a1c642ef816117e61e343c786eb0d72209c428812103760b4c07e818d062e08cc1a282ef065a1c7c01440fd831a02c438c81210376015c27883250d021e34375811501d6073407e91d8839b04840dd811501d602c438c805709e20c94340878d0e561e6c30f8473022d0456058871900ae13c419286810f1e1ae43c686eb0bbe2fcc09081bb046607343cd84cd022a0d14196871f05a600a61258028839b02c438c805709e20c94340878d0dd604848ec81cd01fb03f423941cd824207c401641bb837600b439e805709e202c43b186f70e9d06ee05881210f3603f60f8857909760bbc0c68ab50f1902c63ca818d016206ec0fc812101fa1bf419c863b03d200b207ec1bb01fa04040588057005a0484278868103f21acc120873f23c102c60dd80fd00ae13c41a68335031a174c9d98a3903760d3419a80fd00ae13c4480837f03f202c20ddc05701fa1e6c023802d05de06347ac878f0d72209c374878d0ee6090458a85d302420b7c0e6868d03761cf20e6cb15005a048437b87270df60e7410484df037106ee11991c30ffa231c0dcc2590337098430941158a3a28e48c1862081fb008c09040b181620bba02bc057001603f40dc4101864e0c9449c40578242015c08686b480af066c0e687350272090435a870b045a04845a0862d020228e402b8d3d1a922c5433381151a8a0074130807f084d066e09086b301fb1e6c09082dd06521bf435a8b410c5a1c8c0dd819b04e208bc10f84c101fa143a10fc241031a21ec17741cd824206e43cd86b5168207320f4c6a30e890736194823305a618b4138819b03770bbc430818c837304840dc802d0d6a043451c82ef0482063437482c910dd06e60908b410d6906ce0dc81b3008d015e15286c3063d01261b680491c8e4314743404987e23c040dd8eed00ae3c042c5818f009238220c7d11707e101262b18049031d06ee0e791171c11063e3b3926c809318040f48f0500923c040e78b4b03f206ec743404983d23c14804859504c618041d5818f039a3a1c0248c84831f165c2ca8601031e416c5a581f90bfe17f482e85b91e0615a435686351e0e1a447844049809207e40ddc5ff045a1a8c7844049892a06c40dd81b704f620ec32f81971e0e012409c8d6883d32a4421d81cd19d23a1c05f8c8483bf02742eb841680b30d1402c419785c205720bbc0370746057e27d931082bb077c16c827305be0adc1248089050e05740af82b5032e14e440a865d0cce198c438802b01ea098410f81e9217e05da0f4ca97046207a210fc8071dc907a64b891931591065e0ef82d9032e09cc16f82b70492020c044828702ba057c06380c103d210fc14a8a690a8e277c3f885ff043e250214ac4fb08ce1a5c246866305d907a606080cb056a07a407a8261052903d607a8a1914460d2c5164295a17e0c141118cd121620a52182c70f00ea0a560bb89e283d3032c3b685ff0fe2277c2e881e924de45fc424898a843f17442ef899f013a32fa0f4d2491d3d065e16f808903be1a8456e81e9032e197c2618481052907a635086590986120457d41978106057c044828703be1a84176916b0996132456e82b7061a030406380cb04e60b7c124851902ba19a43878641032e039c17e83050d3a087c82e90ef1d1e)))) (q (q (q (ReplayFast.packedGroup 6 0x56c2574247816205742ef8247020f1d8c0834247816205742ef83a30742001429f8fbf04571d8c0e8cf111dea06d464641798a2e41d415085bc80a3015415281d1005205e42ef80b105be1d5c15d80511e22098421740518cce199402886dd1fc505e611585df0162032c16f87570576041c33393ad02f106a61de8821035108ae0148539032e081c333837d06da2bcc1d241d180aa00a4152845b011208ac29f824703a20fca123c22b0a7e00a422d80890aea07441b6422b816200a422d80890a72081c0d582df0cce177c3ab83f9057641d4127894f14562024504420782fa1f8c333837c840314fc0e8cfa7211a06a20bcc5df0ec6327c77f81991dd504b63b180fa820f3234773825d1e2103ee7f880af991a3b9c0cc8ef480ab00a41528055001602bc22d808911061fa412382690c960c7417e812c815f02bc0148517016208b407d904b0a72205418181070cb6200c255412d8162262a083c1471fe20df207dc0af0052145c058822d0196059c0a3812d01f61ecc103907504560804150854b0a7e1da42ce866f09b613740fb862e81f7032c0a385df0016041c32587a701f5041e06585df03a203ee01480cb01620bf4308894f101228aa06ccfc70cb612aa057c0290a2e02c4116859106621ec422d80cb0192030c0b38147225e04b408182f305ee007414584d908060a84126822880ab0a9401480550192031429c8167028e02bc27f87cf08f2107c034806706da198406c85b50cf5036606280c901b2235412c881e81b3177c9df898f089e3c0a02ac2a50052177c058822d020e02fc065808900fa414c40a87dd0a8e29a4182809b199e42fc04c805500ea036415d8f030ea2079477340d98bbe0bf43b1875103b23b1a04cc0f720a1015601480cb20a6026c044807d102a02c411680bf0fba151c18285390bbe015486d8099049209d433086ef05f9026604d80cb017e02c415d8098813743bc893849d224902662ef8ccf013209d4330865503d60c2204cc44b24e21e143c68f370ee605e40dc8a2f145628b42628a1880ab022485f80b1045a02fc01480cb0fba151c53480d900fa205418285df03f203a414c80fb11a2091466782bb08960e4402a844f05da094c65d8ef11c960ae404c809b0dbd041e15280b1005208b40b3814702fa037409f88d700d2019c067845b06261a84083831504ae014485990f1061a09249c18a8a84af19bc2a183a50356095a18ac1470cc22c3c88a825798820bf412b41078f9e041c89782f305ee08a48588f811f06493c3ef431380520a940b3817d016208b40a380dd11ae033c22d813f00ce19b418987cf020e44bc43a844305e60bdc7c08228862700a40a3866d222a2c3c0b380dd027e019c03480b1045a0c4c3158453062a0c3218ec5df0f4d0c5634482fc861b177c058830c862700a40a39115161e059c06e813f00ce01a42ef80b126a2091456e830d84ae0aec0d193bf06133c743f78a2e860b00ac0c9817683a31d8c0e8430380521f7405f80c50112020c2a387b506050bf64c78983241e265a126c20f080e1fb412685f885f3059c0a3837d01ba1f82176c40b081a10220a2c141016200a42ef8763028a0314828884704ca0bb40c3899f013a32940a18ca685db02c44a08939020213d40148be50f7e1e4430c86bb05920d4c19b87e512990aee058809e828b051415d814f028630a215dc48519ed094e65d8ee3070e20b20ffc02d04a607fc15d42538c8a0aec12982d9267e090401482ef031a174c7ac88090f1a12ec3b982f906ba06e215dc2bb0dd200b4167c2c904810aee1778a39005a21bc0c642b78bbe1c6475142319472368a089c113046218820f8c1f1059d0a561908de8851b0bbc14680fd01de1e54241428d8c760bbc0a08735051a062c8f187970d923ce425e92910af214540c1428d8282002c39a42898512060c07e87a90c750a2614685830d5e185c1a582b90aa50a1e37482a509a623f447484cf11b6479c7ac88ef0f0a012c79b85f311d509ce47e86e927960a92133cc63033239da131ce8f1cee061473e424b85e6419a11bc8ff12160a5c48c423182261af415d85ce845f1e74783422b9f6a09aa110c2370c4e238210fc6a123c628ca0fed3b726f221c2048c09103f908262f68a3283fb107420241e9a17e208406a41df93f20c6c18481e903be282c5788a5483d30c240ef898f0bf60b0c4e241df80522d043e781cd0592263a0e6c74f09e203f20d4c301019d02c605881cd005208ac0f480cb08b2177c3b181df10ae17fc427915706861f9435992e50352093c4c441df8d4e077a0facf0d0e3a3742058c0290d4e073411580b10a2e002c29b85ff0bbe1d8c0efc5f11e5502c60e680290fd61a9c0fa8511075a02c4075c4590a7102c612c876303be260c4c7832503c60ff407580b1132e170c49b41df84b217c413081df0c1a268c3b783fd0e6507d601487eb039a269c4c985d303bf09842f8825903fa3d0430641cd80521a9c11581df0a2e002c29b85df0eee17fc79585ed03be002c11580290d4e145c29b902d0ab603242ef87770bfe3cac3ff88f30fd628545448a5112be09848eb809d14fa073465e41df845626e401487eb0456077c81682e1019611640b385df0eee44b41d68ef483bf00a43f5822b03be242415284cf1196174c26988df122e13e42f682591e75) (ReplayFast.packedGroup 6 0xa42ef8044803302c4014845b045a00e41c980190bbe079c022c7dd0b9100e6014845b10bd0066014845b0bb62efc01f80b1045a003c0008141007200842d98045032a06fc33485ab009a0062022c5b30ec600fc171808d0e92010201cc02908b62efc3b1803f00020504058854b0c7e1194171813910e200447d381c700721dfc020c1eb085d00e678c853d086a225a00cc763003210ba009c00f1f063e0401481730026116c058822d041608141078211007e13ec24a80010a7214cc3ee84d509ae0c9c1978f8706221dec01c80c500fe02142a390dd003a037c0718239028a493c11f40398ec6033c04b888500334efc333824e802702c4116820b005200fc0078495215a3e04858801308b2032c03c8e4f11aa0742009c029000205041b680c5002a205486d81771f0e221a007cadd005100060148001001e004c3e793cb11fa006447488ed0bf60b0c47340259692240a00cc0b1001e23c2009c0b1001e23c447488db000200a47ac87851e6e4f2c457400f8052000400787cf021a006401484590fba13f406280890106004a00cc0b1003208b40148459019e2c5405a87ba803300a400c80970152028c012831b279600e49b180e90082014449c894d0bf60ad415e8167061e24fa020c029235614249e586c70d923cdc389804102ce0c3c3fb8353057a46044ed4041856a0b443fb8352804b02c44a08029279602c44f3899f08b214e4116865b0bd6479c4e74019812e00a422c87dd279613f482480b106da42440cd80250032262a012c7dd09fa41240128039863624dc4c1899725b617ec3cb82b50d9205a40748050804b0db4848819b00330b7c620400f8052000427e8459209202c4007808901f208b400c884d015603dc46b8a428033003c044802908b214e427e9049004a0e4c014800f2356135426b808909fa116482480f9016208b429c832f0032290c0129031048a1f749978041061e00e4333852902d100e612280b101120db48488069027e03743f482b5007101060b382b50cce0b641b69075007303d41b2824e804b0fcc17383fb00d2199c0b340198406083446b83110f46038c0b1400f804a00e401484590fba14e427e80b1045a068c58a866702ce05a4007830f0bd60104214400f804a00e401484590a72199c0b3816901ba13f48248019048a02c43088661279642c411687dd033604fc05a806726a2033c42f84250ba64efc00740398052116429c80b1017e03140cb808300fa08b413b845f0cb619842f58165032607f2012c02909fa11648248019048a14e48d584d709aa20540588025017e031441c8197010601f4667822d15da09dc22f85cb14d205940c9847501c621c41c8861b065e226c33e8fc10f0a3cdc10f82591079009601484fd08b2412400c8245279602c41be836d00862084067842506ca0db48569057049e003e10481f4800302c401482a50002014c0078039004a116c06580c3045a2a7c12280450576015482b804e80ab143485b81d0809f1694856912d1edd011600283bd0a1a010416c8146804b00a43ee8039001e02c416c822d065e0d140228025017e02cc05a82c105f100961a280cf0a8e022453480250545011601480bb018a0c0417c836d02ce051c0c985e3094e01ac7db4039801e00a4058913500aa14e41168345008a031416c865b153e4bdc0b3814704a20cbc2ef82450072047c15d85e317e61354027831d131501160588055045a003c1a280290fba14e416c865b267e4bdc1288057019e2a7c0a3804511ae01041734057817e1f0a022c0290a72177c16c83450cb609440678a9f028e10e446b82450216011202ac00f005202c422d80cb0186068c11683450fca0b640e990b102ce4bdc114925b065e0aec0128bf3009d003e01480b10c5201540078057225e414404c82f502060b6411685df2386235c54f80cf08b63f4c096405780aa2482007c055005218a4007845b06fa0db44908331019e414484681030fb1003e01484ff02da02c4291837d0a1a03240619057225e08b417a82f305ee0bec114909f215a003c28b82b31255015601480bf018a032c041807d225e02643ee801d05ee0252029c001054a014c03e80cb018a02fc01488150fba015453487fd034901561688233012a151c17f82f7255a05641544053854a000416880290f9e059c0a38f49025e04ac0298055212204241b685df0ec6015c07d4055828e00a422d912d0bbe04b2029c2d10052059c0978f490162014c22d936d225a14340d180590459014e168814702123d24058805306da08b41a28fd1103a068a029c2d102ce04ac0a38109025e3d240d482e704020ea2028c17b09e603f2022c2bb01f5000602a8029054a0144000845b019200a482885df24323fc402984ff008a199c8a493ad025901162ef810680030a94014805500a2014c3e784ff0162412429c88150a6611e410386670cc6197411685df06fa0db43c181f907460ea4035855d0a7e3e9c02280690ec63c7412780710b1249b43b3876b0c021b040db800118b101c61278dcf192e396470a80711ae5014602a8029054a0144090845b0a721a84014845b2092139429c88150a2e1e9404482b50162177c3b1817905be199c1fd9117049e03d43fb874e8243014402a8029054a02c40ae812102b6068c33388030d49056e01482470243145c09088f308c6)) (q (ReplayFast.packedGroup 6 0x24bc0c540e98c8e24a42a740df8d5200043e340c581be00040c586a91ce603143cf86bb063200b407482a5057e18ea074c0b106a60d5c42c811281bf0ad401680b106360d4c388818b1e6e0312068c0010461033e00087351155032e0e58e2681934dac01ec001006e00f2062d2db0f91027604e8c26818720a46d4814d1a8502fe35482b6807b00f406b40bb9d0a061473d40b18e4e00b201cc897007214f40cf809d918231d204cc0d107ea30440e440959cee1c6c73e408d9062371a043c63325b501e6734865d071901c662f8c61030a3192037ce6518ba06d473540699cd2055463140598982142c0ce858c802b165c2db90b12166068400a405780023a4202ac00101ad014e7738f11030a3bd2026cc371b6206646db40299dbe32140cc8eec803f099c73e40198a5e1cda00ac3810902455a009c001001e269c8aa800f1392264c000829d052d003e4f18013001e116422093610f25004e4968a02801f003c00c801500250066496800f1682178c26881110032269c501863d13910066139891104b246fa007c013015624b444385cb01fa13c400786aa802727d44968be5001f1c5c3c2400180a6003c0008013003e02c400c80411636013200cc01f0026269c01480531682007c00989c909f6174c4c98479033a0062029c01f002602c44f180010026007c0588053008200a402a85190d421f9429b86cb00ae01642d8897880b3007c00986cb00021b4c15f89d680af29cc4be8abd15aa0afc08b4055803e004c02980010162010458d4053803e004c01484ff22d6013407e89a70e961c22026c0130162007c4f1404193c6061c4a4401f800205040588029009a010427e84ff0a5e177c3b1801f00a312cc781401f805213ec27f84fd09ca00040588dbf00a20404340878f0d721114531801f12d9014601484fb09fe13f42728001063603f4340878f0d72460c41a40418052145c8d587630052145c29980c900a2060483c80cb08b646ac2ef804d000205040208f110cb6124c3ba8fc701f501060148517235614cc22d800b0162098402040518052145c29991ab0bbe0134005805300aa371402880f280ab000405888470ec6061c906894c80a700a422085df000202c432881011b8a211c7fa85ed13cd014618d8f30809f211c2ea8939030e027a026c0290a2e14dc2ef87631e3d011627f881a8073359c6b4819f184d00665728e0d0052177c3bc8459015607b401c4015815607b2009c0190026000405880151272250444d893d0ba60b145b780fd001e036c4a640158032000400a80450ec60134342833703be13d43a782c91015013600c80450ec60054000804d133626ac449800f01f901360008029009a03f427888930f7e27343f289be809b000400781df139a2f9427a82c50f1a1d3c37582eb023a265a022c015005213fc24a800108b202ac4269187008a27344d582c50476224c4de80fd01fe265c23c88a7019d011600a833706360004022899b058a471a022c029109a03a405580150ba601140f6811901fa0e1423084f108f6405435540458ba6005412c8792802b00a4058899f002a0c9407e800f13ce17b442189df08b202ac08c87dd03da3f5c12c90391e09006600980b1005200644cf89410ba613fc011881b08a2043c83c83250bbe277c06480c5230e279c28988c52682273c4d882d3037a1e044c54019802600a400c804504661f9418d804d129a000449b82c901b5013601480231682114419690790ec603f407480c9018a118427886ab0f161ce423e847b0c360e14138803b06f9011624a8001028204e400c8029008a13fc0118b4120f21d8c2ef80fd0192031427891870fee2404339874e808b0c6c24a8141027224fc15f812512ea358c350894c8033000415a82d3063600645a0800f127e25d44a64019800200a407e84f1003213fc011916b0ec61fdc0e6401992721efc49f4013800200a40098019009a03a407780fd09f6003c58f8045056a0b4c3fb8001030e0b9438986c9005213e4588874f012e172c3b1845915f901360278001030e0132027c0010592061c17288c90e2501363e58982803300a4058899f0ba600644f38f590f1a1dcc3c28f371316021c9ca82d30f1e1ae427c81730002050402284830a9a025c04e87dd13be3e6c27e842d207217b40dc883103da0e5c8008d30808b000407480ef01fa18b48ba40198162267c2e984950002050401486a10fca003c09c829301fa03bc00c80450dfe177c6b6404581fa00a428c80b1133e174c29b85df13be3fc41c38d64803300a435085190162267c2e9811519ed004e00980fd000200540c388270da21e442268f591335005600080b1133e4cdc4e04013892a0004058800f007e004c00c8015008a01bc026899f04aa2702026c2c9009a03b44e6899b066e1f6a026c18702ae2324362404593161ebc4c34015892a004c00c83ad002900e685c83bb06d9005601485df08b213ec0b980010282205491587790b6e0eec1b68db7018a00540ba4019805205cc22d8039003101064c58997241a263a01cc53f0b6a0e6200cc02908b600fc00c8625007209bc2ed85b300820e4c2438763016208b40008141005214e4331842f03d61eb40df813902890106014845b0de24eac44890910ef6198c3b18040807300a422d854900720e4c5fd86610a7100e6058822d03ce) (ReplayFast.packedGroup 6 0x1e540088141001a00d41278775168e09aa017c011005e148201ac795002200043ae402f8a0e1512016c01b00061d1c1a080010f820a742be86631f1e177c3ca800d11a6140c99a84631e7a02d404b8489070a009c06a844108ba0f748ea8b47049e149420a84ea804f017c02d91d48007000c016401b800600b40c681f105de011c7ac88610f0a3cdc2b086b30641000e01380030022063418b87db00360bbc31d8047057e078c806802f0e25006e1a6801b03fe063401380030022011c0f1802f0e260b3c458402f8ba60c5c79c81ef176203bc0c14027831a00d42e9834d0036009c00581ff0cea00440a0803b0f4200bc19682d3117e1bec12f81bd051d00ee00d80011aae1fd48b080f6806b0d3400d80270016193c0ff801102461fd40c180f7112611e428180fc804f00440a08027019e04e439a818d0dee000431d864f0fb6174c15f87bf00f20bbc3078d5309e2177c3bc86630d6a02ac20983ba804f002c00dc34d0d52062c2ab8795004d0046000801b002200d4139868509c100d6008801b0dce174c1398685004f00043548f811f0e3a8a008c011004e02b4876802f8002069c14a40278022003400087190bbe090474c82610112227463381dd03b607547368de91c560b649d3401b80223e3c152832b05c247d400085e70bbe1c642ff873f1d3d004600886e905b2006c01a800d000209047398e9d04c207740448c6c80370bbc17880010bce012c02683508023004400d8273050e1a14058401b85de000400d8027018a179c7b8803b005e003400085210aca1b3c3e293a7052d00be000802f007e015c02c8de880af2ca4026c7971e720642017c02f009900ee00680010076153c9d387c4805f4c3c017404d80b2142c2c681f30cfd00be0c4861c8037006c013c2e105be106200dc00d0002090400d8719004e1064086802f009a41d40e1876d23fa07048c5853f0132001422b81ab074e01c49b7806e809b0034000935d1c520224130402f816206cc08540278482003400085e702c21c1404d935c80370034000801b0386070429f8779000a06ac467401b801a0004013401185de0034000800b01621ba41708795002249ac00d80278e0a4d740448b8304c23a6200dc5250a4e1484285832709f20a12008c795001602c4170800d00023dc446882410f8a233c3bc87b2801b0034017859d0002009c02b833f009604cc16b81c5225215f400d80110f8e16748948d33009a0a1a00dc7070cb6006a02bc027005e00048a192ed06821d6403187c100ad018e00085710716176a02bc02f0b3a071c00290f100ce01d4006800100220da4215804d02620a346a4404d8cce0392013c00d004e15bc08480011cd1009e017859d004e450c89487f501bd009e006802f004e1984354800b0dd2013403a810e809b04241198035065a2382013c109001a00bc2ce800101a22ea4739832d0e16088411983450ae60f0a006c02705b200bc076804d00c6029402580b300ae02243f481670ffa0034081841880af009c16c80ed005e013405290910166167400080570b6e049c2ba8a69003d029601793a9009b00bc01382d9009a16743a682d4809b009c16c804d1106015e017802705b203b4848859d000216dc85581a1035a0e3401d404d804e0b6402681270096000404481e1019a24840ff80be809b00bc01380ed2122012c2ce80010b6e42e485585751bd2013496680570936029422e80d2809b00040ac804d09360332013c02f0b3a009c17087b2804f00bc03a859d25da41d40e38067018a050400080d5019a02ac1f487190bbe39e47408c671aae3a8c013865b1e390316016873d0dee0dcc1774057848a0dea01dc0010a9e19dc14b85d8806b07fc354402f800203142aa803b224e00046f480c50bd2015c0178e7322e6199416b82dd019e0a2401a826d101a1402062c03b224e00046f480011c4e072c1204057805e00ec89380011f1e0cac38c85df22da015c15a836f0afa198432d93831e3a37a4715827f0069015e0178f8f0bbe1c640008ea30cce39b2017c03b000200bc058800b00ae031406580cf0e6a04e43338d52819700ec0178057018a449c000815d1ce619849118110818b1c2c397808300fa47cc05080c480af00ec89380011bd20904065803b00021554000805701a100be01d9127000237a401781ff04821aa471980d10396015e0ae8e72805f00bc01d80ab0226015c32481a10b6e0fb43c44057807600bc0899127000237a402b8799022a002c3548e330632174c0e584c101b6156208ac03b224e0444169832d055e4392089c505015615c43bc85db0b6e17041f783ed0851044601d912701ed00be13d803b224e00046f487190bbe02fc3bf8ea31c561bec73c86670cc200bc7368ea1058e0b2a085c2ef02160632087c1390e6a000406786670d06354a085c02d0dee090a01dc03b04810136057804d0ba60dfa01dc0fb0aee00ec08490d1028d0426333810180023a5a01dc0fb0aee00ec2db859b0002445c00f40fb80024a6433380f99bd21b5c0e581d7189d00ee00084570076035a07bc001052903be01184ba81db1f44097888281d300042cd8278818b0b7c36a913e816303a401680c5016218ec0c582830f3e1aec174818306ea06348f382ee81d318ec354802d0636000407480ed057a142c2d486371d4a334475340ed8636))) (q (q (ReplayFast.packedGroup 6 0xe940038005244a04949c2866124dd001600080b1015a0e940028b9d144a011403881470946002416c8082801302b40588a25008a00041d28005173a002403881370945003600d8001019a011405680b1001a1714001807d0046009c00c8a25074a2e7403887a10705006605685c5008a02d4058839f1f02455c46b80b302de0062013c00d0162000c0134045810e02540808087016202b404083a10002007c333804d1cd2008c019c04d0002366c0a581511aaa347c02d8033206e011480040958036000483b91010199021e0438095000200349374087812a02c405680810742014e09f8052810300040528f810102021c04d853f0162027c7948f2706c6002c1ed8efb018210ec675409f800202947c08081010e026c29f80b11d460d8c00580ba81373a743018ea4810f02942d6809b010e029405680010036020404d80f30bda3e0407080d1021a036c011811b0261026e2b8808100023a8a040c0a51f0214fc00d80ad016200042ef800b013649bc2d685770cce00d404380af009a1a1c011808105024a5c49c92cd0c0a34ba043c0ad0882027c04380f2814b0294080409b9fc649ba048c11f1f01003600d80b10019006623380188017006c058800a80e302fc05a84630031006e05880c70122006c05f806f020e4eb4200401b803601c405a80630122031c05680b1013610047e291071006131a04dc0710122031c0588c951e2e0974774401b818e02c4083809b0cce050488381670036008a0a0c0c7012a024405880af027f02b43b14107812a02c404880c7015a041a04ac0ad0bbd006600c809a81230fa405880ad222200042108541012214fc0638e8f070a318c05a81b5173a2e7c04a8e7d017e12840dd407d815a02c403e4131816205046eb835b0d0e32646bb81431a71003e007804081c3000489d4017802e028404040298052038463f817f19050386014819f044e3b7200ac0bf0029033e32d84b0811f199c04e40898222023c06a408382fa04fc1d180e1026101f602685df045501360448157000200540378e96802b022403e810f002a01347e383e500020efc1c4926e809b020c0268014810700040878089002a41dc1df853f0a9217840e4404d811201f484f4015832e000406780830112043c026801502b2031c90c80c1032e000473e81451cd2336c122815b000612920adc2631d1e0fac7e58de905020764504404d8112043c015800104c602240ac80c100020134001856682b302240abc00104b23a1a0a6ce7d1d0e05fc73b41458112259200ac14508c605640984003802a000a00cc0190005003e00780028027004c0014045808a000a075c0eb000505169e180028267066c001413182be000a035c06b000504be185800281030204001412d9f36000a095d0d90005049e4388002824b0b6c0014123860e000a078c0f1000504863ea8002823f2b74001411d8b76000a08cc1190005045e40a8002822b14ec00141138fba000a088c85d0005043e8d58002821b4554001410ba0a6000a081c58f000503de576800281df221c00140ed90be000a072c7eb0005038e42b800281bf412400140dba266000a068d1b90005033e84080028197414400140c5a096000a061d02d000502fe28b8002816b13ec00140b38a32000a058c45b000502b622c80028153115400140a58d42000a04ec5390005026e29a8002813314cc00140978a62000a038c52f000501be296800280c713fc001405f89fa000a026c003018e020c04480c123560004867801524923a447418caf1cea103c74286a10cb61ffc1118075068a2acc2f540478002366a012c3b901a9008e14382730d0a2c7400182a508b20004743804704b2000c1528273000202ac0118f8f09fa07b423c8237066e4b6c476879f0d761e5c79c81fb0049011e152804d008e015e00184590002035c06a836d23560df40328517084a43740e4404d80060964152830b050e015c13288f908b214e41f080470002445c6f48e8f0c12073c0ec80790272016481c804d053605c202cc8cf027638aa02bc00304b20a94185828700fe011c22c80010fba4f2c1f8819b11fa099486e90911bd217b474d804d8c0e2b9a023c2a5008e00ec12c404780060a9422c8001015202ac02380d5102a1f7429c91ab2796135426b851711fa09644b485ed07e600441ca842500ae235c026859d0426086c10b85c9004208f402c80e702720a9c330846c80b3000c08d81f7218611b202bc6931d25013600182a5015646ac28b88f908b2000402380d512d24f2c47e82870a1214e405488d7009a23c412c82a5002217b400092db0f2e236c07e816b09e611842198e82809b23e44b4821d0cb60e34143813901c60aac47888e9056a17ea025c00309fa165c860852b0bf9011e05c8003054a1164000825920ee0fb49e588fd0bda00fc66f84371d0500fe00184fd0b2e1d9201dc00308b2000406b83ed023100d63538002806322dc001402fa312000a016c05f21b9009e1fb850c8037030c04e40118ec2000a006c5a100173efc000805f0765000e00d80030096002c0c6800d05de18ec8f3818a801700440a086a30016033a006c01b0006012c00881410f2a3e3c2ef80010c1e000c7c785df0002006c1a0857d0e8e012c00687c1053a00b401780350062009c4248011028220ac83a826b108240dc8664035805e) (ReplayFast.packedGroup 6 0x12cc2a8800a8027001c2ef80ab0075002600f8023000e00441f3800d000a044c1f68101008e04ac2598063023a037c05986670cc2196c076801715de11b42d985c905ee079c004802e8023004c008800700fe3e9c2a4853f000a00042ed81c880270014003812f0002177c0e440118022003421a80011d250046008800d0c0e3bda008c0011cfe003421a8f12801f0014000802d00490036002800d1ad2001400c800f1b7a052c75f400d801e0064002800d0026004475f4013800e021403f801f000a40f405f811d026a006a006c00d0025004600280151a59003e052800f0bfe001400084e71d19003e0848005000e0fc41b68011022e00c40138019003e0004014801d01ca003c132822f03922d1481880ca803b04240028011003a382408b8031004e006400f800110fa04ec11780f1001d00a60848007000a0122013c0050002366200ec007000a04240c74013800a3212006c005001a01b4084836c801b007c0118013000a00740aa800d1a81007600280131aba003603680050002035406b83550019004e0098019803e008a009c005029236f2008c65d0201002e003800b008602a4014839706da16cc33c83ff004e004c008866701d5004e054805f017e006402687e7102e019c58a801c8023009c0058043000e02a40149117003e008c0008011005604f41b685e9271a49ec27786610026046c16693830e0612e2015c02b271a1a0a013c00b0086001c054802906da445c07d4021811e01a2005c01f004e001c021800500160fc41ca8393100a008402f8001004600cc04c811501c60a7c0e4842501a6018405b8d550286139c6984033800202ac00b85c68017001c0288005008a007c0288005004e045c04e807f0046028c01b8b4500161984333803304fa03f201bc01f00420144002804b00be02640598023021220ca013c0bf021d00860008007025e014c002802700420e4c02a8385007e00f401b81c8807b014c00f8005022e008458a8aef07260154021803f007a04e4171823501ce22a442492730ef2072201ec2b5022e02741699117109204ec148811b00f2004a01bc01f0046366c00785cb0cde186c07e817108c2054423f402780a600fc0028027013a445c32e8704804f00840028053008600fc88b870f1bd23a3c0ec803c80432e7458a8aef00a60e54021805f004202fc2359229092200c2010c053072a007c011803f000a008409c8b45222e009c0d883710536016474786091141009e0299117007e2122010c021003e0014029802300aa00dc021803f071a004c02080270172086c07b91f1200d009e029804300420e34009803f000a01dc013821900b5009e0298043003e001403f8b9d162a2bbc1c9803f004e016e88b8de9111e222421b8e7f039e388a013c005185e085411c82ad022e009c148402180a60e540d78005173a2c54577803f00be167c92780211f720d1411c83ff085a1c7c05c824b222e1c3c74788cf0c1201ea02ac01f01e1014e021803f000a0fc4003403f800a00fc028c3ed000d00fe028803f00a6088c03a859d068a0892029c0b9008901462b88869021d00fe0d7803e809b033c00c4045822604b2021c007008a010c000810300d62122022c00700860004022806b0205011683b80a9011e03e2021c0070152044c099402987e600a2015d35302764d5200fc0510002001402680070222011406a809d011200ac1be836d071e019400e8053003e0b7c16c865d00861d5c094812080870014026802b06fa011416f8043000e000406a836d00ca0b6425c8deb00a2001402282d905be013400080d5000e0444015836d06fa0e3c029801f056a03d2029c00700020014015804d011203541b68065022e027402281930cc6049a028c2e1008b00040918006807b3afc75a84351d9100d600280c2800700ac152907d000a00d404e86670006018c06f87631d8e052c0aa80391ada2d146464003800a00ac00180e50ec6014201cc1510002347a01ac76320fa371200dc01b006100ae00180050002023c091401f800a018c05580df003d009e12d811a803f1f648464019817e025a006c00d1a4a0554680400d829e054c6d34007800a055a001c003000e00640068b45000e01340118019217a001404e80350cb6199c046801f002601046de84351b6d007e0038019217a00041c6400d801a001c082877f003e134484480050cc2027200fc00d000e043c3bf401b88c64dea00cc007001a02fc00c810f0055006600280c4800f001400080d5001a001401e80550032001c1b690cf0192045c04e80010cce198405e908900460d5401c4019816a017c888400d800a00040a6800501d20014000800d1d0d00560a88dbc801b000474781e51ced002e02f8fa910a6037400e4007800a000404c80bf03d1001602280b5003602c40008005000e0f048a08015017e118c82a88530561001e00280ad000e1dfc00083eb24de001c05880ad000a00dc1d280910089001e05680b10bbe014c08080b10016000c003400b800a013406080450162000402e866101160d7c2474007808a001408080070cce013401180c10002088c08f8661091e00265a28832800f01bc231864d01b1001600d80b100020334002801f008a006c05680b10002002c1e088110a92024c0384005801a000400285750af649ba002c00d0002011405680b1144a)) (q (ReplayFast.packedGroup 3 0x37c00780110752000c1f84011800e01fc002800b022e027400080a1001a011c03981270ec6198c01c8ec6800300340048005000e002c03180df001e000406b80d30196021408e80b301c6000c7c080ff07520fc2006c009001602ac07790390231002e002810b008e00d40068009003e3e0c0058264801b0024023801f000a12cc027800d15fe3c0a004c009008e007c0028001002200840114011806a0004002800901ae011c003801f0046004405f812f01be031408e837d071e12cc02784231d1500460008005001203541b6908d0a7e15240e480570bb9002600380e5003e001c00883e7001a011c004801304ca) (ReplayFast.packedGroup 1 0x7c0118001001a177a000c00d00120014005806301be003c000800306d9000600480050016001c08e80b31f020004053800d00c6))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok28073 : (runProg 6 (evenMask 217) (s28073,get4 s28073 0) p28073).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.H2 := by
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
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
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
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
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
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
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
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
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
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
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
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z571 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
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
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1088 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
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
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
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
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1325 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1346 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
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
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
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
  have Z1415 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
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
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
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
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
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
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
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
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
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
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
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
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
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
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2305 := (m.upC 44 0 [46, 12] (by decide))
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
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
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
  have Z2577 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2587 := (m.upC 50 0 [48, 54, 34] (by decide))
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
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2687 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2745 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2790 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2792 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2793 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2863 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3030 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3034 := (m.upC 58 1 [59, 50, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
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
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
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
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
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
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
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
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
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
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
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
  have Z3950 := (m.poolC true [42] [16, 32] 0 1 (by decide))
  have Z3970 := (m.poolC true [62] [16, 32] 0 1 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4055 := (m.poolC true [11, 14] [32] 0 0 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4058 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4082 := (m.poolC true [11, 35] [16] 1 0 (by decide))
  have Z4083 := (m.poolC true [11, 35] [32] 0 0 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4087 := (m.poolC true [11, 37] [32] 0 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4102 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 62] [16] 1 0 (by decide))
  have Z4119 := (m.poolC true [11, 62] [32] 0 0 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4144 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4151 := (m.poolC true [13, 35] [32] 0 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4163 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4193 := (m.poolC true [14, 21] [16] 0 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4195 := (m.poolC true [14, 21] [32] 0 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4199 := (m.poolC true [14, 22] [32] 0 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4203 := (m.poolC true [14, 25] [32] 0 0 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4207 := (m.poolC true [14, 26] [32] 0 0 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [14, 35] [16] 1 0 (by decide))
  have Z4215 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4218 := (m.poolC true [14, 37] [16] 1 0 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4220 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4226 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4228 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4230 := (m.poolC true [14, 42] [16] 1 0 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4232 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4235 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4263 := (m.poolC true [19, 25] [32] 0 0 (by decide))
  have Z4264 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4274 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4277 := (m.poolC true [19, 37] [16] 0 0 (by decide))
  have Z4280 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4286 := (m.poolC true [19, 41] [16] 1 0 (by decide))
  have Z4288 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4327 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4342 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4430 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4448 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4492 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4562 := (m.poolC true [35, 41] [16] 1 0 (by decide))
  have Z4563 := (m.poolC true [35, 41] [32] 0 0 (by decide))
  have Z4572 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4602 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4618 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4655 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4670 := (m.poolC true [41, 62] [16] 1 0 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4676 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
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
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5926 := (m.poolC false [43] [12, 60] 0 1 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 27] [12] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6001 := (m.poolC false [3, 43] [12] 0 0 (by decide))
  have Z6002 := (m.poolC false [3, 43] [12] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 6] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 43] [12] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 43] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6112 := (m.poolC false [6, 15] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [6, 23] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [6, 27] [12] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 39] [60] 0 1 (by decide))
  have Z6142 := (m.poolC false [6, 43] [12] 1 0 (by decide))
  have Z6144 := (m.poolC false [6, 43] [60] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6152 := (m.poolC false [6, 53] [60] 0 1 (by decide))
  have Z6166 := (m.poolC false [6, 63] [12] 1 0 (by decide))
  have Z6180 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [9, 39] [12] 1 0 (by decide))
  have Z6206 := (m.poolC false [9, 43] [12] 1 0 (by decide))
  have Z6208 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6234 := (m.poolC false [10, 15] [12] 1 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6254 := (m.poolC false [10, 33] [12] 1 0 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6265 := (m.poolC false [10, 43] [12] 0 0 (by decide))
  have Z6266 := (m.poolC false [10, 43] [12] 1 0 (by decide))
  have Z6268 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6290 := (m.poolC false [10, 63] [12] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [12] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [12] 1 0 (by decide))
  have Z6304 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6306 := (m.poolC false [15, 27] [12] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6321 := (m.poolC false [15, 43] [12] 0 0 (by decide))
  have Z6322 := (m.poolC false [15, 43] [12] 1 0 (by decide))
  have Z6324 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6326 := (m.poolC false [15, 51] [12] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6332 := (m.poolC false [15, 53] [60] 0 1 (by decide))
  have Z6336 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 43] [12] 1 0 (by decide))
  have Z6376 := (m.poolC false [17, 43] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 53] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 63] [12] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 27] [12] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 39] [12] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 43] [12] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 63] [12] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6466 := (m.poolC false [23, 43] [12] 1 0 (by decide))
  have Z6468 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6473 := (m.poolC false [23, 53] [12] 0 0 (by decide))
  have Z6476 := (m.poolC false [23, 53] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6490 := (m.poolC false [23, 63] [12] 1 0 (by decide))
  have Z6498 := (m.poolC false [27, 34] [12] 1 0 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [27, 39] [12] 1 0 (by decide))
  have Z6506 := (m.poolC false [27, 43] [12] 1 0 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6541 := (m.poolC false [33, 43] [12] 0 0 (by decide))
  have Z6542 := (m.poolC false [33, 43] [12] 1 0 (by decide))
  have Z6544 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6573 := (m.poolC false [34, 43] [12] 0 0 (by decide))
  have Z6574 := (m.poolC false [34, 43] [12] 1 0 (by decide))
  have Z6576 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 54] [12] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 63] [12] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6601 := (m.poolC false [39, 43] [12] 0 0 (by decide))
  have Z6604 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6629 := (m.poolC false [43, 51] [12] 0 0 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [43, 53] [12] 1 0 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [43, 54] [12] 1 0 (by decide))
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6642 := (m.poolC false [43, 57] [12] 1 0 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6650 := (m.poolC false [43, 63] [12] 1 0 (by decide))
  have Z6652 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [54, 58] [12] 1 0 (by decide))
  have Z6710 := (m.poolC false [58, 63] [12] 1 0 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 58] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 43, 58] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 10, 53] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 18, 23] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 27] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 43] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 27, 34] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 27, 43] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 27, 58] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 10, 53] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 54, 63] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [10, 15, 53] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [10, 18, 53] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [10, 23, 53] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 23, 58] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [10, 33, 53] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [10, 43, 53] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [10, 51, 53] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [10, 53, 63] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [10, 54, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 57] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 43, 53] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 43, 57] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 43, 58] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 53, 57] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 58] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 58] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 43, 57] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 43, 58] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 53, 54] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 63] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 58] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 43, 58] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 58, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 34, 58] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [27, 43, 58] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [27, 54, 58] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 58] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [43, 51, 58] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [43, 53, 54] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 53, 58] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [43, 53, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [43, 54, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [43, 57, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  intro h15 h24 h39 h44 h56 h62 h64 h72 h79 h80 h84 h86 h103 h108 h120 h124 h126
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u39 := posOk (f:=f) (i:=39) ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mpr h39)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u8 := (R u72 Z353 72)
  have u29 := Z1466
  have u93 := Z1467
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u60 := (R u124 Z3052 124)
  have u61 := (R u62 (R u45 (R u29 Z3115 29) 45) 62)
  have good : Claims4 f s28073 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R (R (R Z4194 u15 15) u79 79) u86 86),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z1175,(R (R Z5298 u15 15) u79 79),Z1175,Z1175⟩,⟨(R u109 Z1906 109),(R (R (R Z6650 u44 44) u64 64) u108 108),(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨(R (R Z2838 u103 103) u120 120),Z7522,(R (R Z2838 u103 103) u120 120),(R (R Z2838 u103 103) u120 120)⟩⟩,⟨⟨Z176,Z4432,Z176,Z176⟩,⟨Z1370,Z5541,Z1370,Z1370⟩,⟨(R Z2162 u44 44),Z6848,(R Z2162 u44 44),(R Z2162 u44 44)⟩,⟨(R (R u62 (R Z3182 u61 61) 62) u64 64),(R Z7655 u24 24),(R (R u62 (R Z3182 u61 61) 62) u64 64),(R (R u62 (R Z3182 u61 61) 62) u64 64)⟩⟩,⟨⟨Z495,(R Z4942 u84 84),Z495,Z495⟩,⟨(R u93 Z1491 93),Z6072,(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u109 Z2360 109),(R Z7194 u80 80),(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨Z3581,(R (R Z7797 u44 44) u108 108),Z3581,Z3581⟩⟩,⟨⟨(R Z719 u80 80),Z5186,(R Z719 u80 80),(R Z719 u80 80)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z6408,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2557 113),(R Z7405 u80 80),(R u113 Z2557 113),(R u113 Z2557 113)⟩,Z3866⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R Z4216 u15 15) u79 79),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1196,(R Z5351 u84 84),Z1196,Z1196⟩,⟨Z1963,Z6761,Z1963,Z1963⟩,⟨(R u62 Z2965 62),(R Z7567 u24 24),(R u62 Z2965 62),(R u62 Z2965 62)⟩⟩,⟨⟨(R u72 Z275 72),Z4527,(R u72 Z275 72),(R u72 Z275 72)⟩,⟨Z1400,Z5619,Z1400,Z1400⟩,⟨Z2229,(R Z6880 u64 64),Z2229,Z2229⟩,⟨(R u124 Z3296 124),(R Z7679 u24 24),(R u124 Z3296 124),(R u124 Z3296 124)⟩⟩,⟨⟨Z511,Z4990,Z511,Z511⟩,⟨(R u62 (R u29 Z1507 29) 62),(R (R Z6144 u44 44) u108 108),(R u62 (R u29 Z1507 29) 62),(R u62 (R u29 Z1507 29) 62)⟩,⟨(R (R Z2456 u44 44) u64 64),(R Z7233 u24 24),(R (R Z2456 u44 44) u64 64),(R (R Z2456 u44 44) u64 64)⟩,⟨Z3639,(R (R (R Z7829 u44 44) u64 64) u108 108),Z3639,Z3639⟩⟩,⟨⟨Z907,(R (R (R Z5212 u15 15) u79 79) u86 86),Z907,Z907⟩,⟨Z1759,(R Z6472 u24 24),Z1759,Z1759⟩,⟨(R u113 Z2613 113),(R (R Z7430 u24 24) u80 80),(R u113 Z2613 113),(R u113 Z2613 113)⟩,Z3950⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z4254 u84 84) u86 86),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1307,(R Z5385 u84 84),Z1307,Z1307⟩,⟨Z2030,Z6793,Z2030,Z2030⟩,⟨(R u124 Z3030 124),Z7597,(R u124 Z3030 124),(R u124 Z3030 124)⟩⟩,⟨⟨(R u72 Z386 72),Z4603,(R u72 Z386 72),(R u72 Z386 72)⟩,⟨Z1421,Z5712,Z1421,Z1421⟩,⟨(R u45 Z2303 45),Z7057,(R u45 Z2303 45),(R u45 Z2303 45)⟩,⟨Z3357,Z7706,Z3357,Z3357⟩⟩,⟨⟨Z565,(R (R Z5062 u15 15) u79 79),Z565,Z565⟩,⟨(R u93 Z1581 93),(R (R Z6266 u44 44) u108 108),(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u113 Z2507 113),(R Z7299 u80 80),(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z3719⟩,⟨⟨(R Z983 u84 84),(R (R Z5236 u15 15) u79 79),(R Z983 u84 84),(R Z983 u84 84)⟩,⟨Z1815,(R (R Z6544 u44 44) u108 108),Z1815,Z1815⟩,⟨(R u113 Z2713 113),(R Z7464 u80 80),(R u113 Z2713 113),(R u113 Z2713 113)⟩,Z4094⟩⟩,⟨⟨⟨(R u65 Z125 65),(R Z4296 u84 84),(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1345,(R Z5454 u86 86),Z1345,Z1345⟩,⟨(R u45 Z2084 45),(R Z6820 u24 24),(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨(R u124 Z3089 124),(R Z7626 u64 64),(R u124 Z3089 124),(R u124 Z3089 124)⟩⟩,⟨⟨(R u65 Z441 65),Z4911,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u124 Z1458 124),(R Z5972 u80 80),(R u124 Z1458 124),(R u124 Z1458 124)⟩,⟨(R u109 Z2326 109),Z7119,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3506,Z7742,Z3506,Z3506⟩⟩,⟨⟨(R Z612 u80 80),Z5116,(R Z612 u80 80),(R Z612 u80 80)⟩,⟨Z1645,(R Z6336 u80 80),Z1645,Z1645⟩,⟨(R u49 Z2525 49),Z7349,(R u49 Z2525 49),(R u49 Z2525 49)⟩,Z3767⟩,⟨⟨Z1042,(R (R Z5261 u15 15) u79 79),Z1042,Z1042⟩,⟨Z1848,(R (R Z6601 u44 44) u108 108),Z1848,Z1848⟩,⟨(R (R Z2785 u86 86) u126 126),Z7496,(R (R Z2785 u86 86) u126 126),(R (R Z2785 u86 86) u126 126)⟩,Z4148⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z4199 u15 15) u79 79),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1180,(R (R Z5316 u84 84) u86 86),Z1180,Z1180⟩,⟨Z1936,Z6664,Z1936,Z1936⟩,⟨(R u56 Z2852 56),(R (R Z7539 u44 44) u108 108),(R u56 Z2852 56),(R u56 Z2852 56)⟩⟩,⟨⟨(R u72 Z185 72),Z4451,(R u72 Z185 72),(R u72 Z185 72)⟩,⟨Z1382,Z5571,Z1382,Z1382⟩,⟨(R Z2183 u108 108),(R Z6862 u64 64),(R Z2183 u108 108),(R Z2183 u108 108)⟩,⟨(R (R Z3233 u61 61) u64 64),(R Z7661 u24 24),(R (R Z3233 u61 61) u64 64),(R (R Z3233 u61 61) u64 64)⟩⟩,⟨⟨Z499,(R Z4952 u86 86),Z499,Z499⟩,⟨(R u93 Z1495 93),Z6088,(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨Z2382,(R Z7198 u80 80),Z2382,Z2382⟩,⟨Z3591,(R (R (R Z7802 u44 44) u64 64) u108 108),Z3591,Z3591⟩⟩,⟨⟨Z790,(R (R (R Z5196 u15 15) u79 79) u84 84),Z790,Z790⟩,⟨Z1729,(R (R Z6422 u44 44) u108 108),Z1729,Z1729⟩,⟨(R u49 Z2577 49),(R (R Z7411 u24 24) u80 80),(R u49 Z2577 49),(R u49 Z2577 49)⟩,Z3875⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z4226 u15 15) u79 79),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1200,(R Z5363 u84 84),Z1200,Z1200⟩,⟨Z1972,Z6774,Z1972,Z1972⟩,⟨(R u124 Z2986 124),(R Z7572 u24 24),(R u124 Z2986 124),(R u124 Z2986 124)⟩⟩,⟨⟨(R u72 Z286 72),Z4550,(R u72 Z286 72),(R u72 Z286 72)⟩,⟨Z1407,Z5646,Z1407,Z1407⟩,⟨Z2235,(R Z6936 u80 80),Z2235,Z2235⟩,⟨(R (R Z3314 u120 120) u126 126),Z7688,(R (R Z3314 u120 120) u126 126),(R (R Z3314 u120 120) u126 126)⟩⟩,⟨⟨Z542,Z5014,Z542,Z542⟩,⟨(R u93 Z1527 93),(R Z6166 u64 64),(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R (R Z2460 u44 44) u64 64),(R (R Z7258 u44 44) u108 108),(R (R Z2460 u44 44) u64 64),(R (R Z2460 u44 44) u64 64)⟩,⟨Z3674,(R Z7839 u64 64),Z3674,Z3674⟩⟩,⟨⟨(R (R Z931 u84 84) u86 86),(R (R (R Z5217 u15 15) u79 79) u86 86),(R (R Z931 u84 84) u86 86),(R (R Z931 u84 84) u86 86)⟩,⟨Z1763,(R (R Z6490 u24 24) u64 64),Z1763,Z1763⟩,⟨(R u113 Z2617 113),(R (R (R Z7437 u44 44) u80 80) u108 108),(R u113 Z2617 113),(R u113 Z2617 113)⟩,(R (R Z4055 u15 15) u79 79)⟩⟩,⟨⟨⟨(R u1 Z90 1),(R Z4262 u84 84),(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z1321,(R Z5411 u84 84),Z1321,Z1321⟩,⟨(R u56 (R u39 Z2036 39) 56),Z6800,(R u56 (R u39 Z2036 39) 56),(R u56 (R u39 Z2036 39) 56)⟩,⟨(R u124 Z3034 124),Z7606,(R u124 Z3034 124),(R u124 Z3034 124)⟩⟩,⟨⟨(R u72 Z395 72),Z4620,(R u72 Z395 72),(R u72 Z395 72)⟩,⟨Z1430,Z5732,Z1430,Z1430⟩,⟨(R u109 Z2314 109),(R Z7083 u24 24),(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3452,(R (R Z7714 u44 44) u108 108),Z3452,Z3452⟩⟩,⟨⟨Z570,(R (R Z5067 u15 15) u79 79),Z570,Z570⟩,⟨(R u93 Z1594 93),(R Z6290 u64 64),(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u113 Z2511 113),(R (R Z7306 u64 64) u80 80),(R u113 Z2511 113),(R u113 Z2511 113)⟩,Z3735⟩,⟨⟨Z988,(R (R Z5241 u15 15) u79 79),Z988,Z988⟩,⟨Z1821,Z6572,Z1821,Z1821⟩,⟨Z2731,(R (R (R Z7471 u44 44) u80 80) u108 108),Z2731,Z2731⟩,Z4119⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z4326 u86 86),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1350,(R Z5467 u86 86),Z1350,Z1350⟩,⟨(R u109 Z2121 109),(R Z6826 u24 24),(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨(R u124 (R Z3099 u108 108) 124),(R (R (R Z7636 u24 24) u44 44) u108 108),(R u124 (R Z3099 u108 108) 124),(R u124 (R Z3099 u108 108) 124)⟩⟩,⟨⟨Z459,(R (R (R Z4922 u15 15) u79 79) u86 86),Z459,Z459⟩,⟨(R u29 Z1473 29),Z5996,(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u45 Z2331 45),(R (R Z7145 u44 44) u108 108),(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z3530,(R (R (R Z7753 u44 44) u64 64) u108 108),Z3530,Z3530⟩⟩,⟨⟨(R (R Z617 u80 80) u108 108),Z5128,(R (R Z617 u80 80) u108 108),(R (R Z617 u80 80) u108 108)⟩,⟨Z1654,Z6358,Z1654,Z1654⟩,⟨(R u49 Z2529 49),(R (R Z7370 u44 44) u108 108),(R u49 Z2529 49),(R u49 Z2529 49)⟩,Z3794⟩,⟨⟨(R u93 Z1088 93),(R (R Z5268 u15 15) u79 79),(R u93 Z1088 93),(R u93 Z1088 93)⟩,⟨Z1856,Z6616,Z1856,Z1856⟩,⟨(R u56 Z2792 56),(R (R (R Z7505 u24 24) u44 44) u108 108),(R u56 Z2792 56),(R u56 Z2792 56)⟩,Z4156⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z4206 u15 15) u79 79),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1184,(R Z5333 u84 84),Z1184,Z1184⟩,⟨Z1945,Z6694,Z1945,Z1945⟩,⟨(R (R u56 (R Z2865 u24 24) 56) u64 64),(R (R Z7549 u44 44) u108 108),(R (R u56 (R Z2865 u24 24) 56) u64 64),(R (R u56 (R Z2865 u24 24) 56) u64 64)⟩⟩,⟨⟨(R u65 Z227 65),Z4492,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1388,Z5588,Z1388,Z1388⟩,⟨Z2187,(R (R Z6866 u44 44) u108 108),Z2187,Z2187⟩,⟨Z3242,(R (R (R Z7668 u24 24) u44 44) u108 108),Z3242,Z3242⟩⟩,⟨⟨Z503,(R Z4960 u86 86),Z503,Z503⟩,⟨(R u93 Z1499 93),Z6118,(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u45 (R u39 Z2393 39) 45),Z7206,(R u45 (R u39 Z2393 39) 45),(R u45 (R u39 Z2393 39) 45)⟩,⟨Z3614,(R (R Z7818 u44 44) u108 108),Z3614,Z3614⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R (R (R Z5201 u15 15) u79 79) u84 84),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1737,Z6432,Z1737,Z1737⟩,⟨(R u49 Z2589 49),(R Z7417 u80 80),(R u49 Z2589 49),(R u49 Z2589 49)⟩,Z3879⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z4231 u15 15) u79 79),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u29 Z1255 29),(R Z5368 u84 84),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z1976,(R Z6782 u80 80),Z1976,Z1976⟩,⟨Z2999,(R Z7576 u24 24),Z2999,Z2999⟩⟩,⟨⟨Z300,Z4563,Z300,Z300⟩,⟨Z1411,Z5658,Z1411,Z1411⟩,⟨(R Z2239 u108 108),(R (R (R Z6975 u24 24) u44 44) u108 108),(R Z2239 u108 108),(R Z2239 u108 108)⟩,⟨Z3326,(R Z7696 u64 64),Z3326,Z3326⟩⟩,⟨⟨Z554,Z5023,Z554,Z554⟩,⟨Z1553,(R (R Z6206 u44 44) u108 108),Z1553,Z1553⟩,⟨(R Z2482 u108 108),(R (R Z7274 u44 44) u108 108),(R Z2482 u108 108),(R Z2482 u108 108)⟩,Z3682⟩,⟨⟨Z936,(R (R Z5224 u15 15) u79 79),Z936,Z936⟩,⟨(R u39 Z1782 39),(R (R Z6506 u44 44) u108 108),(R u39 Z1782 39),(R u39 Z1782 39)⟩,⟨(R Z2652 u60 60),(R (R (R Z7446 u44 44) u80 80) u108 108),(R Z2652 u60 60),(R Z2652 u60 60)⟩,Z4070⟩⟩,⟨⟨⟨(R u1 Z100 1),(R Z4270 u84 84),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1327,(R Z5430 u86 86),Z1327,Z1327⟩,⟨(R u56 Z2044 56),Z6807,(R u56 Z2044 56),(R u56 Z2044 56)⟩,⟨Z3044,(R (R Z7614 u44 44) u108 108),Z3044,Z3044⟩⟩,⟨⟨(R u72 Z402 72),Z4656,(R u72 Z402 72),(R u72 Z402 72)⟩,⟨Z1442,Z5778,Z1442,Z1442⟩,⟨(R u109 Z2318 109),Z7091,(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨Z3458,Z7718,Z3458,Z3458⟩⟩,⟨⟨Z577,(R Z5078 u84 84),Z577,Z577⟩,⟨(R Z1627 u24 24),(R Z6306 u80 80),(R Z1627 u24 24),(R Z1627 u24 24)⟩,⟨(R u113 Z2515 113),Z7327,(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3756⟩,⟨⟨Z997,(R (R Z5248 u15 15) u79 79),Z997,Z997⟩,⟨Z1828,Z6578,Z1828,Z1828⟩,⟨(R u62 (R u56 Z2748 56) 62),(R Z7479 u80 80),(R u62 (R u56 Z2748 56) 62),(R u62 (R u56 Z2748 56) 62)⟩,(R Z4126 u84 84)⟩⟩,⟨⟨⟨(R Z162 u8 8),(R Z4342 u86 86),(R Z162 u8 8),(R Z162 u8 8)⟩,⟨Z1355,(R Z5480 u86 86),Z1355,Z1355⟩,⟨Z2144,Z6830,Z2144,Z2144⟩,⟨(R u124 (R Z3103 u108 108) 124),(R Z7641 u24 24),(R u124 (R Z3103 u108 108) 124),(R u124 (R Z3103 u108 108) 124)⟩⟩,⟨⟨Z475,(R (R Z4926 u15 15) u79 79),Z475,Z475⟩,⟨(R (R u29 Z1483 29) u61 61),Z6006,(R (R u29 Z1483 29) u61 61),(R (R u29 Z1483 29) u61 61)⟩,⟨(R u62 (R u45 Z2335 45) 62),(R Z7176 u24 24),(R u62 (R u45 Z2335 45) 62),(R u62 (R u45 Z2335 45) 62)⟩,⟨Z3538,Z7771,Z3538,Z3538⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z5142,(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R Z1658 u80 80),(R (R Z6374 u44 44) u108 108),(R Z1658 u80 80),(R Z1658 u80 80)⟩,⟨(R u113 Z2549 113),(R (R (R Z7382 u44 44) u64 64) u108 108),(R u113 Z2549 113),(R u113 Z2549 113)⟩,Z3827⟩,⟨⟨(R Z1117 u24 24),(R (R Z5276 u15 15) u79 79),(R Z1117 u24 24),(R Z1117 u24 24)⟩,⟨(R Z1865 u108 108),(R (R Z6632 u44 44) u108 108),(R Z1865 u108 108),(R Z1865 u108 108)⟩,⟨(R u56 (R u39 Z2797 39) 56),(R Z7509 u24 24),(R u56 (R u39 Z2797 39) 56),(R u56 (R u39 Z2797 39) 56)⟩,Z4168⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R (R Z4211 u15 15) u79 79),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1192,(R Z5341 u84 84),Z1192,Z1192⟩,⟨Z1949,(R Z6749 u80 80),Z1949,Z1949⟩,⟨Z2942,Z7557,Z2942,Z2942⟩⟩,⟨⟨Z256,Z4518,Z256,Z256⟩,⟨Z1393,Z5603,Z1393,Z1393⟩,⟨Z2209,(R Z6873 u64 64),Z2209,Z2209⟩,⟨Z3259,(R Z7673 u24 24),Z3259,Z3259⟩⟩,⟨⟨Z507,Z4980,Z507,Z507⟩,⟨(R u29 Z1503 29),Z6132,(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u109 Z2411 109),Z7224,(R u109 Z2411 109),(R u109 Z2411 109)⟩,⟨Z3619,(R (R Z7823 u44 44) u108 108),Z3619,Z3619⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R (R (R Z5208 u15 15) u79 79) u86 86),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1752,(R Z6456 u24 24),Z1752,Z1752⟩,⟨(R u113 Z2603 113),(R (R Z7426 u24 24) u80 80),(R u113 Z2603 113),(R u113 Z2603 113)⟩,Z3883⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z4236 u15 15) u79 79),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u93 Z1292 93),(R Z5376 u84 84),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R u39 Z1987 39),(R Z6787 u80 80),(R u39 Z1987 39),(R u39 Z1987 39)⟩,⟨(R Z3020 u60 60),Z7582,(R Z3020 u60 60),(R Z3020 u60 60)⟩⟩,⟨⟨(R u72 Z380 72),Z4595,(R u72 Z380 72),(R u72 Z380 72)⟩,⟨Z1415,Z5671,Z1415,Z1415⟩,⟨(R u45 Z2298 45),(R (R Z7002 u44 44) u108 108),(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨Z3337,Z7702,Z3337,Z3337⟩⟩,⟨⟨(R Z561 u79 79),(R (R (R Z5058 u15 15) u79 79) u86 86),(R Z561 u79 79),(R Z561 u79 79)⟩,⟨(R u29 Z1564 29),Z6242,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R (R Z2486 u80 80) u108 108),(R Z7289 u64 64),(R (R Z2486 u80 80) u108 108),(R (R Z2486 u80 80) u108 108)⟩,Z3710⟩,⟨⟨Z960,(R (R Z5229 u15 15) u79 79),Z960,Z960⟩,⟨Z1811,Z6536,Z1811,Z1811⟩,⟨Z2681,(R Z7457 u80 80),Z2681,Z2681⟩,Z4083⟩⟩,⟨⟨⟨(R u65 Z115 65),(R Z4286 u84 84),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1333,(R Z5437 u86 86),Z1333,Z1333⟩,⟨(R u72 Z2071 72),Z6813,(R u72 Z2071 72),(R u72 Z2071 72)⟩,⟨(R u124 Z3082 124),Z7618,(R u124 Z3082 124),(R u124 Z3082 124)⟩⟩,⟨⟨Z406,Z4692,Z406,Z406⟩,⟨(R u124 Z1449 124),Z5846,(R u124 Z1449 124),(R u124 Z1449 124)⟩,⟨(R u109 Z2322 109),(R (R Z7100 u44 44) u108 108),(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3495,(R Z7731 u64 64),Z3495,Z3495⟩⟩,⟨⟨Z593,(R Z5092 u86 86),Z593,Z593⟩,⟨(R (R Z1631 u24 24) u64 64),(R (R (R Z6324 u44 44) u80 80) u108 108),(R (R Z1631 u24 24) u64 64),(R (R Z1631 u24 24) u64 64)⟩,⟨(R u113 Z2519 113),(R Z7341 u24 24),(R u113 Z2519 113),(R u113 Z2519 113)⟩,Z3762⟩,⟨⟨Z1004,(R (R Z5253 u15 15) u79 79),Z1004,Z1004⟩,⟨Z1837,Z6588,Z1837,Z1837⟩,⟨(R (R Z2781 u120 120) u126 126),(R Z7489 u24 24),(R (R Z2781 u120 120) u126 126),(R (R Z2781 u120 120) u126 126)⟩,Z4138⟩⟩,⟨⟨⟨(R Z166 u8 8),(R Z4368 u86 86),(R Z166 u8 8),(R Z166 u8 8)⟩,⟨Z1359,(R Z5502 u86 86),Z1359,Z1359⟩,⟨(R Z2157 u44 44),Z6834,(R Z2157 u44 44),(R Z2157 u44 44)⟩,⟨(R u109 (R u93 Z3151 93) 109),(R Z7647 u24 24),(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨Z488,(R (R Z4931 u15 15) u79 79),Z488,Z488⟩,⟨(R u93 Z1487 93),Z6040,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u62 (R u45 Z2339 45) 62),(R Z7187 u64 64),(R u62 (R u45 Z2339 45) 62),(R u62 (R u45 Z2339 45) 62)⟩,⟨Z3568,(R (R (R Z7781 u44 44) u64 64) u108 108),Z3568,Z3568⟩⟩,⟨⟨Z695,Z5159,Z695,Z695⟩,⟨(R u49 (R u1 Z1678 1) 49),Z6392,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2553 113),(R Z7398 u80 80),(R u113 Z2553 113),(R u113 Z2553 113)⟩,Z3848⟩,⟨⟨Z1148,(R (R Z5284 u15 15) u79 79),Z1148,Z1148⟩,⟨(R Z1869 u108 108),(R (R Z6640 u44 44) u108 108),(R Z1869 u108 108),(R Z1869 u108 108)⟩,⟨(R (R Z2834 u103 103) u120 120),(R (R Z7515 u44 44) u108 108),(R (R Z2834 u103 103) u120 120),(R (R Z2834 u103 103) u120 120)⟩,Z4188⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),(R (R (R Z4195 u15 15) u79 79) u86 86),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1177,(R (R Z5302 u15 15) u79 79),Z1177,Z1177⟩,⟨(R u109 Z1917 109),(R (R (R Z6652 u44 44) u64 64) u108 108),(R u109 Z1917 109),(R u109 Z1917 109)⟩,⟨(R u56 Z2841 56),(R (R Z7532 u44 44) u108 108),(R u56 Z2841 56),(R u56 Z2841 56)⟩⟩,⟨⟨(R u72 Z178 72),Z4442,(R u72 Z178 72),(R u72 Z178 72)⟩,⟨Z1374,Z5554,Z1374,Z1374⟩,⟨Z2170,(R (R Z6849 u44 44) u108 108),Z2170,Z2170⟩,⟨(R u62 (R Z3183 u61 61) 62),(R Z7656 u24 24),(R u62 (R Z3183 u61 61) 62),(R u62 (R Z3183 u61 61) 62)⟩⟩,⟨⟨Z496,(R Z4945 u84 84),Z496,Z496⟩,⟨(R u93 Z1492 93),(R (R Z6074 u44 44) u108 108),(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u109 Z2362 109),(R (R (R Z7195 u44 44) u80 80) u108 108),(R u109 Z2362 109),(R u109 Z2362 109)⟩,⟨Z3582,(R (R Z7798 u44 44) u108 108),Z3582,Z3582⟩⟩,⟨⟨(R Z720 u80 80),(R (R (R (R Z5193 u15 15) u79 79) u84 84) u86 86),(R Z720 u80 80),(R Z720 u80 80)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z6414,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2558 113),(R Z7406 u80 80),(R u113 Z2558 113),(R u113 Z2558 113)⟩,Z3868⟩⟩,⟨⟨⟨Z35,(R (R Z4218 u15 15) u79 79),Z35,Z35⟩,⟨Z1197,(R Z5352 u84 84),Z1197,Z1197⟩,⟨Z1967,(R Z6763 u64 64),Z1967,Z1967⟩,⟨(R Z2970 u60 60),(R Z7569 u24 24),(R Z2970 u60 60),(R Z2970 u60 60)⟩⟩,⟨⟨(R u72 Z277 72),Z4528,(R u72 Z277 72),(R u72 Z277 72)⟩,⟨Z1401,Z5620,Z1401,Z1401⟩,⟨Z2230,(R Z6905 u24 24),Z2230,Z2230⟩,⟨(R u124 Z3297 124),(R (R Z7681 u24 24) u64 64),(R u124 Z3297 124),(R u124 Z3297 124)⟩⟩,⟨⟨Z512,Z4992,Z512,Z512⟩,⟨(R u29 Z1508 29),Z6146,(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R Z2457 u44 44),Z7239,(R Z2457 u44 44),(R Z2457 u44 44)⟩,⟨Z3642,(R (R (R Z7831 u44 44) u64 64) u108 108),Z3642,Z3642⟩⟩,⟨⟨Z908,(R (R (R Z5213 u15 15) u79 79) u86 86),Z908,Z908⟩,⟨Z1760,(R Z6473 u24 24),Z1760,Z1760⟩,⟨(R u113 Z2614 113),(R (R (R Z7433 u24 24) u64 64) u80 80),(R u113 Z2614 113),(R u113 Z2614 113)⟩,Z3970⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z4256 u84 84) u86 86),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1309,(R Z5389 u84 84),Z1309,Z1309⟩,⟨(R u39 Z2032 39),(R Z6794 u24 24),(R u39 Z2032 39),(R u39 Z2032 39)⟩,⟨(R u124 Z3031 124),(R (R Z7598 u44 44) u108 108),(R u124 Z3031 124),(R u124 Z3031 124)⟩⟩,⟨⟨(R u72 Z389 72),Z4604,(R u72 Z389 72),(R u72 Z389 72)⟩,⟨Z1424,Z5718,Z1424,Z1424⟩,⟨(R u45 Z2305 45),(R Z7071 u80 80),(R u45 Z2305 45),(R u45 Z2305 45)⟩,⟨Z3372,Z7707,Z3372,Z3372⟩⟩,⟨⟨Z566,(R (R Z5063 u15 15) u79 79),Z566,Z566⟩,⟨(R u93 Z1583 93),(R (R Z6268 u44 44) u108 108),(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨(R u113 Z2508 113),(R (R (R Z7300 u44 44) u80 80) u108 108),(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z3721⟩,⟨⟨(R Z984 u84 84),(R (R Z5237 u15 15) u79 79),(R Z984 u84 84),(R Z984 u84 84)⟩,⟨(R Z1817 u103 103),Z6548,(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u113 Z2714 113),(R (R (R Z7468 u44 44) u80 80) u108 108),(R u113 Z2714 113),(R u113 Z2714 113)⟩,Z4102⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z4312 u84 84),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1346,(R Z5455 u86 86),Z1346,Z1346⟩,⟨(R u109 Z2110 109),(R (R (R Z6822 u24 24) u44 44) u108 108),(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨(R u124 Z3091 124),(R Z7629 u64 64),(R u124 Z3091 124),(R u124 Z3091 124)⟩⟩,⟨⟨(R u65 Z446 65),Z4912,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R Z1460 u84 84),Z5974,(R Z1460 u84 84),(R Z1460 u84 84)⟩,⟨(R u109 Z2328 109),(R (R Z7121 u44 44) u108 108),(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z3512,Z7743,Z3512,Z3512⟩⟩,⟨⟨(R (R Z613 u80 80) u108 108),Z5117,(R (R Z613 u80 80) u108 108),(R (R Z613 u80 80) u108 108)⟩,⟨Z1647,Z6350,Z1647,Z1647⟩,⟨(R u49 Z2526 49),(R Z7352 u64 64),(R u49 Z2526 49),(R u49 Z2526 49)⟩,Z3771⟩,⟨⟨(R u29 Z1044 29),(R (R Z5262 u15 15) u79 79),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1850,(R (R Z6604 u44 44) u108 108),Z1850,Z1850⟩,⟨(R (R (R Z2786 u86 86) u120 120) u126 126),(R Z7500 u64 64),(R (R (R Z2786 u86 86) u120 120) u126 126),(R (R (R Z2786 u86 86) u120 120) u126 126)⟩,Z4151⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z4202 u15 15) u79 79),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1181,(R (R Z5318 u84 84) u86 86),Z1181,Z1181⟩,⟨Z1937,Z6668,Z1937,Z1937⟩,⟨(R (R u56 (R Z2862 u24 24) 56) u64 64),(R (R Z7546 u44 44) u108 108),(R (R u56 (R Z2862 u24 24) 56) u64 64),(R (R u56 (R Z2862 u24 24) 56) u64 64)⟩⟩,⟨⟨(R Z191 u84 84),Z4452,(R Z191 u84 84),(R Z191 u84 84)⟩,⟨Z1383,Z5576,Z1383,Z1383⟩,⟨(R Z2184 u108 108),(R (R Z6863 u44 44) u108 108),(R Z2184 u108 108),(R Z2184 u108 108)⟩,⟨(R (R Z3234 u61 61) u64 64),(R Z7662 u24 24),(R (R Z3234 u61 61) u64 64),(R (R Z3234 u61 61) u64 64)⟩⟩,⟨⟨Z500,(R Z4955 u86 86),Z500,Z500⟩,⟨(R u93 Z1496 93),Z6106,(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u45 Z2383 45),(R Z7199 u80 80),(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨Z3594,Z7804,Z3594,Z3594⟩⟩,⟨⟨Z793,(R (R (R Z5197 u15 15) u79 79) u84 84),Z793,Z793⟩,⟨Z1730,(R (R Z6424 u44 44) u108 108),Z1730,Z1730⟩,⟨(R u49 Z2578 49),(R Z7412 u80 80),(R u49 Z2578 49),(R u49 Z2578 49)⟩,Z3876⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R Z4227 u15 15) u79 79),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u72 Z1235 72),(R Z5364 u84 84),(R u72 Z1235 72),(R u72 Z1235 72)⟩,⟨Z1973,(R Z6778 u64 64),Z1973,Z1973⟩,⟨(R u124 Z2987 124),(R Z7573 u24 24),(R u124 Z2987 124),(R u124 Z2987 124)⟩⟩,⟨⟨(R u72 Z288 72),Z4551,(R u72 Z288 72),(R u72 Z288 72)⟩,⟨Z1408,Z5653,Z1408,Z1408⟩,⟨(R Z2236 u108 108),Z6946,(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨Z3317,Z7689,Z3317,Z3317⟩⟩,⟨⟨Z546,Z5015,Z546,Z546⟩,⟨(R u93 Z1529 93),Z6180,(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R (R Z2461 u44 44) u64 64),Z7260,(R (R Z2461 u44 44) u64 64),(R (R Z2461 u44 44) u64 64)⟩,⟨Z3675,(R Z7845 u64 64),Z3675,Z3675⟩⟩,⟨⟨(R (R Z932 u84 84) u86 86),(R (R (R Z5221 u15 15) u79 79) u86 86),(R (R Z932 u84 84) u86 86),(R (R Z932 u84 84) u86 86)⟩,⟨Z1765,Z6498,Z1765,Z1765⟩,⟨Z2626,(R Z7438 u80 80),Z2626,Z2626⟩,(R (R Z4056 u15 15) u79 79)⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z4263 u84 84),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1322,(R Z5419 u86 86),Z1322,Z1322⟩,⟨(R u56 (R u39 Z2038 39) 56),Z6801,(R u56 (R u39 Z2038 39) 56),(R u56 (R u39 Z2038 39) 56)⟩,⟨(R u124 Z3035 124),Z7607,(R u124 Z3035 124),(R u124 Z3035 124)⟩⟩,⟨⟨(R u72 Z398 72),Z4651,(R u72 Z398 72),(R u72 Z398 72)⟩,⟨(R Z1437 u60 60),Z5733,(R Z1437 u60 60),(R Z1437 u60 60)⟩,⟨(R u109 Z2315 109),Z7086,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3454,(R (R Z7715 u44 44) u108 108),Z3454,Z3454⟩⟩,⟨⟨Z571,(R (R Z5068 u15 15) u79 79),Z571,Z571⟩,⟨(R Z1604 u79 79),(R Z6294 u80 80),(R Z1604 u79 79),(R Z1604 u79 79)⟩,⟨(R u113 Z2512 113),(R Z7308 u24 24),(R u113 Z2512 113),(R u113 Z2512 113)⟩,Z3737⟩,⟨⟨Z991,(R (R Z5242 u15 15) u79 79),Z991,Z991⟩,⟨Z1822,(R (R Z6573 u44 44) u108 108),Z1822,Z1822⟩,⟨Z2734,(R (R (R Z7472 u44 44) u80 80) u108 108),Z2734,Z2734⟩,(R (R Z4122 u15 15) u79 79)⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z4327 u86 86),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1352,(R Z5468 u86 86),Z1352,Z1352⟩,⟨(R u109 Z2122 109),(R Z6827 u24 24),(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨(R u124 Z3100 124),(R Z7637 u24 24),(R u124 Z3100 124),(R u124 Z3100 124)⟩⟩,⟨⟨Z466,(R (R Z4923 u15 15) u79 79),Z466,Z466⟩,⟨(R u29 Z1474 29),(R (R Z6001 u44 44) u108 108),(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u62 (R u45 Z2332 45) 62),(R Z7162 u64 64),(R u62 (R u45 Z2332 45) 62),(R u62 (R u45 Z2332 45) 62)⟩,⟨Z3531,(R Z7762 u64 64),Z3531,Z3531⟩⟩,⟨⟨(R u45 (R u29 Z628 29) 45),Z5133,(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨(R Z1655 u80 80),Z6360,(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨(R u49 Z2530 49),(R (R Z7377 u44 44) u108 108),(R u49 Z2530 49),(R u49 Z2530 49)⟩,Z3799⟩,⟨⟨(R Z1091 u86 86),(R (R Z5270 u15 15) u79 79),(R Z1091 u86 86),(R Z1091 u86 86)⟩,⟨Z1857,Z6620,Z1857,Z1857⟩,⟨(R u56 (R u39 Z2793 39) 56),(R Z7506 u24 24),(R u56 (R u39 Z2793 39) 56),(R u56 (R u39 Z2793 39) 56)⟩,Z4162⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R (R Z4207 u15 15) u79 79),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1186,(R Z5335 u84 84),Z1186,Z1186⟩,⟨Z1946,(R Z6710 u64 64),Z1946,Z1946⟩,⟨(R (R u56 (R Z2866 u24 24) 56) u64 64),(R (R (R Z7551 u44 44) u64 64) u108 108),(R (R u56 (R Z2866 u24 24) 56) u64 64),(R (R u56 (R Z2866 u24 24) 56) u64 64)⟩⟩,⟨⟨(R u65 Z233 65),Z4496,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1389,Z5593,Z1389,Z1389⟩,⟨(R Z2188 u108 108),(R (R Z6867 u44 44) u108 108),(R Z2188 u108 108),(R Z2188 u108 108)⟩,⟨Z3245,(R (R (R Z7669 u24 24) u44 44) u108 108),Z3245,Z3245⟩⟩,⟨⟨Z504,(R Z4961 u86 86),Z504,Z504⟩,⟨Z1500,Z6120,Z1500,Z1500⟩,⟨(R u45 Z2394 45),(R (R Z7208 u44 44) u108 108),(R u45 Z2394 45),(R u45 Z2394 45)⟩,⟨Z3615,(R (R Z7819 u44 44) u108 108),Z3615,Z3615⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R (R (R Z5202 u15 15) u79 79) u84 84),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1749,Z6434,Z1749,Z1749⟩,⟨(R u49 Z2590 49),(R Z7420 u80 80),(R u49 Z2590 49),(R u49 Z2590 49)⟩,Z3880⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z4232 u15 15) u79 79),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u93 Z1281 93),(R Z5372 u84 84),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R u39 Z1978 39),(R Z6783 u80 80),(R u39 Z1978 39),(R u39 Z1978 39)⟩,⟨Z3012,(R (R Z7577 u24 24) u64 64),Z3012,Z3012⟩⟩,⟨⟨(R u72 Z329 72),Z4572,(R u72 Z329 72),(R u72 Z329 72)⟩,⟨Z1412,Z5663,Z1412,Z1412⟩,⟨(R Z2240 u108 108),Z6982,(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨Z3331,Z7697,Z3331,Z3331⟩⟩,⟨⟨Z558,Z5028,Z558,Z558⟩,⟨(R u29 Z1554 29),(R (R Z6208 u44 44) u108 108),(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R (R Z2483 u80 80) u108 108),(R (R (R Z7277 u44 44) u64 64) u108 108),(R (R Z2483 u80 80) u108 108),(R (R Z2483 u80 80) u108 108)⟩,Z3684⟩,⟨⟨Z941,(R (R Z5225 u15 15) u79 79),Z941,Z941⟩,⟨(R u39 Z1783 39),(R (R Z6508 u44 44) u108 108),(R u39 Z1783 39),(R u39 Z1783 39)⟩,⟨(R u124 Z2662 124),(R Z7448 u80 80),(R u124 Z2662 124),(R u124 Z2662 124)⟩,Z4074⟩⟩,⟨⟨⟨(R u1 Z102 1),(R Z4274 u84 84),(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z1328,(R Z5432 u86 86),Z1328,Z1328⟩,⟨(R u56 Z2047 56),Z6810,(R u56 Z2047 56),(R u56 Z2047 56)⟩,⟨Z3051,(R (R Z7615 u44 44) u108 108),Z3051,Z3051⟩⟩,⟨⟨(R (R u72 Z403 72) u80 80),Z4670,(R (R u72 Z403 72) u80 80),(R (R u72 Z403 72) u80 80)⟩,⟨(R u124 Z1443 124),Z5782,(R u124 Z1443 124),(R u124 Z1443 124)⟩,⟨(R u109 Z2319 109),(R Z7095 u24 24),(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3488,(R Z7726 u64 64),Z3488,Z3488⟩⟩,⟨⟨Z579,(R Z5081 u84 84),Z579,Z579⟩,⟨(R (R Z1628 u24 24) u64 64),(R Z6316 u80 80),(R (R Z1628 u24 24) u64 64),(R (R Z1628 u24 24) u64 64)⟩,⟨(R u113 Z2516 113),(R Z7332 u24 24),(R u113 Z2516 113),(R u113 Z2516 113)⟩,Z3758⟩,⟨⟨Z998,(R (R Z5249 u15 15) u79 79),Z998,Z998⟩,⟨Z1830,Z6580,Z1830,Z1830⟩,⟨(R u62 (R u56 Z2749 56) 62),(R Z7480 u80 80),(R u62 (R u56 Z2749 56) 62),(R u62 (R u56 Z2749 56) 62)⟩,(R Z4128 u84 84)⟩⟩,⟨⟨⟨(R Z163 u8 8),(R Z4350 u86 86),(R Z163 u8 8),(R Z163 u8 8)⟩,⟨Z1356,(R Z5488 u86 86),Z1356,Z1356⟩,⟨Z2145,Z6831,Z2145,Z2145⟩,⟨(R u124 (R Z3104 u108 108) 124),(R (R Z7642 u24 24) u64 64),(R u124 (R Z3104 u108 108) 124),(R u124 (R Z3104 u108 108) 124)⟩⟩,⟨⟨Z477,(R (R Z4927 u15 15) u79 79),Z477,Z477⟩,⟨(R u93 Z1484 93),Z6008,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u45 Z2336 45),Z7177,(R u45 Z2336 45),(R u45 Z2336 45)⟩,⟨Z3540,(R (R Z7776 u44 44) u108 108),Z3540,Z3540⟩⟩,⟨⟨Z671,Z5143,Z671,Z671⟩,⟨Z1659,(R (R Z6376 u44 44) u108 108),Z1659,Z1659⟩,⟨(R u113 Z2550 113),Z7383,(R u113 Z2550 113),(R u113 Z2550 113)⟩,Z3829⟩,⟨⟨(R Z1118 u24 24),(R (R Z5278 u15 15) u79 79),(R Z1118 u24 24),(R Z1118 u24 24)⟩,⟨(R Z1866 u108 108),(R (R Z6634 u44 44) u108 108),(R Z1866 u108 108),(R Z1866 u108 108)⟩,⟨(R u39 Z2807 39),(R Z7510 u24 24),(R u39 Z2807 39),(R u39 Z2807 39)⟩,Z4170⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R (R Z4212 u15 15) u79 79),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1193,(R Z5342 u84 84),Z1193,Z1193⟩,⟨Z1950,Z6753,Z1950,Z1950⟩,⟨Z2946,Z7558,Z2946,Z2946⟩⟩,⟨⟨Z265,Z4519,Z265,Z265⟩,⟨Z1394,Z5608,Z1394,Z1394⟩,⟨(R Z2210 u44 44),Z6874,(R Z2210 u44 44),(R Z2210 u44 44)⟩,⟨Z3260,(R Z7674 u24 24),Z3260,Z3260⟩⟩,⟨⟨Z508,Z4981,Z508,Z508⟩,⟨(R u62 (R u29 Z1504 29) 62),Z6134,(R u62 (R u29 Z1504 29) 62),(R u62 (R u29 Z1504 29) 62)⟩,⟨(R u109 Z2420 109),(R Z7227 u24 24),(R u109 Z2420 109),(R u109 Z2420 109)⟩,⟨Z3620,(R (R Z7824 u44 44) u108 108),Z3620,Z3620⟩⟩,⟨⟨Z883,(R (R (R Z5209 u15 15) u79 79) u86 86),Z883,Z883⟩,⟨Z1754,(R Z6460 u24 24),Z1754,Z1754⟩,⟨(R u113 Z2604 113),(R (R (R (R Z7427 u24 24) u44 44) u80 80) u108 108),(R u113 Z2604 113),(R u113 Z2604 113)⟩,Z3884⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z4250 u15 15) u79 79),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u93 Z1293 93),(R Z5377 u84 84),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R u39 Z1996 39),(R Z6788 u80 80),(R u39 Z1996 39),(R u39 Z1996 39)⟩,⟨(R u124 Z3026 124),Z7583,(R u124 Z3026 124),(R u124 Z3026 124)⟩⟩,⟨⟨(R u72 Z382 72),Z4596,(R u72 Z382 72),(R u72 Z382 72)⟩,⟨Z1416,Z5675,Z1416,Z1416⟩,⟨(R u45 Z2299 45),Z7011,(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨Z3339,Z7703,Z3339,Z3339⟩⟩,⟨⟨Z562,(R (R Z5059 u15 15) u79 79),Z562,Z562⟩,⟨(R u29 Z1566 29),Z6254,(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R (R Z2487 u80 80) u108 108),(R Z7294 u80 80),(R (R Z2487 u80 80) u108 108),(R (R Z2487 u80 80) u108 108)⟩,Z3715⟩,⟨⟨Z962,(R (R Z5230 u15 15) u79 79),Z962,Z962⟩,⟨(R Z1812 u103 103),Z6540,(R Z1812 u103 103),(R Z1812 u103 103)⟩,⟨(R u49 Z2682 49),(R (R Z7460 u64 64) u80 80),(R u49 Z2682 49),(R u49 Z2682 49)⟩,Z4086⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z4288 u84 84),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1336,(R Z5438 u86 86),Z1336,Z1336⟩,⟨(R u72 Z2074 72),(R Z6817 u64 64),(R u72 Z2074 72),(R u72 Z2074 72)⟩,⟨(R u124 Z3083 124),(R Z7622 u64 64),(R u124 Z3083 124),(R u124 Z3083 124)⟩⟩,⟨⟨(R u1 Z408 1),(R (R Z4904 u15 15) u79 79),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1451,Z5856,Z1451,Z1451⟩,⟨(R u109 Z2323 109),(R (R (R Z7111 u24 24) u44 44) u108 108),(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3498,Z7733,Z3498,Z3498⟩⟩,⟨⟨Z594,(R Z5093 u86 86),Z594,Z594⟩,⟨(R (R Z1632 u24 24) u64 64),(R Z6326 u80 80),(R (R Z1632 u24 24) u64 64),(R (R Z1632 u24 24) u64 64)⟩,⟨(R u113 Z2521 113),(R (R Z7342 u24 24) u64 64),(R u113 Z2521 113),(R u113 Z2521 113)⟩,Z3763⟩,⟨⟨Z1005,(R (R Z5257 u15 15) u79 79),Z1005,Z1005⟩,⟨(R Z1840 u44 44),Z6596,(R Z1840 u44 44),(R Z1840 u44 44)⟩,⟨(R (R (R Z2782 u86 86) u120 120) u126 126),Z7490,(R (R (R Z2782 u86 86) u120 120) u126 126),(R (R (R Z2782 u86 86) u120 120) u126 126)⟩,Z4140⟩⟩,⟨⟨⟨(R Z167 u8 8),Z4422,(R Z167 u8 8),(R Z167 u8 8)⟩,⟨Z1360,Z5516,Z1360,Z1360⟩,⟨(R Z2158 u44 44),(R Z6838 u64 64),(R Z2158 u44 44),(R Z2158 u44 44)⟩,⟨(R (R u62 (R Z3179 u61 61) 62) u64 64),(R (R Z7651 u24 24) u64 64),(R (R u62 (R Z3179 u61 61) 62) u64 64),(R (R u62 (R Z3179 u61 61) 62) u64 64)⟩⟩,⟨⟨Z489,(R (R Z4932 u15 15) u79 79),Z489,Z489⟩,⟨(R u93 Z1488 93),Z6052,(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u109 Z2356 109),(R Z7188 u80 80),(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨Z3575,(R Z7786 u64 64),Z3575,Z3575⟩⟩,⟨⟨Z696,Z5160,Z696,Z696⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z6398 u64 64),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2554 113),(R (R Z7399 u24 24) u80 80),(R u113 Z2554 113),(R u113 Z2554 113)⟩,Z3852⟩,⟨⟨Z1167,(R (R Z5292 u15 15) u79 79),Z1167,Z1167⟩,⟨(R Z1870 u108 108),(R (R Z6642 u44 44) u108 108),(R Z1870 u108 108),(R Z1870 u108 108)⟩,⟨(R Z2835 u120 120),Z7516,(R Z2835 u120 120),(R Z2835 u120 120)⟩,(R (R (R Z4190 u15 15) u79 79) u84 84)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),(R (R (R Z4196 u15 15) u79 79) u86 86),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1178,(R (R Z5306 u15 15) u79 79),Z1178,Z1178⟩,⟨(R Z1920 u103 103),Z6656,(R Z1920 u103 103),(R Z1920 u103 103)⟩,⟨(R u56 Z2843 56),Z7536,(R u56 Z2843 56),(R u56 Z2843 56)⟩⟩,⟨⟨(R u72 Z180 72),Z4448,(R u72 Z180 72),(R u72 Z180 72)⟩,⟨Z1375,Z5558,Z1375,Z1375⟩,⟨Z2179,(R (R Z6856 u44 44) u108 108),Z2179,Z2179⟩,⟨Z3211,(R (R Z7659 u24 24) u64 64),Z3211,Z3211⟩⟩,⟨⟨Z497,(R Z4947 u84 84),Z497,Z497⟩,⟨(R u93 Z1493 93),(R (R Z6076 u44 44) u108 108),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u109 Z2364 109),(R Z7196 u80 80),(R u109 Z2364 109),(R u109 Z2364 109)⟩,⟨Z3585,(R (R Z7799 u44 44) u108 108),Z3585,Z3585⟩⟩,⟨⟨(R Z721 u80 80),(R (R (R Z5194 u15 15) u79 79) u84 84),(R Z721 u80 80),(R Z721 u80 80)⟩,⟨Z1712,Z6416,Z1712,Z1712⟩,⟨Z2574,(R Z7408 u80 80),Z2574,Z2574⟩,Z3873⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z4219 u15 15) u79 79),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1198,(R Z5353 u84 84),Z1198,Z1198⟩,⟨Z1969,Z6768,Z1969,Z1969⟩,⟨(R u124 Z2975 124),(R Z7570 u24 24),(R u124 Z2975 124),(R u124 Z2975 124)⟩⟩,⟨⟨Z282,Z4532,Z282,Z282⟩,⟨Z1403,Z5633,Z1403,Z1403⟩,⟨Z2232,Z6912,Z2232,Z2232⟩,⟨Z3300,(R (R Z7684 u24 24) u64 64),Z3300,Z3300⟩⟩,⟨⟨Z522,Z4997,Z522,Z522⟩,⟨(R u62 (R u29 Z1509 29) 62),Z6148,(R u62 (R u29 Z1509 29) 62),(R u62 (R u29 Z1509 29) 62)⟩,⟨(R (R Z2458 u44 44) u64 64),Z7240,(R (R Z2458 u44 44) u64 64),(R (R Z2458 u44 44) u64 64)⟩,⟨Z3653,Z7833,Z3653,Z3653⟩⟩,⟨⟨Z929,(R (R (R Z5215 u15 15) u79 79) u86 86),Z929,Z929⟩,⟨Z1761,(R Z6476 u24 24),Z1761,Z1761⟩,⟨(R u113 Z2615 113),(R Z7435 u80 80),(R u113 Z2615 113),(R u113 Z2615 113)⟩,Z4050⟩⟩,⟨⟨⟨Z88,(R Z4258 u84 84),Z88,Z88⟩,⟨Z1311,(R Z5398 u84 84),Z1311,Z1311⟩,⟨(R u56 (R u39 Z2033 39) 56),Z6795,(R u56 (R u39 Z2033 39) 56),(R u56 (R u39 Z2033 39) 56)⟩,⟨(R u124 Z3032 124),Z7601,(R u124 Z3032 124),(R u124 Z3032 124)⟩⟩,⟨⟨(R u72 Z391 72),Z4618,(R u72 Z391 72),(R u72 Z391 72)⟩,⟨Z1425,Z5719,Z1425,Z1425⟩,⟨(R (R u45 Z2312 45) u61 61),(R Z7073 u80 80),(R (R u45 Z2312 45) u61 61),(R (R u45 Z2312 45) u61 61)⟩,⟨Z3433,(R (R Z7712 u44 44) u108 108),Z3433,Z3433⟩⟩,⟨⟨Z567,(R (R Z5064 u15 15) u79 79),Z567,Z567⟩,⟨(R u93 Z1590 93),Z6270,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u113 Z2509 113),(R Z7301 u80 80),(R u113 Z2509 113),(R u113 Z2509 113)⟩,Z3722⟩,⟨⟨(R Z985 u84 84),(R (R Z5238 u15 15) u79 79),(R Z985 u84 84),(R Z985 u84 84)⟩,⟨Z1818,Z6552,Z1818,Z1818⟩,⟨(R u113 Z2719 113),(R (R (R Z7469 u44 44) u80 80) u108 108),(R u113 Z2719 113),(R u113 Z2719 113)⟩,Z4104⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z4320 u86 86),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1347,(R Z5459 u86 86),Z1347,Z1347⟩,⟨(R u109 Z2115 109),(R Z6823 u24 24),(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨(R u124 Z3093 124),(R Z7634 u24 24),(R u124 Z3093 124),(R u124 Z3093 124)⟩⟩,⟨⟨(R u65 Z447 65),Z4916,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u29 Z1468 29),Z5978,(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨Z2329,Z7126,Z2329,Z2329⟩,⟨Z3527,(R (R Z7748 u44 44) u108 108),Z3527,Z3527⟩⟩,⟨⟨(R (R Z614 u80 80) u108 108),Z5120,(R (R Z614 u80 80) u108 108),(R (R Z614 u80 80) u108 108)⟩,⟨Z1650,Z6352,Z1650,Z1650⟩,⟨(R u49 Z2527 49),Z7357,(R u49 Z2527 49),(R u49 Z2527 49)⟩,Z3773⟩,⟨⟨(R u93 Z1082 93),(R (R Z5263 u15 15) u79 79),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1851,Z6606,Z1851,Z1851⟩,⟨Z2787,(R Z7501 u24 24),Z2787,Z2787⟩,Z4152⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z4203 u15 15) u79 79),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1182,(R (R Z5322 u84 84) u86 86),Z1182,Z1182⟩,⟨Z1940,Z6676,Z1940,Z1940⟩,⟨(R u56 (R Z2863 u24 24) 56),(R (R Z7547 u44 44) u108 108),(R u56 (R Z2863 u24 24) 56),(R u56 (R Z2863 u24 24) 56)⟩⟩,⟨⟨(R u1 Z201 1),Z4466,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨Z1384,Z5580,Z1384,Z1384⟩,⟨(R Z2185 u108 108),(R (R Z6864 u44 44) u108 108),(R Z2185 u108 108),(R Z2185 u108 108)⟩,⟨(R (R Z3235 u61 61) u64 64),(R Z7663 u24 24),(R (R Z3235 u61 61) u64 64),(R (R Z3235 u61 61) u64 64)⟩⟩,⟨⟨Z501,(R Z4956 u86 86),Z501,Z501⟩,⟨(R u93 Z1497 93),(R Z6112 u80 80),(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u45 (R u39 Z2384 39) 45),(R (R Z7201 u64 64) u80 80),(R u45 (R u39 Z2384 39) 45),(R u45 (R u39 Z2384 39) 45)⟩,⟨Z3596,Z7808,Z3596,Z3596⟩⟩,⟨⟨Z796,(R (R (R Z5198 u15 15) u79 79) u84 84),Z796,Z796⟩,⟨Z1735,Z6426,Z1735,Z1735⟩,⟨(R u49 Z2579 49),(R Z7414 u80 80),(R u49 Z2579 49),(R u49 Z2579 49)⟩,Z3877⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z4228 u15 15) u79 79),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R (R (R Z1249 u84 84) u86 86) u120 120),(R Z5366 u84 84),(R (R (R Z1249 u84 84) u86 86) u120 120),(R (R (R Z1249 u84 84) u86 86) u120 120)⟩,⟨Z1974,(R Z6779 u80 80),Z1974,Z1974⟩,⟨(R u124 Z2988 124),(R Z7574 u24 24),(R u124 Z2988 124),(R u124 Z2988 124)⟩⟩,⟨⟨Z291,Z4556,Z291,Z291⟩,⟨Z1409,Z5654,Z1409,Z1409⟩,⟨(R Z2237 u108 108),Z6953,(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨Z3318,(R (R Z7690 u44 44) u108 108),Z3318,Z3318⟩⟩,⟨⟨Z547,Z5020,Z547,Z547⟩,⟨(R u93 Z1532 93),Z6192,(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨Z2469,(R (R Z7265 u44 44) u108 108),Z2469,Z2469⟩,Z3677⟩,⟨⟨(R Z933 u84 84),(R (R Z5222 u15 15) u79 79),(R Z933 u84 84),(R Z933 u84 84)⟩,⟨(R u39 Z1770 39),Z6500,(R u39 Z1770 39),(R u39 Z1770 39)⟩,⟨Z2628,(R Z7439 u80 80),Z2628,Z2628⟩,(R Z4058 u84 84)⟩⟩,⟨⟨⟨(R u1 Z92 1),(R Z4264 u84 84),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1323,(R Z5422 u86 86),Z1323,Z1323⟩,⟨Z2041,(R Z6805 u64 64),Z2041,Z2041⟩,⟨Z3041,(R Z7611 u64 64),Z3041,Z3041⟩⟩,⟨⟨(R (R u72 Z400 72) u80 80),Z4652,(R (R u72 Z400 72) u80 80),(R (R u72 Z400 72) u80 80)⟩,⟨(R Z1439 u60 60),Z5756,(R Z1439 u60 60),(R Z1439 u60 60)⟩,⟨(R u109 Z2316 109),(R (R Z7088 u44 44) u108 108),(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z3455,(R (R Z7716 u44 44) u108 108),Z3455,Z3455⟩⟩,⟨⟨Z573,(R (R Z5072 u15 15) u79 79),Z573,Z573⟩,⟨Z1606,(R Z6298 u80 80),Z1606,Z1606⟩,⟨(R u113 Z2513 113),Z7318,(R u113 Z2513 113),(R u113 Z2513 113)⟩,Z3739⟩,⟨⟨Z992,(R (R Z5246 u15 15) u79 79),Z992,Z992⟩,⟨Z1824,(R (R Z6574 u44 44) u108 108),Z1824,Z1824⟩,⟨(R u62 (R u56 Z2736 56) 62),(R (R (R (R Z7473 u44 44) u64 64) u80 80) u108 108),(R u62 (R u56 Z2736 56) 62),(R u62 (R u56 Z2736 56) 62)⟩,(R (R Z4123 u15 15) u79 79)⟩⟩,⟨⟨⟨Z141,(R Z4332 u86 86),Z141,Z141⟩,⟨Z1353,(R Z5472 u86 86),Z1353,Z1353⟩,⟨(R u109 Z2128 109),(R (R Z6828 u24 24) u64 64),(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨(R u124 (R Z3101 u108 108) 124),(R Z7638 u24 24),(R u124 (R Z3101 u108 108) 124),(R u124 (R Z3101 u108 108) 124)⟩⟩,⟨⟨Z471,(R (R Z4924 u15 15) u79 79),Z471,Z471⟩,⟨(R u29 Z1475 29),(R (R Z6002 u44 44) u108 108),(R u29 Z1475 29),(R u29 Z1475 29)⟩,⟨(R u45 Z2333 45),Z7163,(R u45 Z2333 45),(R u45 Z2333 45)⟩,⟨Z3533,(R (R Z7769 u44 44) u108 108),Z3533,Z3533⟩⟩,⟨⟨(R u109 (R u93 Z654 93) 109),Z5139,(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨(R Z1656 u80 80),Z6366,(R Z1656 u80 80),(R Z1656 u80 80)⟩,⟨(R u49 Z2531 49),(R (R Z7378 u44 44) u108 108),(R u49 Z2531 49),(R u49 Z2531 49)⟩,Z3823⟩,⟨⟨Z1101,(R (R Z5271 u15 15) u79 79),Z1101,Z1101⟩,⟨Z1860,(R (R Z6629 u44 44) u108 108),Z1860,Z1860⟩,⟨(R u56 (R u39 Z2795 39) 56),(R Z7507 u24 24),(R u56 (R u39 Z2795 39) 56),(R u56 (R u39 Z2795 39) 56)⟩,Z4163⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R (R Z4208 u15 15) u79 79),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1187,(R Z5339 u84 84),Z1187,Z1187⟩,⟨Z1947,(R Z6712 u64 64),Z1947,Z1947⟩,⟨(R u49 Z2895 49),Z7552,(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨Z244,Z4512,Z244,Z244⟩,⟨Z1390,Z5599,Z1390,Z1390⟩,⟨Z2189,(R (R (R Z6868 u44 44) u64 64) u108 108),Z2189,Z2189⟩,⟨Z3246,(R (R (R Z7671 u24 24) u44 44) u108 108),Z3246,Z3246⟩⟩,⟨⟨Z505,Z4972,Z505,Z505⟩,⟨(R u29 Z1501 29),(R Z6124 u24 24),(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u45 (R u39 Z2396 39) 45),Z7212,(R u45 (R u39 Z2396 39) 45),(R u45 (R u39 Z2396 39) 45)⟩,⟨Z3617,(R (R Z7821 u44 44) u108 108),Z3617,Z3617⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R (R (R Z5203 u15 15) u79 79) u84 84),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1750,Z6436,Z1750,Z1750⟩,⟨(R u49 Z2591 49),(R (R Z7422 u64 64) u80 80),(R u49 Z2591 49),(R u49 Z2591 49)⟩,Z3881⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R Z4234 u15 15) u79 79),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u93 Z1286 93),(R Z5373 u84 84),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R u39 Z1983 39),(R Z6784 u80 80),(R u39 Z1983 39),(R u39 Z1983 39)⟩,⟨Z3015,Z7580,Z3015,Z3015⟩⟩,⟨⟨(R u72 Z332 72),Z4587,(R u72 Z332 72),(R u72 Z332 72)⟩,⟨Z1413,Z5666,Z1413,Z1413⟩,⟨Z2241,Z6984,Z2241,Z2241⟩,⟨Z3333,(R (R Z7698 u44 44) u108 108),Z3333,Z3333⟩⟩,⟨⟨(R Z559 u79 79),Z5037,(R Z559 u79 79),(R Z559 u79 79)⟩,⟨(R u29 Z1555 29),Z6224,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R (R Z2484 u80 80) u108 108),Z7284,(R (R Z2484 u80 80) u108 108),(R (R Z2484 u80 80) u108 108)⟩,Z3707⟩,⟨⟨Z945,(R (R Z5226 u15 15) u79 79),Z945,Z945⟩,⟨Z1789,Z6516,Z1789,Z1789⟩,⟨(R u124 Z2668 124),(R Z7453 u80 80),(R u124 Z2668 124),(R u124 Z2668 124)⟩,Z4078⟩⟩,⟨⟨⟨(R u1 Z103 1),(R Z4277 u84 84),(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z1329,(R Z5434 u86 86),Z1329,Z1329⟩,⟨Z2067,(R (R Z6811 u44 44) u108 108),Z2067,Z2067⟩,⟨(R u124 Z3079 124),(R (R Z7616 u44 44) u108 108),(R u124 Z3079 124),(R u124 Z3079 124)⟩⟩,⟨⟨(R (R u72 Z404 72) u80 80),Z4671,(R (R u72 Z404 72) u80 80),(R (R u72 Z404 72) u80 80)⟩,⟨Z1445,Z5796,Z1445,Z1445⟩,⟨(R u109 Z2320 109),Z7096,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3489,Z7728,Z3489,Z3489⟩⟩,⟨⟨Z582,(R Z5083 u84 84),Z582,Z582⟩,⟨(R Z1629 u64 64),(R (R (R Z6321 u44 44) u80 80) u108 108),(R Z1629 u64 64),(R Z1629 u64 64)⟩,⟨(R u113 Z2517 113),(R (R (R Z7336 u24 24) u44 44) u108 108),(R u113 Z2517 113),(R u113 Z2517 113)⟩,Z3759⟩,⟨⟨Z999,(R (R Z5251 u15 15) u79 79),Z999,Z999⟩,⟨Z1831,Z6584,Z1831,Z1831⟩,⟨(R u56 Z2750 56),(R (R Z7482 u64 64) u80 80),(R u56 Z2750 56),(R u56 Z2750 56)⟩,(R Z4130 u86 86)⟩⟩,⟨⟨⟨(R Z164 u8 8),(R Z4352 u86 86),(R Z164 u8 8),(R Z164 u8 8)⟩,⟨Z1357,(R Z5489 u86 86),Z1357,Z1357⟩,⟨Z2146,(R (R Z6832 u44 44) u108 108),Z2146,Z2146⟩,⟨(R u109 (R u93 Z3147 93) 109),(R Z7643 u24 24),(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩,⟨⟨Z478,(R (R Z4928 u15 15) u79 79),Z478,Z478⟩,⟨(R u93 Z1485 93),Z6012,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u62 (R u45 Z2337 45) 62),(R (R Z7181 u44 44) u108 108),(R u62 (R u45 Z2337 45) 62),(R u62 (R u45 Z2337 45) 62)⟩,⟨Z3564,(R (R Z7777 u44 44) u108 108),Z3564,Z3564⟩⟩,⟨⟨Z682,Z5150,Z682,Z682⟩,⟨(R u49 (R u1 Z1669 1) 49),Z6378,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2551 113),(R Z7391 u64 64),(R u113 Z2551 113),(R u113 Z2551 113)⟩,Z3830⟩,⟨⟨(R Z1119 u24 24),(R (R Z5279 u15 15) u79 79),(R Z1119 u24 24),(R Z1119 u24 24)⟩,⟨Z1867,(R (R Z6636 u44 44) u108 108),Z1867,Z1867⟩,⟨Z2828,(R (R Z7511 u24 24) u64 64),Z2828,Z2828⟩,Z4172⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R (R Z4214 u15 15) u79 79),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1194,(R Z5345 u84 84),Z1194,Z1194⟩,⟨Z1954,(R (R Z6757 u44 44) u108 108),Z1954,Z1954⟩,⟨(R u62 Z2952 62),(R Z7560 u64 64),(R u62 Z2952 62),(R u62 Z2952 62)⟩⟩,⟨⟨Z267,Z4520,Z267,Z267⟩,⟨Z1395,Z5610,Z1395,Z1395⟩,⟨(R Z2211 u44 44),Z6875,(R Z2211 u44 44),(R Z2211 u44 44)⟩,⟨Z3261,(R (R Z7677 u24 24) u64 64),Z3261,Z3261⟩⟩,⟨⟨Z509,Z4982,Z509,Z509⟩,⟨(R u29 Z1505 29),Z6140,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨Z2435,(R Z7230 u24 24),Z2435,Z2435⟩,⟨Z3632,(R (R Z7825 u44 44) u108 108),Z3632,Z3632⟩⟩,⟨⟨Z894,(R (R (R Z5210 u15 15) u79 79) u86 86),Z894,Z894⟩,⟨Z1756,(R (R (R Z6466 u24 24) u44 44) u108 108),Z1756,Z1756⟩,⟨(R u113 Z2605 113),(R (R Z7428 u24 24) u80 80),(R u113 Z2605 113),(R u113 Z2605 113)⟩,Z3885⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z4251 u15 15) u79 79),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u93 Z1299 93),(R Z5381 u84 84),(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨(R u39 Z1998 39),(R Z6790 u80 80),(R u39 Z1998 39),(R u39 Z1998 39)⟩,⟨(R u124 Z3028 124),(R Z7587 u64 64),(R u124 Z3028 124),(R u124 Z3028 124)⟩⟩,⟨⟨(R u72 Z383 72),Z4600,(R u72 Z383 72),(R u72 Z383 72)⟩,⟨Z1418,Z5687,Z1418,Z1418⟩,⟨(R u45 Z2301 45),Z7022,(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨Z3351,(R Z7704 u64 64),Z3351,Z3351⟩⟩,⟨⟨(R Z563 u79 79),(R (R Z5060 u15 15) u79 79),(R Z563 u79 79),(R Z563 u79 79)⟩,⟨(R u29 Z1568 29),Z6258,(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u49 Z2505 49),(R Z7296 u80 80),(R u49 Z2505 49),(R u49 Z2505 49)⟩,Z3716⟩,⟨⟨Z979,(R (R Z5234 u15 15) u79 79),Z979,Z979⟩,⟨(R Z1813 u103 103),(R (R Z6541 u44 44) u108 108),(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨(R u49 Z2687 49),(R (R (R Z7461 u44 44) u80 80) u108 108),(R u49 Z2687 49),(R u49 Z2687 49)⟩,Z4087⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z4292 u84 84),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1341,(R Z5443 u86 86),Z1341,Z1341⟩,⟨(R (R Z2077 u103 103) u120 120),(R Z6818 u24 24),(R (R Z2077 u103 103) u120 120),(R (R Z2077 u103 103) u120 120)⟩,⟨(R u124 Z3085 124),Z7623,(R u124 Z3085 124),(R u124 Z3085 124)⟩⟩,⟨⟨(R u65 Z434 65),(R Z4906 u86 86),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u124 Z1452 124),(R (R Z5926 u44 44) u108 108),(R u124 Z1452 124),(R u124 Z1452 124)⟩,⟨(R u109 Z2324 109),(R Z7112 u24 24),(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3500,(R (R Z7734 u44 44) u108 108),Z3500,Z3500⟩⟩,⟨⟨Z599,Z5110,Z599,Z599⟩,⟨Z1641,(R Z6328 u80 80),Z1641,Z1641⟩,⟨Z2522,Z7345,Z2522,Z2522⟩,Z3764⟩,⟨⟨Z1009,(R (R Z5258 u15 15) u79 79),Z1009,Z1009⟩,⟨Z1845,(R Z6598 u64 64),Z1845,Z1845⟩,⟨(R (R Z2783 u86 86) u120 120),(R (R Z7494 u44 44) u108 108),(R (R Z2783 u86 86) u120 120),(R (R Z2783 u86 86) u120 120)⟩,Z4144⟩⟩,⟨⟨⟨(R u72 Z172 72),Z4426,(R u72 Z172 72),(R u72 Z172 72)⟩,⟨Z1368,Z5520,Z1368,Z1368⟩,⟨(R Z2159 u44 44),Z6840,(R Z2159 u44 44),(R Z2159 u44 44)⟩,⟨(R (R u62 (R Z3180 u61 61) 62) u64 64),(R (R (R Z7653 u24 24) u44 44) u108 108),(R (R u62 (R Z3180 u61 61) 62) u64 64),(R (R u62 (R Z3180 u61 61) 62) u64 64)⟩⟩,⟨⟨Z491,(R (R Z4936 u15 15) u79 79),Z491,Z491⟩,⟨(R u93 Z1489 93),Z6060,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u109 Z2357 109),(R Z7189 u80 80),(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨Z3577,Z7787,Z3577,Z3577⟩⟩,⟨⟨Z714,Z5172,Z714,Z714⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z6404 u24 24),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2555 113),(R Z7400 u80 80),(R u113 Z2555 113),(R u113 Z2555 113)⟩,Z3857⟩,⟨⟨(R Z1170 u24 24),(R (R Z5293 u15 15) u79 79),(R Z1170 u24 24),(R Z1170 u24 24)⟩,⟨(R u45 (R u39 Z1873 39) 45),(R (R Z6644 u44 44) u108 108),(R u45 (R u39 Z1873 39) 45),(R u45 (R u39 Z1873 39) 45)⟩,⟨(R (R Z2836 u103 103) u120 120),Z7517,(R (R Z2836 u103 103) u120 120),(R (R Z2836 u103 103) u120 120)⟩,(R (R (R Z4192 u15 15) u79 79) u84 84)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),(R (R Z4198 u15 15) u79 79),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1179,(R (R Z5314 u84 84) u86 86),Z1179,Z1179⟩,⟨Z1924,Z6660,Z1924,Z1924⟩,⟨(R u56 Z2846 56),Z7537,(R u56 Z2846 56),(R u56 Z2846 56)⟩⟩,⟨⟨Z182,Z4450,Z182,Z182⟩,⟨Z1380,Z5567,Z1380,Z1380⟩,⟨Z2182,Z6857,Z2182,Z2182⟩,⟨(R (R Z3232 u61 61) u64 64),(R (R (R Z7660 u24 24) u44 44) u108 108),(R (R Z3232 u61 61) u64 64),(R (R Z3232 u61 61) u64 64)⟩⟩,⟨⟨Z498,(R Z4951 u84 84),Z498,Z498⟩,⟨(R u93 Z1494 93),Z6080,(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R Z2381 u126 126),(R Z7197 u80 80),(R Z2381 u126 126),(R Z2381 u126 126)⟩,⟨Z3589,(R (R Z7801 u44 44) u108 108),Z3589,Z3589⟩⟩,⟨⟨Z789,(R (R (R Z5195 u15 15) u79 79) u84 84),Z789,Z789⟩,⟨Z1723,Z6418,Z1723,Z1723⟩,⟨Z2575,(R (R Z7410 u64 64) u80 80),Z2575,Z2575⟩,Z3874⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z4220 u15 15) u79 79),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1199,(R Z5358 u84 84),Z1199,Z1199⟩,⟨Z1971,(R (R Z6772 u44 44) u108 108),Z1971,Z1971⟩,⟨(R u124 Z2976 124),(R (R (R Z7571 u24 24) u44 44) u108 108),(R u124 Z2976 124),(R u124 Z2976 124)⟩⟩,⟨⟨(R u72 Z284 72),Z4536,(R u72 Z284 72),(R u72 Z284 72)⟩,⟨Z1406,Z5638,Z1406,Z1406⟩,⟨Z2233,Z6927,Z2233,Z2233⟩,⟨(R u124 Z3309 124),(R (R Z7687 u24 24) u64 64),(R u124 Z3309 124),(R u124 Z3309 124)⟩⟩,⟨⟨Z541,Z5007,Z541,Z541⟩,⟨(R u62 (R u29 Z1510 29) 62),Z6152,(R u62 (R u29 Z1510 29) 62),(R u62 (R u29 Z1510 29) 62)⟩,⟨(R Z2459 u64 64),(R (R Z7241 u44 44) u108 108),(R Z2459 u64 64),(R Z2459 u64 64)⟩,⟨Z3671,(R Z7836 u64 64),Z3671,Z3671⟩⟩,⟨⟨(R (R Z930 u84 84) u86 86),(R (R (R Z5216 u15 15) u79 79) u86 86),(R (R Z930 u84 84) u86 86),(R (R Z930 u84 84) u86 86)⟩,⟨Z1762,(R Z6480 u24 24),Z1762,Z1762⟩,⟨(R u113 Z2616 113),(R Z7436 u80 80),(R u113 Z2616 113),(R u113 Z2616 113)⟩,(R (R Z4054 u15 15) u79 79)⟩⟩,⟨⟨⟨(R u1 Z89 1),(R Z4260 u84 84),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1316,(R Z5403 u84 84),Z1316,Z1316⟩,⟨(R u39 Z2035 39),(R (R Z6799 u44 44) u108 108),(R u39 Z2035 39),(R u39 Z2035 39)⟩,⟨(R u124 Z3033 124),(R (R Z7605 u44 44) u108 108),(R u124 Z3033 124),(R u124 Z3033 124)⟩⟩,⟨⟨(R u72 Z392 72),Z4619,(R u72 Z392 72),(R u72 Z392 72)⟩,⟨Z1427,Z5720,Z1427,Z1427⟩,⟨(R u109 Z2313 109),(R Z7074 u80 80),(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z3451,(R (R Z7713 u44 44) u108 108),Z3451,Z3451⟩⟩,⟨⟨Z568,(R (R Z5066 u15 15) u79 79),Z568,Z568⟩,⟨(R u93 Z1592 93),Z6278,(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u113 Z2510 113),(R Z7302 u80 80),(R u113 Z2510 113),(R u113 Z2510 113)⟩,Z3733⟩,⟨⟨(R Z986 u84 84),(R (R Z5240 u15 15) u79 79),(R Z986 u84 84),(R Z986 u84 84)⟩,⟨Z1819,Z6556,Z1819,Z1819⟩,⟨(R u113 Z2720 113),(R (R (R Z7470 u44 44) u80 80) u108 108),(R u113 Z2720 113),(R u113 Z2720 113)⟩,Z4118⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z4322 u86 86),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1348,(R Z5463 u86 86),Z1348,Z1348⟩,⟨(R u109 Z2116 109),(R Z6824 u24 24),(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨(R u124 Z3096 124),(R Z7635 u24 24),(R u124 Z3096 124),(R u124 Z3096 124)⟩⟩,⟨⟨Z455,(R (R (R Z4921 u15 15) u79 79) u84 84),Z455,Z455⟩,⟨(R u29 Z1470 29),Z5986,(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u45 Z2330 45),(R Z7127 u64 64),(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨Z3528,(R (R Z7749 u44 44) u108 108),Z3528,Z3528⟩⟩,⟨⟨(R (R Z616 u80 80) u108 108),Z5122,(R (R Z616 u80 80) u108 108),(R (R Z616 u80 80) u108 108)⟩,⟨(R Z1653 u80 80),(R Z6356 u24 24),(R Z1653 u80 80),(R Z1653 u80 80)⟩,⟨(R u49 Z2528 49),(R (R Z7363 u44 44) u108 108),(R u49 Z2528 49),(R u49 Z2528 49)⟩,Z3793⟩,⟨⟨(R u93 Z1083 93),(R (R Z5267 u15 15) u79 79),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1854,Z6608,Z1854,Z1854⟩,⟨(R u56 (R u39 Z2790 39) 56),(R Z7503 u24 24),(R u56 (R u39 Z2790 39) 56),(R u56 (R u39 Z2790 39) 56)⟩,Z4155⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R Z4204 u15 15) u79 79),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1183,(R Z5328 u84 84),Z1183,Z1183⟩,⟨Z1943,Z6680,Z1943,Z1943⟩,⟨(R (R u56 (R Z2864 u24 24) 56) u64 64),(R (R Z7548 u44 44) u108 108),(R (R u56 (R Z2864 u24 24) 56) u64 64),(R (R u56 (R Z2864 u24 24) 56) u64 64)⟩⟩,⟨⟨(R u65 Z221 65),Z4470,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1385,Z5587,Z1385,Z1385⟩,⟨(R Z2186 u108 108),(R (R Z6865 u44 44) u108 108),(R Z2186 u108 108),(R Z2186 u108 108)⟩,⟨(R Z3237 u61 61),(R (R (R Z7667 u24 24) u44 44) u108 108),(R Z3237 u61 61),(R Z3237 u61 61)⟩⟩,⟨⟨Z502,(R Z4957 u86 86),Z502,Z502⟩,⟨(R u93 Z1498 93),Z6114,(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u45 Z2385 45),(R Z7203 u24 24),(R u45 Z2385 45),(R u45 Z2385 45)⟩,⟨Z3613,(R Z7811 u64 64),Z3613,Z3613⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R (R (R Z5199 u15 15) u79 79) u84 84),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1736,Z6428,Z1736,Z1736⟩,⟨(R u49 Z2587 49),(R (R (R Z7416 u44 44) u80 80) u108 108),(R u49 Z2587 49),(R u49 Z2587 49)⟩,Z3878⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z4230 u15 15) u79 79),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1254,(R Z5367 u84 84),Z1254,Z1254⟩,⟨Z1975,(R Z6780 u80 80),Z1975,Z1975⟩,⟨(R Z2997 u126 126),(R Z7575 u24 24),(R Z2997 u126 126),(R Z2997 u126 126)⟩⟩,⟨⟨(R Z298 u86 86),Z4562,(R Z298 u86 86),(R Z298 u86 86)⟩,⟨Z1410,Z5656,Z1410,Z1410⟩,⟨(R Z2238 u108 108),(R Z6973 u24 24),(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨Z3325,Z7692,Z3325,Z3325⟩⟩,⟨⟨Z548,Z5022,Z548,Z548⟩,⟨(R (R Z1552 u86 86) u126 126),Z6202,(R (R Z1552 u86 86) u126 126),(R (R Z1552 u86 86) u126 126)⟩,⟨Z2475,(R (R Z7273 u44 44) u108 108),Z2475,Z2475⟩,Z3680⟩,⟨⟨(R Z934 u86 86),(R (R Z5223 u15 15) u79 79),(R Z934 u86 86),(R Z934 u86 86)⟩,⟨(R u39 Z1771 39),Z6502,(R u39 Z1771 39),(R u39 Z1771 39)⟩,⟨(R u56 Z2647 56),(R Z7441 u80 80),(R u56 Z2647 56),(R u56 Z2647 56)⟩,(R Z4062 u86 86)⟩⟩,⟨⟨⟨(R u1 Z99 1),(R Z4266 u84 84),(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z1325,(R Z5426 u86 86),Z1325,Z1325⟩,⟨(R u56 Z2042 56),(R Z6806 u24 24),(R u56 Z2042 56),(R u56 Z2042 56)⟩,⟨Z3042,(R (R Z7612 u44 44) u108 108),Z3042,Z3042⟩⟩,⟨⟨(R (R u72 Z401 72) u80 80),Z4655,(R (R u72 Z401 72) u80 80),(R (R u72 Z401 72) u80 80)⟩,⟨Z1440,Z5774,Z1440,Z1440⟩,⟨(R u109 Z2317 109),Z7089,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z3456,(R (R (R Z7717 u44 44) u64 64) u108 108),Z3456,Z3456⟩⟩,⟨⟨Z576,(R Z5077 u84 84),Z576,Z576⟩,⟨Z1612,(R (R Z6304 u24 24) u80 80),Z1612,Z1612⟩,⟨(R u113 Z2514 113),(R Z7320 u24 24),(R u113 Z2514 113),(R u113 Z2514 113)⟩,Z3741⟩,⟨⟨Z993,(R (R Z5247 u15 15) u79 79),Z993,Z993⟩,⟨Z1825,(R (R Z6576 u44 44) u108 108),Z1825,Z1825⟩,⟨(R u62 (R u56 Z2745 56) 62),(R Z7474 u80 80),(R u62 (R u56 Z2745 56) 62),(R u62 (R u56 Z2745 56) 62)⟩,(R (R Z4124 u15 15) u79 79)⟩⟩,⟨⟨⟨Z161,(R Z4334 u86 86),Z161,Z161⟩,⟨Z1354,(R Z5476 u86 86),Z1354,Z1354⟩,⟨Z2136,Z6829,Z2136,Z2136⟩,⟨(R u124 (R Z3102 u108 108) 124),(R Z7639 u24 24),(R u124 (R Z3102 u108 108) 124),(R u124 (R Z3102 u108 108) 124)⟩⟩,⟨⟨Z472,(R (R Z4925 u15 15) u79 79),Z472,Z472⟩,⟨(R u29 Z1477 29),(R (R Z6004 u44 44) u108 108),(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u45 Z2334 45),(R Z7166 u64 64),(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨Z3536,Z7770,Z3536,Z3536⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z5141,(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R Z1657 u80 80),Z6368,(R Z1657 u80 80),(R Z1657 u80 80)⟩,⟨(R u49 Z2532 49),(R (R Z7379 u44 44) u108 108),(R u49 Z2532 49),(R u49 Z2532 49)⟩,Z3826⟩,⟨⟨Z1114,(R (R Z5272 u15 15) u79 79),Z1114,Z1114⟩,⟨Z1863,(R (R Z6630 u44 44) u108 108),Z1863,Z1863⟩,⟨(R u56 Z2796 56),(R Z7508 u24 24),(R u56 Z2796 56),(R u56 Z2796 56)⟩,Z4164⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R Z4210 u15 15) u79 79),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1191,(R Z5340 u84 84),Z1191,Z1191⟩,⟨Z1948,Z6717,Z1948,Z1948⟩,⟨(R u113 Z2921 113),(R Z7556 u64 64),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z247,Z4514,Z247,Z247⟩,⟨Z1391,Z5602,Z1391,Z1391⟩,⟨Z2203,Z6869,Z2203,Z2203⟩,⟨Z3258,(R (R (R (R Z7672 u24 24) u44 44) u64 64) u108 108),Z3258,Z3258⟩⟩,⟨⟨Z506,Z4978,Z506,Z506⟩,⟨(R u29 Z1502 29),Z6126,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u109 Z2409 109),(R (R Z7220 u44 44) u108 108),(R u109 Z2409 109),(R u109 Z2409 109)⟩,⟨Z3618,(R (R (R Z7822 u44 44) u64 64) u108 108),Z3618,Z3618⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R (R (R Z5207 u15 15) u79 79) u84 84),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1751,(R Z6446 u64 64),Z1751,Z1751⟩,⟨(R u113 Z2602 113),(R (R Z7423 u24 24) u80 80),(R u113 Z2602 113),(R u113 Z2602 113)⟩,Z3882⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z4235 u15 15) u79 79),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u93 Z1287 93),(R Z5375 u84 84),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R u39 Z1984 39),(R (R (R Z6786 u44 44) u80 80) u108 108),(R u39 Z1984 39),(R u39 Z1984 39)⟩,⟨Z3018,(R (R Z7581 u44 44) u108 108),Z3018,Z3018⟩⟩,⟨⟨(R (R Z352 u79 79) u103 103),Z4588,(R (R Z352 u79 79) u103 103),(R (R Z352 u79 79) u103 103)⟩,⟨Z1414,Z5667,Z1414,Z1414⟩,⟨(R u45 Z2297 45),Z6987,(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨Z3335,Z7701,Z3335,Z3335⟩⟩,⟨⟨(R Z560 u79 79),(R (R (R Z5057 u15 15) u79 79) u84 84),(R Z560 u79 79),(R Z560 u79 79)⟩,⟨(R u29 Z1557 29),(R Z6234 u80 80),(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R Z2485 u80 80),(R Z7286 u64 64),(R Z2485 u80 80),(R Z2485 u80 80)⟩,Z3708⟩,⟨⟨Z959,(R (R Z5228 u15 15) u79 79),Z959,Z959⟩,⟨Z1800,Z6524,Z1800,Z1800⟩,⟨(R (R Z2677 u84 84) u120 120),(R (R (R Z7454 u44 44) u80 80) u108 108),(R (R Z2677 u84 84) u120 120),(R (R Z2677 u84 84) u120 120)⟩,Z4082⟩⟩,⟨⟨⟨(R u1 Z104 1),(R Z4280 u84 84),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1330,(R Z5436 u86 86),Z1330,Z1330⟩,⟨(R u72 Z2069 72),Z6812,(R u72 Z2069 72),(R u72 Z2069 72)⟩,⟨(R u124 Z3080 124),(R (R (R Z7617 u44 44) u64 64) u108 108),(R u124 Z3080 124),(R u124 Z3080 124)⟩⟩,⟨⟨(R (R u72 Z405 72) u80 80),Z4676,(R (R u72 Z405 72) u80 80),(R (R u72 Z405 72) u80 80)⟩,⟨(R u124 Z1446 124),Z5797,(R u124 Z1446 124),(R u124 Z1446 124)⟩,⟨(R u109 Z2321 109),Z7098,(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3493,(R Z7729 u64 64),Z3493,Z3493⟩⟩,⟨⟨(R Z591 u44 44),(R Z5091 u86 86),(R Z591 u44 44),(R Z591 u44 44)⟩,⟨(R (R Z1630 u24 24) u64 64),(R (R (R Z6322 u44 44) u80 80) u108 108),(R (R Z1630 u24 24) u64 64),(R (R Z1630 u24 24) u64 64)⟩,⟨(R u113 Z2518 113),(R Z7338 u24 24),(R u113 Z2518 113),(R u113 Z2518 113)⟩,Z3761⟩,⟨⟨Z1003,(R (R Z5252 u15 15) u79 79),Z1003,Z1003⟩,⟨Z1834,Z6586,Z1834,Z1834⟩,⟨(R u62 Z2754 62),(R (R Z7485 u64 64) u80 80),(R u62 Z2754 62),(R u62 Z2754 62)⟩,(R Z4132 u86 86)⟩⟩,⟨⟨⟨Z165,(R Z4366 u86 86),Z165,Z165⟩,⟨Z1358,(R Z5494 u86 86),Z1358,Z1358⟩,⟨Z2156,Z6833,Z2156,Z2156⟩,⟨(R u109 (R u93 Z3150 93) 109),(R (R (R Z7645 u24 24) u44 44) u108 108),(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨Z486,(R (R Z4930 u15 15) u79 79),Z486,Z486⟩,⟨(R u93 Z1486 93),Z6032,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u45 Z2338 45),Z7183,(R u45 Z2338 45),(R u45 Z2338 45)⟩,⟨Z3566,(R (R Z7778 u44 44) u108 108),Z3566,Z3566⟩⟩,⟨⟨Z694,Z5151,Z694,Z694⟩,⟨(R u49 (R u1 Z1675 1) 49),Z6384,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2552 113),(R Z7394 u64 64),(R u113 Z2552 113),(R u113 Z2552 113)⟩,Z3847⟩,⟨⟨(R Z1121 u24 24),(R (R Z5280 u15 15) u79 79),(R Z1121 u24 24),(R Z1121 u24 24)⟩,⟨(R Z1868 u108 108),(R (R Z6638 u44 44) u108 108),(R Z1868 u108 108),(R Z1868 u108 108)⟩,⟨Z2831,Z7513,Z2831,Z2831⟩,Z4187⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R (R Z4215 u15 15) u79 79),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1195,(R Z5347 u84 84),Z1195,Z1195⟩,⟨Z1962,Z6759,Z1962,Z1962⟩,⟨(R u62 Z2953 62),(R Z7563 u64 64),(R u62 Z2953 62),(R u62 Z2953 62)⟩⟩,⟨⟨(R Z270 u8 8),Z4526,(R Z270 u8 8),(R Z270 u8 8)⟩,⟨Z1396,Z5618,Z1396,Z1396⟩,⟨(R Z2212 u44 44),(R Z6877 u64 64),(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨Z3263,(R Z7678 u24 24),Z3263,Z3263⟩⟩,⟨⟨Z510,Z4986,Z510,Z510⟩,⟨(R u29 Z1506 29),(R (R Z6142 u44 44) u108 108),(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨Z2444,(R (R (R Z7231 u24 24) u44 44) u108 108),Z2444,Z2444⟩,⟨Z3633,(R (R (R Z7826 u44 44) u64 64) u108 108),Z3633,Z3633⟩⟩,⟨⟨Z906,(R (R (R Z5211 u15 15) u79 79) u86 86),Z906,Z906⟩,⟨Z1758,(R (R (R Z6468 u24 24) u44 44) u108 108),Z1758,Z1758⟩,⟨(R u113 Z2612 113),(R (R Z7429 u24 24) u80 80),(R u113 Z2612 113),(R u113 Z2612 113)⟩,Z3886⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z4252 u15 15) u79 79),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1304,(R Z5383 u84 84),Z1304,Z1304⟩,⟨(R u39 Z2002 39),(R (R Z6792 u64 64) u80 80),(R u39 Z2002 39),(R u39 Z2002 39)⟩,⟨(R u124 Z3029 124),(R (R Z7590 u44 44) u108 108),(R u124 Z3029 124),(R u124 Z3029 124)⟩⟩,⟨⟨(R u72 Z385 72),Z4602,(R u72 Z385 72),(R u72 Z385 72)⟩,⟨Z1419,Z5688,Z1419,Z1419⟩,⟨(R u45 Z2302 45),Z7027,(R u45 Z2302 45),(R u45 Z2302 45)⟩,⟨Z3352,(R (R Z7705 u44 44) u108 108),Z3352,Z3352⟩⟩,⟨⟨(R Z564 u79 79),(R (R Z5061 u15 15) u79 79),(R Z564 u79 79),(R Z564 u79 79)⟩,⟨(R u93 Z1580 93),(R (R Z6265 u44 44) u108 108),(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u113 Z2506 113),(R Z7298 u80 80),(R u113 Z2506 113),(R u113 Z2506 113)⟩,Z3718⟩,⟨⟨Z980,(R (R Z5235 u15 15) u79 79),Z980,Z980⟩,⟨(R Z1814 u103 103),(R (R Z6542 u44 44) u108 108),(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨(R u113 Z2708 113),(R Z7463 u80 80),(R u113 Z2708 113),(R u113 Z2708 113)⟩,Z4088⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z4294 u84 84),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1343,(R Z5449 u86 86),Z1343,Z1343⟩,⟨Z2083,(R Z6819 u24 24),Z2083,Z2083⟩,⟨(R u124 Z3087 124),Z7624,(R u124 Z3087 124),(R u124 Z3087 124)⟩⟩,⟨⟨(R u65 Z440 65),Z4907,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u124 Z1455 124),Z5956,(R u124 Z1455 124),(R u124 Z1455 124)⟩,⟨(R u109 Z2325 109),(R Z7114 u24 24),(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3505,(R (R Z7741 u44 44) u108 108),Z3505,Z3505⟩⟩,⟨⟨Z605,Z5114,Z605,Z605⟩,⟨Z1643,(R Z6332 u80 80),Z1643,Z1643⟩,⟨(R u49 Z2524 49),(R (R Z7346 u44 44) u108 108),(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3765⟩,⟨⟨(R Z1010 u24 24),(R (R Z5259 u15 15) u79 79),(R Z1010 u24 24),(R Z1010 u24 24)⟩,⟨Z1847,(R Z6600 u64 64),Z1847,Z1847⟩,⟨(R (R (R Z2784 u86 86) u120 120) u126 126),Z7495,(R (R (R Z2784 u86 86) u120 120) u126 126),(R (R (R Z2784 u86 86) u120 120) u126 126)⟩,Z4146⟩⟩,⟨⟨⟨(R u72 Z174 72),Z4430,(R u72 Z174 72),(R u72 Z174 72)⟩,⟨Z1369,Z5537,Z1369,Z1369⟩,⟨Z2161,(R (R Z6841 u44 44) u108 108),Z2161,Z2161⟩,⟨(R (R u62 (R Z3181 u61 61) 62) u64 64),(R Z7654 u24 24),(R (R u62 (R Z3181 u61 61) 62) u64 64),(R (R u62 (R Z3181 u61 61) 62) u64 64)⟩⟩,⟨⟨Z492,(R Z4941 u84 84),Z492,Z492⟩,⟨(R u93 Z1490 93),Z6070,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u109 Z2359 109),(R Z7191 u80 80),(R u109 Z2359 109),(R u109 Z2359 109)⟩,⟨Z3578,(R Z7790 u64 64),Z3578,Z3578⟩⟩,⟨⟨(R Z718 u80 80),Z5173,(R Z718 u80 80),(R Z718 u80 80)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z6406,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2556 113),(R (R (R Z7404 u44 44) u80 80) u108 108),(R u113 Z2556 113),(R u113 Z2556 113)⟩,Z3861⟩,⟨⟨(R Z1172 u24 24),(R (R Z5297 u15 15) u79 79),(R Z1172 u24 24),(R Z1172 u24 24)⟩,⟨(R u109 Z1905 109),(R (R Z6648 u44 44) u108 108),(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨(R (R Z2837 u103 103) u120 120),(R Z7521 u64 64),(R (R Z2837 u103 103) u120 120),(R (R Z2837 u103 103) u120 120)⟩,(R (R (R Z4193 u15 15) u79 79) u86 86)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p28073 ok28073)
