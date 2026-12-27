import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1_H3_R1_H1_R1_H3_R1_H2_R1_H1_R1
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
private def s37845 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3187075) (lf 140747420729364) (lf 57349)) (node (lf 1368103) (lf 8855256894083166552088) (lf 1153051262549065832) (lf 1368103)) (node (lf 40136939708425) (lf 810743595673223214) (lf 40136939708425) (lf 40136939708425)) (node (lf 68726792478765) (lf 137999849668640) (lf 68726792478765) (lf 68726792478765))) (node (node (lf 13356032135) (lf 12080930868) (lf 140751985098774) (lf 13356032135)) (node (lf 1369155863667130412) (lf 7527055295275178770462) (lf 1369155863667130412) (lf 1369155863667130412)) (node (lf 7583932489) (lf 900818889842688052) (lf 7583932489) (lf 7583932489)) (node (lf 8389566549) (lf 140754334302278) (lf 8389566549) (lf 8389566549))) (node (node (lf 10134659219) (lf 107214598160438) (lf 1071986461069115424) (lf 10134659219)) (node (lf 135801968320663) (lf 131952938975276) (lf 135801968320663) (lf 135801968320663)) (node (lf 2056413) (lf 963875879145553984) (lf 2056413) (lf 2056413)) (node (lf 3383707) (lf 7231952413996934955016) (lf 3383707) (lf 3383707))) (node (node (lf 10330428900450345598996) (lf 6420178589958019465240) (lf 9076680890955053170744) (lf 10330428900450345598996)) (node (lf 4228309039) (lf 7084333445201925619756) (lf 4228309039) (lf 4228309039)) (node (lf 7315726437) (lf 1130484879457419272) (lf 7315726437) (lf 7315726437)) (node (lf 3195205) (lf 1153052355886694412) (lf 3195205) (lf 3195205)))) (node (node (node (lf 1335431) (lf 1597475) (lf 8707908119275567382548) (lf 1335431)) (node (lf 11745468587) (lf 918817892102406168) (lf 11745468587) (lf 11745468587)) (node (lf 119310502109321) (lf 7896071250339426730030) (lf 119310502109321) (lf 119310502109321)) (node (lf 1067481769849749676) (lf 1130494776941264932) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 2885804043) (lf 1335420) (lf 118758261948448) (lf 2885804043)) (node (lf 31339638464533) (lf 7379517371482252951582) (lf 31339638464533) (lf 31339638464533)) (node (lf 46734814781461) (lf 8855401024664405458996) (lf 46734814781461) (lf 46734814781461)) (node (lf 974903) (lf 1130538762238869612) (lf 974903) (lf 974903))) (node (node (lf 10268876933) (lf 963877535526600768) (lf 8707691955289546227748) (lf 10268876933)) (node (lf 3825639449) (lf 117659824472116) (lf 3825639449) (lf 3825639449)) (node (lf 1843421) (lf 8265060189303468556360) (lf 1843421) (lf 1843421)) (node (lf 3211543) (lf 8560181037701221892104) (lf 3211543) (lf 3211543))) (node (node (lf 972878684850667668) (lf 105563317338136) (lf 9076861034940148318264) (lf 972878684850667668)) (node (lf 11806208975238779568160) (lf 8855247897879028072492) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 15906676901) (lf 1130538755527983112) (lf 15906676901) (lf 15906676901)) (node (lf 3178833) (lf 6125057700878335901710) (lf 3178833) (lf 3178833)))) (node (node (node (lf 4630683653) (lf 107212584894488) (lf 7231862349700968775702) (lf 4630683653)) (node (lf 130303739076749) (lf 963853891463200792) (lf 130303739076749) (lf 130303739076749)) (node (lf 7315497035) (lf 1008901980485697582) (lf 7315497035) (lf 7315497035)) (node (lf 131957436235950) (lf 1130533259983028262) (lf 131957436235950) (lf 131957436235950))) (node (node (lf 1155205) (lf 1080958476085649452) (lf 1044936275599491104) (lf 1155205)) (node (lf 134702591025301) (lf 7527172388865490616350) (lf 134702591025301) (lf 134702591025301)) (node (lf 119311441748119) (lf 8265042165009354391606) (lf 119311441748119) (lf 119311441748119)) (node (lf 7852597305) (lf 8781316786604770230280) (lf 7852597305) (lf 7852597305))) (node (node (lf 100615582834835) (lf 112155823800387) (lf 1044953871812460580) (lf 100615582834835)) (node (lf 516123) (lf 123158187999296) (lf 516123) (lf 516123)) (node (lf 1843297) (lf 963882476215320652) (lf 1843297) (lf 1843297)) (node (lf 3309861) (lf 1153052355618258952) (lf 3309861) (lf 3309861))) (node (node (lf 86441664369572614550798350) (lf 7895981166252251250712) (lf 9003074065242245660740) (lf 86441664369572614550798350)) (node (lf 1728707) (lf 8855301941074556616748) (lf 1728707) (lf 1728707)) (node (lf 16040927463) (lf 137998239006734) (lf 16040927463) (lf 16040927463)) (node (lf 3490139) (lf 1153022669206519822) (lf 3490139) (lf 3490139)))) (node (node (node (lf 4764803079) (lf 900827138461597726) (lf 9002839852772854530070) (lf 4764803079)) (node (lf 96218744414351) (lf 10604216350) (lf 96218744414351) (lf 96218744414351)) (node (lf 1062970472097415308) (lf 8264961099116549947444) (lf 1062970472097415308) (lf 1062970472097415308)) (node (lf 141303419347177) (lf 118760409694235) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 10671480967) (lf 900827139937992756) (lf 1062958370958917664) (lf 10671480967)) (node (lf 65424633258007) (lf 86869740732446) (lf 65424633258007) (lf 65424633258007)) (node (lf 123159866687688) (lf 8855401025763917086774) (lf 123159866687688) (lf 123159866687688)) (node (lf 1720439936224313406) (lf 747672307484590088) (lf 1720439936224313406) (lf 1720439936224313406))) (node (node (lf 7895918115861830975622) (lf 117653516222531) (lf 8707745999584586399782) (lf 7895918115861830975622)) (node (lf 4362575917) (lf 688206) (lf 4362575917) (lf 4362575917)) (node (lf 1892581) (lf 8322187342) (lf 1892581) (lf 1892581)) (node (lf 3424565) (lf 9002839847275296391180) (lf 3424565) (lf 3424565))) (node (node (lf 417827) (lf 7084360455804573614104) (lf 1153056757825585222) (lf 417827)) (node (lf 1630279) (lf 1008900880974069804) (lf 1630279) (lf 1630279)) (node (lf 1080992019110461640) (lf 1130531059751780372) (lf 1080992019110461640) (lf 1080992019110461640)) (node (lf 3309929) (lf 1153056754067488782) (lf 3309929) (lf 3309929))))) (node (node (node (node (lf 548871) (lf 3416479) (lf 7231952420594004721684) (lf 548871)) (node (lf 88859811120685952352403462) (lf 864774696573861912) (lf 9076870070726705397868) (lf 88859811120685952352403462)) (node (lf 7047028805) (lf 810743598760230958) (lf 7047028805) (lf 7047028805)) (node (lf 68726792429613) (lf 108856349032475) (lf 68726792429613) (lf 68726792429613))) (node (node (lf 9740205143286557491204) (lf 13423370312) (lf 9003074039953478221846) (lf 9740205143286557491204)) (node (lf 1466419) (lf 8264925058224903012382) (lf 1466419) (lf 1466419)) (node (lf 1513262256589733960) (lf 8265060178308352278580) (lf 1513262256589733960) (lf 1513262256589733960)) (node (lf 16443654372) (lf 138005085618292) (lf 16443654372) (lf 16443654372))) (node (node (lf 14161207443) (lf 963877534855512118) (lf 1108016358136594464) (lf 14161207443)) (node (lf 9076626847213796245654) (lf 112161863598126) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 1728715) (lf 963875879145603136) (lf 1728715) (lf 1728715)) (node (lf 3260681) (lf 8707691939896383438856) (lf 3260681) (lf 3260681))) (node (node (lf 84122774184073) (lf 7379409281792660979736) (lf 8707755016679445807160) (lf 84122774184073)) (node (lf 516143) (lf 783720898799976492) (lf 516143) (lf 516143)) (node (lf 7852630117) (lf 1130504670667014152) (lf 7852630117) (lf 7852630117)) (node (lf 3342661) (lf 6051207674188580175886) (lf 3342661) (lf 3342661)))) (node (node (node (lf 1335443) (lf 13087473688) (lf 9076861015148939018260) (lf 1335443)) (node (lf 8633859947400709554314) (lf 8855355973274968883224) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 972888033719779464) (lf 7527172397661583638574) (lf 972888033719779464) (lf 972888033719779464)) (node (lf 7584211023) (lf 138003206144036) (lf 7584211023) (lf 7584211023))) (node (node (lf 13624254603) (lf 864785690951942188) (lf 1098968476816801824) (lf 13624254603)) (node (lf 93091568025198314593337380) (lf 7896026205547059920926) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 12544308438262509879316) (lf 1080962874937835572) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 7986667575) (lf 140754334629998) (lf 7986667575) (lf 7986667575))) (node (node (lf 1237015) (lf 918844286085726280) (lf 8560172045895129923620) (lf 1237015)) (node (lf 106115288719513) (lf 109963377180726) (lf 106115288719513) (lf 106115288719513)) (node (lf 6510338127) (lf 1008916274136858696) (lf 6510338127) (lf 6510338127)) (node (lf 3424537) (lf 1153030365385375752) (lf 3424537) (lf 3424537))) (node (node (lf 221195) (lf 10201235480) (lf 8707755023276515573828) (lf 221195)) (node (lf 1153027620231151800) (lf 7527091331768779194412) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 9003074085041038983332) (lf 1130493675819008012) (lf 9003074085041038983332) (lf 9003074085041038983332)) (node (lf 3375445) (lf 972867688995258382) (lf 3375445) (lf 3375445)))) (node (node (node (lf 11074084997) (lf 963877532842246168) (lf 8781388851895389683734) (lf 11074084997)) (node (lf 1062952877763674252) (lf 94568603549726) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 7315496973) (lf 1008901980485746734) (lf 7315496973) (lf 7315496973)) (node (lf 7584211053) (lf 140754334040102) (lf 7584211053) (lf 7584211053))) (node (node (lf 1679501) (lf 107213927448620) (lf 1107986671322202144) (lf 1679501)) (node (lf 6936804533563976614036) (lf 8855337962174994251806) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 135804250415255) (lf 918834385179476022) (lf 135804250415255) (lf 135804250415255)) (node (lf 206715971502136) (lf 6124994647185017716744) (lf 206715971502136) (lf 206715971502136))) (node (node (lf 118208171548823) (lf 1008918473160097859) (lf 1108004266595762212) (lf 118208171548823)) (node (lf 1548467) (lf 13422411848) (lf 1548467) (lf 1548467)) (node (lf 1153045214564942040) (lf 1008918473160163404) (lf 1153045214564942040) (lf 1153045214564942040)) (node (lf 3227943) (lf 828739301008474124) (lf 3227943) (lf 3227943))) (node (node (lf 122056462221454) (lf 6641611576436974796824) (lf 1153055658179723332) (lf 122056462221454)) (node (lf 55531042086981) (lf 7896107278036934131756) (lf 55531042086981) (lf 55531042086981)) (node (lf 16577847527) (lf 1130512367651176462) (lf 16577847527) (lf 16577847527)) (node (lf 3408225) (lf 9076680867865308987406) (lf 3408225) (lf 3408225)))) (node (node (node (lf 2617434119) (lf 107212987547678) (lf 8560172038198548529174) (lf 2617434119)) (node (lf 131404458746023) (lf 7379472335485979164702) (lf 131404458746023) (lf 131404458746023)) (node (lf 5302181903) (lf 7527136372163099492404) (lf 5302181903) (lf 5302181903)) (node (lf 140753663525096) (lf 1130534361507938372) (lf 140753663525096) (lf 140753663525096))) (node (node (lf 96217938911367) (lf 107214463942708) (lf 140750776483872) (lf 96217938911367)) (node (lf 93696104730989123407855638) (lf 8855401012569777553438) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1008925627905540248) (lf 900825484228100160) (lf 1008925627905540248) (lf 1008925627905540248)) (node (lf 17248813248) (lf 118756382867464) (lf 17248813248) (lf 17248813248))) (node (node (lf 7896026205551422750854) (lf 8322187331) (lf 1044953871946678310) (lf 7896026205551422750854)) (node (lf 8389107757) (lf 1015886) (lf 8389107757) (lf 8389107757)) (node (lf 1876131) (lf 123153624596558) (lf 1876131) (lf 1876131)) (node (lf 3391803) (lf 8560172032700990390284) (lf 3391803) (lf 3391803))) (node (node (lf 1466531) (lf 810731501447970840) (lf 1108013066178445416) (lf 1466531)) (node (lf 98531217785703672605851654) (lf 1008900880974118956) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 131957033582792) (lf 140754333892628) (lf 131957033582792) (lf 131957033582792)) (node (lf 3162479) (lf 8707538824106122330132) (lf 3162479) (lf 3162479))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3539325) (lf 7305793440084505690132) (lf 77978150488493595035746308)) (node (lf 819750800901554310) (lf 8855301930079440338968) (lf 1153056760375722092) (lf 819750800901554310)) (node (lf 12101532526851584983048) (lf 819750794927980590) (lf 12101532526851584983048) (lf 12101532526851584983048)) (node (lf 132507057873069) (lf 138004279394336) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 1188989885655097348) (lf 1597518) (lf 9076870023447705403414) (lf 1188989885655097348)) (node (lf 12148170899) (lf 7084360459103108497438) (lf 12148170899) (lf 12148170899)) (node (lf 1728595) (lf 1008905279020580916) (lf 1728595) (lf 1728595)) (node (lf 134706416615604) (lf 1130534363923857512) (lf 134706416615604) (lf 134706416615604))) (node (node (lf 46730922074117) (lf 107214598537270) (lf 140753998102560) (lf 46730922074117)) (node (lf 35737953558581) (lf 131953073193006) (lf 35737953558581) (lf 35737953558581)) (node (lf 1810525) (lf 8265105220901695832128) (lf 1810525) (lf 1810525)) (node (lf 3195149) (lf 7305793433487435923464) (lf 3195149) (lf 3195149))) (node (node (lf 119307280507017) (lf 7895918115857467949080) (lf 1153030368606601272) (lf 119307280507017)) (node (lf 12953575583) (lf 6715425585324827770924) (lf 12953575583) (lf 12953575583)) (node (lf 7852564517) (lf 1130512367248523272) (lf 7852564517) (lf 7852564517)) (node (lf 3293511) (lf 882783596853854222) (lf 3293511) (lf 3293511)))) (node (node (node (lf 872488965) (lf 810731500307120152) (lf 118757322391574) (lf 872488965)) (node (lf 3020201997) (lf 1080947480969461784) (lf 3020201997) (lf 3020201997)) (node (lf 5302231115) (lf 8855337970971087274030) (lf 5302231115) (lf 5302231115)) (node (lf 7449731119) (lf 1130537657895387172) (lf 7449731119) (lf 7449731119))) (node (node (lf 1155085) (lf 918828892922937388) (lf 118758396182560) (lf 1155085)) (node (lf 101716973740197) (lf 7379562407478526738462) (lf 101716973740197) (lf 101716973740197)) (node (lf 1761367) (lf 864791189650931766) (lf 1761367) (lf 1761367)) (node (lf 135805928259766) (lf 8707493781512778776584) (lf 135805928259766) (lf 135805928259766))) (node (node (lf 47830836387863) (lf 109956800512067) (lf 1153029267752779812) (lf 47830836387863)) (node (lf 864792845495992472) (lf 123157516910646) (lf 864792845495992472) (lf 864792845495992472)) (node (lf 778327) (lf 1008916274136907848) (lf 778327) (lf 778327)) (node (lf 3440927) (lf 8707908112678497615880) (lf 3440927) (lf 3440927))) (node (node (lf 14765162636) (lf 10201563160) (lf 1044953873959944260) (lf 14765162636)) (node (lf 140750441906360) (lf 8264961094718503436332) (lf 140750441906360) (lf 140750441906360)) (node (lf 7047274567) (lf 1130512367516958732) (lf 7047274567) (lf 7047274567)) (node (lf 3490133) (lf 9076536752677232869390) (lf 3490133) (lf 3490133)))) (node (node (node (lf 13221601413) (lf 10940039198) (lf 8781397859094644441110) (lf 13221601413)) (node (lf 3154468903) (lf 105563719991326) (lf 3154468903) (lf 3154468903)) (node (lf 130305886871693) (lf 963865986091106350) (lf 130305886871693) (lf 130305886871693)) (node (lf 925807) (lf 1130531062167699512) (lf 925807) (lf 925807))) (node (node (lf 13758734477) (lf 95663149309998) (lf 1044942872669356064) (lf 13758734477)) (node (lf 9002857884217955877012) (lf 7896125284738862252062) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 9076798002144061571222) (lf 918834387863830582) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 1711436585663037500) (lf 972859992011096072) (lf 1711436585663037500) (lf 1711436585663037500))) (node (node (lf 100615985488019) (lf 5637783619) (lf 9003056033251550101540) (lf 100615985488019)) (node (lf 1564843) (lf 131954818023496) (lf 1564843) (lf 1564843)) (node (lf 140752589668568) (lf 8855401037858544992332) (lf 140752589668568) (lf 140752589668568)) (node (lf 3391789) (lf 1062926485121400844) (lf 3391789) (lf 3391789))) (node (node (lf 35736342749209) (lf 7527055291976643887128) (lf 1108004268877463622) (lf 35736342749209)) (node (lf 97926681115941660810297348) (lf 918828887218683948) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 16577781927) (lf 1130534357884059662) (lf 16577781927) (lf 16577781927)) (node (lf 3539297) (lf 1044953870336065550) (lf 3539297) (lf 3539297)))) (node (node (node (lf 10134560903) (lf 963877533244899358) (lf 972886381230080022) (lf 10134560903)) (node (lf 1071961176664260774) (lf 7895981169550786134046) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 100949364644899552838074382) (lf 8265006135112823734324) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 16443662515) (lf 140754334285892) (lf 16443662515) (lf 16443662515))) (node (node (lf 9530605704) (lf 963877534721294388) (lf 134154915053600) (lf 9530605704)) (node (lf 135802102669491) (lf 98967589650476) (lf 135802102669491) (lf 135802102669491)) (node (lf 761883) (lf 900825486912454720) (lf 761883) (lf 761883)) (node (lf 3162371) (lf 1098953083653980168) (lf 3162371) (lf 3162371))) (node (node (lf 31337759301653) (lf 117660831416406) (lf 1153049059096592422) (lf 31337759301653)) (node (lf 12685058221) (lf 123159664394326) (lf 12685058221) (lf 12685058221)) (node (lf 1892515) (lf 1080987063388209236) (lf 1892515) (lf 1892515)) (node (lf 3350935) (lf 1062968268711362572) (lf 3350935) (lf 3350935))) (node (node (lf 10773348927598900822020) (lf 810731504132325400) (lf 140753327816812) (lf 10773348927598900822020)) (node (lf 1035945575462789314) (lf 8855401020266358947884) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 16040960235) (lf 1130512368188047382) (lf 16040960235) (lf 16040960235)) (node (lf 3309935) (lf 828743699054985236) (lf 3309935) (lf 3309935))))) (node (node (node (node (lf 1335429) (lf 3441023) (lf 1153029266679037972) (lf 1335429)) (node (lf 8486322024707295297670) (lf 900803493995544600) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 128107668906183) (lf 7379562416274619760686) (lf 128107668906183) (lf 128107668906183)) (node (lf 1080994218402152652) (lf 135247849324571) (lf 1080994218402152652) (lf 1080994218402152652))) (node (node (lf 13490004101) (lf 15033172003) (lf 1153056754604359702) (lf 13490004101)) (node (lf 16308920467) (lf 8264952079822667284510) (lf 16308920467) (lf 16308920467)) (node (lf 14430134419) (lf 1008905279020630068) (lf 14430134419) (lf 14430134419)) (node (lf 7986896983) (lf 1071986461069115419) (lf 7986896983) (lf 7986896983))) (node (node (lf 83418980840614172431630340) (lf 107215269249088) (lf 7231952429390097743908) (lf 83418980840614172431630340)) (node (lf 4362543159) (lf 109963242962996) (lf 4362543159) (lf 4362543159)) (node (lf 6241820749) (lf 1008911877969543232) (lf 6241820749) (lf 6241820749)) (node (lf 3260687) (lf 9002893888271801679880) (lf 3260687) (lf 3260687))) (node (node (lf 119309428007061) (lf 94568200896536) (lf 1108004267937939512) (lf 119309428007061)) (node (lf 864796144030826654) (lf 810742496161595436) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 15638241477) (lf 1130533257969762312) (lf 15638241477) (lf 15638241477)) (node (lf 3440973) (lf 1062927584633028622) (lf 3440973) (lf 3440973)))) (node (node (node (lf 1409392645) (lf 900827138058944536) (lf 1107967979624333334) (lf 1409392645)) (node (lf 95119232770189) (lf 1080947480969510936) (lf 95119232770189) (lf 95119232770189)) (node (lf 13758980235) (lf 7896125293534955274286) (lf 13758980235) (lf 13758980235)) (node (lf 131957436268774) (lf 1130511269750145062) (lf 131957436268774) (lf 131957436268774))) (node (node (lf 11610988683) (lf 107213927071788) (lf 1107976775717404704) (lf 11610988683)) (node (lf 103916265447589) (lf 7896071241543333707806) (lf 103916265447589) (lf 103916265447589)) (node (lf 12617996332616565440534) (lf 7527172402059630149686) (lf 12617996332616565440534) (lf 12617996332616565440534)) (node (lf 1112522164304265398) (lf 7305577260705321746440) (lf 1112522164304265398) (lf 1112522164304265398))) (node (node (lf 47832447049751) (lf 109959484866627) (lf 8781541981979301953572) (lf 47832447049751)) (node (lf 516157) (lf 112163071557696) (lf 516157) (lf 516157)) (node (lf 778271) (lf 8855401035659521736776) (lf 778271) (lf 778271)) (node (lf 3277089) (lf 8781713103371979554824) (lf 3277089) (lf 3277089))) (node (node (lf 1302559) (lf 7084324427007554584600) (lf 8707908145663846449220) (lf 1302559)) (node (lf 680003) (lf 864785691690139692) (lf 680003) (lf 680003)) (node (lf 7449927719) (lf 1130534357749841932) (lf 7449927719) (lf 7449927719)) (node (lf 3490135) (lf 7305739393590442262542) (lf 3490135) (lf 3490135)))) (node (node (node (lf 1105927) (lf 810734798842003486) (lf 7305739397988488773654) (lf 1105927)) (node (lf 7449468943) (lf 10603888670) (lf 7449468943) (lf 7449468943)) (node (lf 990904631520952460) (lf 7527091336166825705524) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 925801) (lf 1130538758749208632) (lf 925801) (lf 925801))) (node (node (lf 9961593105864873598986) (lf 95665833664558) (lf 1107993268392067104) (lf 9961593105864873598986)) (node (lf 31339772698647) (lf 86867056377886) (lf 31339772698647) (lf 31339772698647)) (node (lf 123709622509769) (lf 963870381587464246) (lf 123709622509769) (lf 123709622509769)) (node (lf 210014640652382) (lf 9002686722688942260232) (lf 210014640652382) (lf 210014640652382))) (node (node (lf 118208171532423) (lf 123151745400899) (lf 9076870031144286797860) (lf 118208171532423)) (node (lf 2056363) (lf 117661435084876) (lf 2056363) (lf 2056363)) (node (lf 942181) (lf 1080976069077368908) (lf 942181) (lf 942181)) (node (lf 3244337) (lf 972867688861040652) (lf 3244337) (lf 3244337))) (node (node (lf 1297071879269629976) (lf 8264925054926368129048) (lf 9003074066341757288518) (lf 1297071879269629976)) (node (lf 918844288368394372) (lf 8855355984270085161004) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 7584161865) (lf 1130504671472320532) (lf 7584161865) (lf 7584161865)) (node (lf 3342691) (lf 9003074035555431710734) (lf 3342691) (lf 3342691)))) (node (node (node (lf 11208351879) (lf 107212987924510) (lf 1153030366324899862) (lf 11208351879)) (node (lf 4362461229) (lf 6641611579735509680158) (lf 4362461229) (lf 4362461229)) (node (lf 6510207049) (lf 900818886755680308) (lf 6510207049) (lf 6510207049)) (node (lf 9224480056519836713138) (lf 1130533262130511942) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 1147016) (lf 98966986260532) (lf 1071984262045827104) (lf 1147016)) (node (lf 101717107859607) (lf 112161729380396) (lf 101717107859607) (lf 101717107859607)) (node (lf 12765570287955020955674) (lf 8265060184905422045248) (lf 12765570287955020955674) (lf 12765570287955020955674)) (node (lf 3416479) (lf 7305649318299359805448) (lf 3416479) (lf 3416479))) (node (node (lf 18143619751945) (lf 131949717749827) (lf 972885284000137272) (lf 18143619751945)) (node (lf 4362592311) (lf 15033401440) (lf 4362592311) (lf 4362592311)) (node (lf 1990851) (lf 1080987064193646688) (lf 1990851) (lf 1990851)) (node (lf 3506497) (lf 1153049057351761932) (lf 3506497) (lf 3506497))) (node (node (lf 1026919682631049378) (lf 819738700300075032) (lf 140753998905462) (lf 1026919682631049378)) (node (lf 1035945575395639430) (lf 6715425586424339398702) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 16040943787) (lf 1130534358420930582) (lf 16040943787) (lf 16040943787)) (node (lf 3375481) (lf 1044916484389994516) (lf 3375481) (lf 3375481)))))) (node (node (node (node (node (lf 90117) (lf 3219847) (lf 6789140490831622602772) (lf 90117)) (node (lf 10846928735012479320070) (lf 819738703387082776) (lf 1153052362060709992) (lf 10846928735012479320070)) (node (lf 7047028807) (lf 810743596075876398) (lf 7047028807) (lf 7047028807)) (node (lf 68727060930637) (lf 138001057775648) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 7305658333200028598407) (lf 12215148598) (lf 8707908120375079010326) (lf 7305658333200028598407)) (node (lf 167133283991596) (lf 783713201815928862) (lf 167133283991596) (lf 167133283991596)) (node (lf 7584096333) (lf 918833285265195060) (lf 7584096333) (lf 7584096333)) (node (lf 8389566517) (lf 138004280311912) (lf 8389566517) (lf 8389566517))) (node (node (lf 12013707411) (lf 100061195821110) (lf 1099008059235991584) (lf 12013707411)) (node (lf 7010591510958326464662) (lf 11543740460) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1827027) (lf 1008911876090347584) (lf 1827027) (lf 1827027)) (node (lf 3178761) (lf 7305739390291907379208) (lf 3178761) (lf 3178761))) (node (node (lf 10330428896601853558792) (lf 6641539518842936737816) (lf 1153029269094957112) (lf 10330428896601853558792)) (node (lf 4228309023) (lf 7379481350381815316524) (lf 4228309023) (lf 4228309023)) (node (lf 7852597349) (lf 137997836353544) (lf 7852597349) (lf 7852597349)) (node (lf 3227973) (lf 1153055654421626892) (lf 3227973) (lf 3227973)))) (node (node (node (lf 1597575) (lf 711652308504789016) (lf 9003056024455457079316) (lf 1597575)) (node (lf 11611234443) (lf 918817892505059352) (lf 11611234443) (lf 11611234443)) (node (lf 128106595131529) (lf 8265006131814288850990) (lf 128106595131529) (lf 128106595131529)) (node (lf 1080994217999302828) (lf 1130504672546062372) (lf 1080994217999302828) (lf 1080994217999302828))) (node (node (lf 80396297311661228071944203) (lf 1597564) (lf 1044925280483049504) (lf 80396297311661228071944203)) (node (lf 64325255864357) (lf 7527091324072197799966) (lf 64325255864357) (lf 64325255864357)) (node (lf 64327135043605) (lf 963869284625989684) (lf 64327135043605) (lf 64327135043605)) (node (lf 7986798679) (lf 140754334613612) (lf 7986798679) (lf 7986798679))) (node (node (lf 12147957909) (lf 1008911876090257472) (lf 9002839860469435924516) (lf 12147957909)) (node (lf 4362543129) (lf 123157382692916) (lf 4362543129) (lf 4362543129)) (node (lf 1810637) (lf 8855355999663247949896) (lf 1810637) (lf 1810637)) (node (lf 3277079) (lf 8707754990291166740488) (lf 3277079) (lf 3277079))) (node (node (lf 972878684850667656) (lf 109961363914776) (lf 1153055657374416952) (lf 972878684850667656)) (node (lf 141300197744825) (lf 810742499248603180) (lf 141300197744825) (lf 141300197744825)) (node (lf 16443547845) (lf 140754333794312) (lf 16443547845) (lf 16443547845)) (node (lf 3211601) (lf 6789140487533087719438) (lf 3211601) (lf 3211601)))) (node (node (node (lf 4630814725) (lf 83568521404440) (lf 7305649325995941199894) (lf 4630814725)) (node (lf 846771849111306380) (lf 8855446045267516456984) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 6241755205) (lf 1080959575597367342) (lf 6241755205) (lf 6241755205)) (node (lf 131407344877742) (lf 1130534359494672422) (lf 131407344877742) (lf 131407344877742))) (node (node (lf 11610988677) (lf 1080971124496269356) (lf 1062950674377408544) (lf 11610988677)) (node (lf 103915996881045) (lf 900806792127774750) (lf 103915996881045) (lf 103915996881045)) (node (lf 122610110881991) (lf 8855337975369133785142) (lf 122610110881991) (lf 122610110881991)) (node (lf 206716105818216) (lf 9002677715489687502856) (lf 206716105818216) (lf 206716105818216))) (node (node (lf 118207768879251) (lf 112163272949836) (lf 1062968270321975332) (lf 118207768879251)) (node (lf 417835) (lf 131954281152576) (lf 417835) (lf 417835)) (node (lf 1585320401457348640) (lf 1080976068271784012) (lf 1585320401457348640) (lf 1585320401457348640)) (node (lf 3326245) (lf 1153002877862707212) (lf 3326245) (lf 3326245))) (node (node (lf 86441664369572064459407374) (lf 8264916047727113371672) (lf 9076861041537218084932) (lf 86441664369572064459407374)) (node (lf 1613893) (lf 7527172396562072010796) (lf 1613893) (lf 1613893)) (node (lf 16577798375) (lf 1130493675953225742) (lf 16577798375) (lf 16577798375)) (node (lf 3539291) (lf 7305793436785970806798) (lf 3539291) (lf 3539291)))) (node (node (node (lf 1543626759) (lf 918821190502998046) (lf 9076626829067826954262) (lf 1543626759)) (node (lf 131403384971431) (lf 6641602572536254922782) (lf 131403384971431) (lf 131403384971431)) (node (lf 5302214727) (lf 8855256909476329340980) (lf 5302214727) (lf 5302214727)) (node (lf 132507124990184) (lf 138003206406212) (lf 132507124990184) (lf 132507124990184))) (node (node (lf 11745222791) (lf 918833285130903604) (lf 1071965570347876384) (lf 11745222791)) (node (lf 65424633159703) (lf 1080950779504394270) (lf 65424633159703) (lf 65424633159703)) (node (lf 1008925627905540248) (lf 963870384137617462) (lf 1008925627905540248) (lf 1008925627905540248)) (node (lf 141303419248833) (lf 828737101985218568) (lf 141303419248833) (lf 141303419248833))) (node (node (lf 7896026205551489900690) (lf 117660831105108) (lf 9076680881059448520742) (lf 7896026205551489900690)) (node (lf 8389140541) (lf 14362001486) (lf 8389140541) (lf 8389140541)) (node (lf 1925349) (lf 1080981565829988430) (lf 1925349) (lf 1925349)) (node (lf 3359031) (lf 1153022669072302092) (lf 3359031) (lf 3359031))) (node (node (lf 1351843) (lf 7379508360984463310872) (lf 1062977069904658536) (lf 1351843)) (node (lf 47834058006599) (lf 1080958476085739564) (lf 47834058006599) (lf 47834058006599)) (node (lf 131957033582820) (lf 1130533258775068692) (lf 131957033582820) (lf 131957033582820)) (node (lf 3342697) (lf 6789077440436839301140) (lf 3342697) (lf 3342697))))) (node (node (node (node (lf 155659) (lf 3441021) (lf 972878684514353172) (lf 155659)) (node (lf 100617059360903) (lf 864774696976515096) (lf 1153052362329145452) (lf 100617059360903)) (node (lf 4899512329) (lf 7084369475098456277038) (lf 4899512329) (lf 4899512329)) (node (lf 68726792233005) (lf 138001997414432) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 1188989884648439812) (lf 13690830883) (lf 9076861016248450646038) (lf 1188989884648439812)) (node (lf 3691421747) (lf 8855220868584682405918) (lf 3691421747) (lf 3691421747)) (node (lf 1513271052682756168) (lf 8855355988668131672116) (lf 1513271052682756168) (lf 1513271052682756168)) (node (lf 134706416615604) (lf 138005219836022) (lf 134706416615604) (lf 134706416615604))) (node (node (lf 945853788350218387) (lf 1008906378532118582) (lf 140753461166112) (lf 945853788350218387)) (node (lf 9076653869361651826838) (lf 11677581358) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 2056403) (lf 1008911876090396736) (lf 2056403) (lf 2056403)) (node (lf 3293449) (lf 8781478916191355863048) (lf 3293449) (lf 3293449))) (node (node (lf 101715094462613) (lf 7526983234382605828120) (lf 8781541992974418231352) (lf 101715094462613)) (node (lf 516127) (lf 7895990184446622285868) (lf 516127) (lf 516127)) (node (lf 7315693637) (lf 882780298318929928) (lf 7315693637) (lf 7315693637)) (node (lf 3162439) (lf 1153003977508569102) (lf 3162439) (lf 3162439)))) (node (node (node (lf 1597587) (lf 774702703288090648) (lf 828744798566613014) (lf 1597587)) (node (lf 1417261) (lf 918817895189413912) (lf 1417261) (lf 1417261)) (node (lf 1044945627757707400) (lf 900815588220796974) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 7584210991) (lf 1130531060825522212) (lf 7584210991) (lf 7584210991))) (node (node (lf 11476787339) (lf 878307491996762156) (lf 1107975676205760544) (lf 11476787339)) (node (lf 93091568025198314593337364) (lf 8264961087021922041886) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 12544308434414017740820) (lf 7379562420672666271798) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 135805995245751) (lf 1130538762775740532) (lf 135805995245751) (lf 135805995245751))) (node (node (lf 17044108140563) (lf 918844288233209928) (lf 8781532974780047196196) (lf 17044108140563)) (node (lf 106115288703129) (lf 112162400469046) (lf 106115288703129) (lf 106115288703129)) (node (lf 794719) (lf 1080973869248528456) (lf 794719) (lf 794719)) (node (lf 3490073) (lf 1044953869933412360) (lf 3490073) (lf 3490073))) (node (node (lf 12684796045) (lf 117657945423896) (lf 9002902928456405270596) (lf 12684796045)) (node (lf 1153027620231151800) (lf 819749695416352812) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 1892455) (lf 1130494775330652172) (lf 1892455) (lf 1892455)) (node (lf 3391829) (lf 8560027918612425900046) (lf 3391829) (lf 3391829)))) (node (node (node (lf 13221568645) (lf 1008889885857701912) (lf 9076536757075279380502) (lf 13221568645)) (node (lf 8707709974640019669132) (lf 95668115193886) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 59928551661581) (lf 1080959575597416494) (lf 59928551661581) (lf 59928551661581)) (node (lf 7584211053) (lf 1130511270958104632) (lf 7584211053) (lf 7584211053))) (node (node (lf 13758734477) (lf 810743594935025710) (lf 140749836845088) (lf 13758734477)) (node (lf 9002857885867424759972) (lf 900806795214782494) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 135804116066455) (lf 7896125297933001785398) (lf 135804116066455) (lf 135804116066455)) (node (lf 2056435) (lf 6789077433839769534472) (lf 2056435) (lf 2056435))) (node (node (lf 100615582834823) (lf 1080976073842098252) (lf 140751985213476) (lf 100615582834823)) (node (lf 1548459) (lf 13422461000) (lf 1548459) (lf 1548459)) (node (lf 123709958095064) (lf 1080976068271833164) (lf 123709958095064) (lf 123709958095064)) (node (lf 3260711) (lf 882782497342226444) (lf 3260711) (lf 3260711))) (node (node (lf 122058542669974) (lf 6715398552731947221016) (lf 1044953874094161990) (lf 122058542669974)) (node (lf 46734412128261) (lf 8265042159511796252716) (lf 46734412128261) (lf 46734412128261)) (node (lf 16040911047) (lf 138003205963790) (lf 16040911047) (lf 16040911047)) (node (lf 3440993) (lf 1153029266276384782) (lf 3440993) (lf 3440993)))) (node (node (node (lf 4764917767) (lf 86867056287774) (lf 8707745990788493377558) (lf 4764917767)) (node (lf 131403384938639) (lf 7527046288075924013086) (lf 131403384938639) (lf 131403384938639)) (node (lf 7449731087) (lf 864790089736650804) (lf 7449731087) (lf 7449731087)) (node (lf 7986913395) (lf 1130537660042870852) (lf 7986913395) (lf 7986913395))) (node (node (lf 783713206178758790) (lf 98961684193332) (lf 127557845188640) (lf 783713206178758790)) (node (lf 93696104703966975552176150) (lf 963857189998084126) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 123159866572952) (lf 7896107289032050409536) (lf 123159866572952) (lf 123159866572952)) (node (lf 141303352131776) (lf 1044909887320227848) (lf 141303352131776) (lf 141303352131776))) (node (node (lf 1253401) (lf 13087244372) (lf 1071975469710950438) (lf 1253401)) (node (lf 12953559221) (lf 15033172052) (lf 12953559221) (lf 12953559221)) (node (lf 1925351) (lf 131949717749838) (lf 1925351) (lf 1925351)) (node (lf 3440955) (lf 1153029266142167052) (lf 3440955) (lf 3440955))) (node (node (lf 1351717) (lf 7896017195049270280216) (lf 1071986468182671468) (lf 1351717)) (node (lf 98531217821732469624815622) (lf 1080958476085788716) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 131957033566408) (lf 137998775877654) (lf 131957033566408) (lf 131957033566408)) (node (lf 3211631) (lf 8781325800401094754324) (lf 3211631) (lf 3211631))))) (node (node (node (node (lf 1106053) (lf 3359103) (lf 8560172037099036901396) (lf 1106053)) (node (lf 1035927981531652258) (lf 864774699660869656) (lf 9076897093423981297774) (lf 1035927981531652258)) (node (lf 119310502125765) (lf 7896026214343152943150) (lf 119310502125765) (lf 119310502125765)) (node (lf 132507057823949) (lf 138004547862560) (lf 132507057823949) (lf 132507057823949))) (node (node (lf 10268778631) (lf 1335380) (lf 1153052356557783062) (lf 10268778631)) (node (lf 16308936883) (lf 7527082316872943042590) (lf 16308936883) (lf 16308936883)) (node (lf 5839167571) (lf 1080962874132250676) (lf 5839167571) (lf 5839167571)) (node (lf 16443539636) (lf 1130537662458789992) (lf 16443539636) (lf 16443539636))) (node (node (lf 46732801155093) (lf 900827140743299136) (lf 7305658340891777351716) (lf 46732801155093)) (node (lf 31339772813337) (lf 11677958190) (lf 31339772813337) (lf 31339772813337)) (node (lf 6510321749) (lf 8855401031261475225664) (lf 6510321749) (lf 6510321749)) (node (lf 3244301) (lf 972885280778911752) (lf 3244301) (lf 3244301))) (node (node (lf 119309428007063) (lf 8264852997332330070040) (lf 1044953873154637880) (lf 119309428007063)) (node (lf 12819292335) (lf 7084360466799689891884) (lf 12819292335) (lf 12819292335)) (node (lf 6778560549) (lf 118756382826504) (lf 6778560549) (lf 6778560549)) (node (lf 3342663) (lf 891790796242812942) (lf 3342663) (lf 3342663)))) (node (node (node (lf 1409359877) (lf 878300893584719896) (lf 1044917583901622294) (lf 1409359877)) (node (lf 7315234853) (lf 83571205849112) (lf 7315234853) (lf 7315234853)) (node (lf 7181279307) (lf 900815591307804718) (lf 7181279307) (lf 7181279307)) (node (lf 110620845065368920025317422) (lf 1130538757407031332) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 42334217674763) (lf 918828887084392492) (lf 1044926379994693664) (lf 42334217674763)) (node (lf 134702591025331) (lf 7527136360068471586846) (lf 134702591025331) (lf 134702591025331)) (node (lf 65426781003799) (lf 7896071254737473241142) (lf 65426781003799) (lf 65426781003799)) (node (lf 135805928128694) (lf 666607513789169672) (lf 135805928128694) (lf 135805928128694))) (node (node (lf 47832447000599) (lf 109964249694280) (lf 972886382169604132) (lf 47832447000599)) (node (lf 101717040857240) (lf 131953610063926) (lf 101717040857240) (lf 101717040857240)) (node (lf 6376054815) (lf 1080973869248577608) (lf 6376054815) (lf 6376054815)) (node (lf 3490079) (lf 8781695088973470040072) (lf 3490079) (lf 3490079))) (node (node (lf 14765490324) (lf 6420241640352802766872) (lf 1062968272469459012) (lf 14765490324)) (node (lf 565315) (lf 819749698503360556) (lf 565315) (lf 565315)) (node (lf 7047274535) (lf 138003205947404) (lf 7047274535) (lf 7047274535)) (node (lf 3359063) (lf 1153011674090078222) (lf 3359063) (lf 3359063)))) (node (node (node (lf 11074183301) (lf 13087522846) (lf 9076545764274534137878) (lf 11074183301)) (node (lf 4228243495) (lf 109961766567966) (lf 4228243495) (lf 4228243495)) (node (lf 121509793800333) (lf 8855446057362144362542) (lf 121509793800333) (lf 121509793800333)) (node (lf 7584194665) (lf 1130533261190987832) (lf 7584194665) (lf 7584194665))) (node (node (lf 1171471) (lf 963865983540813870) (lf 1062957271447273504) (lf 1171471)) (node (lf 9002857885867424645268) (lf 8265060166213724373022) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 9076770979996205891734) (lf 963870381587415094) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 1711436585662906428) (lf 8559964864919107715080) (lf 1711436585662906428) (lf 1711436585662906428))) (node (node (lf 118208171532435) (lf 13086916686) (lf 9076843009546522525732) (lf 118208171532435)) (node (lf 2056383) (lf 13422788680) (lf 2056383) (lf 2056383)) (node (lf 140752589652184) (lf 963882478765523020) (lf 140752589652184) (lf 140752589652184)) (node (lf 3457327) (lf 1071933684510359564) (lf 3457327) (lf 3457327))) (node (node (lf 53328528793625) (lf 783709903281045528) (lf 8707908146763358076998) (lf 53328528793625)) (node (lf 97926681115943859833552900) (lf 918828887621337132) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 15503777959) (lf 140754333843470) (lf 15503777959) (lf 15503777959)) (node (lf 3162467) (lf 1071975468100337678) (lf 3162467) (lf 3162467)))) (node (node (node (lf 11208302727) (lf 1008893184392585246) (lf 8560181045397803286550) (lf 11208302727)) (node (lf 1071952929991475342) (lf 8264916051025648255006) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 5302231113) (lf 8855301945472603127860) (lf 5302231113) (lf 5302231113)) (node (lf 16577880275) (lf 118760543928347) (lf 16577880275) (lf 16577880275))) (node (node (lf 9530605704) (lf 1008905279020367907) (lf 135254426697760) (lf 9530605704)) (node (lf 105015777091751) (lf 100067101294636) (lf 105015777091751) (lf 105015777091751)) (node (lf 778323) (lf 918839882334961728) (lf 778323) (lf 778323)) (node (lf 3187075) (lf 1107960283042938888) (lf 3187075) (lf 3187075))) (node (node (lf 18143619768329) (lf 1080987063388209187) (lf 9076861025044543668262) (lf 18143619768329)) (node (lf 1548469) (lf 131955757547606) (lf 1548469) (lf 1548469)) (node (lf 1990891) (lf 123153624596564) (lf 1990891) (lf 1990891)) (node (lf 3375425) (lf 1098997065730392076) (lf 3375425) (lf 3375425))) (node (node (lf 99517413499013) (lf 7084369463003828371480) (lf 1108016364713328750) (lf 99517413499013)) (node (lf 963880284776317062) (lf 963864886579478572) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 15906726091) (lf 138003206029334) (lf 15906726091) (lf 15906726091)) (node (lf 3342703) (lf 882786895388737556) (lf 3342703) (lf 3342703))))) (node (node (node (node (lf 1597573) (lf 3473791) (lf 8560181044298291658772) (lf 1597573)) (node (lf 1400875) (lf 8265042148516679974936) (lf 1400875) (lf 1400875)) (node (lf 119310502125705) (lf 7527136368864564609070) (lf 119310502125705) (lf 119310502125705)) (node (lf 1080994218402152620) (lf 138005219033120) (lf 1080994218402152620) (lf 1080994218402152620))) (node (node (lf 13490135177) (lf 15033720928) (lf 828752495148040224) (lf 13490135177)) (node (lf 8929043885775664726162) (lf 8855247890182446678046) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 16309182611) (lf 1080962874132299828) (lf 16309182611) (lf 16309182611)) (node (lf 7986896951) (lf 1130534364192292972) (lf 7986896951) (lf 7986896951))) (node (node (lf 10268876947) (lf 105558753960000) (lf 7305739405685070168100) (lf 10268876947)) (node (lf 3825655833) (lf 112162266251316) (lf 3825655833) (lf 3825655833)) (node (lf 8389369941) (lf 1080969472007602240) (lf 8389369941) (lf 8389369941)) (node (lf 3326223) (lf 9076680864566774104072) (lf 3326223) (lf 3326223))) (node (node (lf 119309428007049) (lf 95667712540696) (lf 8781695115361749106744) (lf 119309428007049)) (node (lf 1581121) (lf 810742496564248620) (lf 1581121) (lf 1581121)) (node (lf 15638241445) (lf 1130534357481406472) (lf 15638241445) (lf 15638241445)) (node (lf 3457357) (lf 1071934784021987342) (lf 3457357) (lf 3457357)))) (node (node (node (lf 2483134469) (lf 918817891968114712) (lf 140747554947094) (lf 2483134469)) (node (lf 130303739125925) (lf 83571205898264) (lf 130303739125925) (lf 130303739125925)) (node (lf 1053954476615417994) (lf 918829989817319470) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 1080995317913796782) (lf 1130512369261789222) (lf 1080995317913796782) (lf 1080995317913796782))) (node (node (lf 13758472331) (lf 94563637682220) (lf 882806686598234144) (lf 13758472331)) (node (lf 134702859493557) (lf 8265006123018195828766) (lf 134702859493557) (lf 134702859493557)) (node (lf 12618104422856248672278) (lf 900819986267308086) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 7986913385) (lf 972858892499451912) (lf 7986913385) (lf 7986913385))) (node (node (lf 84022336846697872777953286) (lf 109964250021960) (lf 9002902910864219226148) (lf 84022336846697872777953286)) (node (lf 499763) (lf 12885540928) (lf 499763) (lf 499763)) (node (lf 15101321431) (lf 8855446071655795523656) (lf 15101321431) (lf 15101321431)) (node (lf 3178789) (lf 9003074032256896827400) (lf 3178789) (lf 3178789))) (node (node (lf 18144022421519) (lf 7527046284777389129752) (lf 9003056050843736145988) (lf 18144022421519)) (node (lf 1614019) (lf 864785692092792876) (lf 1614019) (lf 1614019)) (node (lf 7986798663) (lf 1130537656284774412) (lf 7986798663) (lf 7986798663)) (node (lf 3359067) (lf 972878684111699982) (lf 3359067) (lf 3359067)))) (node (node (node (lf 1006706695) (lf 878300893987373086) (lf 972878684648570902) (lf 1006706695)) (node (lf 61026049810471) (lf 117658348077086) (lf 61026049810471) (lf 61026049810471)) (node (lf 1062962225558880396) (lf 819754093462863924) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 132507192107241) (lf 140754334187576) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 9961593105864873598982) (lf 864790088998453300) (lf 140750642249760) (lf 9961593105864873598982)) (node (lf 65424767508519) (lf 963857187447881758) (lf 65424767508519) (lf 65424767508519)) (node (lf 123709622509721) (lf 1008906378532257846) (lf 123709622509721) (lf 123709622509721)) (node (lf 210014640652350) (lf 9076473698983914684424) (lf 210014640652350) (lf 210014640652350))) (node (node (lf 118209782210711) (lf 131954482479182) (lf 9076897052742051069988) (lf 118209782210711)) (node (lf 1126004373065187498) (lf 123158993305676) (lf 1126004373065187498) (lf 1126004373065187498)) (node (lf 827427) (lf 117653516222542) (lf 827427) (lf 827427)) (node (lf 3195187) (lf 1153012773467504652) (lf 3195187) (lf 3195187))) (node (node (lf 303139) (lf 8855220865286147522584) (lf 9076861042636729712710) (lf 303139)) (node (lf 8412634141899923931268) (lf 918828890305691692) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 13282160193960349040712) (lf 1130511268542185492) (lf 13282160193960349040712) (lf 13282160193960349040712)) (node (lf 3178857) (lf 9076861011850404134926) (lf 3178857) (lf 3178857)))) (node (node (node (lf 13355835527) (lf 11544059948) (lf 1071975468637208598) (lf 13355835527)) (node (lf 7583686701) (lf 6715398556030482104350) (lf 7583686701) (lf 7583686701)) (node (lf 7583948873) (lf 900818887158333492) (lf 7583948873) (lf 7583948873)) (node (lf 2007157) (lf 1130534361642156102) (lf 2007157) (lf 2007157))) (node (node (lf 1204243) (lf 98964368547892) (lf 1099005860212703264) (lf 1204243)) (node (lf 135802102669479) (lf 11543363628) (lf 135802102669479) (lf 135802102669479)) (node (lf 1827037) (lf 8855355995265201438784) (lf 1827037) (lf 1827037)) (node (lf 3449251) (lf 8707601867903835865096) (lf 3449251) (lf 3449251))) (node (node (lf 31338296188949) (lf 131954482577520) (lf 8560172056890246201400) (lf 31338296188949)) (node (lf 4362592303) (lf 16107143280) (lf 4362592303) (lf 4362592303)) (node (lf 1990819) (lf 138005084799003) (lf 1990819) (lf 1990819)) (node (lf 3522881) (lf 9003074034455920082956) (lf 3522881) (lf 3522881))) (node (node (lf 1026915284114751620) (lf 819738700702728216) (lf 8781713156148537688168) (lf 1026915284114751620)) (node (lf 1646665) (lf 7084360467899201519662) (lf 1646665) (lf 1646665)) (node (lf 1941613) (lf 1130537656955863062) (lf 1941613) (lf 1941613)) (node (lf 3408249) (lf 1062930883167911956) (lf 3408249) (lf 3408249)))))) (node (node (node (node (node (lf 548869) (lf 3375485) (lf 7305649324896429572116) (lf 548869)) (node (lf 10847144907794593103878) (lf 7379562404179991855128) (lf 1153055660595642472) (lf 10847144907794593103878)) (node (lf 4899528713) (lf 7896017207143898185774) (lf 4899528713) (lf 4899528713)) (node (lf 68727060930605) (lf 107756703186971) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 1122313) (lf 12886237248) (lf 1153049058022850582) (lf 1122313)) (node (lf 167133284139054) (lf 783713202218582046) (lf 167133284139054) (lf 167133284139054)) (node (lf 7584096329) (lf 918833285667848244) (lf 7584096329) (lf 7584096329)) (node (lf 7852433461) (lf 138004548747372) (lf 7852433461) (lf 7852433461))) (node (node (lf 14161191059) (lf 107214598209590) (lf 1108015258624950304) (lf 14161191059)) (node (lf 9076653869361651925158) (lf 100067235512366) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1827019) (lf 1080969471202017344) (lf 1827019) (lf 1827019)) (node (lf 3211529) (lf 972878683709046792) (lf 3211529) (lf 3211529))) (node (node (lf 10330428900450345598984) (lf 6715326495137909162008) (lf 972886383511781432) (lf 10330428900450345598984)) (node (lf 516151) (lf 7527055302971760164908) (lf 516151) (lf 516151)) (node (lf 7047258181) (lf 1130493675550572552) (lf 7047258181) (lf 7047258181)) (node (lf 3260741) (lf 6051198666989325418510) (lf 3260741) (lf 3260741)))) (node (node (node (lf 1204363) (lf 878288798956634136) (lf 1153049057888632852) (lf 1204363)) (node (lf 11745452171) (lf 7896125281440327368728) (lf 11745452171) (lf 11745452171)) (node (lf 128107668906121) (lf 8855301942174068244526) (lf 128107668906121) (lf 128107668906121)) (node (lf 1957999) (lf 1130511269615927332) (lf 1957999) (lf 1957999))) (node (node (lf 9597722763) (lf 810742495423397932) (lf 1062939679260966944) (lf 9597722763)) (node (lf 64325255864341) (lf 819741998834958366) (lf 64325255864341) (lf 64325255864341)) (node (lf 12544308438262509879364) (lf 8855446060660679245876) (lf 12544308438262509879364) (lf 12544308438262509879364)) (node (lf 7986667575) (lf 1130537662861443182) (lf 7986667575) (lf 7986667575))) (node (node (lf 12147925125) (lf 105561438314560) (lf 7305793448880598712356) (lf 12147925125)) (node (lf 106115288719541) (lf 12080611380) (lf 106115288719541) (lf 106115288719541)) (node (lf 1826911) (lf 918844283468480584) (lf 1826911) (lf 1826911)) (node (lf 3375385) (lf 9002902895471056437256) (lf 3375385) (lf 3375385))) (node (node (lf 972878684850651272) (lf 112160387203096) (lf 972886384317087812) (lf 972878684850651272)) (node (lf 141300197728441) (lf 7084369473998944649260) (lf 141300197728441) (lf 141300197728441)) (node (lf 16443547813) (lf 1130484879725854732) (lf 16443547813) (lf 16443547813)) (node (lf 3244369) (lf 7231862345302922264590) (lf 3244369) (lf 3244369)))) (node (node (node (lf 9463472261) (lf 107212584943640) (lf 972867689532129302) (lf 9463472261)) (node (lf 1062952877763674276) (lf 1008889887736987672) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 7315497029) (lf 95665833754670) (lf 7315497029) (lf 7315497029)) (node (lf 1974385) (lf 1130537658029604902) (lf 1974385) (lf 1974385))) (node (node (lf 13758472325) (lf 94568939749420) (lf 1071957873766367264) (lf 13758472325)) (node (lf 134702859460773) (lf 900806792530427934) (lf 134702859460773) (lf 134702859460773)) (node (lf 135804250415303) (lf 900819989354315830) (lf 135804250415303) (lf 135804250415303)) (node (lf 206716105818168) (lf 1153002877594271752) (lf 206716105818168) (lf 206716105818168))) (node (node (lf 87421443301511) (lf 963882476215304259) (lf 1071975469576732708) (lf 87421443301511)) (node (lf 11584834534455200006170) (lf 12885917760) (lf 11584834534455200006170) (lf 11584834534455200006170)) (node (lf 141302345490649) (lf 112158508171340) (lf 141302345490649) (lf 141302345490649)) (node (lf 3162407) (lf 1153003977374351372) (lf 3162407) (lf 3162407))) (node (node (lf 105014031999119) (lf 8855211858086892765208) (lf 1153051260133146692) (lf 105014031999119)) (node (lf 46734412161093) (lf 900814488709169196) (lf 46734412161093) (lf 46734412161093)) (node (lf 15638257863) (lf 1130494775464869902) (lf 15638257863) (lf 15638257863)) (node (lf 3318163) (lf 972885281181564942) (lf 3318163) (lf 3318163)))) (node (node (node (lf 2617368583) (lf 918841536971112478) (lf 1153022669743390742) (lf 2617368583)) (node (lf 131403384971407) (lf 6715389548831227346974) (lf 131403384971407) (lf 131403384971407)) (node (lf 6375989319) (lf 819754096549871668) (lf 6375989319) (lf 6375989319)) (node (lf 140753663541484) (lf 1130531062973005892) (lf 140753663541484) (lf 140753663541484))) (node (node (lf 11745353871) (lf 918841538447507508) (lf 1098987168514752544) (lf 11745353871)) (node (lf 93694038668630720082395158) (lf 86869740781598) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 123159866687640) (lf 7527172407557188288576) (lf 123159866687640) (lf 123159866687640)) (node (lf 17248944352) (lf 882780298318970888) (lf 17248944352) (lf 17248944352))) (node (node (lf 7896026202252887867526) (lf 123151745450051) (lf 9076689888258703278118) (lf 7896026202252887867526)) (node (lf 4094074925) (lf 15033172046) (lf 4094074925) (lf 4094074925)) (node (lf 1990885) (lf 117656066375758) (lf 1990885) (lf 1990885)) (node (lf 3424567) (lf 7305793435686459179020) (lf 3424567) (lf 3424567))) (node (node (lf 1368227) (lf 7527082313574408159256) (lf 1071984269159415912) (lf 1368227)) (node (lf 98531217821735768226848834) (lf 94566322126892) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 1080992019110461640) (lf 1130534358286712852) (lf 1080992019110461640) (lf 1080992019110461640)) (node (lf 3244397) (lf 7305586274501646270484) (lf 3244397) (lf 3244397))))) (node (node (node (node (lf 286731) (lf 3473789) (lf 8707691946493453205524) (lf 286731)) (node (lf 127005875364007) (lf 7896071238244798824472) (lf 9076897092324469669996) (lf 127005875364007)) (node (lf 57729259970569) (lf 7379517380278345973806) (lf 57729259970569) (lf 57729259970569)) (node (lf 110016382146554406048989228) (lf 14495776795) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 9740205143286557491204) (lf 13691543628) (lf 1153051257046138902) (lf 9740205143286557491204)) (node (lf 92487031301390908245950482) (lf 783713204902936606) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 1513271053890732104) (lf 918833288352202804) (lf 1513271053890732104) (lf 1513271053890732104)) (node (lf 16443654324) (lf 17181925592) (lf 16443654324) (lf 16443654324))) (node (node (lf 1220629) (lf 100066497888310) (lf 1108019656671526944) (lf 1220629)) (node (lf 9076653868811560468630) (lf 117659421818926) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 2056395) (lf 1080969471202066496) (lf 2056395) (lf 2056395)) (node (lf 3326217) (lf 9002839845076273135624) (lf 3326217) (lf 3326217))) (node (node (lf 119307280507029) (lf 711652309242986520) (lf 9002902921859335503928) (lf 119307280507029)) (node (lf 12953575607) (lf 8855220876281263800364) (lf 12953575607) (lf 12953575607)) (node (lf 7315693605) (lf 1130511267736879112) (lf 7315693605) (lf 7315693605)) (node (lf 3211591) (lf 738668406630514702) (lf 3211591) (lf 3211591)))) (node (node (node (lf 7158066364012550996100) (lf 878296495538143256) (lf 882787994900365334) (lf 7158066364012550996100)) (node (lf 24741897609229) (lf 83568521494552) (lf 24741897609229) (lf 24741897609229)) (node (lf 1044953874296258696) (lf 900815588623450158) (lf 1044953874296258696) (lf 1044953874296258696)) (node (lf 7449960527) (lf 1130533259848810532) (lf 7449960527) (lf 7449960527))) (node (node (lf 13624270987) (lf 900814494413422636) (lf 882796790993436704) (lf 13624270987)) (node (lf 93091568007182266614972436) (lf 8855256897381701435422) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (node (lf 102762974726246480931749908) (lf 7527136373262611120182) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 135805189939383) (lf 140754334679156) (lf 135805189939383) (lf 135805189939383))) (node (node (lf 17044108140551) (lf 109956397858883) (lf 9002893903664964468772) (lf 17044108140551)) (node (lf 864792845495992472) (lf 12214501430) (lf 864792845495992472) (lf 864792845495992472)) (node (lf 6510338079) (lf 109959484915784) (lf 6510338079) (lf 6510338079)) (node (lf 3359007) (lf 1062968268442927112) (lf 3359007) (lf 3359007))) (node (node (lf 14832279693) (lf 123155503644696) (lf 9076689904751377694788) (lf 14832279693)) (node (lf 140750441922748) (lf 819749695819005996) (lf 140750441922748) (lf 140750441922748)) (node (lf 7449944167) (lf 1130504670935449612) (lf 7449944167) (lf 7449944167)) (node (lf 3424597) (lf 8781388847497343172622) (lf 3424597) (lf 3424597)))) (node (node (node (lf 10000375941) (lf 83571205759000) (lf 1153011674626949142) (lf 10000375941)) (node (lf 1062952877763625100) (lf 98966650126366) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 100344827939107644646129676) (lf 95665833803822) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 7584211049) (lf 1130512370469748792) (lf 7584211049) (lf 7584211049))) (node (node (lf 11610988677) (lf 900827139535339566) (lf 891820483057057824) (lf 11610988677)) (node (lf 9002857885867424759956) (lf 918821190637289502) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 9076798002144061571270) (lf 8265060179407863906358) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 2056427) (lf 7231799291609604079624) (lf 2056427) (lf 2056427))) (node (node (lf 118207768879239) (lf 112158508154947) (lf 8707908128071660404772) (lf 118207768879239)) (node (lf 2056381) (lf 117661166649416) (lf 2056381) (lf 2056381)) (node (lf 1153045214564942040) (lf 112158508220492) (lf 1153045214564942040) (lf 1153045214564942040)) (node (lf 3309863) (lf 891789696731185164) (lf 3309863) (lf 3309863))) (node (node (lf 122058542669966) (lf 7084333434206809341976) (lf 1062968272603676742) (lf 122058542669966)) (node (lf 97926681115943860034904130) (lf 8855337969871575646252) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 16040911015) (lf 1130531059349127182) (lf 16040911015) (lf 16040911015)) (node (lf 3490145) (lf 8707754993589701623822) (lf 3490145) (lf 3490145)))) (node (node (node (lf 4765048839) (lf 107212987596830) (lf 9076680872263355498518) (lf 4765048839)) (node (lf 131404458745999) (lf 774706002561171486) (lf 131404458745999) (lf 131404458745999)) (node (lf 61028197556239) (lf 864790090139303988) (lf 61028197556239) (lf 61028197556239)) (node (lf 16577896691) (lf 1130538759554515012) (lf 16577896691) (lf 16577896691))) (node (node (lf 9597722761) (lf 107214463991860) (lf 129756868476960) (lf 9597722761)) (node (lf 93696104730989123407757334) (lf 1080950780309930014) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 778333) (lf 8265042170506912530496) (lf 778333) (lf 778333)) (node (lf 141303352131776) (lf 1062924286098145288) (lf 141303352131776) (lf 141303352131776))) (node (node (lf 18143619768341) (lf 1008923970718318659) (lf 1108004266729979942) (lf 18143619768341)) (node (lf 12953559213) (lf 16107044948) (lf 12953559213) (lf 12953559213)) (node (lf 1990887) (lf 1080981565829988436) (lf 1990887) (lf 1990887)) (node (lf 3506491) (lf 8707754992490189996044) (lf 3506491) (lf 3506491))) (node (node (lf 10773348927599370608674) (lf 8264952076524132401176) (lf 1099008065946943596) (lf 10773348927599370608674)) (node (lf 98531217821735768159698950) (lf 94566322176044) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 1925227) (lf 1130493676490096662) (lf 1925227) (lf 1925227)) (node (lf 3244399) (lf 9002686729286012026900) (lf 3244399) (lf 3244399))))) (node (node (node (node (lf 1138821) (lf 3383707) (lf 8707745989688981749780) (lf 1138821)) (node (lf 1035923583015338118) (lf 7527172385566955733016) (lf 1153056760509939822) (lf 1035923583015338118)) (node (lf 128106595147973) (lf 8264961095818015064110) (lf 128106595147973) (lf 128106595147973)) (node (lf 132507057823917) (lf 138004682096672) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 13490004103) (lf 1597524) (lf 9076897045045469675542) (lf 13490004103)) (node (lf 12282388627) (lf 810734799580200990) (lf 12282388627) (lf 12282388627)) (node (lf 102158438002440724053245970) (lf 98964368638004) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 2023543) (lf 1130538761970434152) (lf 2023543) (lf 2023543))) (node (node (lf 46732801122309) (lf 918839882200670272) (lf 972868789983297572) (lf 46732801122309)) (node (lf 3825655861) (lf 100067638165556) (lf 3825655861) (lf 3825655861)) (node (lf 6510321741) (lf 963875881695756352) (lf 6510321741) (lf 6510321741)) (node (lf 3162383) (lf 8560172030501967134728) (lf 3162383) (lf 3162383))) (node (node (lf 101715094446217) (lf 8855148807692109463576) (lf 1071975470918910008) (lf 101715094446217)) (node (lf 12819292319) (lf 7379508371979579588652) (lf 12819292319) (lf 12819292319)) (node (lf 15906709733) (lf 138003205914632) (lf 15906709733) (lf 15906709733)) (node (lf 3375433) (lf 118756785520654) (lf 3375433) (lf 3375433)))) (node (node (node (lf 2483101701) (lf 878301993096364056) (lf 1062931982679539734) (lf 2483101701)) (node (lf 7315234829) (lf 963853888913047576) (lf 7315234829) (lf 7315234829)) (node (lf 5167996939) (lf 918829986730311726) (lf 5167996939) (lf 5167996939)) (node (lf 132507192090799) (lf 140754334023716) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 9887797121270128132100) (lf 918841537910636588) (lf 1062940778772611104) (lf 9887797121270128132100)) (node (lf 99517816152213) (lf 864777995108745246) (lf 99517816152213) (lf 99517816152213)) (node (lf 65426780905495) (lf 8265006136212335362102) (lf 65426780905495) (lf 65426780905495)) (node (lf 1112522164304265398) (lf 6789068426640514777096) (lf 1112522164304265398) (lf 1112522164304265398))) (node (node (lf 47832446984211) (lf 963880284506996808) (lf 8560181053094384680996) (lf 47832446984211)) (node (lf 105565532897432) (lf 12214829110) (lf 105565532897432) (lf 105565532897432)) (node (lf 778319) (lf 109959484964936) (lf 778319) (lf 778319)) (node (lf 3522847) (lf 9003056017858387312648) (lf 3522847) (lf 3522847))) (node (node (lf 14765490316) (lf 6641602569237720039448) (lf 1098997069488488516) (lf 14765490316)) (node (lf 581699) (lf 7379562415175108132908) (lf 581699) (lf 581699)) (node (lf 7986864231) (lf 1130531059214909452) (lf 7986864231) (lf 7986864231)) (node (lf 3408215) (lf 972868788506902542) (lf 3408215) (lf 3408215)))) (node (node (node (lf 13221666949) (lf 774706001822973982) (lf 1153012774138593302) (lf 13221666949)) (node (lf 3154436111) (lf 112160789856286) (lf 3154436111) (lf 3154436111)) (node (lf 130305886822541) (lf 1080959576402952238) (lf 130305886822541) (lf 130305886822541)) (node (lf 7584194665) (lf 1130534360702631992) (lf 7584194665) (lf 7584194665))) (node (node (lf 43433863667727) (lf 1008901980485607470) (lf 1071964470836232224) (lf 43433863667727)) (node (lf 1499191) (lf 8855355976573503766558) (lf 1499191) (lf 1499191)) (node (lf 9076798002144061472918) (lf 1008906378532208694) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 1711436585126035516) (lf 8707538817509052563464) (lf 1711436585126035516) (lf 1711436585126035516))) (node (node (lf 118209782145171) (lf 117653516173379) (lf 1153049058962374692) (lf 118209782145171)) (node (lf 1466539) (lf 13690847308) (lf 1466539) (lf 1466539)) (node (lf 843877) (lf 8855446073854818779212) (lf 843877) (lf 843877)) (node (lf 3178801) (lf 1107962482066194444) (lf 3178801) (lf 3178801))) (node (node (lf 53330676293663) (lf 783709903683698712) (lf 9003056051943247773766) (lf 53330676293663)) (node (lf 125907840344261) (lf 7896125292435443646508) (lf 125907840344261) (lf 125907840344261)) (node (lf 9076870068535266164902) (lf 1130493676355878932) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3195235) (lf 1098997065864609806) (lf 3195235) (lf 3195235)))) (node (node (node (lf 13355786375) (lf 89620801880094) (lf 8707754997987748134934) (lf 13355786375)) (node (lf 1071961176664260750) (lf 8855211861385427648542) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 6510207053) (lf 864790092823658548) (lf 6510207053) (lf 6510207053)) (node (lf 16577880243) (lf 138003206422598) (lf 16577880243) (lf 16577880243))) (node (node (lf 1163404) (lf 1008905279020490804) (lf 17181638688) (lf 1163404)) (node (lf 105015777091735) (lf 105564659515436) (lf 105015777091735) (lf 105015777091735)) (node (lf 778267) (lf 918839882737614912) (lf 778267) (lf 778267)) (node (lf 3293443) (lf 140746615422984) (lf 3293443) (lf 3293443))) (node (node (lf 31338296188951) (lf 123153624596547) (lf 9076897053841562697766) (lf 31338296188951)) (node (lf 1548461) (lf 14362312790) (lf 1548461) (lf 1548461)) (node (lf 1925315) (lf 131949717749844) (lf 1925315) (lf 1925315)) (node (lf 3408193) (lf 1108004264985149452) (lf 3408193) (lf 3408193))) (node (node (lf 125906229502117) (lf 7379517368183718068248) (lf 1108019663248212084) (lf 125906229502117)) (node (lf 1035937878814244998) (lf 8855446056262632734764) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 15906726059) (lf 1130531059885998102) (lf 15906726059) (lf 15906726059)) (node (lf 3482023) (lf 891794094777696276) (lf 3482023) (lf 3482023))))) (node (node (node (node (lf 1138823) (lf 3506559) (lf 1153030366190682132) (lf 1138823)) (node (lf 3154485291) (lf 8855337958876459368472) (lf 3154485291) (lf 3154485291)) (node (lf 128106595147913) (lf 864786791201767470) (lf 128106595147913) (lf 128106595147913)) (node (lf 8855504637150434525356) (lf 17180131355) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 900803497552822404) (lf 15033983072) (lf 882795691481792544) (lf 900803497552822404)) (node (lf 1482805) (lf 810734802667208734) (lf 1482805) (lf 1482805)) (node (lf 1089988771729391762) (lf 98964368687156) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 974951) (lf 1130537662727225452) (lf 974951) (lf 974951))) (node (node (lf 99516071190675) (lf 107215269298240) (lf 972878685588095012) (lf 99516071190675)) (node (lf 35737953542169) (lf 12080234548) (lf 35737953542169) (lf 35737953542169)) (node (lf 8389369933) (lf 918844280381472840) (lf 8389369933) (lf 8389369933)) (node (lf 3195157) (lf 1153029265873731592) (lf 3195157) (lf 3195157))) (node (node (lf 828746454143238280) (lf 98966247473176) (lf 9003056044246666379320) (lf 828746454143238280)) (node (lf 4362592313) (lf 7896017206044386557996) (lf 4362592313) (lf 4362592313)) (node (lf 16443613413) (lf 1098953083653939208) (lf 16443613413) (lf 16443613413)) (node (lf 3359055) (lf 1107963581577822222) (lf 3359055) (lf 3359055)))) (node (node (node (lf 4630618117) (lf 918841536568459288) (lf 6125057705276382412822) (lf 4630618117)) (node (lf 130303739125901) (lf 8265105198911463276568) (lf 130303739125901) (lf 130303739125901)) (node (lf 1679437) (lf 95663149400110) (lf 1679437) (lf 1679437)) (node (lf 1080995317913796782) (lf 138003206160422) (lf 1080995317913796782) (lf 1080995317913796782))) (node (node (lf 11610988683) (lf 107213927120940) (lf 891813885987192864) (lf 11610988683)) (node (lf 101716973625493) (lf 8855301933377975222302) (lf 101716973625493) (lf 101716973625493)) (node (lf 119311441748167) (lf 900819986669961270) (lf 119311441748167) (lf 119311441748167)) (node (lf 7986913337) (lf 8559955857719852957704) (lf 7986913337) (lf 7986913337))) (node (node (lf 84023517546404981246148614) (lf 112155421147171) (lf 9076689887159191650340) (lf 84023517546404981246148614)) (node (lf 499739) (lf 12885590080) (lf 499739) (lf 499739)) (node (lf 15101321375) (lf 1008916276016054344) (lf 15101321375) (lf 15101321375)) (node (lf 3195173) (lf 9076861008551869251592) (lf 3195173) (lf 3195173))) (node (node (lf 86441664234464075638292494) (lf 774702704026288152) (lf 9076843027138708570180) (lf 86441664234464075638292494)) (node (lf 1630403) (lf 7896071249239915102252) (lf 1630403) (lf 1630403)) (node (lf 7986798631) (lf 1130538755796418572) (lf 7986798631) (lf 7986798631)) (node (lf 3391835) (lf 8781478919489890746382) (lf 3391835) (lf 3391835)))) (node (node (node (lf 1543577607) (lf 864777994370547742) (lf 8707691947592964833302) (lf 1543577607)) (node (lf 61026049777679) (lf 123155906297886) (lf 61026049777679) (lf 61026049777679)) (node (lf 1062970472097464460) (lf 819754093865517108) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 141303419363565) (lf 891820483057057819) (lf 141303419363565) (lf 141303419363565))) (node (node (lf 10671480971) (lf 878307492533633076) (lf 118760543928352) (lf 10671480971)) (node (lf 65424767508503) (lf 1008893184392675358) (lf 65424767508503) (lf 65424767508503)) (node (lf 119311441666201) (lf 100063880314934) (lf 119311441666201) (lf 119311441666201)) (node (lf 210014640521278) (lf 1153003977105915912) (lf 210014640521278) (lf 210014640521278))) (node (node (lf 118209782145159) (lf 8322138179) (lf 7305739406784581795878) (lf 118209782145159)) (node (lf 1548349) (lf 131955086458956) (lf 1548349) (lf 1548349)) (node (lf 876611) (lf 123151745450062) (lf 876611) (lf 876611)) (node (lf 3375413) (lf 7231952416195958210572) (lf 3375413) (lf 3375413))) (node (node (lf 319523) (lf 783709906368053272) (lf 9076897071433748742214) (lf 319523)) (node (lf 1026930679425286276) (lf 94563637772332) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 132506789404873) (lf 1130512368053829652) (lf 132506789404873) (lf 132506789404873)) (node (lf 3211625) (lf 1153051256509267982) (lf 3211625) (lf 3211625)))) (node (node (node (lf 11208417415) (lf 13087637548) (lf 1098997066401480726) (lf 11208417415)) (node (lf 7583834159) (lf 7084333437505344225310) (lf 7583834159) (lf 7583834159)) (node (lf 7584096335) (lf 8265042163909842763828) (lf 7584096335) (lf 7584096335)) (node (lf 8389566579) (lf 1130537660177088582) (lf 8389566579) (lf 8389566579))) (node (node (lf 1543675923) (lf 107214464319540) (lf 1108013059601661984) (lf 1543675923)) (node (lf 135802102669463) (lf 117659287601196) (lf 135802102669463) (lf 135802102669463)) (node (lf 1810643) (lf 918839885421969472) (lf 1810643) (lf 1810643)) (node (lf 3482023) (lf 7305658325498614562824) (lf 3482023) (lf 3482023))) (node (node (lf 31337759285257) (lf 86871619387416) (lf 8707746009480191049784) (lf 31337759285257)) (node (lf 4362592287) (lf 6641611587432091074604) (lf 4362592287) (lf 4362592287)) (node (lf 8929278100447367282850) (lf 1130480481410842632) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3547567) (lf 9076861010750892507148) (lf 3547567) (lf 3547567))) (node (node (lf 1026919682161262724) (lf 7896026202248525037592) (lf 9003074085033454960744) (lf 1026919682161262724)) (node (lf 4899528773) (lf 7379508373079091216430) (lf 4899528773) (lf 4899528773)) (node (lf 68727060930667) (lf 140754333909014) (lf 68727060930667) (lf 68727060930667)) (node (lf 3424633) (lf 1071938082556870676) (lf 3424633) (lf 3424633)))))) (node (node (node (node (node (lf 90119) (lf 3391869) (lf 8560027921910960783380) (lf 90119)) (node (lf 10847144912192639614982) (lf 7527136356769936703512) (lf 1153056760107286632) (lf 10847144912192639614982)) (node (lf 57729259986953) (lf 8855247898978539700270) (lf 57729259986953) (lf 57729259986953)) (node (lf 62129722466349) (lf 138001863180320) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 1188963496369373188) (lf 13423108168) (lf 8781713111068560949270) (lf 1188963496369373188)) (node (lf 167133284139052) (lf 7895990176750040891422) (lf 167133284139052) (lf 167133284139052)) (node (lf 12396716473472877428808) (lf 7896125296833490157620) (lf 12396716473472877428808) (lf 12396716473472877428808)) (node (lf 68727329169461) (lf 138004682965102) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 12013723795) (lf 963870381587324982) (lf 140753326932000) (lf 12013723795)) (node (lf 9076653869361651925142) (lf 109962840309806) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 2056415) (lf 105561438404672) (lf 2056415) (lf 2056415)) (node (lf 3227913) (lf 8560117987306438590472) (lf 3227913) (lf 3227913))) (node (node (lf 10330428900450345582600) (lf 7084261376612771282968) (lf 8560181064089500958776) (lf 10330428900450345582600)) (node (lf 4228243487) (lf 783720898397323308) (lf 4228243487) (lf 4228243487)) (node (lf 7047258149) (lf 1130494775062216712) (lf 7047258149) (lf 7047258149)) (node (lf 3293509) (lf 1153002877996924942) (lf 3293509) (lf 3293509)))) (node (node (node (lf 1597579) (lf 10939990040) (lf 9003074038853966594068) (lf 1597579)) (node (lf 15772016811) (lf 8265060162915189489688) (lf 15772016811) (lf 15772016811)) (node (lf 1044953874296258756) (lf 864786794288775214) (lf 1044953874296258756) (lf 1044953874296258756)) (node (lf 7584211047) (lf 1130512369127571492) (lf 7584211047) (lf 7584211047))) (node (node (lf 11476770955) (lf 878300894926897196) (lf 1071946878649925664) (lf 11476770955)) (node (lf 64324987297813) (lf 819741999237611550) (lf 64324987297813) (lf 64324987297813)) (node (lf 12544200348022960848916) (lf 1008905280899776564) (lf 12544200348022960848916) (lf 12544200348022960848916)) (node (lf 7986896951) (lf 1130538762373087342) (lf 7986896951) (lf 7986896951))) (node (node (lf 810731505810817156) (lf 107215269625920) (lf 972885282657959972) (lf 810731505810817156)) (node (lf 101717107974297) (lf 105565330604086) (lf 101717107974297) (lf 101717107974297)) (node (lf 6510338135) (lf 109956800561224) (lf 6510338135) (lf 6510338135)) (node (lf 3408153) (lf 9076689871766028861448) (lf 3408153) (lf 3408153))) (node (node (lf 253979) (lf 10201186328) (lf 8560181070686570725444) (lf 253979)) (node (lf 106115624304824) (lf 7379517379178834346028) (lf 106115624304824) (lf 106115624304824)) (node (lf 15369543845) (lf 137998104789004) (lf 15369543845) (lf 15369543845)) (node (lf 3293523) (lf 7305649321597894688782) (lf 3293523) (lf 3293523)))) (node (node (node (lf 10000343173) (lf 963853888912908312) (lf 8560027923010472411158) (lf 10000343173)) (node (lf 1062944631225090188) (lf 1080947481775046680) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 5167947789) (lf 963865983540953134) (lf 5167947789) (lf 5167947789)) (node (lf 62129856946281) (lf 1130538757541249062) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 1417357) (lf 94566322036780) (lf 1098979471933243424) (lf 1417357)) (node (lf 134702322458773) (lf 8265042151815214858270) (lf 134702322458773) (lf 134702322458773)) (node (lf 119311441649815) (lf 918834384776822838) (lf 119311441649815) (lf 119311441649815)) (node (lf 206716105719864) (lf 675614713043927048) (lf 206716105719864) (lf 206716105719864))) (node (node (lf 100615985504407) (lf 963882483530252364) (lf 1098997067341004836) (lf 100615985504407)) (node (lf 1564861) (lf 112163608428616) (lf 1564861) (lf 1564861)) (node (lf 141302345474265) (lf 963882476215369804) (lf 141302345474265) (lf 141302345474265)) (node (lf 3211559) (lf 738667307118886924) (lf 3211559) (lf 3211559))) (node (node (lf 104464276177038) (lf 774702707113295896) (lf 9076870048736472842308) (lf 104464276177038)) (node (lf 46734143692805) (lf 900814489111822380) (lf 46734143692805) (lf 46734143692805)) (node (lf 15638257831) (lf 1130511268139532302) (lf 15638257831) (lf 15638257831)) (node (lf 3375457) (lf 8560172033800502018062) (lf 3375457) (lf 3375457)))) (node (node (node (lf 4764852231) (lf 86866653634590) (lf 7305793441184017317910) (lf 4764852231)) (node (lf 105015105872015) (lf 7084324430306089467934) (lf 105015105872015) (lf 105015105872015)) (node (lf 7449731143) (lf 7379562419573154644020) (lf 7449731143) (lf 7449731143)) (node (lf 140753663541480) (lf 1130533261996294212) (lf 140753663541480) (lf 140753663541480))) (node (node (lf 96217938911371) (lf 98961281540148) (lf 1107994367903711264) (lf 96217938911371)) (node (lf 93696104730989123407855654) (lf 8265105202209998159902) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 119311374549144) (lf 900825483825446976) (lf 119311374549144) (lf 119311374549144)) (node (lf 17248944320) (lf 891787497707929608) (lf 17248944320) (lf 17248944320))) (node (node (lf 7896026205551489900678) (lf 131948912214083) (lf 1153030367398641702) (lf 7896026205551489900678)) (node (lf 8389107765) (lf 16107044942) (lf 8389107765) (lf 8389107765)) (node (lf 1876163) (lf 1080987063388209230) (lf 1876163) (lf 1876163)) (node (lf 3359035) (lf 972885281047347212) (lf 3359035) (lf 3359035))) (node (node (lf 1400995) (lf 810731501045317656) (lf 1099005866923688040) (lf 1400995)) (node (lf 98530627489893313900199942) (lf 963864884029325356) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 128108541542600) (lf 1130537656821645332) (lf 128108541542600) (lf 128108541542600)) (node (lf 3309933) (lf 972859992816402452) (lf 3309933) (lf 3309933))))) (node (node (node (node (lf 548883) (lf 3506557) (lf 9002839851673342902292) (lf 548883)) (node (lf 127005875298439) (lf 8265006119719660945432) (lf 1153055660864077932) (lf 127005875298439)) (node (lf 7047028745) (lf 7527091332868290822190) (lf 7047028745) (lf 7047028745)) (node (lf 132507057873101) (lf 16846094368) (lf 132507057873101) (lf 132507057873101))) (node (node (lf 1188989885655097350) (lf 13691805772) (lf 9003083047152732979222) (lf 1188989885655097350)) (node (lf 12282405043) (lf 6715425577628246376478) (lf 12282405043) (lf 12282405043)) (node (lf 1513271053890715720) (lf 963869282075787316) (lf 1513271053890715720) (lf 1513271053890715720)) (node (lf 134706416615604) (lf 1130533264412213352) (lf 134706416615604) (lf 134706416615604))) (node (node (lf 46732801122323) (lf 100063880175670) (lf 140753863868448) (lf 46732801122323)) (node (lf 1515577) (lf 123156980039726) (lf 1515577) (lf 1515577)) (node (lf 1126021967398977738) (lf 105561438453824) (lf 1126021967398977738) (lf 1126021967398977738)) (node (lf 3490059) (lf 9076626821371245559816) (lf 3490059) (lf 3490059))) (node (node (lf 101715094462601) (lf 711652309645639704) (lf 9076689898154307928120) (lf 101715094462601)) (node (lf 12953575599) (lf 783720901484331052) (lf 12953575599) (lf 12953575599)) (node (lf 7852564549) (lf 891787497707888648) (lf 7852564549) (lf 7852564549)) (node (lf 3227975) (lf 747675606019473422) (lf 3227975) (lf 3227975)))) (node (node (node (lf 1089541) (lf 783709902542848024) (lf 891795194289324054) (lf 1089541)) (node (lf 4094009381) (lf 963853888912998424) (lf 4094009381) (lf 4094009381)) (node (lf 1044953874296242312) (lf 8265042160611307880494) (lf 1044953874296242312) (lf 1044953874296242312)) (node (lf 7449927759) (lf 1130534359360454692) (lf 7449927759) (lf 7449927759))) (node (node (lf 909820592747806859) (lf 900827139401121836) (lf 891803990382395424) (lf 909820592747806859)) (node (lf 93091568025198314593222676) (lf 819742001921966110) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 12544308438262509764628) (lf 864791189248278582) (lf 12544308438262509764628) (lf 12544308438262509764628)) (node (lf 135805928259798) (lf 140754334695542) (lf 135805928259798) (lf 135805928259798))) (node (node (lf 30238650343447) (lf 109964249645128) (lf 9076680879959936892964) (lf 30238650343447)) (node (lf 105565532897460) (lf 117659958689846) (lf 105565532897460) (lf 105565532897460)) (node (lf 6376054863) (lf 963880277192114248) (lf 6376054863) (lf 6376054863)) (node (lf 3408159) (lf 1071975467697684488) (lf 3408159) (lf 3408159))) (node (node (lf 12617678988) (lf 131951596797976) (lf 1153030369411907652) (lf 12617678988)) (node (lf 140750441922744) (lf 7896026213243641315372) (lf 140750441922744) (lf 140750441922744)) (node (lf 7986815079) (lf 1130511268005314572) (lf 7986815079) (lf 7986815079)) (node (lf 3473749) (lf 9002749776382260445198) (lf 3473749) (lf 3473749)))) (node (node (node (lf 11074117765) (lf 107212585271320) (lf 7305658333195195957270) (lf 11074117765)) (node (lf 1433647) (lf 100066161770526) (lf 1433647) (lf 1433647)) (node (lf 112713566560397) (lf 8855401021365870575662) (lf 112713566560397) (lf 112713566560397)) (node (lf 7584211049) (lf 138003206307896) (lf 7584211049) (lf 7584211049))) (node (node (lf 13758472325) (lf 918829986596020270) (lf 118760409694240) (lf 13758472325)) (node (lf 9002839869819446395028) (lf 918821191039942686) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 8191327264458147414166) (lf 8855355989767643299894) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 1711436585663037532) (lf 7305586267904576503816) (lf 1711436585663037532) (lf 1711436585663037532))) (node (node (lf 118209782161559) (lf 112163273277516) (lf 8781695104366632828964) (lf 118209782161559)) (node (lf 1564851) (lf 123158724870216) (lf 1564851) (lf 1564851)) (node (lf 140752589668572) (lf 8265105227498765598796) (lf 140752589668572) (lf 140752589668572)) (node (lf 3326247) (lf 118756651302924) (lf 3326247) (lf 3326247))) (node (node (lf 999903581552427150) (lf 7379481339386699038744) (lf 1098997069622706246) (lf 999903581552427150)) (node (lf 97926681079912863791333380) (lf 900814491796176940) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 16577781959) (lf 1130533258372415502) (lf 16577781959) (lf 16577781959)) (node (lf 3514795) (lf 1153030365788028942) (lf 3514795) (lf 3514795)))) (node (node (node (lf 9597689991) (lf 963857187447791646) (lf 1153029266813255702) (lf 9597689991)) (node (lf 855780147877691534) (lf 774706002963824670) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 61028197523471) (lf 7896071253637961613364) (lf 61028197523471) (lf 61028197523471)) (node (lf 16443662547) (lf 140750642249755) (lf 16443662547) (lf 16443662547))) (node (node (lf 9530605704) (lf 963869282075697204) (lf 130856380121120) (lf 9530605704)) (node (lf 101717107957927) (lf 95669054717996) (lf 101717107957927) (lf 101717107957927)) (node (lf 761939) (lf 8855337980866691924032) (lf 761939) (lf 761939)) (node (lf 141303352131776) (lf 1071931485487104008) (lf 141303352131776) (lf 141303352131776))) (node (node (lf 13745439023113) (lf 117656066375747) (lf 8707908129171172032550) (lf 13745439023113)) (node (lf 1581245) (lf 1015892) (lf 1581245) (lf 1581245)) (node (lf 1892547) (lf 117656066375764) (lf 1892547) (lf 1892547)) (node (lf 3522875) (lf 1153030365653811212) (lf 3522875) (lf 3522875))) (node (node (lf 10773348923200854310916) (lf 8855247886883911794712) (lf 1108015265201700972) (lf 10773348923200854310916)) (node (lf 118210990497927) (lf 8265105209906579554348) (lf 118210990497927) (lf 118210990497927)) (node (lf 7449976939) (lf 1130494776001740822) (lf 7449976939) (lf 7449976939)) (node (lf 3285391) (lf 1153003977911222292) (lf 3285391) (lf 3285391))))) (node (node (node (node (lf 1204357) (lf 3408255) (lf 9002893894868871446548) (lf 1204357)) (node (lf 1035927981061849222) (lf 900803493592891416) (lf 1153056760912593012) (lf 1035927981061849222)) (node (lf 110514274869385) (lf 819750798014988334) (lf 110514274869385) (lf 110514274869385)) (node (lf 132507057627309) (lf 138005084799008) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 10268778629) (lf 14362632278) (lf 1153055655092715542) (lf 10268778629)) (node (lf 16308953267) (lf 810734799982854174) (lf 16308953267) (lf 16308953267)) (node (lf 16309215443) (lf 963869282075836468) (lf 16309215443) (lf 16309215443)) (node (lf 974963) (lf 140754334580840) (lf 974963) (lf 974963))) (node (node (lf 10182836929063844724740) (lf 918841539252813888) (lf 8560036937906308562980) (lf 10182836929063844724740)) (node (lf 35737953558553) (lf 105565196386356) (lf 35737953558553) (lf 35737953558553)) (node (lf 8389402717) (lf 8855446067257749012544) (lf 8389402717) (lf 8389402717)) (node (lf 3244303) (lf 8707745983091911983112) (lf 3244303) (lf 3244303))) (node (node (lf 119307280490633) (lf 711652312329994264) (lf 1098997068683182136) (lf 119307280490633)) (node (lf 12819226783) (lf 7527082324569524437036) (lf 12819226783) (lf 12819226783)) (node (lf 16443580645) (lf 1130531058946473992) (lf 16443580645) (lf 16443580645)) (node (lf 3375437) (lf 1044913185855111182) (lf 3375437) (lf 3375437)))) (node (node (node (lf 4630585349) (lf 878307490654584856) (lf 1071939182068498454) (lf 4630585349)) (node (lf 90673421238057828838834188) (lf 1008889885857841176) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 15772262603) (lf 918829987132964910) (lf 15772262603) (lf 15772262603)) (node (lf 132507192058031) (lf 1130504672680280102) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 1155211) (lf 94563235029036) (lf 1071947978161569824) (lf 1155211)) (node (lf 134702322573477) (lf 864777995511398430) (lf 134702322573477) (lf 134702322573477)) (node (lf 12618104422856248672326) (lf 864791192335286326) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 135805122822326) (lf 7231790284410349322248) (lf 135805122822326) (lf 135805122822326))) (node (node (lf 47830836371463) (lf 1080973874818842696) (lf 8707755005684329529380) (lf 47830836371463)) (node (lf 105565532881048) (lf 109964048269376) (lf 105565532881048) (lf 105565532881048)) (node (lf 6375989279) (lf 8265105225299742343240) (lf 6375989279) (lf 6375989279)) (node (lf 3244321) (lf 9076842994153359736840) (lf 3244321) (lf 3244321))) (node (node (lf 120958896734348) (lf 6715389545532692463640) (lf 1108004268743245892) (lf 120958896734348)) (node (lf 614467) (lf 7527136367765052981292) (lf 614467) (lf 614467)) (node (lf 7449927751) (lf 1130533258238197772) (lf 7449927751) (lf 7449927751)) (node (lf 3424599) (lf 1153012773601722382) (lf 3424599) (lf 3424599)))) (node (node (node (lf 13221798021) (lf 878296495940796446) (lf 7231952421693516349462) (lf 13221798021)) (node (lf 7449468967) (lf 10603839518) (lf 7449468967) (lf 7449468967)) (node (lf 1062970472097464516) (lf 7084369478396991160372) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 925805) (lf 1130537659237564472) (lf 925805) (lf 925805))) (node (node (lf 9961593105863866925062) (lf 95668451377198) (lf 1098986069003108384) (lf 9961593105863866925062)) (node (lf 31339772796951) (lf 918821193724297246) (lf 31339772796951) (lf 31339772796951)) (node (lf 9076798001593970114710) (lf 100063880265782) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 14020088509751603462204) (lf 8781325793804024987656) (lf 14020088509751603462204) (lf 14020088509751603462204))) (node (node (lf 100615985488007) (lf 117660831105102) (lf 9076861023945032040484) (lf 100615985488007)) (node (lf 2056371) (lf 13690896460) (lf 2056371) (lf 2056371)) (node (lf 876645) (lf 1008918475039309900) (lf 876645) (lf 876645)) (node (lf 3211569) (lf 6789140486433576091660) (lf 3211569) (lf 3211569))) (node (node (lf 53330676293657) (lf 7895990173451506008088) (lf 1153049061244076102) (lf 53330676293657)) (node (lf 1026932878649893058) (lf 8265060173910305767468) (lf 1026932878649893058) (lf 1026932878649893058)) (node (lf 1908841) (lf 1130494775867523092) (lf 1908841) (lf 1908841)) (node (lf 3309923) (lf 1153049057485979662) (lf 3309923) (lf 3309923)))) (node (node (node (lf 10134610055) (lf 86869740642334) (lf 8781541974282720559126) (lf 10134610055)) (node (lf 1071961176664227982) (lf 774706005648179230) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 7583948877) (lf 7527172400960118521908) (lf 7583948877) (lf 7583948877)) (node (lf 16309182643) (lf 1130531063107223622) (lf 16309182643) (lf 16309182643))) (node (node (lf 1163400) (lf 1080962877555081268) (lf 1062977062656868384) (lf 1163400)) (node (lf 135802505339063) (lf 109962706092076) (lf 135802505339063) (lf 135802505339063)) (node (lf 680011) (lf 7896125303430559924288) (lf 680011) (lf 680011)) (node (lf 3350935) (lf 6789140484234552836104) (lf 3350935) (lf 3350935))) (node (node (lf 31337759301641) (lf 131952335093872) (lf 7305793459875714990136) (lf 31337759301641)) (node (lf 1564735) (lf 131956428636256) (lf 1564735) (lf 1564735)) (node (lf 1925283) (lf 1080981566635507798) (lf 1925283) (lf 1925283)) (node (lf 3440961) (lf 8707908114877520871436) (lf 3440961) (lf 3440961))) (node (node (lf 810742502000967812) (lf 7527091320773662916632) (lf 140753864687732) (lf 810742502000967812)) (node (lf 8486466154191170060422) (lf 1008900882853265452) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 16040943819) (lf 1130533258909286422) (lf 16040943819) (lf 16040943819)) (node (lf 3252619) (lf 118757188173844) (lf 3252619) (lf 3252619))))) (node (node (node (node (lf 1204359) (lf 3539327) (lf 1098997066267262996) (lf 1204359)) (node (lf 3020251147) (lf 900803496679899160) (lf 3020251147) (lf 3020251147)) (node (lf 128107668906181) (lf 864786791604420654) (lf 128107668906181) (lf 128107668906181)) (node (lf 1080994218401956012) (lf 17181925408) (lf 1080994218401956012) (lf 1080994218401956012))) (node (node (lf 1006739467) (lf 16107724912) (lf 891802890870751264) (lf 1006739467)) (node (lf 31339638579237) (lf 7084369466302363254814) (lf 31339638579237) (lf 31339638579237)) (node (lf 64327135158341) (lf 8265105214304626065460) (lf 64327135158341) (lf 64327135158341)) (node (lf 974935) (lf 1108015258624950299) (lf 974935) (lf 974935))) (node (node (lf 12147925139) (lf 963875879145463872) (lf 8560118002699601379364) (lf 12147925139)) (node (lf 4362543157) (lf 12080283700) (lf 4362543157) (lf 4362543157)) (node (lf 15101305037) (lf 918844280784126024) (lf 15101305037) (lf 15101305037)) (node (lf 3277077) (lf 972886380290555912) (lf 3277077) (lf 3277077))) (node (node (lf 972861642219094152) (lf 100065759117336) (lf 1153049060304551992) (lf 972861642219094152)) (node (lf 4362543137) (lf 8264952087519248678956) (lf 4362543137) (lf 4362543137)) (node (lf 15906676933) (lf 1130537656016338952) (lf 15906676933) (lf 15906676933)) (node (lf 3457359) (lf 140747018076174) (lf 3457359) (lf 3457359)))) (node (node (node (lf 2483200005) (lf 83568118751256) (lf 6789140491931134230550) (lf 2483200005)) (node (lf 130304812884133) (lf 8855401009271242670104) (lf 130304812884133) (lf 130304812884133)) (node (lf 5167996997) (lf 963865983540903982) (lf 5167996997) (lf 5167996997)) (node (lf 131957436268718) (lf 1130531060959739942) (lf 131957436268718) (lf 131957436268718))) (node (node (lf 13758472331) (lf 1008900880973979692) (lf 118759604289568) (lf 13758472331)) (node (lf 134702591025317) (lf 864777998195752990) (lf 134702591025317) (lf 134702591025317)) (node (lf 135804250415315) (lf 7896107283534492270646) (lf 135804250415315) (lf 135804250415315)) (node (lf 7986815033) (lf 8707529810309797806088) (lf 7986815033) (lf 7986815033))) (node (node (lf 87421443301523) (lf 112163272900684) (lf 1153030367264423972) (lf 87421443301523)) (node (lf 516147) (lf 117660629778496) (lf 516147) (lf 516147)) (node (lf 14967038111) (lf 1080973870054113352) (lf 14967038111) (lf 14967038111)) (node (lf 3227941) (lf 9076870015751124008968) (lf 3227941) (lf 3227941))) (node (node (lf 86441664369572614550798358) (lf 774702704428941336) (lf 1153049061109858372) (lf 86441664369572614550798358)) (node (lf 1663171) (lf 8265006130714777223212) (lf 1663171) (lf 1663171)) (node (lf 6912794663) (lf 140754333827084) (lf 6912794663) (lf 6912794663)) (node (lf 3440987) (lf 9002839848374808018958) (lf 3440987) (lf 3440987)))) (node (node (node (lf 2617319431) (lf 878307491057238046) (lf 8781478923887937257494) (lf 2617319431)) (node (lf 91277957943849737030778894) (lf 131951999451166) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 8707854107422429315212) (lf 7896026217641687826484) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 141303419363561) (lf 1130512371275055172) (lf 141303419363561) (lf 141303419363561))) (node (node (lf 11745222795) (lf 900818886352986164) (lf 1044943972181000224) (lf 11745222795)) (node (lf 30239992635415) (lf 1080950779504345118) (lf 30239992635415) (lf 30239992635415)) (node (lf 123709622395033) (lf 8265105215404137693238) (lf 123709622395033) (lf 123709622395033)) (node (lf 210014103650366) (lf 738665108095631368) (lf 210014103650366) (lf 210014103650366))) (node (node (lf 6715326495144419672198) (lf 13087244366) (lf 972885282792177702) (lf 6715326495144419672198)) (node (lf 4362575925) (lf 13691224140) (lf 4362575925) (lf 4362575925)) (node (lf 106994141370981130044981282) (lf 131948912214094) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3391797) (lf 8707691942095406694412) (lf 3391797) (lf 3391797))) (node (node (lf 352291) (lf 6715425574329711493144) (lf 1153055658313941062) (lf 352291)) (node (lf 1026932878448541828) (lf 963864884029276204) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 132506789388489) (lf 138003206012948) (lf 132506789388489) (lf 132506789388489)) (node (lf 3228009) (lf 1153052356020912142) (lf 3228009) (lf 3228009)))) (node (node (node (lf 13355901063) (lf 11678277678) (lf 1108004265656238102) (lf 13355901063)) (node (lf 7583834157) (lf 7379481342685233922078) (lf 7583834157) (lf 7583834157)) (node (lf 6510190665) (lf 8855337974269622157364) (lf 6510190665) (lf 6510190665)) (node (lf 64329148440629) (lf 1130538759688732742) (lf 64329148440629) (lf 64329148440629))) (node (node (lf 5570224147) (lf 918841538581725238) (lf 140753058463776) (lf 5570224147)) (node (lf 135802505322663) (lf 123156845821996) (lf 135802505322663) (lf 135802505322663)) (node (lf 1810635) (lf 105558754050112) (lf 1810635) (lf 1810635)) (node (lf 3547567) (lf 8707610875103090622472) (lf 3547567) (lf 3547567))) (node (node (lf 31338296188937) (lf 6346391613663047041048) (lf 9002893914660080746552) (lf 31338296188937)) (node (lf 532543) (lf 6715398563727063498796) (lf 532543) (lf 532543)) (node (lf 1876069) (lf 1130481580922486792) (lf 1876069) (lf 1876069)) (node (lf 3178821) (lf 1153051256375050252) (lf 3178821) (lf 3178821))) (node (node (lf 8412526040113556504708) (lf 8264961083723387158552) (lf 9076861061328427384936) (lf 8412526040113556504708)) (node (lf 57729259987013) (lf 7527082325669036064814) (lf 57729259987013) (lf 57729259987013)) (node (lf 68726792478797) (lf 137999715434528) (lf 68726792478797) (lf 68726792478797)) (node (lf 3449251) (lf 1107966880112705556) (lf 3449251) (lf 3449251)))))))
set_option maxRecDepth 524288 in
private def p37845 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x12c4359477b8026008c3bd53a3a5161e329d0c2c1024d4e7e3e2874ca73b141422b539b8b921ae49ccc5730c854e5e97987daa72b095c10253938c364c0e2b9868889ab0ef420b930289a7134c28184d4a53f020494f53918cda168c2be538f8b464c129c6c3bb0ef54e2e2dd84b507d54e2604693878f8a1c2a9c2c191270701c404e430b8b9e01d41fb430986120d3c18553818b2e179a971c1db25c54dde0ee9376a6ff1d2438bc7f70e2d4df626383f6a6f7005c009815ea6f30774102932901194dde2d98069040d0fc61de83f0a6eb1d2c9b9c7ef0e450b4e03d83f4859f0b4c1a482cea6e314ec2a547b381021eca9b7c4c507e14db69b58c7506d22e4a9b5c36306be0d845d15369a17e059e0be8ff682c7059c00f81628d27078c02781f68d1b1a4c2b2868c8c47009405f923c8c3f188c2b1861ea6cf1a0c3428d0ea6cb06c4080923ca6c71b9c2a853618b4e07fa31dc5f10c754d7e1a3935d8a7a07329adc521268908661ca839704314d661c98302a6af04040b047e38ee21f8a9aac59f24e91ade08081268d671acc2b686b6a49f493c28753538a42152a2a9c3bb0a3e0f7a2a8c55309f615423b7c81f068a1df43b7535185d220643b2c7ff0ec94d3e1dd85a307bd4d362b0863aa6970eec2d383dea6931ac43578301099d4d1e17e84cea68b14f42a5534383ce088c016531780c24c5a9a0c2db040d4cfe1c783a6a67b00842be533b8b7e0fa299cc5cd0c790fa61da83e8a66f47d4360919883df00d40f753358b9618e2999c3b500da0faa998c28f06b54cbe35e9192a65b07942e6857ca657081c994c6410e054c9e08484c109394b9620292e4a64b17340398214a60317349805323813a01bc07a5321849e18fa0f7c1db080a017c0f7931f81161cf639e931d90061c123acc7f70eb14c6e2ed8205262719043ed475590021d52972d2e52626022a98cd2f30f414c5e1da83e9262b022c3c5c78b262720043814813902620543d45311881e100c6c8530f9cae0a846f3530d8d02379a985c681163d4c26252930790161eb63ff87aca60b0eec210930380960f72980c65d0c714bfe2be86cb0ce6143a972c3b503ba1d143c582070d4a0faa159c59d0cba1864159845525ca186a97ec5c10bc54bee18d83231955201e4d6847d134d1be640386f90f92150a3fec80b0d8a1bee37d87fca5f30d8c36852f78a2e1b3a1e7c3b3079d0f961da83e4a5eb1cec979c8010f154bc616d8b28a5df076c0f74fe382f205cc0bf8fe2a5db09bc31e52eb89ae139a918c3670da10ace975865d0b3a186c30c865d0dca151c2a286e706da167497684590a1a18fc937923124c6088415952ed8b3a11443378688a5d719742ce861b0c321b9c372836d0a3e4b942a5823d0a0e18fc937923124c60ace34582b306b54ba61d9858508120f3a973c7130e7d4b96373836d0c7e49bc918926304421a2c15f8242a5c70a842c3803f03e148e61ca9238a5c3069c1c1812f037d4b7e0d3838701aa070296ec3690c161b5296dc7cd0f9e1de296cc4bb25af4a1439843b183c601242d282bf03f90ebe1d88347075d4b5602a83d8a5a717dc21d43f980fe0fe2968c6df259f48943e347298ffe1ca21fcc3bd0996173c1fc52cd8b320f5a965c1e505f2085a964c58703dd4b1e26283f6a58b0a5c1ad52c380aa049a960c02502c14afe0808164858b0eec0f1805700590ade15b82c506b54af620a92b2a5770884121471d90061c723f4c8010fd14ae66e8850ea56f169c02b83da8f0f1f143c352b590061cf2959c5c525594ac6081835aa55f014c16381268e87131435a46f78dee1d0a1f9c3bd07e54ab61de83f4a54f172c2e98270a53f0ef4953472da53e1cb2955c62504e94aa62f88638a54f174c1fa52a58ba2085a951c1e504314a86290921aa53f20543e3529d8ae61a2a94dc22104e94a662e79297877a0fe294ac3bd0ba60fe2949c36f07594a463c187138fee1c4a3cec8150f394a3e3c2871f8fde1c7a3f2c7f70fc94a3628f8458a517200c3c047b38ba6085a3cfc8150f651bf637e879e8ea320243a85289a45a1f22943c7b3102a20123dcc7cf0f714a1637d87b6a507148c940c36f036949fe3c387c50e814876291921ca4fb1e0440187dca4f71a0c1b386d2a4f30c3c93bc36f074d49d62f8861a8cdf1b2c337850ea4e7088413852718b8617822f5c5610d6117a62f485610bd549be2b685730c7149b62b085630c7149ae29a9232a4d3172435847018e02204c36f5267a44a2012932c5350c521b62931c36d074d49861959222a4bf033c0da525d83ce07a41ad525b863e14d41bf862924af495c1d052598442092292bd21f0dbd4956380876305d1494e92183a0a4a30d8c1b08bcea49f04240e5475f90121d7a926c3bf0782143a925c4930951492624984baa48f0a3c922c22106e20d6a921d22d0ee949061b98123036548fe1b88248a47b06d40d88373024d48ee14582e8a473051c0e552378b2e17823bdc5a307b9190640087448c7f18fc2b586408dff1bfc3bd47d38c5214d435086d88de71bcc3e9855e8ea71fd43a952358a721b7a919c6290dbd48c61c786e6a45f0404016522d9012201a915c773245320543965227903a1cce3e78732a44b2054409522386d60e9a910c3710489487e40988150ee54876068921b86ea06d290cc43708ad) (ReplayFast.packedGroup 6 0x205432c945907fa4f1489454698b6219641f49467a63212329bfc06504aa08149bf80daa8cb1964328914ea5cb4e149725463a73e4eb2972d2e521414d262348255013e16fc9a45461888e4ba2a2fc40307fa44a2a2ec5bf04aa4c6e98d933aa8b7167c1ed54598cb2195c8a6538ba146100c84f52e580e20fcc9c292e52715515e9f585e8a8ab0e3c93b538ba7162d22972d32f24be03d49e293cb24be4cbca2a944d1f5244549729142a8ab444c7d39137073e095403286570eaa16ac9de5453816e00b2a04d44f0b7e095498d5401a4de50d29f5c6e3075d4e862b09304a72314841b981b4a71744cc2348fa8a6f314840d8534b88d2119c7d6534981ae4dfc102532fa266100c8a0531b8f261d3c10252e58b7e0e7c12a86570ea94b262e68214a4bf44cc1fe9126902b196489a480985aa058a401c5d307ed20062e283f68fff16f497247f78ba24d2238dc0650e351fd602f93788fdf16cc98d47d98b0250223ebc05726950ace2f882b28f9f06649d047cd8c9650023e2c05f274d156e034855a8f870eec9c847c1876a4e2a3dfc06d27d51ef635d932e8f77076c964416782fe059a0e0c1a703811df6291925e83db076c0f641f183b607c21e6c3b307990f4e1d983d28387069c0e141bf834e06fa0dec1a7037908260ee82088407077410143eb876a0faa102c1dd04090f9e1da83e687db0ed41f647358efa1cd23b4c7cf0ed1028e3e780a28f631f3c3e647718f9e1ec2395c7cf0e551c363b8870c892b1f1424a46f58f8a1bd23c8c7c50f211e6e3fa879a8ec31ffc3b0475b90121d6a378c8090de11dae40a876a8ec720543b147398fde1ce23d2c7f70f491cde3fb8736851b200c146471190061c42008c8010021157e3ec855e8f4f1f5c2af44f98f8613e23b6c7bf09f11dae3dd84f88ed31f0427c475b8f7a13e224ac7a709290d163b683448e1f1dac1a246f18ed20d12146c75b0519028e38780a280231bc400846f58dea00429c9c59d272551462b9861aa89f16fc036846907d14fc603393f0a75b01b49d642d3877a0b4a9b0c1e326c14c960f29324a64f0f04993533b80da4cea969c3bf25a54b7e29b92dea5ab0eec96a5263871e498a966c3bb259919e636586788453079c114421583ca0852109c1e5042510ee1df843a83ff078c0ff41fd83c607f20fcc1e303f107ee0f181fa8423079410843d987760f621efc3bb07bd0fde1de83f6853707a414d449d878212720fbc1e303ed0f6e1dd83da87af0eec1eb52a580fa4a92265c5cf09954eae03e93aaa56f0eec95b544d80ce01b47d0544b86660dac19a5449827e00b2a23c0dd005909360dc80da848f091c1a5824ca88b105c956544380ea4a5aa20c41b287f01d4a1ec5cb25590c2e20d83bd098a0c2aa1dc56d0ac21a229e2c59f2789491e1c99246842f01cc0f293250b9a098c1348216a76f01cc9db474f8ee21d3aa1cc101005a0324291843908b9085e10b943785de0d6a934c5c9273249a2a1ac5c90d5d4c6e0ee82570c9e4c6aa19d3130bb550c6025842127091ede27c87b709754a960f28301254908660f28219038d50be9cb85daa85b0bec19a46238a46188a9dbc1e5276d4dbe2e7936ea8571f243d5c8090f5550a603f9294a84f020494a542589460f461d983d0840f077410353c983ba16cc9e447b383ca1eca9cac1dd2729508e27c87b78f6e1ffc3df542185821a323d9c2f90f65507e2d993a6a83b02a4287541b80f64a5aa0cc5850b5a505e32785daa82b168c34453b78ba24edaa09c66d28231744357540f8fc21c2e3e2870b011550362f886188fc71c343f185daa8171f8c38654098caa176a9fdc19527f5501e9948086a80b17141fd92aca6fb01fc9be44cb877a01fc26583f68fe718cc3eac55f0fd6200c3ea47ed8b8a0fd61de807507e91c6e12a85bf03ba0ed423794050fda1fcc3fb87710f1e1d2438d83ed041204e406d540588de17bc325863287bb008c00983dc8e2b200438a54038fee1fb2a00c2350b16112c30653ff8e8a0a0a3aac1dd0ea94ff60cb93fb808e02729fcc63327ef1d3c3b887f2a75316649d447678992139a391c8150ece0d12384c7230fde1c229dcc5c527714e9e0ee93a6a7eb16542f8865b0c394fce15284a302314fc62db846f07d14fbe1c881c6a7db128c58f53eb85b24eb29f4c3bd0b8a10741fa53e783ca1eca9f2c18901394f8e29f93e1872207329efc3bb07b94f761ca935ca7b70fa49ecc0d70e2e1e3a9ebc5c30bc54f561b781aea7a72ca49e68b36a7a30d541374755840a0a143a2c7550e894f3e2f385650d5d4f361c6830306920e9a9e5c5c7277b108c9de455b8ab615549e4c2d9040d4f161dd8051278902460ee80908c1b17bc30653c781fa04f29bec5c5077a10649be539fa73e1e429e2c45507b5114e229844f0a1d4ee62cc93b8a58f0ef42e18419258d18ee32d863aa787200c3ea855ea783079410b53bf8b8a10549dec5990bcd4eee160868ea683077402f80918b7a4d02047c08f000202429dcc4150bc14ede17d8216a57f0ecc01b83d08317062c95f463d8cb6170431e53b58cb64aa29d4c3bb27514ece9818618a63b089c1ad4781a63a1e029d8c1dd0b7a0b8c10353af8cda1aba9d4c05527514eb60ee85bf040d4eae2e392caa753107c1ee532b83ba05dc16c932b011d4e9e12a8204a74b)) (q (ReplayFast.packedGroup 6 0x51ec1f447198276205480285ed084a01cc2e393c1042a0e4c234827506960e9c88e9149073e1a7c68045eda00a019c234881500e604ec2f687c3223e0e7c88a91530ba24a9410a90472912093c0ba80db0e321ce40ec511582761084894900500ce11a41fd85bb0d7a0fa48a891550f1e1e9488a82b328b24534222848aa22b4014234806702760fec2dd83e90f1e1c5c8a7911504b2036c34f948903a644623e1c13b102a40142f6842107f61f0a88cc191145d1f0e03384690b6219641f4878f25e6500c3ed94710bb644642ab85830d7e445c896912f273e44aa2f6c06708d20f840f283fb084e44748a086bf0d8216c432c9149228e0fa42e887c3273e1e3c2f691452806445a88dd3a327e1445e12c8632a22b11a48a7946528ce4fc2821c56b0c31401640a80730276449488a83c30bae445c713909f084e446c0cd93b7227a1aec89d913f200a4f0417c9043043244e410b82bb85760e9419b5139837644e434f8adaa00b04ec8929115222e205488d93b7227a1aec89d83c30bae109c0cd909f00e615b42b085cd277644e4802914b208651bc0dd816d1319452e0cd807305f208440b1833528960e3c9de81cca237446c35f86c1227a504c89d51358bf2029e0538228a22f196440a807302760fec20d85d32946428488b911d0f664edc82293e7042a4524179824f0d76018c8a3914b0e2a1e84245843d088a450c159859d04ea089c1108620a22f1afc3609149275e451a031c0632965445688a9135084a44ca88ac41b083a45027d2c43f0ed53e8640a80732529205640a8fa1027652147d3944d1f5252147d383fb084a3eac32c84211f4a16fca3887db25e61904102824f040e0b541f585850fde3eb4352939b1f61205640a94b502764a4488a94b7222d4456033846907f616c432c83e90f1e1e94246854109ca4452948c13b07f6502440a51138b16027c01e8235016a4a441e748158276444c09d8815084a10748995041a4da4bf240ac13b07f644941e19481226a205482094712626507aa40c3fb083652048a054b7884a44529dac5c1276952d604d813aa96706ec06d545f8d7e1b04a2f8fb0a963150427254af888a4ba2889d11308364452892d4af08364492a57d133082e449aa56d33b26321222a55c5950bc552961a581b4a94711ac94b85cb228952462e59296a91719cca1a540980ca5022a42c41b1f5144962109124a90316cc893947da83e1964a3e545fa73e3eba17fc51f08ad04ee17f80730276517a697c4a31a5d51ee98c848aa8c300f4a30539f8cda50d281ec58f07a10bfe17f903ca5cb081c9cf83eaa07b04eca3d500782660faa17fd2e505fe525c81e813b2902401ca42545d8916176c21e945ca07b410c234903ca90b268c5a6813114a552064d18b4d02662ca2a35c1d7158d517ea42809ca7a716641ed537582ea269a997c5992609497e282854e85ff04ec27382fea08316cc2df913485ff04ec82082ff1f51410692f804b1f0b01cc04e471b8b86179a17fd2e5292e4cbc92f8599208a03d49e29133222a450c38d91450b82179a09dd2e502764dd40cb819b20823e147c68fa301260e7c9e982ff1f56171c9c0821527820b3c7d78393054a49dc63342ffa7a63e347d1839f1f122d34a2f8b370d7e04e47d88b2905fe49da9e9cf8d1f460e7c7c48fa105b24f4a820d375292e04ec972819b208251aaa37c1c7072a0e5c108546d86de06caa35d043213e446c0dd839f28bf294c9f78b36a6eb4dd47d4545d8afe0f6a9bad49702764104899503da07a0194a2e9042a08311a45a45007872a071a400c291021504ee0b592e51002497c0cb819b292e517ca40904100c6401c0dd946b26ea01cc2e3946f27824e0416a8a5708d24494802913b01fa010415284a302760464390c71d0e414dd692f819b032e525ca3590412902401c0dd806302d651b4234937520094f3e2e193cea8db4104a4090070376295ca4c84e0a8d7446c1fe9118a77b13ec0d95375a22603f416c813b04aa4dd41015007a13a0ff484f4801a5ca401c7c4880128da3e9c7d4819703364e3c9e58f851f463ebc1678fa1054a0b649de934b28d54ef62e093bc900301d44009490a90f170c9d7500781ea0114a4b9007032e528aa37c0730b8e0862803c0f5008a5254803546b98b60c249c5c5c32779401ea52938f25ca525c0cd82cf28de522c9c581bb200e03d49e281c707225264374946b0cd20e7c5a15007a00e100ca4354a983ca17349e0802d294f0a5408554a5a92e03d402294a3a92a4cbaa50c4a31a3d410682183fd2081527e282854aa93b1e943c1525fa4be01d4400912708124502a4dc73509f1526629e81c8a27311ac2349138a92f01d41f954958b324f7aa49c075100152467d58fa903364e3c7d186c11f5d401e89a9151200e11a41528a94a91f10e4057548d9c4e143aa45d0470806410aa44d0470376428aa43c6c12275521602280f4a907111c1e74555879e15541f454819f4e0ff47d252e5a90201c4972801702ca05841ca8045008e073427d81b0a903025c972547fa4fa51c2a3ed31328e1517ea2f913508124492972c07125ca02749c2818f223951ee2738fa8889f02a422792d2a8f351c42c280410fba51de94583d0a8eb16c41f4541f80ca507aa39c5b3040951c62c285daa8df447c201911aa8db3eac2018fa6a8d7) (q (ReplayFast.packedGroup 6 0x3615194b28017482474f825904323cf4a5d805b29721c1438187070eb252f438a80d901ae003400580a1046e511c3208627274e50bc8b94237a56a0a0c1428361073e0e7429c86dd102e20743a886f10e6608dc14f81bf03e20b5c2ac828ca97b11ac90454bb84323cf4904825900b600c404f94b90e061c5423580d6a973086479e808b010e05dc0be91ef211640a49be93a923b610048e154b780fe4acaa5ac593079d52ce2c881f0a907164ca4154a38b6e524e018948988ce4c5aa42c28f060d52062e282d2a8ff45cc2dc8204a8fb05fc882547b8b32107c2f3546985b22ca2a32d3290409513610c8f3d1f6651348ed545f82f24412a2ec5c50832179aa2cc2191e7a05bca22d445211551369599447883247baa22d37d23dd5096a12920ca883171c2f3542f81024aca9e5d2c321154dfe10c8f3d02ee05bc8d082bd20514d262e982149f6716dc030803108ce3ecc1f4532f8432101479e531b84323cf4961c17322093ece3c58088843347bc7d992c323b601d402282192342066c20d809ca5873ecc02291ef043246840cd92c30b6216fc8ff9173084a3e12961cfb3008a47bc10c91a103364b0c8ff842501da02749c28fdb220a01cc845846903764dfc8b952c3a6364b0c039806f22e63f6ca0f86410fb64b22961cfb3008a47bc10c91a1033602748f784212586470a964c6590806176a7d9cf7d23de08648d0819b265e3ecc04e83fb0836108421291db2592470a7d9cf7d009601248e19157048e08c47d9532f80b201d4039806f23b645cc9a48fdaa59347fc2d8865905753ece223845b15f1086610c91ef2592109418785e91f664cbc02280ed270a3f6ca4c910527d6422c9bac39f03762942997cf7d043247bc96484252386116c2238b4707fa476c03a937d29264ff484584db205205c44d24fb3a5924cbc8f74219a20a4b248f78425285e3f6c7d993cb061e3a8407a8045270a422c9ba81bb0126065c9bf902922e645042e3821922ae4e0415082cf149950be076806f1efa47bc964842527fa50bc8ab824704622bdc57d847915fd50be96480490b3607f40fd8371035d504ea1783e8a7db0f3c93e85daa5934fb48ff52c38812196415d8f7d28e21f6c97992c907d2019c96153eda3de1b04906938f23864f2c204865905763df402294710fbe1d649f691570b4a07ec882822b073e0a1a9f6d3cb23de1b04906938f2386102432c94710fba4ad498d804327b307c414e868ca79747bc9e591ff0b5a16c4904944123b54f2e8f78425279645cc2df85b923b650fc90453cba3de10942d5830f1d4201cc9e5914123864ff49c0915720520b3c90682a127d9018e0319104a77700ec11892eea75f010415081f0a74710940249384a73701a416c8206a697131ca4b531ba3de16142c191c3271e4832964c469258703b47ed52958f5a1db2948c5a503f945661478393060d454e27d84d0a2a31584956514f86e249628a5c0cb08b545260a1810aa28f01c40c7809ca28301240399126a27f166c0fd513da56a1f742ed513b8ba651127d9c4691f6544e62349468a25f140c2a546f78f121bdc0f8512b80da16fc9ca51278b8e166c892d3c1042a07f492381faa23f169c0fe511986da0e9c88ac351049142a62d381fa9f671fb48ed4fb1a56a0c540f84faf80ea4fa27d6c6c124193eae0918fa986e63e9e29181b29f4716cca3e446187f6104c8e1864d28e1116e22d84ff08c13e862df806d04ae119c98d4f8d8c2e198a7c4c5b108060fa43c792f30f4a1f6ca2e481584d6173495146758202511c9ab43e584d64b2215dd47f28c1093624d8675021504ee1268fa9027620541268fa11f4e52d47d68f891b8601cc1fd84251f5616c48548fa3276e3ec425a8f8d28de1aec7d78fb30576085c9a583e5145e074c56d50a9849a04ec7d08fa7296a3eb47c48f8d02ea42a49a589a6a1531094a2f8faa9f5b093409d88151f5210947d592a51f6201cc35f8fa305f2062c8a543e59f5a4d2c326946707c9411e19483a6847b08f42fa80a687530e341d45045807a111c2aa50058a861d6c3e4455589161e8c3d0928b25e615523e1c06727e209649ec473982024b0a38bc5d1042917b694583ce81b7089c2be40d981b6001c06c424d827640142f6824d0e7211a403383fb214642840cd90a8849b20542f693b7200a019c234813b07f6093421287170f1e0fa41f386a322911c5e03985c7042a093c38b87c2849b20542f693b7200a019c234807302760fec822819b049a173499293c1049e0be482383e907ce16c43519152a08f019c234878f0e2e018c82390a9a96251a2126c06708d242a48ac93f104b21e3c38b824d00c6412a854c06708d216ec1f4878f0e2e0934a3787192092096406d904728d2074c84dc69f145d093617c821102c6093c12650458bda40140338469102a04ec1fd91410b620fa43c787170f86093c12c932522891f0e03180db208a06e40c782f902c51c660dd84b515b517b640a813b0bda1c6439cc42521411c6684d90a30d7e1b048559413215117b68028469102a01cc09d83fb0bda10942e38423042a4f0412783930e324a94a378739276a449c822914300c6111432b87150f42122a39cc46904ea0d2c1d3911d208a0e7c0dd8ab48e3304ec1fd90050bda1094211806708d21c649da91272292450c2dd84450cae) (ReplayFast.packedGroup 6 0x47bc1e881990d0a2672162c2b70c4e002ca4483e522e616fc10c8f3d00be00cc04687050e064e1c32087e1040a093c16282bf241a160c98d42c584323cf4019928b284a07f402b804f238651847be42b78c4e002ca4483e522e616fc96182191e7a017c75091a129763eb48148033011a1c14381928b0e3a19049799425275a0fac16a84b10d8248343fa85852386015c0fe829d058a009415b81c502d10b1610c8f3d00660b1407d81168feb002ca4483e522e616fc8d082191e7a189c02f8fad205200cc04693870fc21fd4127931b8bb6191431f42b7802a02ac15b81fc9f5b50a47d6462784323cf4313947d2341189e10c8f3d0c4e0af4a2f90288c4f4c6c845942f0c4e40a2a17d2c303c652240298101285e07f40fb8567005a4d0c0528248a587086479e948900ee422c961948900ee01ec8ed82191e7a52e48ff84072976002c1f29173297a086479e948900f6476ca5c91ff080e004c00583e522e6017c0fe857f0b4e16948e1842b241a00dc58c808d0e0a1a14a3b54bd84323cf420385bf00be0af415f9029241a00cc2c1808d270e1f8496454bb801652241f291730b7e422c10c8f3d00be4cac8d054b98b36002ca59d38d25f90f9603c83e4a9271d741555489843203daa3fc04f03f51c2e3a683fb0e1508de0298236a8b314fc0e6544d80161a1497e8597241951162d38057224950962bf85a70b4a50948e152cb80fa4b2aa17c05305860dd40fb542980a6169416381fc946328c423a8a42a82f1ed425b541380a20f62a02c41327bd4f2e2c393baa72b0e3493052d381524b4a9c6c65f242148262d88407006a161c3a8446184520d6a14fc5f9045100be01b808c8017482400591ff005e3df414f846122ae44162c385ad0c9e44f49dd47e980b6022a230d209001647fc32784608aaf040415e812688c347bc2ab93870fc20a7c0178f7d2412002c8ff85ad04323cf4a3885db238615fc02b949308c2476a2abc55721160a7c0178f7d2412002c8ff85ad04323cf43f4805900be01848b991db0c9a0aec8e191ef1fb7131c20988028fd30a7c10c8f3d005e3df43e2c0310115155e14f82191e7a00bc7be803100ba1fa42ab915704323cf402e829f005e3df4904800b23fe16b4382938725161f84a4987c528c2476c2bf91c300ae47bc230c46127bd1fa6961808c8f8b00c42d6864d0ea31f8c0454557801647fc2c382191e7a017414f802f1efa00c40458705256a4eea261c5a700ae4f7a14fc2191e7a002c20791fe851b130c25e850e805f002c8ff82191e7a103c00591ff053e455c2c392090b5a0a3401793870fc2505a146c28d23b6086479e805d00be422c8b991ef098e50a2017c02f0432022c79e429f805e086479e829f1fb6016c045829f1fb6482400591ff0b5a1c0c9c387e90fc2193c2ed855708d6445a313c21928be3cf214fc28d23b601ec31390292412002c8ff85ad04323cf4882864d02f2023c9c387e128e2470c3a8805f053d1d46904800b23fe19342d682191e7a40a48828179011e4e1c3f0947123861c0c32080a1053d189e02781e3005e0a348ed83bd2412002c8ff85ad04323cf43a88fdb014a01ec01681012116017404593870fc21934a3885db2386160c313920c8ea3013c01782191e7a016c904800b23fe16b4327825901161c1c9c387590fc20a0ca3885db0456470c2c19361058e483214fd1730ba647bc20992ac805f482400591ff051a476c10c8f3d006e470c01a91570c9a00cc814802f0b5a189c90685830ea2176c23587e11fb64e1c052807b011e44141628173053d1d4600591ff005e086479e803522ae00dc8e180332052189c9068583051a476c90485ad0c9a176c3ef87a5091610f495b8715882647ba313c5a7058e0f7c2acc0cb03fd0a36904800b23fe16b410c8f3d00c2119c1f493170f1e00bc01a80370f4a455c8e185a70c9a122c21e83de80c716b432684672825002e03191db265e482403191db00163e848b9400b851a470c904806323b616dc10c8f3d00163a8403c839d22ae00d4a44439d80ae449a16bc05527190a36904806323b616dc10c8f3d006e5222031c2191e7a018c02e944480c7002c03d94052412086479e8063205200cca2c80870e06190405091730e0a4ad4005807b1d420a348e1944d1efa0b5c8ab804f224d0b5e10c8f3d006617142c981f1054e47bc906841927010a3603d92bc81af16449dd4063801601ec10c8f3d01ae018c01b92bd2385035e10c8f3d0816035a031d209001601ec1de82191e7a022c38287030e0e4a2c3208759014245cc0f2828d1efa02940268063005a0a7e080908a851b0a34029805522ae520c8e1428d9d424acc20a91c32906449c8ab4063825248240509173001601ec2e28063042902862dc939480c7482400586511d42093c142839b220a0e7c8d0806304ce51fa031c1ab009a029403d83bd24ba00b4081811b023e0d6c130830d0661002e90482191e7a3f6c12c800b23420a343208715014245cc9d5908b08d6018a146c00b23420a3410c8f3d00b61c0c045829f010d035e06b91c2853f4cbc8ed82191e7a47bc9be93ca851b086479e802f006a00cc8ab9029046f166c06cc2bd03f9002e10c8f3d001600dc01991c32052035e9d491ee8017086479e920900b652e438192f301ae002c8ed40d7a65e4fc2050c5b90f89)))) (q (q (ReplayFast.packedGroup 6 0x1b5a96ec51d25b9547619f82aaaa371a04362546b89ce4f2629d854e9587153c2a8853b09cd285650a8ac327922624814946aaa331eb4254551784164d62a8ac68d23ed4f2650a93c88c231854308857caa27025c07c551186fe537e29894deaa1f0dfc36e53c990c20dd406381af0246541407c5047871a411a561ca151562487456093c90a422b1c23a8ac2aa1b45cc25d550b8f8e4894a84c52b23fd541e35086c4aa0b0dd406381af02360484049934329b5204e249869f0952204c36e55038716537aa80c51f0a9553ee06194faa46714dc1c59232a9ff0f9418454fd8c561b7aa7dc0b9005953e6282845ca9ef1dac3d6843f887e1292a7ac43908ba53ce22c94f18b3e4f7aa77c769101d53b6145868729ad53ae29c91fea387146c36291c30da553a6284845ca9a30dc4a6840bd8a4202f2a73c53302724a863529248817b4a840d9804d017a046c01654cf86ea533aa72c28b29af0d9ca6b42e9870614cc09c86a503860ba43b28730a9c7136c2a854e18a4206ca814c375205128561ba8a1520525372a6fc69f0db953765a781d5166d536e06381af0492090c09094d98b4207f2a6bc2ab0ec2535640586d2a9a7048c16654b986da4b4a5fec8190df61b1a50ad4b9142a0db45fe80c7035e065407c4bfd8a720e2c1b683a7071a534c5fe8cc519021a8418a86dd103234d437d94cd8d0a1b125fed4d30a720e2c1b683a7071a498c5fe94cd100a489436f91ff0c6232eaa66ca1b299a34c4a5f8c7ca99b533497b54d386da534609194cf818e06baa66c5fb018e446265fc69f0d4232fa98dc6851a693dcea4f845c97fb30cc5fe8c2d181a4c6ca5f4d3b8c5618a46154a1b8d021a0c63d4a159a763dcc50e94b9143648742418a14a99301bc0754f739a763dcc50f836d0dc60eb41c689f527d614e450c830f29893dce1b68539143648740638a15035e286450f92d529920e9c18784eb0d02532c4fa8fad0d1a3dcc22391b4a9971a849bb91fea9930db41a8838d049227d42fd94c3a3fe1a04a5dc817245a4bda69dc1d103a60dd4a5d8d3b29862d3aa63c31b298b1a848ff868126ed530e0b586e3075a0d4406380f501f2090c8d0c06f2341530630b80cb049152fe28d927a9a7752e469d50298a4240a2a5ec6810d9d34ee0b580c7035e34c469e8d3b0dca13ac340942123ed34ee69d853907160e9c931838d185e3304315812f0dbe207439981c301aa34a2a5dd4890a4233b2a5cc0c71d4152ce6cf81731bf552261ba9028a8fb14f491c51db872e476aa3bc38b0dba517e91381c0a89b17ec12454478c621b7aa17c817284b48b493d53c986da40a29ddc2d106aa09129c6c51b0d021b4a9bfd2670da54dde362932f8df6206298dd26723fd4b963d684a4a5a70e3c1d652c38a6a0f8c3548493096d48be290946ca4471a146ba52118d521b72906c53523ff0e148f7c6a10db9476e072935c8427171c10951c38df6202a8d0c049013945ce3dc881ca2af173c1fa508b90161bec364503d871a4a4a814c0c703693eb61c6832524453df602981f69e7b04a434a83069d93166c0fc4ea18a424a0274fc0d51621205629081b4900f01fc1f947f5871a0ca41d547e38e2a1f8c036806b1d911f8e38a8efd00d23b3a38ac05d00be0184827470f8b264eea2f6c18926ad17962cd84ad809207ea221c05b010d0d160be93af0e7a023a129c077245d09462df8204845f1dac3d484ac84334c541f541ef80f220520d6c0eb014a03e2008c035263e4f2a005c71504323cf4005948907ca45cc02f81ad22ae00d404593870fc21c1495a928b00220adc0f791ff082a470c2c983d103e24e34a2641ef8b66161c09ac6590bb500468f791db026a0044005948907ca45cc2df871504323cf40d69157006a017c74f931701161c14381928b256a190497992ef03e24eb410283eb06ca0a2c1c0821d0a5e0d1413d920923fe107c8e18463079e0f4422184930ed104d60d691570b0e47fc005857f296500460d6915700161f8c8ff85c1002216449c0920c8023002c3f191ff0bca52241f291730b7e086479e805f0e2a06b48ab803501161c0c320820504a2094c97983eb275a1c1495a931708c6197c1da81dd01a63a7c0f781f1277608bc13c828b0e1e0d1459b876501460ebc008830f026a0ba22f2c7e323fe002c2e0948907ca45cc2df871504323cf40d69157006a017c2f28b510afe16648e19317011611dc2f687048fc752240d6915700160f948b982191e7a017c3f1864524111f8e38a865916a11c56a44800b07f60adc99791da856f01eca1e41ad8016086479e92c3035a0feca1e840523b506b696182191e7a002ca4483e522e6017c15b91db0b9650f494b8715205250a4906944723fe160c8f78413098e13748e1908b006e06b43bf87890c821c349bb93c9011a0b548d0937f066506b610c8f3d006e002c7509461079e3df421e92d3035a0a3238ad2c3056e476c00585cb252e50f438a91c30fc647fc908865f0b36178a3f1c2191e7a00cc005948907ca45cc02f85b30b0a47bc26384dd09b2422c0b7808d100e1f8a38ad2c3056e476c005871528791c7602780f8856f002c15b91ff0b3652ca313c4a320790b1625882d525c90ade10c8f3d001652241f2917300be189c15b82c52052014ca1482bd241a07f42c185a7238600dc04687052516) (q (ReplayFast.packedGroup 6 0x587ead992e0ac3b01441ef561b8ce615f2a21c42f2886109ab0cc0730421585e055822885630ac41ad5615857a091ab09c37924a5584637f83a0ac1f0df40e0560d872a0d6ab05c1390a6606faa9cc6032a71092e1aa824aac130dcc0d9560786e207d411082448c6b18d431b857c8ab301342ac5505a9a25412b02c4032b3556de2d995b6ac07144c25454c38a56530a031c40300c54b262d892c88577102415d4fa388123e8a995c05f2655188e00a8622a9fb0e24a7e558b8a4e492236bc3670dad06f629981bca9a700ccac554778a7251daa41c37329a53ece2028fb2a74f00eca41449580ca4e9a0d4c3b90929028e0d480a2abf314e4afc5211870a4842a5ac0432969094603682508c4f010431345ed80e217b2a8fc3692a3d501602a94049fb701fc7ed536f877a4dba3e0c06b0f8158061c8935cabc711bc32585b704b217bc3195337a66e1aec35f919683ff16840ff45a38b46578a854c0572151200e0408802a6c3015c9b055ff8722558aafec539100a48a491281c12bf7096491a55f987161b72908c531242157de29c9229244a06fc16e86dcabeb14ac2a140bd86ea02f2af9c371018e491c28081b69b6736cc28752d9a5b206faaf8c533026206faaf7c53d0dc6153a967c543259e1b7227cc4310a3213e2af6c4ef09da0dfc34f950d0db957ae0a38395060557a60e68a14abcf0d8c9c642418a4606d20ffc04f048207fa176c59d2b290bae176833f05d551ce02f9472abcb168411f81faabc701541ef55e188461fb2aefc071020206240b255dd898a1aca9d9c59d2765576e00992acabb3128c1538b1ea86750cc10255d780ee03aaaeac5930086189c15386f6aba7010c2c992eea75f021407b533d80464cf29c4d3af02fa4e243a055a188ce568231dc24f0c7557463309392868b164c1a253af8b264ebaae7c469262d573602f87eeab97044c0f855c98b0a0f3aae3c04f2b8d41162ca9044ab8f168412081faab8b164c021931fa63e4bbaae1c177011d570625a8956ab7f137c26d83f0ab7b14e40e055bb802603aaadcd49d079d56de2c085daab6b01e407555b3a4560e829a4c081269144e62019138ab6314e4a75922725c156be9e595ad8eae0a0aad5d40b0fb1528e12a8aeea7ff1014a51527f84ae4ffc050470f8086164c93f870eab53111c01e82310b264bbc1fe927fa4fe0f3a89ed3cb0b0e44f2003c467088e001a822c6610bc51b5e08986d68e23105c15b463d8be218f2245cb0708e62c2205ac2a315e1001e1fe803d091641143d180070e2202d2ad3c65108ce122aad2c2430c3d501e02f94070141568e2e385e2ab4316dc98b52e7a5ce02d2163c053058d567e15b80f2ab3b15cc310520980c24822acdc06d0fdd1f0e04f846f0f85566632e85c925514f6e03393daab2f01841f555958be24cb2ac9c2fb0d6156460f98242ab1f15ac3104b1585b62c52ac6c599083e5102ac5c05d02de021aac4c09f0169561e03086550b02101c2d88750ab0b0f3cac1c7810115444e22591128fcf1f9c3c383ce8eaf4ad43ab55818a5a55729e3c05d02de4f1aabfc259050555f62e38214aaf7095c2dc805f05061d1410252b984ae4ae2abcc37d0741511689e87ba837b04c40de46138ba60204a22460f8c1e184c2be557783ce07941375575869a06d2aabc15302b200b2163c2c72aad55ce1128274aae30eec1df8456aadf14aca8492cf0a8555b61ca853f02b6072aab5c56d0ac21a3aab4c42f0852171494b5567872a051c0e355658a7e05240e455638a7e05240e55561872a055c0e3555f819e06daaaec1c10e5b1cb42a1555b83aa2092aa0c3fd08163c0a50aca1514a655040e889a2aab315842b594dd8c42198a36bc51b0d0e1b5c983924a958717cc21d4a159586294c50a94dca53b167494e861aaaaf16940ff427788ea339a139c27706a209caa9bc3732a6d540e2999502a99b1484594532f8dba4cbc18f94ccaaab1a7c9244a15942a554e2909240aa9b206436e4a15942a55065618b36942b28549b58b530a42294c1be8b29169a14e434f86dd102e48b4aa04d3b819206c2594c53b09b6152a561c36f15851d763b1875c958728545298ac31a762ca429081b32a9a2d4437181990aa155463128201071e09c2aa6d3eb16a12ca61b78af7208e2d3c296954d1651553e09194d3035e0b2406085a503f555365a98b4b2506530c3058b46aa97145c93d531b8d064c6aaa4c4990215551e30f920eaa6314e41c586a92a6134ee5618a53142a34ec57b554586de411aaa1c079042134ee69d8817245a2d4c1b49541a71a2d2a69dcd3b065214e491991ff197534ee1b7933f1a7648d2a8cd519101548d61c59234aa7f1b941d7553d8c8a1b92a9dc6e5241d54de09181aeaa570e3c9304ac394a6285456189a303a654dc750953b250654ac5e18603179d54ee50a8a53158614e41c592832a76201491286510dbd54ee5a98b4715ee0da4a9cc51d0da954de3228bcb2506348430386e50c3e13ac8f8476f8d420a2c3b786dcaa6b1a7ca99c6c5265e1b72a98c1392a5b1b8491381c29587294ca968b510a421b8c561552f8d424262a96cb4f03a6268a955c0d3255554ae3028607019234920fcc5a103f154a6933938caa4f0e3493b552586de548e08681ae85530a2c18a82a8aa430cac1d7528381924a0aa8fc60b0a3a) (ReplayFast.packedGroup 6 0x4c0e2ce93030c415cfe2cb859b05955cf62dc8754ae775cc41ec57398a2e144c68757378d4a41fab9ac7710ef1092e02b824aae6714542898942a59f14ac967573186e6049402881aeab3b1594ace572f8a46115ab96c0c500595cae2b485770c4145262d084ac85230a448a4558f8ac2563ab6ec1412db958d60269634a7770dc49dd57298b3e0f5ab93c59f2c395c961a7834705a15c8e5288319149d1cb6b808a50857314b439681be85630ae415857218a4e150ab8fc99f06322682125c37100a20154125571d8b5a176ab8dc291023a042ab8cc59b0e355c5e28b851515ad5c5628b851519f958b61b9925d2c5a0d6ab89c07501ed5c4612c8255216d45ae12c825522d559ce0f181e983d259cab87c5df07bd09060648240ace715ec2b49672a4a7579c1b19252ae1b48b496e561786e615ccb0b8292ae1756cc0e0570990ca215c96e8878ae0f145c28a85131a995c160db802d09fa042ab81c27913355c06525827914915576296837d2ab95916b499644adfb145cb7e56ff86c6470ab7ec3632bce1b544df860b14455bee29384b697032e041b48c26adf314cc09c81c28d1f15e42b3868eacb30744b2c475d8eba0aaa112c22524f55bde124805329b107e685481f90d26116ab77d4fd24ce54e2b73d2670da906f614596e6830b06f409881849ae716943454ca7adde35cc65356ef8d065bba9c4c037271103360668121035d586e926961b0a1d5bd6108961900fa0672348c59d0d215bcea008308819f148c09080ceade30ca41d756398a7e58e2370c3850dc13cf61c98f3caddf1a0464c56e38c0a5b8ab76c35f0555033e06781b0add70d8c36a425ba44a096c27a91feadd309c41ac850ea5ff173c97f56e7843a0d9437856e58a3a49eab71c6830da14e662b69398ad170e2cb4594deac5f0054012812697eb49d42f8934c897712ec6ab8bf70c0e35e225dc4bb0c0658ba25dc4bb17e95b862d08618adbf1a943624d738d0a35cab2cc38b2cb149ce1c99272a4af0dfc92b56dd8936042ab6dd5630d654aae914922525555b66343851b0226535ab32c6e52971314e1af82648dc314c4370425b8516096a620d66518a618a462056658c565992b6bc13326a15b5614a8306ada70db41d6425b8d42096a132c37f04c95b463b996cfa44a537ab37c5c50af957ae91294fc84cb0c7c1d040ab84ca02aa9a8c3850d524d449084147aace051cb3795eaad9b013cb65c59b03f93cf691492251e7a0d5495556c9a4ce537ab63c37907414aae1c592aaac170e0cb0556c5a85e53aa88fc057223d5b0e2cb868aad83013c94856bf8a0a1162b3ec6a12cf95af61bf926aad77161c0f856b98a720e2c0df55bd871656f2b5bc3732a9d5aa6b54804905915ad61fd94b4acb30e849159658ad670dac99f44bb8c163552112c4ef097502fe11280bf291d5ac62cd8597059d5abe1bf85350742487c8ff56ad8c4a034c13942e185c22012b55c1e703ca09c2a2fd235071614e4a2f56a985925a4c0fd46e18d521b8298ec6cd26394d661309358ad4f16542f1856b0c350b8691282e12d4b189491a42e18706069c91492252b7a0b840698723043609d20abc15702a200b2b51c29f00fa09ba170c3850a7257e417081be85271b2c149429f84ea09bc2e693c0815702ac14f555f8a460dccaaf466d8cda17ac34456a1a2e612dab4fc4990a1d58ae398872903011df61b985231f561df4311962b2c115a7629886a92422124c099950cad37499cb345699ad2651fc1644f3d8a720e2c79e5697900a4e32b4ac6a123853cf691492251e795a4e16485a505995a461b98125059e013c0d7560d851e5832b47c36927195a3640e86e0ad17207439995f084b70e04912876304b61c8ab44c44529695a1e2e786b0ad0b1744358566facde0c1a254c4f30f5612a296cc4930a664b62b41c5dd0cc5545e0a59516ac7b58f45a0565b86e207ccb2d56818ade15d431c56678b86599c3584185830a1cc2b26c38b0a72593491a567f8a025822b3ec69f19bd59ee1478302830b1ca40c25679839601dc0e6567786e2049406681aeaceb20149129210ace71a2416556718c624422b37c5d100f20852b36c5c30d6159ae299838b242204e4b2656698712537ab33c5650bc559963188d66856b0ad41ad416580e20592b31c7ab0e4d598613a826f0b9a597e03993c0acab5954923565d8a6253f2b03c6152c0d596e0668242acb314e4970415982b20722b2bc3630da559563748e1eaca71a54a3b425b84b61b6ab28c617048d511e29a9446ac9f01bc03b819eac23064c0e5481fac22207ab26d227037d3cf6afc8f3d037d592e0f4962cac930834939544986fe5122955d235255656f2a7cc4fb29f157de2889240a893201440895f72c210d0e0a2944884b70d0c12d82e6ac8f48b436a524585224912b1bc0e92c6d470e34091c2aabf0494aaf56458d120b32b21c11f024a00b2b20c689059d58fe18c8b30ac7b0c8c4d644f9892613e2b1dc4a328f158e6aab81ca81b70d541a580daac6f039c0165635823a00b2b19c1cb249e0592b18c2cb059a014c0fd472b8e561de2b17c60517ad58b6148802cac57047c016562384e2588c13a5629886e10e4114562780a210ba06dd25d01b60d6ab12c04f227d588e03c93c085270a4c1ad46b58aca158435a424b84960b42b10c1f5048d))) (q (ReplayFast.packedGroup 6 0x6036318862b1a555e9612b8b068abf0fec2af980d256e5e94c0bc40507fa3632bd2c55f07f6603495b97a5302b36442058e5eb01b0fec26197beb00b017cbec57bf8a1a140422c95c708ad5e9e73a84051b294baebdf8d9107fe36322afc55f00de5e94038807300460fec36683590d960d4c1ab81e304de5f6cbd592eb1b9238ec6f88e7704aa166c38d857d061a39fc2e082e32f4e39ea975c55f01265e94bed97ab300a01c401183fb0d9a1b2c283850b03c660342cd857d0ac21c6c97555758a0255d2c07ce77301b0ff4732455f87f6012404e834d06ae603cc06855f223d603e1fd97a5300a4ff4c07581385b20e7c593580f869a14040d9580d87f65e941ac834d300a42a495b94c10bd239d42018e82b00b398c1fe8e74af670d641a681f703fa168412457a587f65e94c069805301e012403a809d30265ed40cd830b2f65604ec0698053023169c26a455fa71e157ac07c04900ea0274bff8e652152534488f580daf4a5ffc2078e652faf5ffc0f185a72ea238fcbeb90a8b0171afc35d8e4b1ae639aac04c4c31cd1601e75386bb1d496016bd297db1b19600e35d8d9eaf4b1024bd257fd9b36361c1ac835304e25ff2c00c64f00ca49fa2afd3fd03360b32104c1dd0cd60b8c2af874f04115e96bff83fb0816365c03a91512ffe102c6cb83fb00ea012404e83bd0d9a1434365850706a614041ab81e32ea24bfc2be8e950b963a0c9c2819b1bea0c1c72882dd2f495ffe0f1859b2cdd5ff612b8b048e871b2c2e78742aff75dec70857a18ba23934bd08e76ac7739447258e571bb2194cb1d57f9806e52baba8c6cd0d960ef4ba857f7af26394abface4b1cca1b0473557f38c623082bf8c78b07cd5fbe2649410af531b2cbd454118d965042bf6ce3d1ae639146f786bb1c8d37be36597ec8f83141c1dd81e30b4e1404366850d25fe391c6b986bb1c89155e6b98e450b06101c030979900ae018c9648e430fb61f842e492f3270e391c3e0808b011e37bc019816b0aae375ab43c6cb2d0d5fb62e784c50d5d5fae09a85831d115fa62c2840d257d5f9e35d800a826b103c09a57e59cfa1aec73f57e38d9a5e726b9c6cb1ae5502e2ed940b26654e9638192f3274a1f9abf0c5b30d961c0c9c392f30fc21f9c31f86450bb61a942c18eab1ae70afc6b957df9c7e1b341ac835304de373432194092fbb172c73b57db87f6130abecc64b24fd5f5ebcc85cb1d2208ac02f9116afab1a7c75757d3a5f627d418c8a04afa31a7ca31d4630fcd5f3e26486ae858b16fc03686cb0d5e0b14358566f8d9a1b2c1de966eaf9b1b3428685070a0239b472f83bd25fd5f2eaf48e06af9300c40198da4af8f104c26157c5af32169c1dd86cd0a1a141c28081e325fe172c35f8ea70c8e002abe1c62918615f0622583ce805f103401757bf880e103472f57bd8d3e304abddce710802368a484c69f12115ee61a68353074e1b9abdbcd951cea1004731566d8d9659b2bdac4091cc55e36bc68e590d823aaabc6c6bf2f195ece73697b18d7e392abd7ce5b0d7e3ababd6c4c7100d5eae20184091cbd5e2ebc58e4eaf53169434457a59c7e0d641a982711d22095cbd257a788d63042bd2ce51069a0d4c1d38e11073e302abd1c6a90fcd5e8635f8e7eaf3f152c374579d8b96190a9a5c41b26955e6e2b086aeaf331b3436581e30776169c2be5797849e190abcac41b1d054cd636697951c6e392c2d9941928e239543229334af2b0ef4366850d0d96141c28081e32f2a4bfc2be85cb2f2e1afc7365797a8321afc75357958b421694bca85b30d823912bcac7d92f271b0474e57918b6216cc71d578f8d7e391abc6c6bb1cad5e2e35f8e8aaf1339dc73284011b2d5e1e2c285831cd556e6222858b2b72123abc2c06d28655e0e11992eeaf03019412a94329eb308cc7ac47578eae0a1abbfc3fd088a162c1f48001079d5df62e285e68e8b11ac3a254338b6650cab46c53907124b7c31887332d1957d61bf85172be95dee0e58a14aef30c64b6357778a7a0e440e556c1806e162c1e853f7857e5b029f2c071008e4f9288bc65124fd1d1612c85b9040a4fdc88b428180da095c050874505015dd6064845aaee70b5432093acaee300d4045533380be022a3f3c5bf26651f36225803d0fce1f32bb7cbeb0c16352abb6c607160558e61c89638aed704bc1c182b8adaf0a2cb6b55f586c657d496787c90fa248b437f96570d7a0e82bb4c7fd2cad5d9e2e283f0aa3352fc3439518aecb0e2c0e1575587124b3a89cc06722715be60e89754acff0e0cb7c54478712511a409c53110251dbe1c2876ea9b70dd4a6d455587fa155233ac0770ce91ffe03687fea65f0dfc99742b1857a59fc158576386e6590cb2582d0abfb0decafe52d18a564b442a15761898e5d4abafc3530a1d5d760e9885e8c1f0ef40f2860ea2d73c4c2048f2a9fa70b2c16b82c89f6b45ac7da82571fa55d6e1b486d2aeb30d1c1835757a8924b72b23c3632c8d0a46ab78ba4823b0474148575586fa57c2ba9c07f07ed5d462e9857cae4f1154b93424b84960f62274c4c709d15d3e2b083f6a20b103c882574d878215e42b786b109995d2eb2181b2ae7b095cb9e5749878215e42b786b109ad5d1e28a8513186d5d162d08620ae87130c22d570586e6590cb25970485231264148460f8ba6183aba0c38b2b01) (q (ReplayFast.packedGroup 6 0x4f9c2238deb197238041718e1a9bbf01242af850706a6106c9c2977b1c26571c6d34dd79b660ef4bdf855f0d9a0d64365835303c63a3c7328d972b8e16846da97510afa111c71f85cb1d2209c412b9795185136ce2af96932efe36cc7488e830a0e0d4c20d82b72bd238426d9c55f0a0e0d4c6d98e691cc6106c15b97ca9b6701241a983571bae4f9c6d98dcb80ea106c185809d270a066c1834db39bae36cc0f197510b4a3a226d9cdd7088a5efc743855f0a1a141c280850b07ca2d5c2518ddf1b96444c6d99787057a031c34957879c1e0d341a98e4f2dc30e9ca50c39f1671375e22286530bf60ef4bdf855f0d9a1b2c0f196e10b9615f42d297871c7a391403a841b27fa52846eb579383360272bc3c5b30b96194c2c086cd0bb61f7494594af00025e5ca19577fad260ef436686cb03c6365c6cd85cb0afa16946cf86bb1b4237bc6ca5693ad26363422286490c4a17ecbdf96e18cc62d72b49c6490c4a17ecbdf855f2d26198cb709745888a2d72b70c5810c9218941ac83532dc203b413a8dc726925e0471c56e18bf60d641a682491b5e112411a8bd8ad2719242fd8e65088a1894bdf855f0cc65e54691563b8b5617042e185c71cf639fc71d85ef0cd6077437956059c9a0d4c1ab85c30b8e39fc9788e3aa8f3017ca19546584ae51ca93ecb490c4a18c494f8271160d379e9db83b12fc9376e3c093329ae7017ca3293329a873a7435d8def0015347673385a116ab602cbe648958d9a5d12445c6cd06b20d4c31c863f0b9a09ba444c5cd0c8519f636696e08bff19444ad44659a86347449f85dd0af907d6bdf855f0d9a11940fa8ddb285217fc73285b12f0e19f46d795c71cce194c2ed87db0fbe4bcc3ac888901b20af42b08f7d04560a0c127888b08ce190c734488ba67651d471c805904292226703834d06a6392c1d38d728d4f019c23494748cfb02c42ff846503ea376ca1480532f660af4bfa45ff88ca5efc2af86cd03c6166c44588951cce1a9c30c41f588ca0d34280810d03ea399cae381b683eb1194bdf855f0d9a1b2c0f185fb111639942d885810ca6176c3ed85ff11122d4c5a38b510c162bdc33181f5303e4cb4736867d1c7107d62af85a503ea286c73545ff88ca222c73285b10abe0f8421585ff0ac216945aa8e6d1bce0b1471c4de79cd6399408693b70d8258ea5aac4651116606a2ffc88b08ca39942ff8821b01639b233ed2f30c825e8c9d645ff88ca222c73285810d9a1b2c0f185ff0afa17442e48e392c0a39a22ffc88b08ca39942c085b10abe194c2ed87db2f7e0ed436588a31042223c2ff86f30cfa227e3448e6a91171194bdf855f0d9a1b2c0f1859b112a1a9c4458e6d0b8615f4451888f0c06227a44ac6cd0d9622242be85c11cd2119c5a4488b83c6157c232859b0d4e568c350869f28c638e2353c6cd0d961774738857d0cbe39a42fec46711211196bdf83b50abe1b3436581e308ca010444a858b0d4e166c2228b4716be223c44583cf0afa1dfc2d585c10b8617745ae86490bfa3a9c34b86f28d4f225423280412f7e157c35385a516aa35eea57927d2d252d56749844509462d5a353c8950b16119402097bf076a157c36686cb03c62d546bd844516be223c44583cf16ba17f42be877f0c9216ac3208e910de64cb42e48e3f1d2a1a9c9d64d7b96aa2254bdf84450ca62d725aac8950b161194020855f0c8a2d542d885db0fba4a2ca574b558c8a22542c585fb08ca0104bdf83e10abe1b341ac86cb069a11145a3888f079e10ac3c180490fca07ec115860d1d224cb412480ed2fbd225623297bf0abe5ea4a3c8b55261a163c2518b4b112a5dfc7478de71af55dfe36686cb03c6571c2d08db50afa177430c4b55888e2d5c2518e9d16aa4ed474954798b6251e432c82baa8f31194bd485b10abe4c34251865928f15a4e2d8865328e14c3674e95c71b7535ee2af8d7b2b8e366403080372b064afa6f2cb4b0d022d4a6b9c39f168a2ce43058286963700f4be0446596365efc3668465088a111c6b9859b1bca379cae386190cc236fa6f3c59b0abe1b3436581e31bce15f42e385c11c823a967d08e9a9bcf22242128e849bcb166ca14855f0d9a1b2c0f18d7b2b8e3a746cc858f00c200dc045870525160f44ad08e9b0b8215f46d2c681114535ee2cd855f0d9a35f46db80370c32196cad08db89ae7111c22294291ae635eca1495c71ca65e4c7474d7b9b5a36ec3608db49ae7036415e85a11efa031c6db446596365efc2808b5708ca0af4a448f7c88cb5efc5af868116365efc5af851b0abe50a43668d7b1ae63a4c2d884651d3a571c2d086191b76191415d44658b0a16c432985db0fba1f6c94592f3295e5dfc000846508c60fac6c0c493252a492a5aacea508ce2d526b9ce57111e1b34365835306ae078c2cd857d0b8e170c1828e451d560b6c5954b1baf7e360458d8b5716be35cc9864d81888a111c6f195c71b492c6ebdf8b1b0d961a241f0855f0d9a1b2c1a6835703c6379c1668a1b03fa006c024804f0afa36042158da527fe17046f24b1b869a0d5c2d085a52d26378c6f3844516ae2d7c3438b1a8f6f10c428c87b6b03f4bcc32086cd0d9622242be85d10b9238e4734933b0c620942c0ed77b1c3d564e36585d12b25286e50d8b52b037602c73252f1860a4bc206cc05301b1606674b86bb1d59) (ReplayFast.packedGroup 6 0xb6c15f81f50b5642a411583c30abe017c410808b270e1f84bf5841324fe602216dc287007a5e642d383bb0d9a143428383530a020d5c0f184651b223624ba892ff0b96361c1828da105b65ff2232c287007a5e6423285c70ba65e82232c287007a42a4115979908ca5f5c73b8e3b0b82017c88b8e7a88cb0a1c0fa803d2f3216ac2af85d12b8e11946d88e4d1c7600c46b986bf04ae39fc2e48e7a88cb175c01e97990b5642a411585a70776157c366850d0a0e14040f192ff0b96196423287891caa2d1c71b4789af1e017c35f927f1d4d174601e90a904565e6473c8e531c82172cbe2805f24fe3a6a143c557007a5e6414385d10d9a0eec36585a7265a171c3ff88950f123a9c35f8e548f13225432c803d0abe119c3c495a116ce50a4be497270cc522560fa8e8f1d22571c9ff8db48fff00f42d380d9223e0afc2ab86cd07761b2c143932d2f32171c3ff81f51d1e3a446f08e112b8e05e47d98db48fff155c01e9799050e174436683bb0d96169c99698070f1301840fa93ff00c6160c986455783ea3664ae380f8850f00f4bcc82870aae19643288d970b82366a2abc2870c8a07d401e97990abe196432885571d223a6c3c48e428aaf00f4bcc85ab0abe17047478e3f2b8e36d401893211ae50a1e2af803d2f320a1c2ab81f5112a17042e48e8f1c7e3a54ae384650ffd2256030803d2f3216ac2af88951c7e390c23383e90f1e1e94ad3843d1c7a107c95b489583ea00f4bcc855f1f423a6c7488789ab8e170c3c48ea700621ffa2abc35906a6361c6cb85c104e2366c23382571856177462142878abe0a1c2ab8d871f42366a2abc5d707c200f4bcc85d503ea157c0308557112a022c01887892b8e3a9244ac7032ee64e923c4cfa11b71155e0fa8e411c86571c9ff8daa850f00f4bcc85c90f120a1c72385570d7e38da143c03d2f3217240fa88210abe0a1c99948218bae00f42d3803308ca571c0058de30d7e03647294287807a5e642e490a90456157c38187070c824bcc3ac93ad04a21f9c143824f06321a94bf08e5888cb00f42d380312f9203642324789807a5e642e4911f1b421afc6c482bf30051e0e23484671ba11c36bd78e9688cb36d46de86bf1b590a16261803c83eb00f43eb90a90a1a14042fd80d108b900f60f18465112a5d442bf80810ba607d4bff803d010a157c1428e65006e11141e787890e1a4a7c94b842f098e37d402e808902e63842142c465112a4d2412781f5007a5efc2af88212ff21e2438687830eb2111401b8653050a2d7c04795b916ab075cafa482183c6119444a97510b4a5ffcbfa8465112a4f9c17d8820912b07d423297ff007a157c44a86530b022d5471c805f28f21fbc12797e31cd12d560fa855f007a1194bff88950ca65fe494587dd2b6e5fb499a48959cca38fc01b858b088a19f66ed83ce83eb1194bff803d0abe07d47338e8f006e161433e8e410eff16cc32c940a8cfb07d40f186cb0d9a11941de867d1d36172c2be85a51d3a00f473380372ffe3a3c2af934907ca093c6e7865900b6022c382870725161d6431382850d763a146f1839b00165fdc0cc942c8cfb07d423297ff1d1e078c33e8e412ea2169474e8e850102174c94b84c52fcd19f60fa8e6708ca5ffc7478585007a157cae641f58efe1194bff83bd007a5efc2af86cb03c6571c2d0867d112a1844ba885cb03ea111c6da8db91b561614ae641f583c611942d097ff03ea2d54732477f88ca5efc1ac835303c61dfc7338dcb0b421894ba882711c72095c584477f88ca5ffc1de803d2f7e157c36581e3006e1dfc74785a10cfa225430897510b56172c71f8e91168f095c6b9477f807a00dc04284652ffe2d1c21797bf0abe1614974877f251619043ee8d430cfa377c322971c9a87119401e8d431c8216cc02f820705aa1a843a1800a9a8711940f197510b4a350a5a3d7bf0abe2d1a68ed29f1c81119601e80852f7e07d42af8e5f08ca10ac68e8e792b8e36c42238b469a3b07d472f8465007a021421597bf0abe1c4e2228b4688cb00f40fa8e5f006e5efc2af81e30b36347473c858b088a0f3c3c187e508ca08ac3898e7b1b66191497e47138c921832232c1f51cbe347473c8445007a00dc2af858b079e1dfc320859b07661b3436581e31d9244fc00d857d0b86171cb1d8e7f1c7639f49a082bf1c9900f6bdf81f50abe1b341ac86cb069a078c01e859b2ffe397c6c885e50e26347473c8249088a36cc73d846501da375a6d9c6cd0d9617042be894b0cbe3a0268ec1f52ffe5efc33e86611d011c4e0fa803d2ffe5efc32286570cfa39e201ec1f51a3a36440fa8e5f1cee00f473c855f0e2636c46d98e3b1f4603b46e44dd788d637226d9c1f51cbe39dc01e8e79088a5efc1a683531b663934b708e0a9b6707d46f347138ca616143e691131b6639ec1f28dc8807b07d472f97bf0abe571c33e88951b621914115803d088e51843c1928b0e261f74ac48dc91b660f94a0c8e7a9b675e4415d4d1daf7e36cc6eb8d1d1b323634ae3867d1bbe35f432285ad0575377e1de97bf0d9a1b2c0f195c70b4219f42be86450b56172c15d8db89b970ef436686cb03c6399c73485a10b9615f268ec1f503c634746e597a9077a1b3428685070a02078c7428e890b421aec97f8e8a9b970124bdf855f0a0e0d4c1ab841b0616372c6ef93852ef6))))) (q (q (q (ReplayFast.packedGroup 6 0xc941d54e539ca6245a9fcc5670af21a229f3c6a10015449609a9124a74b1464409534d877a14fc0a4956d2e914d060729335818e03d2995c0c724b14c86342924aa63f13ac72c40d1877e0eec30b80d0a5ff00ac00d837525fd4c361df83bb0a46032422c52ff818e4bf609381aea4ff585488c52438dca0eb2889d2432af109961bf826487530c941d44d3b8a4634ea803c2e3231d09961af96d104c936961a7964492c70a3c193948291db1a0447648f1aa12244237bc6f7249923b634188ec8def0d5c1a681351d1a1bdc6d288f1026a38d41dd8e7112c637a2478c1351c6a0ef474083530776065c0c681992f76396c70f82a32ef613744784da585a2066416546f79b4a0eec738858f200e444c1dd8e71026a38d402186f70aad445e35797d491e315bc2bc86af2faa23c2889c3bd1d020eec853c3fd1ce1401e09a8e350056006c14e82a7024e37a222fc3bf07823ab428740d18a46034422f4f8d8f923a9691694be9cab0e34b694e5388ea2462466c3bd07763952429c521268a23344294bfd8d3e2ff4a6f48cd919a3e342a8865f268a152c29d8e531f663a941de83bb1f1a10a4371802b0046026c0b08e89105220dc34f813120fd20a60e888289f6700f44af887912e21a7c884846b28ed3a9672c8521268a3a927c6c8cd0ade159c2f1494b8d3e255a49bc53b0999233649b8e591296244c49d803d142a476c49788cd12663b26a2392672bcd252e1de83bb084d230e764894b0c16230a764c6030c0a22d2752c93b142a00f249bce590aea159c1de85790776109c2a886e3127624dc01e8a15268a147c49986891256186434086030cb247f2745c53b099d178632285e08e8b119c2f785b70e893a26424892103a221c272cc3fb0ade159c1de8e591d12179c8e54e89877a39641dd8409234939661fd856f0ace179c1dd8e589ceb08c47b84e5988060ff48d84e07a856129a6bdc96b0d0a23f24b1c4a3054e23b2430c68122051e261cb81cc807b14844b18d7b0f1215bc2b3802b0046006c2bc83bb10c238dc26f84d906ae0d3401e86890d5e1b9c70d81b3024e0b2c19293c10316242470082e31bd521864b187890a9614ec72c478983c214843c489370aea15bc1de8639125e18a4871478983c224dc1df83c110c21e242874d7b83c20ef41df83c11c3e43a42a88d7b0a42143c430c53d10c135ee1de90e91c3e15d42b7802b00460efc2bc83c109be1364290850f0d5e14f4888863902c2442c81d84672b81258e2908e070aa20ef48748d7b03c215bc2b3802b00460efc2bc83c10a1e14ec29e886109be1abc34481612222443c81d84b50d02258a430c92f10c211a4233945e9c0f35ec73a8d7b1c0e38dc1de83bb0852109c81485e49cff147cab84e079c6e19140f08541077a0eec7038e75084e198432f90d52202429c02195b89ceb38dc0f083bf07821484287853b126a394c34f90f29c0f38dc1de90dd077e0eec1e08e0708ce1484287853b1ca6255c34f90d89c0f07841df83bb08ce24bc70385fb088a5cbc49f4e07877a0efc1dd83c10a42143c2a2853b084e394c4ab86610d3e002a6bdc1e10ace0ef42bc83bb007a381c70f8e0b1bfe35ec70a846712a61a243408e169af7010c32f865d1c2235ec7094789925e15d42b786390c5238520f0ce7f03c20ef470583ff1cea38420f0c1e1077e0f043c485450a8e143a3c4c3bd1cea1e2273fc3bb1c0e436c71b90ce9ceb0fec2b785670bcd1d16036825727f202820f0c3bd0776436c1fe90e880cb01943a241df83be07843784e63a44a511a72cc56f0ace0eec2f194429cab026c2144e538ade15e43574e378a8e15149264de786d60eb26f1c37f0741377e22490d29bb71a044a14dd1907a11d4420495b9ba224fc241895a9ba311d423e894a87a7128c1e94dcb808a589a6dec64f24fd0bce17994369b6701cc9fd4dad80b6103c0454b4780ba2d1a6d0c64125e6401c1034d4380c200d498f4d2f8b0e176a5a3c03502ee02322c8c05f0f8a1e042c84b1b86de4b4a588c3690c0a145c36a4895a8fa5b6a387c4470e1d20863318247179916462c58b1a83db1644151839f0eae07b23c4d0eb08064372269c0ed031e066c04d929f00e651bc50a93fb276e134c3c490dd21423fdc879903109860ec425a90cf1a5e43c23ffc58d2f051f0695b80cb21511e2686e8f9507c243ac3c48403272e1a9a3c4d0eb21ba184e2c392c88ba316fc202932a8abf17c49a686188aaf010c1e84465826a184a16dc41f09850a1ea6085e8850b39e42338e9a83eb105ca4b4135850a175c09a803d2152169c1dd86cd0d9613543eb930503ea4cb432c8f8d16ce3a1c2338e7483eb00f43eb85a7026a4c1414285d721520d641a981f50cb209c47c68b67162218c474341f5807a1f5c2d38135260a135414281f52f3242a4283850b0b9213347428e8b0c2e196434f8b72850b04d401e8285084610847414135807a169c14382db01b2155c09a97d7007a5e642d5855f1cee37742e085c7006639ec5a38e3a826b155c01e85a705b6036488f82bf050e5e642d590a904560eec2af86cd0d96119473e8ddd0b0600cc32c877f026a38ec3ef87e1265a1d649c38e7b050655fca69824f1b9237c417c954288cb078c01e85a72ea20b6c3e0803d2f32172c32c911f0aae078c2d3850707761404366850d25fe) (ReplayFast.packedGroup 6 0x52c43e6889c90cb15bc2b383bd0776178c21547cd8a7a1c9e290854e85371b9c013c727004e0a6c2ba8567018e4a0c30c829b0ace006c88c8247065607f2393c29b004e0db42ba8567018e4a0c30c91150536009c2ba8567018e4a0c93b92ff27aa1864b0a4725871a228a068c52b29f9009e068829b06da117c2b79047004e0e3c1109622804f15bc2bc829b06da034482386b100464a8c01383912bfe4984484868f11920a6c322822b0736117c1de91dd24260a048ba40278536008c01380eb266917fe063824281a317fc44e829b08be15bc1de857907760344063928127f24bfc7d684fb0d624c7c392974d121247cc8db91f523f23dd42c787cd0016198421396928e4b17fc44e829b25fe3eb4063928109f64f5408680d106da117c1de802b004613ac272974901f204a40af8085084a0e4433183a70bf60c3cb998dd103061c943939225245a2194a5e88f091470c94a424865aa12241214dd2830535215e2918458905b117c416846708d23e6a361c45f077a43a4233910a8bfb4a2ca5a43c18df21b5214dc5ff113a5a4c2ff889d12b6117c2ba85670d8617fc44e895b10ca19842fe842501ee0f042ba856f0af2009c1b788a30722039493b8229061e0d6c14d88a72ada1ac442b8475129e23fc6ed85292995215e42b93e71201229e2ff84e49147009c9fc836f01a617fc44e973308be15bc1de80230af203acb13974103a6374426e952b208e1abc48488c90016484c8ee846710ad219622f85750ace53722fec5750ace18841dd83bd0852109c2f285ff113a117c2fe885708ea22d44328467046644ca432c233228917f622f83bd23d617f48e6485f826a38a237bc92b115e182c49d43c1a61a17fc44e85750ace188437b885708ea22d411981350a0e140422f83bd077e0f0471784672919215e4af893f0c1622e237bc45f077a39e42fe8e9a8bff117c2ba8567077a214c37b86e30a8e151442b861b1cfe230c9268e791d36119c2ff485786da214c37b85450a8e1b8c2ba856710ae487430c4857a49a213e1ac957e8def148437b48458806103c788483d88be0ef490a846723c120b622f83bd1f2611ac87147838f06117c1de8dd71cf520a6c0b98148e03032c22c46f78dee4a0c81485750ace1874461856f0af24a4c1a9838d249a14ec35c890900151bde22f85750ace40a498686c38c42199222fc5750ade5a04361889d08be1b8cae6445f8d86227437b85210e02493409a8359069a213cb40862508be197442282451cfe217c4558917246a209693392dc88bf1b0c44e85210e02117a37bc8450ded117e9fc845e8def1bdc361889d0a421c04926884f2d0218942ba856706fe20940e89029261a153c42b862110ca5c2432f860b100a4fe47478e9d244a1aec36d4825909e1b0c01e889c8def1bdc3128825246a205c916884f0dee1b0c44e9029261a20b496e883c8e03213c37b86c3113a214c2b7802b004615e429d85450a7a058445186af007a20dc380882910491c06361889d0dee214c2a2853d0a7600ac01181611146213c2b785790d5e20dc01e85250c4a229c402837f0e0120de42f883702621a7c84c48a78d86227429e81d120524c34b8448a38d86227429e853b109e1bdc744803c90f3146c24981132a31213e37b86c3113a214c4518927109e24ec1bf84d912d625c4298869f29be206440e92850e664924a218129026621e4488853d072a072a451c6f70d862274493884f03c2074442288788def1b0c44e885309b6554c37b892712d625c443e88fc8def1bdc361889d2aa6214c26f84db122624cc470893510fb1a7c298932e8def228c43e445f8dee117a451c6c3113a14844299681077a0eec32f8e37069a4bac0cb81b290fb1b0c44e95530d1e0ef41dd88ed23920ff48ef4849a8464922422c6c3113a15d42b791db0c8520d6926834d06b204d41214833911e228c305887c8d874c342ba856f0d86190cb4980e5284a20cc9868dd103ae394cb40856f0aea1b0c32180e5261a0e5cb4994590a820ef41dd883490674c3436186250ade15d4b408643072e0394b4994590a820ef41dd81c7025220cc7298835a526197c272842690670dfc96885152bda251a361c8e508ea21a43129235103a1ccc40b922d2c76074c47283bd0056008c3619543108a213c96e94bf105a20cc06394891f5a03d427d883502be034cb3f974910911b0e312923510321bec40b922d2c760754472847f142a5a041de83bb0136233426e842b0bae197c07c86c325ba031c45388bc8d8725c4a37869f0d86548446448a7a5ba52fc4559521114d2396b1d930d0c4a15e44329479246a074c40b883d245a0dbc4a78943297e2394195926102463692b49d693127e11fc497569388ea11e4495563ba61a1894b13838b2e664b42b13c86908ea21921d4c36b0751573658d864283db08cc0f655c18b0a010c9f655b781a6517a3c4c0e50f1156261b48d7badce48d24bdc447088a3d42464c8ed1af5230e461897b1192181c4a7429b805615e48239261053524263508908aaff04d412252eba5d65e22ab8c13506b20d34122555b86c654e2915d6f9245655e2aa1d5432ab620daaa1c1d72eb951e648b81d510c951be43c81d5124d510e42796f912e150de4ab8131108150ae27290f4a63f0fec98f52dba5b60e82a12c09b01ed502ea1287c88757)) (q (ReplayFast.packedGroup 6 0x64cc0e425d8992368c12e81351c6a39c4746870d1d2e4df46fe805d2b8a08cc7518e8d0b2a5172386c4c91b46097409a8e351ce2164c0218e8d041e3abc2d7877f0cb251c472487e110064e1c263808b00ba37f2264c25d060339c409a8e350a0e0d4c3878dbf01da57a470f425d9ce209742048e9684bb39c412e840b1b4509762e28e711d1a04d471a834d06ae01d49fe93811bd20b44aec8eac841f37bc7464087810e396c107966d1d5e1af43ec8eac841f396c74b86c12f5e19b47564087841e09747408803010e3a5cbd784c51d19021e107825d1d02174c043835306ae3a349639761060d097600d820f03ca1c3472d81351c6a1b341ac86cb069a0d5c12e8e970b8e15f42cb85990b2a5cfc75697bb1d46091415182331729097672d81351c6a1c346d18035080e161c12e8dfd168e1c1495a878703e1097610783012f5d083e16a8e5b026a38d43868da3006a0d4c1ab8e49060a0c0c2658e81275a1d1c95a800d1d5a3a343c384c903e2521c2c38e96810f396c09a8e350e1a368c01a835306ae021c16a825d041e3924181815d00fe3a049d68747256a003475694870f0e5aec74b420f810e04d471a870d1b4600d436686cb0a0e0d4c03c808100fa083c10581cf1d024cf44168e97080e16c4af48b0714a6078498b482d9cb604d471a870d069a0d5c2cb85992e7e3ab4bdd82a3163109761a98357060a01f418340879cb6141c2858087010201f47408dfd04ba3abc26b82dd096a2cba12ec6cb2d09021e0438eaf04ba5a1c740425d9c9216fc0438eaf1cb604d471a870d1b4600d43658e8d0cda3ab4006873b0c8209449cd8dfd00ee13246e986b904ba172475440879c92016472d81351c6a1c346d1803501221d1c3a692b50f220034756808700ee01fc6e98e81105a513a043ce5b026a38d43868da3006a392402c80910e9a4e1c6fe8177010d20b63bd97ba8e1b396c386882d026a0d341ab87d91d5a0b2c9858b24906b1b2c1a98357060a0c0c2e197ce8fb31b2c3ec482d826a38d4365829d05465b0c75647d98b2e1a22386ce5b0e1a1e1e09a8e35053a0a8c3468eac8e1b3a5c746870d06163a042d881351c6a161c416938f1ce2010c1ff81f10e824ad43c387dd079e176c3ec843d0c8a4ecc751482d9d2e396c3608eac90530d4c1ab869525e11e0e082924f068e06ca361c2312b5d02ee00d80bb2e591a3e00d80c128a515e62bc902b1dc605bc7f845799fc63ad40b68eca8aeb15bc4d0831f133915be1908323162d159e00d85a12b29000e9ed8003262d0efe1df8449088a3d9a1dfcf71088e46ca0f0d447244e4b7a01ec32722b1006e00d803d077e2272011c30f1e79006e2ba837f007a2274347882900464b3c00d955d01a620b44a5401b80361a7c4384027896a437200dc01b007a4d34013868f003615bc2b385790d5e1ba43449111221e24244b188c8807b1a3c361803d03c224ea347c01b0ade15e43c1885309b61484aa9868f0d5e20d4a3e853d121249344648eaa906b1e0c3618a15106a4c344a1847312a520d63c186c3142a006c42984db106a4c344a3847312ad20d641a85390aea0df43c186c3142a006caa984930d3e537c9978819250a12dc1f188e8906b1e0c429801b2aa6136c2ba886d10e221f442d48338d3e4cba3c1c783113920a600d84dd11991e0e986888f08ea22422bac5750f061b0e361801a8f072274013930d1ca515d62ba8783113915d601389131cb2006c26d85748f07009c986891708fe244a393c0e52acd1bde3d687988d87137c4294575804e248400d856f0af2554c35788dd0d1e247434f86851d5638dc90b445f8d02146c40943bfa61a5a4a1dec35f063a0e821ddc63125a10a6eaae825925a10a1629f878880474c34b99401b8036009c011889d050a244c41c81d72bea24ea142d31f0047006c01188530a8a117c814930d1c6e0d4c1a6829b102a0a141dd80ed039a1b0a142c5750ace188422f83bd125e1bdc14243bb877a0eec414402390a6006c290946a8037008c00d872710a6109422f866708be214c71b835305360efc9ae86c38f06229a1dfc8530a8a151c212845f0aea159c1df83bb01da198c41a928d0c410a6e22f83bd007a382c70a846712bd008e01386e700461c9c01e86c312bd008e393885309b20a6c01587cd0a42229c011924c8e4f228c44e8833004e21a200dc01b113a1c9c419d30d004e37440eb8e528e4f0ef41dd872721b643a477a803708be442c1fd95a08e4f228c00dc85309b220cc41b801b0e4e008e013856f0af214f43578023107a1a7c744402b8a02141c2a7401b8ace15e434488530056006c2a38e3706ae0d3409a82cb024e06ca41bc5670af21a244298027123221044a9895f06461a0472b8e37234520ce0138567077a15e41dd8337066a0a3c432842b085220dc33088a309b2151473f868911560e540e58e3702520d3409a884f05a20434419891912ae254c4af837f2bda1a0440948ab8ade15e43578e7f08be3ecc8148e37114e20ce22f83bd10660a12453c02711562462451c0270dd120de1dd83bd0852009c19a88a3106e136444e954310d31b0c48c95f512bd20de013833507760ef421488a3106e008e015802302c240ec361943710d120de015802302c2009c2b785791d121abc41b88a7115721040e88868914f1a7c41e48a3aada) (q (ReplayFast.packedGroup 6 0x389432c92090e1902e609a8e250b0e196405c8d8d081e00d43bf92090e1a38e205cc359069a04d430482430cb202e473487451c7203b4c008dc68e8b006c02283570a1607946d98073228e042ca7d40b980360d641a6813504860114285865d0c7e1d142e692cb1b6601cc05c94a88e8b38e409a8e250b0e0d641a9824f04de0adc72f97ab2f09182632c86091b1a2bdcbd587450cba2c023a2d29f1cd204d47128e3904ae60043618dc701da36ba304c1351c4a103c01a8bcd0f76197495a8e690fba16b469744c9810e04d41ac834d048a13247128e6704662bdc30485611cca103cbd583f51b19182673286cb0e8a182444f4745826a3894733823306b20d341228af68c135eacbda8def0d7639b2264c5010a1a115c043813509921d142d4878700361e3432a81350d9a1b2c22284091a46182449486631c6215f42e486bb1c651e3600d813506b20d3412286cd0d9638ac11984450cae2f0c5ec88b107fa198cbee857c8f0f006c280850d08ae04d41ac834d048a1b3436585ab0afa1e1c7158233088a22c23c3c409088a24a23a2c087099214042868457026a0d641a682450f0e1d142d785b3081211145e182331c66564c71047878cf604d41ac834d048a021c187850706a638ac11984450cae2f0c5ec83fd0cc61b2473b8625056e1fe40e69225246a29aa3a2c4090e891d3e022809c8e8b19542c58609088a04d49f6804128423752304c6550b16010c1199444899304d47168e8f0cb2010c2c9840909921824a3887dd256a4f62304c5af0b66002cac98e408993006c74781350d9a1b2c2d48e9d099216ac2d9857d03ca3902264c1351c5a164c02194710fba4a2c95a85570d0a07c2043c01b003204d436683590d960d342838353010e07942e393ab0afa41142cc824509921824bbd8e13026a37fc34dc23315ed182603c869b0c12605c386d29f1cbd1a6e1fe840b00f2182494f8d908c130d3428093fb01da06da2f7c2351b51132604380190bd20d6432f835304ea55f403980f68413294c58381e11691021e00c86cd06b20d4c04382090b8a0adc32f92ec841317141049045277e1fb4162c35906a609c409a834d048a0b1474384c908163652264caf710be08ccbd28e40841337bc1ab835326fa0c342e2813506b20d349df90452702179cb1182450afe083c7178e211c5a38cc6f68e251c62095c2dc85ef00d20ecc104420f8a02143422b835706a60c341078e471c8238e411984450d422ea2107c4c9041e01a4171800b1d4e08ccbec420f9bf2083c6fb44c9960a2bcc12b8300858b04d471c8e671b1a389473482333009021e00c813506b20d341a9808705da13242f486450cbe198413882450d360774304870d1c7239a4162825716151c363a2870d1c820ff4233823317891d1618083fd15ed1c3612b83fd160d18260cd8135069a0d4c1ab93a9271e50c4168830d0665077609a8359069a09141a98271076a38bc7108e2d1c6616dc23381dd04ae17bc5c38c450c661a5c30487d48d3704d41ac834d048a0d4c138869b080a2c1c5a48af70c620c0234dcd871b361d146cc44c98032021c17e82ec87ff0ffc3188629189d0ffe61f862b1ac50fb6c0697c318550bf62858507099a04d41ac834d06a617a432f866104e2091471e82fd0602095c5838b0b07c62c32180c1351c5e08cc74d42fd95f62bdc1f18afc85db38ec09a8e2706b20d341a985e90cbe19841388e7b048a39e4107c25704662bba043c13506b214341a685070a02142c2e1966d05da0bf426780871c4e4114a3d8457048a39e472f844504662be2043c2ed096259b417e82d50b86021c10785bf00da4eb43a6879107da17a4a3d865f07fa0b162338e68841f10141fe8d87271638e2043c50706a65deca318e0080330b141078e9700323a0404385070a160c042e1966d05da0bf426484ce86030b1400c8e810a0e142c18084cd09ae429ca1884051b450c0600c8e81041e3a5c16283011d5e0ffc746835306ae1a84597830d0b8e1326a3d90a687ff3a34043819309cd0c061078e9709625f54176c6cb0b861aba162c2c509620bb472494112fa90bb61078e97058a0bb475485c109621b2c88b42ed8c4a08041ac835304e25e92162c20f1d2e00647408087169a0bb475485b706021e4c3a782c522563922162c5070a160b12180c7e707d6392403593ab1bf90bb600d8b4d041e3a5c00c8e81010e04d471a86cd0d96141c28585c1110e2d4c9c0857d1d5a15fc2cc8e7104ba1e343f38e49058b4eacac984d684bb010c94592b50aae1a1c0f8420f9d1a00647408403010e083cac98e49026a38d42c380191d020b142e4959b1d51083e00c8e81041e368c2038eaf04ba392417682d52fa10bb600c8e81080e04d471a80350b62161c17697d10d4a0c04acb92f525dd0c0611585d73032101c09a8e35006a16c42c383b503b61a9434d95970f1a1e4495a93c30fc207c43008d2f053a3a8c322929c85db1a84662425d80323a0400d84070b6204d471a85d70d96097469798190c9e195475482ed1d45097620381351c6a018401a940e841f3abc10783010bae1c32107c0191d02175c1ff870d1ce1006600d86cd0d9609741078e970b8a16642be801927bd083e12e8e8d041e3abc2eb84c9081e368c386d38f303113262838353303a3a3426484c709cd1326043850706a6) (ReplayFast.packedGroup 6 0x2f140ab85612aae18c45d3864317921ae43548ea684130a0404380b904ba12540ed835906a62854104824f04e209bc31280d3056e0c041198e8f1cf239042c386592f090c06a2f8a688413021c05c825d092a073c140804b03b619fc104830107da0954a048b83046639e21f6ce3f1c76196403384691f110c06956860f0b96198c18083ed1c8508266e68dc50c12082233fca150a1a1404076845d09922f0c70984491b4d082650a8dcd1b8a373c6e485870cb208cc036943314d207845e241cf850209741ac850706a601cc038806f2ef6073c13782088503006404380b904ba19fc03a80730de612541ac807306a601bc13780750096076c36682810c8615849ef467f8cfe09722fec45d07b10a061ac83530cc609c4373839b050217f418042819d1e39dc74882330cae0a02379ce3f080638ea33fc34d0a024fec0d9460f9d1e195c1198e3f06b20d4c6e6826f04aa2e34a1e86628c1350f4180c6630cb218245c68c43060208cc2358dce8c13143428385010a16095495c45fd81da1964286850108ba13245ec8b8d04ae3a6c2248db8892b076c09a850d0a0e14042858e2b092a52347148def271e38cc35d8e30892b04d42018e2d0b024b243ed92f30d4e370c24a858d81da132224ac1351c5a143428080ed08ba36a42248bc284bb02e40ed8087003204d412e84950c1216347158d85081e2bda2c6c5fd0b1918362d88d2e8b1b3a3c6cb8e770b1a10146a14609892a076c366859f278a186c32e85fd1b2e36d473b93ff1d2117f69888af6892b076c09a86cd092a167c9e2861b0c8a19742fe8d851c4e36a49ff8e2e8bfb08c46da8d7d241236c224ac1350bde12547168e8f1cf216f632c9208892b006c2f784c900a204d411986571c56389c2078581259216c403095870fb61f840318f8900664e1c18084691baa023c6e180a5092a38844438da104a637b224ac6cd0b9a09ac321425d8172021c00c813504ba12542f785bd1c5608cc74745ef826a36141198d988b7b006404380b904ba125409a840f0b7a38b42c380350efe34722dec40f0cb204d42c08233253e38845a897810cc60adc6e14495892a076c12e86590b7a0adc3318b008b7b12540ed825d0b7a4a7c6bf835906a609bca518d868b7b19642078bcd0cc613a615b80f6892b125412e81350d9a38ac7478d970cae163401a92ef0e7e1f943ac8283049e504c21e860d2f3a3a4224ac25d03b61434280845d099212547478db50cae11245ec959f0cc5125612e84c90a02143422e81db026a12546cc8d7d08922be224ac659081e1252264c135099217bc71644c9846608c46db4495ab3e208212ec1db0d9a1b2c2cf93c50c361884322865d0c1e09741ac835304e2125409a8d871c42390c8828daa892b04d42d98495099236147178da9081e095c0188d728993161c118878d1af9125657b8aef081e095c6cd425d826a38ac6cb8db51d2238fc118957a83b704d41ac834d04864f1442740b9810e04d405c8e2b1cca164c0ed822b04ba365c20595c51a86017c73b929f1c7d09761ac834d026a090c1158e2b0b26010c3a28e3f25de1cec320849504ba39da24ad2f307fa513c0768dcc84bb03b46e684950b7a3a0c6f78e9483b7021c05c8e650992076c1fe840b1cee365c03a834d255a0904ac741db810e02e473284c900323a0c366850706a6384450a961103b61914328861b24da3a420edc3530a0e3844bbd95e9142a04d4715870f1b6a010c2748e9103b6097421e85fd0f4513a632e878917e909760ed843d091e569c2a084e91ced076eac780ed2ec2365cad08e76817313240438019026a0d64286834d0a0202e430481db0cba097422c95a484bb03b444541db8812076c3c9850706a6097470a41db83b616b42048659026a0aec6d481350a0e0d4c6ff825d81da57a20edc5ad0812161432c86cd0a0e0d4c38795c11a5e10f43ee87db256a574c11586210b3a1c3407695e91c2e010c95a81f12516155c0ed83b304ba19fc696862d0de51c362c28043256a07c494585570d0a36ea304c019010e132405c84090b0a196409a83590a1a0d34280860908b2090c30f865d0e1a00dc3bf87930b5a568415d8db1253e36aa3c9c1351c5e1c3c6dc470d8f26366a304c019010e132405c84090cb21b34304870d0f264c046cd4793826a361402185850d9a16b4a0c95c10fba10f494592b50aae574c0f8822b0c4216743428d9e8e1b006404384c90172182420481350a1a141c280850b006e1c343c9865d1c5e5064ad087e1291a4e1c2e9808b10be0174bb08dec8f27102409a86cd0a0e37fc50a878926720fb4717470d8032182420486590d9a48243868793267209ac07b4793a53e34ac73d846b07da37240728a151c151c3600d8659241200dc0f284090b0a197438694190fba1f8494592b5270e155c0f88dad011e022c089805d253e37246f88ddd014a0134129470da53e39ea304c4090cb204d41ac83530c1238846c38b512412197471d927d1c85182620485850cb204d41ac835316a219741388b0704ae38bc6cd80430efd02e632c81351c4a161c05c82311b5e182471c870d1b1a1e362078787806a1dfa386ce39026a38942c3870d2f0203b46e3470daf565ed403a8def1cda1aec735943b2559182609a8e25017208c46d786091b1a0114039809d03365ed42694609826a)))) (q (q (ReplayFast.packedGroup 6 0xb600d802c83fb102cb4441ed8b66017c01a81ed040e07f418d808c83fb161c7d8870483db017c2c380350e8e1d3495a938703e20c8404641cf8806519c353408780a6449a00cc04903f90036043800d04ba00640e781ec848b063439c41cf839e5eb40e7835306ae0c0c3a1824505020b242048e6c8593102414097b0848b073c1a9835706061d0cbc641cf86ae4c442eb81cf271e1b2c1a9943106065e349d086b083db09140f680870032141c1a983571c02380c0e682c914a620741c585390e6606fc09484d28593021c00c824503da141c1a98e011c06073441495f914a509160f68087001a006409a824516a60b245a785170a56150c3e392251c02360c6ff8e0300be161c41492cf2eaa1b6419c94330c8e0a92164c0870032034c0f6825d0a0e0d4c7008e03105251dc70d8a53112a1d9c0e542a58a2e14ac1e04245810e097409a83590d960d341ab806f27fa0b2458c82a50d161674122858d15ed07b6443850706a62854b3c977b069a14040d981b502021a3a00cd29f003217bc00c81ed010e003412e929f0a0e0d4c17e977b0bfa183a33fc67f0c25183e09a8e0b1bfe38546f5858700d6018a2fec1ed0c1d0bf630797ef253e0bf4076957485fb0bf428383532bd217f470a467f8fba4ad49e545fd8a0e0d4caf4864f0bfa19fc70545fd826a34bc2fe467f8a0e0d4caf487db25e64fc46e045fd9c461afc719450baada139a00cc1ed0032021c00685fd0bae4a7c0e797b90096142c307c6cd111117f6006929f262107b6006929f03da4c440f6929f0bdf0034043813516a6006412e97b90c8a0d341a983a70dd22cdc2f789a30646388c72692091b1117be1bf84db16962d34b6495e683db0064043825d001a5ee4322929f069a0d4c0f683a70dd21504127813523b628547058dff0d8644e46d380ed1b8107b62eb929f039e012cbdc81ed04d6142ea78866283db4a7c28583530bae073c9c797b90c8a0d6413a865d080604d47268e271cfa07b473c450b8806382a267c4930997146ca8c445780960f6217ec5af0b5a3a9a162c717060e0842151ce631009097612e800d010e0a8c36585070a161fdcbc542a3a53e097600682a304ba003415182c48597499cafc42c5826a36547148e3d0b0e1e1a151ce0f010e0b149f28353069a0e9c151839f1c9d0a8e09a8357069a0b241518b16858b0d4c1a683a70a0e0d5c18181cb1c1e0b147278e3d05b237ca162c5070a022c9c52781d50a962cc2151c68d054907768ab84ce816b02d40ee8b970c062e820eec60b0c0a322a05acc8d1746181c654400d801a021c00c813506b21434365834d0a02077416596c3058a5ee43308245016a0bf415293a908ae132c2f7840b1c960a8c73545ef96a62bdc34182331d39132e09a8e251c5a102c38942fd826a0d641a6824516322bc4205840505fa08cc71293bf1c4d0bf673393bf1cf102d609a8d891b0a17bc05a8d9e858b006404382fd0b3216542f4865f09964a7c16244cb826a0d641a682452f6e04d4742869b1c510bf600d86cd0d960bf2165c135069a0d5c16542fd899659bc2be85c70b865e9c17e9604899715c42f341dd801a021c09a834d06ae0774165c7d90595077600c8087001a0d3428081dd00e217f49fe81b283bb00640438353069a0e9c26581dd09931664176c04b27bd077600c8353010e0d341d386e70fda0bb42e185c703b90bb600c80870c1e0d4c1a683a70dce198432f87ed0d9604d41ac824526da1ba41ab82ed06060c1c039957d0d2a1abc13a84db01da13244da8ba317362e4c19191c285db59b4b2f81dc841f0c5cb2c41dd8cbe0d641a98271026a0d3433082450c8a0bb410781dc8c1f0d4c1a683a7026a0d6436585070a160a74b6182a50bfa4ea40ed81970dce20d432f86612cda09c412286090c1e01d403784d7041e04ea307d3fd0549182602386b68bfb0d4c1a683a70997141c280979e854b04d42658e231c620a946ea44cba61e0a8c1538dd88123165404843ed95ae0da453541db80e64ff205cc5c72cbd0246330861a801b021c00681351c56394428383530172399404883ed16320a840ed8de087db02e47328091001a04d41a6850706a60d5c16481dba7ca5fea05cc1351ca20d341ab81db1fa602e20edc1351c560a8c1508e9305ae3782048c0910786073a048c00d026a38ac728834d06a60d5c0ed8091054237849f28df5253e38441d38e3f0606604a0edc075026a39441a6835306ae0b2402393e5013a37d4930929f1c2238fcb3d981281231b2c1a98357253e132c71f8e5106a60d5c74a83051629003609a8e2b1ca20d341ab8d97006a18241658e930546003458c873b0c82024405c929f25d502e609a8e2b03b62bc4119823107d902466cb8e511c7e017c0488e950bfa02e2304cd971ca2183c304929f1c7e17f44148e948c1f39441a683530c1e38441d3839f166d183e14092ea8c13102c1408e648bfb1b2c1a983570997132c2e783030d61134e1819468892b4e9c3c087c487db36d49e28e8e8603017cbb842818d96505212ec40f1b290826b868774839f5eacc0740b9a622365c2028e76810f02e404393c52ae9021e05c825d0096021c28685010502073c1808209013a134c2fe43018a0e0d4c0e6801b0096076c366850d0d96141c1a9850101ca03b406e845d0992072c1ed88ad1706) (q (ReplayFast.packedGroup 6 0x43ca102d7270015035e360910c8143035c87380a11de6081486c95e121fa19641418f9d0e22442412b80ed0d863d52141c0a11de6035c873820521b2578487e8659082e0954a0f86c30e923d543ac93c5050608cc0054205840a3e740508ef30c761c3c2f0463b81ae439c0508ef300ea0fec20492b321f9132681c934b21e508160508ef301ae439c03a8fa327d243f2050c0a121b2102c10290fd014243642c9805f124219f4ae29109087a111411593f50015081605090d90b2600d4206877e814300d402f80d721ce081487e858709920284a0f91091f3a0adc1fd877e899300d43a38641256a249c9e587ff07f63d549e2800a840b43cc06b90e7082a16642e28035280a5d847ff903929a605bc3829407256a44249dc87ff0cb6002a06bc0d7040a1014779420581ae0814180c3fd21b1081606b83fb09921e1a06bc20501ae3bca102c0350f0e16fc0368fa122120c042e087050e064ad432087ff040a18ec0054787a1fa161c494892b0f0e3bca495c0d71253100c87e4927806a1c0c045473b8c8203b4a0f8f9c81af16fca048f9d01ae43f449385e081af50247ce80d70bc303b47aa40d79f4244242df806d03d602c4387823121b2108c2f080d70e761904102824f0c7a091c5e6865f2221035e01d85c10ffe035c005910d0cb648da2f0c5bf124e43f42e0870f21b216642f049278cb244f2490c301265223f224ac49527123d543c08ffe923b107c21290d91de611142c5803700c2561248cc01307e5245e28b86830ffa49ea3b3c1c9038e13ec3b34913857e4a42488c40b011d159e17c82ef02150a061c99577044209bc10582810acd23964729578921b447c22d424d89b6065c12686ae85030e4c110826f25361b2c3669571050218549364909863e2372482d4d129b508ee09a823a810f04d404343d380820f4a3e2c05f0f89240618996d6873b04d41ce48ff826a449a47ec05f0141076e21281da8d4f100c35348f98a725d9206dc35101b523de09a91408153114405440198b360062478c31526ed23b6b3c963284975ca4125470d86e61c32474c1d52ab90d661b296e281b70d6406d4297852e19e2472cf3d0ee5238628b851316dd237696d85428f771eec3e348c5862a231246bc0cb2ca123360f381e30bff0dd42ff48a7914e55e2464c1e503ce09c413786252b6d23161459350918757ecade48bd80764b9c97748b9a1aa111488048b589be4d12457d711115d22c6188828b2dd922be7c782571f3522b61c9830c839f11a40e748ab8a7a072a453c773245248942bb489f8a2e07541b1831f222649ea444d2892e41221e26c85508edf22247a8823504663d1a358c28b2db115deade96ad246907a6916954a837b14b40afc5170a8500a60f281e7072e229a010c57b0aee0e342b886b10ede06f41c7839106ee0794010802903d20cac0af88510a7221fc41386a1025e414c12a82572a5907a60f18577068e07a40de476f8aee0e3444141bd8aee0e3444181bd0aee0e3c1c8887f10a221ec44081a70a720da43b748758a2e5d6a0dec577072221d42bb838f11ae221c0d38577071a0ddc0de88f8912718c406a9530837b23140de890c910f15dc1c6890d102e14e42bb837723dd1dbe10e876e8aef15a42bd8887069a224c345887b113e0eb43728645111600341fd857703ca078c7188e45046208cc6dd8e9d2e56024421e84551d2639ac2d995c0913f221c1a683ad10f6224c2b488870aee1b8c30d88ab113e195c4bb48ab8ad215ec345888b1d39227e2b4857b0d16078c302889f046638c2449c8871f5a0d34b39830f1142224c43d888306d25a52453c0e504dd228e89082311ebd227e47b868312ed059e0b38f0502f63aea0b3c16702f2402a44ec89d02e605e47f3489d9d7605b4768489582fe05cc82d48918a3e3dca447c53302621f92445c8810d062282444c23504624292443c36f24b921c677784671dcd159e1c9822104ea0dd41ad8295052e134c2b3486d8b8a506a434c54110d228c4514486988fa120c510486584ea5aac307485f82720c5435283832475216ead981be906b00740098834859b0a3c19382cc90a7146c3ad484f82620ae2420c39701ca071a41ec3c50a3212ba41cc4a7021a582241bc685102520d629e834301c20722416c43f0ed520a61b4860b054920861b78521102a20840d946d98a4e1cfa231c46308ce1d6c40b86d890435ddc3c096008fef14ac28986f9297d159e110826f24b2159c121472b830e1cac1d047ed8a7a4d7400d81ca8fcb07441be87d9ac5606fa3eac32306c6074491547bba4524b7a3c9c37f259d1e36341831f2ed108fe09892d8847708ec11f835a843300d420282188cfb00dc205867c8f030294026801a8efb07343b3c3470369155e01f928b256a572c2ab474580f60fca3a1d41f2652110a39fc5130a851ce6249852709711c5e28f854e8be705040a580ba815317cc054843a84a71014047401b8036094a389c01b2c711c3600d974a8de7006cbb146b98036592a34dc01b2e0919d600d962c8c8f006cb1a46358036590a0abc01b02ad0d0e00d83428c23006c3be460f803658da06dc01b01b517f600d9594817b006c05e45ef803618422c6c01b0c6915f600d955689a7006ca7d43c1803654121abc01b0ce90bf600d94388593006c9a1428180364cb212ec01b0af9) (ReplayFast.packedGroup 6 0x3ffc313910d27ee1f147aa4057800e42e402f800321b200dc70c80112156016c02b87470e9a4a2c9c38791011a43cc0b5817d02ee3ffc81c810126fa4abc873910d0fce4cec2c7852f079e4afc2188519093e212202dc0030816436202bc0072172017c00190d9006e560c02b90e700b640e49be90f280b7001c85c805f0006436401b82d92736156c10185b9079e093c884863d088a002a02bc0072172017c00190d9006e4c5400390b904a2093c3df87e72676015c005863d2ce1015e297800321b200dc70c858b2d820f3c24987b68023015c003c0071de6000c86c80111ffe102c02d90c9068a42ac03e80790e3a23fa03ec00701ed016e0038ef3275640e402e800321b2102c02d80111ffe01042e380890e0a4a2c313910d270201f47aa93f7215607f400590f3276a106488495a121cd01f600190d9274e42ac15f868c80b7001c77980111ffe05f40b790c9275640e2003c05b01ea016c7aa88f7215601cc1f291090462000c86c8651000e035a02dc04500e601f402d80d7a7d2439a02dc07321e61094bc9809d11ee42ac0088fff0b8e068402d84252702443203ec07300fa0644879407d808a027421290f280b7000c86c83fd2ba90046008800321b200dc205805b2072017403e90ab046e50a4864910d02ee163c044870525160f3c22284470016571c7aa407d80b640e402e800321b2102c01b85c701161c1494581fd00164114888405b80b612c42e3807d01ae4a5c87340d780fa021c85593ab2192000c86c840b03ca018424a80d71f3900460088ef281af034c9d7405b802203dc02d80111de60f94884800321b200dc20595a10739016e02d90e7083243ca02dc0111de6018402d807907ca021c88490ab0b6e086202dc01107f63e7477980610006436401b84692fe2022a008c1db21e5000e00180d700b60044779842121e50046001801101af43f49d490f2813f16641ef40118022035c3eb90aa8023004485c809f21ce016c1fd800307aa035c855820501b201e403e90c91f3a40e4353878b2b85035e04f85bd21cd004606b80110006028485582bd243a4d8206bc7d700c70284855401180b60fec864800300c63d5406b803100b60fec04f90e700c20044855820500f201f47ce903902ee110a031c05b07f6000c0f6809f00c507b686480d7a17207b4855942901ad018e87390c900c6081403e821080c7439c03191090b6242ac01a83e5050e3e72102c09f21ce079400185a701b243240319109040a3d540189587001617f4360910d0b460b1c338823b0c2e09a431f4205a1ce0814108d03902ee16c402d83fb2e4e002cad58252840b000c02a8101005a43cc0c686230fad018e030806327fe1604102409f8cfa016e00182d7221a1b0416d90c900b63bcc05090b9013e101c1ce409f80060b5c6f2910c80b7000c6d98057814242e201cd29f2171000e01c90ab0b4e000c98290f2800700e485582831ffe3bcc019800300ae439cbed8ef32172017c87e877f0b02022c00587030c825194a399109049e172c02d40579de6000c85c828321fa3ffc01984071f421dfc88485830b02443400582b32221000e0018f9d07b60a0c87e8fff006600e4855840f2b42439cbe390f2807f00cc20795a129a6023c873903902fa1ecc864403980063e7414190fd1ffe00e401f800b00ae1f7495a93cb2e4e3d5202bd0fd013e028485c90fd0ba6084402b85d304d6016e2f88642807f3bcc05090b921fa00fc32a87ff256a1f7402d90e70ba6084469785ad07b70f94884421187f60b4a02dc4070c1900e605090b921fa00e495a87dd00b6027e30990e680b701e489d4039a7961782001c28321fa000c85585870072016c779841721ce1a9c9cb92c880b700e41fd800321560a0c87e805b0022027c102c2051ea9015e88485ad0c9e34ba01cc0032156028485c828321fa3ffc01f8039049e0964884805700164c94779809f850643f400190ab1ffe00fc3ff8741270e195405090b929a6482481c90e71fb643ca02bc0032156028485c828321fa3ffc01f803904b244242e6824f0b0e167c9e28f55013e08c445e843d07b6004c10a403980ae3bcc02d803900164f147aa86c300220844327840700264424a1e90e680af012c10880571ea90e7694f90e68423161c04f86c3046222f432a843d28b6002a02bd3c5001600e632a87ff046656b2001c28321fa3ffc0018001007200cc7aa8ef30422169c02b80d300e61194ae3912521ce002c2e6910908de578c31d87f107f61e44a3a40038b4e015c069828321fa000c779839d00e6119489290e70b9a019c884846f0c760feca3a87c30f1e3d54a0195c72bc6002a31dc7c101e90e760018ef3050643f4108d0b9283e1d343c898110739000e2d38057050643f47ff844302fa05bc8649039000642e4a0f874d270e4ccc1fd93de80070be43d9807d04224f04873824f0b561734203800308de4422221c63b0886439c33ec41321e5110e221870325e61a9a31dc4430e064bcc3a190b9253e0e7635390e685b7130c85542838506107c879428385060b6c2cc944085b742e405090ab01ee03d421187c0850f1014ae74283850601e485c80a121560b6c8794283850642ac02b90f3083e4adc1ce92bd21ce44fcb6582870b8251ea143c3712172442431d8221050d18ee12b846716150a0e05090b92b1a))) (q (ReplayFast.packedGroup 6 0x3b244b045378c2214dc43b837f0c761364323886e8cfb0dfc3234671821a044cb0488fa80531acc014464787720ed434f94df0a625a8231dc6110a6e4d6c2c8886a8bdf1d6c2f7463589e61ed425c46118c1a14dc308834510ed184629b860d07660edc308852120524a0494188550162218c28e8627a5ba182c309c80d0f361132308c3450c19183e73187a88c1b0ecc1dc891b205222a4492851b06d21a04984938c8be71ed43d584a689df14e41c584ef2be1173629981a707720edc42985cc837f069c1dc83b7037d13be398928509dd17be40b94de8bc30d8cabc45cd8f6a13ba2dec32324a5152628f8548845f0ecc1dc83b70a361a0411745b98ed65a5a0dfd49b037d14de2dc858312de14ec29b45b98b0616942d9c521002116960d389610a7215c22d1c5250a7615c44b0459187660ee4340851b2612579a2c6c3632cae1af4abc45378a6e4d4a274c75b09d114de26c84df0a6e160c42345718a3615c22c1c53307720ed434f8583096d15f6333842501ed14de26c85370f5615f429984ef0b074a1440c95028afb0ecc1dc896112de15ee340851b094914de26c87b50a6e13b427789610a3625ba29bc4d90af614dc29989548af71ed40d384ef12c225bc2b8c3b307720edc3408569a5ca1db2277c3b9076a04c425c44e98f6a13a2255c4ab09de12ba11cc2390561156e147947f05a1155e9149225118513ce1db83b90eb513a634f84b689a752fc265880f09e61ec439f44c986ea4caa24fc31906360c544f0449586c6584cb2b40d786865294057408d811a035a237c11b0685119629e844382ae072a203c517285e5422200c7830a1d0f6e3148cba804300843c043b1804220d21cec0210be50d5e01087ec868b0084410434380421a3a05dc0210175006e010801a8603008438942fd804259ba16dc0210e190b5e01086f2858f008434d42bf8042586a15dc0210c8d0ace010863482af00840ab428780420d0a141c0210c2109a6010860e84bb00842f742538042163210cc0210af9084601084d2817b008405e420580420d5a101c02105f907f6010825c805b008401641fb83a65daa0f9c23b03f507b603493b083cf147c2a58505019253cc44841e5835e06c41a381e389f6072a050c0c901f100a635280028043008401481e703c60792014c8a110a200a401088848053233443d8363005209e443f88c9068e0e4c12088832eae2232014c5710ad2079c2bd81e301420084442802910a2074429088272aa617fc440887b11421a2c4458b29112e1abca81869f102e456c9168233246100a601081ed10f6221413c802910fd07b681480a183da008405041ed83ce078c01081e5910a00a42ff81e48043233401041e590f609e443f41db86e6090206bc97b1e950286442885103aa226a046c97b1bbd0226350800281031a7c0014063abce2014912951080af4dfca81403fa2fe10248ce403986c6083a017c6670be219a2008c4d926e1001e0f986b88007001c87e800321b2102401c90b900223bcc00190d9006e00fc3f093870fd23e7403c802f000e10ac21785d300ad01769de81ca807f001c87e865921e600e485c800721fa000c86c9419221217340088ef3006e16142ed85b121ce020401f808b0e0a4a2ca308f5501ee02042e6826b03de029494b956d01d5015e045803f80ba4a5c263903880730044779800321b200dc00390fd0b0a1dfa008c02f000e43f400885b10071004600390fd0cb200bc00190d9000e43f42c285db0fb64bcc15d8f5521e6106c87386a7002100e6873841b21e500be01c8ef30006436400390fd006e015c94595c9088e3d54a57800b011200bc87397e90b0a023488485ad0bb61f6c3f08641270e36b47ce807b014a018c85581e303fe18d4a328fff007e42e2031d2b50006436400390fd0b0a07c434280632219023601c802f09d2439a044c0070cb243f2017c00721fa000c86c80391de6161487992c90b6201843ed87e125e64e1cacb802f096201f60b584e680af1f74382800321b200e47798037000e43f42c294190fd244247ce82b72592439a01cc00321b2001c87e85850072439c02b87dd2591015e00190d921e6015c85c807327fa3ffc00390fd0b0a4a2c95a8627221a01f4864819b0762268c2ab90aa80fb01cc00390fd25c642ac02485a528764492031d28b256a52d4ae9843d04564c0a01cc0570071016e14a954880af015c873800721fa16cc00190d90b0a4b2432c87db05761cec7aa405780b6015c7ce405b800643640038fa321f9015e00390fd000643642c282b722121fbc03484c8802303b47ce4007800e42e4031801100ae3bcc00190d90b3601247d790e721e6109403e8fff00b6066c1d8809d0bce443403785c10c4e3e7488d910880b7015c77990f3274640e42128011000e016c85c407d80ae3bcc87993a3207210940088007217208dc02dd0c9061251a2008c3fb002242ac2cd805b2efa439a02dc0030601015e00390b90006436402b840121ce43cc05090ab0b36517202bc0072172018c02d903900ae432400390b900be000c86c8037046e3ffc0b7808d0e0a1c0c94586410c4e23f4886910927ee4ed47aa85910015016e879800721724df4873805b002242ac2cd88fd221217049da85e7123a002a02dc0072172018c3a693870e8e4a2c00390b900ae432400190d9046e) (q (ReplayFast.packedGroup 6 0x182c22687990f5a15ea382c2870d1d1bf623a895c8def144c28a89408d830ecc1db88a909c6245233ed545120515a600289650ad223d2323c245000a148c94180c9248234ec067811b05a219f443989750c8e259447a81a70ad119f608686c1099619f2168c1b5068e1b5c0e3877d028a0b4414346d781c21b5a379d56709d21b5e06e802c89970ee443584cb10b119f633e89248d83149c08681a70d8217ce2f989688d83069c28b833d123615a446d46a7800a3eac34dc8f512ca19d628d81be8c8f001429789588ad30ecc1dc83b70a361a1c2b445f387660ee41db8513001d091612280051096191c28b884c89d30384ab0433d87720edc0d381d52009092e29383b9076a5bec125928506825532175c3b9076e150c2f987c7067a1daa122c2eb048a13a433e891a8c77145c444927a8c6b0d7c18e85f387720edc46e8341200913a694189410a2a191a271c60b0899135634f863485d70914002896485a3141406b4245800a0bac26a8873048a0014271894912ea146c27484fb0a020b442d1c1bf11e90b463eb83b307720dccb98973b269e168c3d484a7021a0b440d7834f06aa02dcb3c86748b4714c425883b9076a1e7c31d84b90b4605cc35344e98a3600141d983b9076e522445f860b0dae23d41b99609036a043405884a70dee1132271c00512ea09041b9887911e9091600284d5096213a4271869b0be614c41d983b90c7609143d484a702da433a34dc4b10d35138e00283b3076a398472e8d8b0836138a274c00509aa13a42f9c51b12e913a629884b109d2168c1d983b9076a05cc0bc85f3097113a629883b3077218ec12287a90de51356258800507660ed427484d51cc23974271841b0d82362a26ac4e9096200141da86fd09c639cc26a8d930d831b042d146fd89d2144c29883b50d4e1b042a183b307720ed43e387c90f3e1eac25c86f382de129a360c51307660ee41da817302f217cc39c46a78d4e39cc2108d8e8d4f104c20b8d9289d3144c27444d580ea5d3c26a469b800a13922d1c00507660ed47068e090b463812347c39103c651b2308c47510cd17360868d3a8b47104c2714591800a1644491458d8f921eac2bd44ef8226168a175c5cd000a13bc0e98974800b0014175851b0a3216344a685a581923a82175c58d05d6191c4b785a50c21191e27483410c8d18ee1dc83b70a621daa125c3b9076a092a002c2eb12c200142c1886a800b0d14002891a8c6b0c843624611868a21ba274c3b9076a0edc29884e885d7163417583452506218c4a081a70a7215c44a642eb8b1a14ec17585211d4251b4814854f016204343718611126212044b3461187660ee41db8519094e1ebc3d6879b1016113430886030d1d18464bc92dd1181183629093c88af70ecc1dc857a8b1b0014306455da46a11acade44f38a764d4a122c3b9076a18d208bd73509550016002855d0b22091408b8323063e20ec2798830848b15742c8837f0d4e191c290800505d62ca40f38944822f15742c888430aba045c2c883630a42001417583b3076a0dfc33e894112c214ec2a582411a760d1c1b9868d11d61a0c2c681d110d6072cbd6824523551636086872b21ae4ea420790fa8abb16342ae45a38d0a12aa2c6d21d0a42231c1bf83610c8e25bc594884d0c460c8c69d810d048203241a380f9010a011c395835703a221da2aec005129913ce7d58842822f0bac08b41e7819e079a208c3d907ae004c8a841bf87660ee4a5f80098d0e4c22002c009000a4d6a004c005001221ac0d385210a9625a433e85a280130bac2c889390b2221dc27985910a320dfc1d983b9076a0edc0d385390ed61d6c42687950f52205c00484a5094e57e420881be89e7164433e94cd12dd092e2799416827b1e743d44117927216444984005800a04f426d80091086074443591db2052234413c88ba801340a428c81170b2221dc00491db04f2236209ec67d0d3616444b7411787720edc0d3853903a21dac426882b00cb201496e4005800a045c032402985aa00a208bc4db0c2214f491c86b3000619f4350890680cb001421e839b05d60ecc1da84e700ca21dc42683232ada243c35080032bba433485e973b0661019617584e7000a0dfc21e851d06c6164443586fd06460e843ba922d25ba595c93d88bb0cf623ac12583b3076a55b486695dd0112240a007d295094d002681488c6800b14e40d3837f0c7610f417583b3077215741da83b70b1a1bcc3b584f3037e1dcc3d488170e5e48d4afc95bd0dfa129c086800509b64de4a0990cd00ca200c8564005801e002400286c10962314c35081170e4204f237ec6a7108516361758539034e0dfc1d983b9076a0edc2c686f30ed613cc0df87730f2a1ea440b83bd2bf223ac46f84a5094e104635d816f0821163629c81a707720edc2c687730de61daa2c6c58d0de7146428e89688b1b14e40d383b9076e1dac2798805102e57e4379858d12d11bce1db83b9034e1dac3d48521076620e2360c67d108d1a9e26d869b8cfa2582347c2eb090224e231dc2eb0c751a2e48c83d88c77120423b892c8c2319f4437453789b24d8a175c2eb0c2225742c8895085d714dc29e87890c220ed41db85350c762364a2386311032206c3b286fd08e2034c9ae9499072a04a448786a106320954175463b8a7a1e2431d84d926b518ee308867d11a6) (ReplayFast.packedGroup 6 0x1b5433585b50b1218043f9458d86de0e3c921457193ae078451745698d422aa2278c8f123fe13b43c644e38a4220540d9804d09970e5423280a526b9129e35088f087734e349339508876f0c8c46e43b5a71a4a2439f43b38f8e057a1a0c36323fe487cbbc433d8dc62c6a175c6b301110b4639788172bf25ae434a81290e49091619296b2845f1b5c0e641e5872214fc32393e2837f030436b41499a76032429180cf02360b42007c123023a54dc1a1814d0126067a002c245001e0bac1da84a7000a34ec0a4883b08ea20fa0a4cd3b0a2e14ac1dc83b7029206fc0d3833d0ed620140f2835d06ea0dbc36a88a90c1624520f2c149037e145c1db83b90a56069c3b588051a7606bc06381e50ae225020f2d2dd0e2106fe69d8517037e06bc05880c70e1d06fe1b988590cea21aa0a4c1492ac655940f2834f068e06fa002c52b021a132c002805509e219d4360822f0f520d040d392250dbe0ecc091811b09c621621d9c823050a20bc318883e800b04342788005076608bc3748e6e89e3246c421833d0242046c43584e38dae5592265c10d0a2e14ac1dc83b70996069c3ad822f102e57e442186a10cf9129e1da84a70a2e184c265c51707660edc94184cb27aa02c406380c109c5132e941851707660edc26580b1009a031c271c0b706021c32265c10d25064a0427d84e310c625041c893e3050a132cb3c80dd0565138e940861109f604341c893e3050a59e406e82b3099611d44a844cb8cea1b04473860f1195129e28b8613076a138c33a84cb03ae217446d853f06e6160c120891509e206d40d784ff024a129a278c5170162031c31388a88997138c28b852b0995138e5aa891a88e3502c2a143b58a560ed42388944899716342a143b58a2e0ed442392830482247c1b981d70c6a23ba1dacfab11de19d44b042eb85d6003c4ae928308ea2532175c3b5001e14ac492884d03ae132c4a6851505d5132e29589690a46075c33884e285d70c8c17543b58996003c122896f076a13c4086852b034e17ca278c92528da148c37e44cb801e0e6c295800507720edc26589690a2640143748e1c89c70ecc1dc85131c0e1cfa265c00f048a07541da896e88e311d44aa43b590ee04f60a495632aca0d3c1a3813d03ca06fe0d980c109fa042c36b413d8242046c36b400f848a00144b681bf001e212c09e8923000a25d4353894909e20ed4238872112c911c600280b1018e1bcc2b443b5800a048c34d413d800a09144b681bf000a25d4002800f109657fc271400f800a25d426589230b2222fc00788730a7e4f8c1c880d30396054c0028965072259e41da83b70f120d0c4ac88d527aa14d4318810d08e204f4360400f800a0ecc1dc83b7034e14e4941894909e2182c3b58797089a02c40074591800a132c4918975243a164443981a70a72031c007d525001d1646002853f27c60e440e5896502a6487427880050dae59dc2d144cb800a25d40e888730a7e1e2446a8279117e0dd4063948912ca06bc27f867511ea047cb3b84a78dae1c140e6821906a202ba007c00507660ee41db89650996003a0dfc00512ea00144b681bf094e1644271c873034e14e42714591800a57fcab6884b0636242a253c0050b2225920dfc005037e21cc253892312ca25d429c81a707720edc2f088530ee9138e002857112c9129e00281bf10e614e40d383b307720edc253928327aa252426589750162031c3b588bf0f2e138a253c005037e21cc086896507660ee438986f7094d1c4e29c81a707720edc3d4876b0def4a0c26541bf800a14fc0df810d0dee248caff839112ea212c0e5896502521b04b3181808def0dfc0df810d000a25d41b183a10eea1eac4b286c187660ee428d84a6837f0014360892312ca55b44ba890b06c6146c0df96c711ea1dd41b99609245a06bc29186d5018e2524379c60b117d1b0629f83b3076a4f8c1c893d5014a072c1808051219e131c866411786be1a1408b83a08c8f00840e5461387720edc0d3852d03a640122c1c49902a6047c400433d8a5a145c19e457b86c65de22b4c3b3076e184cb7544f1800a145c28e8948849705040a58342848b091432385830495132e00286f712ca14644a4424b800a092c28884ed09e25c1c920856912e9092e00283b307720ed42bd810d0242046c125887712ea25a437984a7121e1ea43cf86a92df5092e2bd811b024204341d983b9076e092c25387a90f5e1e7c3cd84cb0162031c360886309c62152360c0c7016e02c436b828727de1c4c38e86c08997048c00284cb0cea23d2265c1230236048408683b50e7204a426587058dae1d9a125c00512ca21ac37989030d52092a2bdc00507720ed42bd896512d221ac4a085270e0a06bc0f28375025222ec25c928725b91c1606080b70e0a1c4a2bdc0050af625d44a488730e42030405b871d0e0a248a390c00507660ee4a9b81af11ea0dd434388bf094a4c1ca8f471d800a030405b80c7050e22fc420827911a915ee2bd871d0dfb1bf44a6471d8a4e0ee41da87132a6e06bc1ba871d0f6a12e409481e50cea216238ec3b307721eac91684a50d0e238c96e88a48e2702c406080b7018e1c3c14388410e2624544598279119d1c4e313871188ea22da313c3b3076e189a387c3b3076e1c3642a862710c515ee1d983b727aa02c406080b7018e1c1443b885510c6)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xe2428b882907762b32414c3890a2e078451095b1037a5d5415c8cc70f921a54094922d0e4a552c641430190620c0423a8829188920c618084750a2a20c4414888c906311d4418882915c120c61c4851510f50c0613b830108ea2e1c23a852b0a2a150c41887c92ada22841c588b286030c0413b47f3ab1e1fca180c4750a2a0c041c4888d17ca22ce06388b2911b55b4ab78cd686030c0423a8515111a55b4ab78baa911b29b44de81bd0f9222949168fad11190c0623a85150712031c9ea80f501f2011c45980dd060122ce07a80d30a56150cac087c9245a55bc44dc89b1f5a2a92456c38d115315043a448a5975607ec4de48a1a45a55b47d6882e8c2b1854b10489b952a49ec57048978aae1f1a446d54b1731222e57892dd164922264e292dd148d22163018607138d220e301860714ed22062ee866690ff18a4541485b86c20d8c5ed482395aa121456040af859202ba0f9c5a103e50b0e02093f282cf059c41142b585860ad2427c39b0ae911961ca8464805312c401441bd83a606f23f7c0732f25163e0eb821287a7163c1e942b1a4c608841c7836d0561118e29a84628c130df442d4189831218223bfc1d3109d11e6207877e87671014ad0427784ee11e43f783b303ae07544c543b38fde11e413b83b3186a28845668d4506f614b43ddc5170f750ece3f7847904ee14a443f837d07662204ba387bb187522061be852925be48a43e3873f2e0e1eec6a643b38a52274451583b325bd21fe4c58a812e2e2b5c1bd87ba90ef14a423e886915aa3564191886386fa216628b88628fdf09dc23c84750a2a210c42c887706fa1fbc1b18c4510f74b4412c95808fdf0df429687ee90ef11d45418ae106f60c8c9298ad890c70d8c46e485984ee11e423a88432bea28ca421c1d703aa26323f7c515076d1f861b083b688f309dc23c87e103ae55b44fb858313ca101c51547bb86c60eda23cc27708ea1f840eb885913a50b1e18e835f11b909de163827719e611e4672427788fe09da163c2c710e655b43dd847519fa32b42c1840718d11eee6838caf080e218a163c7ef2e2a0b1c60d8ab319fa33cc3dd81bc858f11d46838ab5183a06f41c3958105721f240698129245a552c96e8c6b17720dcc06380f319fe026404a8681058e4bdc111944c8fdf5c544218c1b19e614a43f7484388ea210a439c6c903a62acc23a8ab4908755b4421486f90de33ec23a8d0490df11f42418cf28d93281c23a8a088ceb180cb7545af863a0d7c92b43cb821a061c04280f287930f2c1e4867480870d941908685022613bc36286c9055e061c02183c9078a16bc3a8486b83c22882433ccb725ba2e9242cc51510b121961b0977890c7160c63547e18a821ba42c187e090b3216442a485d8432072a42cc5832ada216423a89f90622279a42cc27908ea27e44f38a2d137a1a1c1458375018e548ca6b485588ea28ca429c98d08ea262a428c68d23462136341868113d1212e23a89d28f4f084407a45838a7e160c3d380c1016e1b5c10c81c88f4f14fc2c188490e0a086436b87a690930dcc09281ae908f18ac6824843aade32ba3d3c1cd06a21e9c3be483fa66e479a41dca9515c2101c55248398d0a2b92156c839132e2a74572832102261a141564839a4f64bdc3408a9685630ac4121483589f64e721d3c3912bfe55b419983a68bd715942f54831aade3042417ca8d2a9629e2355c6ab03f90a5e24b829680b7055402d42978d560a5a415c6a118b1209e642927b1a99208e9b48ee89043158482148018a2e145451547f38cce00bc32147f18492168412140af805a084405747ef8a86398c3e347ed996232b41e28caa8fd30dfc46e47e78986091a3f0d56d0f830cc424f90ca8f6f012c02a819e876748a41d9409f885a027c21445f78bee02b421d449f8f82127c3db47c5952249ec55f47c38d1a1ed48fb47c1893e0c8c18f89de8f6f27cc1908c568f6b4d9c63a868118d91ece18d8b268f5f13f48a943bd851e0c32109c37f0779020e041821308550ad609a82b489a7044c26947a789fe02ba33cc4970cf11e76a848cae807b053c01e4143829a050a3ccccfd19ea52fc6344797aade32da134c3512cf20b220a9c53f072e07340e5815304d1050e0a1802c8f2b0c6ca65478d87de10a23c5c685094f129ca8446b1854652fa189c3130d610bce17986f304a609c23c3c01f0026049a230c025020611823c1ca3f0c5228ba3c0c20d11591db634286c8822f0c7408981168ed7144c28a8d468ecf0a5418647658d0a044cb01475b8d4232ca3acc6a119c11d2637292928e871a84597405d827e046c02e47418aca514239dc4df2a011ce628d851d1a8d1cc64029225288e3402390c6830d02325a066c37501991c7693394be8ceb19d400247138d422eba388c39124ed1c3e1b483b48e1b1a84bde46fd86d214ac1da46f78c0618145ea46f58d420c6c83146f38d964b12360c10b00591a9ea238d5a8d37511c6b14005800a1e9a33ec005278519d600286f48ce31a846694647971618d6a238bde8c4f1764363429386e6138a074c31b0d02546ca6584a90ff5039e1108375072e581c149965b04a609d443280e901ce491428082da8c271a3487846118a5228ba307c321122d17ce7d6956f19950bae1758ce28b470c5cb0f4591800a0da43e387c9244a48b491a95f92eb6) (ReplayFast.packedGroup 6 0x2a3243bc69f2cd2183c53c483b88ea2d8a3e5c47515b518de2748151068648f407780470361088e68392dd1771010e02d85410446191c02180e50f12210427d946d250204041a182eb80e203da021c2b10a2a14ac02185430f8e1f24912922d0a2a48443bf82eb155e4b7453242eb8a2a1dfc7d6863725ba2982021c52b10761f243e5875f0f5648b439486fb05620bac15886451f5a23345f98aeb1946010c6b742238a82016c11186478dd250aa111c05b0446233c323851500b62344359887691a3145429385430f9248b43e39225119e016c2a08fad09ca1a3487888d111a711d45b448d1a5ba59a43408b888c8f14ac41d87c70f924894916864725ba3144a238d64919f0e44063948927aa13ec9f081cb01ba006c417c04701f1088e11185150a56150c3e4922d0f8e48943bf80811f5a59a441742238a561454111883b0f9248b446782eb8d660bac00192dd0e25233e3e4922d0f8e3eb44668c510aae2baa466d2dd2a962e72111c52b0a861f1c11186b300061c342ab85688447031c11193d481031acc040477f87161dfa43bc52b2ade150c3e392250102304ca238cd2830359a453d40e9870e1dfa02dc05b030216445038a2b2bea06042c8805b140e03a40ea8285131520a628988dc80b703a414281811052016c0eb852b06fe1eec66895b115ad016e414818100b614ac1bf81d710ee1eec6a2405b9052075c2c8818101d21504156885b064622046f1971700b61dca414c591030203a441481d3050a2aca464c369271a33d2414c0e9050a16440c08ab30b22060441495b1195920a6074852d0b2206042a0805b0f8e1cfc67a459181d220a40c089a501d20a142c881d3030229522c8c18101d2164429582b1137628ac1b483b51445164607482850c8a03a40c0824f05622334b8388c911961642466c0e9056219140c0824f1f5a1644b83852b1196150c5498ad703d307a43e448cb87164b442359580919355bc55148c786d20ee22c8cd45159a24f45e885170b2206f2461c6071a3522961b088808303060429f878901d12206295837f076d210e23a88428fe348cc5044181830222ca0dbc0e3036d15ee4e3857b136d1bce53a860b15d918de53b927b14c517fe1c9933085e7199433385950c410ad631b888083d708842ff4181856a07ac0c081d70a2a11d4ab78aa4856b0bcc0c081eb056a542c54f41eb8de6075c0f588a48fc34ac409346f383d60bcc15ac5150a5621cc2a142ad87260dd411080c724b21fc4379825d04a659220f5c2b50f9248b43af818101d2075c28a81eb0a560dfc3f081d704771eec53b41eb87260dd411080c70bfe49640f58135047617ec923828905590ad607482f303021f249168515056a299c96e8abe8f8b037c071802c856b0e4c11084c90bfe08ec14787c48303145429681d30a86060415a88c30f9248b40e9852d0f8e48a49708b330a2a19d459a48c3856a0bcc0e9852d0f8e48a49708181166611f465742b585e6074c296883b01d215040e982b49183358496e8bdc8afb341c2698cfe856b016c3e3418185e615f2021c3210226010c0968180836f082c13940f3abe60ad42ff405ba44a57e434a92350c4a48a4b5c81292b7a034c2bb83931e7a082c9559573066e0d2c159805b068606dc27e84fb0f5e135c275841b01e515f628a85410dd20e2c0e985412b0243d496880d309d618942be48a9866a5c8c86548a58a5620ea445c3370aea432a179c2f301d220a61c788a885e70bcc45042b184420ac4414430188ea2a52179c0e90a2a0bcc18081fb08ea335a180c0e9071e49dc18785151f5a2c941c581d30a5a150cac087cb01a61ca45b78113275e061a179c1d30a5a0e3c93b851505e60ccc15885430f9248b496e847506010ac606382b085e7074c296838f24ee0dbc28a8fad05e6150c3e4922d1116074c296851508e10bce06382f2907714542a14301914a29b2179c22125761fc409a82f284ef422c93d40e9860220ec07489d103a62a042c1956d18762ffc6078313186d03a607483a704ed03a6074883b04ee28ac40088c11376288c1b488c32719230606393d514462304461c805244a511c51048c1a97e279445fd27f0bf652f2074c27710760c040e98acd03a62b5cb8b9447102e48b40748a6b10ea1a0456740e9818e4f54567810d297e2a4c7d68aa30d4203a241dc83b04ee0e9c4cd830103a620ec45dc475150520ee41d88b388ea269a41dc27710760e9e1b783a6907722cc180883b03a622ec45ec47515c122ee0e988ba8f2b14ac53287950d0229ba45dc3890a5622dc96e8805244a511c36e86a1154922de23a8a6c91670c040e9956d114311d452b487b874a0d6a41dc277107621ec06393d5114249fc2fd8475146627e4a618a2c914311d451989f9080e279a446c805244a511c4c6483b84ee0c041b6887b10760e9e2c183a69077031c9ea81d3107649fc2fd8475154a2b84a618ad89077074c23a883a90f7031c9ea956d04473eb43c38829044603ac07a47f38fe619a2418c78727f520a61b780c70bfe5bdc9ea43bb8a560ed4567430186020eec61d83bb060220a4ab68cd12e0e55ba414cd4503c22b5a1ddc30104ee0eec61a85290a2e150cab787c70f92303c9149225245a2284b5c95f92a9604a434a872517fd0eee18088292ada0e2428b83bb2ade331a414c2770602)) (q (ReplayFast.packedGroup 6 0x17be24985ee8af715ec50389bb04f227422bdc9ad1112232428e857b139a26cc1b1860b06fe1b544028811244a1bfca6f97790dd62356ab689ca8af723544dc8363137223644e0956d0b0615ec4db849f136a096c3b948d984ca00a44da8293136d235613c92dd100a4894a238a08919323244e697031365232646489b912fe57f4af389be919309e44c388ada5ba155c40248899426271c437c27913b90b8617092dc90c30a14468483786c25d5a134c58304d1207e40f950e904f078450447f18d4227da3c9c65121f11dfe95682d32e251c9621785c5085119d64fc8319141118de8c184471ec5157e2af86750dc9157e33a8a27148a290c301863716362764315855e8ceb269431b90290c3e26c433a89c51112182c4029229244a0d144ca96b929d657e40948a010d2a1c9451c868d10c119d64d890290ce91d2634089be8ceb0d144cc92dd100a48944be86512469157e883855f221518de3bf8637148a284c814827f138d18de3bf8637141e281c81489b925ba2014912902913721fc44c391db04f6273231bc77f0c6e289c814827f137518de1b1837f2a7209fc402881104fa489437f96bd07420c3c3c987490c6e0a1433a463786fe09fc1b19539100a09f491296bd10221bfc1d0830f0e92209c81489b70c6e25fa413c9930c6e27fa3a4c7930e923cf44c9902912fd1e4e4ec902913651dfe5148a1114861dfc5998a4706c640a44e288892892265413c91db13b51dfe523836306fe40a44e28889100a204437f82790742276c18791db1e7a26523a4c9d323b6039414089c28ddb3cf44c646758dd6484433a89fe8dd728f48ed89d68ceb476c4e5463bacd6280a31bc51d06c6512433a447d8d4a245a073c5410dda50aa068c0e701a2075c437804301ce14ac02d86370f261bac3a4863b08fa351231dc79d0c76484423e8cc68e93354c665879d070a35045ea926b24ce2c42375cd51199e484409986a910324a149248d4a8c77205c9168b1108fa2f4231bc0d103a6010c073852b00b62b444568aa3242204cc3548819250a492456740d1ae0e010c073805b0a821dfcb9087c70f9248949169211104e1bac0688b3319a218dc65640d180862d7c02197210f8e48943e4922d106e034402d8541162218dc5db8c1b0e92010c31d8c68906f33ecafa8d58904f016c02180e70efe5c843e3922524221f2491685410f262ccc66880d11622303cb328ba88f27039c456477f9aa211f46a0463786fe5bac32592d081cf5c1c07343bba42204cc31b40e781ce010c02d81d70f2657d46a940e7904e0eec07345f390324a1492443bb83a614ac021805b0be61dfc67e8ab319ea531c1348cad176e0eec93388c88eff010c2958fad1656484409986a910324a149248b568be733dc6a98d47298e20da1ddc22311a9039e413804300b617ccb90877f0f8e1f24912922d0776236467e88c92cd22edc0738c1a91b3016c7d6808087772b5ca6f8339077517ce2f98cf6906f3eb46654827904e074c02188d9106e31a46468a930722233c34f9277172e0c3c1b491c3190920de0e980431202236c41b860f19a120de02182230c1e30ec6a68389022620da46dc60f15ad236602d8cf71aa6321c56888d12a9635041518c3891ab306ca238cf2904f016c02188d52e421f1c91287c9245a14ac46c8c8d29be0ce41da882691b3016c02188d52e421f1c912921111b218ec66848d98086016c46a877f11b25c843e392250c7659a41118c3a91b318ec56b48d58a56354c2388c8687570dac1d5484982664a823b4c80529ee202a134c375018e191c42481af2912047c27d86d704d110fe21f876891a71504a1548cdaede35d243bc0e50f1213a442084fb0a0a054406b82da8c8f031c1ba9677243606bc2748501023e0b24b0640438086016c0eb839b0a82191a3c9c69f0f2521ce1af88808f971adcb6a81268e93491c2728e8c8c6f1aa4a8640438c6e010c43746378086016c3a484830c6d1f0e27d88cc8f3b0e44063948927aa1e5627d92772cf2062c0e54637966618dc90886a902662064942958b08ea357a3a4c043115918de23a8d62844703940e34181871a1d22021c05b03020c04111804284d30724aef80ee84471504134863701ca071c23a879d24ce088a31bc475183a5a6c111460f8d3e183a0e3c395039a071c27d863684d30dd406394890dd206bc27284fb0a021f0cb3b811f0e0a1b5c13480ef2c1a577a021c043030221ca180c4751a010606021836f03a6016c2a0818105624cfc18788d10f960c04359816309ca1e54557869f026641fa3cac7950d3e0da483f91c310ed0c0646881d314c23eb434f860f060123460728789108213ec31b88cda8da226eaef80f68f97074c3e5418190760604467889b11a60e4493b830f119e1a7c4668817103248b437d92dd2a3611d45ee48cda42259a423a8c1091370e4493b830f1f5a226c34f88cd2cd2205c40c922d0df61b1423a88c10d0a3252466c4751889226e34f860f0eca59a440b8819245a1bec96e951b17351d9623a8c0083031d940c0487782662a9a0c0c1d303022064942852710ee2abc09986a524922b9243bc5270a2a074c0c08475102e48b444d94c715b1060690881808ecb0e3493b830f1f5a074c43b881710321eac91686fb119a2a7457284930ec92336aa5869f2a362a5a43bc8772cd2) (q (ReplayFast.packedGroup 6 0xd7463a938d18d9238e36480cd13c203446359447102e48b49b68c750a2e1b542fd82411a765dd4311834700aa020a433c18f032a1a3a42ac517124d1b260e486c8908f18c4423475b8d3e1d6a3e0c86719591b2606686c92506034442a92830b06233c3e08a2111c628ba364c93503b61b2249ac1db01a1164618d950683cb1644291946d03ca06d23e0c4751349191e657956d1a01033632380cd0f821d963b28bfe8f83052406686471392075c49546a586321a92066c647019a1f040a48279015e214623a8b968f830524641813d06f632546478749015e2e62066c647019a14a6068893113c90336066837b07361504374921d1a7604343e0852903ae27c44f5845f13d114a6294837b12521eec49a47c1873655b424f83310f82075c42889f0819b279c5aa8c94815f533ca4480cd023613fc057493584f22e8a499cc8d008627c2498c47513cd235e06586172e86235a323c6470392212e0ed80d110962742497c27917bd19d61cd83230ce9232635987f10005191e0e48646828f0e541478327028d1fc634f87588c8f24bc3f880d100b60e6c2a086e90c8e1acc27288c923f124be90e87f183b603443f8492dabea15ecbaa47f180b6184442a87f1102e48b4b7e46118a4e184242ac3730482215451541c9a48254dc06080b7039124aeafa8c088d4b1a94b7f4929abea27c2493d7212d9e1f1a492c6a9242245ccac5490d8196185c48688d6923f033c69d824102360d24a8b891e8d8b032407a42258d061b143fc87fb0f3e48b4112462f8c5a18bc33e46c1812e065436049238ac64f5a490c1412da9247e01680df81be02fa221c3950885247628d85b891d7005c009816890933c24861817920191e3603b92c12bad1bc600a95ba89c3026404a802c8607329c8d142df909245cc37042c5858a0c0a15dcb4111d62dda12fc09309ba1e320d0c1a1033a026c270414b8296050410841c9850e13f427d81cb03920d3c07086d70576042a10ec38b043a18c406a86f105be097a062c0c501f12126298884892375aa40ce423f87161a7c11f491981be55ca48bc279161d245634288ee921f243c0bf81751dad243e785817320bd23c647886dc86770cec92a45a386f207442d1403d8d2a00f2485c31f1645098e1ad82630619241e9e8830c920b539c96b967e91df1a7c9bb9668842b08541864705864e23ba057c0c70dae1c140a280ae9207088448248ff824206c247dc0c7078203e247bc24b033923d6049802c91df0a3cb5b48eb84fa2c3a471c9d3110a26f23c1c5310d3e4924943938c8abf0e2c22f43778c5235ea1a0c68306ce015a011c55f135a008c371860d0abe26b41a2855f004626b437183af061e0d04512898b14561a7ca8188190df6546c5114341935a40a44d6855f00461b8c94983410dc648bc19e9293021a0e3447588e313550d061bb899713221d244bf4023935e157c4d68345135a008c4c58a210f0640a44dd4023935a0d0401185210022120450a4341935a40a41a048eb946629044cb89dd1126280a464c69f1191239e90892272cfd0d062af89ad068a0d02442c3890e910d062af89ad068228a44dd898b14421e0e9198817245a28ac1b488e6868348bc086861f06821e0c51f88e313291e0e1a0851d110a23ac4e087832b122642475c51d0a621a7c471800b12fe26344c7940106d210c43148e990b710d065198a41132e28ec2188535034e0e2c1a048e7a71a288a471c51d0716540c3a48817137e1eac27c48d9ad92236246ac38b0e9116e624985b88abf23542af89ac91bf4a7c26b4749904a537a2afca07205226e450983690c16157c50688df130e476c4e683890e91157e28e85210022282c5028681271a0f14405880d0f5a1e6c2af48df8716281c5098a0d0e9340a44dc836929be205c916874891b3147496e927b136923564d289ad205226b401188d511b10a8e15192dc91ab476c46d88df1366277429a92dd100a4894a87920d11aa1baa46fd1db11b6511c40b922d0fe60d8c3a448db90ba274a46cc52111b20d8c3a4880511b6004450a8473134d236e912837f29be26aa46cca330a422364520801108e6285246cc431132e14e40d3837f068228ea464c6a113f9217613c89bc8e93147496e87490da51fce13c89c68fe3511c84d950e8e6b59d496e455f8956129408684f701624de221fc1a70a66124c21f44f98d02492a1a0c5190bdd0b7e16f88f88383080413940b181621132041c53f10b9008e4d69029004626b42af833d010627443718345252628844c5838d0fe25a32041c6e30682020c29083450a9e261429d80291321020e1a093eb06660e2c29c81a703721b8c2a88521245e22243f9854f275214ec0b184e70832109404180d303821cd427c48118d3e2702375c69f13ad15ee34f8a4086831b8c81e4023935a40a44d6857b0dd6476c4c58539140e0dfc515834113ee288caf3925300462012375c6eb1372284c8ed89870a720e2c96e88050a4248a491295bd0aee537c8ff80d3141a27cc07a80f70022082c3a746eb8dd6266227cc9ab134e13e44d446eb86c2476c29086eb06fe4b7440288112452489437f83a111b2222462988c891b3038c07b897d00e615da464c30f093e3cf44c1488986e6582408f834303691bae8ed89970a72069c1bf8521146610c451d85190bde29040088473143d) (ReplayFast.packedGroup 6 0x4b4496782b92b0216d42bd881106d20a9436981df0c02162433580050cfa1fac319846d200a03fc259938d035102fe1db87e50ed60a74074892f0a5a150c3e39229244a5ae4ade95f90252034c34a8fa9017e0acc4a887e52ade1c3a3f2c5170a2628ea387ca0313f61c3c4db43b7914a4a0c14e80e9071656c41db8517037a57d415c9581259e1f2409480d30d2a48b4aaf8fa9017e047c0168951174a32c43408874876f2294ad8829d01d2254c7d4810d023e238429683230fca04a4aaf95b10716560496783b701a61a541b080bf005a25445d94953914a4a0cb9c8fa9023e557c1c5829d01d20ae4ac092cf0252034c34a80bf005a32dc4a8c39304160ef24a7c20d07791bf653386fd156d229645292830a2e14ac2a187c9245a1dacafa894d94ce0da49c68ab6914b1dac49592830ed62afc4528a76929756c466e40e79316265c96e897e8113076c02d80e71f5a02060ed80d100b60204359808913f9138627080f701f2038c05d46f98d021be24a4d2a72835251e20291ca8df3145c37c92f691a713f4a744897a40e475c25a90848ed71dac258889711a524b6800817d1de9225e44b85411f5a1ba244bc76b010312c4040464f86aa5a62325c8970c96193c8f14897a3d619548f248678d422cca3b5c8970ed6219a44bc86706d60792433c1db00b6034450695f51481110611083712b21010e06a83c100ba010c07441bf856606ba021c043037e225c1c381a7096215042728527250620047d681630d66219c50189fb13ee540c34085ef088252ea44bc997131e24ac1c494df0926117c3408817021a1eac916946d094a4bdc29184451315219e09c9736837f076c40081bf03aa281c42aca0b1426540c340829b902e219c40e41bf930e263c03189968087034494181d703a6076c0218ab281d303a47d681bf01aa0f0402e8855112e0a6a42ac985132e0e0442a430182720ae214dc6d90a4e150c28b8a3a837f06fc074423b95c62c4453740e987820354074823b00ba0c041bd892d0a2e0a6a496c4b11476144c496430186f6249c289898e84770f04074805d130e03541c38a0b0a26249a074c0d50782017411d88e101d108ee068921d060209e41bd852704750c06180973901d10c060688abf243a299c1b48527076a2ada06ac0d50602251ca688fad06d64a0c06380d1148206bc4fe8a3524fe17eca61494790523eb44a2d28301a2270452089fd118e28d23b5d2831f5a1dac068956f13f9250653283b914dd0c0606a89410601250e07b80f5012602ea4a0c32b023b04740919537016e03041a181430126067249fca6d154a231c56c493d812e23d249cc02103450c0618080d4925f25fc4cb86fd131d0c06941805a829b18c43158ade81ab03540ed83c1029a0c0449c847529a224ba49cc04311d311d4517430181aa0c040a64529a9a214a45de4753808628320a6c0d503b601745688cf70a5a07540a694d110b6351c1da8d52829b034451240d58ea603541e081db1272016ca68851500b6048c0ea811d2a6e0d0c0a688e892731d4c06a83c103b6016ca68805b024607541c3852d023a216cb839537068623740a6c093029a0c3c0ce40d583b6017406a8b3900b6003c26e881b88fe285206ac1db07821d4cb8a805b29a20e1c296958101aa24e23a9c1db00ba016c1b98123035e031c396421d834e511c40b881b103a1d4c399821c9277078451948e98a5a0e1c42c88e911ba03541b08be49273341c67f870f177124d699180f8926703d4a6480f89257145c2898ae492370e1c14d48e381a228323b2c5170a263582294c369076a34221e0c6c900ba29e41e081d517f64a0c3b243c18d92302428b805d14f2246c471852906da411c5fc8383018e0f0407780d32b01246e364892b17f5238e3648b7d00ba29e42968c030e1e302246cc09b01f11b2629486c911775344414d261069e0cac1b5954e8d9314a402e86c9105207547d588bb150120a61b98241183611d460e46c9905257d402e852929a21b22414c52900ba20a41b5832b151a4904941812327aa53442888c3b189a02dc0609261272a0d3c60b94831236542433d8143102e207462888678f5610fa414c05d10522a340ea8c26905314a402e882910ce309c628837d2bee249a433ca7d150e0dfc4938513150920a6294805d151a309c1be852d023a048ca9b94d110a202dc0608343171e050c0498361033a0c3c46e46eb86c220a2294c5291392034494185291392017453c81d317f60df429687bb181114a602e8529037e26042a092831f5a016c4e589d70dd613940b186b3027241fa428c5170a263132294c05d0a511b2653e852d0d9114a60ed805b0a5203444eb898113a207541be884b8a2a249a364cc1f184e2e041da40cdad4a198a02ec05d019a0724600847502922ffa294c9cd0086306a066c05d019a212c4e481bfa5060342066c05d019a2fec49a89cc80bb14a402e86c9037e02bc43388d904f6214246cc475191521a65d08c8b25ba32a2433cc9304f62e62294c05d037e034443441bfa5061b2406688d911c501762948933072249dc1b7886700ba03dc0df80f8926714a436480cd11b30524634847518d514a636488d9121a14a246cc8e30d924a0c1d380d113ca24cc4f5838911b1238e36480cd13c2034490e86c9019a278406888e318de59a440b922d0482)))) (q (q (ReplayFast.packedGroup 6 0x552a047c08f02be03c409f800f2e2a068434687b521e207ec26e82490a5a150c3e4922d25ba11fc678424988fe2ac20fdc08f02be06840789715027e18cc2a187c9245a4b740fd41a1811e057c078813f001e2acc6348cf50a5a0d941da8cfc811f057c078813f001e150412486a70c16023c40d87b50d1a137404d866b23da47dc33e86610236509407c842d00f60d0a047c00f027e057c12485170d4e4b74402880b0f5a206c23a809b07f605ac34687b5011e068496e880b0f5a203c21f8d00845b13dc0d392dd101a1e6c4058761100a182c1b48383062a0a2ca7682a90e461284116844c811f18cc28b81d915722adc39b84930e0e20b40478d9c8d4f057c0788b388cfb137404d81a5033e053c197424982be03c4124466b8c3e1bbc2ff868d0f6a483a319c5270a5a2ae22ffc60b11851036206875082bf17fc0af80f1001e18cc335851506fa0754296800f26d62422335c00f26d607542968ba3076a2e6a319cb97113e2f6a23ec51308f917fe0af8589827e03c445b8a6a82bf17fc007863302be14542c4415f8a5a057c592464f88ea3252319c5ff027e2282004c00925b9180629587e88bff003c09f80f114aa075429683612e0e11f464683b5190916d62038aa282bf075496e880f0f62057a2c4c36108fb0df40ea847c8af7182c6bb455d973252fc5ee452989662012270cf8d0db112be34394bf260e12ba078c241069634ec08d80cf0192148c09f80f10f8a236407c809329ea03aa078d48f11ea03c211dc00f16221b4c11d868715350ba6145831505d112ce91492250ab911f6296890887570a2c18893508603173ca0d42b98572321a073c0e7199105164628cdc81ab0354a5f8805244a4844b348c0e81ab30ec06a8cd0827f04f40a480d7027e12cc180814517cd0c065ab9669102e11d491688c0827f035c09e8149027e20ec1d5805c827f11f427080d700ba052409f84752cd2205c91694bf16d104fe1c4813f1a8a5b24a5f413f801e511c40b8819245a1bec3cc83012a8a04fa270c0d709c211d458544e181ae0524584447d81ae052423e84b304f22f7423a8bd2896730f423a8c3688fb04f423e80d700ba14ac0a4883317be11d45ea447d84f2035c02e813d0a5605244198c3f08ea30e20a2cd6f0d4e20946a3413f88ea1ac466840d78f12210407284fb0a0a051409f834301ae23fc01643018d0a0c02236d21118b90eae61c8d41288e205c91694bf1aa50c0618a96de8393101c66c40e7862a11f206ac685062a23ba007c00f0a26145406a81db01a2288a06ad5f7001f072407380d5001e076c0688301130e210c4c54301853a072402181db00b61e2442080e509f60dcc43b889b036507260e483010e0a3eac06a83ab06d211b455183b9159d11b606a83b788ea24fa1d5c8bd15ad0c0638280e701aa299c53b83631281039e14e88290086218441480d51f5a4a0c02d80e712890b0e06f84e081cf03440734291949e0ee452c41a188ea33fa077c7fd2eb5035600781a103b607540e980d51372281c5098a0b00b60da43a9868100ad035600781a103b60754296829d0e0a0e2c07780d50d3e1b7440b922d0f8203a459e40ef8342003c38281db03aa14b4077830f04920a445dd8cf519620ae641291fe85231c1400781db03aa14b414888c7195a11d46574291a98a2e92124ccfd03f711d468340efaa6e02dc060870502460dccaa7834f0d72038c04980ef0339077e06f894301c602eca89802c8343003c0e981b9053a1504414804303420e2c941805b09ca25140b186b30d3e41fc09c8a03136e1d244fb41a1871e0c940ef83aa81d304e4492400f853a003c02e80d50a4e03a449581a10a8503a600295f701d20a7400786c9070e035429380050a860ae43e48139245a048c69d87050f8209e412440e9853a0014afb800f0d920e1c06a84b10a820ae4094812301d106863e392252cd21b22074c32b034100f668a8139196d003e00780e9000a00f41cd87052e4614ac0fd403d801e03a4002952b0dfa2afa007c0050e0a4904288852d007a0df40078291165e5c843e4922d165a579c59a429186fa001492085110a5a0c040078005248214442a187c90fa248b437f88650521003e00292410a22048c69d800f023a1374187885911ba0d8442d925108e62f9201ec0050e0a490428881231a7654ac296803d076e150c3e387c9245248b416143b7800a14a468a403d8a5a001492085110a861f24916811d064e048c69d952b007a1e5c96e8b3886f32fc437b8bf28587582c3e0429197ce579c5f942499766579c5d642458a2e144c5f6403d800a5ce41c58291007a4b3a0fdca5114b2292452783790dd5077eb5986e881df5a8c1a596a30c9e03ba074c1c9000902061e9928f05850016002829d01d215040ef808081e70e4c11080f283bf0914b2a41a981a200141b8829d01d20884a608005053a03a406880cb06e2088412181350bfe150437294b9035209242fd81df06fe14b43dd81a9053a03a400280d106e208840658243026a17fc4a5851303f62cd20efc52d2e7207ec65b86f9196106a62a080d10dca0a74074876b000a52e41b882210196090c09a85ff1151039e0739675130902fe02d808991d22892002c089017e034414e80e9049e1dac322805b000903fe35a871a800b1f94497852b034e150c3e4838b245a) (q (ReplayFast.packedGroup 6 0x22c44e541bd83d206f21f7d283001d0fb62e38308836301c40b041a18d263df40d840e986925d62032c06501d206841dd80d1001e4a0c1f6968b15210fb603280e903420eec068837f124e144cb458a968777003c0e981d72506076c54841a1801e0684074c0650c1e03a21dcc32111dd0d060e981d7157d0916007824106ba487418e860110a209e412240e9801e4a0c074829d0a821ba4004888a81d3003c074928300ca075c0e9800f02722afa074c00f250601940eb829d184e0c843da88ee80cb003c941800901d2001403282a59252278211dc009000a05341e081e113cd03a600780e92506003c004823b03b6260c0ea89e08477003c0d0c05d0273039436240ef81921b1403780f881d3003c94180648113284c0ea899680cb0a7425880090a821ba434684e5011201948fb40bf92fe07544dc4089853a150434684e50d0647da032c6851475003e007800900b6023c4d5400f80ca02240478009017e0ac4007823b054a019405f82b1001e00240478089047603a429681a701de124c0d089b0817f02240478009008608ec05f89310012023c04480430476016c34f86b30a821a3427281390d0647d211dc0e913ca0d0451540bf80ca0e3493b830f017e00240218089011e08ec152c9f111aa26d211dc065071a49dc18780bf0012023c074843f077502fe0048043011e03a40328089018e4f5408680bf13e2157c4f440bf817e2454077c341147502fe1a089dc80cb03bc004823b000a016c047806507da2792032c065011e002424189ae80cb002404780e9077208ec002808900b602fc4f589f12cd60d8c4ef82a507de01944da40bf8012023c05f823b04c90fbe79e830f0c010a96004808f077208ec04482ad099218ec2fd82a487db099451243b98112002411d805b011e15c4004823b0112023c1dc886b13a10ee6044838b109608ee04481d501df0224004808f140e145442a823a81130ee400483ef0e220c3c004808f00b6233c1f6814d0112023c07483bb087e288c51586850d3e03ba21fc08f08ea28cc34f868301dd0ee61dc800907df023c42943b980120fbc3c480e5108213ec09481c72912003c1dc805b011e27a44f5892513bd0fbe0048043011e053402d861100b6023c2a084e50dd21a348fb86830f6a29044198a3a87db002402d88d08777023c4dd847513790ee6004808f00b60ee45128a07075627da1dcc009011e22ca0a6c04300ba260a08ac14d022a2a2a1dbc39319b90ed62598d2685970a1caeb42b98cb243fa154c69f0e850a6e61981e11a590a46340883c84bf0754b85400991f60022124c51b095d08ee02d88e2845b22747fb422386421db20fdc51b09f1079629883ba83b3146ca764181a05206020e4c36f03c906a6298955482bf035c1114147a9a21c12061c0c3088104fe393814681d3200401140d182d606a2021c29d0085023e0b580d080130024074800f1736023c5f69545080e2eb2074c08f0392057c2898009027e4a0caa280e90d0a129c5d98ba90fee0d0423f8baf02862852074c08f039200240af800f2a8a4a0c5cb8b9101d22e7423f814317290726004808f250607245ec847517c50726047928303920dbc00485410d0a129c37287f509062ea20e4c08f250600240078ba109062e5a0afc0090b1104560a6887e81e303c411a8f5881e339d48a140d592720692004c009011e04fc06a92832a8a5c1c078852d022a050c0af954b101e1ec42a18a1508fe101c595415f811e002406a928302860454aa281c902bd050e04d84dd284a03e405280c10286067c237825f07de0f7c2ef842c8393072423f931a8393129c59a415f99a21e2c6a6411581e2023c941800f2a8a04540a28805244a57e4a84882b08ea316a0a2c36925ba4e3464241158c9e3232078c08f2a8a4a0c09f800f022a07641db815e81cf0b2c9c640d58012023c09f800f0a824a0c1b7858d0dca1fd406a852d01ce05140788407166505165bd827b1625039e2a086e50c3e04fc00780b523e2441c26e8a1501ce0da42428c9b0772318a073cca90906323206ac0d501ce0d9414840f19622120c40295eb1611035654d848315250026047800f01aa14540fd852d2a8a03c40a2847511aa1c840e481a7001208b46694145827235bc3c58ce2827308ec66e8139028908ee28a823a81e314b428a843d04924b74402880b101e48943d680f10572317a078c0f108d9092664e8ca301d2319211dc6850536540a0fdc08f01aa04fc007954508ea045449f81d995ca1e2c5574115953a2a5c4638a8e81e31a0421f4009a5ba20147d2800881cf2bb413d8a8c81ab023c09f800f25060354322954501e2057c0738d53080e332a073d707022a039c6a6415f8b6a2b5a06ac08f2506003c2a0861f02be03546438d471aa2354c37b86870d1a54ea06ac08f2506003c0ec8b57011e15041b792830dca2c6c3fa80d483b34a0cb838c8b191a32145888485100a202c63b879f0f5a026c27c94e7021a31649ea832911ed057e04792830c3e5c1c1cd813f02d6003c54983ed15aa2b3c56b8ad10d0e124c11d860509c2202c0ec87ad0e6e208c2528707013624443468f3a822b069c24985270d0a0e2ca81869f1026205c40c81150f564a142529555096e04dc231855481e331645498c8501d2321a047c15f011e03c45db84751771068634285150ed2) (ReplayFast.packedGroup 6 0x31fc64984731915079665486811935054e009801f25f9036e49690ca807f1b9c91786e4807b00f401f8cf0807b00f400a8abe807b00f4002848500223462066c25301b609d201fc2191a0e00fc23d8d1a807f34ec08681db07f6343c0a98015157e00fc1e194f127be16643da84ab0f524894066403f800a3464290824106960d1c0ed8c750192054c1fd80152eea116428284390a96153c32e868d0cc21ed40f280ef0d8a03e459480eb04e21fbc5098321007d086623f8cfc83cb33c468a8015157e14cc68383e30d3e540c40c9285096e124c687403d9a2a0e2c01e844c82a7054c023804d01f1054e00281e51a3100560028d1902a600540f2c0c126f100560028d190a42054c00a801305b64d6c29e8055008e0484026868d102a0d1c0e5812903ca343c68a8493142631d427387b50702086421543819a0e345429783e109721e7c3fc84d48433175c11187f90f3e06a20f2c0051a3255b400884c70662127c3da8cf12a8245fa0a9c0051a0e346429081e51a2a55b40a98b29196e309c509831b070214d435095330b061ed20f2c005043234649ad853d0962343c24981e526ba072c0c6820483cb001468c8521068e0e540da8cb703ca284c08d83b1068508660028d190a7a14849bc84710366132c63a834726be32dc0e580a5050e086450989011a29121600285211a31120e2ca940c88ff11cc683403d8f72343c01e8a13026206a201ec0051a1e34643dc809b09be06a41c58531096204a401e81a3064e0c3c3da953488fb1b2c36681fc88f301d41fb4235914608cc11a8f5688eb00dc2c2847888e31484b04446d986a476c5664441acba49ac9088c10887f147c9a241df872624840ef440780f65242013c02700050fbe2048a148797147c38043c1aa52511a1ddc005173e2fdca5f8be8876f14e4b074387a0fa06ec7ea434186822a5c3408a9c86831a0c41c4311907e19ec3de933723d10c0e30393e6854b06ec122425fa2d6103c20591b084b700143468302848b001452e423b800a242c5a04213800a33b418f8c7c83d307a45b78683163d07a63408685164907861ba82c90422090a0ebc71d2bf1075622f8c9a83a705145cd414d89be154209cc28b062a1d7442f40bf8d0a47dc0cc91a2811f14cc0d3891c81130014598873516b5020e34f838b2a65019698381fa80bb5dbc302860317a5016e18a825a80870014b3e400f8c0a180c5db40099a060016032800f0012001402181d703aa076c02e814d00b6260a02ec00f00ba04e4002804303ae00240ea897c80bb01740418089011e003c002921d0012010c0eb89d504f226fa047c009000a010c0eb94bf0d0e201440592250ec2511c0f44089801e001490e80090086075c46d4083800a003c90e80090086075c0ea839b017e09e44c0405d801e001490e80650012010c0eb839b011229044e3828510dd010e1f780430106017409c808e8107001402e81d314a1017600489a080870fbc041804300ba0784032823b0626084c605956d184108ee0328d092ada101c6584213a97e0c4c4029225288e191a0f0c04300ba002404182131399010e0048043000a07841dd89e083c3002411d81e10012001404194bf100a4894a238a0903a62ad211dc005139a074c53e41e1800a282c0e98ab68393211c12241bd868e072a041c3ef000a00240078065048203241a08d3b1a2a0d1c311882f0105034626a87f90ff648943af951d0db9016e14289ea800b016c00283ef037a03440f081c926da22020f0c5130a2e327202dc3ef037a00140688c750a2e023c02d81391522232c63541bd800a023c02d813903c206f41af8005063a24ac30041e180b6001429681bd063a0d7cabc87790f621cfc2d181e1087e0eda0f0c1bd0a5a001418e835f011e0df412f80d3019255e43b987770e52016c955834b07963e9a0dec3ef0379072623a8004837b11c45a2400580120fbc00282a507de002429587e5037a0d7c1bf8908837b284c3fb8a0a80b7016c11d805b02d607840de805d08822144439405b83c206f4032800913ae07240f08065001227344eb805b037a0174ab68d3b13ba27544e5810d06220762122cc250c5230720f0c1e104760912163d2b30cc509160f081bd00ba0b1c0de81e10a5601742a182452e710b1e3e387d1244a1bfca23858f0af908ee941808e83c30fbc0f081bd00ba0024007921d04262174a238279102e3a944df42139412511c40b8ea5141507861f781e0839357fc0e441e18012003c90e87f3142506f60de81e10a5600244c083c107de29f410987790f621cfc54241e183c206f40048043058e145c1c4823b25a218c454a423b87de14ac269823a858f07840de800900862a741f783890a5608ec28982c7157d08ee56c8ab70c6216ba0f0c009037a010c0048983131e265c44694be837b06f40f08851071614b41f783c100120b1c22041e1837a00244ea83c100120fbc23f89cc837b0024021823b070e145c0f083ef037a246c635438783c2002402183ef104e57f4236423b83c20e1c29680090086120c11d8765058e325211dc0090906078411d835f08fa28b2241c1e107de341a23fc35f08f911c628b852b08e111d690e808e88db279caa5893a88c71ccc226c81d29bd11061e089cd184e134c60f443f863a14b443143418682284a0f4c065001e275c69d956d021a))) (q (ReplayFast.packedGroup 6 0x34ec0c987ad08b2425c2528435086604dc1e443a7881a0e9c576806315c510361cd86e70f9a0f8c031869f0ad65a740948b33072a22ac3a842af86fe207a112c3210449088e24c8126822f044c342831d03a20df41af853918a64cbc3ec87750eee045c395869d025a1d7c37d8037055e088c2c9840c8be718043b286cd12021532236c6e51bcd11065e28d2d06b231e205ec0bd08820754236934101cd11b600d827f0c65110600d827d0c6502f605e801b088209ec8148bb4888309f405e43b1876214f4290846f02421b5c3be433b97e64e345f342df8d3e19c20e5c05101f106a6b9487e6817b006c05e91db183e02f48ed827f20522e2205ec0bd23b60cec0d481cb2ada0b7c01189cb0a3e00444e785d906321a8436387f9244a1f4c4e942df867606a40e5956d23b640a42c182df04fe2dfa16fc2df062609fc5be42df84fe2e3a0e5d1db205209fc5c541a98676018c0d491db188906a623b853d05be06a40e542dfa3b60d1c1ca84410c520b7c1208c0e88830d1c05e824100450cee19d853d072a072cab691db184230740d4c1290d3e06a48b99264867702f48ed89cd0c8a302c60e81c905be30843e988190df614dc60c831b0d42189a09ec31b067502f60a480bd23b606e42368441027a30e2220c62923b651f460785f30dc2206494292c31852137c9ad40bd876251f48ed84410036302c13f80bd16fd11068ed8477088204f461f4441a3b611dc00d8c1d070a51f42208817245a556c62245f3a3b630f423d85f323b630b22f9d1db0a7a1cec61b847718790896298869f044915ae29885f32a1d0cee35083850d0216448e1833b0ff1035607680d488c704c4a81917303510e9e1be84632df10d1600d8244847b220c535860515ad08a63798ad4842b04c40998aac80370e9c00d41e3a1161b3a0dac2bd0341062e48790c482af21240ab8eed02f63afa0abc17d02fe3fea00dc01b02ae06d49f7868f01c211bc0c541b582ae02dc060828703161f0c9f040898a260224279418b8f3a039438880e1068a13940c5415787220dbc0d787950369006e1c8836f003606bc0da84fb24724f840e5882f0409006e274815f072203041a180c7016e055c00d8295045215cc2b586af0429062e1c89283068a0dbc02186b3031603041a180b7003608f411491350016158c2b591f307be4a8c94b91b722da474422283fd08ce1daa0c5c1af036a062c0f1435b89ca1e5c309401b87220dbc3e093e10396041c00d835b0a0251b23e0c39106de13ec28392b128d91c161cf878b055a1c143dec6e90d1a1e5c88747bb89ae13cc13f84b88f7316642cf86688e13534c38493c68f6350ec9c047a98cae194432c91fa8d83063c36047998d0616ba30bc0cb0c2e116a176c42305d91a9620587988afb0e4c356894e889b312c4498b32816b32a43528ca10afa02d454d8345089a31ca352cc9b016a2a6cab687a90d4a15f41a2868d093e0cc434091a28f5315f405a8a9b068a1b9a352cc9b0f5231cc2be80b5153651f4631813d0d4a32823d4c0b515360d142be4005800a310215dc00505751e7e00289168047001401141cf800a073a3ccc0052b711e5e0028ca68977001425d478b800a58f23c4c0052c7d1de600291388ed70014a564769800a337a3b2c00513851d760028a88891300142444753800a25ca3a8c0051af11d0e0028d56891f0014247448d800a123239fc00518291cde0028c608e3b0014666470f800a3302383c00519691c060028d308dff00146a446fd800a28da37cc00519b51bae0028d0a8db3001462446cd800a2fba365c0051a6d1b260028ae68d7300146a746b1800a3442353c005158d19f60028ad28cf70014555466b800a2a62327c0051575191e0028a0e8c77001467c4633800a33b2308c0051a2d183e00288f28c0300145cf45b5800a32222d7c00513d9168e0028c988b1f001464f4589800a31c22bec005194915c60028a3c8abf00144ff4555800a290a2a6c0051761150e0028a728a8300145f0452d800a2f5a295c005177d149e0028be88a2f001444c4515800a26b2289c00516e114160028b2289f3001458744f3800a2bfa270c0051661135e0028b4089ab00145bc44d3800a2daa264c00516b512e60028b76896f00145a74487800a121a259c0051ad112be0028d66894f00146ae44a1800a3352242c00516c911fe0028c2288b300146aa43e3800a35c21f0c00515b90e060028c9085b7001469e4219800a34a20f2c0051a4107560028c2e81cf00145e540b5800a039c652852129120754639928303ca187c05a868d220507561c581d513de039c64d832324a632a20eac38b043232846548005194a1484a448ba10e92322c69d810d03a908660028ca50a4214ec26d82190a99039e0028ca50a420e045d083e113de0f8c650853b09b615343738ca919360b6c1b480e687c70f844f7821907c631cc654844d80c6326a1f1c3e113de324c1b78b1b0fea301c4498c6287c30744639838b2506322c1c08ba1195221a44028749244a328416d95f8870300148148ca485b7001434a8ca50a763a84917836f009a1a84631838d05b6136c26c8787024e1adc3e5800d052a4ac49fd830d01ee126426b826126910b6e00284f3194908660028ca50a42086454d86e7245e32a4594810d19420e2c0ea4219800a329429088b50292) (q (ReplayFast.packedGroup 6 0x5140968a60828b0e3c1b7805724ee0bc498e80a31d42030405b82fb0a4248bcaa29283067a3eb429d86ad044610ec31c96e8825b015c1c7927705f65514941802301460cf45af86952bf22074399838b0a72500413980d3038611dc0988d648257028c941833d019a476c02b869516ba2dec1b386830a3a1b4c40292252bf2297a066cfad164a3eb41c78057250649dc158830f025a3eb409580a3016a476c02b86952bf20332096c695102e206491686fb2a36074a095c33d0145035626f88d90136035407b40cda4ca2a52051c0a309aa015c34a8fad25060ac400d82450a720e2cafc8817245a03343419532819b180496e85b481470e3c93c40578146015c26a40a380ae028c19e8b7a8147015c8ed8fad014629841c59283245e14845af810d002207a45b793a516e9028e370805706520c3c7d680cd0c8a17a43468b250146476c5b7812b0d0a285487d412b81460c3c5b7876d02261a143fd90230f561e1c9fd84ef08163cd2066c0a323b6265c4f8838b146649ac40c86fb0eda28ea051c5d916a5015e0518b1b0dc61b841d291db06520c3c7d682b11d424a0c01f85210c3e0304011810d019a02d45ae83670d06147493d94d710160a2439487ad025608a402b812c82570e4c34686b7024e3a748819089061a4ac40b982610256297a096cb5d0c160de40088beb107a2f32066d28305621b34066868306ce028c58d86e30dc200fc08692830562187c1d291db061e3eb41c9800b0da21a7c402880b244a1ca43b082ab05120cfc98e926b028a04b452b41459d42030405b8521250603dc3e2843b16c61a3429d8e9d2d3d04b637083292506008c37182b10c3e00fc750830f1f5a0214076812b821a1a340c3818303763f62066c0a3019a201491291db1f5a29347d692331639033694182b11f5a05145cb84770ab902ce0fb8693009203e2051cb1b2a7a12e43708329061e3eb40aa812910820334158928300461e5c279836903c6183c33585b50b460514095812d0c1614748e188051016203c6bd869d0d2e48a43d695bd070205b4218862d09560f2410f80b30145078e1b480230252210428b82450992134c305851d2386044c1248d7b03c61a7434b8585078a176c242862f0fb90336370812901a61aa4177820d10820ca47d683930f2e1a341ad8679019a139406984eb0bbe03dc20d82a521ca073c87d44e5854a43c21adc2a506b5055637083291f5a057c37980d302aa1bd43cb868d09ca41f237ac3292506008c7d680f70bda1e5c34684e5203e141408984d282ab034c37a815d02aa0d0c07a46f58dc23eb406983a507261aa417787970d1a37ec131908f08d61212379cfad05624a0c3cb824511f21cbc91686f30c025b9429646f38992547c402922911f20912377c79707765d6c96e851b0dfd1b861c992768d8f1b1c366976d16bd1b36302860315f11b1e5ae8b010c162dea354c393120d1a8e2239461293a123a34cc5c52ab11a3e0bc81731fdd19c6762816d1db9181e6928607179d0e9e1d386490c9a4802336d071230a05dc78f4317862e0c7439b46558dd21e5ca8a420986c208241d0425b8dd2096a315c1312c9918a62f187250bd1184e3098b668c4f18a43158b0a8c273a7c52f461188063caa2f5c40f128d16e61a081d10f6915e620d9496839304540e881c88ad746540ba907a8aab13f489744ffa9e22242257c337095d133e19187b2895f15d42bc449980224f7a1f1c3e30812211222cd0351dda05bc7fd444da06e05bc7fe44358a725bba219d17d088e3d7a206cd470d523322116c89d045a3ba40b7903087df02fc6b643e387c6102c1fe8f2087c73c5420291a6875302fc69c43a7a416195490143838dae52621b5c4ff24bd0c1e887920507de4722175c4ff293d0a463d78b288273147cb5f9500826f04bc09e405d826e2dcc02e81d1026e04e41d48b33025e0a442908751027a0f8a148d3c9097104e6308860d1a25017609b81d116ba01743088d1308e2343408681d10c2240a45e08521007a4b7440587ad0c2200441488cee80bb05ac0dc86e51f5a01740b1937b0a7614849178ea126a60044010938501ed017609c81b9026e1b947d68b33025e48bc160805d0eb235dc3598d6d0d02425202ed0290c3e14840088a152e7617a41758b7b027a0172175d06b0812420a09cc6e51f5a2ccc09781390dea17ac3368b5d063640a4b48861f07be41742229056827314849178ea111120084175413796ba04dc37284631aea40a446a8bea826f074409c81371a360dac1d492d3166635ac4498c54827334341b583a925a611346af413796ba147429981d1034e04dc3088471021a341421886811b0104de1d48b33097248bc086838308bd02fe05f813907c502fe05f9029026e2b8c5f591db04f2312a09cc0630ea104de1d3810f10fa02d205fc3a7011f02fc299808f148e554c05a88331ae9023e05f810f026e0e6c1b180b5063e04e45b6808f16ba10c45b34139816a1a0c1208d3b26c60d241a3868d021a065c26f8199031a133c09c8f0d1a662ccc202830726de463209bc10f016a008c69d810d099e28e2087d55303b6008a05fc533034e15543a88363017e49047d5851108b20f8c2dc8431095d02fe3a8836307361bbc3a980b5063e1a0c1f1825b0d1a124c26796ff0a36579c087808f017e47dc34c86a31016) (ReplayFast.packedGroup 6 0xa8e012801f01d5097e12f842f00290a6e3138612850b120400a426f957a04c4689423f87de3432109cb73017e2d0a107c65921ed082632b974483ef167c98241e5a84e506c13741e385da02841ef41d583a20df439541d3a01e431c0bc8f0c839b50f416341b983720fca0e0c09b284a137c46c80e3038255a4b9380512e1e198a0e0c65f2922056a0dcd4912d064a5a0d4c4cf2e3d057eaa08f01080a45da0adc42d03a60052072c7b927bd035e00d815f072e0394420828501ae073427d889b2c11035e0af80d7108204a414291db0352476c142815b01ca476c142816b268217cc362831709aa0dfc1cb81cd0a4a210409481b90e6e1da443c86f8837306e435c858f25ba0a2c40292250ec61b7c1728625038106e648087350b6906a62d786470abe0eac2b8415b83ee16220acc433088a3d7209fc42b07c60052073c3c50029020e299808281a30e1447840bd86421a7c29880d081470e141ed4015802a4a0c05e801519e2076c63380a3156228546738ce90a5252fa051c0bd002a18cc6788241068e052421f88ab140a33a4273812902b604f40dc4015817a039c50a801b01463394673902923b62ed460c82a30029039e07380bd19ce039c09f80bd014640a45da8c1919ca0a8c678413f817a039c67280a319ce10c48ed8ab1071614e40d39029176a14846748519027e2ca42f78cea827f02f467291db156233a428c8ce70a72069c011823f19d614ec67892dd05e21a0440282ab2452489479e84910aee50b417c88de81cf04fc051902901ce2f3400d8ac91a46056402b8c31115a34fa0acc13f0146039c00d8521067e078c50e40e781461484371929327920e3417340a3817a18cc0f2801b142a1a9c0ac81d5071e0ac405182db01ce06e41b482e082b302f4319801b0d4e28540f282db0a3a056447d80c709d61c040d490cf1e9e1a042ab844b100a1b3a0acc0bd0c660b6c00d86a7142a22b4073413f896e04fc104801b142a056432282132052187a09fcb530412006c50a81590a424904011813f1582083c91682d0827f40a45a98209027e148492080230036285491781590c8a187c14d922d05a22b145348681220609ec160945514fd0b46ad882d103710a6e96e86cf0d022f1a109c68d1436440a107c13f0d9e1a0468f4209817a339423b8ce682b340a430386030c0a2f0a09fc51b0a3a347a05ec15904fe04fc05e810f205205642728b9506be496c5e240bd827e40a4928816b02b202f41bf84e506460e843b98775244a48b4935844106f234b20acc20f074a084c1bf84e502b22b2c50f956d0372160c50d83c882b3083c0ac8363053604fc1bf84e50646494c18c8d1f041240a45e34319827e2b1446b91db178e09e4616429b841e0e9410984e507362624ab681b92fa65abc50b420f842604fc1bf84e5041e0a6c08789e3063e494c50c429b841e0dfc272832324a617841da8772841f14e4109813f09ca287c290902924a2083c69a81b90646045c30482af190204a434a888912a20a6a109c13f299a0e920accd3f02b20ea409f839b09b64d8a0acc37f09ca287419192531a6504fe09f84b9092a09f40ea890304fe039a09fc13f037210ec09f81b906320e6c16d836302b104fe1cd82db09e204fc353837d0426075438284ee84270dec13c80e6827f1254393813f04260752278c37b01ce125450a872704f207521bdc49506f602bc50a437b892a0dec48181d486f713c4109c37b07360b6c10984ee89e3534424ac49505b628541bf839b0f1613be9298700892b13941cd84950b061ef21bcc4e506fe13bc929870109ca0dfc27792532052076c5e38ac506f2347a277c39b0f160c8c08744e5942a10ec0dc956d092a14f4a3e852109ce152a24ac2db0d96018c380443b892a10ec50a91db205212a46198279179d12a6350868309e11256350831905b60d8c8e1870088771a8418c843b021e3204b7f8c7a887728540b585210876160c2739344887740a49288c81238631ea1edc31b0d421644a9987fb09da12a21e4c31b07921a84a9985351a590f2624a84ed29950de61bf837904110e965a98b4b00c62d321bcc30f25ba09e441b880503723cf4583422d845a008a1adc131025e2cba18ec4d7063a14121acc5310d3e0c8c15741b986b232ac1bc8aa1037227d41be835b198a4bec9298cbc86f332ec1ac8cab198a1c3c8ed8c0d06c60f0465e435b8e1e28548ed8c0d06b6511c65d435b86b232ac6628817245a579c65e43598036285438783590dc618341734359a50632e43878cc3017a2a84662851d0c0640a45d3836907b635ea17dc0b904e506e60dc8a1505f50cfe59482e685f71c3ca6682e685e3281465595b115610bbe32c920085cf1acc65f8002855710c4a77951e854b511c242421b8d420e1418a828b244a1d8c02d87230db60b9c3ae821b2aa1033606680b485130d8c1b4852a84331a8437c4159843218ccb57870e81c314fc070815884470d549ac421f84d65bca0fbc70712021ac20f1ca15198656c456441d781261b020e9c5eb0c223c7a0e1c6570015061e0c3817302de3fd20c3d02f02f23f920aac13102662a920a2c1731d7d04b62b2979a8257297c5b681d716f50336341922280af033405191db00ae1a5494182b1025604b40a295f924ca295a0a2c367102e48b4a9c835915f104b609580a323b6))))) (q (q (q (ReplayFast.packedGroup 6 0x5a3c1b4860b100a35ec91286dd0d2a2544bf984328147045c5b9808f0146087401e87310a4252245de968f1a1109662909489177a09042718cf71572147430592dd0a7235ec402825924525d9213ac0ed1f7d08760b593eb0dc6078e1b783ad071a0cca051c08f16e6045c0f1821d18423014371836f02261a141d680a3071a304a10ec11716e60cf459f41e39a120cf46234117811e05ac1cd832303c61a3408b8721043a09d462380d714b2074419b90c684eb023c0f1821d022e0c8c1bf839b24a6074427780d7161908760f1852129124dac13c833b100a489431a41178a4252240478bf31ade328c08b82790aa5078e04783230a425224b0484f5021a078c5f9836104f2154c62881d501c64eba0f1c5212c1204349c880b709ea0494047832306fe52241b1821d04f2078c06b80e301ee02140ea8a5a843b0d8c1918be724a6470c0e8871308ca29c20f1c3630646311c92991c303a21c342328a868217199c203813e811f26ac0858d771ada146c08780b524f62014912868d0d0e1484a448d630d3648346278b3301ae55145748d130dce10ec04795468217042c5ba412189be21b4214410b821e1484a44810b02360484390868d0aae032405b846f127a03dc2ae807b09be0656214815b029b16640f1410b8a4206cc1ae834706924de405b8d3b021e1c843468739029a03b40ca893d0136024c26683850322042c24d86d3100a489413a82c50a4206cc9af835d245e52245b1821d0a6a511c386950e84eb0d2c1a3966104ea50d44904385870a0d120a6d379016e34ec290948901ee157445a84df029a593c0e080ea8abb03dc266845900f6101c34c83f68aaf03e446c8197292e079c26683448aa72bac06b8c508a7f11ac2338f9289cb139401e45339dca0fbc775453188924712294c52907fa0fbc78345299e020f148bd45259672074452a451787fa434227fc3fd20d113d6290888887f30fe4a13830489e31acc16f8002843b32cc6808ab9177a087461044ef94b2294452d806314c1092e12583c907c63c72125cf2907fa46ba0c6c18d04964de2275c3fd1e61023e5ae808f0af62fc2272c60b15e9134662f8c6500ca3172241c3fd2365116622c91ab07c63c6222cc3fd090510ce6808c1d110a2ee20acc43308920562142c405050a33ca007c03d001e13445e0414588b205140bc816d1da905160a28fe889a318142ff8b5c899f15f407544cda826115c07c416781da059a1fdc3fb21d50c5627d84fd062912de25b90d10792437a25bc3ef07b6433218ad34709990b261be84d685170a8c1644225887224ca05ec22502da02f2068c6a10d060d9c068405b8516016c34183152925129e941802289431e3407b423d897208f401184b91422147c37380bf279228fa177c65705dd08861108393248e1f8224cc46708d23ef224ac6570755124e2db84670ca2117a248cb3d0d022d12247c455091d0d6e1ad8a5a825704ac05a448f8cc2097a188d43b0621123600190bf0d7e43aa244d26d27bd121e78d83c91e4d120e1e48f2488e70c2c239448199fe039c679447b88561f7c3d2840a88bf0fa422f878e88e7200c184440fa632103a22fc7a50811117641094aa889b525c3a280f686270c4c37f43c197a61134011837f06460f045c280d714d607449298bda87832f445ed885b078111360b5852d0046043c5cb844d17aa21f45e9444da99a14b20c5c90f03163bbc0bb90368897416c8c284b52331030e14783710442030c8a7839303e6090a220c7b924d910fe0fd8a58814f58a4053845c85ff42a417f95c7251910ee69d891f03324d8a032c065271910dea6f86b088631e2426b442f8db2511c253442d8e7e511c25043fb87de433a1a2d1cf079246d20eec53b0aaa0774148432f89fe04e2173c2e714bd075e0c78195832a14840d9834926f2066c05b855503ad0abe298869f055d063e0c78329064e066c32a418f831e0d141978093248254dc1a184fd2e350d16195850509c20654a36834509aa1444b62408b87f6022a215c3fb0bb5103e1fd848888170fec247440987f612321e6c3fb07990f461fd83d0879f0fec1e743eb87f60faa1f4c3fb07d10f9e1fd83e6878f0fec2434015878e0052202c47b0029100e239801487fb102c00a43ef881200521f1c40500290f6e201801487930ff400a43c5881e0052172c65905c9079695381e4876b1a3c338429189b60a42178c2f121dd054e1ba81528763102435141bf86e606fa1d5c0370d490ea608d83b0838f559c0e3429985325b721d2c65b09050bb62cc82ec84c70e4c131424d8322093215fc47d057d0e5e2909379008e48f21c2d4972ece097a0aec15d01c6082c354437d8f3e13ca10dc53507c1034606884ed09ea1b4c10d8804804f009c81842ab89260aaa1bdc2d50d66006c0b58163025e54bc941852129120b5435986e30c3e1a84363800a86f30324011423d8b4a008a0fdc45f03f61a0428d83390f5a5352114c23d04510d7e2a98498867f234ca7c845d09a210dc35541678042059a0b2c13f056e199a038c07102ca4f740b043198f8a09ca116c19f04590c5e2268eee85e341ec0b98f2e802f005c00f809c842308443e280f485cf176400a42e58ca2466a170c6590f250b6e05680f485a355ac95642c78c52097a160c5d30b8e04fa0afc15f00290ac608a813107fd) (ReplayFast.packedGroup 6 0x8ec004405b91f600240a3801b01f2032402d4005800a0e6c3c580390bae0dfc00d811d03a22ff4364411d89aa0d8c0cf403987361ba40048039000a0474312865b0b82053c0e880232eea148c0648d3b01de1ee49d481cb04060cfa0a7c4d506c60dfc00d83e10a6a1b7c40b922d271a296208ec39b09aa1ba401c8005023a1e2c2eb86650bf6422c08d411d819e074401181db0f31046e26a83630daa4be428d80cf03a21bf2067c01b023500161cd878b09aa0d8c1bf801b000a0e84069877324520edc9298a5880730e6c00481d9029e026c01c408983b2053c01cc4dd0181001600d82450a7200e426a836306fe1ba43c583a124ae1dcc3ba8625000a489491686650bf65bac28d842e807313541b1837f00120e4c140837d0a721e2c47283a124ae229c3b9862504164aac48c82270dd20cdc1598fa905e61eea004c43106fa0b2426a80090072069c08e80890ed2033c481871d0e921532044c08901a6239c289408992061b14044411d823a00e40c7835d01ee03e40648143099a1ba418a411d8072047412d437d80360912164c0090592006c3ae803904f223ec2a1432d8192504a164c039065a5344164432d8a720cb48ff842c865b205c916832d0a090d7615d8009097209fc01c801b06ba240c2a1435d801212e413f803909aa0d74481854086bb0d8c9198817245a54e4481835d2a6e0eea1aec903019214b2004c6eb0072002426a851b0036193c383920d2d8a205c2c4922d29a20a249c640398a2a135400d824509c200e426b43578a9a4b7438e4353828607620d3c01b034d0ad6b0c82b52cbd0d36a4a81cb8096072a196c4d3297e135218ec13302622abc0fd8aa6860f225485f817720610a4620783e883bb0324311893281e303c41df81b683b30774a7181dd03b2053c148831d097203e407b80a500360cb4125877f00f617142678797060d0cb69e28051292a4f7c22083a6863b0a440ee80f701f20c5402880e4862b092ca40816485230a4411dc14703ae08ec12d4291ade207760ee84db05220ca4374429183ba136ca9386e884d3179c38d83ec83bb053c13481dd03460ca418a8b290dd107760ee838d03ae49da0eec6e9029e0772134c14f253e09a4184832905221ba2155c5c50efd09a6356877e83b3051c34641d58c9a16b423d41bd884a15420d9cf2904960f148eb81cb2929069e1c5837f0c9d0686004863108fd020e26c8645011e137c01184df0962191412081db015e4a0c0648d3b01de0d7407c810d26ae0cdc0428421084a06840d381b3141628ec427884d010506ce0fd803d10fa27c20d3c43f132d0686346856f03420d048bf919d07623d820d0c68d03aa04c43da9060833f15c437e80230b9a01920cac4070d32506a060c0f9018203dc0cf846f00f6065202dc245034e016a0c4c07b027d042eb93810a816312ac252810d09ee02c40d7414981f20496b93825e82371a0452c40cf819e34ec362921d023615343e282791609047ea4e83ce81bb15ac877401b870a006c057c0c90482052469d80f9068e188c02383568037006c1c2853d0a420ea49bc81b3018202dc14381bc80b71414264848509a6135427985130a5e146434382aa80370e1400d8471023e04942c186d7070601c407b401b815e031c060831d0996016c00d832d00461a342b781e9218d02be06b80dd015e0df413440dd8a7a148406e405b870a14f4290805b01bb20549bc877d068e0374417835680b70e14290805b01da4d7ca4c81890365016e1c280c1016e0d3400d84cb065a035c0ec8521034214f4011856f01ee1b5c02d84010152110a1a6c52106a60d341ab81b28887055c784802102e6417202dc4430ade016c1198ef688872bd45788b0309522bca02dc56f02e605e402d8233207e0084801405b95ea2bc45818af315de4dac02d443ba4124672219cf0102f240221e0c3370a510e160ec831d84d2035c1be42698036135a0e3c4e9038e222406e84fb037e030422141d9a05202be90e801b299e522406380af021a13ec0118269063a58bc1c284d50a0a13840ec84d2870b20bc221437bae4e04fa1bbc0ed08b617da1b2d1b3079247321b0c05f0e1623f21adc03501150cee19d83ef0792474a19dd1b907b646a2181c02101ed09de341827685270b4c07b425984662f8a10ecee507c643320dbc3c1176d04f609e83c907c63c5a09ed1a907fa3c8a094c5212912023c08b80a3003606dc094810f1f5a1acc322861f043a0da437b8739001615a41bd813c836f2f7c23b8bd48253023c051801b022e04a42909489011e191408b861f014651b4086801b28aa015c18786b3043a0da437b81b700161a84268421d9aa60c0c67141b78d661bdc39c8721001653942b4813d86ee334a094ca5b16b22c845ba8b0d06ca10d2051c0a3167d045e0519283167d028e04786450736028c0648d3b01f21b9c9b1836b032e4a3421084e68147028c0478521291209fc5ef96bd102e48b4aad8bf28147023c290948904fe2f52047c11716e6023c0b585210252028c359813d0dc657bc0b182a9213104f66848cb3027a00f2051c12901460dcc27a81db022e1484a448fad05262ef455c8cf71a1200f428d83690c1609646bd8c210c4a06da094c5210146582408f84f5024a076c08b808f291204a41c1835b1f5a2ef455c8cf71a1200f41c585390a36)) (q (ReplayFast.packedGroup 6 0x9cc16d850f097e125c2ea825d0e590e0e09f800d05b65a7c1c1802c87f7003416d828c87db113409f407d80fa0ea21f4c3db20d10f8676683ef1da50f6679a83ef1e310f5e0bc816d1db10b6e05482db15850ea6b9483a90cc20d143bf83cb8342563a1d4d72910420ea43bf83448777068430f43b7873e45da1d4c6610bd10e863309270872f4b341eb845707b21584aed815a87170e2c78983c91e3d003e11481d1001d0e2e1f183fd23490e0e023804504890c4632c865723c503c612380f083cf102ca4e96b483af091c046876f036d06f68f383ef236901a60348dbc835f236405280f681370e2c049809b03ce06bc12183f303ae025c13d93d3070606f4188438b835e026c0f3809304860fcc22b83448623433c1e490dc835f026c0d7838b03ae1dfc2e7831087173ebc0d7438589ca2ce20d7c1af0592075c04d84cd068a0e0c13d81bc870746141e49178837b13341a2839f03790d161a291a507b646c21a2c3c907de472a0dec7b109220d12002c1bd000906360c68004811f023c00240a3814600121c0c4f50009048609080048107020c00242ff85fe00121bece8b000907060e0800486eb16cc0024371872e0012038c07100090cbe197800486db1524002436ba99a001206ac0d500090d7e9e4800486bb4d4c002410f821e00121abc383000904e609c800486a70d7c0024351910e001219fc36b00090cf62aa800485d70bac002431b88e2001218ac3cb00090c4e39d800485e70cf400242e98f9a0012172c53700090b26a8080048023004400241e783ce0012126c24d00090aee448800485671c5c002402b80560012156d22f00090a96bbb8004851356fc0024285aaa60012140cea1000909fe9b1800484fb5264002427ba8ae001212dd3eb000909169bc8004848714ec00242418a8a001211ec4db000908ee26c80048443137c002421f8a7a001210dc6e3000908662a880048417153c00242038a9600120f5c54700090786290800483b3147c00241bf850a2d742018d04835f00140d795010136437426683c9219d06be7d780052a02026c26683fa834f02bc11e41a1a05200120cfc579031f101c07b4129825200120c0c659206505762ba833705c9054ea0d942704e5053e064811c828719447a0411788ce16dc14840af828600140118d3b019203e402380f5029e081408b80d303b602bc9418645066e15d40ee82e5043e267c4be82e91339053e0028023250640a428f8011080a26f413f8a08828f001407c80f702b6540412f807b0a761154a4887a88287008c1bc814301ea03e4037811d27fa34ea0a1c005004604741a68138826f09cc091c5952b45047600280f9084a108c09c411b926e0012079c0f307fa0fbc79b40f3a37a0f1478d40d1839604fa067c005004204042d98070818f43b40bc8f2c810f53840024053a0d246f425a91a6808701d4a48403f860e3c12004d4b31c2d0016029804309f2001425c8009007e1d0c23b84b28013002401fd28300a500260298087000a12e4063818100120d9c21a803f06261c72004c005001212e42da84770701031e00d8009000a12e4335867d06ce086cb774053800a12e402984d704fa13e2029c087007e05ac0028375018e06bca44850106ba07ac02982208013002400280cf057500260438371000a11b41a880d10486002415e93d481a3031c04340cf810e001406780f306b9021e00280870b1a0342067c38f019d042ea13813e81a313cc00284b904f613e201fc51511f600143dd9283004600140688123007e5482068c0052506008c47d861f09761a343cb953a819f001423640898bea09c2043c0050f75010e58d80050dc90026a9f8005800a002426a801b2506022402180cf0cfa021c28e92dd0d9e150c2fd80c724fe4f52021c00500124a0c08586ff0216010c00284d500120224068812f25ba53ac40e873311f2034c99a85268217010c00284d50012022409b80d1a5061c741ab851d2dca031c39b93d5117e1be2044c00509c2202c37d8805244a010c26a801b063653ac350951b14b1021e00d808680870014004928309aa006c01188bb0086021e33580d10cf5010e0028009117623ec94184d50dde2014406880f244a1e6c3b88005001223ec941836f09aa57e4a7580430432153438e81430a361a0430580e7016100761999454800b00147d6800500ae13e400e9283010e201491282a4810f1bbc26a4005803a001401e8289010e20149c686ea810f001400d864f244a48d40d086e9000a006c3279225246a189433286670b2a175c2fd95f90d2a0e2c21b80870f16007401e83931232057404485890d06422c918408986e6076c0df82b32606156a043c087023a03e2043c01d000a14ac00d864f071600f4064863b06a61d24358401d810e0dc447d800500363eb43c586e904820ab406393352cee18ec49982a30c2a06bc00e83df03c20af431b4087810e0db402b88fb0036031c99a81af02a658bc075408791f61e2c3748005007a16241ba80c70d061914a4481af0dd61a34288810d04923e0c1d8827680b701e404340058736006c1bf84d50dd2001433386690c4a17ec02d878b0112046c4029225246a086c36f408986c60dfc1d092570eea13b4b23405b87361ba4002800900b6022401c405b8736047201cc66901ee042c07c4005873600e4002805b023b) (q (ReplayFast.packedGroup 6 0x41d413e8fcd03762962040c221047a11340f180f9028a10f411083fd07920f0c0b581f108b208a475c804107a6128c3c2871f0102064c76780fd02320a7415381ff1df1020675c80f701f210f40b5819d1e0601dc04080fb017508a611081e3078607c422c83fd0792066478183c3027e165411483a10d7a08ca114c3c3049507c60f18221078604fc0a280f90196574412541e3828a060e0cb8d3a82af001c12541458442001c11e8145089a0fbc1e491d6828b08842ca83cb0bcd031e11e822107da02d601580f7290200ac1a6868d03d21162059c02b016602d43d480f7056e04fc01580b50f5219140e58488816702cc32b802b016a0ceca1f87a8816b191401585e881670bb43d4802b00964f7c322926c80fb01141b8402b8056195c0558421084a106c110807d0cd2086c34683370aea07a4053d17f233a46341d8877904ea3d8203ec03b016a0c84110823b0156021401d80bf019a1a342108095013200ac0598333014e06841c69293119a090403e822908c604a203ec07d0549029e02b838d03b2116c8a5972f243220d405d82b3014e143414a887a816745fc063844522462d748a580b2817f15d411f801b017e051428d803c828b02d411f8113017e344c13781832cc64c8205fc0b5022602fc4478128817f02fc57440ab815600ac07c81a101921b1a055c2210c8a02ac0a28413083e19a410d815683a700d43ff873d06b5055e346911f066e15d40f4918d0876448a0a2c03b01ee03e40558645005608ec11083ab028a096c2ba90bb02e610cc82b804d0409051619b8333043640f2055c2210156086c0f1825a818f11140f340ab807603dc07c823b044202ac063804d040a04a4346857500363b2c78681310681031e055803b0d1a07a477881d302f63b0a055c221066d00ce20c80328057055c0158145018d00ae1108787028a03e41a181ab01ee58bc015821b03e100ae0d0802b0cca0ba407580ab04da4ac20abc03b055a0514110833702ad00ee110803a83e30cdc2ba822101f203dc861844300750516212842103e2106c34681e9028907c6076868d03d247f48e08f7b038b19641d84145a3b247f43bc8fd8818f1a3411081a701f2031c0f4910302f205cc8139089009a1ada09ec0610925031e3468f3b019a19643288f3120823ce201dc083034d00ce2e6803b00c200cc018813d011600c401180c7047605e4030810d0e06190407b814502ae384c9d58493216a440412885f7275a093c16a878d043e07140f088ec827b00c411088d908521664b0e403ba39a3c8c01880f9083e46a4110803b015e008c21e914b03ce589489b403b82f24382018c03b00620d3409e403b806200ec79183db1e6100ee1e283e323a500c601d803107de13aa01dc5c5052500c615f803b05fa0b44144832f253e45bc8f183112f5a4dbc841800b05c607b43a3874b256a4dcc16d84b1048612f49e38453098640847bb914d280a00c42bf856103e24ab414e8786865f0b24144c03b05a246e41449015296e41acbb384b1253e4584241936f0e120b8c0054289807646e42e292b3057e0b44241828903b61e1a15fc03b05a210448dc9767296e0afc24142fd9d1e399c2cc82fc857f08f415f802285a300ec78b8f31059316641ee92b280770f1478b8f2d05b6131c01d92d5028a0b2201dc2db09863bec2c384c71daa131400584bd048636642298eb1253e00ec77f81ed0e8e4ad40f8829d0d763cec3bd82d085b70fcc16d83f0862308f414483f305b715841ee42c9804608f434542bfa0d6434c0b98f1684b309641ed83ef2021096680d83c9202509561ed91ac849b03b41224233890e0ff41f191ac8367139c0f0835e81e317a4100926d027e133406580f103650806261859b027d06f679182331df103c61d383db01e2480412c915481e30f6c233920280e701cc1cb80c901e201cc025832e8213086c10c40f181f201cc0e580f10212056c06493d281e30764a09407380e617a412f80f100e608040768219027206f2100cfd107de3f120dec00706220b6a078c0f1068a0afc2268243049a080406980f1068a172c139825500e60b24410943b0c9606f4625868118a90afe07882bf07ea0d1216dc3bf16b90afe06980f6849b093415f83ef05b64a7c8b442db81a609347d780f6857f093494f915e849b0d14078c5e900e703c417582190cc25cbc126802300e60aac1c5424d81360e2c0e6c36b2ecd03c61a280f10213080c121844c81e3086412f834500ea076400381cc80e70bacb97821904360cf40b5865f1f5e01cc07891a101e901ce0b5807303421792039c0ed008a0d9404e938300e60df41398fb5027608cc0d08aee804f009c1ff4071832213040848070845f2084954400f8342003a0d8c3c920dd05462ba83c0815b01c436b81b080fb0e540a8822e800f01f4011836b089a0ea403e802307765ca4330813f05b61004049836b048207ac003812d07961abc12685732b3a24f43d380ad057d001e0cb819b0cba19841c181e9012e024c16791492bca0974b2282cd0baa0d3c00389192de90e0e0d0959c85b709040f5859d0d120b6c337407d8776086c1d481eb0482198432e972900fa0e0c1fd81a126061244200c40107de0f248ea4401a3560f6c8dd438387f604fc0b5800d08020e0c05bc025016e0dc2200c4b703a204fc037807301c2) (ReplayFast.packedGroup 6 0xaa40cccedb0016074c825419189ce01ca04bc247046a025a0acc303063500e610d83510071029e00d8159018215d407c81910c8a029a0c9c2050489029e3468193005607dc20d85b9084a029a0c9c68d03261ed48cb41938d1a07441a0919682b3030407c809906ea06440118083027224340fc84170182008c48681d90aea26ac9b2911d08961a540ac868d046207a47b0419181820cda0c6d58f2b3a1aba0c1c68d03d2468a0bcc46b1f7105660ac89c682ef3d2486083b1217505664dc96ff137d03060ac801b04422364a12821906d6030406481c08183088404d81af0de20b2c060416b8436199a0acc01500e5055e622827917c9052e19180d706c6052c60886a1238630f20a5c363064609e45d586a123862f720a2c1e104360d7a014cae104ca00a464a81c719ad050698981ec817302e4299413b8a5205dc0ba853282330854670812f15d103fe1f7908481f703ec1f4906681fb06c483c40fb87de0f2483940f18722058a006c00d051903a6222906c81cf3b5c0bc8fea81cb05b476040c78436199203ec8210bc5014603e943101f201449ef8565264e504c063800d08a609049e2805101ca03c2063c4c72ea6158408c407d818e064400b807d2705037e2858334818f5eb409f40bb87c20f1427f40b9878a145a05ac0f701ea01d43a740b3843a0f241fe8ee6812f05640db409396d22cec52b87d516c5016e07e83c907de461a029c1e922fd00be22d81d6802b088411e801500b600bc02997670126025c0cb80b901fe0aa41a6918101660e7c00140b384b6191405985ab0b82170c8e391ad22c601b412b87548167179c9c0859b2d62039a04bc05b0126096c110823d00a65d9c1a6802f002a08740af839f0eb61acc1194093844217a4029c22100a6065c0498d3b0999024e11e8221089a016c049825b005e005411e8221096e03ec359875b04aa46f2049c053032e016c00a823d0442024c04b80ed08b602cc19d865716ba11247b483db1ec902ce110823d0899025e110823d002a016c0178053032e024c226833b0cae1acc3f88fc9237a073c8d64093849a03d4ae38093089a032c9c98401059e07a2049c00710420ebc23c84b701f606fa029c221047a0fb4110832d01f100be05a805b0166005411e822100a604640a08093032e064404b8473096e03f412c80fb017613f40ec81eb294e19a4333802f127a1884063825d0bfa172418440bb844208f408c81410322025c0cb80930176140c12094a70cd2199c49e80c70bfa50d418440c7a732037c108959c81770464006820b0176001c33180c702760a64074941d127903a633b8673273203a4131413b84a650d49928308818f03d41bb83e50a1e522c18440bb84b6185c25680bb10ae142421c94a7127902ee04980ed017604ec14c9641018d050611e822107d904660e593de80a702d4059805b047a088402980f901ee04b41f684cd0b3e0e74a7f866280a7158c2b080b50166016c00a8221047a065c0c8847900a613342cf86630c8604b40ef405384b212dc07d80fd00a60f6c35f812d2359014e12d81190b3a198c9cf8053167d04662b2825b237604642d08663286a03a416687b4823344a416780c681fb45ec1ed917681f70edc1cf83db22f502d602d823d044202d40cb819102d5039e3da9017225a45fc063c2a1162d02d6110823d2ece0d3402d80b304b6005410e815f073e0634134859709221162059c2210bd2016c05a9047071a015c1a480c70166024c0c882c4818f411c11e8221099a072c9ef812d01d206441ce80f8816b088405a84cd014208840c184cc816b006c02d8015047a08840598197032211cc25b824d016a0f6c173906703763f0a05ad17b20d24dd47e340b3847a088407c80f7027e200c03d83f70b9e0c241ce814b10421b1c018405b8166088402d84cd033608f42f483ec816708840cd805b099a08f405a8285016502d607b813f00720adc00386628167088402d84cd033608f4bb381570169020611084cd01ee08f42f4813f00f60fdc41085cf01661fc4079405b833234ea00ac3c301025dd40738221047a020422683ef07920f0c00a833b027e437c0cd8657230e2d741cf825b167100560738221047a020422683fd07920f0c07e80f9002a066475c80fb00b60cac06340fb8786013cb8c89132d9a08cc22c83270946103202dc015033208841e48081047a113407380fd07fa0f0c0de81b7018e1ec49dd401581ce08841e48081047a113407d80fd0cae2d741fe8ee71e06096c1cf8cf5002a016c77c81bd0eae1ffa02dc0e704420f24040823d089a03ec07e865716ba096c1fe8ee71e060e7c67b80f901ee02940278119033a3b3c0a087ed05b2016c77e414184420f24040823d089a039c07e80f701f2029407d865716ba096c1fe8ee71e060e7c67b804f02320804134411999ea034c03b8287005a2acc0a089050fd903f6110819b032209ec07e902f2942416207ec221033609ec0cb823d01fa165cb588119028a08840cd8191032e08f40b5d3cf01d2021a0a2cc590fda332418f86852319046616a80b90d6a046207ec221033609ec0c8823d0bce1c6c13485c701fa046608c82dd05b2459208cd00722b903f63f68cc91996018c66840fb844200c4870819b231209eca5040e7844208f4040844d0792111422380e7006243847b6819101da)))) (q (q (ReplayFast.packedGroup 6 0x45e7eb90ff204a019c234817b092600a48cf9203022e030422f843d045e0bba08bc5ab0b7e4b2c8b840fd80aa01ac11d809900ca064c07a406b80e201542108425000a01ac08b80ed007604d42d880fd1ed616142498f8107ca3d6c96487db0c824bcc07fc0ff040d03f609a833f10ae03f40e290db02da05d40969183025619fc8984135867e215c07e91bf21fe3de40b68175204a467c09595a922a903f633482ef16ba04d422380fd237d04d67b584451efd04b680c9025038a3d0a095c5a101b1045e002807100aa108411d842504fa045c096812b1fae3edc7f08fcb0b6219642c28141085504ae234812b00521c640dd8adf0cb2481a096c06b025a3f5c7db8fcb0cb2124c2c2819d1fbd04b6234812b0376295a095c77921fd045e02a8425047601c4002803b04fa106c09593b7022d04ae09584690052295c09881bb0572358a095cfc102ea3e7a08bc0050252225c25a87791fc101c602a841b084208ec2128e81235e475c0e286591ede03b401d90e91f9e3e8c8b38071000a09f40b68175037640748c893b723c2045c33381ab042d045e34f8ae880e3015420d842523ae10848d781c51ede03b47e78fa322ce43a401d86590476026403280cf00e202b4952901d23c205ec8c88567056a1fc207fc13307d503f622d8b5d076214c202ac06503650016002906f00aa03f42cc80ff20f20f8c84093051db903fe07e8055000a0b2483740fd80aa00148379085078a0f6c76e907921024e3c18590970d76426202ac00520de015410c40c180ce04b2002c0fd01fe001476e8495211a051407f813501fa001476e80370182045c1b0812b20f103f607f83c307fa03f47d78edc822f018408b813481ff05540a580fe82ab42140e28f4480df01bc0c4414b8cb24212096c469052103fe09680ff210a03b47c581cf20f2106c10c412d81fe421476e812d006e10f40a3d2e9293a102a09ac219025a0f0c09a80ff1f5e03f209ac41b084a41e484287790cb23e2c1d880ed1e8904b676e83fd006e12548468219047604b409a4145a76a424a09acedd0786421409f8475025504b620c907907660e948494055884240ec01d841f210a104c83c8edd076a05fc02a9065025a07641ea820b026a050e1bd80f8826b53e484686532412413415e8558825b1f5c1ef904d0b3e4824329908c8257509c82a40c1848608ec1b6406384d656d201ec10900c604b40848063007a04ac19c80c1130e2adc34f878303f605c48e1412b8212018c095812d83222ae2095c10900c6537c40b922d007a06844a6406394c201cc0f0801100c604a2090c1c30232066208bc43d022d02de06480b71265044e7dd9193039e461205fc15d017d0406112885681e31a7c8c740d7826a447c92290a881ab0bd40788334817b1a7c78740b185a601ec2674015802a139a04fc2ad05ae0cda025c41700960276032809c80ff050c08c807e8137131c0b1408f88520e2a040c6b31caa063203fc6b30fe23b6a032c0150432019406086e680cb01940608285055a0dbc9418197208e0202032c09b06ba01940ad807f00f603da03fc09f00fe1edc1b5929707e6158404f80b1065655141b586b3043e0194060808e80ff5514058809f06560dac359821f00ca0304475807f100e4a5c2b0808f87be23640a38455011d02c610f954500ca0dac0d281a3020205a403f815a811f1fc4047409f84be019604f832900c9027e05e821906d603042f480d701aa498404f8313043e0b1c46c84550552023a04fc0b1018217a406b82c70396027a06ac3a301a9035e06080b10bd2166421440bd8b860dac060812d0bc502c60e6841506d6048407b408f838604aa041c69f07fd019606a80728053019401480c103c2023c1af808309cd023e01482e90182023c0a2836f075a0e340b186b305be04a40aa9098811f023c01482e903c20d7c0949511103a1cccb7c8ae100c7018c52c408f80520ba40f08ab506be04a42318cfe80cb0864014c0650052086c04780b1017a035c031969d08c631ac65781c71569035e0148065011e086c06b80b0817b1a0c1b380bc81af33fc0e8801b14b102c606081131411023e060808f004628bc0ec83750486080c07780c91a764ff407c408f80ca00a4094808f04362cea047c1d114ae55b40d0814a80cb00a410d80c11466341c0e88ae101ae06840ab402981820194058808f14663594b458028811f02c403280c1011e04a40d7811380c628b2047c21f016213c41ca967900ca0d8c060808f06b20994011828313cd023e0588645011d02c65b4806506fe03041b18b6124a64e34089830f064619d440280b12ada1bb2089c36306fe494c9c683230cea57f4ab6898c8163274c62285bd1879019610d81e101822824683806518d61a0c0588d0103620ee406b8c1c8163341c6358321002233fc28d811304ee0fbc12440658436341c0d08bb906d20784322831b06e6076c67f810d19e6146c340968f00ca182c405880d011e1eb43cd8011090202c20d8ca092d162ad20d7c3232d160abc1b18ae0833b16c421587db0c8209449d6824f05aa49a20c8c24306b9004e06081910bbe094c21284a1018217040c883a50cbe177c0fe85f91fde036491080590026109432f83a5227e423476e81d32099066e02c80130182064401183352896058c0d083ad227e5c940868129063a) (q (ReplayFast.packedGroup 6 0x11f404280f901ee029400d95b504ce098403180790032001c0148661043200ec20c8021009a00b40d592b08043021418b8467030d006604280f901ee000400d800700ca008400c823b00765c9c0b1802f05820be4a13813f2956198406d402f810a000407c80c9003f03e400c9727000e08ec07b80a50036575c010801f033e0e9409f401f803601940b1839304e20d2c0434019800e0dd407b80f900ee005e00397272ad100060038001002e3ba400c805f00c242c486e8375284d006600080171dd243b424a90cf039603e407b80a50036001c03281d32142169c1a9801900ee575c0b181610726035a00cc017000203e41758019045a032c17f40198002005c77490ed092a433c2d380f900ca0de406c8306802f001c04a80010032005c0c881b8802f001c00c841d01662d9c00b8007012a0064025800105d65cbc00f841d01662d7423588b90086172c31c863f05ca089c1c78057053d007e7cc82091f21006600f802f007a0064235846921c6438432b8001043218fc03988c8803300f4032802f034e006c00c8adf2d16358a01ec02f003e001c00084b121ba11a403383e70f1e1e942048019803202ca017c01f005211a400090dc803f005c0008f94802f019400080ed0576008c0698007002e02cc017808d082e007c19e801b14be51dcb45869502362dca00fc00101a6006c00f402f81da005c05980010576034c00d8b5d003f198c01e862528bd005e00080ed0576001c211808d002e2d7400cd0410159005e003841d084603b404c80950002086400d821b005e0064047914f051648fa000c0b10002001c015801700d63baa00bc0b50b02000405980b1000e00ec05c80f701f20144045801f082601240f78ee71d8e1f8c77092c9002e1f6a05cc00700d600aa05ac001016602c40038eed21ee108420d90d321c20ec43bc8f5101da3e62058c001016202ce32b820e8163021400f800704761acc019c2a90005007e00080f701f2029400d808b00c601442278007009200ac11d80330cd209040f580b1003e038c9cc9435093a5d7c1de40b1851e3eb400d806301a603ac13684ef2ca60c32045c0f9000e00ec00080510092104c07b802b04761ea4331808b00f20e02045c01b000e1f8c0198119205e124c81b405181ee0004003802b047604fc037819f03724a643d480030fe200ce7d682128003001c2128419083e00cc000804f092a440409e90e0809f001c866813d21a900060038eed1dce3b940588eef0c92124c2c58467078e000408f4033800e109407b80f9014a106420f803b0036018c02780331dda3b9c7728ee10b16195c20581e70f461e8476f928b0c820f3c1e681111d66008411b8ec70f7e3b8a019c007084a03dc07c80a50036018c0278419083e00ec11d80650066125486690ad00c2195c20587a10c82005c9d68809205900ce003842501f203dc20f8419006600ea027c0070832109407c80f7083e00ac01d823b0162013c019d0d3216a4384019803700da3fec04580210e06005c81a404f800e019422290cd215a01840e9909d009e014485d85d102fa40b41028ff280a308dc0288ff301aa05bc81640b19dda111477240ad8ca2195c88040ab8d662d7408c87f101d2002a04fc61f0055027600380990189025e07b816701f1023e2f290a9011d01d60038095002901ce02b86e680e30324053406b812a0e0202dc59325164ad4ae583d0808b0184022800680a308e4b124049800e5c9c0ac80aa808b1c2c9d64031896a16ec1f54017a5e619042df80fe802b0194006c381066d001e00385e9001a00c402480ed00a200940148065008a3e1400b865f0632076c00a88af0915005600385e9001a00c402480ed00a2043c0ed80250052005410d84030a490146012821b0cbe019419b857500a901260188065002e0dc200ac073000e17a401880250436198400a807100ca55b407080df03520274024804500d500c6038800d0496001c2f4800d00e202cc3d8845901ee03e40328661043600c402880c90046011c07181a10e5a07441c2405180e6001c2f4821b002a01c4032956d01be06a40af4047870216e2006c2ab000f01940068017000e008c03280ef06860dc2003c073001a01c40328007008e12da003c073001a01440388065000e011c07d400780e601940038047816a01d407693fd0489001e0b6817500e600940f58065002e014400a807104b2016c02387cf10620d5c0ed81a1036a1004003833b0b521b1c10d8663066a124414b81d104a65c02006c07300a200540388065017603dc09f80b9056e1314079800d034e05cc09d816d012e027c75e8f33284219441ec80cd1f5a219a04fc07300a2025c1528071017202ec03281a702da04ec0b982e7025e01c41f786591d6e2ccca108325019a0f6204bc07100e6014405d8065034e04ec00a813f01f203dc0528151066a55b4058400d80e204fc07b82b701f201cc00a81650cc607ac0038451001901c626681cb00ca032449a406b88b6025a02ac029093205e48c54025843201ac03880550842109403280fd01da00ec0678117004a1de47e5402580e20154212806b01fa03b401d8065019e045c2d8802501823e1c32c8041028d009602a8099084a01c403580fd01da00ec03280cf047602b40128117012a10f422287791f3e3e1c7ee817b2b8e3f040d09303013d) (ReplayFast.packedGroup 6 0x7603281a70006000400d8007002e08ec20c8163031600740b9813d20b1007676586510231005e04b803e80130014006800301ee006c003806500520cd40d480a10046078400880a302c621b4359818b08ce03c2002c00d000603dc07180f9000e019400286630cce0024011803b091d00260a180f9015203dc000801b000e01940a48047047609040f5809b0146506c2b6943b00120f5c287831d093a04147f64005800e0dd400d806502c6069c0018001002e01fc0b98004802f1b9c006c00300ae03dc071806503c2222400e40038006005c14080ed001a015c17d400d800e000c212835d0a0e006c0f08011002e0ab42f6809505020d0c1b7888908460bac0d0800d004a5a9cb978065034e55f400f93cd01ba1acc055800b8c92020c005401f82060e8c199846112460c3200cc007029e117200bc00d0dce0092006c0070006107401280950002086c1c0800c8007001c04a80250002005c00c92970006086c0f081a1111201c434c40038006005c003841b04fd000e0018019800e005c20d8190802f001c1ba80170007001c0b580950002006c0f081a10502222494182ad00061a34076861f0bda1ea452f80cd070d003600380650019005e0328017034e001c04a808503c2222405f4017800e0254000806503c22224006c0a70aea0cdc07680548007001c0d088892506027a000c01f0006000417090f9001a010c86f400d801a000c00b80208003001c00680250006006400085950cc200c4076811d00f900c60128661026d0036001801f002e003407b8eef1dd6194443680431dcd000e0328007007a02bc3228017004e007c00c824f001a000400d93b524da49bc9548eeb21be17f42d585c9104202648598003087a0b0c128806d01821d1c3a68f970f2209b4018818121d617b408381f71ff207cc868804100b6428a01ec017004e189400f800d0002006c00393b51dd6437c012865d255216ac410843d14be0304a2f401f80ca00042eb801f028600f4012865d034e189432c801700362dcc3158a5e807b007c32c8019049e005c000801b000e019404c804b01da1f1401e8049009a3d34361909f2292536406b822b0186099c0b190af00d240ba026c65900850126003804b009200f2025c01f0cb2013c29f90e30ef23e6a01ec01f0bae19640768051007a010e233804e807b43540e28f52803f005c013801e804307d401040278086063a00fc5d70002001c00f8413082e052200fc017284e006413983010006054c2d58659001a000400380211dc23bbc7728585085607543ed843d0c82007c0f68ec68043006400b942704e6054c0008007083603b409c88210342065200cc001000e00f4012804b0cc216549eb8065012a55f400c8017003600842f6816302c20a541828347010d00860328001000e00f4012804b0cc2069c20e859527ae10940108019002e009c06e404b800e00f4025804d0842105c000802105c2013c23390dc809b000401e802105c2001c00c8095004a005c00d8065009a03b43c681770202017ca13941b25320c24410821b0351017e032801b007a013407682a3000e0264012842703d648f2028cf4d21be0714866404d8096000401e802105c2013429f804f80522d9a026c007007a006404a801708364a64246404b800200f401082e1002e43e402590d507623d4c0768f9b0ef23e8c8719427216d012e003803d00020084024c42121dd00860108024807b0034000800701ee03e4017807b00b23b9c2498eef0c7a5c9c0374019803200f410d8017061e006c0248a5f14b6292c1c4865917f9012600c8065002e129c02481310251012600d800d002e0c3c00c8065094e00f410d964d053604540c283fe807b00340128ef48043197431f40198032019419b8021070100be00d81ad01ed00860068007012a3ba200cc017001a000400d80070076024c03a80f701f20294b9380eb00de01ec9da8870802f0dd4003400d800e0dd40178019010a03dc000886d001a038c31e81a101de04a40c68003002e438c25a9036802f00bc04280f710da001c00b8001001a038c31e802901f25c9c02780370042119c1b090ae802f00bc04280f7001a038c010801910da1c5400b802f010a03dc4368001001a038c31e80f92e4e013c01b8065034e008400c90e3206e42dc02281330251005e03281a70036001c1588493205d003601780850002008400b800d01ee006c07c80a501d600f407c97270b2a02a42f8804a807b0e4c2ca927304e2089c064861c801b021407b801b01f2029407583930002008401780490032019432d8271001a088a00bc001010a03dc010802f003603e405280eb009221b400c800700ca005c01d9727007a013432d81a9009e062c85e8037076501360008085003201342f8818b0ca22322026c02f010a00042ca80f90152012e30c83150c3500f6000802f010a03dc010801b01f20294075803d0093165458d82f303420e3c93a8089012100f6032803387020cc200bc085002e03e2017c08501f2000409280210032021407c80f7014a000400d800704765c9c037813f01d64a640178393061a0d544a4402f810a03dc07c80012e4e01bc003823b027e4a64019402d87261d9a010c08501f200040038021005a08ecb93810a805b03e4003815b04be372ca13859f06a500860108123000100862e380010b2a))) (q (ReplayFast.packedGroup 5 0x4a40d0865b083e00ac1c0831b01c601dc0869399286a002c18480170025002e032833503520c7482e80bd092a415a004c00703c20044001801b00ca0bcc12d928304360ab49cc802500724a4ca109435005e18f41c6819b0f0d00160a186688007000c07b80f9014a006c00280eb00f600240ad8007028600ac01d87a90cc60004064805d14bd002600180f70036001407c80a52bae03ac000800700ca0024006800b05e2003c11d810d02521e1c7d686b3063a0052005c009000603dc00d80050de20a8c03282ad024e006c0028009001a0074003800103c2004494181151f5a017400c86b300150076004800d0036001c1cd800301ee03e4052800501d601ec02c95d72b6a1914014821b018e0d440779293055a04a4040838d021a0c7400a84672e7a413a00ac2a92121003e073817301c900360038065034e00ec0844009800603dc07c80a5003600140758065001203bc0114009800e003c00180f900120684b128065066a0b5419b85dd005203dc052801b000a03ac03d86f12bae56d400081e100220534051801505ee003400e801f20923b5c82880350089007e0b984b51e7d007600b9076801b000c07b80f9014a006c00280eb00f6575cada800708ce005c833904f001a3b3a00bc1310e590056b0b86af0779003e00d8005000201940e481a103ba000c07b80f9014a006c00295d70002003c30f8f3902e6421a006c03706c1002600180f701f2029400d800501d60164aeb95b5000e019400483af04364f340d09667034e5a9cb12837505520482004c00301ee03e4052801b000a575c00080650142008c0c581c9000603dc07c80a500360014aeb80652b6a0284011818b001a0d3c1a380092e7e03ac03d800700520e6423383090cda08eca4381a12c61003600180f701f2029400d800501d601ecaeb95b50002019493b80a10012008cb3d818b001a00a40d484670065003600180f701f2029400d80052bae0194ada9277001259ec0d4801c8013000c07b80f9014a006c00295d701d6019405080230f0e12ba002c017000a0e4c00a800704760024032800301ee038c00d8161052a0fe40108381000e005c01d800d0ade00ac00a80190cc2060a004c007002e00ec11d8015000a0e4c006800301ee038c00082230012062c1388021041a007c0148467006215bc019d05902e63c0a00fc0072956007a00bc00301ee038c1c08015001a000c07c80650aea005c1bc4031800603dc0718380802b003400180f701c60052010c00301ee038c0038143003f0e04015400987264a5c94c81e506aa1e02002c06500120014006800301ee038c00f80330039007e0328381093d) (q (ReplayFast.packedGroup 3 0x25407b80e30c7d0016002800107750026000800300ca18fc004945500ae0cca004c0070056000413f40058002000c00381e10022068400d8065013a4a0c0648d3b03b603e407a811d040a049c01283e5016e00149aa95990e821a440168335035207a40298f61038a4672002c00700560aea000c001000e002400280c903b6029a002c009000e19140f080110006009c0008065000a197432f800b012a222405383370ade00ac07681128017000c00381e10022009c07b815b027e034401583df070215842b180e30c850016001800703c200440138025000a000c01280f7003603e405280630432002400381e10022) (ReplayFast.packedGroup 1 0x700ca000c00081a7004600ec10c865d01920aea000c003000e000400280090702)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok37845 : (runProg 6 (evenMask 217) (s37845,get4 s37845 0) p37845).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1_H3_R1_H1_R1_H3_R1_H2_R1_H1_R1.H2 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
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
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z218 := (m.lowC 4 0 [5, 6, 12, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z257 := (m.upC 5 0 [4, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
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
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z325 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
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
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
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
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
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
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1050 := (m.upC 20 0 [21, 28, 4] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1106 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1120 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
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
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1153 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1174 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1331 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1346 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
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
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1392 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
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
  have Z1471 := (m.upC 28 0 [29, 12] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1475 := (m.upC 28 0 [30, 12] (by decide))
  have Z1477 := (m.upC 28 0 [24, 20] (by decide))
  have Z1483 := (m.lowC 28 0 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [29, 30] (by decide))
  have Z1485 := (m.upC 28 1 [29, 24] (by decide))
  have Z1486 := (m.upC 28 1 [29, 20] (by decide))
  have Z1488 := (m.upC 28 1 [29, 60] (by decide))
  have Z1489 := (m.upC 28 1 [30, 24] (by decide))
  have Z1490 := (m.upC 28 1 [30, 20] (by decide))
  have Z1492 := (m.upC 28 1 [30, 60] (by decide))
  have Z1493 := (m.upC 28 1 [24, 20] (by decide))
  have Z1495 := (m.upC 28 1 [24, 60] (by decide))
  have Z1497 := (m.upC 28 1 [20, 60] (by decide))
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
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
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
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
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
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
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
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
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
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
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
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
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
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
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
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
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
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
  have Z2305 := (m.upC 44 0 [46, 12] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [45, 46] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2316 := (m.upC 44 1 [45, 60] (by decide))
  have Z2318 := (m.upC 44 1 [46, 40] (by decide))
  have Z2319 := (m.upC 44 1 [46, 36] (by decide))
  have Z2320 := (m.upC 44 1 [46, 60] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2323 := (m.upC 44 1 [40, 60] (by decide))
  have Z2325 := (m.upC 44 1 [36, 60] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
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
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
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
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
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
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2752 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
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
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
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
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3004 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3007 := (m.upC 58 0 [59, 50, 42] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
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
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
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
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3368 := (m.bitC 4 4 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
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
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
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
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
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
  have Z3910 := (m.poolC true [19] [16, 32] 0 1 (by decide))
  have Z4055 := (m.poolC true [11, 14] [32] 0 0 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4058 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4063 := (m.poolC true [11, 21] [32] 0 0 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4067 := (m.poolC true [11, 22] [32] 0 0 (by decide))
  have Z4071 := (m.poolC true [11, 25] [32] 0 0 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4087 := (m.poolC true [11, 37] [32] 0 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4091 := (m.poolC true [11, 38] [32] 0 0 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4095 := (m.poolC true [11, 41] [32] 0 0 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4099 := (m.poolC true [11, 42] [32] 0 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4103 := (m.poolC true [11, 47] [32] 0 0 (by decide))
  have Z4115 := (m.poolC true [11, 61] [32] 0 0 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4195 := (m.poolC true [14, 21] [32] 0 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4203 := (m.poolC true [14, 25] [32] 0 0 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4220 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4223 := (m.poolC true [14, 38] [32] 0 0 (by decide))
  have Z4224 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4228 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4232 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4235 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4274 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4277 := (m.poolC true [19, 37] [16] 0 0 (by decide))
  have Z4278 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4280 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4284 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4286 := (m.poolC true [19, 41] [16] 1 0 (by decide))
  have Z4288 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4290 := (m.poolC true [19, 42] [16] 1 0 (by decide))
  have Z4293 := (m.poolC true [19, 47] [16] 0 0 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4319 := (m.poolC true [21, 25] [32] 0 0 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4327 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4330 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4335 := (m.poolC true [21, 37] [32] 0 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4339 := (m.poolC true [21, 38] [32] 0 0 (by decide))
  have Z4340 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4343 := (m.poolC true [21, 41] [32] 0 0 (by decide))
  have Z4344 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4351 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4355 := (m.poolC true [21, 55] [32] 0 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4363 := (m.poolC true [21, 61] [32] 0 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4371 := (m.poolC true [22, 25] [32] 0 0 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4387 := (m.poolC true [22, 37] [32] 0 0 (by decide))
  have Z4395 := (m.poolC true [22, 41] [32] 0 0 (by decide))
  have Z4399 := (m.poolC true [22, 42] [32] 0 0 (by decide))
  have Z4403 := (m.poolC true [22, 47] [32] 0 0 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4415 := (m.poolC true [22, 61] [32] 0 0 (by decide))
  have Z4427 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4431 := (m.poolC true [25, 35] [32] 0 0 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4435 := (m.poolC true [25, 37] [32] 0 0 (by decide))
  have Z4436 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4439 := (m.poolC true [25, 38] [32] 0 0 (by decide))
  have Z4440 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4443 := (m.poolC true [25, 41] [32] 0 0 (by decide))
  have Z4444 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4447 := (m.poolC true [25, 42] [32] 0 0 (by decide))
  have Z4448 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4449 := (m.poolC true [25, 47] [16] 0 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4463 := (m.poolC true [25, 61] [32] 0 0 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4487 := (m.poolC true [26, 41] [32] 0 0 (by decide))
  have Z4488 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4491 := (m.poolC true [26, 42] [32] 0 0 (by decide))
  have Z4492 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4495 := (m.poolC true [26, 47] [32] 0 0 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4507 := (m.poolC true [26, 61] [32] 0 0 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4554 := (m.poolC true [35, 37] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4559 := (m.poolC true [35, 38] [32] 0 0 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4563 := (m.poolC true [35, 41] [32] 0 0 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4583 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4589 := (m.poolC true [37, 38] [16] 0 0 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4623 := (m.poolC true [38, 41] [32] 0 0 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4627 := (m.poolC true [38, 42] [32] 0 0 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4631 := (m.poolC true [38, 47] [32] 0 0 (by decide))
  have Z4636 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4643 := (m.poolC true [38, 61] [32] 0 0 (by decide))
  have Z4644 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4655 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4659 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4667 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4668 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4675 := (m.poolC true [42, 47] [32] 0 0 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4688 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4693 := (m.poolC true [47, 55] [16] 0 0 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4715 := (m.poolC true [55, 61] [32] 0 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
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
  have Z4946 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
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
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 38, 42] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5942 := (m.poolC false [57] [12, 60] 0 1 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5989 := (m.poolC false [3, 33] [12] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5993 := (m.poolC false [3, 34] [12] 0 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6001 := (m.poolC false [3, 43] [12] 0 0 (by decide))
  have Z6004 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6017 := (m.poolC false [3, 57] [12] 0 0 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 63] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 43] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 58] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6112 := (m.poolC false [6, 15] [60] 0 1 (by decide))
  have Z6116 := (m.poolC false [6, 17] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6144 := (m.poolC false [6, 43] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6152 := (m.poolC false [6, 53] [60] 0 1 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6220 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [10, 53] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6309 := (m.poolC false [15, 33] [12] 0 0 (by decide))
  have Z6312 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6313 := (m.poolC false [15, 34] [12] 0 0 (by decide))
  have Z6316 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6321 := (m.poolC false [15, 43] [12] 0 0 (by decide))
  have Z6324 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6332 := (m.poolC false [15, 53] [60] 0 1 (by decide))
  have Z6336 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 57] [60] 0 1 (by decide))
  have Z6341 := (m.poolC false [15, 58] [12] 0 0 (by decide))
  have Z6344 := (m.poolC false [15, 58] [60] 0 1 (by decide))
  have Z6345 := (m.poolC false [15, 63] [12] 0 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6364 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6376 := (m.poolC false [17, 43] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6384 := (m.poolC false [17, 53] [60] 0 1 (by decide))
  have Z6388 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 58] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6533 := (m.poolC false [33, 34] [12] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6541 := (m.poolC false [33, 43] [12] 0 0 (by decide))
  have Z6544 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6565 := (m.poolC false [33, 63] [12] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6573 := (m.poolC false [34, 43] [12] 0 0 (by decide))
  have Z6576 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6673 := (m.poolC false [53, 54] [12] 0 0 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6681 := (m.poolC false [53, 58] [12] 0 0 (by decide))
  have Z6684 := (m.poolC false [53, 58] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [53, 63] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [54, 63] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 10, 57] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 10, 58] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 58] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 27, 58] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 54, 58] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 58] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 43, 58] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 57, 63] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 58] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 43] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 27, 34] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 27, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 27, 54] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 27, 57] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 43] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 58] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 43, 54] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 43, 57] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 53, 57] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 58, 63] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 10, 53] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 10, 54] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 10, 57] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 58] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [10, 15, 53] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 15, 58] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 63] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [10, 18, 58] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [10, 27, 53] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [10, 27, 57] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 27, 58] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [10, 33, 53] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [10, 33, 58] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [10, 34, 53] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [10, 43, 57] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [10, 43, 58] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [10, 51, 53] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [10, 53, 54] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [10, 53, 57] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [10, 53, 63] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [10, 54, 57] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [10, 54, 58] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [10, 54, 63] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [10, 57, 58] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [10, 57, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [10, 58, 63] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 58] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 58] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 58] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 57] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 34, 53] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 34, 57] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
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
  have Z7480 := (m.poolC false [15, 53, 57] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 53, 58] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 54, 58] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 57, 58] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 58, 63] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 58] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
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
  have Z7562 := (m.poolC false [17, 54, 58] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 57, 58] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 33, 58] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 34, 58] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 43, 58] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 57, 58] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 33, 58] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 34, 58] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [27, 43, 58] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 43, 58] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 54, 58] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 43, 58] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 57, 58] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [43, 51, 58] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [43, 53, 54] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 53, 58] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [43, 53, 63] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [43, 54, 58] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [43, 57, 58] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [43, 57, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [43, 58, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [51, 58, 63] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [53, 58, 63] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [54, 57, 58] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [54, 58, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [57, 58, 63] [] 0 0 (by decide))
  intro h8 h20 h24 h40 h44 h60 h63 h64 h72 h78 h80 h84 h88 h103 h104 h106 h124 h126 h127
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u40 := posOk (f:=f) (i:=40) ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mpr h40)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u14 := (R u78 Z671 78)
  have u29 := Z1466
  have u93 := Z1467
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u61 := (R u63 (R u45 (R u29 Z3121 29) 45) 63)
  have u77 := (R u109 (R u93 (R u78 Z654 78) 93) 109)
  have good : Claims4 f s37845 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3866,(R (R Z7201 u64 64) u80 80),(R u1 Z3 1)⟩,⟨Z936,Z4998,(R Z7836 u64 64),Z936⟩,⟨Z1822,(R Z5513 u103 103),Z1822,Z1822⟩,⟨Z2743,(R Z6300 u80 80),Z2743,Z2743⟩⟩,⟨⟨(R u65 Z130 65),(R (R Z4262 u20 20) u84 84),(R (R Z7382 u44 44) u64 64),(R u65 Z130 65)⟩,⟨(R u24 (R Z1223 u20 20) 24),Z5226,(R u24 (R Z1223 u20 20) 24),(R u24 (R Z1223 u20 20) 24)⟩,⟨(R u40 Z2042 40),(R Z5615 u126 126),(R u40 Z2042 40),(R u40 Z2042 40)⟩,⟨(R u60 Z2958 60),(R Z6600 u64 64),(R u60 Z2958 60),(R u60 Z2958 60)⟩⟩,⟨⟨(R u65 Z434 65),(R Z4484 u103 103),(R Z7479 u80 80),(R u65 Z434 65)⟩,⟨Z1406,(R (R Z5323 u20 20) u84 84),Z1406,Z1406⟩,⟨(R u109 Z2316 109),(R Z5726 u103 103),(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z3341,Z6829,Z3341,Z3341⟩⟩,⟨⟨(R Z588 u44 44),Z4923,Z7695,(R Z588 u44 44)⟩,⟨(R u29 Z1564 29),Z5420,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u49 Z2523 49),Z5964,(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨Z3633,(R Z7033 u64 64),Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R (R Z3910 u20 20) u84 84),Z7278,(R u65 Z26 65)⟩,⟨(R u93 Z1070 93),(R Z5021 u103 103),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1859,Z5536,Z1859,Z1859⟩,⟨(R Z2785 u126 126),Z6352,(R Z2785 u126 126),(R Z2785 u126 126)⟩⟩,⟨⟨(R u1 Z206 1),(R (R (R Z4306 u20 20) u84 84) u126 126),(R (R Z7404 u44 44) u80 80),(R u1 Z206 1)⟩,⟨Z1321,Z5248,Z1321,Z1321⟩,⟨Z2145,Z5639,Z2145,Z2145⟩,⟨(R u63 (R u60 Z3006 60) 63),Z6684,(R u63 (R u60 Z3006 60) 63),(R u63 (R u60 Z3006 60) 63)⟩⟩,⟨⟨(R u78 Z496 78),Z4532,Z7517,(R u78 Z496 78)⟩,⟨(R u60 Z1429 60),(R (R Z5346 u20 20) u84 84),(R u60 Z1429 60),(R u60 Z1429 60)⟩,⟨(R u109 (R u78 Z2359 78) 109),Z5756,(R u109 (R u78 Z2359 78) 109),(R u109 (R u78 Z2359 78) 109)⟩,⟨Z3424,Z6850,Z3424,Z3424⟩⟩,⟨⟨(R Z614 u80 80),(R (R Z4941 u20 20) u84 84),Z7725,(R Z614 u80 80)⟩,⟨(R Z1629 u64 64),Z5439,(R Z1629 u64 64),(R Z1629 u64 64)⟩,⟨(R u113 Z2555 113),Z6024,(R u113 Z2555 113),(R u113 Z2555 113)⟩,⟨Z3689,Z7082,Z3689,Z3689⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4092 u103 103),Z7310,(R u1 Z44 1)⟩,⟨Z1140,(R Z5045 u126 126),Z1140,Z1140⟩,⟨(R u40 Z1927 40),(R Z5561 u103 103),(R u40 Z1927 40),(R u40 Z1927 40)⟩,⟨(R (R Z2838 u103 103) u127 127),Z6432,(R (R Z2838 u103 103) u127 127),(R (R Z2838 u103 103) u127 127)⟩⟩,⟨⟨(R u78 (R u72 Z284 72) 78),Z4355,(R Z7438 u80 80),(R u78 (R u72 Z284 72) 78)⟩,⟨Z1349,Z5268,Z1349,Z1349⟩,⟨Z2219,Z5667,Z2219,Z2219⟩,⟨(R u60 Z3067 60),Z6760,(R u60 Z3067 60),(R u60 Z3067 60)⟩⟩,⟨⟨Z541,(R Z4595 u106 106),(R Z7546 u44 44),Z541⟩,⟨(R u29 Z1475 29),(R (R Z5368 u20 20) u84 84),(R u29 Z1475 29),(R u29 Z1475 29)⟩,⟨Z2435,(R Z5790 u103 103),Z2435,Z2435⟩,⟨Z3495,(R Z6880 u64 64),Z3495,Z3495⟩⟩,⟨⟨Z748,Z4960,Z7760,Z748⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5460,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2602 113),(R Z6112 u80 80),(R u113 Z2602 113),(R u113 Z2602 113)⟩,⟨Z3739,(R Z7127 u64 64),Z3739,Z3739⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4216,Z7350,(R u1 Z92 1)⟩,⟨Z1186,(R (R (R Z5206 u20 20) u84 84) u126 126),Z1186,Z1186⟩,⟨(R Z1976 u104 104),Z5593,(R Z1976 u104 104),(R Z1976 u104 104)⟩,⟨Z2877,(R Z6541 u44 44),Z2877,Z2877⟩⟩,⟨⟨(R u72 Z331 72),Z4432,(R Z7456 u80 80),(R u72 Z331 72)⟩,⟨Z1376,(R (R Z5290 u103 103) u126 126),Z1376,Z1376⟩,⟨(R (R Z2289 u106 106) u124 124),Z5694,(R (R Z2289 u106 106) u124 124),(R (R Z2289 u106 106) u124 124)⟩,⟨(R u63 (R Z3237 u61 61) 63),(R Z6780 u80 80),(R u63 (R Z3237 u61 61) 63),(R u63 (R Z3237 u61 61) 63)⟩⟩,⟨⟨Z560,(R Z4651 u106 106),Z7592,Z560⟩,⟨(R u29 Z1502 29),(R (R (R (R Z5390 u20 20) u84 84) u103 103) u106 106),(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u113 Z2506 113),(R (R (R Z5821 u103 103) u106 106) u126 126),(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3566,Z6989,Z3566,Z3566⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z4980,(R Z7796 u64 64),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1765,(R Z5483 u103 103),Z1765,Z1765⟩,⟨(R Z2675 u124 124),Z6212,(R Z2675 u124 124),(R Z2675 u124 124)⟩,⟨Z3799,(R Z7172 u64 64),Z3799,Z3799⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3875,Z7238,(R u1 Z11 1)⟩,⟨Z962,(R Z5004 u103 103),Z7844,Z962⟩,⟨(R u40 Z1830 40),(R Z5519 u126 126),(R u40 Z1830 40),(R u40 Z1830 40)⟩,⟨Z2752,(R Z6313 u80 80),Z2752,Z2752⟩⟩,⟨⟨(R Z163 u8 8),(R (R Z4276 u20 20) u84 84),Z7389,(R Z163 u8 8)⟩,⟨Z1254,Z5230,Z1254,Z1254⟩,⟨(R u40 (R Z2052 u8 8) 40),Z5620,(R u40 (R Z2052 u8 8) 40),(R u40 (R Z2052 u8 8) 40)⟩,⟨(R (R (R Z2993 u106 106) u124 124) u126 126),(R Z6644 u44 44),(R (R (R Z2993 u106 106) u124 124) u126 126),(R (R (R Z2993 u106 106) u124 124) u126 126)⟩⟩,⟨⟨(R u65 Z447 65),Z4492,(R Z7484 u80 80),(R u65 Z447 65)⟩,⟨Z1410,(R (R Z5331 u20 20) u84 84),Z1410,Z1410⟩,⟨(R u109 Z2322 109),(R Z5732 u106 106),(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3355,Z6834,Z3355,Z3355⟩⟩,⟨⟨Z593,Z4927,Z7700,Z593⟩,⟨(R u63 (R u29 Z1568 29) 63),(R Z5424 u106 106),(R u63 (R u29 Z1568 29) 63),(R u63 (R u29 Z1568 29) 63)⟩,⟨(R u49 Z2527 49),Z5988,(R u49 Z2527 49),(R u49 Z2527 49)⟩,⟨Z3641,Z7054,Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R Z4060 u20 20) u84 84),Z7285,(R u65 Z31 65)⟩,⟨Z1091,Z5025,Z1091,Z1091⟩,⟨(R Z1866 u104 104),Z5542,(R Z1866 u104 104),(R Z1866 u104 104)⟩,⟨(R u63 Z2795 63),(R Z6376 u44 44),(R u63 Z2795 63),(R u63 Z2795 63)⟩⟩,⟨⟨(R u65 Z227 65),Z4327,(R Z7408 u80 80),(R u65 Z227 65)⟩,⟨Z1329,Z5252,Z1329,Z1329⟩,⟨(R Z2159 u44 44),(R Z5648 u126 126),(R Z2159 u44 44),(R Z2159 u44 44)⟩,⟨(R u63 Z3018 63),(R Z6700 u64 64),(R u63 Z3018 63),(R u63 Z3018 63)⟩⟩,⟨⟨Z512,Z4554,Z7525,Z512⟩,⟨Z1445,(R (R Z5353 u20 20) u84 84),Z1445,Z1445⟩,⟨(R u45 Z2384 45),(R Z5763 u103 103),(R u45 Z2384 45),(R u45 Z2384 45)⟩,⟨Z3434,(R Z6855 u64 64),Z3434,Z3434⟩⟩,⟨⟨(R u45 (R u29 Z638 29) 45),(R (R (R Z4945 u20 20) u84 84) u106 106),Z7736,(R u45 (R u29 Z638 29) 45)⟩,⟨(R Z1654 u88 88),Z5445,(R Z1654 u88 88),(R Z1654 u88 88)⟩,⟨Z2574,Z6048,Z2574,Z2574⟩,⟨Z3707,(R Z7088 u44 44),Z3707,Z3707⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4100,Z7316,(R u65 Z64 65)⟩,⟨(R Z1145 u88 88),(R (R Z5193 u20 20) u84 84),(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨(R u40 Z1940 40),(R Z5567 u106 106),(R u40 Z1940 40),(R u40 Z1940 40)⟩,⟨(R u40 Z2843 40),(R Z6448 u64 64),(R u40 Z2843 40),(R u40 Z2843 40)⟩⟩,⟨⟨(R u78 (R u72 Z288 72) 78),(R Z4364 u126 126),(R Z7442 u80 80),(R u78 (R u72 Z288 72) 78)⟩,⟨Z1354,Z5273,Z1354,Z1354⟩,⟨Z2225,(R Z5673 u106 106),Z2225,Z2225⟩,⟨(R (R u60 (R Z3078 u44 44) 60) u64 64),Z6766,(R (R u60 (R Z3078 u44 44) 60) u64 64),(R (R u60 (R Z3078 u44 44) 60) u64 64)⟩⟩,⟨⟨Z545,Z4603,(R Z7550 u44 44),Z545⟩,⟨(R u93 Z1485 93),(R (R (R Z5374 u20 20) u84 84) u103 103),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R Z2482 u104 104),(R Z5797 u106 106),(R Z2482 u104 104),(R Z2482 u104 104)⟩,⟨Z3501,(R Z6935 u80 80),Z3501,Z3501⟩⟩,⟨⟨(R (R Z772 u77 77) u80 80),Z4966,(R Z7767 u64 64),(R (R Z772 u77 77) u80 80)⟩,⟨Z1729,Z5467,Z1729,Z1729⟩,⟨(R u113 Z2612 113),Z6136,(R u113 Z2612 113),(R u113 Z2612 113)⟩,⟨Z3759,Z7135,Z3759,Z3759⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),(R Z4224 u103 103),Z7356,(R u1 Z102 1)⟩,⟨Z1192,Z5212,Z1192,Z1192⟩,⟨(R u40 Z1984 40),Z5599,(R u40 Z1984 40),(R u40 Z1984 40)⟩,⟨(R (R Z2892 u88 88) u104 104),Z6556,(R (R Z2892 u88 88) u104 104),(R (R Z2892 u88 88) u104 104)⟩⟩,⟨⟨Z343,(R Z4440 u103 103),(R (R Z7460 u64 64) u80 80),Z343⟩,⟨Z1383,Z5299,Z1383,Z1383⟩,⟨(R Z2293 u124 124),(R Z5710 u106 106),(R Z2293 u124 124),(R Z2293 u124 124)⟩,⟨(R (R (R Z3313 u124 124) u126 126) u127 127),(R (R Z6786 u44 44) u80 80),(R (R (R Z3313 u124 124) u126 126) u127 127),(R (R (R Z3313 u124 124) u126 126) u127 127)⟩⟩,⟨⟨Z564,(R (R Z4667 u106 106) u126 126),(R Z7612 u44 44),Z564⟩,⟨(R u29 Z1509 29),(R (R (R (R Z5395 u20 20) u84 84) u103 103) u126 126),(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u113 Z2510 113),(R (R Z5830 u103 103) u126 126),(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3591,Z6995,Z3591,Z3591⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R Z4984 u106 106),(R Z7821 u44 44),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1788,(R Z5489 u106 106),Z1788,Z1788⟩,⟨(R (R Z2679 u84 84) u124 124),(R Z6232 u64 64),(R (R Z2679 u84 84) u124 124),(R (R Z2679 u84 84) u124 124)⟩,⟨Z3818,Z7183,Z3818,Z3818⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3879,Z7248,(R u1 Z18 1)⟩,⟨(R Z983 u84 84),Z5008,(R Z7848 u64 64),(R Z983 u84 84)⟩,⟨(R Z1842 u44 44),(R Z5524 u103 103),(R Z1842 u44 44),(R Z1842 u44 44)⟩,⟨Z2764,(R Z6328 u80 80),Z2764,Z2764⟩⟩,⟨⟨(R (R Z167 u8 8) u20 20),(R (R (R Z4284 u20 20) u84 84) u103 103),Z7393,(R (R Z167 u8 8) u20 20)⟩,⟨(R u93 Z1286 93),Z5236,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z2083,(R Z5627 u103 103),Z2083,Z2083⟩,⟨(R (R Z2997 u106 106) u126 126),Z6660,(R (R Z2997 u106 106) u126 126),(R (R Z2997 u106 106) u126 126)⟩⟩,⟨⟨Z474,(R Z4508 u126 126),(R (R Z7488 u64 64) u80 80),Z474⟩,⟨Z1414,(R (R Z5336 u20 20) u84 84),Z1414,Z1414⟩,⟨Z2329,Z5738,Z2329,Z2329⟩,⟨Z3373,Z6839,Z3373,Z3373⟩⟩,⟨⟨Z600,Z4931,(R Z7704 u64 64),Z600⟩,⟨(R u93 Z1582 93),Z5431,(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u49 Z2531 49),Z5996,(R u49 Z2531 49),(R u49 Z2531 49)⟩,⟨Z3649,(R Z7072 u80 80),Z3649,Z3649⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4071,(R (R Z7300 u44 44) u80 80),(R u1 Z36 1)⟩,⟨(R u24 Z1107 24),(R Z5032 u103 103),(R u24 Z1107 24),(R u24 Z1107 24)⟩,⟨(R u45 Z1873 45),Z5547,(R u45 Z1873 45),(R u45 Z1873 45)⟩,⟨(R u63 Z2807 63),Z6392,(R u63 Z2807 63),(R u63 Z2807 63)⟩⟩,⟨⟨Z247,Z4334,(R (R Z7416 u44 44) u80 80),Z247⟩,⟨Z1335,Z5258,Z1335,Z1335⟩,⟨Z2189,(R Z5656 u106 106),Z2189,Z2189⟩,⟨(R (R Z3047 u124 124) u127 127),Z6726,(R (R Z3047 u124 124) u127 127),(R (R Z3047 u124 124) u127 127)⟩⟩,⟨⟨Z519,(R Z4563 u106 106),(R Z7530 u64 64),Z519⟩,⟨(R Z1462 u124 124),(R (R Z5358 u20 20) u84 84),(R Z1462 u124 124),(R Z1462 u124 124)⟩,⟨(R u63 (R u45 Z2394 45) 63),(R Z5769 u106 106),(R u63 (R u45 Z2394 45) 63),(R u63 (R u45 Z2394 45) 63)⟩,⟨Z3463,Z6869,Z3463,Z3463⟩⟩,⟨⟨(R (R u78 (R Z719 u77 77) 78) u80 80),(R (R (R Z4950 u20 20) u84 84) u126 126),(R Z7748 u44 44),(R (R u78 (R Z719 u77 77) 78) u80 80)⟩,⟨(R (R Z1658 u80 80) u88 88),Z5449,(R (R Z1658 u80 80) u88 88),(R (R Z1658 u80 80) u88 88)⟩,⟨(R u49 Z2578 49),Z6068,(R u49 Z2578 49),(R u49 Z2578 49)⟩,⟨Z3713,Z7093,Z3713,Z3713⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z4190 u20 20) u84 84),Z7328,(R u65 Z68 65)⟩,⟨(R u24 Z1149 24),(R (R Z5197 u20 20) u84 84),(R u24 Z1149 24),(R u24 Z1149 24)⟩,⟨Z1960,(R Z5575 u126 126),Z1960,Z1960⟩,⟨(R u40 (R u24 Z2850 24) 40),Z6512,(R u40 (R u24 Z2850 24) 40),(R u40 (R u24 Z2850 24) 40)⟩⟩,⟨⟨(R u78 Z293 78),(R Z4395 u106 106),(R Z7447 u80 80),(R u78 Z293 78)⟩,⟨Z1358,Z5279,Z1358,Z1358⟩,⟨Z2238,(R Z5678 u126 126),Z2238,Z2238⟩,⟨(R (R Z3180 u61 61) u64 64),(R Z6772 u44 44),(R (R Z3180 u61 61) u64 64),(R (R Z3180 u61 61) u64 64)⟩⟩,⟨⟨Z550,(R (R Z4623 u103 103) u106 106),Z7554,Z550⟩,⟨(R u93 Z1490 93),(R (R Z5378 u20 20) u84 84),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R (R Z2486 u80 80) u104 104),Z5803,(R (R Z2486 u80 80) u104 104),(R (R Z2486 u80 80) u104 104)⟩,⟨Z3528,(R Z6941 u80 80),Z3528,Z3528⟩⟩,⟨⟨Z783,Z4970,(R Z7780 u44 44),Z783⟩,⟨Z1736,(R Z5473 u103 103),Z1736,Z1736⟩,⟨(R u113 Z2616 113),Z6156,(R u113 Z2616 113),(R u113 Z2616 113)⟩,⟨Z3764,(R Z7152 u44 44),Z3764,Z3764⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4232,(R Z7363 u44 44),(R u65 Z116 65)⟩,⟨(R Z1196 u88 88),Z5216,(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨Z2003,Z5603,Z2003,Z2003⟩,⟨(R u113 Z2928 113),(R Z6568 u64 64),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R (R (R u72 Z401 72) u80 80) u104 104),Z4448,(R (R Z7471 u44 44) u80 80),(R (R (R u72 Z401 72) u80 80) u104 104)⟩,⟨Z1390,(R (R Z5314 u20 20) u84 84),Z1390,Z1390⟩,⟨(R u45 Z2301 45),(R Z5715 u126 126),(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨Z3317,(R Z6790 u80 80),Z3317,Z3317⟩⟩,⟨⟨Z568,(R Z4688 u126 126),(R Z7622 u64 64),Z568⟩,⟨(R u93 Z1531 93),(R (R Z5403 u20 20) u84 84),(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u113 Z2514 113),(R Z5843 u106 106),(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨Z3613,(R Z7017 u44 44),Z3613,Z3613⟩⟩,⟨⟨(R Z907 u20 20),(R Z4989 u126 126),(R (R Z7826 u44 44) u64 64),(R Z907 u20 20)⟩,⟨(R Z1812 u103 103),Z5495,(R Z1812 u103 103),(R Z1812 u103 103)⟩,⟨(R u113 Z2708 113),Z6260,(R u113 Z2708 113),(R u113 Z2708 113)⟩,⟨Z3824,(R Z7191 u80 80),Z3824,Z3824⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3883,(R Z7256 u64 64),(R u65 Z22 65)⟩,⟨Z988,(R Z5014 u106 106),Z988,Z988⟩,⟨Z1852,Z5532,Z1852,Z1852⟩,⟨(R Z2781 u126 126),(R Z6341 u80 80),(R Z2781 u126 126),(R Z2781 u126 126)⟩⟩,⟨⟨(R u72 Z180 72),(R (R Z4293 u20 20) u84 84),(R Z7397 u64 64),(R u72 Z180 72)⟩,⟨(R u93 Z1299 93),Z5242,(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨(R u109 Z2122 109),(R Z5633 u106 106),(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨(R u60 Z3002 60),Z6673,(R u60 Z3002 60),(R u60 Z3002 60)⟩⟩,⟨⟨Z483,(R Z4524 u103 103),Z7512,Z483⟩,⟨(R u60 Z1420 60),(R (R Z5342 u20 20) u84 84),(R u60 Z1420 60),(R u60 Z1420 60)⟩,⟨(R u45 Z2334 45),(R Z5745 u126 126),(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨Z3386,Z6845,Z3386,Z3386⟩⟩,⟨⟨Z607,(R (R Z4937 u20 20) u84 84),(R Z7716 u44 44),Z607⟩,⟨(R Z1604 u127 127),(R Z5435 u103 103),(R Z1604 u127 127),(R Z1604 u127 127)⟩,⟨(R u113 Z2551 113),Z6012,(R u113 Z2551 113),(R u113 Z2551 113)⟩,⟨Z3674,(R Z7077 u80 80),Z3674,Z3674⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4084,(R Z7305 u80 80),(R u1 Z40 1)⟩,⟨Z1127,(R Z5038 u106 106),Z1127,Z1127⟩,⟨(R u109 Z1906 109),Z5553,(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨(R (R Z2834 u103 103) u127 127),Z6412,(R (R Z2834 u103 103) u127 127),(R (R Z2834 u103 103) u127 127)⟩⟩,⟨⟨(R u72 Z276 72),(R Z4340 u103 103),(R Z7421 u80 80),(R u72 Z276 72)⟩,⟨Z1344,Z5262,Z1344,Z1344⟩,⟨(R Z2211 u44 44),Z5663,(R Z2211 u44 44),(R Z2211 u44 44)⟩,⟨(R Z3051 u127 127),Z6755,(R Z3051 u127 127),(R Z3051 u127 127)⟩⟩,⟨⟨Z531,(R Z4583 u126 126),Z7535,Z531⟩,⟨(R u29 Z1468 29),(R (R Z5364 u20 20) u84 84),(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u63 (R u45 Z2398 45) 63),Z5775,(R u63 (R u45 Z2398 45) 63),(R u63 (R u45 Z2398 45) 63)⟩,⟨Z3472,Z6874,Z3472,Z3472⟩⟩,⟨⟨Z724,Z4955,Z7754,Z724⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z5456 u103 103),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u49 Z2588 49),Z6088,(R u49 Z2588 49),(R u49 Z2588 49)⟩,⟨Z3722,Z7119,Z3722,Z3722⟩⟩⟩,⟨⟨⟨Z88,Z4203,Z7344,Z88⟩,⟨(R u24 Z1158 24),(R (R (R Z5201 u20 20) u84 84) u106 106),(R u24 Z1158 24),(R u24 Z1158 24)⟩,⟨(R Z1972 u104 104),Z5589,(R Z1972 u104 104),(R Z1972 u104 104)⟩,⟨(R u40 (R u24 Z2859 24) 40),Z6528,(R u40 (R u24 Z2859 24) 40),(R u40 (R u24 Z2859 24) 40)⟩⟩,⟨⟨(R Z324 u8 8),(R Z4415 u126 126),(R Z7451 u80 80),(R Z324 u8 8)⟩,⟨Z1368,(R (R Z5285 u103 103) u106 106),Z1368,Z1368⟩,⟨Z2273,(R Z5687 u106 106),Z2273,Z2273⟩,⟨(R (R u63 (R Z3232 u61 61) 63) u64 64),Z6776,(R (R u63 (R Z3232 u61 61) 63) u64 64),(R (R u63 (R Z3232 u61 61) 63) u64 64)⟩⟩,⟨⟨Z556,(R Z4631 u103 103),Z7562,Z556⟩,⟨(R u93 Z1497 93),(R (R Z5384 u20 20) u84 84),(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u49 Z2492 49),(R Z5812 u126 126),(R u49 Z2492 49),(R u49 Z2492 49)⟩,⟨Z3547,(R Z6952 u44 44),Z3547,Z3547⟩⟩,⟨⟨(R (R Z798 u8 8) u14 14),Z4974,Z7788,(R (R Z798 u8 8) u14 14)⟩,⟨(R Z1760 u106 106),Z5477,(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨(R u60 Z2645 60),Z6192,(R u60 Z2645 60),(R u60 Z2645 60)⟩,⟨Z3774,Z7164,Z3774,Z3774⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z4248 u126 126),(R Z7369 u64 64),(R u65 Z126 65)⟩,⟨(R u24 Z1203 24),Z5222,(R u24 Z1203 24),(R u24 Z1203 24)⟩,⟨(R u40 Z2035 40),(R Z5609 u103 103),(R u40 Z2035 40),(R u40 Z2035 40)⟩,⟨Z2942,Z6584,Z2942,Z2942⟩⟩,⟨⟨(R (R (R (R u72 Z405 72) u80 80) u88 88) u104 104),(R Z4462 u126 126),(R Z7475 u80 80),(R (R (R (R u72 Z405 72) u80 80) u88 88) u104 104)⟩,⟨Z1394,(R (R Z5318 u20 20) u84 84),Z1394,Z1394⟩,⟨(R (R u45 Z2312 45) u61 61),Z5720,(R (R u45 Z2312 45) u61 61),(R (R u45 Z2312 45) u61 61)⟩,⟨Z3331,Z6797,Z3331,Z3331⟩⟩,⟨⟨Z576,(R Z4715 u126 126),(R Z7690 u44 44),Z576⟩,⟨(R u29 Z1554 29),(R (R (R Z5410 u20 20) u84 84) u126 126),(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u113 Z2518 113),(R Z5864 u126 126),(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3618,(R Z7026 u64 64),Z3618,Z3618⟩⟩,⟨⟨(R Z931 u84 84),(R Z4994 u103 103),(R (R Z7832 u44 44) u64 64),(R Z931 u84 84)⟩,⟨(R Z1817 u103 103),Z5509,(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u113 Z2720 113),Z6280,(R u113 Z2720 113),(R u113 Z2720 113)⟩,⟨Z3858,(R Z7196 u80 80),Z3858,Z3858⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3868,Z7204,(R u1 Z4 1)⟩,⟨(R Z957 u20 20),(R Z5000 u126 126),(R Z7839 u64 64),(R Z957 u20 20)⟩,⟨(R u40 Z1824 40),(R Z5514 u106 106),(R u40 Z1824 40),(R u40 Z1824 40)⟩,⟨Z2748,(R Z6308 u80 80),Z2748,Z2748⟩⟩,⟨⟨Z139,(R (R Z4266 u20 20) u84 84),Z7383,Z139⟩,⟨(R u24 (R (R Z1224 u8 8) u20 20) 24),(R Z5227 u103 103),(R u24 (R (R Z1224 u8 8) u20 20) 24),(R u24 (R (R Z1224 u8 8) u20 20) 24)⟩,⟨(R u40 Z2044 40),(R Z5617 u103 103),(R u40 Z2044 40),(R u40 Z2044 40)⟩,⟨(R u60 Z2959 60),(R Z6632 u44 44),(R u60 Z2959 60),(R u60 Z2959 60)⟩⟩,⟨⟨(R u65 Z440 65),(R Z4487 u106 106),(R Z7480 u80 80),(R u65 Z440 65)⟩,⟨Z1407,(R (R (R Z5325 u20 20) u84 84) u126 126),Z1407,Z1407⟩,⟨(R u109 Z2318 109),(R Z5727 u103 103),(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨Z3351,Z6830,Z3351,Z3351⟩⟩,⟨⟨(R Z589 u44 44),Z4924,(R Z7696 u64 64),(R Z589 u44 44)⟩,⟨(R u29 Z1565 29),Z5421,(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u49 Z2524 49),(R Z5972 u80 80),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3635,(R Z7035 u64 64),Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z4055,Z7280,(R u65 Z27 65)⟩,⟨(R u93 Z1076 93),(R Z5022 u106 106),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1860,Z5537,Z1860,Z1860⟩,⟨(R Z2786 u126 126),Z6360,(R Z2786 u126 126),(R Z2786 u126 126)⟩⟩,⟨⟨Z218,(R (R (R Z4308 u20 20) u84 84) u126 126),(R Z7405 u80 80),Z218⟩,⟨Z1322,Z5249,Z1322,Z1322⟩,⟨Z2156,(R Z5641 u126 126),Z2156,Z2156⟩,⟨(R u60 Z3007 60),(R Z6688 u64 64),(R u60 Z3007 60),(R u60 Z3007 60)⟩⟩,⟨⟨(R u78 Z497 78),Z4535,Z7519,(R u78 Z497 78)⟩,⟨(R u60 Z1432 60),(R (R Z5347 u20 20) u84 84),(R u60 Z1432 60),(R u60 Z1432 60)⟩,⟨(R u109 (R u78 Z2364 78) 109),Z5757,(R u109 (R u78 Z2364 78) 109),(R u109 (R u78 Z2364 78) 109)⟩,⟨Z3427,Z6851,Z3427,Z3427⟩⟩,⟨⟨(R Z616 u80 80),(R (R Z4942 u20 20) u84 84),(R Z7731 u64 64),(R Z616 u80 80)⟩,⟨Z1639,(R Z5441 u126 126),Z1639,Z1639⟩,⟨(R u113 Z2556 113),(R Z6028 u64 64),(R u113 Z2556 113),(R u113 Z2556 113)⟩,⟨Z3690,Z7084,Z3690,Z3690⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4095 u106 106),Z7311,(R u1 Z45 1)⟩,⟨(R Z1142 u88 88),Z5047,(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨(R u40 Z1935 40),(R Z5562 u103 103),(R u40 Z1935 40),(R u40 Z1935 40)⟩,⟨(R (R Z2839 u103 103) u127 127),Z6436,(R (R Z2839 u103 103) u127 127),(R (R Z2839 u103 103) u127 127)⟩⟩,⟨⟨(R u72 Z285 72),Z4356,(R Z7439 u80 80),(R u72 Z285 72)⟩,⟨Z1350,(R Z5269 u103 103),Z1350,Z1350⟩,⟨Z2220,Z5668,Z2220,Z2220⟩,⟨(R (R u60 (R Z3073 u44 44) 60) u64 64),Z6761,(R (R u60 (R Z3073 u44 44) 60) u64 64),(R (R u60 (R Z3073 u44 44) 60) u64 64)⟩⟩,⟨⟨Z542,(R Z4596 u106 106),(R Z7547 u44 44),Z542⟩,⟨(R u29 Z1477 29),(R (R Z5369 u20 20) u84 84),(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R (R Z2458 u44 44) u64 64),(R Z5792 u103 103),(R (R Z2458 u44 44) u64 64),(R (R Z2458 u44 44) u64 64)⟩,⟨Z3496,(R Z6916 u64 64),Z3496,Z3496⟩⟩,⟨⟨Z750,Z4961,Z7761,Z750⟩,⟨Z1712,Z5464,Z1712,Z1712⟩,⟨(R u113 Z2603 113),Z6116,(R u113 Z2603 113),(R u113 Z2603 113)⟩,⟨Z3741,Z7128,Z3741,Z3741⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z4219,Z7351,(R u1 Z99 1)⟩,⟨Z1187,Z5209,Z1187,Z1187⟩,⟨(R u40 Z1978 40),Z5594,(R u40 Z1978 40),(R u40 Z1978 40)⟩,⟨(R (R Z2889 u88 88) u104 104),(R Z6544 u44 44),(R (R Z2889 u88 88) u104 104),(R (R Z2889 u88 88) u104 104)⟩⟩,⟨⟨(R u72 Z332 72),Z4435,(R Z7457 u80 80),(R u72 Z332 72)⟩,⟨Z1380,(R Z5294 u106 106),Z1380,Z1380⟩,⟨(R Z2290 u106 106),(R Z5696 u126 126),(R Z2290 u106 106),(R Z2290 u106 106)⟩,⟨Z3310,(R Z6782 u80 80),Z3310,Z3310⟩⟩,⟨⟨Z561,(R Z4652 u106 106),Z7595,Z561⟩,⟨(R u29 Z1504 29),(R (R (R Z5391 u20 20) u84 84) u103 103),(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u113 Z2507 113),(R Z5824 u103 103),(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3572,(R Z6991 u64 64),Z3572,Z3572⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z4981,(R Z7818 u44 44),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1770,(R Z5484 u103 103),Z1770,Z1770⟩,⟨(R (R Z2676 u84 84) u124 124),Z6216,(R (R Z2676 u84 84) u124 124),(R (R Z2676 u84 84) u124 124)⟩,⟨Z3800,Z7177,Z3800,Z3800⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3876,(R Z7241 u44 44),(R u1 Z12 1)⟩,⟨Z979,(R Z5005 u106 106),(R Z7845 u64 64),Z979⟩,⟨(R u40 Z1831 40),Z5521,(R u40 Z1831 40),(R u40 Z1831 40)⟩,⟨Z2754,(R Z6316 u80 80),Z2754,Z2754⟩⟩,⟨⟨(R (R Z164 u8 8) u20 20),(R (R Z4277 u20 20) u84 84),Z7390,(R (R Z164 u8 8) u20 20)⟩,⟨(R u29 Z1255 29),Z5231,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R u40 (R Z2053 u8 8) 40),Z5621,(R u40 (R Z2053 u8 8) 40),(R u40 (R Z2053 u8 8) 40)⟩,⟨(R (R Z2994 u124 124) u126 126),(R Z6648 u44 44),(R (R Z2994 u124 124) u126 126),(R (R Z2994 u124 124) u126 126)⟩⟩,⟨⟨(R Z455 u77 77),Z4495,(R (R Z7485 u64 64) u80 80),(R Z455 u77 77)⟩,⟨Z1411,(R (R (R Z5332 u20 20) u84 84) u103 103),Z1411,Z1411⟩,⟨(R u109 Z2323 109),(R Z5733 u106 106),(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3357,Z6835,Z3357,Z3357⟩⟩,⟨⟨Z594,Z4928,Z7701,Z594⟩,⟨(R u63 (R u29 Z1569 29) 63),Z5425,(R u63 (R u29 Z1569 29) 63),(R u63 (R u29 Z1569 29) 63)⟩,⟨(R u49 Z2528 49),Z5989,(R u49 Z2528 49),(R u49 Z2528 49)⟩,⟨Z3642,(R Z7067 u64 64),Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4063,(R Z7296 u80 80),(R u65 Z32 65)⟩,⟨Z1095,(R Z5027 u126 126),Z1095,Z1095⟩,⟨(R Z1867 u104 104),(R Z5543 u103 103),(R Z1867 u104 104),(R Z1867 u104 104)⟩,⟨(R u63 Z2796 63),Z6380,(R u63 Z2796 63),(R u63 Z2796 63)⟩⟩,⟨⟨(R u65 Z232 65),Z4328,(R Z7409 u80 80),(R u65 Z232 65)⟩,⟨Z1330,Z5253,Z1330,Z1330⟩,⟨(R Z2160 u44 44),Z5653,(R Z2160 u44 44),(R Z2160 u44 44)⟩,⟨Z3041,Z6704,Z3041,Z3041⟩⟩,⟨⟨Z513,Z4556,Z7527,Z513⟩,⟨Z1451,(R (R Z5354 u20 20) u84 84),Z1451,Z1451⟩,⟨(R u63 (R u45 Z2385 45) 63),(R Z5764 u103 103),(R u63 (R u45 Z2385 45) 63),(R u63 (R u45 Z2385 45) 63)⟩,⟨Z3437,(R Z6863 u44 44),Z3437,Z3437⟩⟩,⟨⟨(R u78 Z714 78),(R (R Z4946 u20 20) u84 84),Z7738,(R u78 Z714 78)⟩,⟨(R Z1655 u80 80),(R Z5446 u103 103),(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨Z2575,Z6052,Z2575,Z2575⟩,⟨Z3708,Z7089,Z3708,Z3708⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4103,Z7318,(R u65 Z65 65)⟩,⟨Z1146,(R (R Z5194 u20 20) u84 84),Z1146,Z1146⟩,⟨Z1943,(R Z5568 u106 106),Z1943,Z1943⟩,⟨(R u24 Z2844 24),Z6496,(R u24 Z2844 24),(R u24 Z2844 24)⟩⟩,⟨⟨(R u72 Z289 72),Z4371,(R (R Z7443 u64 64) u80 80),(R u72 Z289 72)⟩,⟨Z1355,(R Z5275 u126 126),Z1355,Z1355⟩,⟨Z2235,Z5674,Z2235,Z2235⟩,⟨(R u109 (R u93 Z3150 93) 109),Z6768,(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨Z546,Z4608,(R (R Z7551 u44 44) u64 64),Z546⟩,⟨(R u93 Z1486 93),(R (R (R Z5375 u20 20) u84 84) u106 106),(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R (R Z2483 u80 80) u104 104),(R Z5798 u106 106),(R (R Z2483 u80 80) u104 104),(R (R Z2483 u80 80) u104 104)⟩,⟨Z3503,(R Z6936 u80 80),Z3503,Z3503⟩⟩,⟨⟨(R (R Z773 u77 77) u80 80),Z4967,(R Z7776 u44 44),(R (R Z773 u77 77) u80 80)⟩,⟨Z1730,Z5468,Z1730,Z1730⟩,⟨(R u113 Z2613 113),(R Z6144 u44 44),(R u113 Z2613 113),(R u113 Z2613 113)⟩,⟨Z3760,(R Z7136 u64 64),Z3760,Z3760⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),(R Z4227 u106 106),Z7357,(R u1 Z103 1)⟩,⟨Z1193,Z5213,Z1193,Z1193⟩,⟨(R u40 Z1987 40),(R Z5600 u103 103),(R u40 Z1987 40),(R u40 Z1987 40)⟩,⟨(R u49 Z2895 49),Z6560,(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨(R Z352 u103 103),(R Z4443 u106 106),(R (R Z7468 u44 44) u80 80),(R Z352 u103 103)⟩,⟨Z1384,(R Z5301 u126 126),Z1384,Z1384⟩,⟨(R (R Z2294 u106 106) u124 124),Z5711,(R (R Z2294 u106 106) u124 124),(R (R Z2294 u106 106) u124 124)⟩,⟨(R (R Z3314 u126 126) u127 127),(R Z6787 u80 80),(R (R Z3314 u126 126) u127 127),(R (R Z3314 u126 126) u127 127)⟩⟩,⟨⟨Z565,(R (R Z4668 u106 106) u126 126),(R Z7614 u44 44),Z565⟩,⟨(R u93 Z1527 93),(R (R (R Z5398 u20 20) u84 84) u106 106),(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u113 Z2511 113),(R (R Z5833 u103 103) u126 126),(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3593,(R Z7000 u64 64),Z3593,Z3593⟩⟩,⟨⟨Z883,Z4985,(R Z7823 u44 44),Z883⟩,⟨Z1789,(R Z5490 u106 106),Z1789,Z1789⟩,⟨(R (R Z2680 u84 84) u124 124),(R Z6236 u80 80),(R (R Z2680 u84 84) u124 124),(R (R Z2680 u84 84) u124 124)⟩,⟨Z3820,Z7184,Z3820,Z3820⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3880,Z7251,(R u65 Z19 65)⟩,⟨(R Z984 u84 84),(R Z5010 u126 126),Z7849,(R Z984 u84 84)⟩,⟨Z1846,Z5526,Z1846,Z1846⟩,⟨Z2772,(R Z6332 u80 80),Z2772,Z2772⟩⟩,⟨⟨(R u72 Z172 72),(R (R (R Z4286 u20 20) u84 84) u106 106),(R Z7394 u64 64),(R u72 Z172 72)⟩,⟨(R u93 Z1287 93),Z5238,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R u45 Z2084 45),(R Z5628 u103 103),(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨(R (R (R Z2998 u106 106) u124 124) u126 126),Z6664,(R (R (R Z2998 u106 106) u124 124) u126 126),(R (R (R Z2998 u106 106) u124 124) u126 126)⟩⟩,⟨⟨Z475,Z4516,Z7492,Z475⟩,⟨Z1416,(R (R (R Z5338 u20 20) u84 84) u126 126),Z1416,Z1416⟩,⟨(R u45 Z2330 45),Z5739,(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨Z3375,(R Z6841 u44 44),Z3375,Z3375⟩⟩,⟨⟨Z601,Z4932,(R Z7712 u44 44),Z601⟩,⟨(R u93 Z1590 93),Z5432,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u49 Z2532 49),(R Z6001 u44 44),(R u49 Z2532 49),(R u49 Z2532 49)⟩,⟨Z3651,(R Z7073 u80 80),Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4072,(R Z7301 u80 80),(R u1 Z37 1)⟩,⟨(R u24 Z1108 24),(R (R Z5034 u103 103) u126 126),(R u24 Z1108 24),(R u24 Z1108 24)⟩,⟨(R u45 Z1879 45),(R Z5549 u126 126),(R u45 Z1879 45),(R u45 Z1879 45)⟩,⟨Z2810,Z6396,Z2810,Z2810⟩⟩,⟨⟨Z257,Z4335,(R Z7417 u80 80),Z257⟩,⟨Z1337,Z5259,Z1337,Z1337⟩,⟨Z2205,Z5657,Z2205,Z2205⟩,⟨(R (R Z3048 u124 124) u127 127),(R Z6749 u80 80),(R (R Z3048 u124 124) u127 127),(R (R Z3048 u124 124) u127 127)⟩⟩,⟨⟨Z522,(R Z4564 u106 106),(R Z7532 u44 44),Z522⟩,⟨(R (R Z1463 u84 84) u124 124),(R (R Z5359 u20 20) u84 84),(R (R Z1463 u84 84) u124 124),(R (R Z1463 u84 84) u124 124)⟩,⟨(R u45 Z2395 45),(R Z5770 u106 106),(R u45 Z2395 45),(R u45 Z2395 45)⟩,⟨Z3465,Z6870,Z3465,Z3465⟩⟩,⟨⟨(R (R u78 (R Z720 u77 77) 78) u80 80),Z4952,(R Z7749 u44 44),(R (R u78 (R Z720 u77 77) 78) u80 80)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z5452 u126 126),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u49 Z2579 49),(R Z6076 u44 44),(R u49 Z2579 49),(R u49 Z2579 49)⟩,⟨Z3716,(R Z7094 u64 64),Z3716,Z3716⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z4192 u20 20) u84 84),Z7330,(R u65 Z69 65)⟩,⟨(R u24 Z1153 24),(R (R Z5198 u20 20) u84 84),(R u24 Z1153 24),(R u24 Z1153 24)⟩,⟨Z1968,Z5577,Z1968,Z1968⟩,⟨(R u40 Z2852 40),Z6516,(R u40 Z2852 40),(R u40 Z2852 40)⟩⟩,⟨⟨Z300,Z4399,(R Z7448 u80 80),Z300⟩,⟨Z1359,Z5280,Z1359,Z1359⟩,⟨Z2239,(R Z5681 u103 103),Z2239,Z2239⟩,⟨(R (R Z3181 u61 61) u64 64),Z6773,(R (R Z3181 u61 61) u64 64),(R (R Z3181 u61 61) u64 64)⟩⟩,⟨⟨Z551,(R (R Z4624 u103 103) u106 106),Z7555,Z551⟩,⟨(R u93 Z1492 93),(R (R (R Z5380 u20 20) u84 84) u126 126),(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R (R Z2487 u80 80) u104 104),(R Z5805 u126 126),(R (R Z2487 u80 80) u104 104),(R (R Z2487 u80 80) u104 104)⟩,⟨Z3540,(R Z6942 u80 80),Z3540,Z3540⟩⟩,⟨⟨Z784,(R Z4971 u103 103),Z7782,Z784⟩,⟨Z1737,(R Z5474 u106 106),Z1737,Z1737⟩,⟨(R u113 Z2617 113),(R Z6168 u64 64),(R u113 Z2617 113),(R u113 Z2617 113)⟩,⟨Z3765,(R Z7154 u44 44),Z3765,Z3765⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4235,Z7364,(R u65 Z117 65)⟩,⟨(R Z1197 u88 88),Z5217,(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨(R u40 Z2031 40),Z5604,(R u40 Z2031 40),(R u40 Z2031 40)⟩,⟨(R u113 Z2933 113),(R Z6573 u44 44),(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨(R (R (R u72 Z402 72) u88 88) u104 104),Z4449,(R (R Z7472 u44 44) u80 80),(R (R (R u72 Z402 72) u88 88) u104 104)⟩,⟨Z1391,(R (R Z5315 u20 20) u84 84),Z1391,Z1391⟩,⟨(R u45 Z2302 45),(R Z5717 u103 103),(R u45 Z2302 45),(R u45 Z2302 45)⟩,⟨Z3318,(R Z6791 u80 80),Z3318,Z3318⟩⟩,⟨⟨Z570,Z4693,Z7625,Z570⟩,⟨(R u93 (R u78 Z1532 78) 93),(R (R Z5404 u20 20) u84 84),(R u93 (R u78 Z1532 78) 93),(R u93 (R u78 Z1532 78) 93)⟩,⟨(R u113 Z2515 113),(R (R Z5845 u106 106) u126 126),(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3614,(R Z7019 u44 44),Z3614,Z3614⟩⟩,⟨⟨Z926,Z4991,(R Z7828 u44 44),Z926⟩,⟨(R Z1813 u103 103),(R Z5497 u126 126),(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨(R u113 Z2713 113),(R Z6268 u44 44),(R u113 Z2713 113),(R u113 Z2713 113)⟩,⟨Z3825,(R Z7192 u80 80),Z3825,Z3825⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3884,Z7259,(R u65 Z23 65)⟩,⟨Z1042,Z5016,Z1042,Z1042⟩,⟨Z1853,Z5533,Z1853,Z1853⟩,⟨(R Z2782 u126 126),(R Z6344 u80 80),(R Z2782 u126 126),(R Z2782 u126 126)⟩⟩,⟨⟨(R u72 Z185 72),(R (R Z4294 u20 20) u84 84),(R Z7400 u80 80),(R u72 Z185 72)⟩,⟨Z1304,Z5243,Z1304,Z1304⟩,⟨(R u109 Z2128 109),(R Z5634 u106 106),(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨(R u60 Z3003 60),Z6676,(R u60 Z3003 60),(R u60 Z3003 60)⟩⟩,⟨⟨(R u78 Z486 78),(R Z4527 u106 106),Z7513,(R u78 Z486 78)⟩,⟨(R u60 Z1423 60),(R (R Z5343 u20 20) u84 84),(R u60 Z1423 60),(R u60 Z1423 60)⟩,⟨(R u45 Z2335 45),(R Z5748 u126 126),(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨Z3390,Z6846,Z3390,Z3390⟩⟩,⟨⟨Z611,(R (R Z4938 u20 20) u84 84),Z7719,Z611⟩,⟨Z1606,(R Z5436 u106 106),Z1606,Z1606⟩,⟨(R u113 Z2552 113),Z6016,(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨Z3675,(R Z7078 u80 80),Z3675,Z3675⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4087,(R (R Z7306 u64 64) u80 80),(R u1 Z41 1)⟩,⟨Z1128,(R (R Z5040 u106 106) u126 126),Z1128,Z1128⟩,⟨(R Z1920 u103 103),(R Z5557 u126 126),(R Z1920 u103 103),(R Z1920 u103 103)⟩,⟨(R Z2835 u127 127),Z6416,(R Z2835 u127 127),(R Z2835 u127 127)⟩⟩,⟨⟨(R u72 Z277 72),(R Z4343 u106 106),(R Z7434 u80 80),(R u72 Z277 72)⟩,⟨Z1346,Z5263,Z1346,Z1346⟩,⟨(R Z2212 u44 44),(R Z5664 u103 103),(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨(R u60 Z3054 60),(R Z6757 u44 44),(R u60 Z3054 60),(R u60 Z3054 60)⟩⟩,⟨⟨Z533,(R Z4584 u126 126),Z7536,Z533⟩,⟨(R u29 Z1469 29),(R (R (R Z5365 u20 20) u84 84) u103 103),(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R u109 Z2409 109),Z5779,(R u109 Z2409 109),(R u109 Z2409 109)⟩,⟨Z3488,Z6875,Z3488,Z3488⟩⟩,⟨⟨Z729,Z4957,Z7756,Z729⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z5457 u106 106),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u49 Z2589 49),Z6092,(R u49 Z2589 49),(R u49 Z2589 49)⟩,⟨Z3733,(R Z7121 u44 44),Z3733,Z3733⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z4204,(R Z7346 u44 44),(R u1 Z89 1)⟩,⟨Z1161,(R (R Z5202 u20 20) u84 84),Z1161,Z1161⟩,⟨(R Z1973 u104 104),(R Z5590 u103 103),(R Z1973 u104 104),(R Z1973 u104 104)⟩,⟨Z2867,(R Z6532 u64 64),Z2867,Z2867⟩⟩,⟨⟨(R Z325 u8 8),Z4427,(R (R Z7452 u64 64) u80 80),(R Z325 u8 8)⟩,⟨Z1369,(R Z5286 u103 103),Z1369,Z1369⟩,⟨Z2275,(R Z5688 u106 106),Z2275,Z2275⟩,⟨(R (R u63 (R Z3233 u61 61) 63) u64 64),Z6777,(R (R u63 (R Z3233 u61 61) 63) u64 64),(R (R u63 (R Z3233 u61 61) 63) u64 64)⟩⟩,⟨⟨Z557,(R Z4636 u103 103),Z7564,Z557⟩,⟨(R u93 (R Z1499 u77 77) 93),(R (R Z5385 u20 20) u84 84),(R u93 (R Z1499 u77 77) 93),(R u93 (R Z1499 u77 77) 93)⟩,⟨(R u49 Z2494 49),(R (R Z5817 u103 103) u106 106),(R u49 Z2494 49),(R u49 Z2494 49)⟩,⟨Z3555,(R Z6970 u64 64),Z3555,Z3555⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z4975,Z7789,(R u49 (R u1 Z840 1) 49)⟩,⟨Z1761,(R Z5479 u126 126),Z1761,Z1761⟩,⟨(R Z2651 u20 20),Z6196,(R Z2651 u20 20),(R Z2651 u20 20)⟩,⟨Z3793,Z7165,Z3793,Z3793⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),(R (R Z4254 u20 20) u84 84),(R Z7379 u44 44),(R u65 Z127 65)⟩,⟨(R u24 Z1205 24),Z5223,(R u24 Z1205 24),(R u24 Z1205 24)⟩,⟨(R u40 Z2036 40),(R Z5610 u106 106),(R u40 Z2036 40),(R u40 Z2036 40)⟩,⟨Z2946,Z6588,Z2946,Z2946⟩⟩,⟨⟨Z406,(R Z4463 u126 126),(R Z7476 u80 80),Z406⟩,⟨Z1395,(R (R (R Z5319 u20 20) u84 84) u103 103),Z1395,Z1395⟩,⟨(R u109 Z2313 109),Z5721,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z3333,Z6801,Z3333,Z3333⟩⟩,⟨⟨Z577,(R Z4716 u126 126),Z7691,Z577⟩,⟨(R u29 Z1555 29),(R (R (R Z5413 u20 20) u84 84) u126 126),(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u113 Z2519 113),Z5942,(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3619,Z7028,Z3619,Z3619⟩⟩,⟨⟨(R Z932 u84 84),(R Z4995 u106 106),Z7833,(R Z932 u84 84)⟩,⟨Z1818,Z5510,Z1818,Z1818⟩,⟨Z2734,Z6284,Z2734,Z2734⟩,⟨Z3859,(R Z7197 u80 80),Z3859,Z3859⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3873,Z7206,(R u1 Z7 1)⟩,⟨(R Z959 u20 20),Z5002,(R Z7841 u64 64),(R Z959 u20 20)⟩,⟨(R u40 Z1825 40),Z5515,(R u40 Z1825 40),(R u40 Z1825 40)⟩,⟨Z2749,(R Z6309 u80 80),Z2749,Z2749⟩⟩,⟨⟨Z141,(R (R Z4270 u20 20) u84 84),(R Z7387 u64 64),Z141⟩,⟨(R u24 (R (R Z1226 u8 8) u20 20) 24),(R Z5228 u106 106),(R u24 (R (R Z1226 u8 8) u20 20) 24),(R u24 (R (R Z1226 u8 8) u20 20) 24)⟩,⟨(R u40 Z2047 40),(R Z5618 u106 106),(R u40 Z2047 40),(R u40 Z2047 40)⟩,⟨(R u60 Z2962 60),(R Z6636 u44 44),(R u60 Z2962 60),(R u60 Z2962 60)⟩⟩,⟨⟨(R u65 Z441 65),(R Z4488 u106 106),(R Z7481 u80 80),(R u65 Z441 65)⟩,⟨Z1408,(R (R Z5328 u20 20) u84 84),Z1408,Z1408⟩,⟨(R u109 Z2319 109),(R Z5728 u103 103),(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3352,(R Z6832 u44 44),Z3352,Z3352⟩⟩,⟨⟨(R Z590 u44 44),Z4925,(R Z7698 u44 44),(R Z590 u44 44)⟩,⟨(R u63 (R u29 Z1566 29) 63),Z5422,(R u63 (R u29 Z1566 29) 63),(R u63 (R u29 Z1566 29) 63)⟩,⟨(R u49 Z2525 49),Z5976,(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨Z3637,Z7039,Z3637,Z3637⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z4056,(R Z7282 u64 64),(R u65 Z28 65)⟩,⟨(R u93 Z1082 93),Z5023,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1864,Z5538,Z1864,Z1864⟩,⟨Z2787,Z6364,Z2787,Z2787⟩⟩,⟨⟨(R u65 Z221 65),Z4319,(R Z7406 u80 80),(R u65 Z221 65)⟩,⟨Z1323,(R Z5250 u103 103),Z1323,Z1323⟩,⟨(R Z2157 u44 44),Z5643,(R Z2157 u44 44),(R Z2157 u44 44)⟩,⟨(R u60 Z3009 60),Z6692,(R u60 Z3009 60),(R u60 Z3009 60)⟩⟩,⟨⟨(R u78 Z502 78),(R Z4547 u126 126),Z7522,(R u78 Z502 78)⟩,⟨Z1440,(R (R (R Z5350 u20 20) u84 84) u126 126),Z1440,Z1440⟩,⟨Z2382,(R Z5759 u126 126),Z2382,Z2382⟩,⟨Z3432,Z6853,Z3432,Z3432⟩⟩,⟨⟨(R Z617 u80 80),(R (R Z4943 u20 20) u84 84),(R Z7734 u44 44),(R Z617 u80 80)⟩,⟨Z1645,Z5443,Z1645,Z1645⟩,⟨(R u113 Z2557 113),Z6036,(R u113 Z2557 113),(R u113 Z2557 113)⟩,⟨Z3691,Z7085,Z3691,Z3691⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4096 u106 106),(R Z7313 u44 44),(R u65 Z62 65)⟩,⟨(R Z1143 u88 88),(R Z5049 u126 126),(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨(R u40 Z1936 40),(R (R Z5564 u103 103) u126 126),(R u40 Z1936 40),(R u40 Z1936 40)⟩,⟨Z2840,Z6440,Z2840,Z2840⟩⟩,⟨⟨(R u72 Z286 72),(R Z4362 u126 126),(R Z7440 u80 80),(R u72 Z286 72)⟩,⟨Z1351,(R Z5270 u106 106),Z1351,Z1351⟩,⟨Z2223,(R Z5670 u126 126),Z2223,Z2223⟩,⟨(R (R u60 (R Z3075 u44 44) 60) u64 64),(R Z6763 u64 64),(R (R u60 (R Z3075 u44 44) 60) u64 64),(R (R u60 (R Z3075 u44 44) 60) u64 64)⟩⟩,⟨⟨Z543,Z4599,(R Z7548 u44 44),Z543⟩,⟨(R (R u29 Z1483 29) u61 61),(R (R (R Z5371 u20 20) u84 84) u126 126),(R (R u29 Z1483 29) u61 61),(R (R u29 Z1483 29) u61 61)⟩,⟨Z2467,(R (R Z5794 u103 103) u126 126),Z2467,Z2467⟩,⟨Z3498,(R Z6931 u64 64),Z3498,Z3498⟩⟩,⟨⟨Z767,Z4962,(R Z7762 u64 64),Z767⟩,⟨Z1723,(R Z5465 u103 103),Z1723,Z1723⟩,⟨(R u113 Z2604 113),Z6120,(R u113 Z2604 113),(R u113 Z2604 113)⟩,⟨Z3756,(R Z7130 u44 44),Z3756,Z3756⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z4220,(R Z7352 u64 64),(R u1 Z100 1)⟩,⟨Z1190,Z5210,Z1190,Z1190⟩,⟨(R u40 Z1982 40),(R Z5596 u126 126),(R u40 Z1982 40),(R u40 Z1982 40)⟩,⟨(R (R Z2890 u88 88) u104 104),Z6548,(R (R Z2890 u88 88) u104 104),(R (R Z2890 u88 88) u104 104)⟩⟩,⟨⟨(R u72 Z334 72),Z4436,(R Z7458 u80 80),(R u72 Z334 72)⟩,⟨Z1381,(R (R Z5296 u106 106) u126 126),Z1381,Z1381⟩,⟨(R (R Z2291 u106 106) u124 124),Z5708,(R (R Z2291 u106 106) u124 124),(R (R Z2291 u106 106) u124 124)⟩,⟨(R (R (R Z3311 u124 124) u126 126) u127 127),(R Z6783 u80 80),(R (R (R Z3311 u124 124) u126 126) u127 127),(R (R (R Z3311 u124 124) u126 126) u127 127)⟩⟩,⟨⟨Z562,(R Z4655 u106 106),Z7603,Z562⟩,⟨(R u29 Z1505 29),(R (R (R Z5392 u20 20) u84 84) u103 103),(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u113 Z2508 113),(R (R Z5826 u103 103) u126 126),(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3575,Z6992,Z3575,Z3575⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z4982,(R Z7819 u44 44),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1786,(R (R Z5486 u103 103) u126 126),Z1786,Z1786⟩,⟨(R Z2677 u84 84),Z6220,(R Z2677 u84 84),(R Z2677 u84 84)⟩,⟨Z3813,Z7179,Z3813,Z3813⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3877,Z7243,(R u1 Z13 1)⟩,⟨Z980,Z5006,Z7846,Z980⟩,⟨Z1834,Z5522,Z1834,Z1834⟩,⟨Z2757,(R (R Z6321 u44 44) u80 80),Z2757,Z2757⟩⟩,⟨⟨(R Z165 u20 20),(R (R Z4278 u20 20) u84 84),(R Z7391 u64 64),(R Z165 u20 20)⟩,⟨Z1278,(R Z5233 u126 126),Z1278,Z1278⟩,⟨(R u40 (R Z2055 u8 8) 40),(R Z5623 u126 126),(R u40 (R Z2055 u8 8) 40),(R u40 (R Z2055 u8 8) 40)⟩,⟨(R (R (R Z2995 u106 106) u124 124) u126 126),(R (R Z6652 u44 44) u64 64),(R (R (R Z2995 u106 106) u124 124) u126 126),(R (R (R Z2995 u106 106) u124 124) u126 126)⟩⟩,⟨⟨Z459,(R Z4506 u126 126),(R Z7486 u80 80),Z459⟩,⟨Z1412,(R (R Z5334 u20 20) u84 84),Z1412,Z1412⟩,⟨(R u109 Z2325 109),(R Z5734 u106 106),(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3359,Z6836,Z3359,Z3359⟩⟩,⟨⟨Z595,(R Z4929 u103 103),Z7702,Z595⟩,⟨(R u93 Z1580 93),Z5427,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u49 Z2529 49),Z5992,(R u49 Z2529 49),(R u49 Z2529 49)⟩,⟨Z3644,(R Z7068 u80 80),Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4064,(R Z7297 u80 80),(R u65 Z34 65)⟩,⟨Z1101,(R (R Z5029 u103 103) u106 106),Z1101,Z1101⟩,⟨(R Z1869 u104 104),(R Z5544 u106 106),(R Z1869 u104 104),(R Z1869 u104 104)⟩,⟨(R u63 Z2801 63),Z6384,(R u63 Z2801 63),(R u63 Z2801 63)⟩⟩,⟨⟨(R u65 Z233 65),Z4330,(R Z7413 u80 80),(R u65 Z233 65)⟩,⟨Z1331,Z5254,Z1331,Z1331⟩,⟨Z2161,Z5654,Z2161,Z2161⟩,⟨Z3045,(R Z6708 u64 64),Z3045,Z3045⟩⟩,⟨⟨Z517,(R Z4559 u103 103),Z7528,Z517⟩,⟨(R Z1460 u84 84),(R (R (R Z5356 u20 20) u84 84) u106 106),(R Z1460 u84 84),(R Z1460 u84 84)⟩,⟨(R u45 Z2386 45),(R (R Z5766 u103 103) u126 126),(R u45 Z2386 45),(R u45 Z2386 45)⟩,⟨Z3460,(R Z6864 u44 44),Z3460,Z3460⟩⟩,⟨⟨(R u78 Z715 78),(R (R Z4947 u20 20) u84 84),Z7739,(R u78 Z715 78)⟩,⟨(R (R Z1656 u80 80) u88 88),(R Z5447 u106 106),(R (R Z1656 u80 80) u88 88),(R (R Z1656 u80 80) u88 88)⟩,⟨(R u49 Z2576 49),Z6060,(R u49 Z2576 49),(R u49 Z2576 49)⟩,⟨Z3710,Z7091,Z3710,Z3710⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4115 u126 126),(R Z7319 u64 64),(R u65 Z66 65)⟩,⟨(R Z1147 u88 88),(R (R Z5195 u20 20) u84 84),(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨Z1949,(R (R Z5570 u106 106) u126 126),Z1949,Z1949⟩,⟨(R u40 Z2846 40),Z6500,(R u40 Z2846 40),(R u40 Z2846 40)⟩⟩,⟨⟨(R u78 Z290 78),Z4384,(R Z7444 u80 80),(R u78 Z290 78)⟩,⟨Z1356,(R Z5277 u103 103),Z1356,Z1356⟩,⟨Z2236,Z5675,Z2236,Z2236⟩,⟨(R u109 (R u93 Z3151 93) 109),Z6769,(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨Z547,(R Z4615 u126 126),Z7552,Z547⟩,⟨(R u93 Z1488 93),(R (R Z5376 u20 20) u84 84),(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R Z2484 u80 80),(R (R Z5800 u106 106) u126 126),(R Z2484 u80 80),(R Z2484 u80 80)⟩,⟨Z3505,(R Z6937 u80 80),Z3505,Z3505⟩⟩,⟨⟨(R (R Z774 u77 77) u80 80),Z4968,(R Z7777 u44 44),(R (R Z774 u77 77) u80 80)⟩,⟨Z1733,Z5469,Z1733,Z1733⟩,⟨(R u113 Z2614 113),Z6148,(R u113 Z2614 113),(R u113 Z2614 113)⟩,⟨Z3762,Z7140,Z3762,Z3762⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),(R Z4228 u106 106),Z7360,(R u1 Z104 1)⟩,⟨Z1194,(R Z5214 u103 103),Z1194,Z1194⟩,⟨Z1993,(R Z5601 u106 106),Z1993,Z1993⟩,⟨(R u113 Z2921 113),Z6564,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R u72 Z380 72),(R Z4444 u106 106),(R (R Z7469 u44 44) u80 80),(R u72 Z380 72)⟩,⟨Z1385,(R Z5308 u126 126),Z1385,Z1385⟩,⟨(R u45 Z2297 45),Z5712,(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨(R (R Z3315 u124 124) u127 127),(R Z6788 u80 80),(R (R Z3315 u124 124) u127 127),(R (R Z3315 u124 124) u127 127)⟩⟩,⟨⟨Z566,Z4675,(R Z7616 u44 44),Z566⟩,⟨(R u93 Z1528 93),(R (R (R Z5399 u20 20) u84 84) u106 106),(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u113 Z2512 113),(R Z5839 u106 106),(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3595,Z7004,Z3595,Z3595⟩⟩,⟨⟨(R Z905 u20 20),Z4986,(R Z7824 u44 44),(R Z905 u20 20)⟩,⟨Z1791,(R (R Z5492 u106 106) u126 126),Z1791,Z1791⟩,⟨Z2681,Z6240,Z2681,Z2681⟩,⟨Z3821,Z7185,Z3821,Z3821⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3881,Z7252,(R u65 Z20 65)⟩,⟨(R Z985 u84 84),Z5012,(R Z7851 u64 64),(R Z985 u84 84)⟩,⟨Z1847,Z5527,Z1847,Z1847⟩,⟨Z2773,(R Z6336 u80 80),Z2773,Z2773⟩⟩,⟨⟨(R u72 Z174 72),(R (R (R Z4288 u20 20) u84 84) u106 106),Z7395,(R u72 Z174 72)⟩,⟨(R u93 Z1292 93),(R Z5239 u103 103),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z2107,(R (R Z5630 u103 103) u126 126),Z2107,Z2107⟩,⟨Z2999,Z6668,Z2999,Z2999⟩⟩,⟨⟨Z479,Z4519,(R Z7494 u44 44),Z479⟩,⟨(R u60 Z1417 60),(R (R Z5340 u20 20) u84 84),(R u60 Z1417 60),(R u60 Z1417 60)⟩,⟨(R u45 Z2331 45),(R Z5741 u126 126),(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z3382,Z6842,Z3382,Z3382⟩⟩,⟨⟨Z605,Z4933,(R Z7714 u44 44),Z605⟩,⟨(R u93 Z1591 93),Z5433,(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u113 Z2549 113),(R Z6004 u44 44),(R u113 Z2549 113),(R u113 Z2549 113)⟩,⟨Z3652,(R (R Z7075 u44 44) u80 80),Z3652,Z3652⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4076,(R Z7302 u80 80),(R u1 Z38 1)⟩,⟨(R u24 Z1111 24),(R Z5036 u106 106),(R u24 Z1111 24),(R u24 Z1111 24)⟩,⟨(R u45 Z1880 45),(R Z5551 u103 103),(R u45 Z1880 45),(R u45 Z1880 45)⟩,⟨Z2817,(R Z6400 u64 64),Z2817,Z2817⟩⟩,⟨⟨(R Z270 u8 8),Z4336,(R Z7418 u80 80),(R Z270 u8 8)⟩,⟨Z1341,(R Z5260 u103 103),Z1341,Z1341⟩,⟨Z2209,Z5658,Z2209,Z2209⟩,⟨(R Z3049 u124 124),Z6753,(R Z3049 u124 124),(R Z3049 u124 124)⟩⟩,⟨⟨Z528,Z4568,Z7533,Z528⟩,⟨(R (R Z1464 u84 84) u124 124),(R (R (R Z5361 u20 20) u84 84) u126 126),(R (R Z1464 u84 84) u124 124),(R (R Z1464 u84 84) u124 124)⟩,⟨(R u63 (R u45 Z2396 45) 63),(R (R Z5772 u106 106) u126 126),(R u63 (R u45 Z2396 45) 63),(R u63 (R u45 Z2396 45) 63)⟩,⟨Z3467,Z6871,Z3467,Z3467⟩⟩,⟨⟨(R (R u78 (R Z721 u77 77) 78) u80 80),Z4953,(R Z7751 u44 44),(R (R u78 (R Z721 u77 77) 78) u80 80)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5454,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u49 Z2586 49),Z6080,(R u49 Z2586 49),(R u49 Z2586 49)⟩,⟨Z3718,(R Z7100 u44 44),Z3718,Z3718⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4195,(R Z7331 u64 64),(R u65 Z70 65)⟩,⟨(R u24 Z1154 24),(R (R Z5199 u20 20) u84 84),(R u24 Z1154 24),(R u24 Z1154 24)⟩,⟨Z1969,(R Z5582 u126 126),Z1969,Z1969⟩,⟨(R u24 Z2853 24),Z6520,(R u24 Z2853 24),(R u24 Z2853 24)⟩⟩,⟨⟨Z320,Z4403,(R Z7449 u80 80),Z320⟩,⟨Z1360,Z5281,Z1360,Z1360⟩,⟨Z2240,(R Z5682 u103 103),Z2240,Z2240⟩,⟨(R (R Z3182 u61 61) u64 64),Z6774,(R (R Z3182 u61 61) u64 64),(R (R Z3182 u61 61) u64 64)⟩⟩,⟨⟨Z554,(R Z4627 u103 103),(R Z7556 u64 64),Z554⟩,⟨(R u93 Z1493 93),(R (R (R Z5382 u20 20) u84 84) u103 103),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u49 Z2490 49),Z5807,(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3545,(R Z6944 u80 80),Z3545,Z3545⟩⟩,⟨⟨Z787,(R Z4972 u106 106),Z7784,Z787⟩,⟨Z1750,Z5475,Z1750,Z1750⟩,⟨Z2626,Z6180,Z2626,Z2626⟩,⟨Z3767,(R Z7155 u44 44),Z3767,Z3767⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z4246 u126 126),Z7365,(R u65 Z118 65)⟩,⟨(R Z1198 u88 88),Z5218,(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨(R u40 Z2032 40),(R Z5606 u126 126),(R u40 Z2032 40),(R u40 Z2032 40)⟩,⟨(R u113 Z2934 113),(R Z6576 u44 44),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R (R (R (R u72 Z403 72) u80 80) u88 88) u104 104),Z4451,(R (R (R Z7473 u44 44) u64 64) u80 80),(R (R (R (R u72 Z403 72) u80 80) u88 88) u104 104)⟩,⟨Z1392,(R (R Z5316 u20 20) u84 84),Z1392,Z1392⟩,⟨(R u45 Z2305 45),(R Z5718 u106 106),(R u45 Z2305 45),(R u45 Z2305 45)⟩,⟨Z3325,(R (R Z6792 u64 64) u80 80),Z3325,Z3325⟩⟩,⟨⟨Z571,(R Z4703 u126 126),Z7630,Z571⟩,⟨(R u93 (R u78 Z1534 78) 93),(R (R (R Z5406 u20 20) u84 84) u126 126),(R u93 (R u78 Z1534 78) 93),(R u93 (R u78 Z1534 78) 93)⟩,⟨(R u113 Z2516 113),(R (R Z5848 u106 106) u126 126),(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3615,(R Z7020 u44 44),Z3615,Z3615⟩⟩,⟨⟨Z927,Z4992,(R Z7830 u44 44),Z927⟩,⟨(R Z1814 u103 103),Z5499,(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨(R u113 Z2714 113),Z6272,(R u113 Z2714 113),(R u113 Z2714 113)⟩,⟨Z3830,(R Z7193 u80 80),Z3830,Z3830⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3885,(R Z7264 u64 64),(R u65 Z24 65)⟩,⟨(R u29 Z1044 29),Z5017,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1854,(R Z5534 u103 103),Z1854,Z1854⟩,⟨Z2783,(R (R Z6345 u64 64) u80 80),Z2783,Z2783⟩⟩,⟨⟨(R Z191 u84 84),(R (R Z4296 u20 20) u84 84),(R Z7401 u80 80),(R Z191 u84 84)⟩,⟨Z1307,(R Z5245 u126 126),Z1307,Z1307⟩,⟨(R Z2133 u106 106),(R (R Z5636 u106 106) u126 126),(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨(R u63 (R u60 Z3004 60) 63),Z6680,(R u63 (R u60 Z3004 60) 63),(R u63 (R u60 Z3004 60) 63)⟩⟩,⟨⟨Z488,(R Z4528 u106 106),(R Z7515 u44 44),Z488⟩,⟨Z1425,(R (R (R Z5344 u20 20) u84 84) u103 103),Z1425,Z1425⟩,⟨(R u45 Z2337 45),(R Z5753 u103 103),(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨Z3413,(R Z6847 u64 64),Z3413,Z3413⟩⟩,⟨⟨(R Z612 u80 80),(R (R Z4939 u20 20) u84 84),Z7720,(R Z612 u80 80)⟩,⟨(R u24 Z1611 24),Z5437,(R u24 Z1611 24),(R u24 Z1611 24)⟩,⟨(R u113 Z2553 113),Z6017,(R u113 Z2553 113),(R u113 Z2553 113)⟩,⟨Z3680,(R Z7080 u80 80),Z3680,Z3680⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4088,Z7307,(R u1 Z42 1)⟩,⟨Z1131,Z5042,Z1131,Z1131⟩,⟨Z1924,(R (R Z5559 u103 103) u106 106),Z1924,Z1924⟩,⟨(R Z2836 u103 103),(R Z6424 u44 44),(R Z2836 u103 103),(R Z2836 u103 103)⟩⟩,⟨⟨(R u78 Z281 78),(R Z4344 u106 106),(R Z7435 u80 80),(R u78 Z281 78)⟩,⟨Z1347,Z5264,Z1347,Z1347⟩,⟨Z2217,(R Z5665 u106 106),Z2217,Z2217⟩,⟨(R u60 Z3056 60),Z6758,(R u60 Z3056 60),(R u60 Z3056 60)⟩⟩,⟨⟨Z536,(R Z4589 u103 103),Z7537,Z536⟩,⟨(R u29 Z1471 29),(R (R (R Z5366 u20 20) u84 84) u106 106),(R u29 Z1471 29),(R u29 Z1471 29)⟩,⟨(R u109 Z2412 109),(R Z5781 u126 126),(R u109 Z2412 109),(R u109 Z2412 109)⟩,⟨Z3489,Z6876,Z3489,Z3489⟩⟩,⟨⟨Z746,(R Z4958 u103 103),Z7757,Z746⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5458,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u49 Z2590 49),Z6096,(R u49 Z2590 49),(R u49 Z2590 49)⟩,⟨Z3735,Z7124,Z3735,Z3735⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z4211,Z7348,(R u1 Z90 1)⟩,⟨Z1167,(R (R Z5203 u20 20) u84 84),Z1167,Z1167⟩,⟨(R Z1974 u104 104),(R Z5591 u106 106),(R Z1974 u104 104),(R Z1974 u104 104)⟩,⟨Z2868,Z6533,Z2868,Z2868⟩⟩,⟨⟨(R u72 Z328 72),Z4428,(R (R Z7454 u44 44) u80 80),(R u72 Z328 72)⟩,⟨Z1370,(R Z5287 u103 103),Z1370,Z1370⟩,⟨Z2277,(R (R Z5691 u106 106) u126 126),Z2277,Z2277⟩,⟨(R (R u63 (R Z3234 u61 61) 63) u64 64),(R Z6778 u64 64),(R (R u63 (R Z3234 u61 61) 63) u64 64),(R (R u63 (R Z3234 u61 61) 63) u64 64)⟩⟩,⟨⟨Z558,(R (R Z4643 u103 103) u126 126),Z7579,Z558⟩,⟨Z1500,(R (R Z5386 u20 20) u84 84),Z1500,Z1500⟩,⟨(R u49 Z2500 49),(R (R Z5818 u103 103) u106 106),(R u49 Z2500 49),(R u49 Z2500 49)⟩,⟨Z3563,Z6982,Z3563,Z3563⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R Z4977 u126 126),Z7794,(R u49 (R u1 Z846 1) 49)⟩,⟨(R Z1762 u106 106),(R (R Z5481 u103 103) u106 106),(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨Z2660,Z6200,Z2660,Z2660⟩,⟨Z3794,(R Z7166 u64 64),Z3794,Z3794⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),(R (R Z4256 u20 20) u84 84),(R Z7380 u44 44),(R u65 Z128 65)⟩,⟨(R u24 Z1210 24),Z5224,(R u24 Z1210 24),(R u24 Z1210 24)⟩,⟨(R u40 Z2038 40),Z5612,(R u40 Z2038 40),(R u40 Z2038 40)⟩,⟨(R u60 Z2947 60),Z6592,(R u60 Z2947 60),(R u60 Z2947 60)⟩⟩,⟨⟨(R u1 Z408 1),(R Z4464 u126 126),(R Z7477 u80 80),(R u1 Z408 1)⟩,⟨Z1396,(R (R Z5321 u20 20) u84 84),Z1396,Z1396⟩,⟨(R u109 Z2314 109),(R Z5723 u126 126),(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3335,Z6809,Z3335,Z3335⟩⟩,⟨⟨Z579,(R (R Z4921 u20 20) u84 84),Z7692,Z579⟩,⟨(R u29 Z1556 29),Z5418,(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u113 Z2521 113),Z5956,(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨Z3620,Z7029,Z3620,Z3620⟩⟩,⟨⟨(R Z933 u84 84),Z4996,Z7834,(R Z933 u84 84)⟩,⟨(R u40 Z1819 40),Z5511,(R u40 Z1819 40),(R u40 Z1819 40)⟩,⟨Z2736,(R Z6292 u64 64),Z2736,Z2736⟩,⟨Z3860,(R Z7198 u80 80),Z3860,Z3860⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3874,Z7209,(R u1 Z8 1)⟩,⟨(R Z960 u20 20),Z5003,(R Z7842 u64 64),(R Z960 u20 20)⟩,⟨Z1828,Z5517,Z1828,Z1828⟩,⟨Z2750,(R Z6312 u80 80),Z2750,Z2750⟩⟩,⟨⟨(R (R Z162 u8 8) u20 20),(R (R Z4274 u20 20) u84 84),Z7388,(R (R Z162 u8 8) u20 20)⟩,⟨(R u24 (R (R Z1227 u8 8) u20 20) 24),Z5229,(R u24 (R (R Z1227 u8 8) u20 20) 24),(R u24 (R (R Z1227 u8 8) u20 20) 24)⟩,⟨(R u40 Z2051 40),Z5619,(R u40 Z2051 40),(R u40 Z2051 40)⟩,⟨Z2965,(R Z6640 u44 44),Z2965,Z2965⟩⟩,⟨⟨(R u65 Z446 65),Z4491,(R (R Z7482 u64 64) u80 80),(R u65 Z446 65)⟩,⟨Z1409,(R (R Z5330 u20 20) u84 84),Z1409,Z1409⟩,⟨(R u109 Z2320 109),(R (R Z5730 u103 103) u126 126),(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3353,Z6833,Z3353,Z3353⟩⟩,⟨⟨(R Z591 u44 44),Z4926,Z7699,(R Z591 u44 44)⟩,⟨(R u29 Z1567 29),(R Z5423 u103 103),(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u49 Z2526 49),Z5980,(R u49 Z2526 49),(R u49 Z2526 49)⟩,⟨Z3639,(R Z7052 u64 64),Z3639,Z3639⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R (R Z4058 u20 20) u84 84),Z7284,(R u65 Z30 65)⟩,⟨(R u93 Z1083 93),Z5024,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨(R Z1865 u104 104),(R Z5540 u126 126),(R Z1865 u104 104),(R Z1865 u104 104)⟩,⟨(R u63 Z2792 63),Z6368,(R u63 Z2792 63),(R u63 Z2792 63)⟩⟩,⟨⟨(R u65 Z226 65),Z4320,(R Z7407 u80 80),(R u65 Z226 65)⟩,⟨Z1327,(R Z5251 u106 106),Z1327,Z1327⟩,⟨(R Z2158 u44 44),(R Z5645 u126 126),(R Z2158 u44 44),(R Z2158 u44 44)⟩,⟨(R u63 Z3012 63),Z6696,(R u63 Z3012 63),(R u63 Z3012 63)⟩⟩,⟨⟨(R Z509 u106 106),(R Z4548 u126 126),(R Z7524 u44 44),(R Z509 u106 106)⟩,⟨Z1442,(R (R Z5352 u20 20) u84 84),Z1442,Z1442⟩,⟨(R u45 Z2383 45),(R (R Z5761 u103 103) u106 106),(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨Z3433,Z6854,Z3433,Z3433⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),(R (R (R Z4944 u20 20) u84 84) u103 103),Z7735,(R u45 (R u29 Z634 29) 45)⟩,⟨(R (R Z1653 u80 80) u88 88),Z5444,(R (R Z1653 u80 80) u88 88),(R (R Z1653 u80 80) u88 88)⟩,⟨(R u113 Z2558 113),(R Z6044 u80 80),(R u113 Z2558 113),(R u113 Z2558 113)⟩,⟨Z3704,Z7086,Z3704,Z3704⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4099,Z7314,(R u65 Z63 65)⟩,⟨(R Z1144 u88 88),(R Z5052 u126 126),(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨(R u40 Z1937 40),(R Z5566 u106 106),(R u40 Z1937 40),(R u40 Z1937 40)⟩,⟨Z2841,Z6444,Z2841,Z2841⟩⟩,⟨⟨(R u78 (R u72 Z287 72) 78),(R Z4363 u126 126),(R Z7441 u80 80),(R u78 (R u72 Z287 72) 78)⟩,⟨Z1353,Z5272,Z1353,Z1353⟩,⟨Z2224,(R Z5672 u103 103),Z2224,Z2224⟩,⟨(R (R u60 (R Z3077 u44 44) 60) u64 64),(R Z6764 u80 80),(R (R u60 (R Z3077 u44 44) 60) u64 64),(R (R u60 (R Z3077 u44 44) 60) u64 64)⟩⟩,⟨⟨Z544,Z4600,(R Z7549 u44 44),Z544⟩,⟨(R u93 Z1484 93),(R (R Z5373 u20 20) u84 84),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨Z2473,(R Z5796 u106 106),Z2473,Z2473⟩,⟨Z3500,(R Z6932 u80 80),Z3500,Z3500⟩⟩,⟨⟨(R (R Z771 u77 77) u80 80),(R Z4964 u126 126),Z7764,(R (R Z771 u77 77) u80 80)⟩,⟨Z1727,(R Z5466 u106 106),Z1727,Z1727⟩,⟨(R u113 Z2605 113),Z6132,(R u113 Z2605 113),(R u113 Z2605 113)⟩,⟨Z3758,Z7131,Z3758,Z3758⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),(R Z4223 u103 103),Z7353,(R u1 Z101 1)⟩,⟨Z1191,Z5211,Z1191,Z1191⟩,⟨(R u40 Z1983 40),Z5598,(R u40 Z1983 40),(R u40 Z1983 40)⟩,⟨(R (R Z2891 u88 88) u104 104),Z6552,(R (R Z2891 u88 88) u104 104),(R (R Z2891 u88 88) u104 104)⟩⟩,⟨⟨Z340,(R Z4439 u103 103),(R Z7459 u80 80),Z340⟩,⟨Z1382,Z5298,Z1382,Z1382⟩,⟨(R (R Z2292 u106 106) u124 124),(R Z5709 u103 103),(R (R Z2292 u106 106) u124 124),(R (R Z2292 u106 106) u124 124)⟩,⟨(R (R (R Z3312 u124 124) u126 126) u127 127),(R Z6784 u80 80),(R (R (R Z3312 u124 124) u126 126) u127 127),(R (R (R Z3312 u124 124) u126 126) u127 127)⟩⟩,⟨⟨Z563,(R Z4659 u106 106),(R Z7604 u64 64),Z563⟩,⟨(R u29 Z1507 29),(R (R (R Z5393 u20 20) u84 84) u103 103),(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u113 Z2509 113),(R Z5828 u103 103),(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3589,(R Z6994 u44 44),Z3589,Z3589⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R Z4983 u103 103),(R Z7820 u44 44),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1787,(R Z5488 u106 106),Z1787,Z1787⟩,⟨(R (R Z2678 u84 84) u124 124),Z6224,(R (R Z2678 u84 84) u124 124),(R (R Z2678 u84 84) u124 124)⟩,⟨Z3816,(R Z7181 u44 44),Z3816,Z3816⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3878,Z7245,(R u1 Z16 1)⟩,⟨Z982,Z5007,(R Z7847 u64 64),Z982⟩,⟨(R u40 Z1837 40),Z5523,(R u40 Z1837 40),(R u40 Z1837 40)⟩,⟨Z2763,(R (R Z6324 u44 44) u80 80),Z2763,Z2763⟩⟩,⟨⟨(R (R Z166 u8 8) u20 20),(R (R Z4280 u20 20) u84 84),Z7392,(R (R Z166 u8 8) u20 20)⟩,⟨(R u93 Z1281 93),Z5235,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R u40 (R Z2056 u8 8) 40),(R Z5626 u103 103),(R u40 (R Z2056 u8 8) 40),(R u40 (R Z2056 u8 8) 40)⟩,⟨(R (R Z2996 u106 106) u124 124),Z6656,(R (R Z2996 u106 106) u124 124),(R (R Z2996 u106 106) u124 124)⟩⟩,⟨⟨Z469,(R Z4507 u126 126),(R (R Z7487 u64 64) u80 80),Z469⟩,⟨Z1413,(R (R Z5335 u20 20) u84 84),Z1413,Z1413⟩,⟨(R u109 (R Z2328 u77 77) 109),(R (R Z5736 u106 106) u126 126),(R u109 (R Z2328 u77 77) 109),(R u109 (R Z2328 u77 77) 109)⟩,⟨Z3368,Z6837,Z3368,Z3368⟩⟩,⟨⟨Z599,(R Z4930 u106 106),Z7703,Z599⟩,⟨(R u93 Z1581 93),(R Z5429 u126 126),(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u49 Z2530 49),Z5993,(R u49 Z2530 49),(R u49 Z2530 49)⟩,⟨Z3645,(R Z7069 u80 80),Z3645,Z3645⟩⟩⟩,⟨⟨⟨Z35,Z4067,(R Z7298 u80 80),Z35⟩,⟨(R u24 Z1106 24),(R Z5030 u103 103),(R u24 Z1106 24),(R u24 Z1106 24)⟩,⟨(R Z1870 u104 104),Z5546,(R Z1870 u104 104),(R Z1870 u104 104)⟩,⟨(R u63 Z2804 63),Z6388,(R u63 Z2804 63),(R u63 Z2804 63)⟩⟩,⟨⟨(R Z244 u77 77),Z4332,(R Z7414 u80 80),(R Z244 u77 77)⟩,⟨Z1333,(R Z5256 u126 126),Z1333,Z1333⟩,⟨(R Z2162 u44 44),(R Z5655 u103 103),(R Z2162 u44 44),(R Z2162 u44 44)⟩,⟨(R (R Z3046 u124 124) u127 127),(R Z6712 u64 64),(R (R Z3046 u124 124) u127 127),(R (R Z3046 u124 124) u127 127)⟩⟩,⟨⟨Z518,(R Z4560 u103 103),Z7529,Z518⟩,⟨(R (R Z1461 u84 84) u124 124),(R (R Z5357 u20 20) u84 84),(R (R Z1461 u84 84) u124 124),(R (R Z1461 u84 84) u124 124)⟩,⟨(R u45 Z2393 45),(R Z5768 u106 106),(R u45 Z2393 45),(R u45 Z2393 45)⟩,⟨Z3462,(R Z6865 u44 44),Z3462,Z3462⟩⟩,⟨⟨(R (R u78 (R Z718 u77 77) 78) u80 80),(R (R Z4948 u20 20) u84 84),(R Z7740 u64 64),(R (R u78 (R Z718 u77 77) 78) u80 80)⟩,⟨(R (R Z1657 u80 80) u88 88),Z5448,(R (R Z1657 u80 80) u88 88),(R (R Z1657 u80 80) u88 88)⟩,⟨(R u49 Z2577 49),Z6064,(R u49 Z2577 49),(R u49 Z2577 49)⟩,⟨Z3712,Z7092,Z3712,Z3712⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4116 u126 126),Z7323,(R u65 Z67 65)⟩,⟨Z1148,(R (R Z5196 u20 20) u84 84),Z1148,Z1148⟩,⟨Z1957,Z5573,Z1957,Z1957⟩,⟨(R u24 Z2847 24),(R Z6508 u44 44),(R u24 Z2847 24),(R u24 Z2847 24)⟩⟩,⟨⟨(R u78 Z291 78),Z4387,(R (R Z7446 u44 44) u80 80),(R u78 Z291 78)⟩,⟨Z1357,(R Z5278 u106 106),Z1357,Z1357⟩,⟨Z2237,Z5676,Z2237,Z2237⟩,⟨(R (R Z3179 u61 61) u64 64),Z6770,(R (R Z3179 u61 61) u64 64),(R (R Z3179 u61 61) u64 64)⟩⟩,⟨⟨Z548,(R Z4616 u126 126),Z7553,Z548⟩,⟨(R u93 Z1489 93),(R (R Z5377 u20 20) u84 84),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R (R Z2485 u80 80) u104 104),Z5802,(R (R Z2485 u80 80) u104 104),(R (R Z2485 u80 80) u104 104)⟩,⟨Z3506,(R (R Z6939 u44 44) u80 80),Z3506,Z3506⟩⟩,⟨⟨(R Z776 u77 77),Z4969,(R Z7779 u44 44),(R Z776 u77 77)⟩,⟨Z1735,(R Z5471 u126 126),Z1735,Z1735⟩,⟨(R u113 Z2615 113),Z6152,(R u113 Z2615 113),(R u113 Z2615 113)⟩,⟨Z3763,(R Z7144 u64 64),Z3763,Z3763⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4231,(R Z7361 u64 64),(R u65 Z115 65)⟩,⟨(R Z1195 u88 88),(R Z5215 u106 106),(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨Z1996,Z5602,Z1996,Z1996⟩,⟨(R u113 Z2927 113),(R Z6565 u64 64),(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨(R (R (R u72 Z400 72) u80 80) u88 88),Z4447,(R (R Z7470 u44 44) u80 80),(R (R (R u72 Z400 72) u80 80) u88 88)⟩,⟨Z1388,(R (R Z5313 u20 20) u84 84),Z1388,Z1388⟩,⟨(R u45 Z2298 45),Z5713,(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨(R (R Z3316 u124 124) u126 126),(R Z6789 u80 80),(R (R Z3316 u124 124) u126 126),(R (R Z3316 u124 124) u126 126)⟩⟩,⟨⟨Z567,(R Z4687 u126 126),Z7618,Z567⟩,⟨(R u93 (R u78 Z1529 78) 93),(R (R (R (R Z5401 u20 20) u84 84) u106 106) u126 126),(R u93 (R u78 Z1529 78) 93),(R u93 (R u78 Z1529 78) 93)⟩,⟨(R u113 Z2513 113),(R (R Z5841 u106 106) u126 126),(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3596,(R Z7008 u64 64),Z3596,Z3596⟩⟩,⟨⟨(R Z906 u20 20),Z4987,(R Z7825 u44 44),(R Z906 u20 20)⟩,⟨Z1800,Z5494,Z1800,Z1800⟩,⟨(R u49 Z2682 49),Z6244,(R u49 Z2682 49),(R u49 Z2682 49)⟩,⟨Z3823,(R Z7187 u64 64),Z3823,Z3823⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3882,Z7254,(R u65 Z21 65)⟩,⟨(R Z986 u84 84),(R Z5013 u103 103),(R Z7852 u64 64),(R Z986 u84 84)⟩,⟨Z1848,(R Z5530 u126 126),Z1848,Z1848⟩,⟨Z2776,(R Z6340 u80 80),Z2776,Z2776⟩⟩,⟨⟨(R u72 Z178 72),(R (R Z4290 u20 20) u84 84),(R Z7396 u64 64),(R u72 Z178 72)⟩,⟨(R u93 Z1293 93),(R Z5240 u106 106),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R u109 Z2121 109),(R Z5632 u106 106),(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨(R u63 (R u60 Z3000 60) 63),(R Z6672 u64 64),(R u63 (R u60 Z3000 60) 63),(R u63 (R u60 Z3000 60) 63)⟩⟩,⟨⟨(R Z480 u14 14),Z4520,Z7495,(R Z480 u14 14)⟩,⟨Z1419,(R (R Z5341 u20 20) u84 84),Z1419,Z1419⟩,⟨(R u45 Z2332 45),Z5743,(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨Z3385,Z6843,Z3385,Z3385⟩⟩,⟨⟨Z606,(R Z4935 u126 126),(R Z7715 u44 44),Z606⟩,⟨(R u93 Z1593 93),Z5434,(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u113 Z2550 113),Z6008,(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨Z3671,(R Z7076 u80 80),Z3671,Z3671⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4080,(R Z7303 u80 80),(R u1 Z39 1)⟩,⟨Z1120,(R Z5037 u106 106),Z1120,Z1120⟩,⟨(R u109 Z1905 109),(R Z5552 u106 106),(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨Z2820,Z6408,Z2820,Z2820⟩⟩,⟨⟨(R u78 (R u72 Z275 72) 78),(R Z4339 u103 103),(R Z7419 u80 80),(R u78 (R u72 Z275 72) 78)⟩,⟨Z1342,(R Z5261 u106 106),Z1342,Z1342⟩,⟨(R Z2210 u44 44),(R Z5661 u126 126),(R Z2210 u44 44),(R Z2210 u44 44)⟩,⟨(R (R Z3050 u124 124) u127 127),Z6754,(R (R Z3050 u124 124) u127 127),(R (R Z3050 u124 124) u127 127)⟩⟩,⟨⟨Z530,Z4576,Z7534,Z530⟩,⟨(R (R Z1465 u84 84) u124 124),(R (R Z5363 u20 20) u84 84),(R (R Z1465 u84 84) u124 124),(R (R Z1465 u84 84) u124 124)⟩,⟨(R u45 Z2397 45),Z5774,(R u45 Z2397 45),(R u45 Z2397 45)⟩,⟨Z3471,Z6872,Z3471,Z3471⟩⟩,⟨⟨(R u78 (R Z722 u77 77) 78),Z4954,(R Z7752 u44 44),(R u78 (R Z722 u77 77) 78)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5455,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u49 Z2587 49),Z6084,(R u49 Z2587 49),(R u49 Z2587 49)⟩,⟨Z3719,(R Z7106 u64 64),Z3719,Z3719⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4196,Z7343,(R u65 Z71 65)⟩,⟨(R u24 Z1155 24),(R (R (R Z5200 u20 20) u84 84) u103 103),(R u24 Z1155 24),(R u24 Z1155 24)⟩,⟨(R Z1971 u104 104),Z5587,(R Z1971 u104 104),(R Z1971 u104 104)⟩,⟨(R u40 (R u24 Z2856 24) 40),Z6524,(R u40 (R u24 Z2856 24) 40),(R u40 (R u24 Z2856 24) 40)⟩⟩,⟨⟨(R Z323 u8 8),(R Z4414 u126 126),(R Z7450 u80 80),(R Z323 u8 8)⟩,⟨Z1363,(R Z5283 u126 126),Z1363,Z1363⟩,⟨Z2241,(R (R Z5685 u103 103) u126 126),Z2241,Z2241⟩,⟨(R Z3183 u61 61),Z6775,(R Z3183 u61 61),(R Z3183 u61 61)⟩⟩,⟨⟨Z555,(R Z4628 u103 103),Z7559,Z555⟩,⟨(R u93 Z1495 93),(R (R (R Z5383 u20 20) u84 84) u106 106),(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u49 Z2491 49),(R Z5809 u126 126),(R u49 Z2491 49),(R u49 Z2491 49)⟩,⟨Z3546,Z6948,Z3546,Z3546⟩⟩,⟨⟨Z796,Z4973,(R Z7786 u64 64),Z796⟩,⟨(R Z1759 u106 106),Z5476,(R Z1759 u106 106),(R Z1759 u106 106)⟩,⟨Z2628,Z6184,Z2628,Z2628⟩,⟨Z3773,(R Z7162 u64 64),Z3773,Z3773⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),(R Z4247 u126 126),Z7366,(R u65 Z125 65)⟩,⟨(R Z1199 u88 88),(R Z5220 u126 126),(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨(R u40 Z2033 40),Z5608,(R u40 Z2033 40),(R u40 Z2033 40)⟩,⟨(R u113 Z2939 113),Z6580,(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨(R (R (R (R u72 Z404 72) u80 80) u88 88) u104 104),Z4454,(R Z7474 u80 80),(R (R (R (R u72 Z404 72) u80 80) u88 88) u104 104)⟩,⟨Z1393,(R (R Z5317 u20 20) u84 84),Z1393,Z1393⟩,⟨(R u45 Z2306 45),Z5719,(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨Z3328,Z6795,Z3328,Z3328⟩⟩,⟨⟨Z573,(R Z4714 u126 126),Z7688,Z573⟩,⟨Z1553,(R (R Z5408 u20 20) u84 84),Z1553,Z1553⟩,⟨(R u113 Z2517 113),(R Z5858 u126 126),(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3616,Z7022,Z3616,Z3616⟩⟩,⟨⟨(R Z930 u84 84),Z4993,(R (R Z7831 u44 44) u64 64),(R Z930 u84 84)⟩,⟨Z1815,(R Z5501 u126 126),Z1815,Z1815⟩,⟨(R u113 Z2719 113),Z6276,(R u113 Z2719 113),(R u113 Z2719 113)⟩,⟨Z3854,(R (R Z7195 u44 44) u80 80),Z3854,Z3854⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3886,(R Z7275 u44 44),(R u65 Z25 65)⟩,⟨(R u29 Z1050 29),(R Z5019 u126 126),(R u29 Z1050 29),(R u29 Z1050 29)⟩,⟨Z1858,(R Z5535 u106 106),Z1858,Z1858⟩,⟨(R Z2784 u126 126),(R (R Z6348 u64 64) u80 80),(R Z2784 u126 126),(R Z2784 u126 126)⟩⟩,⟨⟨(R u1 Z195 1),(R (R Z4300 u20 20) u84 84),(R Z7402 u80 80),(R u1 Z195 1)⟩,⟨Z1309,Z5247,Z1309,Z1309⟩,⟨Z2144,Z5638,Z2144,Z2144⟩,⟨(R u63 (R u60 Z3005 60) 63),Z6681,(R u63 (R u60 Z3005 60) 63),(R u63 (R u60 Z3005 60) 63)⟩⟩,⟨⟨(R u78 Z491 78),Z4531,Z7516,(R u78 Z491 78)⟩,⟨(R u60 Z1426 60),(R (R (R Z5345 u20 20) u84 84) u106 106),(R u60 Z1426 60),(R u60 Z1426 60)⟩,⟨(R u109 Z2357 109),(R Z5754 u106 106),(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨Z3417,(R Z6849 u44 44),Z3417,Z3417⟩⟩,⟨⟨(R Z613 u80 80),(R (R Z4940 u20 20) u84 84),(R Z7722 u64 64),(R Z613 u80 80)⟩,⟨(R u24 Z1623 24),Z5438,(R u24 Z1623 24),(R u24 Z1623 24)⟩,⟨(R u113 Z2554 113),Z6020,(R u113 Z2554 113),(R u113 Z2554 113)⟩,⟨Z3684,(R (R Z7081 u64 64) u80 80),Z3684,Z3684⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z4091 u103 103),Z7309,(R u1 Z43 1)⟩,⟨Z1139,Z5043,Z1139,Z1139⟩,⟨(R u40 Z1925 40),(R Z5560 u103 103),(R u40 Z1925 40),(R u40 Z1925 40)⟩,⟨(R (R Z2837 u103 103) u127 127),Z6428,(R (R Z2837 u103 103) u127 127),(R (R Z2837 u103 103) u127 127)⟩⟩,⟨⟨(R u78 Z282 78),Z4351,(R (R Z7437 u44 44) u80 80),(R u78 Z282 78)⟩,⟨Z1348,(R Z5266 u126 126),Z1348,Z1348⟩,⟨Z2218,Z5666,Z2218,Z2218⟩,⟨(R u60 Z3061 60),Z6759,(R u60 Z3061 60),(R u60 Z3061 60)⟩⟩,⟨⟨Z539,(R Z4592 u103 103),(R Z7538 u64 64),Z539⟩,⟨(R u29 Z1473 29),(R (R Z5367 u20 20) u84 84),(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u109 Z2421 109),(R Z5784 u126 126),(R u109 Z2421 109),(R u109 Z2421 109)⟩,⟨Z3491,Z6879,Z3491,Z3491⟩⟩,⟨⟨Z747,(R Z4959 u106 106),(R Z7758 u64 64),Z747⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5459,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u49 Z2591 49),(R Z6100 u64 64),(R u49 Z2591 49),(R u49 Z2591 49)⟩,⟨Z3737,Z7125,Z3737,Z3737⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4212,Z7349,(R u1 Z91 1)⟩,⟨Z1174,(R (R Z5204 u20 20) u84 84),Z1174,Z1174⟩,⟨Z1975,Z5592,Z1975,Z1975⟩,⟨Z2871,Z6536,Z2871,Z2871⟩⟩,⟨⟨(R u72 Z329 72),Z4431,(R Z7455 u80 80),(R u72 Z329 72)⟩,⟨Z1374,(R Z5288 u103 103),Z1374,Z1374⟩,⟨Z2286,Z5693,Z2286,Z2286⟩,⟨(R (R u63 (R Z3235 u61 61) 63) u64 64),(R Z6779 u80 80),(R (R u63 (R Z3235 u61 61) 63) u64 64),(R (R u63 (R Z3235 u61 61) 63) u64 64)⟩⟩,⟨⟨Z559,(R (R Z4644 u103 103) u126 126),(R Z7590 u44 44),Z559⟩,⟨(R u29 Z1501 29),(R (R (R Z5388 u20 20) u84 84) u126 126),(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u49 Z2505 49),(R (R Z5819 u103 103) u106 106),(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3564,Z6987,Z3564,Z3564⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z4979,(R Z7795 u64 64),(R u49 (R u1 Z849 1) 49)⟩,⟨(R Z1763 u106 106),(R Z5482 u103 103),(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨Z2666,(R Z6208 u44 44),Z2666,Z2666⟩,⟨Z3795,(R Z7169 u64 64),Z3795,Z3795⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),(R (R Z4258 u20 20) u84 84),(R Z7381 u44 44),(R u65 Z129 65)⟩,⟨(R u24 Z1216 24),Z5225,(R u24 Z1216 24),(R u24 Z1216 24)⟩,⟨(R u40 Z2041 40),Z5613,(R u40 Z2041 40),(R u40 Z2041 40)⟩,⟨Z2956,Z6596,Z2956,Z2956⟩⟩,⟨⟨(R u1 Z421 1),Z4480,(R (R Z7478 u64 64) u80 80),(R u1 Z421 1)⟩,⟨Z1404,(R (R Z5322 u20 20) u84 84),Z1404,Z1404⟩,⟨(R u109 Z2315 109),(R (R Z5725 u103 103) u106 106),(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3339,Z6813,Z3339,Z3339⟩⟩,⟨⟨Z582,Z4922,Z7694,Z582⟩,⟨(R u63 (R u29 Z1557 29) 63),Z5419,(R u63 (R u29 Z1557 29) 63),(R u63 (R u29 Z1557 29) 63)⟩,⟨Z2522,Z5960,Z2522,Z2522⟩,⟨Z3632,(R Z7030 u64 64),Z3632,Z3632⟩⟩,⟨⟨Z934,Z4997,Z7835,Z934⟩,⟨Z1821,Z5512,Z1821,Z1821⟩,⟨Z2742,(R Z6296 u80 80),Z2742,Z2742⟩,⟨Z3861,(R Z7200 u80 80),Z3861,Z3861⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p37845 ok37845)
