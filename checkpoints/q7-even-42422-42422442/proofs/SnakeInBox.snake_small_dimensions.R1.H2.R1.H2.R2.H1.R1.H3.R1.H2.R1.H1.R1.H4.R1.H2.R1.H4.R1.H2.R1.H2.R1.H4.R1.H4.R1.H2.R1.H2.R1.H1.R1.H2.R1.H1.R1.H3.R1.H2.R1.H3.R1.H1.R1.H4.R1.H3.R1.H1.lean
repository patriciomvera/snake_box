import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1_H2_R1_H3_R1_H1_R1_H4_R1_H3_R1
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
private def s31638 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3473791) (lf 972878681561825336) (lf 57349)) (node (lf 3020251173) (lf 900814488306286622) (lf 3020251173) (lf 3020251173)) (node (lf 59928820162629) (lf 1080976068271784012) (lf 59928820162629) (lf 59928820162629)) (node (lf 1957999) (lf 1153012773199069192) (lf 1957999) (lf 1957999))) (node (node (lf 13490069641) (lf 107213927071788) (lf 1108004263508508752) (lf 13490069641)) (node (lf 31339638579221) (lf 116554004594718) (lf 31339638579221) (lf 31339638579221)) (node (lf 64327135158341) (lf 891797947766325260) (lf 64327135158341) (lf 64327135158341)) (node (lf 974903) (lf 8707836057283482812428) (lf 974903) (lf 974903))) (node (node (lf 79724123619464) (lf 918844286085726280) (lf 79724123619464) (lf 79724123619464)) (node (lf 1564861) (lf 864786791201767470) (lf 1564861) (lf 1564861)) (node (lf 2056415) (lf 1062939682415673380) (lf 2056415) (lf 2056415)) (node (lf 3547567) (lf 891794095449096212) (lf 3547567) (lf 3547567))) (node (node (lf 794641) (lf 8855211853688846254096) (lf 794641) (lf 794641)) (node (lf 1728707) (lf 864791189248278582) (lf 1728707) (lf 1728707)) (node (lf 1990819) (lf 1130538759688732742) (lf 1990819) (lf 1990819)) (node (lf 3359055) (lf 891802893152731172) (lf 3359055) (lf 3359055)))) (node (node (node (lf 1597579) (lf 1080943082922598416) (lf 891820485338775620) (lf 1597579)) (node (lf 1062952877763625100) (lf 1008901980485435422) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 990904631520952460) (lf 1135039055815114830) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 62129856946281) (lf 8707754990291166740488) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 81000834017446539126980612) (lf 1008901984982138926) (lf 1098997064119681112) (lf 81000834017446539126980612)) (node (lf 6936804533563976614036) (lf 7084360466799689891884) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 134704470204565) (lf 828747553117241358) (lf 134704470204565) (lf 134704470204565)) (node (lf 7852466233) (lf 747675608838094862) (lf 7852466233) (lf 7852466233))) (node (node (lf 3556941829) (lf 1135019269370642508) (lf 3556941829) (lf 3556941829)) (node (lf 1548349) (lf 95663283617838) (lf 1548349) (lf 1548349)) (node (lf 8389369933) (lf 1130522264866586662) (lf 8389369933) (lf 8389369933)) (node (lf 3490077) (lf 7969732112650693017622) (lf 3490077) (lf 3490077))) (node (node (lf 1026919682631049378) (lf 7822230214356251344912) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 8412670170696942895236) (lf 8265096208204882935862) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 1892455) (lf 1130534362850115672) (lf 1892455) (lf 1892455)) (node (lf 3490135) (lf 1098968476817358884) (lf 3490135) (lf 3490135)))) (node (node (node (lf 13221601413) (lf 109955995164702) (lf 1071964470836527172) (lf 13221601413)) (node (lf 8781505959233624260750) (lf 100060793061406) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 53331750412365) (lf 738675560167014408) (lf 53331750412365) (lf 53331750412365)) (node (lf 7986913395) (lf 140746616012808) (lf 7986913395) (lf 7986913395))) (node (node (lf 25840603750411) (lf 100066497511478) (lf 1153052362329145452) (lf 25840603750411)) (node (lf 101717107957927) (lf 8265006130714777223212) (lf 101717107957927) (lf 101717107957927)) (node (lf 103367511432038939215151174) (lf 738675560972320788) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 14020088509751603462204) (lf 78072305549326) (lf 14020088509751603462204) (lf 14020088509751603462204))) (node (node (lf 12282159251) (lf 138546787303491) (lf 12282159251) (lf 12282159251)) (node (lf 16980091053) (lf 7527136372163099492404) (lf 16980091053) (lf 16980091053)) (node (lf 6376054815) (lf 138001057972280) (lf 6376054815) (lf 6376054815)) (node (lf 3211569) (lf 82470352060438) (lf 3211569) (lf 3211569))) (node (node (lf 8486322024707295297670) (lf 864770299064221712) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 40136939708425) (lf 8265060184905422045248) (lf 40136939708425) (lf 40136939708425)) (node (lf 1925227) (lf 1130538762775740532) (lf 1925227) (lf 1925227)) (node (lf 3228003) (lf 7969885243834116915238) (lf 3228003) (lf 3228003)))) (node (node (node (lf 10134610055) (lf 131948912074782) (lf 8781623065464292442182) (lf 10134610055)) (node (lf 532497) (lf 954873077803057182) (lf 532497) (lf 532497)) (node (lf 62127843385361) (lf 1130533257969762312) (lf 62127843385361) (lf 62127843385361)) (node (lf 68727329169461) (lf 828739302619283468) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 1140973581) (lf 105558351306816) (lf 1140973581) (lf 1140973581)) (node (lf 3825655861) (lf 1008900880974135340) (lf 3825655861) (lf 3825655861)) (node (lf 15101272277) (lf 891797948437413910) (lf 15101272277) (lf 15101272277)) (node (lf 141304224555201) (lf 6789140490831622602772) (lf 141304224555201) (lf 141304224555201))) (node (node (lf 972878684649324680) (lf 918813493921300496) (lf 972878684649324680) (lf 972878684649324680)) (node (lf 532537) (lf 8265060178308352278580) (lf 532537) (lf 532537)) (node (lf 876647) (lf 138001863475268) (lf 876647) (lf 876647)) (node (lf 3547567) (lf 9076545771971115532324) (lf 3547567) (lf 3547567))) (node (node (lf 7046733833) (lf 1080943082922950672) (lf 7046733833) (lf 7046733833)) (node (lf 57730333745161) (lf 9298167925027583557696) (lf 57730333745161) (lf 57730333745161)) (node (lf 132507057873069) (lf 6125057697579801018376) (lf 132507057873069) (lf 132507057873069)) (node (lf 3424633) (lf 1153055656166457382) (lf 3424633) (lf 3424633))))) (node (node (node (node (lf 77978150488493595035746308) (lf 107212047630352) (lf 1071957873766760504) (lf 77978150488493595035746308)) (node (lf 7315234853) (lf 94563771711518) (lf 7315234853) (lf 7315234853)) (node (lf 100344827939109294114947140) (lf 1008918473160179788) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 7449927759) (lf 828737105206640648) (lf 7449927759) (lf 7449927759))) (node (node (lf 11476770955) (lf 1008913530458210348) (lf 135247849914448) (lf 11476770955)) (node (lf 64325255864357) (lf 123151745466398) (lf 64325255864357) (lf 64325255864357)) (node (lf 64327403610133) (lf 85221547245580) (lf 64327403610133) (lf 64327403610133)) (node (lf 135805928259766) (lf 7969660050658608447502) (lf 135805928259766) (lf 135805928259766))) (node (node (lf 1543675923) (lf 109964249645128) (lf 1543675923) (lf 1543675923)) (node (lf 2056381) (lf 8855301942174068244526) (lf 2056381) (lf 2056381)) (node (lf 1728667) (lf 1130537657895387172) (lf 1728667) (lf 1728667)) (node (lf 3195149) (lf 972858889278717972) (lf 3195149) (lf 3195149))) (node (node (lf 303139) (lf 7379481334988652527632) (lf 303139) (lf 303139)) (node (lf 46734412128261) (lf 9298023804341949300790) (lf 46734412128261) (lf 46734412128261)) (node (lf 7047258181) (lf 129752774836304) (lf 7047258181) (lf 7047258181)) (node (lf 3178833) (lf 9076689887159191650340) (lf 3178833) (lf 3178833)))) (node (node (node (lf 1089541) (lf 94568939094046) (lf 972885277557784644) (lf 1089541)) (node (lf 7449468943) (lf 864790088797028382) (lf 7449468943) (lf 7449468943)) (node (lf 1062970472097415308) (lf 9298167936022699835476) (lf 1062970472097415308) (lf 1062970472097415308)) (node (lf 7584211049) (lf 74773770665992) (lf 7584211049) (lf 7584211049))) (node (node (lf 95117487743109) (lf 1135014320159031342) (lf 9076870059731589120088) (lf 95117487743109)) (node (lf 9002857884217955877012) (lf 7822230229749414133804) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 9002984002601856041108) (lf 85221681266702) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 1693418338862694456) (lf 828740403741523982) (lf 1693418338862694456) (lf 1693418338862694456))) (node (node (lf 12147925139) (lf 123158389325902) (lf 12147925139) (lf 12147925139)) (node (lf 8389140541) (lf 8265096203806836424750) (lf 8389140541) (lf 8389140541)) (node (lf 15101305037) (lf 1130533259983028262) (lf 15101305037) (lf 15101305037)) (node (lf 3440927) (lf 6789149499130388987926) (lf 3440927) (lf 3440927))) (node (node (lf 1368103) (lf 9297969740255699828752) (lf 1368103) (lf 1368103)) (node (lf 98531217785703672605851654) (lf 8855446061760190873654) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 7986798663) (lf 138004547862632) (lf 7986798663) (lf 7986798663)) (node (lf 3391835) (lf 9076870031144286797860) (lf 3391835) (lf 3391835)))) (node (node (node (lf 7231862348606289805445) (lf 13086867486) (lf 9076870048736472842308) (lf 7231862348606289805445)) (node (lf 7583686701) (lf 1080963973643681822) (lf 7583686701) (lf 7583686701)) (node (lf 62127843434569) (lf 1130504670667014152) (lf 62127843434569) (lf 62127843434569)) (node (lf 16443662515) (lf 6051171644292049518604) (lf 16443662515) (lf 16443662515))) (node (node (lf 81605370651179753903570950) (lf 1008906383028650038) (lf 81605370651179753903570950) (lf 81605370651179753903570950)) (node (lf 135802102669479) (lf 7822320301741961707564) (lf 135802102669479) (lf 135802102669479)) (node (lf 103367511432038389123694614) (lf 1130511268542185492) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 9445872513900345131228) (lf 8781623034677966864398) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 12416376981) (lf 1135030259721961507) (lf 12416376981) (lf 12416376981)) (node (lf 532543) (lf 8265006135112823734324) (lf 532543) (lf 532543)) (node (lf 1835231) (lf 1130533261190987832) (lf 1835231) (lf 1835231)) (node (lf 3424565) (lf 1107967979624923158) (lf 3424565) (lf 3424565))) (node (node (lf 7046750245) (lf 7527172381168909221904) (lf 7046750245) (lf 7046750245)) (node (lf 57730333745223) (lf 105558888267840) (lf 57730333745223) (lf 57730333745223)) (node (lf 15906726091) (lf 6124949611188743929864) (lf 15906726091) (lf 15906726091)) (node (lf 3244397) (lf 1107976775717748774) (lf 3244397) (lf 3244397)))) (node (node (node (lf 13355901063) (lf 138546787147806) (lf 1071965570348154950) (lf 13355901063)) (node (lf 11216124835161132335120) (lf 1135017065582231582) (lf 11216124835161132335120) (lf 11216124835161132335120)) (node (lf 101553901283135817486237712) (lf 1130538755527983112) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 139104664461525) (lf 7969876222341210996748) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 5435957263) (lf 105564055715904) (lf 5435957263) (lf 5435957263)) (node (lf 466999) (lf 9298167914032467279916) (lf 466999) (lf 466999)) (node (lf 778333) (lf 85222218334230) (lf 778333) (lf 778333)) (node (lf 141304157438144) (lf 738671709728833556) (lf 141304157438144) (lf 141304157438144))) (node (node (lf 1269899) (lf 1008885487810887696) (lf 1269899) (lf 1269899)) (node (lf 1153027620231151800) (lf 1008905279020580916) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 1925349) (lf 1130537660042870852) (lf 1925349) (lf 1925349)) (node (lf 3260741) (lf 828752496758816804) (lf 3260741) (lf 3260741))) (node (node (lf 7046897673) (lf 8855391997673941401616) (lf 7046897673) (lf 7046897673)) (node (lf 119310502109321) (lf 109956934778952) (lf 119310502109321) (lf 119310502109321)) (node (lf 139104396091597) (lf 7969732104954111623176) (lf 139104396091597) (lf 139104396091597)) (node (lf 3219847) (lf 7969876246530466807864) (lf 3219847) (lf 3219847))))) (node (node (node (node (lf 1335429) (lf 819744752043212816) (lf 8781713129760258621496) (lf 1335429)) (node (lf 130303739125901) (lf 810743593928343582) (lf 130303739125901) (lf 130303739125901)) (node (lf 130305886871749) (lf 9298239989218691383372) (lf 130305886871749) (lf 130305886871749)) (node (lf 132507192090799) (lf 7969876220142187741192) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 7453250302387237781643) (lf 1135014320024813612) (lf 140753326932048) (lf 7453250302387237781643)) (node (lf 93091568025198314593337380) (lf 1135030259721961502) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 102762089264516544363790356) (lf 1071941932861472780) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 7986913385) (lf 6789140487533087719438) (lf 7986913385) (lf 7986913385))) (node (node (lf 14161191059) (lf 1008916280780783688) (lf 14161191059) (lf 14161191059)) (node (lf 2056383) (lf 7822320302841473335342) (lf 2056383) (lf 2056383)) (node (lf 1810525) (lf 1130504672680280102) (lf 1810525) (lf 1810525)) (node (lf 3260687) (lf 9002983966861419020308) (lf 3260687) (lf 3260687))) (node (node (lf 1400995) (lf 783705505771405328) (lf 1400995) (lf 1400995)) (node (lf 97926681115943859833552900) (lf 8855337975369133785142) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 7852564517) (lf 134150821412944) (lf 7852564517) (lf 7852564517)) (node (lf 3375445) (lf 972867686445547556) (lf 3375445) (lf 3375445)))) (node (node (node (lf 2483200005) (lf 98966985670686) (lf 1098986069003206724) (lf 2483200005)) (node (lf 131403384971431) (lf 954862082686615582) (lf 131403384971431) (lf 131403384971431)) (node (lf 61028331806735) (lf 1135039055815114838) (lf 61028331806735) (lf 61028331806735)) (node (lf 7584194641) (lf 1107960283043332104) (lf 7584194641) (lf 7584194641))) (node (node (lf 918813498284261508) (lf 98966985883700) (lf 1071986461069115496) (lf 918813498284261508)) (node (lf 65424767508503) (lf 7084369473998944649260) (lf 65424767508503) (lf 65424767508503)) (node (lf 48934106587159) (lf 1062934733740933134) (lf 48934106587159) (lf 48934106587159)) (node (lf 2072827) (lf 7305793436785970806798) (lf 2072827) (lf 2072827))) (node (node (lf 14295408773) (lf 138546787237955) (lf 14295408773) (lf 14295408773)) (node (lf 499757) (lf 1135002771931185198) (lf 499757) (lf 499757)) (node (lf 16980353229) (lf 1130537658029604902) (lf 16980353229) (lf 16980353229)) (node (lf 3277089) (lf 828744801788035094) (lf 3277089) (lf 3277089))) (node (node (lf 88859811120685952352403462) (lf 819734302790434832) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 109964519030918) (lf 7822320312737077985344) (lf 109964519030918) (lf 109964519030918)) (node (lf 16040911015) (lf 135250333057128) (lf 16040911015) (lf 16040911015)) (node (lf 3318163) (lf 7231952430489609371686) (lf 3318163) (lf 3318163)))) (node (node (node (lf 4764852231) (lf 10939449374) (lf 108858631127110) (lf 4764852231)) (node (lf 4362461201) (lf 105558351282206) (lf 4362461201) (lf 4362461201)) (node (lf 62127843434513) (lf 1130512367248523272) (lf 62127843434513) (lf 62127843434513)) (node (lf 9224480056519836713138) (lf 675616915288408076) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 96216999387271) (lf 1080963973643788342) (lf 96216999387271) (lf 96216999387271)) (node (lf 7010591510958326464662) (lf 9298059827641410191404) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 5973401685) (lf 85222084116500) (lf 5973401685) (lf 5973401685)) (node (lf 9335178535360133824700) (lf 1107963581578412046) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 14564139159) (lf 1135039058432458864) (lf 14564139159) (lf 14564139159)) (node (lf 4228243487) (lf 900818886755680308) (lf 4228243487) (lf 4228243487)) (node (lf 141302345490649) (lf 140754334187576) (lf 141302345490649) (lf 141302345490649)) (node (lf 3408183) (lf 6789149506826970382372) (lf 3408183) (lf 3408183))) (node (node (lf 3825524745) (lf 918813494055895056) (lf 3825524745) (lf 3825524745)) (node (lf 57729796874309) (lf 954868679890862144) (lf 57729796874309) (lf 57729796874309)) (node (lf 68727060930637) (lf 6124958618387998687240) (lf 68727060930637) (lf 68727060930637)) (node (lf 3285391) (lf 1062940778773151782) (lf 3285391) (lf 3285391)))) (node (node (node (lf 4899086345) (lf 810742501865848876) (lf 9076870049835984470086) (lf 4899086345)) (node (lf 12282405043) (lf 1008918473160097822) (lf 12282405043) (lf 12282405043)) (node (lf 5839167571) (lf 1130484879725854732) (lf 5839167571) (lf 5839167571)) (node (lf 1135041812513980628) (lf 8707754992490189996044) (lf 1135041812513980628) (lf 1135041812513980628))) (node (node (lf 139277) (lf 1008911876090257472) (lf 139277) (lf 139277)) (node (lf 106115288719541) (lf 8855247898978539700270) (lf 106115288719541) (lf 106115288719541)) (node (lf 1558297154291384394) (lf 1130494776941264932) (lf 1558297154291384394) (lf 1558297154291384394)) (node (lf 3219847) (lf 747678908983590932) (lf 3219847) (lf 3219847))) (node (node (lf 10551960982613777367054) (lf 6641602564839673528336) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 140750441906360) (lf 8855392017465150701620) (lf 140750441906360) (lf 140750441906360)) (node (lf 1925351) (lf 972886381565771846) (lf 1925351) (lf 1925351)) (node (lf 3227975) (lf 8781478931584518651940) (lf 3227975) (lf 3227975))) (node (node (lf 3020251147) (lf 1134986279256768528) (lf 3020251147) (lf 3020251147)) (node (lf 118760746303624) (lf 9298113886230101524552) (lf 118760746303624) (lf 118760746303624)) (node (lf 139104127590573) (lf 1153011673687425032) (lf 139104127590573) (lf 139104127590573)) (node (lf 3441021) (lf 7969885253729721565240) (lf 3441021) (lf 3441021))))) (node (node (node (node (lf 1335431) (lf 107212048023568) (lf 1153055657374416952) (lf 1335431)) (node (lf 1062952877763674276) (lf 918829986595848222) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 121509793800333) (lf 123151745466446) (lf 121509793800333) (lf 121509793800333)) (node (lf 131957436268718) (lf 1153029265873731592) (lf 131957436268718) (lf 131957436268718))) (node (node (lf 3020038157) (lf 918841538044854318) (lf 1108019656671526992) (lf 3020038157)) (node (lf 134702859493557) (lf 7527055302971760164908) (lf 134702859493557) (lf 134702859493557)) (node (lf 119311307530437) (lf 140754333827084) (lf 119311307530437) (lf 119311307530437)) (node (lf 7986815033) (lf 738668411193950222) (lf 7986815033) (lf 7986815033))) (node (node (lf 7748434236364146507923) (lf 112163272900684) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1400987) (lf 9298059828740921819182) (lf 1400987) (lf 1400987)) (node (lf 794717) (lf 1130512369261789222) (lf 794717) (lf 794717)) (node (lf 3375389) (lf 6125057705276382412822) (lf 3375389) (lf 3375389))) (node (node (lf 88255274414894044026257412) (lf 7084360451406527102992) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 117111747289221) (lf 100061330128950) (lf 117111747289221) (lf 117111747289221)) (node (lf 16443547845) (lf 118757658525784) (lf 16443547845) (lf 16443547845)) (node (lf 3539285) (lf 9076770951952484466724) (lf 3539285) (lf 3539285)))) (node (node (node (lf 11074084997) (lf 107214597963806) (lf 8707836088069808390212) (lf 11074084997)) (node (lf 1071961176664260774) (lf 1135006070465789982) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 100948774286038799349235726) (lf 698136016694919176) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 16175186156) (lf 1153040260990173192) (lf 16175186156) (lf 16175186156))) (node (node (lf 1171471) (lf 1080962877555081268) (lf 140753461166184) (lf 1171471)) (node (lf 93696104730989123407855654) (lf 7379562415175108132908) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 65426781003847) (lf 1098963530759962638) (lf 65426781003847) (lf 65426781003847)) (node (lf 1711436585663037532) (lf 891790796914212878) (lf 1711436585663037532) (lf 1711436585663037532))) (node (node (lf 47832447049751) (lf 1080980466318344259) (lf 47832447049751) (lf 47832447049751)) (node (lf 12953559213) (lf 7527091336166825705524) (lf 12953559213) (lf 12953559213)) (node (lf 794719) (lf 1130511270958104632) (lf 794719) (lf 794719)) (node (lf 3375405) (lf 891795194960723990) (lf 3375405) (lf 3375405))) (node (node (lf 819750800901554310) (lf 7379562399781945344016) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 1646665) (lf 9298059838636526469184) (lf 1646665) (lf 1646665)) (node (lf 1108016365720617126) (lf 1130534364192292972) (lf 1108016365720617126) (lf 1108016365720617126)) (node (lf 3490145) (lf 9002839861568947552294) (lf 3490145) (lf 3490145)))) (node (node (node (lf 9597689991) (lf 123151745310750) (lf 1107994367903793222) (lf 9597689991)) (node (lf 925741) (lf 1080969471201902622) (lf 925741) (lf 925741)) (node (lf 62128917192781) (lf 1130522262853320712) (lf 62128917192781) (lf 62128917192781)) (node (lf 8389566549) (lf 738667311682322444) (lf 8389566549) (lf 8389566549))) (node (node (lf 95667176464522) (lf 900827140743299136) (lf 95667176464522) (lf 95667176464522)) (node (lf 9076653869361651826838) (lf 1080958476085739564) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 5973385289) (lf 1071941933398343700) (lf 5973385289) (lf 5973385289)) (node (lf 210014103650366) (lf 1153056754067488782) (lf 210014103650366) (lf 210014103650366))) (node (node (lf 14564139145) (lf 783705503086919696) (lf 14564139145) (lf 14564139145)) (node (lf 12953575599) (lf 9298059832039456702516) (lf 12953575599) (lf 12953575599)) (node (lf 140752589668572) (lf 138001863278660) (lf 140752589668572) (lf 140752589668572)) (node (lf 3359035) (lf 7969741127546529169444) (lf 3359035) (lf 3359035))) (node (node (lf 303113) (lf 9298077826646756917264) (lf 303113) (lf 303113)) (node (lf 57729259970569) (lf 1008911876090413120) (lf 57729259970569) (lf 57729259970569)) (node (lf 68726792233005) (lf 9002650693891923230728) (lf 68726792233005) (lf 68726792233005)) (node (lf 3506547) (lf 140748629278758) (lf 3506547) (lf 3506547)))) (node (node (node (lf 13490004103) (lf 900814488306475052) (lf 118754235842640) (lf 13490004103)) (node (lf 16308953267) (lf 5772001310) (lf 16308953267) (lf 16308953267)) (node (lf 14295916691) (lf 1130494775330652172) (lf 14295916691) (lf 14295916691)) (node (lf 1135041811574325428) (lf 1098955282677628940) (lf 1135041811574325428) (lf 1135041811574325428))) (node (node (lf 5435957257) (lf 1080971125838446656) (lf 5435957257) (lf 5435957257)) (node (lf 105565532897460) (lf 819750795464851502) (lf 105565532897460) (lf 105565532897460)) (node (lf 2056413) (lf 1130512369127571492) (lf 2056413) (lf 2056413)) (node (lf 3326211) (lf 7305793440084505690132) (lf 3326211) (lf 3326211))) (node (node (lf 4362330129) (lf 7527046280379342618640) (lf 4362330129) (lf 4362330129)) (node (lf 680003) (lf 8855446060660679245876) (lf 680003) (lf 680003)) (node (lf 1990891) (lf 1062958374113345606) (lf 1990891) (lf 1990891)) (node (lf 3391821) (lf 7305793448880598712356) (lf 3391821) (lf 3391821))) (node (node (lf 15772000427) (lf 783720896249823262) (lf 15772000427) (lf 15772000427)) (node (lf 99740291179273090748661770) (lf 8855446071655795523656) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 8855504637150434525356) (lf 7969741112153366380552) (lf 8855504637150434525356) (lf 8855504637150434525356)) (node (lf 3359103) (lf 1071957873766563896) (lf 3359103) (lf 3359103)))))) (node (node (node (node (node (lf 90117) (lf 3506559) (lf 9002983986652628320312) (lf 90117)) (node (lf 7315234859) (lf 918828887084204062) (lf 7315234859) (lf 7315234859)) (node (lf 44535388872717) (lf 1135019264605536332) (lf 44535388872717) (lf 44535388872717)) (node (lf 7584211023) (lf 7231952413996934955016) (lf 7584211023) (lf 7584211023))) (node (node (lf 900799099506311300) (lf 94568939438124) (lf 129749620686928) (lf 900799099506311300)) (node (lf 29140480991253) (lf 1008922871206674462) (lf 29140480991253) (lf 29140480991253)) (node (lf 46734814781461) (lf 85221547048972) (lf 46734814781461) (lf 46734814781461)) (node (lf 7986667575) (lf 9076770938758344933388) (lf 7986667575) (lf 7986667575))) (node (node (lf 9731948684) (lf 918844280247222339) (lf 9731948684) (lf 9731948684)) (node (lf 1548467) (lf 7822284274044454305838) (lf 1548467) (lf 1548467)) (node (lf 1826971) (lf 1130533259848810532) (lf 1826971) (lf 1826971)) (node (lf 3178761) (lf 7969885233938512265236) (lf 3178761) (lf 3178761))) (node (node (lf 794689) (lf 9297933711458680799248) (lf 794689) (lf 794689)) (node (lf 1613893) (lf 864791189785149494) (lf 1613893) (lf 1613893)) (node (lf 8929278100447367282850) (lf 138003205521488) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3408207) (lf 8707755005684329529380) (lf 3408207) (lf 3408207)))) (node (node (node (lf 1335443) (lf 1080953530431176720) (lf 8707755023276515573828) (lf 1335443)) (node (lf 1433647) (lf 1080959575597105182) (lf 1433647) (lf 1433647)) (node (lf 1062962225558880396) (lf 1008922871206690900) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 62129856946257) (lf 9076689871766028861448) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 95117487743115) (lf 1008913530592428078) (lf 1108004263508639832) (lf 95117487743115)) (node (lf 9002857885867424759972) (lf 7379508371979579588652) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 9003002018649834406084) (lf 1130504671069667342) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 7047159865) (lf 1153012773601722382) (lf 7047159865) (lf 7047159865))) (node (node (lf 5704425477) (lf 116561319460942) (lf 5704425477) (lf 5704425477)) (node (lf 4362575925) (lf 1008901980485697582) (lf 4362575925) (lf 4362575925)) (node (lf 761933) (lf 91269867831334) (lf 761933) (lf 761933)) (node (lf 3522845) (lf 738672809240461334) (lf 3522845) (lf 3522845))) (node (node (lf 1026915284114751620) (lf 810727103535677456) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 8412670172895966150788) (lf 8855392018564662329398) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 7047274567) (lf 1130537661385048152) (lf 7047274567) (lf 7047274567)) (node (lf 3539287) (lf 1107975676206317604) (lf 3539287) (lf 3539287)))) (node (node (node (lf 11074183301) (lf 112155286855710) (lf 1098986069003403332) (lf 11074183301)) (node (lf 385069) (lf 954863182198259742) (lf 385069) (lf 385069)) (node (lf 62127843434573) (lf 1130493675550572552) (lf 62127843434573) (lf 62127843434573)) (node (lf 13651122103080490516530) (lf 9003074032256896827400) (lf 13651122103080490516530) (lf 13651122103080490516530))) (node (node (lf 25840603750407) (lf 954863187500105782) (lf 9076897092324469669996) (lf 25840603750407)) (node (lf 101717107957911) (lf 8855301941074556616748) (lf 101717107957911) (lf 101717107957911)) (node (lf 103367511432038939215151126) (lf 747682760227078164) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 141304224719085) (lf 1071934784022380558) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 12282159239) (lf 1080987063388209187) (lf 12282159239) (lf 12282159239)) (node (lf 1135012671898681516) (lf 864790089736650804) (lf 1135012671898681516) (lf 1135012671898681516)) (node (lf 778319) (lf 1130522266074546232) (lf 778319) (lf 778319)) (node (lf 3326257) (lf 1107967979624726550) (lf 3326257) (lf 3326257))) (node (node (lf 319525) (lf 8265006115321614434320) (lf 319525) (lf 319525)) (node (lf 48933703852103) (lf 8855355995265201438784) (lf 48933703852103) (lf 48933703852103)) (node (lf 7449976939) (lf 140754334679156) (lf 7449976939) (lf 7449976939)) (node (lf 3309923) (lf 891803992664358950) (lf 3309923) (lf 3309923)))) (node (node (node (lf 11208351879) (lf 131954482479134) (lf 9002983994349209714758) (lf 11208351879)) (node (lf 925761) (lf 109956934729758) (lf 925761) (lf 925761)) (node (lf 62128917192721) (lf 1071941932593037320) (lf 62128917192721) (lf 62128917192721)) (node (lf 139104664576213) (lf 8781478918390379118604) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 44531361898509) (lf 107215269249088) (lf 44531361898509) (lf 44531361898509)) (node (lf 3825655861) (lf 1080958476085805100) (lf 3825655861) (lf 3825655861)) (node (lf 14564368585) (lf 1130512368188047382) (lf 14564368585) (lf 14564368585)) (node (lf 141303419248833) (lf 7231862348601457147924) (lf 141303419248833) (lf 141303419248833))) (node (node (lf 118759605059720) (lf 79170071937040) (lf 118759605059720) (lf 118759605059720)) (node (lf 141300197744825) (lf 8855355988668131672116) (lf 141300197744825) (lf 141300197744825)) (node (lf 843811) (lf 1062957274601717828) (lf 843811) (lf 843811)) (node (lf 3178821) (lf 1153012775078117412) (lf 3178821) (lf 3178821))) (node (node (lf 466953) (lf 1134986279256702992) (lf 466953) (lf 466953)) (node (lf 119310502125765) (lf 918844280381472840) (lf 119310502125765) (lf 119310502125765)) (node (lf 139104127639725) (lf 6789140484234552836104) (lf 139104127639725) (lf 139104127639725)) (node (lf 3449251) (lf 1153056755678101542) (lf 3449251) (lf 3449251))))) (node (node (node (node (lf 1106053) (lf 774708755769425936) (lf 1098979471933636664) (lf 1106053)) (node (lf 7315234829) (lf 1008900880973791262) (lf 7315234829) (lf 7315234829)) (node (lf 100344237589254090412032012) (lf 1080976068271849548) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 7449927727) (lf 1153022668803866632) (lf 7449927727) (lf 7449927727))) (node (node (lf 13624254603) (lf 1080958479508570156) (lf 17180721232) (lf 13624254603)) (node (lf 64325255864341) (lf 131948912230430) (lf 64325255864341) (lf 64325255864341)) (node (lf 64327672045589) (lf 137998105378828) (lf 64327672045589) (lf 64327672045589)) (node (lf 16577872054) (lf 6051207674188580175886) (lf 16577872054) (lf 16577872054))) (node (node (lf 5570224147) (lf 109956934729795) (lf 5570224147) (lf 5570224147)) (node (lf 1564851) (lf 9298023799943902789678) (lf 1564851) (lf 1564851)) (node (lf 2056395) (lf 1130538757407031332) (lf 2056395) (lf 2056395)) (node (lf 3162383) (lf 81370840432660) (lf 3162383) (lf 3162383))) (node (node (lf 319523) (lf 7527055287578597376016) (lf 319523) (lf 319523)) (node (lf 97926090784102505085681668) (lf 900819986267308086) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 7852630117) (lf 138004547862608) (lf 7852630117) (lf 7852630117)) (node (lf 3211601) (lf 972867685371740196) (lf 3211601) (lf 3211601)))) (node (node (node (lf 872488965) (lf 95668450738206) (lf 107759119499332) (lf 872488965)) (node (lf 61026049810471) (lf 900818886352863262) (lf 61026049810471) (lf 61026049810471)) (node (lf 44535523139655) (lf 9298239993616737894484) (lf 44535523139655) (lf 44535523139655)) (node (lf 7584211025) (lf 1062924286098538504) (lf 7584211025) (lf 7584211025))) (node (node (lf 112709673787525) (lf 819754099167117364) (lf 1153052360986968152) (lf 112709673787525)) (node (lf 9002857885867424645268) (lf 8264952087519248678956) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 9003002017000365523092) (lf 137998239399950) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 13872483031964266987576) (lf 8781478919489890746382) (lf 13872483031964266987576) (lf 13872483031964266987576))) (node (node (lf 14295408787) (lf 131948912164899) (lf 14295408787) (lf 14295408787)) (node (lf 4094074925) (lf 8855392014166615818286) (lf 4094074925) (lf 4094074925)) (node (lf 16980386013) (lf 1071947981182058534) (lf 16980386013) (lf 16980386013)) (node (lf 3490079) (lf 7969741119849947774998) (lf 3490079) (lf 3490079))) (node (node (lf 3691372583) (lf 7084369458605781860368) (lf 3691372583) (lf 3691372583)) (node (lf 98531217821732469624815622) (lf 9298167919530025418806) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 6912794663) (lf 130852286480488) (lf 6912794663) (lf 6912794663)) (node (lf 3440987) (lf 9076897052742051069988) (lf 3440987) (lf 3440987)))) (node (node (node (lf 4764803079) (lf 116559171977246) (lf 1153055658179723332) (lf 4764803079)) (node (lf 532527) (lf 1135007169977434142) (lf 532527) (lf 532527)) (node (lf 44535523123217) (lf 882790748243132424) (lf 44535523123217) (lf 44535523123217)) (node (lf 16577880275) (lf 639588118269378572) (lf 16577880275) (lf 16577880275))) (node (node (lf 81605370723237347941498886) (lf 1008906378532118582) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (node (lf 135801968418983) (lf 900814489246040108) (lf 135801968418983) (lf 135801968418983)) (node (lf 1777753) (lf 891797948303196180) (lf 1777753) (lf 1777753)) (node (lf 9445872513900345131196) (lf 9002983963562884136974) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 14563860629) (lf 1135030262339436640) (lf 14563860629) (lf 14563860629)) (node (lf 4228309039) (lf 8855301945472603127860) (lf 4228309039) (lf 4228309039)) (node (lf 1843297) (lf 1130534360702631992) (lf 1843297) (lf 1843297)) (node (lf 3506485) (lf 1153052356557783062) (lf 3506485) (lf 3506485))) (node (node (lf 466983) (lf 900799095546380304) (lf 466983) (lf 466983)) (node (lf 48933166964745) (lf 1008911876090347584) (lf 48933166964745) (lf 48933166964745)) (node (lf 16040943819) (lf 630578719991365640) (lf 16040943819) (lf 16040943819)) (node (lf 3309933) (lf 972868785957175334) (lf 3309933) (lf 3309933)))) (node (node (node (lf 13356032135) (lf 138551552344094) (lf 1098987168515031110) (lf 13356032135)) (node (lf 3691421747) (lf 112155421147166) (lf 3691421747) (lf 3691421747)) (node (lf 101553901350691461298454544) (lf 140747891343368) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 139104664461493) (lf 882782499758440460) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 5435957263) (lf 105558888177728) (lf 5435957263) (lf 5435957263)) (node (lf 4362543157) (lf 9298239971626505338924) (lf 4362543157) (lf 4362543157)) (node (lf 761939) (lf 137998776467478) (lf 761939) (lf 761939)) (node (lf 141303352131776) (lf 8781388850795878055956) (lf 141303352131776) (lf 141303352131776))) (node (node (lf 172045) (lf 1080943082922557456) (lf 172045) (lf 172045)) (node (lf 1153027620231151800) (lf 1080962874132250676) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 1990885) (lf 1130538759554515012) (lf 1990885) (lf 1990885)) (node (lf 3293509) (lf 7969822192339821985828) (lf 3293509) (lf 3293509))) (node (node (lf 10920940896786177097736) (lf 9298113855443775946768) (lf 10920940896786177097736) (lf 10920940896786177097736)) (node (lf 118760746303684) (lf 1080973869248528456) (lf 118760746303684) (lf 118760746303684)) (node (lf 139104396091565) (lf 738665112659066888) (lf 139104396091565) (lf 139104396091565)) (node (lf 3375485) (lf 882806689014251576) (lf 3375485) (lf 3375485))))) (node (node (node (node (lf 1597573) (lf 864780748316999696) (lf 9076861034940148318264) (lf 1597573)) (node (lf 130304812884133) (lf 819750793317302302) (lf 130304812884133) (lf 130304812884133)) (node (lf 112713566560397) (lf 1008922871206674510) (lf 112713566560397) (lf 112713566560397)) (node (lf 132507192058031) (lf 882780300735184904) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 1155085) (lf 810743601377476654) (lf 1099009158747635792) (lf 1155085)) (node (lf 93091568025198314593337364) (lf 1135039055815114782) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 102762974726248130400632852) (lf 1130534357749841932) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 7986913369) (lf 7231862345302922264590) (lf 7986913369) (lf 7986913369))) (node (node (lf 12013723795) (lf 1080973874818842696) (lf 12013723795) (lf 12013723795)) (node (lf 1466539) (lf 900815588757667886) (lf 1466539) (lf 1466539)) (node (lf 6510321749) (lf 882796796832153638) (lf 6510321749) (lf 6510321749)) (node (lf 3277077) (lf 9076770943156391444500) (lf 3277077) (lf 3277077))) (node (node (lf 1466531) (lf 8264925050528321617936) (lf 1466531) (lf 1466531)) (node (lf 117111747322053) (lf 9298059833138968330294) (lf 117111747322053) (lf 117111747322053)) (node (lf 16443613413) (lf 138005084799056) (lf 16443613413) (lf 16443613413)) (node (lf 3391829) (lf 8707836070477622345764) (lf 3391829) (lf 3391829)))) (node (node (node (lf 4630683653) (lf 98960543219742) (lf 1107993268392165444) (lf 4630683653)) (node (lf 131404458746023) (lf 98961818288158) (lf 131404458746023) (lf 131404458746023)) (node (lf 61028197556295) (lf 9298240000213807661152) (lf 61028197556295) (lf 61028197556295)) (node (lf 7584161873) (lf 140746615816200) (lf 7584161873) (lf 7584161873))) (node (node (lf 918828891648401546) (lf 98966985949236) (lf 1108015258624950376) (lf 918828891648401546)) (node (lf 30239992635415) (lf 7379517379178834346028) (lf 30239992635415) (lf 30239992635415)) (node (lf 65426915254343) (lf 1130533258372415502) (lf 65426915254343) (lf 65426915254343)) (node (lf 2056435) (lf 882783597659455502) (lf 2056435) (lf 2056435))) (node (node (lf 14295670933) (lf 138551552344142) (lf 14295670933) (lf 14295670933)) (node (lf 8389107757) (lf 8855446057362144362542) (lf 8389107757) (lf 8389107757)) (node (lf 1826911) (lf 1130538757541249062) (lf 1826911) (lf 1826911)) (node (lf 3195173) (lf 7305793441184017317910) (lf 3195173) (lf 3195173))) (node (node (lf 100617059360903) (lf 8264961079325340647440) (lf 100617059360903) (lf 100617059360903)) (node (lf 1035937878814244998) (lf 900825484362317888) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 16577781959) (lf 138005219033192) (lf 16577781959) (lf 16577781959)) (node (lf 3375457) (lf 7305739406784581795878) (lf 3375457) (lf 3375457)))) (node (node (node (lf 2617434119) (lf 5771911198) (lf 1062958370958999622) (lf 2617434119)) (node (lf 7583834159) (lf 954868679756480542) (lf 7583834159) (lf 7583834159)) (node (lf 53331750395977) (lf 85221278613512) (lf 53331750395977) (lf 53331750395977)) (node (lf 2007157) (lf 7231862344203410636812) (lf 2007157) (lf 2007157))) (node (node (lf 783705509597364358) (lf 1135007172595253302) (lf 783705509597364358) (lf 783705509597364358)) (node (lf 9076653869361651925158) (lf 918828887218683948) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 6510288983) (lf 137998642249748) (lf 6510288983) (lf 6510288983)) (node (lf 210014640652382) (lf 9003083042754686468110) (lf 210014640652382) (lf 210014640652382))) (node (node (lf 12416360585) (lf 1135039055815114819) (lf 12416360585) (lf 12416360585)) (node (lf 516143) (lf 7822320306140008218676) (lf 516143) (lf 516143)) (node (lf 141302345474265) (lf 891820488761327684) (lf 141302345474265) (lf 141302345474265)) (node (lf 3424567) (lf 7231871364596804927524) (lf 3424567) (lf 3424567))) (node (node (lf 7046897703) (lf 7822338300747308433424) (lf 7046897703) (lf 7046897703)) (node (lf 44535120437257) (lf 8265096213702441074752) (lf 44535120437257) (lf 44535120437257)) (node (lf 68727060930605) (lf 7305550239107557474312) (lf 68727060930605) (lf 68727060930605)) (node (lf 3408241) (lf 1071947978162110502) (lf 3408241) (lf 3408241)))) (node (node (node (lf 9740205138888510980100) (lf 819749701120606252) (lf 9076897071433748742214) (lf 9740205138888510980100)) (node (lf 12148170899) (lf 1080976068271767582) (lf 12148170899) (lf 12148170899)) (node (lf 7718215763) (lf 738675560435449868) (lf 7718215763) (lf 7718215763)) (node (lf 1135041812513980596) (lf 972854491232206860) (lf 1135041812513980596) (lf 1135041812513980596))) (node (node (lf 5435957261) (lf 1008913531800387648) (lf 5435957261) (lf 5435957261)) (node (lf 12416639157) (lf 7084369475098456277038) (lf 12416639157) (lf 12416639157)) (node (lf 1827037) (lf 882795697320525860) (lf 1827037) (lf 1827037)) (node (lf 3227907) (lf 9002758786880050085908) (lf 3227907) (lf 3227907))) (node (node (lf 253969) (lf 6715389541134645952528) (lf 253969) (lf 253969)) (node (lf 565315) (lf 9298113875234985246772) (lf 565315) (lf 565315)) (node (lf 1990887) (lf 1130522267014070342) (lf 1990887) (lf 1990887)) (node (lf 3260743) (lf 9002839860469435924516) (lf 3260743) (lf 3260743))) (node (node (lf 7181017131) (lf 8855446040869469945872) (lf 7181017131) (lf 7181017131)) (node (lf 118760746287240) (lf 1008916274136924232) (lf 118760746287240) (lf 118760746287240)) (node (lf 139104127393965) (lf 6789149491433807593480) (lf 139104127393965) (lf 139104127393965)) (node (lf 3473789) (lf 891813888269008952) (lf 3473789) (lf 3473789))))) (node (node (node (node (lf 1597575) (lf 1008895936393117712) (lf 1153056756886061112) (lf 1597575)) (node (lf 1062944631225090188) (lf 95662746484766) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 130305886822541) (lf 131948912230478) (lf 130305886822541) (lf 130305886822541)) (node (lf 131957436235950) (lf 891787498379329544) (lf 131957436235950) (lf 131957436235950))) (node (node (lf 5167521805) (lf 107214061289518) (lf 140753863868496) (lf 5167521805)) (node (lf 101716973625493) (lf 783720898934194220) (lf 101716973625493) (lf 101716973625493)) (node (lf 134704470319301) (lf 738675560569667598) (lf 134704470319301) (lf 134704470319301)) (node (lf 7986683961) (lf 8781388847497343172622) (lf 7986683961) (lf 7986683961))) (node (node (lf 1220629) (lf 112155958018115) (lf 1220629) (lf 1220629)) (node (lf 2056363) (lf 8265060175009817395246) (lf 2056363) (lf 2056363)) (node (lf 6241820749) (lf 91269867634726) (lf 6241820749) (lf 6241820749)) (node (lf 3391773) (lf 6789140491931134230550) (lf 3391773) (lf 3391773))) (node (node (lf 99517413499013) (lf 7379508356586416799760) (lf 99517413499013) (lf 99517413499013)) (node (lf 8412670172896167502018) (lf 1008906378532208694) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 16443547813) (lf 138003205652568) (lf 16443547813) (lf 16443547813)) (node (lf 3359063) (lf 1153040262869221412) (lf 3359063) (lf 3359063)))) (node (node (node (lf 13221568645) (lf 105564055535646) (lf 9002983993249698086980) (lf 13221568645)) (node (lf 1071952929991475342) (lf 864791188308672542) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 100949364644900102929465358) (lf 1130481580922486792) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 140753663541484) (lf 1062924286098735112) (lf 140753663541484) (lf 140753663541484))) (node (node (lf 25840603766799) (lf 1080962874132160564) (lf 1108019656671527016) (lf 25840603766799)) (node (lf 93696104730989123407855638) (lf 864785691690139692) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 47834326425623) (lf 1130537656418992142) (lf 47834326425623) (lf 47834326425623)) (node (lf 1711436585663037500) (lf 7969885230639977381902) (lf 1711436585663037500) (lf 1711436585663037500))) (node (node (lf 10256632915856606773254) (lf 123151745466435) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 16980123837) (lf 8264961099116549947444) (lf 16980123837) (lf 16980123837)) (node (lf 6510338079) (lf 891813891691561016) (lf 6510338079) (lf 6510338079)) (node (lf 3457325) (lf 7969885235038023893014) (lf 3457325) (lf 3457325))) (node (node (lf 1035927981531652258) (lf 7527136352371890192400) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 44535120453701) (lf 918839882334961728) (lf 44535120453701) (lf 44535120453701)) (node (lf 7584161865) (lf 1130537662727225452) (lf 7584161865) (lf 7584161865)) (node (lf 3514795) (lf 9076626837863919976486) (lf 3514795) (lf 3514795)))) (node (node (node (lf 10134560903) (lf 123158389325854) (lf 140750776565830) (lf 10134560903)) (node (lf 4362444817) (lf 1135012667535654942) (lf 4362444817) (lf 4362444817)) (node (lf 53331750395921) (lf 85221278810120) (lf 53331750395921) (lf 53331750395921)) (node (lf 8389566517) (lf 9002749775282748817420) (lf 8389566517) (lf 8389566517))) (node (node (lf 95667176464518) (lf 918839888039215168) (lf 95667176464518) (lf 95667176464518)) (node (lf 9076653868811560468630) (lf 1135001672419491884) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 6510288969) (lf 1130534358286712852) (lf 6510288969) (lf 6510288969)) (node (lf 1720439936224313406) (lf 6051207677487115059220) (lf 1720439936224313406) (lf 1720439936224313406))) (node (node (lf 101165137297544) (lf 810727101253795856) (lf 101165137297544) (lf 101165137297544)) (node (lf 12819292335) (lf 918833285265195060) (lf 12819292335) (lf 12819292335)) (node (lf 140752589668568) (lf 972885282054144068) (lf 140752589668568) (lf 140752589668568)) (node (lf 3391803) (lf 747687705076613156) (lf 3391803) (lf 3391803))) (node (node (lf 860197) (lf 954842291477528592) (lf 860197) (lf 860197)) (node (lf 57730333810761) (lf 1080969471202082880) (lf 57730333810761) (lf 57730333810761)) (node (lf 110016824881924623630630956) (lf 9076437670186895654920) (lf 110016824881924623630630956) (lf 110016824881924623630630956)) (node (lf 3252619) (lf 9076870032243798425638) (lf 3252619) (lf 3252619)))) (node (node (node (lf 9731907717) (lf 918828892922937388) (lf 1062968266563715152) (lf 9731907717)) (node (lf 16308920467) (lf 123151745400862) (lf 16308920467) (lf 16308920467)) (node (lf 16309182611) (lf 1130504670935449612) (lf 16309182611) (lf 16309182611)) (node (lf 2023543) (lf 1107962482066587660) (lf 2023543) (lf 2023543))) (node (node (lf 663569) (lf 1135012670153392192) (lf 663569) (lf 663569)) (node (lf 516147) (lf 8264961095818015064110) (lf 516147) (lf 516147)) (node (lf 1810587) (lf 1130522264732368932) (lf 1810587) (lf 1810587)) (node (lf 3449251) (lf 882786896194338836) (lf 3449251) (lf 3449251))) (node (node (lf 6509813777) (lf 774698305979777040) (lf 6509813777) (lf 6509813777)) (node (lf 1614019) (lf 9298167918430513791028) (lf 1614019) (lf 1614019)) (node (lf 1925315) (lf 1130533262130511942) (lf 1925315) (lf 1925315)) (node (lf 3440973) (lf 7969876235535350530084) (lf 3440973) (lf 3440973))) (node (node (lf 11745452171) (lf 810742494416699422) (lf 11745452171) (lf 11745452171)) (node (lf 13758980235) (lf 9298167929425630068808) (lf 13758980235) (lf 13758980235)) (node (lf 9298240007368015970476) (lf 747672311913824264) (lf 9298240007368015970476) (lf 9298240007368015970476)) (node (lf 3383707) (lf 1098979471933440056) (lf 3383707) (lf 3383707)))))) (node (node (node (node (node (lf 90119) (lf 3539327) (lf 9076770962947600744504) (lf 90119)) (node (lf 59926403964941) (lf 94563234840606) (lf 59926403964941) (lf 59926403964941)) (node (lf 59928820162573) (lf 8265096220299510841420) (lf 59928820162573) (lf 59928820162573)) (node (lf 7584210991) (lf 7305739390291907379208) (lf 7584210991) (lf 7584210991))) (node (node (lf 1006739467) (lf 94563771899948) (lf 130849266532432) (lf 1006739467)) (node (lf 64324987412501) (lf 1080980466318344222) (lf 64324987412501) (lf 64324987412501)) (node (lf 64327403610181) (lf 137998105182220) (lf 64327403610181) (lf 64327403610181)) (node (lf 7986667575) (lf 1153052355886694412) (lf 7986667575) (lf 7986667575))) (node (node (lf 9731948680) (lf 918844288233209928) (lf 9731948680) (lf 9731948680)) (node (lf 1548459) (lf 864786791738638382) (lf 1548459) (lf 1548459)) (node (lf 1728715) (lf 1071946881670430756) (lf 1728715) (lf 1728715)) (node (lf 3211529) (lf 891794097059708948) (lf 3211529) (lf 3211529))) (node (node (lf 6510092305) (lf 6715398548333900709904) (lf 6510092305) (lf 6510092305)) (node (lf 46734412161093) (lf 8265006136212335362102) (lf 46734412161093) (lf 46734412161093)) (node (lf 1876069) (lf 10402725968) (lf 1876069) (lf 1876069)) (node (lf 3457359) (lf 8781541981979301953572) (lf 3457359) (lf 3457359)))) (node (node (node (lf 1597587) (lf 1134996725959720976) (lf 9002902928456405270596) (lf 1597587)) (node (lf 3154436111) (lf 1135002771930857502) (lf 3154436111) (lf 3154436111)) (node (lf 1062970472097464460) (lf 1080980466318360660) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 7584211053) (lf 1153030365385375752) (lf 7584211053) (lf 7584211053))) (node (node (lf 112709673787531) (lf 1080959579020197934) (lf 140751984722008) (lf 112709673787531)) (node (lf 9002857885867424759956) (lf 7527082324569524437036) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 8117540287063797563540) (lf 882790748645785614) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 1693418338862825560) (lf 828740402130911246) (lf 1693418338862825560) (lf 1693418338862825560))) (node (node (lf 5704687637) (lf 10939449422) (lf 5704687637) (lf 5704687637)) (node (lf 4362575917) (lf 1080959575597367342) (lf 4362575917) (lf 4362575917)) (node (lf 1024093) (lf 137999850209318) (lf 1024093) (lf 1024093)) (node (lf 3359007) (lf 9002749780780306956310) (lf 3359007) (lf 3359007))) (node (node (lf 1026919682161262724) (lf 8264952072126085890064) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 1630279) (lf 1008906378532274230) (lf 1630279) (lf 1630279)) (node (lf 7047274535) (lf 1130538760896692312) (lf 7047274535) (lf 7047274535)) (node (lf 3277145) (lf 140748495061028) (lf 3277145) (lf 3277145)))) (node (node (node (lf 13221666949) (lf 112163272884254) (lf 1107993268392362052) (lf 13221666949)) (node (lf 4362461229) (lf 100061329932318) (lf 4362461229) (lf 4362461229)) (node (lf 44535523155985) (lf 747682759421771784) (lf 44535523155985) (lf 44535523155985)) (node (lf 16577896691) (lf 9076861008551869251592) (lf 16577896691) (lf 16577896691))) (node (node (lf 43433863667727) (lf 100066497577014) (lf 1153056760509939822) (lf 43433863667727)) (node (lf 105015777091751) (lf 7527172396562072010796) (lf 105015777091751) (lf 105015777091751)) (node (lf 103367511405016791359471638) (lf 1130494775867523092) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 141304224719037) (lf 1107963581578215438) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 100065692762246) (lf 1080987066810892384) (lf 100065692762246) (lf 100065692762246)) (node (lf 1564735) (lf 7822284277342989189172) (lf 1564735) (lf 1564735)) (node (lf 6375989279) (lf 101165472481336) (lf 6375989279) (lf 6375989279)) (node (lf 3375413) (lf 972859989864153110) (lf 3375413) (lf 3375413))) (node (node (lf 3825524773) (lf 8855301925681393827856) (lf 3825524773) (lf 3825524773)) (node (lf 57729796874311) (lf 9298077853035035983936) (lf 57729796874311) (lf 57729796874311)) (node (lf 7315742763) (lf 140753998405750) (lf 7315742763) (lf 7315742763)) (node (lf 3342691) (lf 91266445082662) (lf 3342691) (lf 3342691)))) (node (node (node (lf 13355835527) (lf 138546786885662) (lf 9076770970644182138950) (lf 13355835527)) (node (lf 925713) (lf 1008916274136809502) (lf 925713) (lf 925713)) (node (lf 101553901350691461298487368) (lf 1130534357481406472) (lf 101553901350691461298487368) (lf 101553901350691461298487368)) (node (lf 139104664576181) (lf 7305793435686459179020) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 1140973577) (lf 954868685058244672) (lf 1140973577) (lf 1140973577)) (node (lf 4362543159) (lf 1135001672419557420) (lf 4362543159) (lf 4362543159)) (node (lf 15101272265) (lf 85222218137622) (lf 15101272265) (lf 15101272265)) (node (lf 141304157569248) (lf 7305649324896429572116) (lf 141304157569248) (lf 141304157569248))) (node (node (lf 118759605043336) (lf 954842291477135376) (lf 118759605043336) (lf 118759605043336)) (node (lf 141300197728441) (lf 9298077846437966217268) (lf 141300197728441) (lf 141300197728441)) (node (lf 106994141370981130044981282) (lf 1071964473856475204) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3195205) (lf 7231952429390097743908) (lf 3195205) (lf 3195205))) (node (node (lf 860217) (lf 954842291611795472) (lf 860217) (lf 860217)) (node (lf 110514274869385) (lf 7822338331533634011208) (lf 110514274869385) (lf 110514274869385)) (node (lf 132507057823949) (lf 7305649318299359805448) (lf 132507057823949) (lf 132507057823949)) (node (lf 3539321) (lf 7305793459875714990136) (lf 3539321) (lf 3539321))))) (node (node (node (node (lf 1138821) (lf 783715955024183312) (lf 1107986671322595384) (lf 1138821)) (node (lf 90673421238057828838834188) (lf 1080958476085461022) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 100344827939109294114947084) (lf 8855446073854818779212) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 7449731119) (lf 7305793433487435923464) (lf 7449731119) (lf 7449731119))) (node (node (lf 11476787339) (lf 1080971124496269356) (lf 1071986461069115472) (lf 11476787339)) (node (lf 64324987297813) (lf 138546787303454) (lf 64324987297813) (lf 64324987297813)) (node (lf 64327135043605) (lf 1062934733606715404) (lf 64327135043605) (lf 64327135043605)) (node (lf 135805928259766) (lf 675618014800035854) (lf 135805928259766) (lf 135805928259766))) (node (node (lf 10134659219) (lf 109964249710664) (lf 10134659219) (lf 10134659219)) (node (lf 1564843) (lf 7527172397661583638574) (lf 1564843) (lf 1564843)) (node (lf 1663131) (lf 140754334023716) (lf 1663131) (lf 1663131)) (node (lf 3211535) (lf 1098959680724140052) (lf 3211535) (lf 3211535))) (node (node (lf 1351843) (lf 783705505234534416) (lf 1351843) (lf 1351843)) (node (lf 97926681079912863791333380) (lf 900819986804178998) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 7315693637) (lf 130852286480464) (lf 7315693637) (lf 7315693637)) (node (lf 3244369) (lf 90166933454884) (lf 3244369) (lf 3244369)))) (node (node (node (lf 1409392645) (lf 95662008287262) (lf 1062957271447371844) (lf 1409392645)) (node (lf 61026049777679) (lf 918833285130780702) (lf 61026049777679) (lf 61026049777679)) (node (lf 61028331806791) (lf 1080987063388209238) (lf 61028331806791) (lf 61028331806791)) (node (lf 62129722695761) (lf 1071931485487497224) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 112711552868493) (lf 864790095440904244) (lf 9076897081329353392216) (lf 112711552868493)) (node (lf 1499191) (lf 8855247897879028072492) (lf 1499191) (lf 1499191)) (node (lf 9003002018649834291348) (lf 85221681463310) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 1693418338057388088) (lf 9002839848374808018958) (lf 1693418338057388088) (lf 1693418338057388088))) (node (node (lf 117110136283283) (lf 131952334995534) (lf 117110136283283) (lf 117110136283283)) (node (lf 499765) (lf 1008901980485763118) (lf 499765) (lf 499765)) (node (lf 14832804045) (lf 1130534359494672422) (lf 14832804045) (lf 14832804045)) (node (lf 3522847) (lf 747680008495218710) (lf 3522847) (lf 3522847))) (node (node (lf 3691307015) (lf 7527091316375616405520) (lf 3691307015) (lf 3691307015)) (node (lf 98531217821735768159698950) (lf 7527172407557188288576) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 16577847527) (lf 138004682096744) (lf 16577847527) (lf 16577847527)) (node (lf 3473755) (lf 1153055656032239652) (lf 3473755) (lf 3473755)))) (node (node (node (lf 1543626759) (lf 116553870237726) (lf 1153056757691367492) (lf 1543626759)) (node (lf 385041) (lf 900825483422728222) (lf 385041) (lf 385041)) (node (lf 62128917192783) (lf 1130511267736879112) (lf 62128917192783) (lf 62128917192783)) (node (lf 16577880243) (lf 7969660049559096819724) (lf 16577880243) (lf 16577880243))) (node (node (lf 81605370723245044590043142) (lf 1008913531129298998) (lf 81605370723245044590043142) (lf 81605370723245044590043142)) (node (lf 135802505322663) (lf 8265042159511796252716) (lf 135802505322663) (lf 135802505322663)) (node (lf 53332287348821) (lf 1130512368053829652) (lf 53332287348821) (lf 53332287348821)) (node (lf 9445872513900345000124) (lf 9076770939857856561166) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 12416376969) (lf 1135030259721961539) (lf 12416376969) (lf 12416376969)) (node (lf 4228309023) (lf 9298023803242437673012) (lf 4228309023) (lf 4228309023)) (node (lf 6510288977) (lf 1130537659237564472) (lf 6510288977) (lf 6510288977)) (node (lf 3522869) (lf 9076897045045469675542) (lf 3522869) (lf 3522869))) (node (node (lf 319497) (lf 8855337954478412857360) (lf 319497) (lf 319497)) (node (lf 57729259986953) (lf 1080969471202017344) (lf 57729259986953) (lf 57729259986953)) (node (lf 1941613) (lf 630578721601978376) (lf 1941613) (lf 1941613)) (node (lf 3342701) (lf 9076770953051996094502) (lf 3342701) (lf 3342701)))) (node (node (node (lf 7305658333200028598407) (lf 783720904101576748) (lf 1107994367903989830) (lf 7305658333200028598407)) (node (lf 7717953587) (lf 954875276826345502) (lf 7717953587) (lf 7717953587)) (node (lf 101553901350691461164236816) (lf 698136016963354636) (lf 101553901350691461164236816) (lf 101553901350691461164236816)) (node (lf 139104664330421) (lf 891789697402585100) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 1140957193) (lf 107215269314624) (lf 1140957193) (lf 1140957193)) (node (lf 466997) (lf 7379508373079091216430) (lf 466997) (lf 466997)) (node (lf 778323) (lf 1062934734277804054) (lf 778323) (lf 778323)) (node (lf 3162371) (lf 9002749779680795328532) (lf 3162371) (lf 3162371))) (node (node (lf 1279072875734794252) (lf 1134986279256309776) (lf 1279072875734794252) (lf 1279072875734794252)) (node (lf 140750441922748) (lf 1135006070466002996) (lf 140750441922748) (lf 140750441922748)) (node (lf 1876163) (lf 108862053679174) (lf 1876163) (lf 1876163)) (node (lf 3162439) (lf 828752498369429540) (lf 3162439) (lf 3162439))) (node (node (lf 1400875) (lf 1008885487811346448) (lf 1400875) (lf 1400875)) (node (lf 972888033719779464) (lf 8265096218100487585864) (lf 972888033719779464) (lf 972888033719779464)) (node (lf 132507057627309) (lf 9002749773083725561864) (lf 132507057627309) (lf 132507057627309)) (node (lf 3391869) (lf 8781532985775163473976) (lf 3391869) (lf 3391869))))) (node (node (node (node (lf 1138823) (lf 878307490117713936) (lf 9076870042139403075640) (lf 1138823)) (node (lf 130303739076749) (lf 864786790262095902) (lf 130303739076749) (lf 130303739076749)) (node (lf 130305886871693) (lf 1080980466318344270) (lf 130305886871693) (lf 130305886871693)) (node (lf 131957436268774) (lf 8707745983091911983112) (lf 131957436268774) (lf 131957436268774))) (node (node (lf 3020005387) (lf 819750800632234030) (lf 1108016358136594512) (lf 3020005387)) (node (lf 93091568025198314593222676) (lf 7084333445201925619756) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 102762974708232082422267924) (lf 1130537656284774412) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 7986913337) (lf 7305649321597894688782) (lf 7986913337) (lf 7986913337))) (node (node (lf 14161207443) (lf 1135017065582231619) (lf 14161207443) (lf 14161207443)) (node (lf 1466523) (lf 8265042160611307880494) (lf 1466523) (lf 1466523)) (node (lf 6510321741) (lf 1130511269750145062) (lf 6510321741) (lf 6510321741)) (node (lf 3162391) (lf 9076870022348193775636) (lf 3162391) (lf 3162391))) (node (node (lf 1351717) (lf 8855220860888101011472) (lf 1351717) (lf 1351717)) (node (lf 125908377215173) (lf 8265060179407863906358) (lf 125908377215173) (lf 125908377215173)) (node (lf 15906676933) (lf 135250333057104) (lf 15906676933) (lf 15906676933)) (node (lf 3424597) (lf 8781623046772594769956) (lf 3424597) (lf 3424597)))) (node (node (node (lf 9463472261) (lf 107214463729694) (lf 140750642348100) (lf 9463472261)) (node (lf 131403384938639) (lf 1008905279020367902) (lf 131403384938639) (lf 131403384938639)) (node (lf 61028197523471) (lf 698134917183275016) (lf 61028197523471) (lf 61028197523471)) (node (lf 13577312605488510992464) (lf 972852293282758664) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 918828891447050372) (lf 1008905283517022260) (lf 140753326932072) (lf 918828891447050372)) (node (lf 65424633159703) (lf 819749695953223724) (lf 65424633159703) (lf 65424633159703)) (node (lf 48934106488855) (lf 1071941932995690510) (lf 48934106488855) (lf 48934106488855)) (node (lf 2056427) (lf 882783599270068238) (lf 2056427) (lf 2056427))) (node (node (lf 954862087049461892) (lf 116554004594755) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 1024061) (lf 9298167915131978907694) (lf 1024061) (lf 1024061)) (node (lf 6510338135) (lf 140754334040102) (lf 6510338135) (lf 6510338135)) (node (lf 3162407) (lf 882787995705966614) (lf 3162407) (lf 3162407))) (node (node (lf 127005875364007) (lf 8855256889685120040976) (lf 127005875364007) (lf 127005875364007)) (node (lf 1035937878814244998) (lf 8265042170506912530496) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 16577781927) (lf 17181925480) (lf 16577781927) (lf 16577781927)) (node (lf 3408225) (lf 7969822193439333613606) (lf 3408225) (lf 3408225)))) (node (node (node (lf 4764917767) (lf 13086933022) (lf 1071965570347958342) (lf 4764917767)) (node (lf 532525) (lf 105558888153118) (lf 532525) (lf 532525)) (node (lf 62127843418185) (lf 137997836746760) (lf 62127843418185) (lf 62127843418185)) (node (lf 7852679253) (lf 7305649320498383061004) (lf 7852679253) (lf 7852679253))) (node (node (lf 79174434898054) (lf 900825489529700416) (lf 79174434898054) (lf 79174434898054)) (node (lf 9076653869361651925142) (lf 8855355984270085161004) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 5973401673) (lf 1062934734143586324) (lf 5973401673) (lf 5973401673)) (node (lf 210014640652350) (lf 9076870019049658892302) (lf 210014640652350) (lf 210014640652350))) (node (node (lf 14563844233) (lf 1135039060579942512) (lf 14563844233) (lf 14563844233)) (node (lf 516127) (lf 8265042163909842763828) (lf 516127) (lf 516127)) (node (lf 1153045214564942040) (lf 1130512371275055172) (lf 1153045214564942040) (lf 1153045214564942040)) (node (lf 3506487) (lf 7305658340891777351716) (lf 3506487) (lf 3506487))) (node (node (lf 7046750217) (lf 8265060158517142978576) (lf 7046750217) (lf 7046750217)) (node (lf 57730333745221) (lf 8855392024062220468288) (lf 57730333745221) (lf 57730333745221)) (node (lf 62129722466349) (lf 639585919246123016) (lf 62129722466349) (lf 62129722466349)) (node (lf 3457393) (lf 1098969576328986662) (lf 3457393) (lf 3457393)))) (node (node (node (lf 9731907719) (lf 864785697394393132) (lf 1153055658313941062) (lf 9731907719)) (node (lf 16308936883) (lf 1135019264605519902) (lf 16308936883) (lf 16308936883)) (node (lf 102158438002440724053245970) (lf 1130493675819008012) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 1135041812513849524) (lf 76972793921548) (lf 1135041812513849524) (lf 1135041812513849524))) (node (node (lf 5435957261) (lf 1080969474624847936) (lf 5435957261) (lf 5435957261)) (node (lf 12953526455) (lf 7379517380278345973806) (lf 12953526455) (lf 12953526455)) (node (lf 1810643) (lf 1130511269615927332) (lf 1810643) (lf 1810643)) (node (lf 3260675) (lf 7305739396888977145876) (lf 3260675) (lf 3260675))) (node (node (lf 532511) (lf 7084324422609508073488) (lf 532511) (lf 532511)) (node (lf 581699) (lf 1008905279020646452) (lf 581699) (lf 581699)) (node (lf 1892547) (lf 108862053875782) (lf 1892547) (lf 1892547)) (node (lf 3244363) (lf 9076626836764408348708) (lf 3244363) (lf 3244363))) (node (node (lf 11745468587) (lf 9298167898639304491024) (lf 11745468587) (lf 11745468587)) (node (lf 1663051) (lf 1080973869248593992) (lf 1663051) (lf 1663051)) (node (lf 9298240007368016167116) (lf 7231871349203642138632) (lf 9298240007368016167116) (lf 9298240007368016167116)) (node (lf 3506557) (lf 972878680488017976) (lf 3506557) (lf 3506557))))) (node (node (node (node (lf 1204363) (lf 1008885487811190800) (lf 891820483728162884) (lf 1204363)) (node (lf 1062952877763674252) (lf 954858784151683102) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 130306960629901) (lf 1080987063388209230) (lf 130306960629901) (lf 130306960629901)) (node (lf 131407344877742) (lf 7969885227341442498568) (lf 131407344877742) (lf 131407344877742))) (node (node (lf 42334217707533) (lf 954858789453594670) (lf 140753998102608) (lf 42334217707533)) (node (lf 134702591025317) (lf 8264925065921484406828) (lf 134702591025317) (lf 134702591025317)) (node (lf 134704738771141) (lf 747682759824424974) (lf 134704738771141) (lf 134704738771141)) (node (lf 7852597337) (lf 9002749776382260445198) (lf 7852597337) (lf 7852597337))) (node (node (lf 3556941843) (lf 1008918479804039244) (lf 3556941843) (lf 3556941843)) (node (lf 2056347) (lf 8855355985369596788782) (lf 2056347) (lf 2056347)) (node (lf 8389369941) (lf 137999850012710) (lf 8389369941) (lf 8389369941)) (node (lf 3440925) (lf 7231862349700968775702) (lf 3440925) (lf 3440925))) (node (node (lf 125906229502117) (lf 7527082309176361648144) (lf 125906229502117) (lf 125906229502117)) (node (lf 7822338331541218279556) (lf 1080963973643878454) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 15369543845) (lf 1062968269717995608) (lf 15369543845) (lf 15369543845)) (node (lf 3408215) (lf 1062939679261524004) (lf 3408215) (lf 3408215)))) (node (node (node (lf 10000375941) (lf 105557613084702) (lf 9076770969544670511172) (lf 10000375941)) (node (lf 1071961176664260750) (lf 900819985864507422) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 100949364644899552838074382) (lf 698139315229851656) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 17181843694) (lf 1098953083654569992) (lf 17181843694) (lf 17181843694))) (node (node (lf 43432789811215) (lf 1135006073083625524) (lf 140753863868520) (lf 43432789811215)) (node (lf 93696104703966975552176150) (lf 7822284272944942678060) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 65426781003799) (lf 1130538755930636302) (lf 65426781003799) (lf 65426781003799)) (node (lf 1711436585662906428) (lf 891790798524825614) (lf 1711436585662906428) (lf 1711436585662906428))) (node (node (lf 10256777031044682629126) (lf 123158389325910) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 12685058221) (lf 8855256909476329340980) (lf 12685058221) (lf 12685058221)) (node (lf 6376054863) (lf 1130512370469748792) (lf 6376054863) (lf 6376054863)) (node (lf 3457327) (lf 891795196571336726) (lf 3457327) (lf 3457327))) (node (node (lf 1035923583015338118) (lf 864770298527350800) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 48933166964805) (lf 7822338327135587500096) (lf 48933166964805) (lf 48933166964805)) (node (lf 925801) (lf 1130537662861443182) (lf 925801) (lf 925801)) (node (lf 3539297) (lf 1153022670817132582) (lf 3539297) (lf 3539297)))) (node (node (node (lf 11208302727) (lf 131948911812638) (lf 972886378143219782) (lf 11208302727)) (node (lf 7583834157) (lf 918844280247222302) (lf 7583834157) (lf 7583834157)) (node (lf 62127843418129) (lf 137997836943368) (lf 62127843418129) (lf 62127843418129)) (node (lf 7852564533) (lf 1153011673955860492) (lf 7852564533) (lf 7852564533))) (node (node (lf 95667109314694) (lf 918841539252813888) (lf 95667109314694) (lf 95667109314694)) (node (lf 1515577) (lf 8265096202707324796972) (lf 1515577) (lf 1515577)) (node (lf 12691792317210438565960) (lf 747682760361295894) (lf 12691792317210438565960) (lf 12691792317210438565960)) (node (lf 141304224686305) (lf 675621313334919188) (lf 141304224686305) (lf 141304224686305))) (node (node (lf 118757323341960) (lf 819734300642754576) (lf 118757323341960) (lf 118757323341960)) (node (lf 105565935550638) (lf 7822338320538517733428) (lf 105565935550638) (lf 105565935550638)) (node (lf 140752589652184) (lf 1130522266879852612) (lf 140752589652184) (lf 140752589652184)) (node (lf 3522875) (lf 8781397866791225835556) (lf 3522875) (lf 3522875))) (node (node (lf 3825508361) (lf 79170609201168) (lf 3825508361) (lf 3825508361)) (node (lf 48933703852041) (lf 1135012667535835200) (lf 48933703852041) (lf 48933703852041)) (node (lf 110016382146554406048989228) (lf 666607518621007880) (lf 110016382146554406048989228) (lf 110016382146554406048989228)) (node (lf 3375481) (lf 1153052357631524902) (lf 3375481) (lf 3375481)))) (node (node (node (lf 110510650499205) (lf 918841537910636588) (lf 1071975465952673872) (lf 110510650499205)) (node (lf 8929043885775664726162) (lf 131948912164894) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 1089987672217763986) (lf 882790748511567884) (lf 1089987672217763986) (lf 1089987672217763986)) (node (lf 7986896951) (lf 140746884251660) (lf 7986896951) (lf 7986896951))) (node (node (lf 79724190736521) (lf 1135012667535679552) (lf 79724190736521) (lf 79724190736521)) (node (lf 417835) (lf 8855256906177794457646) (lf 417835) (lf 417835)) (node (lf 1827027) (lf 90170356203556) (lf 1827027) (lf 1827027)) (node (lf 3482023) (lf 7969876226739257507860) (lf 3482023) (lf 3482023))) (node (node (lf 6510092319) (lf 7822194185559232315408) (lf 6510092319) (lf 6510092319)) (node (lf 1630403) (lf 9298239976024551850036) (lf 1630403) (lf 1630403)) (node (lf 1925283) (lf 1130534361642156102) (lf 1925283) (lf 1925283)) (node (lf 3457357) (lf 882795693897973796) (lf 3457357) (lf 3457357))) (node (node (lf 15772016811) (lf 819749693805658142) (lf 15772016811) (lf 15772016811)) (node (lf 1053954476615417994) (lf 9298239987019668127816) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 9298226494919463764140) (lf 9002758780282980319240) (lf 9298226494919463764140) (lf 9298226494919463764140)) (node (lf 3408255) (lf 1107986671322398776) (lf 3408255) (lf 3408255)))))) (node (node (node (node (node (lf 155659) (lf 89619861585936) (lf 1153040264211398712) (lf 155659)) (node (lf 3020201997) (lf 954857684640038942) (lf 3020201997) (lf 3020201997)) (node (lf 59928551661581) (lf 8855392030659290234956) (lf 59928551661581) (lf 59928551661581)) (node (lf 7449960495) (lf 828737103596027912) (lf 7449960495) (lf 7449960495))) (node (node (lf 9597722763) (lf 1008900885470511148) (lf 134148204068944) (lf 9597722763)) (node (lf 31339638464533) (lf 1135023662652096542) (lf 31339638464533) (lf 31339638464533)) (node (lf 48933972254741) (lf 1130522263121756172) (lf 48933972254741) (lf 48933972254741)) (node (lf 16577872102) (lf 6051198666989325418510) (lf 16577872102) (lf 16577872102))) (node (node (lf 9731932296) (lf 109956397858851) (lf 9731932296) (lf 9731932296)) (node (lf 1548443) (lf 8265006131814288850990) (lf 1548443) (lf 1548443)) (node (lf 2056403) (lf 1130534359360454692) (lf 2056403) (lf 2056403)) (node (lf 3227913) (lf 9002902902068126203924) (lf 3227913) (lf 3227913))) (node (node (lf 1297089473536049168) (lf 7084333429808762830864) (lf 1297089473536049168) (lf 1297089473536049168)) (node (lf 55531042086981) (lf 8855301946572114755638) (lf 55531042086981) (lf 55531042086981)) (node (lf 7315726437) (lf 16845176912) (lf 7315726437) (lf 7315726437)) (node (lf 3539279) (lf 9002902910864219226148) (lf 3539279) (lf 3539279)))) (node (node (node (lf 7158066364012550996100) (lf 1134986279256612880) (lf 9076689904751377694788) (lf 7158066364012550996100)) (node (lf 7449468967) (lf 819754091852234782) (lf 7449468967) (lf 7449468967)) (node (lf 8707854107422429315212) (lf 8855446078252865290324) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 62129856913489) (lf 972852292208951304) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 112711552835723) (lf 1135002774548742190) (lf 9076861052532334362712) (lf 112711552835723)) (node (lf 9002839869819446395028) (lf 810742496161595436) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 9003002018649834406036) (lf 1130512367651176462) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 1693418338862825528) (lf 7969822180245194080270) (lf 1693418338862825528) (lf 1693418338862825528))) (node (node (lf 10182981059645083369476) (lf 5772001347) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 532541) (lf 1135002771931119662) (lf 532541) (lf 532541)) (node (lf 15101305045) (lf 1062940781927301158) (lf 15101305045) (lf 15101305045)) (node (lf 3408159) (lf 9076536757075279380502) (lf 3408159) (lf 3408159))) (node (node (lf 8412526040113556504708) (lf 8855247882485865283600) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 47834058006599) (lf 1080963973643943990) (lf 47834058006599) (lf 47834058006599)) (node (lf 7449927751) (lf 129752774836328) (lf 7449927751) (lf 7449927751)) (node (lf 3359067) (lf 9076861023945032040484) (lf 3359067) (lf 3359067)))) (node (node (node (lf 13221798021) (lf 5235040286) (lf 140750642544708) (lf 13221798021)) (node (lf 3154485265) (lf 1008906378532012062) (lf 3154485265) (lf 3154485265)) (node (lf 53331750412361) (lf 1130494775062216712) (lf 53331750412361) (lf 53331750412361)) (node (lf 16443662547) (lf 9076897037348888281096) (lf 16443662547) (lf 16443662547))) (node (node (lf 81604190059559036492267526) (lf 107214598225974) (lf 1153056760912593012) (lf 81604190059559036492267526)) (node (lf 101717107859607) (lf 900814488709169196) (lf 101717107859607) (lf 101717107859607)) (node (lf 103367511432038939215052822) (lf 882790749048438804) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 141304224653533) (lf 972855591817641998) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 10134659209) (lf 1080987068958376032) (lf 10134659209) (lf 10134659209)) (node (lf 4362592311) (lf 864790090273521716) (lf 4362592311) (lf 4362592311)) (node (lf 778271) (lf 138001058168888) (lf 778271) (lf 778271)) (node (lf 3391797) (lf 9076770944255903072278) (lf 3391797) (lf 3391797))) (node (node (lf 2617548809) (lf 9298023783451228373008) (lf 2617548809) (lf 2617548809)) (node (lf 44535120453641) (lf 954868679756595264) (lf 44535120453641) (lf 44535120453641)) (node (lf 16040960235) (lf 5239505895649074839560) (lf 16040960235) (lf 16040960235)) (node (lf 3195245) (lf 1071947978161913894) (lf 3195245) (lf 3195245)))) (node (node (node (lf 11208417415) (lf 138549404860446) (lf 1062958370959196230) (lf 11208417415)) (node (lf 7583834129) (lf 1080973869248479262) (lf 7583834129) (lf 7583834129)) (node (lf 101553310987325458780586000) (lf 1130537656016338952) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 134706483601589) (lf 882782498147827724) (lf 134706483601589) (lf 134706483601589))) (node (node (lf 139279) (lf 954870336271843392) (lf 139279) (lf 139279)) (node (lf 4362543159) (lf 8855446056262632734764) (lf 4362543159) (lf 4362543159)) (node (lf 123159866671304) (lf 972862741730230294) (lf 123159866671304) (lf 123159866671304)) (node (lf 141304157569216) (lf 7969732111551181389844) (lf 141304157569216) (lf 141304157569216))) (node (node (lf 1269907) (lf 79170608807952) (lf 1269907) (lf 1269907)) (node (lf 106115624304824) (lf 954862082686828596) (lf 106115624304824) (lf 106115624304824)) (node (lf 1892581) (lf 1130534361507938372) (lf 1892581) (lf 1892581)) (node (lf 3227973) (lf 7305739405685070168100) (lf 3227973) (lf 3227973))) (node (node (lf 860169) (lf 8265096187314162008080) (lf 860169) (lf 860169)) (node (lf 119310502125705) (lf 8855355999663247949896) (lf 119310502125705) (lf 119310502125705)) (node (lf 132507057823917) (lf 738665111048454152) (lf 132507057823917) (lf 132507057823917)) (node (lf 3187075) (lf 882806687403638840) (lf 3187075) (lf 3187075))))) (node (node (node (node (lf 1204357) (lf 810737552788455440) (lf 140749837238328) (lf 1204357)) (node (lf 130303739125925) (lf 1135001672419213342) (lf 130303739125925) (lf 130303739125925)) (node (lf 100344827939107644646129676) (lf 9298167931624653324364) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 110620845065368920025317422) (lf 882780299124572168) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 13624270987) (lf 1135001675037114412) (lf 1099008059235991632) (lf 13624270987)) (node (lf 93089501971846011145191444) (lf 1080987063388209182) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 102762974726248130400632900) (lf 1130533258238197772) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 16577773750) (lf 6125057700878335901710) (lf 16577773750) (lf 16577773750))) (node (node (lf 12013707411) (lf 1008916274136809539) (lf 12013707411) (lf 12013707411)) (node (lf 1564827) (lf 900815588220796974) (lf 1564827) (lf 1564827)) (node (lf 9224371956932425629850) (lf 828753601303609382) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 3244303) (lf 972858890352525332) (lf 3244303) (lf 3244303))) (node (node (lf 1368227) (lf 7822203192758487072784) (lf 1368227) (lf 1368227)) (node (lf 97926681115941660810297348) (lf 8265042165009354391606) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 7852564549) (lf 138004682096720) (lf 7852564549) (lf 7852564549)) (node (lf 3293523) (lf 1107975676206120996) (lf 3293523) (lf 3293523)))) (node (node (node (lf 4630618117) (lf 107214061027358) (lf 1071964470836330564) (lf 4630618117)) (node (lf 91277957943849737030778894) (lf 98961281417246) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 44535523106831) (lf 1135030259721961558) (lf 44535523106831) (lf 44535523106831)) (node (lf 7584194665) (lf 1098953083654373384) (lf 7584194665) (lf 7584194665))) (node (node (lf 774698310208405636) (lf 900818892459933748) (lf 1153056759033544792) (lf 774698310208405636)) (node (lf 31339772698647) (lf 9297969755648862617644) (lf 31339772698647) (lf 31339772698647)) (node (lf 48934106587207) (lf 137998239596558) (lf 48934106587207) (lf 48934106587207)) (node (lf 1693417238545760312) (lf 9076626824669780443150) (lf 1693417238545760312) (lf 1693417238545760312))) (node (node (lf 12147925125) (lf 131954482479182) (lf 12147925125) (lf 12147925125)) (node (lf 8389107765) (lf 1080959575597432878) (lf 8389107765) (lf 8389107765)) (node (lf 16980353237) (lf 1098969578946330662) (lf 16980353237) (lf 16980353237)) (node (lf 3178785) (lf 9076545764274534137878) (lf 3178785) (lf 3178785))) (node (node (lf 6912663591) (lf 819734302253563920) (lf 6912663591) (lf 6912663591)) (node (lf 126457260597442) (lf 900825483825446976) (lf 126457260597442) (lf 126457260597442)) (node (lf 16040911047) (lf 138005084799080) (lf 16040911047) (lf 16040911047)) (node (lf 3490139) (lf 1153056755543883812) (lf 3490139) (lf 3490139)))) (node (node (node (lf 2617368583) (lf 116561319460894) (lf 972886377069412422) (lf 2617368583)) (node (lf 925743) (lf 918839882200645662) (lf 925743) (lf 925743)) (node (lf 53331750412305) (lf 891797947497889800) (lf 53331750412305) (lf 53331750412305)) (node (lf 16309182643) (lf 6051207673089068548108) (lf 16309182643) (lf 16309182643))) (node (node (lf 96216999387275) (lf 1080963977066709046) (lf 96216999387275) (lf 96216999387275)) (node (lf 135801968320663) (lf 8855337969871575646252) (lf 135801968320663) (lf 135801968320663)) (node (lf 48934106603593) (lf 85222083919892) (lf 48934106603593) (lf 48934106603593)) (node (lf 9445872513899808129212) (lf 1098956382189453326) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 14563860617) (lf 1135030264486920288) (lf 14563860617) (lf 14563860617)) (node (lf 516151) (lf 7527172400960118521908) (lf 516151) (lf 516151)) (node (lf 12986944728738600517712) (lf 1130538758749208632) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 3359031) (lf 1153056754604359702) (lf 3359031) (lf 3359031))) (node (node (lf 860199) (lf 9298059812248247402512) (lf 860199) (lf 860199)) (node (lf 48933703852101) (lf 1135012667535769664) (lf 48933703852101) (lf 48933703852101)) (node (lf 59930564993069) (lf 6051171642093026263048) (lf 59930564993069) (lf 59930564993069)) (node (lf 3244399) (lf 1153040263003439142) (lf 3244399) (lf 3244399)))) (node (node (node (lf 1122313) (lf 878297596391964716) (lf 140750776762438) (lf 1122313)) (node (lf 7717969971) (lf 112155958018078) (lf 7717969971) (lf 7717969971)) (node (lf 1728595) (lf 1130481581190922252) (lf 1728595) (lf 1728595)) (node (lf 134705544077493) (lf 7969885229540465754124) (lf 134705544077493) (lf 134705544077493))) (node (node (lf 44531361882121) (lf 1008911880586788928) (lf 44531361882121) (lf 44531361882121)) (node (lf 532537) (lf 8264952088618760306734) (lf 532537) (lf 532537)) (node (lf 680011) (lf 747687708499165220) (lf 680011) (lf 680011)) (node (lf 3195139) (lf 9076536755975767752724) (lf 3195139) (lf 3195139))) (node (node (lf 2080563215) (lf 6420241635954756255760) (lf 2080563215) (lf 2080563215)) (node (lf 140750441922744) (lf 8265096207105371308084) (lf 140750441922744) (lf 140750441922744)) (node (lf 1876131) (lf 138001997496390) (lf 1876131) (lf 1876131)) (node (lf 3211591) (lf 8707691955289546227748) (lf 3211591) (lf 3211591))) (node (node (lf 3154485291) (lf 1080943082923016208) (lf 3154485291) (lf 3154485291)) (node (lf 110514207752328) (lf 8855392028460266979400) (lf 110514207752328) (lf 110514207752328)) (node (lf 139104127590605) (lf 9076536749378697986056) (lf 139104127590605) (lf 139104127590605)) (node (lf 3416479) (lf 891813886658396216) (lf 3416479) (lf 3416479))))) (node (node (node (node (lf 1204359) (lf 918841536031588368) (lf 9076897063737167347768) (lf 1204359)) (node (lf 846771849111306380) (lf 900815587817930782) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 130306960629957) (lf 1135023662652096590) (lf 130306960629957) (lf 130306960629957)) (node (lf 1080995317913796782) (lf 9076680864566774104072) (lf 1080995317913796782) (lf 1080995317913796782))) (node (node (lf 5167489035) (lf 864786796906020910) (lf 140753461166160) (lf 5167489035)) (node (lf 134702591025331) (lf 7379481350381815316524) (lf 134702591025331) (lf 134702591025331)) (node (lf 102762974726248130400518164) (lf 1130538755796418572) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 7986815065) (lf 7969732108252646506510) (lf 7986815065) (lf 7986815065))) (node (node (lf 14161436819) (lf 112161125417036) (lf 14161436819) (lf 14161436819)) (node (lf 2056371) (lf 8855337970971087274030) (lf 2056371) (lf 2056371)) (node (lf 8389402717) (lf 891803996086911014) (lf 8389402717) (lf 8389402717)) (node (lf 3277079) (lf 1153052356423565332) (lf 3277079) (lf 3277079))) (node (node (lf 3557138469) (lf 9297942718657935556624) (lf 3557138469) (lf 3557138469)) (node (lf 117111478853765) (lf 8855355989767643299894) (lf 117111478853765) (lf 117111478853765)) (node (lf 15906676901) (lf 138005219033168) (lf 15906676901) (lf 15906676901)) (node (lf 3490133) (lf 9002983975657512042532) (lf 3490133) (lf 3490133)))) (node (node (node (lf 10000343173) (lf 100060054863902) (lf 972885278631592004) (lf 10000343173)) (node (lf 855780147877691534) (lf 1080962874132037662) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 100949364644900102929465414) (lf 1130480481410842632) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 141303419363565) (lf 8707836055084459556872) (lf 141303419363565) (lf 141303419363565))) (node (node (lf 918828891648401540) (lf 1008913530995081268) (lf 1108016358136594536) (lf 918828891648401540)) (node (lf 93694038668630720082395158) (lf 8264961094718503436332) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 65426915254295) (lf 1130534357884059662) (lf 65426915254295) (lf 65426915254295)) (node (lf 2072701) (lf 9076680867865308987406) (lf 2072701) (lf 2072701))) (node (node (lf 1237015) (lf 1008922877850550356) (lf 1237015) (lf 1237015)) (node (lf 12953559221) (lf 7379517383576880857140) (lf 12953559221) (lf 12953559221)) (node (lf 6510338127) (lf 882806692436803640) (lf 6510338127) (lf 6510338127)) (node (lf 3375401) (lf 882787997316579350) (lf 3375401) (lf 3375401))) (node (node (lf 127005338427527) (lf 9297978747454954586128) (lf 127005338427527) (lf 127005338427527)) (node (lf 126457193447558) (lf 8855337980866691924032) (lf 126457193447558) (lf 126457193447558)) (node (lf 15503777959) (lf 1071986464089030764) (lf 15503777959) (lf 15503777959)) (node (lf 3440993) (lf 828753597881057318) (lf 3440993) (lf 3440993)))) (node (node (node (lf 4765048839) (lf 123156241842206) (lf 1098987168514834502) (lf 4765048839)) (node (lf 368657) (lf 1008911876090232862) (lf 368657) (lf 368657)) (node (lf 44535388905489) (lf 972862740790706184) (lf 44535388905489) (lf 44535388905489)) (node (lf 7852679221) (lf 7969732107153134878732) (lf 7852679221) (lf 7852679221))) (node (node (lf 783705509597364358) (lf 900825483422752832) (lf 783705509597364358) (lf 783705509597364358)) (node (lf 9076626847213796245654) (lf 1008900880974069804) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 6510288981) (lf 1130533258775068692) (lf 6510288981) (lf 6510288981)) (node (lf 210014640521278) (lf 1153052356020912142) (lf 210014640521278) (lf 210014640521278))) (node (node (lf 14564139157) (lf 774698303697960976) (lf 14564139157) (lf 14564139157)) (node (lf 12953575607) (lf 8855337974269622157364) (lf 12953575607) (lf 12953575607)) (node (lf 123709958095064) (lf 107762542051396) (lf 123709958095064) (lf 123709958095064)) (node (lf 3522871) (lf 747687703466000420) (lf 3522871) (lf 3522871))) (node (node (lf 466981) (lf 8855355968876922372112) (lf 466981) (lf 466981)) (node (lf 48933166948361) (lf 9298113881832055013440) (lf 48933166948361) (lf 48933166948361)) (node (lf 59930162339885) (lf 7969633025762309292040) (lf 59930162339885) (lf 59930162339885)) (node (lf 3482023) (lf 1107976775717945382) (lf 3482023) (lf 3482023)))) (node (node (node (lf 110510650499207) (lf 900814494413422636) (lf 1153056757825585222) (lf 110510650499207)) (node (lf 12282388627) (lf 116553870327838) (lf 12282388627) (lf 12282388627)) (node (lf 16309199059) (lf 747682759690207244) (lf 16309199059) (lf 16309199059)) (node (lf 1103514964915290292) (lf 1062926485121794060) (lf 1103514964915290292) (lf 1103514964915290292))) (node (node (lf 139273) (lf 1080969471201927232) (lf 139273) (lf 139273)) (node (lf 12953526453) (lf 819750794927980590) (lf 12953526453) (lf 12953526453)) (node (lf 1810635) (lf 891802896575283236) (lf 1810635) (lf 1810635)) (node (lf 3293443) (lf 828743700665794580) (lf 3293443) (lf 3293443))) (node (node (lf 794655) (lf 7379472327789397770256) (lf 794655) (lf 794655)) (node (lf 614467) (lf 1080962874132316212) (lf 614467) (lf 614467)) (node (lf 1892515) (lf 138001997692998) (lf 1892515) (lf 1892515)) (node (lf 3375437) (lf 1153022670682914852) (lf 3375437) (lf 3375437))) (node (node (lf 11611234443) (lf 9298239956233342550032) (lf 11611234443) (lf 11611234443)) (node (lf 5302231115) (lf 1135017065582346312) (lf 5302231115) (lf 5302231115)) (node (lf 9298240007368016167084) (lf 747672310303211528) (lf 9298240007368016167084) (lf 9298240007368016167084)) (node (lf 3539325) (lf 101162049732664) (lf 3539325) (lf 3539325))))) (node (node (node (node (lf 1335435) (lf 1008913528579162128) (lf 7969885260326791331908) (lf 1335435)) (node (lf 8707709974640019669132) (lf 95663283355678) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 1062970472097464516) (lf 1135030259721961550) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 1974385) (lf 891787499989942280) (lf 1974385) (lf 1974385))) (node (node (lf 5167751181) (lf 95663283527726) (lf 1071975465952804952) (lf 5167751181)) (node (lf 134702322458773) (lf 8855220876281263800364) (lf 134702322458773) (lf 134702322458773)) (node (lf 119311307415701) (lf 1130494775464869902) (lf 119311307415701) (lf 119311307415701)) (node (lf 7852597305) (lf 9076536752677232869390) (lf 7852597305) (lf 7852597305))) (node (node (lf 5704425491) (lf 1080976073842098252) (lf 5704425491) (lf 5704425491)) (node (lf 9224227824150015983770) (lf 954858784151945262) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 761941) (lf 972868789379727398) (lf 761941) (lf 761941)) (node (lf 3473693) (lf 7305649325995941199894) (lf 3473693) (lf 3473693))) (node (node (lf 810742502000967812) (lf 810727102998806544) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 8412634141899923931268) (lf 1135007169977630774) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1099008066820014244) (lf 1130533263338471512) (lf 1099008066820014244) (lf 1099008066820014244)) (node (lf 3424599) (lf 1071946878650482724) (lf 3424599) (lf 3424599)))) (node (node (node (lf 11074117765) (lf 107215269134366) (lf 1062957271447568452) (lf 11074117765)) (node (lf 1071961176664227982) (lf 918834384642424862) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 44535523156041) (lf 698140414741495816) (lf 44535523156041) (lf 44535523156041)) (node (lf 17181843692) (lf 1107960283043528712) (lf 17181843692) (lf 17181843692))) (node (node (lf 43433863553039) (lf 864791194952532022) (lf 140753998102632) (lf 43433863553039)) (node (lf 93696104730989123407757334) (lf 864785692227010604) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 65426780905495) (lf 140754333843470) (lf 65426780905495) (lf 65426780905495)) (node (lf 1711436585126035516) (lf 972855590743834638) (lf 1711436585126035516) (lf 1711436585126035516))) (node (node (lf 10256777044238822162438) (lf 131948912230467) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 16980091061) (lf 7379562419573154644020) (lf 16980091061) (lf 16980091061)) (node (lf 778327) (lf 101165472284728) (lf 778327) (lf 778327)) (node (lf 3178801) (lf 972859988790345750) (lf 3178801) (lf 3178801))) (node (node (lf 1035927981061849222) (lf 7822284257551779889168) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 57729259987013) (lf 918839882871832640) (lf 57729259987013) (lf 57729259987013)) (node (lf 860233) (lf 1130538762373087342) (lf 860233) (lf 860233)) (node (lf 3195235) (lf 882796793409601574) (lf 3195235) (lf 3195235)))) (node (node (node (lf 13355786375) (lf 131952334995486) (lf 8707836089169320017990) (lf 13355786375)) (node (lf 7583670289) (lf 109956397858846) (lf 7583670289) (lf 7583670289)) (node (lf 62128917192777) (lf 1062934733338279944) (lf 62128917192777) (lf 62128917192777)) (node (lf 7852433461) (lf 747674510937079820) (lf 7852433461) (lf 7852433461))) (node (node (lf 1187857) (lf 105564055650368) (lf 1187857) (lf 1187857)) (node (lf 35737953558581) (lf 8855392013067104190508) (lf 35737953558581) (lf 35737953558581)) (node (lf 123709622493385) (lf 828747553654112278) (lf 123709622493385) (lf 123709622493385)) (node (lf 141304224686273) (lf 9002686729286012026900) (lf 141304224686273) (lf 141304224686273))) (node (node (lf 118759605059732) (lf 864770297587548176) (lf 118759605059732) (lf 118759605059732)) (node (lf 1581121) (lf 918833285802065972) (lf 1581121) (lf 1581121)) (node (lf 843877) (lf 107762542248004) (lf 843877) (lf 843877)) (node (lf 3350935) (lf 9002758795676143108132) (lf 3350935) (lf 3350935))) (node (node (lf 7046897701) (lf 1008885487811280912) (lf 7046897701) (lf 7046897701)) (node (lf 57729796874249) (lf 8855446067257749012544) (lf 57729796874249) (lf 57729796874249)) (node (lf 132507057873101) (lf 6051207670890045292552) (lf 132507057873101) (lf 132507057873101)) (node (lf 3408249) (lf 9076897053841562697766) (lf 3408249) (lf 3408249)))) (node (node (node (lf 13490004101) (lf 94568939372588) (lf 1098997064119550032) (lf 13490004101)) (node (lf 1482805) (lf 138546787237918) (lf 1482805) (lf 1482805)) (node (lf 1744981) (lf 1130511268005314572) (lf 1744981) (lf 1744981)) (node (lf 974935) (lf 972854492306014220) (lf 974935) (lf 974935))) (node (node (lf 79724123619464) (lf 918844280247222307) (lf 79724123619464) (lf 79724123619464)) (node (lf 1414164371881738282) (lf 7527136368864564609070) (lf 1414164371881738282) (lf 1414164371881738282)) (node (lf 1827019) (lf 137999715991588) (lf 1827019) (lf 1827019)) (node (lf 3514795) (lf 882786897804951572) (lf 3514795) (lf 3514795))) (node (node (lf 532497) (lf 8264916043329066860560) (lf 532497) (lf 532497)) (node (lf 1663171) (lf 7379562420672666271798) (lf 1663171) (lf 1663171)) (node (lf 1990851) (lf 1130537660177088582) (lf 1990851) (lf 1990851)) (node (lf 3490125) (lf 7969885242734605287460) (lf 3490125) (lf 3490125))) (node (node (lf 1417261) (lf 864785690750451742) (lf 1417261) (lf 1417261)) (node (lf 1679437) (lf 1008918473160114252) (lf 1679437) (lf 1679437)) (node (lf 9298240007367613317292) (lf 9076545756577952743432) (lf 9298240007367613317292) (lf 9298240007367613317292)) (node (lf 3441023) (lf 140749837041720) (lf 3441023) (lf 3441023)))))))
set_option maxRecDepth 524288 in
private def p31638 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x47d62da8686a3e7079c7c6413f821204fa874c37d21d147c629684a685b30df416c47c78fd21f1a385c7e70e151f3e3ed87cea3c3082c2c6840723c147be00e80dc800f001c09d47598ff61d6417f41278516123409351ed8b4e10d41d444ad831e2a82254c4a909ea12b2387c05106ea12d40b783ab027a1dc400387db0e1e031a1d0c37b074147ae1d491e98196479e38b8770a3cb0c1411b51e386ae0b4418183668e2b1f9c38a441986f6010420c51e18b8617728efc5750aee009a20cc41b073d104e20c84130a1d0b3636186e685970b2c166831e8f7f1fa43df8564a3bb063c0df47058e0a01ca8edc2c9037d47660498106a3af470c2fa51d58c8a1b0c338518f83fa0c7a3b2d18f0ec9474e3628672a3a3191434351cf859e1a2a8e6d12d0edd472e27f841ea39315e430b51c78af218728e2c5f7238715e4338517986fa0f948bc51c180d645128dfc6450b32160a8dec487071d46ee2cc849d22f5186e1bd861a827b0dd41d5813d07661dca895c5a9097e0eaa1dac5b305b3017c1da42d785ae0c2c16c47178fb61c3a1d7c37d075d0ece3e88716855701941d942a785560c0c1534aa180d644aa192c325169a0ccc550432586520c8c1928aae8cf3063401f819e8ceb149c26f85568bff19e42b586748bf717fc2b485faa37314ac36e85588e771fcc3eb873aa36f196c32f8bd6a36b1b9c2ad51b38b3a069a8d8c5c70c2d46be32286729d9f14ac3734ecb86b60b42756c581004d3a9e7658ea69d53159c2b486169d4f3a9c754869d1d593b2e76786a30d3e3b2a767cec70d423b3a8d6c595083617fa8d5d1ab210e41e43508ff6a35746ac83f869f1fe946ae351869d1ff546a607d80e701e2392a402c08701a51a3e35886e88d171a2c2b9868e8abb0d6489f455b8aba13cc2ad475d900a0bfc3b0875ca34f0aec3ff87538fc61d4a8d2c0870161468e0b480b088ef11dc32851a1810e03528cfc19103ee009a6c8c6911b2146761ac8366a15b16ac1d4c37507514016856869f0d3a4012856d0170d4642b28cdc37500ae0eaa8ccc271063d465e34a8693200146560c785b10b05045608a847ca32716c402e81bca32308944c649a1a32226a432c89a0a323196c32f89eaa31f1fa4382476da2da1e22381c76d0fce1c0a3fcc7f90ff61e428c6c1cf03ce37fa8c5c017003a03524e6c173139946266c991878d22365a8c2c3df078a31428c1c1f5046d460619c9154a2ff123c3f887958fc61e528beca8502e627a28bdc37b07d245e601d83a0a2ef27148bac17512d545ce2c186b30c96143a8b8c9f302e62a3a3f0c7f10d521bee37d87e0871b0dcc1c6516d8fce1db2869d0d30c6e164c36186e5221e138433846478d66191a869c6370b261b0c2fb85f50dce1b9419c852922da155c10885010a06036c88790d321f619cc14b831ea2df0dcc2c483d1071945b6373833901b6443c86990fb03ea19cc14e82168c8f191c287516b8cda1b3205bc3f70a2a102a059c0b3001a02da8b4c6690cc6160a8b3c67f0da5459619985d90d7d458e89287288d9f14c43674371831a00e42cd829d03490dbe1b8830106dd1bc6022839c8ddf002437886eea2c301a489d515fa19a1eca8aec18f058e06fa8adc279063d456629684249da33b447fa8ff70d2e3ff2768ced120f21a6c8444ed18d461a648404eafa2b23b4476686a31d5d45668ac8ec70d323a9a8acc69b0d2e3aa28abc37b031a011c013515583ea085a65accb7196a143a8a9c59d008e0e7a3b5c7b10ed51cce3f487328d1b19143465151821e0c7a048c16901211e963e887a487630df41d8514f86fa0eca8a6c5af0b6e08e28a2c37d2289452e182823ca29300740a250db8c0208f23c2d0db0f09451e2e38614a28b16dc1d941c1831e07023c0c7810ff61eca8a1c12b0262009a8a0c5790ce544fe0fa823ca27b14b4252513b8b660ede1be83b6a2730df42db83b6a26f0cec1b647698ff61e02389c7690fa21c4a3e4c7db0f9144d63228670a26744cc61985ed15d144ce2f485f315cd1d3629484208e031c043a651318a560cfc897c6b10d9d44b63f48764a25716dc0df479b8ff61e6a894c71b0f691bf637e8784a24f1fb43da47a18f761e82892c6fb0f3d448e3d087bb0ea944862988426a23f0ce487b471d8e921f8c38e511d82d2035288dc65b065e1af288cc2dd06cd445e3a487e30fe144563fc87fb0e89444e0fa8238a223159c344510f8ae615e430a510d8ace15a430a510b8a864352884c6ff0fe9441e2d686888fab1bf43ea50e78662439a882c6d7220743343f551018ffa43fe3f690f0a1fb150c30186d2a1f70ce41b350f1865a43c2864c2f7219143e60c88193063d43de0fa821ca1eb1ac41a085f30da143ce02c8083001a0352878c5250cb61af21a3c34721c11c6e3f7871a8e8f1fbc3a350ef86fe0e0428750ed89a211c424950eb88e2130a874c0690765439e29285d30d7d439613890e383ea0cf418f50e184d60aea86fc5250d791cd609981648c3716641d046198fce1cd206dc6190ae2186a06cc0d9002a036a86ec6030a861a0436950db8fae200239ec7d70e79436630290d78a8e1b6286ac6030db1434e1ac86e6a1a3043401347ed8fde1fb2392c7fb0e49433e401872b8f761caa866c7fb0ff1432e18182d2a1930cdc1b34721867a086237fc6ff0e41) (ReplayFast.packedGroup 6 0xa9c90c802d02de33e41e292248fb709dc08c46eda3fe1fea064c7d71eda073c7a84009819205543f18de70fce002406481550dda47fc91b923924751f162468be48ddb47fc3ed83bb1ca605ac77140c980121f9c6f389cb019239247498e8b1d2e1bb474a8055096a3a6401785a323c247341d546ed96a23a62233c529084203ce27f8556819347fc6f3800913961f9c0798467009a1bb401b87c5085e3b8406447c59ef23e0472a922d237e00bc8f087670f1a1f1423646ed9bce1f9c00489cb23fe03cc233804d1e3a3dfc7bd8f911cae3b9c1ba842f005e47840428109120e1bb278ec7db1dc310bc25a8be89c9f12d425b8f8888cf393c7908f231e3e3c742a6842f080600bc8f0846704431e343b340c99ef63e4472b80c9005e08848f049cb9dc23dec1e88f908013272c724921d0fce272c0048de71d2e3a64745803b16a23a5402a84b50b460eac3b987a50a9a3a6e26e869d08fe3a6a5a8c3b50d2e3a7a4e5c0090fce379c8ff89cb02aa05648dd82a70fb610bc5a88f25247705bc52f4f259db63c6c1458f24a46f48dc7275235873e0e742cc84a6a2cf459c7b549cba3fe00246f3923502a6272c91cc42f0fb5272e6f380f30206272a91bc16b1db5032672b8f21010a032291acde701e647fc00481031bce272c21792339f023dfc918c6a31ecd48be2a68bf2a45b15347bf522b9ed63e440e98f589f0b10c42178f84a44f128430d512ba2563dd434b8f6ca43b055490e521784862632004c7e71bce489c02f805d0012485a913c03b0206020a909ce99242605648dd8e910d3e3a7267ccf811f423ba4217828b145d0abe1fd8090831733dc67c850e805b3c8c1e28f1e80131f0c0ac921902aa489c1ba83c500a23c8c72c8f5b1dd20abc084816f010a00b40c5813b07660022914c16f1e45489e3e18f81243246ec912c69f1f0d488e0b78f18a44305bc78d455f871a157c1d4521f83ca3a4290ec16b1d0d1bb63768762a2d745ac7b347e99f02073c7aa47e7a43e379c3f4803b006a487401b807b0fcd487602d921ca43f016c1d8521d876247268e48f8107a23de2770c3db079e3df23f4c05b07621fa46f38083029e037c0a681470f863dac7488f6d1ece3b842a680510b4610bc1d4876f0ee244b43c6876108d6119c7b2862d07fe46f47b7521b8b460ea290ccf6d078a3d9a90bce99078a3a5290ac5a30c660ea43b6c76d08d5484e74b83db1d314846319862b1f3d4786201916ea3930f141dd8f7ca37f0ffc20184051ef23e0c8dec595073d44ae34d912aa32f18cc3188f9c8fd3016c1d8814f0ff6379c3f48be90fae473c8b581e51f2212cc7d1516b83ca3e028b3c1e51f2144ae3518fa28ff71f0c6f347e98ff61fa2869d10f1f153b96371836e9d370e842cc8e9c8ff710bc3f7ce970d463a623f4cf7f0d463e023f3c0f313961f6c21787e39d0e05ac72447db9caa05ac77240f381d203cc72447d9885e10b474d47c38f863dfc1e28f908faf07940e58f5a8fa316c40de47c58c663e023e1c3db07863e0209ec05502791f062d691c88f77171c86947b98c4a47823d8c37b237d1ebe1ba912a8f5b1a448cb47ab8d6245aa0ccc53f22cd02de22080b6831306240cc438b86e60e2a1c8c37307210d1e16f83468363062c0d843ab86ea0eaa1d6c37507591d861ea91bc8eaf1d843ab472d8ec21cb2391c7610e451d6e3dd875a8f2f1eec3dc477f8f761e5a3afc7bb0efd1be63af86f88e871d7c3a144758f6211d237bc7b10ded1df63eb877c8e931f8c3a446f58fde1bd217fc7ef05fd1de63f787788eeb1fec3ba474f8ff61d3a398c7d10e610fe63ed83f88f1b1f6c3c647098fd21c22376c7e70dd9190e3ec86428acb1f142b247a98f8615923d3c7c10ac913c63d584f08f1f1eb427847758f4e13c23adc7af09e11bd63d484f088eb1e3c23a43f98eea0fe217fc75b05fd002637a80088de71bcc00446ed8dda002237bc6f700111be637c8008a38b1b0c2c991c4a41f15e42fb520d8b56015c21783a8a41716bc1d751ed80a247b2155c37d055546ce0c691b2a327063c8c944778d6611da08ac381022942b602b90ac8d9f1ac436746f186f61bc2904c35921f504660b381188ca31acc32841bd831e06f20ddc18f03750ff61bf83fc834f06340d341a5831a06920d0c18d0341068e0c681a28373063c0dc439d86f60e721d1c37b07451b3635886cc8d971ac436546c98d621b2213ec19304f911f61c0847c833f06340cf46d18d621b4286fc33521bd0e7e1bd839e87370dec1cd52078b6643a28a9c37b22a543d629890f4a40b0c4c18682d284431c2c3b1421b84360c14110520380be0eda900c3e723ff017c1d851bd806646f2872c05f1f1f16bc8a74f8d87ce0ed61be83b49ed3171c2fa44198b2a1062119c35b21c903260b780c8837f01740c791930b6208c411981be9eaf01748ed42c187f610920dfc1bf05820c7a6f3cde71ed23d5a7c5c5ad0d0d3da60e78f8c9bcf3da47c68de700ba476c7c78f8b1bce05647b4cf6903ca3e328fec18f059216d40dd4f8b8d2e3e2a8edc18f23b51e4e3f78792a37b0dcc2c491bca3f716d4164868ca3ab01ac89c51c9a3921a1a1c7c373071d2a862c991d4858f063c163479f89e21e7c3f187aa858f0b1c55051f98116143a8f9c065076d476e2da91da9bcf47cc6f351f78c8a)) (q (ReplayFast.packedGroup 6 0x1ec274dc1a3037a08cc8ee4e9980ce457274bc0430b360a7c0d24e9580820e72748c59d008e0e8a745c3572191001e0b780069d0f15e42b486769c9f011c1d04e45808a489a3ddc29b03491c0e13882d4885310a40f38e448b4f16dc0de40ef8b4e012c015842d01de0ea43818072885310a43dd815920252d4601c808293bf166c0d2490784e20d6c16a47ef8ace453a3ecc33d21ed1c560568422809b10bc90a4007809a1c2c38a8007018d1f5e29387d1894a1f3e27e85568f7707948594429a14e42cc0f281db08511ec68ee81bd034a08cc0d147a58b3a06923b9c33906ce1cc6186821c8e2316740d1464d8072067a214cfa720260dc434e90c28847108c27b842888d717b431c413f846a16c40e040cd846a1f42016c47b0c9a0462004c00901f6379a004c009010203342358e95005a3a5c0ac84e51d323a445a88de70fb2277c0bb8962805b03343888e8b001202042358e95005a01741dc8de7096a27743ec85b123ba0ab409f8e9887670bd41b3413f896a01542d181e507563a443b98153076604fc7434711819a00b40a7814d239e3a5c748869b1d3d1c3e25a8f1a86d30d5c1b4460f805e100c2afc4690f161e24896916d0abd170602891ed045247a2162c5b5037907f60fe85828277046401340cd819a05646f380e9019a0b14028842f005a00241dc813b1f22168c1d487710e2e1704111822923263e522e0c7ef029a3c8209dcde701d200b40668f57058a014421780090772153490a8fa3096602044ee40cd9bce03a41628051085e00b402e80090b82183c7b6870f1f4616d48e781bd23ba3c8c9148223055a033438883b3027604240aa8ee88e1f00241f48f7d1bce03a41628051085e0ee42d4869507523e847d287710f1a1c3c3dd91971f3a1004234470f9bce0b14217805100120ee42d483a90ee21c5c0748f9f045203340a792288c1f0024016805d058a17041f48de701d2014421783b90b460ea43b8878d0e1e18cc0f284691eea3d947bb84010d223dbc7b987bb0c1d1c3e21780510b460ea43b8871701d216d48e781bd044603340f292208c1f10bc02885a307521dc438b80e903ca3dc411480cd029e48822e0cde701d210bc1dc85c1225615342da91cf037a088c3078f6d06c21cc2307c5a30d461c3c78d45c180a2379c21783a5031e0ee41f58f6b1f221a6434f85a30c663e647cb83a90b6a1ec43eb87710b823e543e782290c1d1cc679192290fde061c39887108ec312841d142c78ae217d2162c02d0012241c3b087a507060b141f581591ece1a6434f8f8923ee3e1a162cde70c6603ac016805d00120ee41f385b71c9e3a6c7b582c71eae3c8425681bd1f320b1411186910fde3e5c7cd870b0f1211a41ff84011f261eec2c986c3047a07f40fa85fc9d371a6434f8f9923a23e5a483c90708d63e02483c02d08d63b8c34b8f571f111fbe0268ee68f4b3e041f38f9088d700b4110c05d227100b60168e8f039e3a62027c2210fcd00b60168de701d2002404083b91eb6013c21780510b460ea43b8878d0f4a11ac483404f805a00247aa87ef07ce0f9474e8f53029a013a016c0c902a6053400480810772379c74d802d120d3a6e06481591d36073c7c84e9b819205340278e9b039e3df2773c16f01992d4634c869f16a23a7a74ecf5b1d3a3d62771d2311f013b86200916e920f02042178ee102b203a448389629dc33c8476dc0e917cb05bc4b147ef9eaa0f9c7ac47618ec20f9c5f247619efe0f947bd446b829e0534915404f9bce0024265838307d6017c3b08081009e488c235476188621fbc1db86970b663b82027c00901020ee46f3804f245211ae0748962809f379c074869d0d2e1a8c0278de70a9a16f4235878b0f1244b438587611db6054c8958f7324421f5c066822d1ee13b6e0278edb1dda3bbc0b787d7019a08b47754ee18b5e3ea2016cde7241a1dc43c683a5005a10bc77180e90f4b379c77087a49dc73c8c9148ee9096a042409e4ee189a6277274ec6a31ea13a6e0048de707ca3e0478f86970d3a03a40b78f891f0e1f5c7c2808112c53a4e25a89dc9ca716541d14e4f88620edc2d78f949c9316bc1db4cf98c963e2a5f4c52709492f961f48f7896a31f5c74e49cb8a52107a3f7c431076e16bc7cf47e9825a04623f3c02f23c11f5e3228f8a871f163c1c747a58b7a11aa2d2c4ff0ab100b62d285ab1f0100260048159005a487c74c44dd82ee2d52016c00923fe00b43f381591bce45ac217923b0fd100268ff802d001200d43f38de70fae1fbc7458e991d2e3a542d184b500aa0eac3b987a50a9a3a6c26e8e93090a1a5c3518e9d1d3e47ec74847ef8fae47fc01687e71bce1fbc7ab89cb085e2fa45a88ee1097e3e625a8cf2109663c9a4e5cf1f1efe393c0b78a628fdf379c3f492331dc2459a3f4cf1b03ca3c8a3ebd1ff005a002401a87e71bce1f5c0a987e91d163a1c74c8e8f1d2e3a542d28057096a15341d5876f0ee644b43d287611d363a4a3f4d1ff005a1f9c6f387e90fde3b843fd47ef9e32073c79147d78fae1fbc74847d7a3fe00b43f387d71bcd241e910922903a6488a3ebd16b24561f5c7708f1a8ff73e440e78f58805b379c01691ff239100b66f3802d24251f8e590813915ed1f0e02e80828ddb26d409c89ee805b379c8ff802d02aa1f0a016c6ed23761f9c6f391ff02b2) (ReplayFast.packedGroup 6 0x7dc0ba8480a52711c4268867f09261fe436b4481a45a12049498bb7252a2ee494d87dd0a560d042708bb10a3e2ecc238854109960d5433f86d70ffa1bd494e86d10ca6485294ec5f324da2eb294dcbb325331504866929786aa48a294ac4e1176248845d9529389c22ec45d989b924422ee2936c3f7175d48862a083550cfe441688291ec93730d0491e448182e626e4916848124da2edc2ad86dd06aa151c5dc83350a4a488435e526f8a52155a936c48124da49ba946c0a9251949be5dc83350a4a1af43f590cd21aa2eba936c4810a564a245d68baf0a46110c1fb85470c0643543fe87ff10021bd437d86fd086e2ecc33f84af242b16f4352448189022ee4329865b24da19649378b3ea1ab15141aa90d48903194c1a0852b247a4a243688bb7175a17345d7852308860fdc1aa85470c061b643fe87790dea102490a846f0902128c5d85291819a0b5a947c6050db14a360518026a51709c41525289815a17cc925528789fe1092942c79507ea123c941c38308414a063928170a4ff108493ec595074149ee3418346a4f31c043cc52778a8e429a93ac0ad020d49ce1fb8408a4e349b4329865924df2ec409987cf094d49b6293852b176219645dc526b899613845d98bb10a8204e434190ea96ab0cbc5aa4729869a150409c868302e20aec3a98728a47b14ac91e52698b320e7a933c5b103753b7e09c81251dbd1efe031823c8edf1efc3b752658d021b5c8e686a6a4c705d40b989b8a4c311e408c525f8366034411b525d8f321c0414a525b865a132c270815917662ec4083812508e2024c249816d24b31c8c3cc52538aae14cc8789221a4422eca91ec6dd247948be36e855aa45319fc36b516f8fd6446a883c545018a05c27a6c21717f3165c0d24b5585261d243f886bc83ef2fe40fb8b552412093c5c54bf985ea07dc5c682f705ea0b745aa81f717f13c5619c916a97f3187c2a3835509ba09ac2de868116a61b5c5c587ff03ea0d643a986fb05720aec35681a902722fde11c910f220e48bc8444b5583ee151c1aa833916aa3c741b6836f06b20b7417b8b8d09ba2d4c5c5c17716292d560fb8bf703ee2e2c17a82f7171a2d545c94bf78dbe2fc60bb8bf897172e2c5c94bed8cbe1aa25c5cb8b06720d9c1ab8b8d16ab151c85387fd0fda05dc8788b5497170ce41b38357171a2e2c5c9c17717f52e360bb8b8e97170ce41b3830b0a8e429c3fe87ed23da05dc5f690df16b304cc58cc6530549266e0d582b883ef266c0fb8b1896a709ac34081ab05721d4c3ff90a696332c6419c8f1d06de0bdc59bc55b09c2054434585ff16b22d4c59b90c696b32e4c5ac8bf717e21a0409c865f1e992c6619c8f1d06be1adc295912f0bd62e44914868106de156c17b815709c22d5c3458bef22de036c0928f1483ef05cc19c899b1e3a151c1aa833917161ff43ff87ed0ea61bec1b782dd05ee07dc29586cd0ca62c6459bc67f0d022e3258cc6a90996156a0fbc339166e1a040fb8b5904d60b8c8b582b903562c620fbc33903ed2cde5c990f1166d2e2e36c86d70c0a1a048b58af49337151c1aa86e10dc6494c17a82f724aa266c36c86d70c061a045c5499b8ffa1fb42a386e10dc6494c17a82f724aa0b7419c817303ee2d645c987ff0ea60d54340826b057604e45fb41f7866a149487886bf133617342e88b4f015a43dc10e8103020e07dc92bc07501b949565fe8b9116ae440485352538dc61b842a3833924a62ff41b3830b06ae2e4485387fd0fda437c87886530cb22d5c152813317dd494e904854706aa494c91f86d8a4a71b843fe87ed049e482419c8b1921be43c4329865915da2c44928d0c9249f04cc18582a4a49b0fdc21d524b81e61092924c5210ba2491e19a86bea48b04cc15252438b7a1a9a920c063004d48fe3028603161d3d962b58f6496a7196432d8b52a47b17ac897523b8fea1e5c2a752398d02473c85352378bda48ce056821ca463147488d522d82ee05d45da522b86a60d5450b522997fa2edc3c3c33b22d51cb62d983ae897b03142a2860d08761e0c3c386fd0dea1cb44008171097a1b6a3c2c785086d489e2a183f7243148961978661024a0a4c3a587490dfe1fc40b686c10126173410e52238c1a1b62910c67f220947a68f48436a43f1ff490ec7ed2235486636c8785087548561c192150b9a102290ac38322a6102c049821aa427024c0b6520d8d0219642a1834f23f71b5c8fbd10321bd47be28e86590d7947b632c90dea3d31e1436d51e1a2061af28e7c6a9239b1bec3ff51bf88e21b6c8cbc75b100545be5f5860d162d45ae1ac836ca2cf1354832515d86b208f2895d0c30e89434634286d6a187433485350b38a86429e1a790138d021b5a7d4c4fd09453e9e195851b013e3e6e092816c9f2f1a9c37d87f09f2b1e84401475f8ebe1fd27c4c59b03413e1e37d86ae9f0b3b1c0b78f449eff0ff42874f7b8fe61df42064f7982d63c3a7b8c21703f217d27b7c16b1df93d962bc85f49ea70bb45ab4f278086067a792c35502e21b5c09b867b05a93c8604f8a0c9e3f01a41d84f1d86ae0bd41b54f1b8072068a78cc06121a1043e087827c827f018c09f4eef810e041a775c06123de0512774c0651f1d0e3e246838e819b018c0664ee7807e068a727c59d1c9d10a621490b29dc7002c0d24e9f807a04d274ec59d008e))) (q (q (ReplayFast.packedGroup 6 0x2edc59f8ab90a560b745d98799176213842ab84fd175e4354301867f0ffe1bec0cb85bd2486194c25184a7008a46cc7cf90d31f451e6628f81250cbe134423884930f321c0496149778dba156c2708bb10a3e197c92d44dd856e28ac0fb8977167e2ee44e685290a4e13724e6cbb306aa488492984e1176125de0ba8a2a89bb2ae459f8bb9175a4ad45d842b7945607dc54b84dd056e0cec19b89770dc6273417a8b36939b28ac0fb8a97056e25dc77284dc92ef0cdc19d830506020c0c26e8b5717fa196c4e68acf12ee090c58b49cd866e2d5c19d82f506ca2e442ad84e102ae05445f785ff1dbe2fd24bbcbfd16ae43c43f5854724aa1c948668f2514be435a15bc1f714562a5c26e82b705ee25dc7728a4d219125de0fb8a2b152e137415b82f71dca090c56742b783ee28ac54b84dd12ee0adc371916b07663b942ad82dd02b2041405c8aa304862bb457a89cd16252a8e5598aa3159627361358728856f13745678f5316ae0cc40cb82b70dc2151c1d99254856f3c748b5855b17222c5c270834d035609ac5f78bf5024a04e414782b70e9e1d124bbca97145627340fb8a2b152e1374371916b171e05cc1218976971f05cc4c44b8b8a564ada58ac60103520d6411c4acd8c1a405226ecb8b159a0cdc26e8b9302ee43c43f583550a8e2fca566cb8b159a2e3c1ac817704862c525c7c3b306ce432416e84dd065605dc5fd8b8f0cb6151c135819722560a425c6c51722352e2e5668bf106760ecc36f836f22d60db417b834509ba2e2c5c6832b0a8e4b5296bc13f02092fce86686d70cfe2fca96ac1ef25354b4e01b8082a5a30cec3708f1ca2330d6488c52c7867644ba91fc33b0dc20db2867c54706aa1a148674a97945607dc9638259152d2b4637d86a6958f0cdc17b836a952f2b1c1278a96958f0d5491f8ad1257a2a8c32d90df0fd64acc563523f8c3e0cec370916b01b648fc96652cf80c606e2966c5bd2171435e1aa90d6a59713842ad52c98dca0dba963c25915991f963f286aea58b0bd48ce50d986a24362961c32b032e0bb414a52bf8b2e068a566c17715994af61ac90c8a56b0cc47d386610e461fdc95a52b78dc244ba950c5210d7d4a6e340826b0eba1b5a91ec67f24571f8486f50db8d52473436b50cf82721b6c534d0cf02e12996062872894bf02e486d4a4d86b22c5a51ec067037106862cb81a0945728f416e92b714ce48f452692bd147a4adc5338a5f14d248f4526851705ba14e41768a2b066e4a6c3fe87ed24550a0e141816c947b4b0c3f887490fd643340fb923d149a297c53492b714ce4afc53285391402429c51e83570666432451581970cb60a4417d92a0a5874adc533923d149a07dc5008a5f14d24afc53292c30a2e446c515833724554b0e28b833305ee0bd45158a3d04d6065c32d911b2583445c14852bf94020ccc3718ee505ee0bd45158a3d04d6065c32d82910e8a1d2486687f1256a297429485590a66429a95ecee514c94ade0fb92b694bf07dc500833114bd4ae636f836e94bf48f45268a5f03ee4ae295dc51309ae153a95cc6df14ce4ade12c8a00a55306842cd85970da1298617b836e94bf298491e8a4d06761b3c2f492a914ce285c52f85bd01b642e2954c7871499298691e8a5d14c21ff49548a65149a1b8419d8f1d147a0d3c340836d06b2285c36a8a5f8c1a297a954ca610ffa48f4526833b0766120451e4a6183ee280404f923d149a1de453086e10dbe299453385150baa11649544a618e3607dc500923d149a0cec1b792b70d9a14bc5308fa705ee28aa95bc1f7140248f4526833b06de1d1c32982dd1e3a0bdc51e8a2b04d6065c14852b58bb2148436052b3a19a442a958c52122c94ab617e820105214aa620683f714bd4a961fb840ca47b07dc12a8a00a44b134432c86a897ef11c426884c283ef2fdc0fb92a903ee2fdc956923d14d24a9432d8659145629842939224a54b29a495290dea55b07dc9568bf68fcb1c043f252af83663b2a956c26314cd4aae27091b4a47b2fdc0fb8341247a4aa60c18a648bc3179c2f08582a54f01ec0835225a44a29848f692a58fd6433453192a3869248a629f9228a5434a8436b522589c204cc91285570ffa13f494fc7ed094e4a7632990dea44b13842ab8a630a6619fc7cbc3490dad2fde0fb8a4d06723e5c53283b3147a0d3c29c85190d021b5c3fe87ed17ee299c91582f7244a28ac50b90f122d61b7c534522b86de0d9c36f830b14d2446c86f91ed253d2fde0fb8f9714ca293419c83b3147a14e45fb8359142e181491285bd253948961a782dd05ee2d4c5154bf783ee29347cb8a650c3e14e419c83b3147a0d3c34086d70ffe1bec3a987fd06ce432416e8a2b065a09ac2de82ff0572489435681ed0352134c5fb43b386ae0eca7cbc1f7149a0ce47cb8a690dc248f42958a670d9a194c9158f1d147948ae78a8a170c0a48ac34086d50ffe1bec1b782dd24854a8633f8a62a44b093c50b4f9783ee293429283391f2e299c3718ee51e3a0db416e82f70ab628f41868a2b09c209ac9128a609f2f149419c8f9724120d9c50b922b06160d5c3028a3d0d021b543fe87ed23da437c878929f94c2194c9228a2a9f2f0b7417a82f7147a28ac2de86810cb63e5c88d529d855a06ac1748fb724ce402294dce8b214e28f294acf950985120629c90a683ef) (ReplayFast.packedGroup 6 0x3ab404a4005877600bc234860f0f16001438480a08ecb10b464847059aca32940668d12871718ac2168468812b14340b384fb02d2322462d8d851aea00ac63583c706ea012c7a18765040e33f40c6915708420fbc6af88ff120a0254013804319a21c1489686ef023e0e2a3b2cc8918b636146ba8c6b1e86012c1e3802b0a1a059c27d816903b233f40c6915708420fbc6af8ac5120a009c021819b19a22d3c09280730eca0e2a7a1c16702d2100c6af91571dbf076467e4eada272318c62d81cd1a4535160f18d449c332b040bb89fe996b45042fb4c4b989e0efc6254c6398c6059c0b48e1922ae3ab41ec8cb49d5b314c1e88c4a9c33079c6204c6383ce318a677c3ef03ed33562bc85fc98d703e40768c8298c731ac631862919aa312c61a8c530fce100c07a87670f1a11a42188c39020e44722e0c08501c210d42e04c6b8052171c6358637039e311466cc5b10c2933560b3816922ae31060ed8c40999f171c8ca4cc78336085a661c16702d215fc7564b9390ae05d447747cd82ce05a48ef4029972600a464687cd1532317a5f6c0f5080625e254cc03702d633523e6c0290e87079c6d34427810a03840504029860e0c6410e8b9300521f3454c820b0a1a13ec213842518a6101407a8742884f2a6401d8037084e17960b58cc6884f13ec286803b084e00dc01c820b080e05ac6608ccf0c6203d456a897900fa2b140e183bb1986332c2d885e503792a6661a803917211f3670c87cd080a079c6c247cd8a1a13ec21280ed041601bc1838319043a1d0e0838978805333640f38c891b5613ec2868b9306320c3c54c823919b207640f38cef084e00a4183821d01da3b7c5f6820b12f21d0c89c8d528e87082c50186250f721f343a18f429ea705ac6684edf9abe16343dc8407078234ae3e5876b071933be0238cfc99b32e4c76f8cd9070634ac6774cd99dbe30d41058307063208745c9830f153208f466c86250a1a13ec0b4842718961ee420387cd14061d0c06a8f438446037c0ba82689dbf2e4c03d816906320c3c54c80d5047933666488c63006e3362677ccef008e00ec6204cef989600e46794a9999de2a6476f8c4103ce33f276fca9903b234ae0ed8c5a953333bc54c8b9198e6076c6444a9989f614345c9803b084e0c1c18c821d19de3b7c5c8803b153234ac6794a998076076c54c84071abd3b7e68281db1b5533be5c9804319de324466cc16b19b133be27d850d02d2059c8ab8427172600e41838319043a33bc61a8e1983ce3222677c20b19de34ae2038a99953218345694cef9896079c6af4cb587be355a5c8ccb51722323265ac207041634025fecbfd045208946954bfd8a1a140c27d8509193a2fce1138cb4975b059c0b48bf297272eb41838319043a059c0b48b930412082c5f98c7297272eb41838319043a143427d8b93084e2fb45f84bf3834606342b6802697e3059c0b4887b10fa009a5f6cbed080a100463e4bed9906101c6ab4b93860e0c6410e8b9302ce05a48ab8bb097672ecc0e181d918892ece67781cd18812ec65d881db039e33ba5d8ccfd0386348a5d7c177110d2eb61838319043a2e4c0b381691a4e2eb4013818d175d2eb61838319043a2e4c6938bad175f070c6804bad8ada068a5c9c50d02ce13ec0b4818f004e0dec2b68427172632345d681a31a012eb61bd8d63040e21f42018d88972713ec286837b084e2e4c27d850d06f6109c104887d175a31f42008c82975b0dec5d64b938ada0dec5c9820b10fa2eb620384051aad2e4e0d18c7290df059c0b4886f10da009a5c8c20918e51eae297833f0f551796309914e8bbf177c2f28582971f16542c984a296ff06440c7823696af14e428c86f4967f07ec11e4b1386f60dfc20f466b8a2a4a92332c6650cd6160a57ac5730ace19da576c181159705dc4af4ab9a05638a41e0905094d30f4c1e88e40945740d470c83df208d13762e483fc856f0d5453441f7856e28ac0fb922c847f445c14a423b847e0c3411d44838a2a48ec8b241f7856e28ac0fb84dd02ea2ae457685110a522eb42958bb90a4e2ec42ec809f06622b2c3f587f30fea1df437f816d175e15141fb87750906103a576c17515722bd45898aed04b22eda576c175245e2ee45768bb2962705d42708bb1176611c4291854106aa19fc36b87fd24da1bd257ac175175a2bd45dc8ab906622c4c9178175176e096455c4b1382ea0d545d98541099613845d8851f08e219fc36b87fd0ffe1c6c3c986f5224a1bec1fa926b16fe2c4c247921507062edc59bc5e9083d2c4e5d8851f0ca6197c59f833f04e20a9415186d1023604bc2cb816d0742024c2104af582ea2ecc55c8aed95964a643f54acf8a824a5a565c525066205d435e8acb223649c459f4acb82ea13848f68bb0956711c43ba4aa3817205c254bd2050471297e36b91cd05d62fb2526c67f17ed25de3ce87ed23d9137651582b709ba25dc179854702ea2ee45bf90a70ffa1ffc3f6912521be49ac938497789ba0adc51582f302ea2dfc340868b176604e44bb852b1766151c19f8baf149a1b742ad912f0f5649ac2f48bb1224a2eb428f847107ee13c2526cbaf176604e43408bb70b7a180c7a490cf1e3e10bc83649779e8605442ad86dd176e16f484444dd856e28ac0fb897709b9273633f847107ee146c8cb86d692ef05d459f926312ee)) (q (ReplayFast.packedGroup 6 0x142404a8c5724fa0dc42534c5f9a46345c68f87e3879207da21ac22d086a1f8c50d438b842a0e2a44cc8991ae9168e0b381690b45315e62f8c3f18c6315c54c8d1698c732b40e48c9c98bf140c28684fb0a12379c0c58c9b18af10bc76d4c539b32072468f4c3f9a3607246c24c3d897e2c8261cc3bd03ed2a666ba81c919ed00a60148d88922f0c641838169016202cc01f82188e870f041d4406d806a020a014c0291a02076c6d3402980523234286816709f605a401f87431a4e01b48ab841f2346245c07e8a98922f00a46468169007e059c036818d004e0df46bc87431a4e0c641878cb1046e318a036c06d187e33b2036cc3d1af2245c3a18d2706320c3c09b8c39196210bc11b80eb00da464261cc059187130fe3a18d2700b62a62036c319061e02e4217822500da08dc03b8b0e987b017c61ccc5f0e86314a48bc91718be0f7c6d34917922e017c62b8d7892f7056415249178052323401f818d02ce05a48ab802706fa358c1dd8d788e87245c02e874318bd245e48b816902ce06340148c8d007e009c1be8d79196210bc424856d0f9a06948ee81751d16238a48bc029191a05a401f8167031a009c1be8d790ada1f3406681a51b6e47742168e8b15a500a60498029196225ec48b8a99839a317a4bdcd2700c6013a48bc0291962024c61c48ff82ce05a447f402982ce05a461f8c5f0052349c48b842f1af20df402f8da712f6009c0c68c3c92f700e461e4917987e317c071850d09f6024c2128319060e245c02f805b1af233b454c8d6318d625ec10f915307d23a4c6ce4c6b80be35e403b81f718af0f146d34a9988060eec4e8807717c5245e61f8c5f0a1a13ec049842502ce05a462b8d630806245c54c4c5781260c640b3830702d2226c8ab8917043e027c43f4029987e317c049805d00512a6648c8a99004d30fe07180b90a1a13ec049842506320c1c0378c53009e0874080806b187e35e2629c1cd1a4d313e14d84a6988b13941d74c3f885e25ea61ec1c91a0130e602c8028986b002c06e4bf182ee293a5f6c06301b92f9629292468b4f01ac2d3497b92f6027c4e8404d878a0132382c705030605d44b44b91839a079c6914aed809e2bb461c8063169d2bb60278aed189e01a461f806b188a089418780b9063208dc5c84bad9896316a576c04f15da019c61f80b9105e314c080842f17c92e4605c882f01fe05bc4ac4aed95da315c1d280b9009e01b461a816b029630f2576c0b9105e013c07f8aed00ce2d3e62281cf18b52bb661f816f096a259a417c04f01ee03c40738c3500b231b240cc177105d205e404817510291d960ba89568e0b2bb44e145e583ee02562f28095077e0f546b845e59aa6357c1e48d5a812b02546ba45a38ada15bc0134095877a3662027c04f1b0a02542f2804f0b46079469f91db06e236446ca45a38b82013e04a85e5031e226c3b28b4f009e02861e283d11aa5013e5a787650bca013c2d881bd0446028407a8601012a063c44d81a9102e354c38285a300a2021421791ea902f05a40b385e5031e2064013804f019a028407a850d09f6025444d84210806040c40b4819969e1d9431985e5012a063c44d804f019a028407a80391032100c3f387670f1a11a40ed8c9b085e33da5a7c7650bca02540c780a102ce05a41be8027007200dc0ed816b1981206601c8bf08ecb179428684fb012a063c44d8421009e033405080f502ce05a46af84030eca0df401380371ea51d96656889b1abe059c0b48d75077610bc48c8be313a201f401340a19912179402780cd18da03ac04a818f02ce05a40508039004e0df4640842f02062062050c1db18e5013e04a85e5031e059c0b4804f1b0a02841be8027007217060ed8de68143013c6c28d8d012a17940c7889b1aae320c0b48d6d077e1704654890501a9013e04a85e5031e226c014816702d2013c2cb8039034a1f3401391dd06fa3a2c3b28b4f080602845694b4f86fa2d3c569c84902ea238a3b2c50d09f61084422817511b9013e04a85e5009e143427d818f113610840148319060e085c3b28ad30b6e2e445f88bed00fa453a569c50d09f610845d68ad317e2100c5c84bf19abe076c6794bad81422d3c2018bed00fa2b141dd83d11ae92d3e6a9842d1ac91d960b38169004e2fc42b6857b0bfa17e4440863d08821b74444404f83fe0e2c0278c6a871700e45d6404f831e226c3b2804f07a232241038cfc809f063c0279139169d013e44d8765172203d4103840319fa3414027838a98ef0eec0fb4c6b9906081c6f347658eca31f2002c40300092ff60bb88f2969f143428184fb0a123204103818a9137059c0b4837b0076009a44cc3bb1abd1d961038cf28bcb2ec43b280950052143418c8167061e13ec0b4818d22ae00e421087cd004e2d3c2f2823718d603d444c8bfd2362187c44d8d23193a344c1e2842f00a2183a44dc225039e32b244cc8991136100c2178ca498d731dc6368c63885e089444d45e58eca05a40b391570a1a13ec210818d012a00e40138b4f0052179463e83bb223a241604081f68bcb05a40b3818d0072009c8ab8597120a344c01c8c63034a0a6c2f24c63839634da482c0f508060eec40b808112092d3e1be8095060e0c3c6408d53080621140b58175199623740a9836691ff063401c80268ecb346c0e78d8481431d94640409598c6) (q (ReplayFast.packedGroup 6 0x49ae19c836c84571a0411546c98bd21b228a0c3052281499632b865d0ac9498e092865f052548163299204a4b70c0c16a525588e21242929c2e716751be61a78685234e2b4a090c11d02421be265ac5931969491e10b92198b2e4862920c1b3046d48b613b831ea447050493052198072069290ac7eb21e148160ca8290a40743c48819228a3fb1e9410d50ffa1fe1c9a8f5c5670ce5477e29291d7a43e49da3d2c0470f4946ce38e829296ab14945aa51b1843a08648d1c03f13bd464600f80110161463e70086eaa2cb00fc01e82a09adb1a046b651458cda04cc8a2913ca2af0d6454c510b8692442a66cc5c719b1451640b82a6a28308f411c8063234144f619f866d0a5e1b4289cd11100720a8289bc337233944ae1c9913ca23b164c2fb51178322063c11c511185423a640d1473b8e760832875c0592341434634286daa1871ad48c750058ae217da801c54321853d4e01e803f054d3d0e11e82371dcf16c48ee4edf8c8a44443384edb9f2a1302756ce991dce0a8274ec7eb23dd3a66150859b05493a4e19991ee9c0314c42f486d09beb433461e422b869643343a7822b0eb12b5e36d860d15ad3746296841e9b9f1a0c23884d10272130a6dbc5b50d1136c637f88029b5737cc6f081df1bf5369e28384f9094936762a192189b33016402e82369b2b050c9574d9187463a4402082169b1b15d42bd86149b13078c0f381cd1f6d36160e58df49af3180c5e54d719c82076c6f84d6d8cfe2e926b2c34f2565358e1df8e1a9abf09c4168429b8536085a6adc7eb219a2b4a624cc4903ca31726abc671054535466a88db503be343223ec47d0a1d354e1a992289a8b3ef470081dd1ec534fe02e82c49a7708f411b85b11a6f01748ee419d8bce0672693c521080a1afa691c3290d79347e0fa833f0bd61b4414e8218845708ac36a4d1b82660a9a68bc5ed04351b3e2f486ce9a2717b410c4d0f8a86488a682c0410949340602c806102b933860c98ce099fb13cc9434b1986162c6267bc059010533ce0b2815f00b6020a115c2fd04560ae2676c16704e6438a674c4cb02c50276958875f0139339e88490de99cb19c41524c9d8a5a32724a3c3930845027629085d9013907f61898305063207f24a2c945128e160a670c273004d337e2968393191a128a66ec3f71795334611c8cc10479332e02083f283fb43e40fe831e9983018c8ee4cb18ad64442656c041074532a63258582994b0fcc90183ea994301740dc4c9d8726107a64dc3931923138c254409d813a11149524c8d8a0a107a644c5d12541320e0fa872099031c440d1803907e5067619e819d18fb07d410c4c738c22184c2c14c5f869e4992307c3bb0c1d0136075804c98b70cac9564c4b8a564a22266c353251d0e2e29a84cc814302841c54c3f80c630fa335c4410cd51c263848c4a81df0f1c077447586f211d21fcc37707f130f62a38c3c95a70d3c569438f80660e3a3d7c0550f5d315e80286910d321a5c80141a78b2e069a3b0c5990ec11c46023871097170cec5c54c53808e46ca620d1530832085a61ec3550dad2bb619f81330cda0a92569c53f21a11556294855495331b7c89b44cd899a43aa47fc239047a021c9204417865247ba208c5f30d9d069e01f8215034d0afe20884170a1d0af615f82fb05791efe2cb821303451d8602287608e8701742da8e9c8e2f37440e18dce810b059c0b480848e1b164c8eb4709879a0f646a947078c062bda377c0610289158e03080dc884f05d45e042e5815a17d2050c0a11ada0efc6ab429b8bda02c2042c18d007e009a039c00b223901ae014802b80e62e440428817009e01ac0398085102e013c47f8b9100c6019c18c830f03ce35d46748cad053600ac3df823d1b5636c41148c3c853735d42178d84810b079c76f407385ca2bb462d8817188100ae2e383150a122e442d888ff1d32079c0ec8d75195a33a467e8375009603942cb8817009e322400d800b005602148ca81a503460a6c14e81ff19a2194408491fd0446032c38687170e121bbc3b88707084e158c3a1807307fe357c1dc915291ff079c6a24817807e205a3dfc319061e47f43df91da913316fc0fb45e59aea0f046af438b91323612172c8ff06320c3c2f2838b00b2017411b807505ca337c6508d0f01ce05bc112895885cb0e2c03a88ff062a0c3c2f2805d05a20164183836718ae2a640b780e712be0b944ae4a998396327240bc597042a068a1c5c04f006a0e2c0b38169102e009c0c78bb0902f0c3c47f830706ce0df454c8817010207dc6298c5f074e2b4a636c1751091317e62f885497fb05d45fe4c5f82ea23b2629c8ff18be34ea2f2c16702d2016c027803507162ec40c7889b004e0df40a785e507d6314a2f2c14f01021792635c83f0306216a631c17310b5317e286850309f6142402781d70716062a62bc1cb19b923fe0ac8c6311fe063c44d8c57228a179262bc18f02ce05a4040807f0f9a009c8ee82f5102e2a660b9817f107d23fe6318a9906fa23fc5d84c53810607dc01d80949533318c54c8c3fa23a03f40274a9998c605340ac8a990102059c0b483eb22ae002462b8cdd039233a254cc15918c6059c0b48c5f03ee02548ab80091532314c1e18c3e98c705340ac807900be07dc6318ce519ce0f0c6704c6382b201e402c805d00be01d4005815309f6) (ReplayFast.packedGroup 6 0x1ad4217861d046a30ea9d0c6b323e94e7e359939d8b661a1a9cdcd690d3a35729ccc69108514e5e6bf86911b014b5635986b1053a4b529cac5af1aed4e4e1e98d86a72335dc1e38d86a71f334c0b58c8aa71b1acc34342b78a8e0ada9c5c6b50a160c7428084f91ad635541be9172a7131a7c6c953878b3a1acc3589386a6e71ac434893731a9a12749894407880e0e329c3c49d0ce14e161e683d91aa92be633f8af8918f19fc463538386120c4435883670dcd4e069c08d5d07a2360a6a1cd43079234f29c0c3d507b635629bfcd6b0d3234e24e1cacb25ee25a40ba89c2a6fb353c72b537ba6f60f141e88d54a6f735bc1df8d58a6f3365c34c8d409caf395c6a15377a6ee0efc1e48d5ca6ef35cc1ea8d54a6eb0f146c14af39a4a0c6c18882391b5a089c6a3830906220d9c1b08af2a6e71a6434b8d42a6cb159c34351a38b5a18728cdc6b50d6606341bd859d0b05353e35186971a9d395e34c8da4878335dc6b083c118b92d4619d93648b23082472b43ad80ba2d420c4c18913ee17644eb41898baa174c4ec405580aa12fc1d64001877610042c683a900020e32018c0310b2206226a2c29d234507466a281d1038a37c2695c5ab23351ee6203802f1a561ee29b8c3a7179d4dbe6f38ffb1def0a3477b536d8ffa1fb45f2536ba2063e5a974d2e916f12b7e56f85d9180d01b698b806ca6d301740de536786761b2a9b2c6e10d99449e292854f224e437a964c2f72591491613882f324894d8e3f08d22a6c30ce41d9535f86761b7c367535d832e379a9adc54b26b31bac208475d83de1d74266535786aa05c2771c67f098d06ee0dd81b90ace3b8a6e7c5411b9d0136028804ca60f0d3498352978a724a5a687c3531a1d194613d8650a6ab01a47245117863201ac2e6830704393c962a38f2491ff445c47f52938a7e4a4a94dc34f253512f61aa84bc8abf0eec2af4a5f8692297a9a9c1db03863f12952c1672549384670883d11c694d461518e45054136162a58d84a63f0c0416a4fb195a628ea701c183263d372e00a800b016936165fe8183107d078e0f18fb1039a380a0f1c1e31b0903962cc83a281c3039407080eb1b954d3e1ae831e81f303e407a8dc6a62f005400580ae8b6f16dc2c14cad883632b26ebd317269e03e46eb534fa62e3afa9a6c30b06020a8a9a5c1c303b237da985c18d26154d2627183f0a68f06d434353459e1605ac73a5343801e09cc09691108fd311e43f4534188f20512333c2750ccd4cfe1ec9028a64f17ac89e4c499892078c0f38d46a617064410c4261a6160984993533d8b2e17f299dce4f08454ce696782c50e054cde10482071ced4cd623d8ce48de3454c1cd86f10b320a9a8e1c593238617f27a3c6831e8d4cce26984d715014bee19f86650da137ce07d92fa9b13362499981cf03ca37ca999cd891bf6072c70453318a62107a23ec27308f933562b58cd488fb0c5c13a847ca65f1294253866f073d4cb68b280b4a65702ac01347e984e61fa2994c5971e354c260bb818326110a7e8a9829ea64f255c12a930a8ccf199c23b53258e220a7e252829f09454c8e19e82a4a6431e4c247531f82ee20ea956c14125594c768279079079a389a5f8c18317e14c562ca839a995b1654656499b84e60aa2177c2ef13354c3674c930c8277054c0a6813a9ea326fc32c89c69bf3017c5a84dab813207a604f896083bb00e467b41d583ba07a40ea81c903c236aa0f4c1dd03d2074c6d541d59bc607547a841dd9bf24c540e281dd1b554c567db81c71c1137e67b68f5b03a237aa6f4d3151bd207240f08df89bd337a40ea8f58a62b3e4471a81c71f9509461289314a63709cc09481189abf01840318d5e959706040c18acaa633017c082531781ca03ac713531593fe2854123895ea62715cc2b386709aaf06340c98d56a62316fc357530fa6220984987531192b2092c4af530f849a28526abc5810ade355a986ca15048627fa128d30d13f209444ab530d848a096c4ac530b93fe095c4af499b85d228ea1a5c34b13354c262698a549d33092c12a89f88c8b0a943228ce59d323392983c541027205c2982c24f04b22a725a9c2e116a5068638881a1260719e42114b558cb62d52980d1030d7d4bfe13592e0a5cf065c7b952d58b3619ca377c6ef25aa2dea377c65b25cd034e06986eea5fb1a7c84552fb81ee03c46e540d3803a005c0694ca9a1de32a4287443b8a8602fc21d4f9b865a147c7cd52e383723284033815aa2df4b8c8b752f982fe2f8297bc17f02e6295a97ac5bd25e7473435652f182e62882977c2f506dd4bb609c86f8a5d70b841a98b52a1a30d3c86852e9832e2b9a973c65916dd0a4e1918292868f04dc1a352e586521afa971c32f045545ce2d99172a51f159c94752e183de0cac17f52df8a42446a21dc60d08751b0619786c0a38f15cc8e34f69a21a3da2208c34108214b761a0831ea5b7165c2fa52d9803e006406952b38b9a4aca96ac65f185119263248672a56f0d042f991b121e94ace8d886caa4a74acc9298b48a5670bac1718b84a55f09ac148465188f61942956c47b02314a96359827b063d4a862bb857d0c294a6600e800f01614a5e29f85431831434629f90d0845709ac1155109a21248c2947c5690c3910ee1fb8445087546ce09291b2a513180c5915271806a02c2936c27705a9))))) (q (q (q (ReplayFast.packedGroup 6 0x444c1138b1c81d700e430082b106360c441d68cf71a32329c120822d161e262405e8a1681c7088c11385a7188d032e7ab8371272d015e6b4938a800700046b78d87000600046b78d8706fa1ad4285831d0a0213e40c6859b22e64b549bc40058d6a1ac499e40039b261a449cf8d96800300046c380031b26079c0f281cf18aa350468e8f57230d000e0f381e518aa0dc46a040019a72000420084030006369c6d44003800a34e400084010806000c02b88170c6e326202bcd39000210046a681e5039e35246948f5706e210a43488dba8007313c0178da9080e000a000c005189e0e941588001005e015c6d48003019a18c46928be703960fac1f781591a8d015e6278001005e00141d282b106360c2400184070126087402b8039221a068a02bcd4d07de18b45f340038d6a0c6c188861501b616c411b4001800a0ac430f80570002205c64580e3080e31ba000c0570c3e001469c83a5056211b46d48c8b000232bc0668d25039a072c62e8d4701fa3ab40ee40018b1a014421780eb08d2157c3c5878900061f1c896916d0e160004065856104861772236c00500ae187c158840701c6248c0f381e51876328c7ab8371197a1a4465d4407874a0334203803f039e079c0f28c471a22016407e90ac880f073c63c40e3885e370c3b8878d01d211a202bc0571a72187c0718093000a0ac407a863f080e079c3f381e5039e1d9c3c6846908da152c3478589019a16c49d18ca31a6e00e417893728b13024c1888c47007243249b944078d6636a4657858d080e03343b18d2522da34ac33f8f8b1b65015e0028637189e165c00285891a6a073469a81cf18ba0ac40e781cb1a8e0dc43dd8daf1ab2334c02b8db281c7014421780e30c1d248e65781cf193d162635980cd199e24642178cbe800b00142c48c651b5a07940e78d4b1a5a0dc47ab93ae8b13079c6d6446581fa46921c6c0fd234100166278d39074a10b400282b11ad600bc6d4862717d60fbc1f581e502b23522017c6b50d624b6a002cc4f1a720e9421682b10d6a1acc27c86b10a0e063430f8639102e165c2fe81ff0c7a001401785e1121224641f7840303ca31ec3dd83710956335c64a848d124500be69c842d102e313c35a86b10b2e17f40ff8005005e100c0f281e7039e31ec61b8c7906e216d464a8691192d00be69c842d102e313c35a86b10b2e17f40ff80050b120e941588be307de00bc01c838d034a44b42324005991603d4002402f8b2e205c019802f18e2369c3dd81e518f5119621682b106221ac43c584650a96432437451858c5624ba6b5c4010c46300269ccd6103ca079c0e78d39189a345402e91db1ad542b60418ead82b20faa6e1c051085e486a6b5cd691ad5369e40b8c8a880f00bc2034cd78802100c66b881718e1186634e86189a9b079c63046198d463532219c4b31a650e3e7a18ca0836310cc3ba40579ac20e3c3b1861922da4e342d085b50b5a34946d68057215a1a2c156860d036133ae2cd8cea8f77010c3dd4d5d8d2233ac6d14d599b6a1a446e14ceb8d661ac474b8da70ce1313e28584f90842205c20f42b199d6313c158939118b9350e0b58cd299d70ac46278c5899934e1462883bf189931668c28c55079a35ba627c2b1189e1e9462c937b1aed316662787a505624dec6644c4f98b201d41588c4f26f6316402c805d00b633aa627cc5900ba0e0c6278d591a3a0f0c69081591a85356662c80750706016402e805b19d6074c6ac4c4f856235dc62c82b100ba34640e98d3d02b2313a6a1c309062e348468a81551a8535661848317189e05640aa8d391a8746ec1524c4f85620ee427c850726ee350c7278371189d33ae188831b046e32bc6758d5905ee05bc9874d599a4a072c6a34c59856231641bd8d55a6f635dc664cd610776361a62cc309062e31646ac93a50f4931661dc80390106316400e82b106120c5c0c68d5502aa0564664928d1d5a067a664c03907720ac4285831b010631646aa815902aa053c1888091019e4dcc99c8d5d19920eec68c81cb1a79332663f816b199135766a081cb1a39316601c83170a0e06340138c591ab30ac46ac8d5d1ade0f246c34d5d87b60f0c6bb4d599ae64dd46cd4d559aaa35646b983bb1b0535661e783bd1add35566aa8d59078635729b9c31b0612067c0d28597043931660a7815502310ac61dc82b126e631649c793b5270205647c6937ea76b0ee4158937318b24e3c1be86b50a160c74184850109f20c5c283818d0b3a1e948bc85b722e604cc9d284a706e23b441ed93b3839e34829d2d1bb27494e3e6fc8d610e2216743d2917922a604cc056938ea6e70ac49b98d61276306342ce85b7273b0734692537385620f7c9ce919b27621a64348937325aa364a9d8c50106fa063427c86b50a160c742ce91731b2d4e763598d69273a35aa6b4c6990d2234e496a8d68a75f36fc3488dbca75b170c31085dc98b306341588c4d0b3a14041be84f90d6a142c18e917318d2317462a83b91c9e0f6c62c93ab893a4ea63488c6685630ac41ec83b907a247fc62a53a7839e311a9d2c15512f54e4e9cf8c6885630ee49c98c5d00be1fbc1584af384522a7a158d39318ba0df435a850b0d660c74280831109f20c5c0c685b722e6160c6d985af1b0e0f3c6cd814f02b233ac16a8d4705622bca2dbc6b50d660df42db53a38b62) (ReplayFast.packedGroup 6 0xc7626a84d915010ac62529269094d09067f9869b20d908b68a980ad0e2108862298bf081df03bc110822d07b63cf40b78ebc845b3cec0b78eba84430f0c1e28f8481df03bc0b78ec11d7e0f2475c40ef9e823ce41e48f3e81d744a42a740e38a4e155a025c36f06ce0cec372402f83ae3fda002cbfd18d5000e2958b50800300140018d8300021e940178d41053a364c34e8d86805f1a8c6c340058006361c00280031a824e249c38000800b000c000919b0f4a0a7400285b52312000c6c34005800634740e78d86800700043d28309062e0014001802f2376127c4bd402f809600048cd802f01c616d407a40e3809600bc6a7804b1cae00be00180050002167427c850706e200ba001c0010b3a00148bc917b2336000c2da871100963a4435a837b0d664654235863301c603ac61280ef1b4207946a583710f7636f42448cda81df00042ce800522f245ec8cd80030b6a012c071842d1ae61a5c6c040eb83ca03ac2168d3d1ae6360425b814d19c503ae6be8dbf09663682071c04b00021674002917b1d22466c00185b50d6a0dec35991950c661c442358c1b182a1e9407181b5173a1a142688da481c73284592824b1d162f32001c0010e22012c748800308d618cc2ce800522f245ec0e780f51a32348469683710f7610b469882411989000e000859d000a45ec02593b300021674025800301d603bc74b87bb0c31000e000859d000a45e48cd85ad1d22012c00187110d661ac433880e281d700042ce804b0d661ac4244867101d503d60e781e51a2103be0e78cc481d7073c69840e38d3a36ec2f68633184a073c2198d188097000c000859d1b52205c645804b0f76350a025c0050002012c1f48d9b2336038c6a3404b800a00048cd87a51c9e012c0998309062e0a948dd8d471b36038e0e58d250b6a1a6c6d9404b8002393c8a980050b3a141c1b887bb02b247c2002c001000a012c07193b11aed038e0f3804b80021e94624829d000a314463380e318b90016000859d00961ad41bd86b3000a465407580031b5236b440b80ef191503ae0f3804b874a1ad4000837b0d6616740029195233616d4001871118c231746328c69102e18cc2168c3701ea012c2f691531d224eac1f8404b820e2782002c005273a3172002c1e7274d000e001800518ba4e9c001800518ba000438885cd06360c2410e919b0b6a31a46248d452751001600087110b9a0c6c184821d233608b402585b101d600146bb40eb8096000438885cd06360c2410e8221233616c4075842f124503ae000919b009616b42d887110b9a0c6c184821d0562088407580ad0102454a075c311063608dc184850109f20c5c0fb83e90aae0c7416d80fb01d626344ee81ab0d0a34ca18ec14d06ce270a075caf7049a26ba025c0010e22173418d8309043a0c44025863901d6088411e80cb164a0c7412689e0863b0ac40408bea81d7000438885cd06360c2410e822d01d635f2116c0010e220f946fc80ad22a503ae2e6863900960004388831b061208742ce84f90a0e03ac1f283e91aee35cc11681e51a7a0dc43dd8d7f199a129c120c489182908b600080eb07ca10c4653822180b20e32075c0010e22454c0568df901d5032e217842d196d000e001806f0b9a00040f393b107e200042ce850b09f2141c8a98e4f084a31246a287bb23e100be3dd84a6800700048cd80030b6200ba025c62d0c4636b2001c00100060f8c03785cd2336168438882b106360c2410e86390c62079c0e68d250b6a31246a28d771b5e36b46d983750096162c21685c30c820ea4495876e80070ac40fb400180024754001802f83ce4e72000c0011aee079c001c001000631440008d77005e001202bc431194d00be0008d77005e079469e402f8002032a002c1cf1a31000e0c680570006001463085970b6e4e9a002c22106fa313c359818d19d608b434e86971b76370401780050b661782116c37d0d6a142c18e850109f206346cf8da30b2e1a448b98da484430ac41d6400380ae0df40018c4f05621ad418d86b3062206346d48d6118ba205c2cb8c8b0b6e160c2018d250b5e03d46d68239044e2c34040898a80af0df40018c4f05621ad435984f90a0e063402b822d044235846d684010b5e160c2cd8daf075a366c25184851b36140427c85570a9a3012110c2b10442359c12083ad87ce07da120c18d0d661ad41be85af0b06166c9cd42218442000c200837d189e0ac435a86b3031a09042d785830b36073c69883ad0d3a34821d6cd3109f2141c1f38155198a12ac3e24241839e34b2116c05706fa1ad4359818d18ba31942d785830b36319c071c6912725015e0018057189a100462e86230c021734627831b0622038c31c8b1d075a08e4624806523b64b549d48c6880af000c31186010b9a313c1588039045a161c31c824108021ee45f383e7075a119402b8c870b361a7464a43ad8c020c6c188823d0b4e2c7411489228483188c300831b06220904232823d0b4e073c68a42418b9a0c6c184821d18fe10141058ad480af00040c680570072068c0ff850106fa063427c86b50a160c748b98587000610049d687cb0ed61f9c7708c9700661a5c6ae815518e108b600186230b9a35842008d610c02313c15884f90a0e18e45f383e71b3608b42cd8daf09461214603422d8562313c5f38601062206342db8c811a4a)) (q (ReplayFast.packedGroup 6 0x17760ec81c303b637ea2d0c5dd1b1a00141c085a10dc615ec2ba856d0c3a3c542fe863e8bbb363400283810b421b8c2bd8575067624da2d0c845000a0e0434e857506fa15fc1bd84e109ca23b434385a111b219fc2ee9026908b211400283810d3a13940fb837d06f622dc05081591012101c9bd8d86908b00141c0869d09ca2112427c32702ea213c8f7886a92ab006c02790ef06120c6c0008216908b07dc636843f02ea2112404c3611ffd00160028808837f0ce40df40058aea15ec30e800512aa36144c4d2bd03ee162c2b68013034a379c45b897b82b200ba4aac37d06f61e2a2d0c5a111b1253e17a9208800b0014220894582ee2122002c00502ee211249ecff71fce0efc7f74369866e0da249bd16b0c39248e7d281cf1ec520d60d18de6800b36341bf837b08ca248c6e8842302ee024c2a5857b0aea187400292bd10d6213c41a91091f3524ae98090d69247363431b85cd08ca248c494c17710d5248e5f281771b0a1fac1b782f5219a120441c486391f205d443149218f1607da448c891124242fc34a900e92431a4434f901a91234064863869921791c2e38589551122175449047099e3a1a2a2f2c7090bc9231e34088c6923f000410c491d86fa0dec81a905b077e422a48cca69145506fe2db81bf241117962f28bac878333241e0491180020c6c1848218901305dc40448f384e244422c4c8ed0b122362404c181101122de1be837b116e2ae41df88dd879a383a45bc37d06f64074244905091470204082402f83b600ba43ec54f243a1ed242dcfad03863f823b3c76711b90e063b1838111e51f2e22183f71ef51ec600087b08ec70d7c00245618a3e197c8764469868217ac36544658a621d8a1c0c91108d20df41bd838102a6055c3e543818ac221f442d88b708ca15d42b6801b002606940de838111463bcc0e18eec914715b42bf86730cee14bc444c6df0bd64b1a2b0c87d11110e061bd83810ca6196c32f894f0ac224da444c8890486228a234c469129e4ae4488c57f0ada15d42bd894510fa093c451446990b622dc292887d1146446c3f590cd08d121f643e885b116e1194488894f0cb643c43f887491e2a4b0c444491190fa1e1a466c5eb18f921f643e856d0026216c0d288b7065a1194466894f0a4a196c87887f10fea1d2437f92c302da22240499180919b22dc176856d002606942bd85750afe1b7c4a285bd05ea48247b68197111121f62b6801310b6069445b84650af615d400d857f119a477413582e10d121a045aa894f0dbe25142de8fd703863e8a42dc3370766006c2ba92bd037a228c17b857f119a06ac34482e90d023eea40fc6e506d91f9e36f87aa8f97162c1f6891086d30bc41b44789866e1e22232c46500091f1e8e78f968f1702041f7460f867e0a922b0c52f09551196232860f0f1615823e2c67f0f1b440461e4561929e15b4009857f0ac20ecc7458339116e19cc0d288890cb60bb497345618aea006c2bf88cd0d12477434082e90ac23eec95e81ab11451e2e4a785750ada006c009857f02b20bdc17a88b70ce623348ee81a50cb6161c344868103b2391a2c3cf5f039a37b2232c4650c1e15d42b6801b002615fc19d86df22ae3c7445188cd038229841b781a50d1205640d586811ec207646ff4561929e15b42bf88b70ce6196c171901688cb1194631881e88cb158448e857f0ada15d42bd89450c1e132c08d8587126e049445b82f7257a228c30b86050f160204232893d02b61334238867f026e4a523c5c57f0ada15d42bd894506f624441c285bb2081161e2bf856d0aea15ec4a2860f09c6244449e868708aa16ec33f90888ac315844a7857f0ada15d42bd89450c1e0df43c588b7024a24dc2718911127a16ec343867f0b0e41b23c5c78b111215fc2b685750af6251495e824911451e2e1bf837b0be602b4890456182361adc2b0878d126e049445b82f7066e1adc2bf878a8f1b15b42bf837b070214b425592c90ce5158635b857f0ada15d42bd89450c1e24742fa85610f1a24dc27189110b761154841478d8d6e15fc08d847f024a22dc17b83370f1743241858ce48c1f00143c5885b023615b42bf837b0c1e09fc09289370ce612a2307c58b122222dc17b860e8f17046c3c58937024a162c488885b0f1a183e30787b9810205923c6c8b705ee00123c5c37b070214bc252478984e20bc415247718ee206046314771903e05dc404476fa19a43f23b5d15f0a9d1d9e22088e28ec70dfc1bd8b3688670df41bd84328e171c2c48f85d911191c2e2e885d310f91a762c5837d06f60fac0fb464184d64bb2316c1db03863f2a30cc65f1e21183e0b9881e8bbb162447645b786b2460a2d3ce6b02d63bfa2c5c5b70b4e162a2e1c3611fc916de2c583cf07aa0ef41be90508b4f0df41bd85a720420f6c80e45a787920f0c81545a191ba0e14473459d9ef239fa2c5c37d0b1641741be858b06f6407c1e8904e8b170dec2c5458d840e3a022c5c58b20520efc83c458b878a0eec81b40558b5201522c4c3a711c5161e1d389288ac315ec2ba856d0afe251448e85d1129d157e2948b1289130f646b1446da19a343a234cd0f125111962a18928886702041f644078aa6154487743e787ce246422c892e87cf1104226891e872312341c843e3806a332a1d6ca7302ea2f0a1d4c5670ae217e21c6c66d2489) (ReplayFast.packedGroup 6 0x8240d883b3038612b469240298c721a740148691153e2c942bd8209086232ca348c50b0a0213e4283822517e500a60148d8f15e632aa2c4c31b06223ba431c82390d22162434ec6330c5e362a348c0fd1009162628584f9084a162456a8a9f044e36e46c784051925062e000850b0a0213e42838de719fe1a740c581f707b633ec9cf91bb1a161a44684469d8002379c2fbc3c503ed16862d085c18b82076c2d0c00119fe079c62140298052362a2c4c0010b42162468145a18412081c647459f80020c6c18482170832231a09dc0010b3e33fc09d85a10b83076462e45a186360c24000821719fe16842c5c1c31a4904ee2cf8d611b0e04ec1e983cf18ba05646cd413b8002167c67f858b0aea076462e8159000233fc0ec8c5d038634940a98cd300ba063c6b0831b062213e42838d9b094a121c5648259040e090c2e08c8b162218dc09d823c8b83366c35a84f90d62141c2fb911d171e36bc2428bee8b3f00042e085f90b3d04ee0028035062e141c043813a8bf30f440fb45f58002073c0ed8cf08b43001401a83170a0e063c0a9805d0f86053408c928c8b3f00040ed8cf48b1700042c58cf503b635822c5c4f90a16107c000858b0b42167c2fa85c1000a17d431780010d6a1acc20083d117ce076c48086391a12160c2d686911a1517d6002800106360c2410c86b50d6633fc6c38209080218c45628ad510f60eec31c93950b0516862c584f90a16107c2d0865300020c6c184821905ba33fc6c38209080218c45628ad5079e18e435786010fba433486b8a028b4313e4285841f00020c6c18482190b420f442e045a18002076c6f38401158a079c12b8c43120a27222c5c0011a06076c6d44589841631d22bfc57f0c1a180c597457f9642181460d457b8002341c1048db88aeb36d400081db1a19157e002835b03ea09c41198ced02d2445c8b280271abe4902232c313060a0a820d8c1b108673864213c1751415101e8e48de687030014052932a86fb00142cb8cce810b0014042804e85870594161815c86f72fc42138a70836305dc0c189fe81430bcc48340138cfe297a002c4650d3a138421983810362004c0fb886318da180c88584490ffa1fb442786b10d3a00141be837b212e028420344658ec606c21c0c1b1070205d442a438188ca0e042ba857f0d0e06c41a4867f24521ff43f68c6d0d3a13840d889370dba213a232c183036110ce0d885f50ec506c62bd855f0866004c2bd88ed11c617d41c085750afe132c271868711ce19fc0d88767089a24dc47c84650dd115ee00988d90b16132c2bd838109c223b4473853f0cfe11c441f8c3d0ffe44942c484c08af7004c46c857506fa15fc47686870cfe238c2c4844720b115b63ca877a836314fc23885130a9e1ecc866879b0da606c4260455f802620540b9883e8a231eac99386ea899b117c3b584cc85e30cd40b641c18b7a42da012c35705e1008629c84cc80370d64889401380260ce400285750766006c1ac81f519a1006e012838100260ce41d981c10036008406e89450aea15fc3448005103205dc41c860d0d023b520e0c01b0aea07042bf8689000a20640bb883910921a0430682251fb510863b58480883b180c0cc42f185e21c0a064c0c907cf075c0ed81c31f6d0f061a9875c861f134c89340578cb6449a009c37d06f6004c3c580250ee1004e02b8013122600941c080050aea15fc484844d0c061a1c486867f2129004e02b8013061e22da009c0570b1615b400981a3061e0f9a017c02f1bcd0c3e0128381088e117c4974057800a18e4012838103ee015c223830e86ff0d5c92d83b280af173403581f70b16132c012838107824d7c02b837f083a43bc29989290a2e48ec5f2437f83ee162c265802507020f049af837f06f6108428885390a9e1ecc3da90cd0fda2f944998d0f131222a206ac0d523510f9e4bd8de6878315b400983e7106a0f041f380050abe15ec8428209111a180c440457b8abe0f04104862f1119157e2bd856d078217e41f381db21050f9e012838107ce0f06002857b0ada18f431c86df0bf9032e1a9860d017e367202bc0570002379c0ed8d8680af00941c0801b00420c3c22380570782035202bc0050196015a1e0c37d06f62482187c025128a0e02014c0010412379a012c0050af615b41be869d004a1b8c37085530aa20c3c2fb855f0e1600a48778d7b1b72362c2169184861f0c3c19c869d004a15442a986e30b42173403590ef27061a742fa8159078117d6272869c87830df41bd83c103ed16864aa855f122e231c877430f86721a7401285510aa61b84371857b0ada255405685f5118e101c18785a106cd231e18d891e8b4300941b186e30dc215ec2b6869d0aa615444aa80ad0bea00141be837b0b422444889855d080e30fc0508cee8b431a7400d802101ba05640824025942e231c01285a1003605142ba857f0d0e1e1c48c4a17a5a216824eec3c507be38324c5c2f51dc924de002837d213a4314216907680af00141be8d7d00ae35ba2d0c69d0aea15b42bf84e109ca1a1c33885a103ed247605684209233006c2ba81c100420374002837d218a41dc7a78ed9086a3f8a448d34b1bcd21ae825909b077641d22d0c37b10d5001600283810d3a36342ba856d0afe0dec2d0855f08ca18dc27084e50ce21a1c0fb886b923a2464422c1591121))) (q (q (ReplayFast.packedGroup 6 0xd64170418b81aa0d641ab818b10e60b861218894831715bc2c082e10d6e19cc06a83570aee1a240c58359031a0f044368893032e1a047d543c18ade160435b8673031e06ac3408fde85c303541ac85890a8e062c06a835906ae0d141e0886d11262254195826b032e0b841488745219a404c44a43c1878203541ac8357068a17d42c085770d1215f400c801f0c3a037433b88c1118a1834062867f1da919de13592e110fe143444145f5915622c4459850d8c1a031486743c18a8e03541ab83450ffa0f0445586810db6183445843c181aa0d5c1e080d506ae14343fe854701aa0d14809450d8ade160446980030dc24b2c33b43c18a8e05dc443885b1191080611482271d45062e32980d506b20d5c1a283c10006062c438887310da221c29c8b5283170f042c080d506ae15dc344865300060d641ab83010a1a0804366852f0a72062c0bb883083170cac32f889d0316230a100c35706b2194c001850d0dbe0d8c10088cf04922252100c539031a0804449824911710806340832b05c64a6c1008f748a1b215c46488a10a1a22d21e0c0d506b20d5c42785f5078217341ab886f10f6151c9b690a6878316041ab85770d120d6443b88b70782174c40743c1917a219c46988a70a8e0cac13583c090ef0d5c1ac85f510de21dc0bb88a890f7196c45548778afa15dc371861d0c7521be32d883090b70cac0c5480f8852196c34088aa8beb22f443388d3114e14361958547031707bc94d40d581aa03be0c7818d0bea062c67f40d581aa0cec07782f706cd03be06a8011003e00640c8819306760c7c02780b500d617345c588d901de2ebc41440ef831e06345d9818d00d60cec1b384fb0b9a1b442b785810cee0064027850d0aee03f49988393237607dc8a7814d01de00240cb883081ab21bc19b88e306ca203c42d80d502b2173431f855b0ade1604339818d10f621dc45b88a90ba605dc433487b8022063400f80af01fa0824004486f91c6203c06a85cd0ade00440c880190b02064c00f831f0a1213ec286804f11b202d420f82f702a619cc0ac808123e20e8242dc8e305ee238c407856f031e00440c880190b02064c42d831f009e236433980fd046e21bc4278d2f044a32e242dc3650ade063c2c0818d0ce6213c42d48778416082472d480f81aa21dc43d8337101e063c0c6884f041237c40e68f6290f70db443bc191032621ec18f818d031e2eca06ac06b21f2035443b887b86ca238a43bc33706de0bd443d8877031e177243bc8ab0aee16040c6887690f70dbc17a880f109e065c2bb8581031a196c469887790ee1a243408dee90ef063c0c681cd03ce3d6a407c56f0b0219cc0c7818d0b0f21ec2c340d580d643e419b80d511c60d9440788af11f2223c2b785810ce6196c04088770b7e42f2412c18f031a209247cc19711db063c0c68922915f0cdc1b2808102b222bc2df855b116a136c85248e7831e06347ce81c31fa1203e407880a904b3e840e78f5e901f203c2b78581031a19cc0cb88251f59238e0c7818d01910356008801f01be02bc06f8019003e035246cc0110032007c057804e918f06440c98339261600ac18f48b79172196c4a848a9916a196c4a54825904a196c407488d8be60d0498548819c062e4a43dc1d9038637f214dc339002206440c6801f05364c2a431c0df10aa05fc41d42678a52492a12dc25b04ce222a208c011003e02bc20891908aab14ac2aa85e9250d21560ba81731025213e438865b111d03e618082d081db110c92640e181c203e46ea80ed1c9506260c48979130217444c1484988c6113c53e483fa6920e8a41cc0010636231c10b86370cc920d600a800b0161206609c82e30d060d34870481584e20bcc1524805874e459a3c5c081020d06de0db823a8ee313641c2851b092d10ae32f929286fb10ac21686f50ffa1b4a109c1f5227e08dc87b837d042d083e1078213063d1db603f8079004d0016043803d00091d9e388932908451d8e03283b08ebb171c2d7813a8e1714a42ac47038282050c1c0469d808232b41d185c98b321b42045c5c901160ff2002c0051e311a4600292fa8d1f001467041fd800a07f2332c00511fd17860028cce8bbf00142f045a1800a31ca2c1c005228515d600285de8a170014332438f800a4a3218bc005233d0c460029194861300148b4413b800a160a013c005004d03d61e2876d1b8500a6014838f01ea07dc09d80290a160c24188831700ba053c2c54309871e470462c413b827600a4624413b8aea00a428581f72382355401d938306120c441b3868f027608d431c84e124f904ee18883170276053c9d082d48b3f00ec1ce458b858a0b540dc446d88da1faa285c50b071e00a435991f526f915ee8818c3c8a1700a407a838e8a0f33dc00444f989c226821c7c029000233fc0eb8d468277017418d8311071d00a62ba86b30a020c4427c86b10a0e04ec2d0803b0052165493e815302b2155c253867321921a3a014c02903ed062e0ed858a805304ec2d080290316017c02e81c30af500a609d85a10052142a2bdcd251a320f1468e450b8076167c285831109f20c5c283814d02a6020c08c81590af610941c080fd16fe03bc2c4c82b048620a22bdc4f90a0e48d2014c18b0b3e0c6c18881590af647043488589046e3e3c01446919a3a0f6c690457b89f214042ab83091b52) (ReplayFast.packedGroup 6 0x19fc38bc4c10d2344943ff8ace892f1e743484495892a13ac24b462d8c5a1fea381c1f5060609dc10c90f7007e009a307c2710c1d1b261bb83790de913a627584e90d2319fc26046898a561b4233bc22103ed145e28b921f0901177e0e681d91ec1084e0568cfc80230044109438d80220e3218dc0110635001600880048b4300443b6458380221c0a2c0c0110eb9157e008855e870300441c0457d80221a422bbc011195115d600885de8adf00442d0450b8022226a1c7c0110b050c26008857483470044285418f80220e3a0c6c011061104ee008813a804f0044013418b841e068a0a5c9bb01df05d44b04011831e063406486770296004417988bf0aee1604344868101de063c0e181db1fad03be0c7818d1f46073c7b04011831a063c0a5818b0cee004412c88f50486225c5d880ef115a065c2b7858105f20d6c87c91d3104a15f436488fa829703bc0c5836302951b260c586dd110119de12a80108c2f14c436445f58e2e07340ec8e8e8b8f145c26d8537088e21f22bec65b1159074627080e2838f07447de8f77038e382a2b0c4170fd643349514555a3c22b3a021c711008612a2244c5310da111f631e85c70c7d10ae0cd868e882b1b0c38644118a2e196c3f0911a87830bd43454391853a277a1c6c0a3071e160c911431b82ce0e3c88b43158f4a108a187c155005a1a1a16fc11b02d9084e1ad81f5046e06cc358834104260e3c0b3922c84270d04358835b03ea445c8ad8212856b14fc771420f8002083a14dc6dd0aa90916092856083fb00cc1c8419387a212220c8c0011aa105ee000874281af0cfc1c64031851a00c206ac54726ad008e18680228117105404540b1862a11f2015c18125ed008e18d81fc803f09dc0a08eca80330d042f992328023035400880d70055004600c80d5031e0644058801106020ce419e801f101e08e430085f511f620ec292921f21ad004698585cd002217d447d883b17ca09142bd40118022008c0bd916b06b220e4409417b914e0ecc1e088951126477c40540b18032035405882b505be0a6c4528265101902c60c7819106020ce433b801f8bea225a00cc0d50822006400f824f11e900ae1a0802b0161007e129817510bd006612580d501ae063400f80af0822006447788db11f605ec19e880f11be23a432d853708820c3a0bdd30b0b9a10aa06bc341106102be0568d168033035405784110aee15bc00880190b0226e42fa88fb0ab613842728671229e239446a83a10cb221aa00fc0af044615f42bb818f0032007c06b861d040102be0c9841102f602bc16f417b8822064c0bd89b905bf21542fa883a832710440c8818d1102064c4dc85f511f60b7c3fe87ed17ca43c42e687211159064e0c9930b056a173403580b083270d0437340b18322064c05882e488db11b4878442b97ca1fac86682de88230ce498585cd00d6062c0c78191032606340778807063d08061008ed7044a3f72172c6b125b90a6e0c7801b05364a8206ac0d510ea05d441442b58afa15bc0c8818d042e0b9498542a989ca156a058c0b10317063c47681c303b63f62058c0b111c60c041798577015e16040c68689031607340e181cf1f4637ac0a681591e463e4415a84b71189062e0c6818f0aee00640c58f5b03ce3784040815903ee3d641e4914f1ea9062e0c78193031a076c2ee8fd702a605340ac82a91e5a18b436184b72616239c10488828163238c18080b1015e15f42bb818f0322063417c835b0c2e062c10b930b0d86204420881db0bba3f4c040815302b210ac20c81f7095218b40ba831c902315f42bb8617031a070c0e78f9f0856089c13188a4882315f42bb8617031e06347ae8f5b085618a412588a48163063c0c680b10822201e1b180c888231ac40a5c8c701a902c619d836d01621e1c1ab857d0aee185c0c78581031a1a240a586811f5e3f8c0e490be8297225430292cc81631e1c2be85770c2e0d5c45288cf0356063c7ee860d125902be05880af100e052c0bb881a82971b8420880af100e0cec3588577032216040c992d110221a243408dc5063e0d6496c880d0446208c2be85770c0a185c7428ed702d605bc78b855b02963d2a16fcd0f11bd0a4e16f826b052520c62f5930a90570d04466481386b2231a122c67f11d102c6008801f102602c4122442b91ea181444b41858a3e049421540af90c602bc0c24813832206340c282450682085a0c2c191031a0cec10b80d4815f037c008801f015e02c644680b082f705ec41d8807030a215a0bdc82b02fa05ec409482b91de05e440d480f8bea22b2405c82b06b203bc46343c185ee0f0207ac42f01e900ae015930a8cef4a8411c45f58bea16042bb8687031e064c33b82dd05d60b4c18083c102ea20c21e0c193031a0f0233bc67702ea219a33bc67702ea214233bc3490cfe48a42c487fd0fda437c0ba8653031a212c437813305e60a9a2fac3490bea48a446290b3124917d60ba8191031a1ff43f6886717ca437c2e6886f0e42095441445898a3a1964268936287830a840998d5685c3038c2938fa884bf1fb45c6425b8a721b62122c24504b6202c12e8822848b204c47a825f10e9062e0c5886d112e0974452418b831621d4129888a8317091412488f481ab062c17b80d50b020d5c2bb868905c2063c0c6868105d23eec0e18f7485c303541ab887306ae)) (q (ReplayFast.packedGroup 6 0x1a0417191ce90af14dc22092ba90ab1a048d384808fcb1e0c41186df0dc20dcc3f28265185921062a392ea907b15bc31d481f89b2197c357478386e61e0c40f825715c9207e40f878306e621041ac883d101a215241ec783107921561328c3090830934598481f90821e0e1b9881f02e61e0a421c6811705207e40f83731046210c1ac880d02e609945454853a21e09f2421c37302e6210a416c681174d208e411882d06e5207e1b9881f0fca213612b8ae0903f207c1b987e5049a2cb495e8b7522020ce41d98ba521663062421c24d143d108629c842090830dcc0bf8bdc907b1f9461748378ad6483a419c05b028920c641a91a0905b05cc52a4827867a205240fc81f104705fc1b9481f86e606045ec46f78dee1ea240ec6811569206e3408af890271acc8ad4807a21629e23e4c119004d1e9e3e487a680430084932412180420482379c0210de51e9e01087a68f5300843d445658042159237bc0210ded1fbe3408b988c1316ec35645a98706123a278c6090da616a421b443b89e210ea3f2c18106e51e8e41186bc8f0b0d6440f478384ae28223b6c68114891d7e126825715351d762de92c305da1f921b9c373138205d44b3437386e61d74370923f06de259c1ab83590a8e26c44c882f725d6268a3aec9f10a4a0cd43ae89a3066e3a2c86482f713620c2c4b392770ffa1fb48f686bd16b227923aec96706e643c43f590cd0e4a477c86b89b10c020d5c1d982f506060c147728f2513de02e486c823d13211d0e878865b0e071fc43a492c28d931d7c33544978aea1c0a1bcc60d0882489a1b9c37313d90dde8f7910309010dce0bb89668087067c7c4804280430dcc0c181770a320de41bb883d0a722d5c3ad87fd0fea120441b802110d20cd487890df23de20cc329884d066e4912010c37302ee060c41e837906ee2d5c3fe8481106e0bd41ab833b06d6467436f882d004221821b9c37310b20dcc24b817511e1125e3a1875d06e624ec24b87850996135409b890f0102058c17a86c88ebb0dcc49d8525129a1d5c465834f106204e442c475786760eca3a1c373103a0dcc0b988588d93201c46546918ade18e22b6c08702ba340401a802689e31bf44008d0e89d3017c3f7917886eb06ac15e43738d2207dc1ba83730a3e133c24b43758e8613c4274837306ea0ddc28f856d0d921e0c4938439086e02e4300860d113e0d648a5916a8e8713a41b986910dc21d5c1b9851f0e8513c61b9851f09e213a437083730d2221543abc75712151d0e268849689e31a442ad84cb09e2242c3b6884089e31d0c2ac85330ab6132c24b84e906e60de41bb8927089210fc49f891b09e24d7c3ca881b12811d0e1b9852b0e861d5e40989408e87156c265849689d3209c41e882711d614fc1bc83750d22235c26a874286e7209c3ae837310b620f41ba88270d22235c26a84e886e71d741b9837510ae135424b875709d2210a3abc6910eba1e8c3ab885290af1a443ae87a306e6240c3ab89148f4714fc1bc83770a4a217a3abc75d0cfe14fc348837906ea1b84001935f0ca64b440fb84d509821e8c3cd87570fba215c49c886111a21eac40c88ba90af16ec35248538eba1a441ba891510d2135427484968ebb24d4429882711d61a4448584e1124e1d74427893e86e7148c42d837310ae2154348890b0a460de41ba837710a6151c37a89270f0610fc21c843701720314300855d113d2156348885490bf125c37a84d50ffa2b3c42048578d22221442b887890b7209c34888d711d6215e26a84968f0b0de41bb853f0f3e1e121b9c09f0a461a441b98855892e1e3e26a81f686e7148c348837306f20ddc48588530a8e1e3c3be8927087e102a24bc37906ea0ddc29f84968ebb151c1ba837708921d72427c6e30ab5204e26c8812904f213c1a4882702ea214a428c65f0929213e34881f690970e3c01383990949211e33690f49077010430d4839875e0ec42b3800b073d209e26a88268adb150c4934409881215b4247480b888610da403c37906ee14fc8cb8ad28d23201c13186911016211a418c53f24523e543c2480b90621a444348543100e0d24348837906ee149437a87fd101520c63488861100e0d24348922f10a6132c413c37906ea209a414c67f1db648a2413c67f245214fc76d46938dea1a4a407c4431b39201e348880f100e209637082a89047194c35f85cd19bd206e292837306f21964247480f900e203c43448138a4a0dcc1bc91ed0cb245fa408c6e30551203e292869106f20ddc407884d23da1fac3ba8543108d203e348837906ee137c33a855b0a66214c37188470eb619fc430880321f92036371926a901748a44294807907a1a46348837506ee151c15486e10dba05d447b88e111d6180c86a87ff1002449437e878502de10f23c2c37906ea19fc264475da1aa180c3c246938ffa48a2348c6910eba151c1bc83770a4a1dd437a87eb0ffa1a4c86f47e18eea3a72349c69318791d76498894109ca156c56788010dfa1f8441380810eba1fee05c81048ebb156c56788010dfa15141ba8377087a180c4a986e30eb91f862a2837506ee02f421c817908a223f437189528ebb05d447e46918eba25043ae817509ca151c1bc837711d6249c292875b1006156c86a86e3127d13a634884e88edb15041bc837506ee125e37a84968ebb15041bc83750e87) (q (ReplayFast.packedGroup 6 0x12544c0c4d9176925162138bd31782250e32f8fa7024a1c721ccc38107310aee4a2852302d9014e4c089a317be014c17b92bd166627bc5d482e90d02307406d868b1599014e4d18b7915ce4ba44f78ba9151e09ac1a7868105da0cac4a18547187a4a6c3fe87ff03e607c43a3875305220a3c15d82b90cba014c010c1af004127be4d189810eae2f7a4d1c9a306764c1495e919d07660b7412c8aab156e09ac50592ed15c127b633c864d01fd279604084e302c9268e4c089a293af049432f925d048927462718cde8e3b1c7496149c98c0a4a224d8c4e30c130e4c1f945ef848a49e44bb442589aa18221ccc423084a0e641fd802685b715042a28c1884630c7c11882da8afb17bc2be497b9b9e458c983490d8e8e243417f48ab915618e2486c1ed121925460ba86ca925719fc8e78d528d97092c510442784aa109a2b2c38f02b90e264a5815a84db0e941f8412187120dea010c1210aca0084136829087130e2452b86cb07122f845ef83350ba214846bc892a87131b2c0ba8a8f152214841c4897b0fd51b2e4a889b11382295c2a3835503ea0d045ef86eb0b7a27245c2868105d230f462f87ff0ca61bec36686cb0d5a14bc2f88bd31b22121482349c9802202e44078bca93832c1c1278bde93632f7c4d1c2591581254613189509323092c599498988e2465c868498184c60954573497ba19a442c53d49798d060ba409c8dcf22460dd24bbc32d24c5259e1968f9b0cbe46ca4aacbd912a73e6c92c824492a305d4547494d80ea009a149c2930e3a3e6a486c34112190a4e0928292929704a409780268527197c1494945813e2b024a0c2e322dd24e61fb860d127124fe32d832f0aa924ee29f867f12ee2fda49ac935020d24e628d867f237d12ee25d843c926f091492c8fa6926b372c04380dc892711c424947e188e21f82407c3f70c06203a48fc53d15651fe691487f9123d24ce28d8692925f18141fb8443125d0ace15980d49263046c909492f818a3672496c2fd045d24a629384a6924f063c10d491992320eba492d3150c7d1a4e2388692924736c49144921865a4a6a48fc4d124a91e1e370878692370d04368913d2361087e748821e87af40ac83c83d71c510aae8a782ab263124663b1891690d707d41ad886a83c3379c71681e12109245e2d791c1047524561fb880e837f06fc2ae49138cfe1b4a487caff1a1e2eea486c219240a1b42485cadf185515c62b88cd0921307ec47c49058d6208cc2af84fb1a3d1a5e2ea869692072b4c6a98a12910314dc440444f889e300a480c38307d91f4e0c7858e8d2f116429c85150c0619ac3bb8779219a1ed43e990fd0a9e1a5c31a48ff8c5e10a247ec5950b324d9a47dca0d0bb22a4a443c603110d23e61ad919891ef027c4ab48f58c2618f2475c44111d523c62108a4a91df033c068802691db0e1493948b9800222e2443c0b9110d23ae22c8a7c88d31b7c19d84690bd608746a2821891d3114c0fb48e788821082472c4db0a9d1dae22088d48da714e43b586d291c70b7415e445b88b62212470c18112d9237e1a992fe91bb0c3454c48db94e6113453542278842284a112c2250452089c75048bf9f8a072c7fb48a78ba21754507489d8c06286a112cfc7044a3b0a42ac045114d1b1e00586c686f30d4c1bc418b869e2152093c597031500ce0198126910f110445f486d8c622272231c463110d163e1a0886c89d30f9427441fd8b1e07f2417c0df105d0df62a1837c8abf0cf42af46f7868217ac36843898ba24b921c3c389070e1bda3d4c24f14b111d623a87a891b3173431a48d7831e040a46ac3530c1a1dac36c48d393c218144c648d18c0a2f32467d055210a0efc8174325865a0c9245cc1f5117122de0fa88b719a122c603588b1222d233662b90a091974d4c6f348c980760e8a463d15318820862462cf071e0a1a7c77a48c383ce07647d248c1895a0fba45fc537249922f618b821691770a2477b48b98366125c042831e916f069431b8218916b1a6434f9098916729fc28b8a408d8f003c43e45e38d8e178c7bf482f80d620bc458c5cd122d125e13c81b5092d22be32f8a86915b13cc8e548aba51e0692454c21d0c7207e48d148a7a37a391436848a5807600dc25240bd817602f2072c03b01c922860fa83391e9a447a163c567058d227e44e90830c52423244ec6250c5e421205ec0bd164d226e0b39150912f3dc410d48959b9a073c6e448539c7207347e7431186b20ce42ae85b710a6443c88690c30621214e1ac81f51e86157400b8852912737dc0e78e288d834b0436047bd87c20f5470747018e021ef2447c4f5191915f6298857c887314dc1fb8441087122363068a14911700ec8de4621a116188484842af807601140ae40a7855e029c0134887910e113422089d6910f278422c89d0910b278c22089d8910702ec05e8b1e8b97172c04783fc910314ec535487fa36e2d3432c8b4490fb09f42b991dc90f725944af841712d921e626b8964855f0abc01344938cb2124a231c463089e116c60048779572064c46e901c90eb1e944ef84a2855f0c5c1574873a3823ba4889487189022e02437c481173d21b62f590f690d709dc172486989ae294a433c2e90695218e226896290c34324329924e90bf2a642f586df08d20c3410c836f053a46c242dc7b705da16f47c348598902) (ReplayFast.packedGroup 6 0xa0e292832b013e121495887eb0fea1d6437f828286a30d4488345a98a5a212a2c7c895039a079c72f44858bb2027c39d92b088d301ec0a987c8847f48c43308125047d10f60a0926c880714743f0421185260842168c3ef2692394a14ec00f00160512149c2930f7a0f5a149c3cf07b60f74709421f9c524c741e48e1a8423384471341f99416065c51a407d801a30d203bc07d00ee009a0d1c58b05a1063635880110466034418d41219382098c4c84053a62a087a023c053068204842f5818d21ea02bc91b81f90e2a011c99381a3053a393c23585b101023622023c12100a6063405785eb0e2a011c4ef90f4831b014c090834110be014c090818d264e0844482829317822f4c5c28a571796148c2a383f717b20e36238879f1b9d0a4e0298121031a4c9c1a4817514f629c4541854307ee148c3498a888423014c090818d264e25445838bc117a60d4c5e5854312722f62101c16d0236057c0ad808109cd063602981210bd60634415819504da494c101852f05262d245c28a570d020cb41a7826b042230f2149c12100a61bdc3298175148e29ec51a854306461a0495791151f2d080e029818d024209b42c78093040605d451a8a4705262a0a136c01101a21f4c18d886a831b09b40c64295871a4a9a136c2950a8e0d540ba8b0717822f2c1fb80c50c1a343c6ce8801087e1bf45da843d0102138c1364295831a05d45a48bd3052a024c4aa429580a605d45a48bd3024a197c176832d178204842f5821b032a0a543a5877f0ee21e2c5da4211921a1ff20a1c1430282063a0c6c6cb14ad0486090818d00a617cc056821b21ea1dcc1b88106831b014c09083410766063478a836d06de0c3417b92b30d550636029834102420ecc0c692bd05ee4324185830d068a2bb406d84030e423a441088469151e30745998c0d07ee183406282e91b3a40442008fec88d31a044e486d50ffe1bec34082e90b7a093c9218fed0d5a12145944403868217342f886c31b220a8c10a80db042211a45478c1d166630341fb860d018a0ba46ce8e6308063fb2234c24f0b522882108cba9049e2bea0c6c053068204841d9818d0152084423481f506b208640d286118ace443466844698422014c0498341076611a43a28611069e272434086d50ffa1c6c2a385bd05d2317c32986d10a5e1ce45778f9b16511ce62a3834f25d61ce23a2cb95148e2bec5cd8355125d1ce65b0892f16d1084602980a306820ecc35885cd042201ac355835905ca0c44068818f022e15242f146f3a0da411463b90888d5711a42d48a470c2329ec51a8a210a864baa2d4c9c921ae16f440087d5049e18d458d8443164512560338162886714bc48d418d80a60d0409083b3222e06340298341086608740f68053068204841d985a9151e2ea424a8b788b53093c5108afb15de12562a38920886704840298341076610cc234ca8f16662ea44208b788867272402983410766093c58d8a2116462bec577854706aa245449080b903da491c07f412180a64d6409044278dbe0ace1b788dd08d1080e5c28bd324a6237c5a4418d83ea0d6445082e5001e1b1c13e910f0035014e0c6833f0406014c70086530bd244f49af842714ae2f4c1aa851f081a2f62117c35503de183406282ff056608ba213c0530406063419f8e010ca617a489e834902ea2a0c544851f081b14fc268847124521a4c3fe83f50f2616a499843f987f21bca101c203031a014c1a584328407014c0c6820306971b7c5304203884e10341018a57170a06343d58bd30d02151c1a686d70ffe44941a5440d884e090c5838203170a295c340834d0a8e1b5c401872b0ffe44943a98053031a0d2c5e9913d17b218dc09c9307017208ec08181a911c645121a5cdcf17b1080e2138a57031a035c5e983550a8e080c5ec42bba272056a101cbc119ba24ca0c6c053031a2aac10186df06760dbc54c916b0766282c16e8345153a2adc0d5854704d61a0415c87530ffe2b5a101c1b1031b014c0c682030dbe0cec8b58942840725140c6c34b0a5e014c0c686df06760dbc54c916b07661b3416e83450ca6080c19582bb1442065c95787450e9e206459642bb8d0209ac19581ef0ea1080e1218afa831b0634929825514ae2e1413592ed17b10636121834b0a5e014c12a8b0706b6080c2f481970576103424a858304ee0e6406881b3047608dc3088613060a063470044958bd2251c5da85bf1cb110362f480930416251c5da85bf1f390aee6299302840709541218b070696295c1768202841b372c4d1420397822f2c1fb809f0a46014c195820d0d561c643bb87dd0576103408d83550a8e0cac2978c3d0ffa1bd423784950ca60a1425582ff0706080c20744958a5e125425284a70b32198c348440d8cfe2f62106cbc107ee065c19585cd0d561c6439c87450eee0aec106840d081e046c62d843f0706194c6488bb4934702d41c78d0492cf033c59f46ab86aa43349148bd881f30c0c07c427784ee04ac93044958996138c35585bf17690d2e02984950dbe0cec1b7935f22d60ecc16e834b1287090c577475185fe1d44433434b86962c6c57d8b29013e237e13589668697250c13588df0d021d441a54943972a250c5d04495892a251612a8b48830b0d240c2449580a625142f4825517a6197c09292c30e961dfc37f8f9b0126108c08383830102)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x6c252fc1971f01071e0bb8ab3003e23d42a581b1038e297a559c01f11ea152c0d881a1032e00240824a698cd6035a431c8631345297e5f8851909ce3e9c38d87b501ae1b2e29b86ca939314e4431854e9363120488a92ae9347007c4a2494d9f36139a4a2c8f50a9606c40d0935c91eb060c0bb8a2891a705dc5174049872e12a47c480488b5313f42d4447988f247c242fc1ef0505062e171826b03151d2e29a874a84bf097c6a947f9810226c23e4c53925d61f2212fc25f0ff91c1e469860d0c062652369c2ed24851a466b287ea8cef196c176923c889b113430186d2892304943fe871b0f262d5c7cd849107ea024c94145ef95fa2be4383438b84d60b8c2f7401f8a32007a1a5c453088e29aa00fc1770696007c984885f071607dc47280d68c77046c3fc438b82ee0d2c52f93090c760bcc32a838b09cd195609989e4871709fc00f885f11ba354c3ff91250ffa1e4c33f8a5f01020d2c984853508e20e2c2608137074a056c08d849107060fba31dc27f003e23741a581770c7600b629a802d10061e5c2a787ff224a15f4342854b0d1642bc06b84410efe2fc4238894509cd18ee13f801f11ba14d40bb834b005a200c3cb854f0ffe44942be868509c6139c23884c106fa035a2bec1831475139e0c18a5281af060c528402d83063ec200fca5f01ae024400f802d04e20bcc6ca894b02be0504530402d803e035c0bb8a5f0a960d2c0d88a6104e604a4984865509ce0b742be81f70b7e0954016457d81022532273c16522720bbc19f89a2803f035c0bb8a5f0a960d2c00f82f302a2139c530931b08f623d4374857d0bd21a42016ca3b0cfe4bcc569401f94be035c048863b04e20d6c6ca894b14c210f40a0801f005a4d1a31dc0d702ee297c2a5834b14c2003c13981290caa1a2c1779111067e1ba431d44e78996139a31dc67f2035139e0c18a3b10c6108206bc17714be0d2c29c854b0362035c16e82f309ce24240fb867709b618ea484c081020a041c0678991016a00fc473cde90a9a2242273c4e717e118ee2df854f0f6e1bec35682550d0228ea273c4cb03060e2651d88e714a1035e1a5817714be152c0d880d7261214e41c482711b2a139c0148a690c760cfc55a463b8e2627240b244e7810205945598104871305dc1a580d714be0e2433b930905de3fd20e3c18310d1035e1a5817714be152c0d884cb0a722424138825913de071c2738a6901ae2ad20e3c08109c6041c08280cf265a02d419f8f53007e1ba48e181c7046a18ea4f7c18314b1242629c84cb0a960d2c0d88a5f02ee0e2427386770a9e27bc336913d1a364ca448443898102041408380d1019e0e2414e8dcb229202d255ac18314b52ace067894a825f04bc03f816494bf0d2c5654077812201da497c4810ffe1bec2de86810d590d2e95e885f06960bdc19b817721920ecc1858a5f066a090c4974a9ba20647b254cc18112ad0d2e95e885f04860d2a3f3c18112c90d2e1a582f702ee283c503818102661f9c29c895713ca283450492bd03ee134c266885e869711fc0bb827f141e190c95e834b10be237450686050cfe1b4c2268a0494d32fc433b848294c3024448d80d107024a9c0134a5f826628ae15d829d222116c609c85b0942f283c8f68a0693e32f7409c8b8893df1ecc3da90cd0fda277c9588a3f15a629ba4efca4b15a62a324e7c94b0541272613882f30e2644e2151c2a300021c4a4e0d1ed14a5268e37490068133026c04c8a02857f126415f4991895a0fc2389c2711b2a1c4c4a54909826644f4336815b054e0a7495f471382d224220fed1f307dd00ce0fe87130065251e4a38bd48d574d7c355409183f6033c1fd80a5012101de03b8105020e03441c0457d8ace15a42be495984b225d24aad14d23e525461e3905c861316e4184494d87e20fcc25687111bd1230e4618d70928f180c5e348f591ea0c2431f41b78c2606da4a2c6ab0dd116be8ea85af0475245648a89e28b5f08dc887910d0b5e008a4a1c1f5067a331a498c1391e8d009698991d100492376239833712623a2c17b834b21920c2c0bb8a8d148a0cd41bb848111ba2a02498c89502ee093c545492f93fa0ddc503491b820a040c03a8380922b111c4e74913830225aa486c07b129900160028162920b29f4472c537088e2352471c60d0c0a29f2117cd0f0ffa2004401873d0e5608ba46fc0c50176278a33ec0ad0f161ce232ac18314a9190e26b8a0688e7060c0bb8a5484df1954239867d04de190a431ca59089a2942424c84910c625aa44ac85f02ee284242fc85f112a05dc17b83370766284c864830b066a0ddc2408a1d11bb1ff409987ed253a0a9242fc89510be05dc512485f8696217a468c1770302256242fc17710be23447458a1291a314644258420912b05dc0c18a1490bf134c50f484b9446113450d47078e0e113457b848105d24bd2383c4210e0e1b4a421c4d308411f862b991ea8fa72ab45b192b116f909f6327827c8f93093c5d347bd8c1a23423d1c67f10851e7e1c081068eff0df42604751a6421e723a5c3f716ae12bc21b47458a5a32741c989470a0a24c425545898a6e111c47242e785ce162239dc4d312251ce605685ed267602ba390c67f10591b2e220854e8b131a0c2c446ab867e19b48c787aa8d271fb43d145b18d0a2b4c7ca838a862b02b42f68315015d) (ReplayFast.packedGroup 6 0x116a23ac1b3092d010e9928042888f16448b844418a2a1b2a20ec53f14990a4e265829286570c540d0419b83361b1a16dc0a912850a3e29d82da84fb059c4354227912a2bba0f8c27f11b9045e08b827c83df43dc45440eb8d62178a011c54309e100862a5837b02ee060c52d935b003f00840f78023044e03ac00f808109c6228c08385b105ea2424298401f803e07dc01081770e3907be0bb8a98803f05dc011833b044e008400f89fb0a322a645018a0508820fdc29b832b083a07dc0f78a0d0c060a3c3ff880110061d4c37e843703e227f413582e303161a041a782b90b5604f4085875a851f4374687828e883b00840118a050a6e089c50184410a32136c46a842113f227f48ab81f0865700841138a03140a1104011851909a61b2c3d990cd09a6281429b832b11aa28348ab89f886571074502428f93fa4b144fc4227804205dc00f802301d62a643fc8a0113f6146450285c70b12283c3d9935f219a07c424089fc83e3283419d82f5233a093c4fc41efa2ae14c208ed3371bcd00860bb8020809304dc6744021809200843cc832b0a32047432d911b0fd61fc4866874905da065c14882fb24521e0a08ec04911c20086024802301d600849af8dab01661b7c3cc852f0676007c95481971cb9012600f80eb023a138c04080231146041c2d8804905ea2644473411d83ee136c00f80eb03de146423f81f1044e14e426d8331069615342a7809f09061ecc3da87b710ca29fc86687690e361de437d85bf05da0fdc0b6866b0d5e1ab42788775023a173c2eb86570cfe11d2113c5391472120c51641f181d6146400f81f101d607bc28c822702822984147824314350a3e26d85c711ca2892113c8b303e7136c2e3844711e107c646984db11ca111c44a842114c2050451341ef80460084075833b0dbe4d7c297915707661b3432981ef09b614c40fb41ef892619da024c19f0cf23c9c024402184b2008425580231526152c37292ef0a2e2922010c4ab004603ac00f833b0a5e008412c8a230a7207bc4908a4905ea4aa40cb82ed03e2138c7b584d3151507c653385bf1ed906b629c845f099a089a010c023067612ac8ce83b305ba096429c832b10ba29240cb826b09021a04490834f13621ff43ff81f103e619743a38753051e0ae40d680208957007c25540eb81d6144c0bb8a068a2705dc2894643860a4572289c0eb003e27ec32f86430a260cb40928a990cc2285c3f887f50df61bfc0b68093020e02040fb82ed2621198600f89fb00460cec1d9885913f907a63818a3081d703ac0f481770fcd07a60f4801f01d61ee43cd92310fe21d24330812525851d76471889c83d305dc0c080eb0eba218c011935f03d2254c1b94863803e1e6a3ccc01f0f311d760c0817701d6007c43c895b12d6197c092875c8fbf4d7c36f88fd07351ee60bb88e08b2305dc489458d8b1a082c2c8458d8b1a3e4a3cdc1770f3306044ad47919e4e19340b24005800a05922d8c081000a1ee2298c081126a228a075c177266603aa241c8e90905124e42c82431425124629c84cd03ed03ae0bb802301d6124400f84930a624ad42d88a808a632a1c49b8a8c81d7008c19d80eb22ae1b7c1d9836f05ba19dc0bb85390e06197c43185308e0728749758a428cef090c44a40eb82ee124400f84ab01d6096454540eb81d6096454240eb81d63c844a940eb8a6a145422c80ea8957096451b40eb81d63e9a248c023003e124424984ab0cee05dc540467782ee16c633b8a868957049432f81770a7212ac5468703171912ae32f8953048a11c404987910f261e2c3cd87b50fbe19fc0fb92bb09820f1435244938a320cc4255849302ee28c2255c1771465124e0bb854b147212ac3f887f50f2a1bfc249816b06ee289c17a8203026e24ea248c023003e0cec248935f076616c40bb8a6f0f3229b22d8cb39145a2d742d88b5e892305dc248476b85c61902248c76b00460cec28c83b309222a145408a430d06113453b44918922008a431c32b032e275a248c65f092214c642c8a448923197c19d838b08e2091451f87930a6219fc24887df0d524464481476b803e05dc28c8a37146619fc2268a2e85a30b4431c4729959e2f7238ec01f13f6283c2e38a048d93076c0ec8e288cc7138c0ae44e785da0a42255d1ef147106c6180914080472b2c01180b90306146400f88f502ee12ac5f8854b0362027c06b84e706f22854067866303ee02042718107199602d2331c5890f661da421c83a708e5139e4a6871b0f6a21a436544ab8a7205dc06b84ab159605dc28c81830ff207dc22384db0842235451d8277142912ae00f817709ce23d4565865f024a152c0d88945088e07dc3c580930e3a3e6a13bca610283050413b41c786f2035a011c023159505f613582e30e51008e0bb802315662fc40c18539142a035c28a93090ed5008e559854b0362007c47a832b030605f40e38177114607dc5f885150a72294404f83f70d922ad429784db0b120e243d987b506b61dd438d877908de05b405b811b070612ac33486630ade08ec11e81b500451b262ec86c925611a5e26d876a8a9b29744408a750696015e26d805682fb05dc0be89ff14b2218c2a68bf101ae027c34b486382fa146452c89ff0a72218c5f885d508b2027c2a787b50ef229a2431c17d10c515362a689a282fb05f44f7854b04ba)) (q (ReplayFast.packedGroup 6 0x7d40c0801906e614642a586e5256e118c161884313690b0e0c0801906e6146433f84d3089a10844d742bd80322b2a024c0490032007c3dc88d1084e060400c81770b2218141b9851910921cea024c1810032271c00f80190302261c02483731aa6134c3fe8793048a26fc29786f70ca60bb449540498032060400f804926b626ea024c019030227141b985350a32116402489bc84db19fc269841083fb1ef40fe425b83ea0d6c409856f03ea0d6c4099113036a22e42ba821883fb2c243018b00817f200c91440bb92da02ec51240bd817a07f205dc0bf017629fa101c9e912f626d20fec8df132d07c67628e8d097e3ae20d4c88508b6113a0c6c303263d062e737816b1e0504f68ff83b100ca03fa085c4ef086d04061fb891f0eee23b206bc5f30e2902de05685f3068243da024c60d11aa012468740778fda1c6c19a8be502da1734049877280af238c3ae8a2280931ff440086fd0e9500660bb8018805b0d6c0fa8081028207c4080402182ea2d2a00cc01f00ae02040168019257a07f406b920905ba07a419c916b26c20ee42a586e5062200845138a371462135c22940218a721464010826b016e12045428a6d14ee1ff43ff88010d02062c1a784210c060fdc37a87530dfa042c26982b9086e06bc09e40219486290451f8a490cbe135c42d88568033007c0168021030628a400c8a5b00ae02042a586e9009228ec240833506ee294c09984e30ffe1d4c340865502ba0b7409b82bd03524c24429404985e631242af4019803e00b40108183145207d428c854b00320634527851110d20e22010c1830042296c87887f50dfe015c040804923b22532024c1830042296c28b8a3b21e21fd43cb814100ae00b403b8a4f14a24c2422040218306007c01685190092294c434865f10b215f41368a5913921e040104049803e00b40c1834100ae020428c854b09c614bc10186eb14b244bc2e6806b03ea0064527845904fe088451d82f9009108860fa835b00220b9406780d1071e0b0a101c1f50999040608082370366063a0f8c08109c60504477839707e507a6056878a816f4aec3808976805b05dc05b802d00ae22541a98539003e020428c88e304b6200c3cb80d70a9e134c0f8824f146d035e4758107015a236a05bc17701ae0cb400f80b726c200b428c87c90a7209fc00f884b1436288c50986030a2e4a6c86e8421144a07b440084d703d210cc3ea85bd11b1035e0bb84d3003e02dc9b0802d0a32035c1a9834f0bdd035e00f80b726c20cb402b80810a3248a43fe871b0f26091408281070126028c06b816c835b04dc25540d7823614d413f856302ba138c0f440b782ee11cc016851909a6060c52c867f089a035a016c177003e02dc016936100ae020408280b9020e028c0568093035a14642a5856305a2037419a8065038e088486482f703e20d1449182028443289c1bb8a30838f02049a440b7865a007c016936100ae020408280b9020e028c0568093035a14642b182d10a72037487880170fea1bfc7cd816d0e06046c271856c805b060c0d680570a3202dc44a88f5156a07c42698d530ffa1fb424889c1055a138c01640b7803e015c0408107015a02dc08241ad80ae007c040854b084e041429b80b9035a22540e38bf0835b007c02b8081020e152c29b8105084e02de05c801f0146024c0c18057010208842b181ad0e321c7c38d90cd0ed21df43da890f016e21c2110c0930306020400f8143035a1c6438f871b219a1da43be87b5121e145405bc441087202dc26583a5120106b619685191f3605b41bc811b0cc5015e0fb801f035a015c2a5822106720d2c3c24453803e482416e892e8697007c0fa8019257a4d8429c85190a96136c0bb834b08be10842a78a3f144e1ed43c985130622290a1a5ca4908a629ca110c539035a015c28c84db0442117c210854f0f6a1fb41a58491803e060c0bb8ab5147643c44e090df11ea04cc32988268697146429c854f0f661da4210805700431adc00f818302ee008451d8011110e2942110c17713dd07ce29784a710aa128a0d6c1f300ae007c9b0817709b614640d68905144507ce02b84db0a32060c0bb8a590922285202bc1f7003e00a428c818302ee14b402b849703e64d8495e8a2708a628b20f9ca4f11ea136c278838880af007c29881770a3209fc18a834b03e605dc0c18a5b0a72088402b452d803e14ec24b817709b6225400f834b0a5a4d842a48a6b08a629022a4c5390a32235229dc53102ee007c28c827f062a0d2c29681f3a6c207cc29c851909b6153c3d987b5219a1fb4878886e8a63152c00f853702ee060c28c853122ae09b452784db071114de33e86ab062914c600f84270a5b14e40bb81830a32294450a8697149d144e09285128a2b2c046a98bc886f32c0c5e383791779144e1c2885085a3289453a837914fd07f64518081020e02a40fa80ad06724d848b582d10c2618dc10c87a503f90b4600d84ad05a112ae271856488a7114c28a84aa89e30bcc2af44cd8bd610ca255c4db0841125e2f6867d015a02bc8ac832b8206041c1fd9256815f17b4057832b015a1f62024c18b00921082188c1f500320d6478a92bd26c210cc2e6806b05ca0c4408b80cf0a9203aa009c4d10025124e1798712873314b41cc423f865a08fa242c3330909014e74a805289070d6c54b445b87fe) (ReplayFast.packedGroup 6 0x179c035825a8443296c0d6c0bf02e6271a05fcbdd14b602fc5dc93710442132c0d691250ffe1ca2085c3550c0619fc29e86db0ffe200489286fd02161302136d0ab21a642ba110ca5b17ba2f3c29e80bf17720e9c1368bc506aa135433f92290ffe200440191250dfa1cac26082b509de11c411089f117ae09dc585426d817e2ee45e7843f17ba02fc5dc8bcf074e135433f904f0e5a420205fc0bf14b506b600c867f0a822f84260847109c22f5a05fcbdd06aa02fc00c81ad17ae2f843d0808109ca10745eb83550a7e04dc4f8816305e60b7443f867f04d906b600c8be10e560d5429f84df179e020433f81ad16160d443048bc4835b020445180b901a2033c0d6817086a30d541fb853f0c1a1b6c3fe880110061bf439582210a461bd209dc6b30d6a04ea1a3c3010e610c8e00c92f885d7006497842e1a3be089a16fc0191442291c51a894115210b4600c920317c1040629183f7020212f41684101962e040459542d194ce0404542429586b610f453042138a4215040e7c3f71a1e1ff440088030dea1bf439582208027095400940e380ca392205bc26701260b7c161402d8a522472009c0b7005a038c00981cf02ea2a320e7c01321e21fac0ba90cd100d004e00c82eb0646187c1a4867f24521ff43ff87ed0df6073c0ba8a912556004a0e7c65b0d7618bc35340e38032038c05b802d08b2187c37381cf069248a43fe87ed24922f940ba85cd145a27ec109870a805b02dc016829500320b440ba8a8885a300641a4920302ea2a4214ac01901c705d451a402d816e00b421280e308b1094e47788d700ea0412110c53f06a2183406284ba81c71044193834924521ff43f6871b062a038c270852703a213f40e785250d7a4b9432985cd094e0b8408d816d012647f20e7c1751471038e071856102ea28c2071c3490a7e0b42016c0b7005a11341a4920302ea283a016c221005a073c27080e30a660d240ba8a8d14f243c43f590cd21661b646878a450c02287c0a081f506b644fc11c896701a223bc23a8294839f0c540ba83d714de2a3454090f1024a1fc43fa87950dfe1dc47cd81f701261e2a016c01309c2094c18a8013069248a43fe853f240605d453f8a7507ee148c37a81cf005a07dc48c84d5074e10fc82741cf869248a43ff86fb0ea619fc1758a4b04d649ec15c84b1039e1ab2129c349240605d41258a24802714fc0098349240605d45434221889e14fc00992ab086502de20684030442116400c8425008e02dc27083490cfe48a43fe88010dfa094c1a380190d1614fc0238c4b02ea28bc51686030a460fdc22186f5086e12bc840425384a610e205bc0b708b305d451940b788b202dc1a48175145e14fc51889cd14591166125843982ea2842212c175146d0d1e00c804709c2050422c42218442098c227422180320bac023843909c2312c1a4867f0a7e48a43ff88010df61bf41a38253084a07dc04086750ab6041408384fd0a0602e4054822102ea116a110c019008e138429588ef044204ac34584a70ca61b0c47f86a688b7015c50d80ed14310d1e00c804709c2312c1d68175068d116600888ef01a201ec18d8220868f00641a492290ffe1d4c3fe853f0cfe0bac02384e118960d0453e852307ee1bd4237845908b6299c0408675020a140c06880cf044212ac1a38a4888b714fc33f83b909aa07cc32990da88b3092c5114453831e041a21cc019008e10e4227845308b213940408c4b02ea0d2453c8a6f0ff6203a229c43908a511660ba8a6288a7113c0ba85bb05d62a0440391cd103d113e0ba8a8a8873006417583490682011c295867f0a7e48a400987ff0df610cc21281f709ca020462581070d3a0fca219c1751509100e208840d0866100c00c80470a561384071855b09fa13fc2208439089b05d450444418726327436184a288730d2491487ff0df619fc175817503ee10945064433881a0d2420181751412283433f922905d61ffc37d8433084a2802219c019008e1384295855709fa02040828107010e0832201c175141214fc201440d8032011c4dc91b9245e14cc270840c884317a430b88ad107633f2206c40d082305d44fd440d82ea100e5048013140d027604e8a5a82f321fc4d0817907af0f5c518865914710f5e32d88ae872f0e244668c5720161a6c85d43898ca61eb462b90a30d424032149c01913022f4a108c21105260e241eb83d3206d0e261ef933e83f300640fc43798ad615cc45b437781f641fa1a5c0f701ce3762188cf4d0ee50b9633985e723610b465b68b65139a2dca161c7cf23e102765278a51013a27fa15ec541080509b626890da84bf19fc1aa90da8457356c35e41a985c608aa0c0c0190301060e00c8d6c8303065c55b4177821e4d3a024c26b05c6299200fcbcb0033060c00f81a9057a482416e92bd030200641b9804902ee09b44ad41a9857a007c19c83b3030200641b98049066a05dc468895d1206097c1bb87fd0f3625943f682f7219204cc58c90de8093060400f8019009206a415e8f15129e4af44d49157058506a60c08019003e0dcc0bb85190a9622544e187b90f360d4c17b92b90b22181439d845912c243d42f988470ca610344b240498302006400f83730a3209fc1968049057a3c544a782c30dbe26dc26984810716108442c87fd13d606a448a86530e3617b43a242c3803e))) (q (q (ReplayFast.packedGroup 6 0xe1e009887e863b14a43858cfd09fe49fa079c4f701e509fe2df82ef063a4002137c66103ed02de1d6827f004209bc05b427f870e0d7c13f8013070e05fc060438788be2f0c1c68b9725a230441c38a72871b302c539845f10321d543d08dcf180e13842ad83870dc230421c3c7c5181502de05b80c102e629ca05bc45f06be2e5c1c68c07070e304429586e1016e156a1c6cb9708be1a0417b84e10caa1cd45f38c0b0d1647fc4028c00870f149419a86590456302a137ce8b0759047e08f8a8a840705d408f412389a211c4414411f823e2a1423884d10a3e0d2429f867f24521ffc892841d098204dc1d2812314ce0e9c53e412389ca02041f6815d070618ea08fc04708b6158433540c3808e19aa060c96b018603044fb40c381860dcc8bb833b023e45ac4ca411fa2ee19dc9688771136903062928373127e0302061c37322ee030433b86e10f8a27da060d175023e26d44e280c101861ffc89287fd0fda19dc00189f700420dcc3458dcf13d2437c17b84e10711047e0108e8b1389030e01092770185030606089c481873a2c4da40c18ca619dc1b980c10dc22b3c8fb89f681830dcc33f865306aa151c0108369136a1bb43c089f70cda27a4101841d0f3a44943d087930ffe09bc36d84d108e200841b489b50a8e208456383590a3e2654876838d091e143406080c30c16181c091811f070e0fe23c0c9b523ee49da3b8c50d13c11d7613182591c31198622484550cc11d4689c81648e97112422a8bba8e8b48a45e4473b8ab63b3c2ab46918d22439a398c63121291ca633f87ee8e3f0104083471d89aa011c26d42a384e20a8c945471381fa0012387d07d21a64202381c65b0cb22aa224acd37092a4772360c1730a9d19760b985e88bcb05cc2a645d582e6134a2e9c5250d81142e64e84ff0ce90c662b39004860f229c50185d314e904fe47d8a72812b06245c5865d09b6175433b4073860e0bd4039831906b204fc11c8cd100c612b43e6804f008202540fb413f80e60c1c17a813f1dd207dc17b80950a161c0a04ac09502b21792384c6e322d51c0e5d987a50bc9142e02c850a860f0d64183836680e70c1c1ac836702ce05a42d082f500e623bc068804f010a01044608bb280e7059c0b485a100e6009c031870197222d3a37bc3391a251bbe33f87e485bf011c212827f0a4a0b7a062c4390a9a031411346eb8b2a18fa29bc1750a75146e2a481750a6d0b860c1804705c217bc2a7860906eb1f1435a42e1808e0dd4170856323be145a1bac4250d361534292894085c3011c147835502720dd4170869686eb0b740d583751e5e1d540a6872b15460412289c46303561812234c86d113e18ac31990b0844b089444f846e88130534234436ba66a4c6a0ded07920ba31dc81b412180ea06f2080c0ad0bda108a05bc4cb067e1b34329912f0b9a02dc5e68bd517862f6c238810109ca2eda080c3f70a360e1421f8408816f132c19f82f725a21394384836b0de20d141ac80b7150a30546128ba30a1a2caa05bc0b70a260484539810114cd144e06d8c0b105a2fd42bf8385209104862a28121172e24e457e412192f607dc0628b1d020310fc08040b794fa30045f58c1b173a146c1c284710ea2373a010ca370a2605cc4d380210ab602dc270812116f902de5bb81751696144c3c392d1016e2daa090cb7124422dda00cc0190241011e00c80468d97006442640f5803203d2363c0190ddd013600c804c8d6f006489946b580322e92359c01912911abe00c89b28d5700644c946a780322a7234dc01914411a5e00c8b348cef00644f9466b803230ca331c019181d198600c8bfe8cbb00644ea46178032308a309c01915f5182600c8b3a8c0b00645c245ef80322eaa2f5c01913cd17a600c8a828bc700645d045d780322f4a2e7c0191651171e00c8c288b63006457045ab803230622c8c0191511162600c8c088afb00645ec4565803230b22b1c019185d061e00c81868abf0064538454f8032291a2a6c0191469152e00c8a568a930064547453d803225a229dc01917c114e600c8bc08a6f00645ef453580322aaa298c01916c114b600c89a48a3300645b7451780322dd228ac0191691144e00c8b788a2300645bd44db803225fa26bc019156d135600c8ae889a7006450544cd80322b9a25ec01915b912ee00c8c1e8963006460e44918032304a240c019173511d600c89f488e70064596446f80322cca231c019160d117e00c8c0c88b70064613445980322ea2226c01914f510e600c8b68884b0064548441180322fea199c90d02b902de578850d167900860108b7116ee02dc00c8b790dc248845be402180420ccc51b4021804228da05bc0131695008600c8b790a4e13845b580210dc22df42ab83350a4a2ddc27e83550aaa48a432980b70ffa129c19c93610e361fb408d8b3d17ca05b428685cd012643dc578433382e6269a05bc65316fa19645b88b770cfe02dc3f590cd187a28da05bc01916f22ab45be83330fa614945f285cd016e2bc40488a61002e103205bc01916f22ddc2938d530ffa1c6c27080b6881b149c270838f0585100e099866d094d077e201840d0822072479884b51fe5074e0ef81d31ebd07167ea8fa1038a402a208cfb3096a3ca2206d00103923ed2201cf6b0e1e3d9a1a8cefb1e160efc78042b5810e03f4938425b8b9a) (ReplayFast.packedGroup 6 0x111c28d80c30aca012c22c834f15a61ff438d87ed043e11bc95e920900420cd4266826b0a4a2f9486f82ff040a15240b6828b0c81087e2b2804b08b212c428685488097087c28d83570095087e17a851a83d31964268922a838f0fdc222840a837f245c16c40ff81fe0d640d981f5047e1b8c3088339007a4af4272878b010207a405481051b2223bc0d2899107da4a9410c8581047103fe0fa81b306b24af407f8117866634ea07fc23f00524af41ac81b303ea1b8c3089209067200f4082807301a20c7c08b80ff037e05740898144837f226c3dd8e9f042d03fe06781f50aa2154c083850f015a172c2b883fc807b138411f803d03ea1b8c1ac821f038e0ee401e92bd0052074407f8503037e0cce03d80fd1141071e01e81f5047e1b8c1ac821f038e07da10fc9550b5d07ee0fd8eb507763af20fdc3d1078a3ac201ec359007a0c141b381fb0626149c270866b043e0c8603a8408843f07ec083820d0ff22464098c1f701ff087c1ee83cb0d12387201ec03d0a4e08fc3718359247e06cc95e84e10cd6129c25287e10b3219cc8878cd0807b0d6401e809101fe36641c740ff81fe041426f8359093e25540c9412d8cfe1db2088c4290c4a1cc207fc03d020a03440838381022204b41ac8527047e1b8c91f81b324de140444d836501fe46b465a84a281ff1a2c45684a1072d00f61ac803d026203446cc80fe82630d640d9812b026223bc7a1403d86b206cc01e8dcb016a033c7a1423f86de0d642ad8159158e3c5401c88c283f316941e883c51e65064e0c981f6836b15ac9b241b386b207e417a8367060a0f247729209036a08fc91f81b31d1600e419090d312ce08e40a0838f09c20b3c199440d8fc24742190c5ff05f60bb47b98291032e2bac3e28ae285f7196c32f8c2a836b187c0fc8359247e06cc0da82c921a6006c17d831908d10bee30f82fa836b0d640fc8367060a482430f923f0366434c11c81b505f71a1c41b8468847f0bd40fc8359247e06cc33d8e8b24120d9c7728321060a00841e4823f056e2abc61e87fd0fda322486f8aa50ca61c0c048840c856f0964010427789ca1e2c0408713020908fe51c89fb21ce1fac86690fd145d07e615b81b30cf63a2c0fc854d187a1ff43f6823f26c2120a11fc2b71d1606cc33d854d187a1ff43f691ed04ee14620fcc41105f60adc7458485062a16a40fc823f04ee17a22d4c1b30cf630f43fe87ed21e20ada242c2b7036619ec242878d0abd121615b92df26c21fac86681b30cf6121461e84d2890b0bec15b81b30cf63a2c3f590cd0cb630f42ec832f03f2174c17e8484890714d495885308823011c37292ee85f70b7490482b7036619ec74582ed0a9a14d461e87fd0fda3a4c958851904ee14c215bc2b71d16011c28883b3067213540cb81b305f60b2402382ed1eda16fc0f384110102378a17dc2b705ea032215bc3b306723a2c0d98f270c9a0adc17a8d88856f0b3c164815a852300840cb8a0c846b14ac02341b385ea06ca01cc19f0cf200e408341b3846a4674182915d01720d6c18182d5026e0cec1b782b703660a4421280d50e56200c5678562852304dc3718a9301aa1cac4018acf186106ce15b8623046a4674182915d01720d6c18182d5026e0c841b79209090606cc4b387810dc6196c87887eb0fe21c943a480d5141a065c176823f0522316c54282fb05060744270843d0b5202da3c0c235233a0c141ad830305aa457405c86230642482474581370cb643c43f587f10e4a1d2406a81f905da0a4417d8627a406164215bc623046a4674182915d01720d6c18182d5026e0cec90482b70c4e43fc06a46278c4e096450246278c0616f41769008856f189c15b8259141d189e12c8ada8c4708d48ce830522ba02e41ad830305aa04dc19d836f1d16188c37180210c4e28e415b8b6c8c4f3a2c1b786230dc60084904862704b227ea313ce8b06de188c3718021046a4674182915d01720d6c18182d5026e48243138aa7056f0adc86a46279d160dbc31186e3004208d48ce830522ba02e41ad830321ce1fac39290cd1e49188e11a919d060a457405c835b06060b5409b8e8b0a9a03543958803159e145a169c1d703b63faa11ac35b233a0c0c16982d5046a188c0488583087a243407f4623a33a0ce41ad830305a608d4745835b05aa27b40828621020600d4040814f03ee0e5c93486ec8c43075c00443c986b6497a1dec3bd1df23c141ea8f02877b0f2478783bd1dfd0f261e487808b930e6c98a85c8883b107431086230c4e42d23c0c3bf1df91dc63b8878121120eec8224781878a0efc8194771a0b2409c1e8906c8eab41ac82b83d120491bb63768fe71fd20f6c7f546ed8dda3fd41e890008ddb0f541e78ff68d130f741e28e3487bb087c1e583db0786387a1e5c3df07ba254210fc21f263a0f841e590508cef129c72986888cd713d43e74661a4fa099a32acfc11f9a12fc795463ba37643d2305cef102d6397a303c4b3096a3d2222dcfb9039207120c9c45b10ee064c4ee45a59e823cf41dd8f3689ef17443e59248891f080c612448988921154535445f8b321a2222dc87708b60f4c1dd8e1e88b7384c1e3902085cf0b9c2a7441da18218bc85c43f996122f3452c8bdb0a1a2e1a0e7ca59179a151405b8b09179a29645ed8523039d0eb693e839d0c3612221c6c4f70b49)) (q (ReplayFast.packedGroup 6 0xdc040815303ee47fc376820306c2073c008827d11dd0f2e0028155008e13940238341046a07cc00280d70da217c44648003137207dc0ac91ff05c207b4101860f051b008490c828c84071a2c1018770868f063c45e41f381ae001411a80470682074404084e100f601d427e855b068e07cc20184a50cd21b0c0d2812b124d035e0028047189618ec06b43c5811e040a002c3c5000a08421e2c105000a011c27287630325085600e801701b903ae0928bd4800b0014075849d0429001600281048777011c370836e842b041c11a8341015a1a72002c215000a041a10ac107046a0eec87a83410d3a02a40758047020a19ac33b8215025623ba10ac3bb068203ac87a80a9046a011c33586770da2085434e8003137200c40998013039e22441e5844307890f2e1278afe878b093c58040eb846a0d0436885cd00d61b3487a80470aa2041c051869d093203aa1ddc23506820eec24e92750d3a041a1ddc2350682041c056869d0ec219b41dd815d02860be21ddc047074f1b842ad421184220fcc0fb437988aa07da1b6c6330c523fe2101c7a3040620b21a8c48f17a90a361468406868f46f422f839e844b011c1124333a3aa47cc11b4323874e07da062c0c50d2d0c5657a91d11e250c4604088a309ca1e2c068830d07e632b431c430d9c9204c217fce490c710b961728e55041239c2172c20704163e0a170c75505c20eec1df908685c340c41e2904285bf05fc3d142b9867e0ae20fdc1fb1d663ae41df8ec085731b74367413187e204c2137c6eb0741064e1f78192844b08144e1807305ee091c112426b870a07da134c4c709da131212fc54104bd089689b82ea8447196411541ff8cfe208a04cc09911ee25820f6c35103da3c141dd8efe83db0f140f641f983f23d0479a83bf1e7107b61e88ef883cf393c9a8419b820a270a09ec4710fd61fc4942891e818b1a6c3e2847280e7006c2ea405581ee03ec718401b8036081402a85e5018a0ce4196817300e6012c36f83b3084a1b04089c1a9242901ce00d82650409015600d92bd03da081200dc33926c2006c17b90c906160d14039807500aa187c01f8113068e028c4a582a50306194c94b91fa822701cc03a801b21920c2c17b83390226028c10a89ce8227015400d90c9061a01cc0408339246e231c9b08112822f1134687869a82271a2c0c1813d01871dc40fb407380360bdc95e80311b11015602386e5018900c6083810501462fb200dc01b067200c48ce9361020a4b3c6c44031803643ec1868339233a4d8403a807b010206e418880ad056a032490c81a504d63aa4025826f0449006e02380c50dca03141b1936106720c5415c81f500e6006c10b82190152179c45b914d006200a441f83ee806303141b182b903ea0ce4039801b042e02a49b082190bce22dc8a681050172011c1bc82e50c6e444c6db85cd00d61994111861f007e149416e80df03fe0d7c44d831f0226057426582df0a8e0b8430f82690e821cfc399916d00aa00c40ec8de71e463e047d183c70f5d00c66ee8e3d006237aa02ac1db03ce379c0618ddf1bca10b402a407383ea4d8408b401b80020ae4062836326c2006c96b800103ea0ce48ae8cd100e6159c18f819b0349006e15c81f526c2187c01f8525018a0d8c16e83390b6e006c38080b901a2180418f84530226226c0ae84cb05be151c170c3550db21ff440187ed0e56446c0b886090272145a16fc44d0a9a153c2a1865b24710ae69b082df19420ae216fd361020a4b3c15cc68b05c109ae10a88aa818b09ac10283391e3a011c8b5836f05ee0314113869b0c26477c34b40c586de0bdc02383391e3a031415c85ee818b0ce41b6834506de0bdc8b580471e3a031421288410a21031616f854d0a4a031216fd1df05bd0316340894124ee10e406287ff100206ac30687530e7a24b443342b98c1211b4240426b867245ac0f6c24d05d506a6340834f05c609ac866874f03521d6436a82b90d3607b458a42058a7a270c17f86af064611d419d82050d560d6486483670a5a0b743208372840b0c8c17f824f04090c8e19a852505fe1abc4e1853d23ae49dc29687fd066e0bdc3f691ed0d7a21842f542ff938614f417a83571d160d9c296833b08ea1f141b942fb8cfe0dca174c2fb00410ace29284f6843b05d422641af8d02181201fc03f040a012c1078427035d083e12b85d4835f00ac10241a789a2208a01fc205064600fc17b9137056500fe0258205064617bc06f8681043a0ce4159835903ea0ccc01f91550dee20d47a182b50d16030e7d181e71bdd00fe025820501be0c8c28885ef0d02087415981ff067207d4061826b05d20ccc1ac832d069e1acc10781a7007e06942c285671962334421486010976150c36d87fd0ffe1d1c17f8753255e171415c86570bb606bc3d3420f86b2445c88f88a1041e48640cd858e866707d41ac8339032a455437b9299106a22c47a182b50b820c7c43e85dc8567093434b421d84ae1352102c205043a0a2e29b842484730c0411e421d840a17bc25d821d257a1a5c212850d0ac5087628882e3084a19042b142058096081436f82b3008e136c12191570d550816023870481871354049809b043a1adc331404b80961164061802104d60812061c0c305ee146a10fc35f0025081606182dd009611642b286f90096116409c85488187) (q (ReplayFast.packedGroup 6 0x1ec0408529029a054c0e18385092e062c486838101220b040d783550b9a129c0818653011a07241798013064a02fc35d81eb8fd643343a28acf1a1e2c120e4c2f906ba0a5c14c831e838701bc0ac807500f602040a68153032906be3308466832b49bc27e91b500f20e040c5d31b0fb60be203cc55b24de13f4294846704ce1b0c253927c80db0564037806d00f2062c0b980c1032a099c2f991b4832b05d44ac418b90460a6c13385cd02e62b3c3fe87ed02ea2f9415c407980da0564037826700f2099c8da85f304c102f63c7818a80f317b4130406d82b201bc0a9806d00f2257c4b18823032a02f44b281850ac2098c4ad896d044a03020cad1ff0f1e0c8c44c905c80f3208c0ac806f00da080c01a814d02a60b7403c91ff0f1e0c8c0ca816f1e7501e6101854500f202f48d0823308e2134412f867f159e1ffc89284c302de3a2475f848b061d01b60b9806c832b33dc8ff878f06463aea036c15900de05340a9806d05e606540d741b982fe29420d7c66b2636208c345856d0cfe42040748ecc832b01bc0a988230f1e134405e80a782fe294a036c15900de01b429482dd0ab6155c36e8533104619fc053826121ea194c86d86a906921f74528876f03f9029e037882302a6029c05e878e814f05640a9814d05f201bc33587db0ada01b42ad86dd01e600d40ca83710d861b1457a8e8700124cc430a83ad00f2029c2348290832b43d4130406d85f200d40ac806f029a054c0ca926f09fa1f6c2b6806d00f2029c130406da4de208c01a806d0f8647fc2f688ad0f4a141c0d781ed0f1e072432a41af8a5206d420682c3074106560ac91b500dd063e4c2898d131e48344cb406f80de0bd44e1806f05e6011c06f82f5043e0ae428a857d0f8a152a037c15900560814040804700de0bdc0c785ff0d8e226485083db0f1e185a0c7c02b040a01bc17b801b010205640c781af032a02048ff41af82a60564254807500f602040dc8ee71a6e0d642b38967073e11e448641958c9a18b444c864d032a0f0c46541959f86070c7c0418f8056081403782f7003619340238075010205643f08d37229e18b40c780fd119600240f983c303863f0a0c7c06f00360bdc326802b040a011c3f08d3701020564316868d00ea453c03d814d02a6063c2cc849b073e06bc3248321012206520d7c1f3119506560f686b508e606ac305418f913207b42d385b10a2e30e452f40eb9f7e070c7be406f85f200ac102834d008e01d403d8081029a05640a9833d00de0d1c3f4899b23fe186c075406f82b2053401582050102011c03787e91c9e47fc075c6e90d16060c83b90af18724132037c02b040a01ec03a834d01d601bc0ba824b0d3501be015820500ea0d34023807b010205340ac82b9066a0be419e889907b20a4c037854b035e30f43fe87ed23de2f942eb85cd0fd2063c87b406f832a020444c801f0c0a0b74037851303d6400c39b4293867a0d1c3f482930c590d361a683ef07e7095426943ef82ea0d3617c802b040a09f4023807b010205340ac82b90c0a38642a5889907b20d3405c88ef0fd215f44bd85d6869b18142a5834d0476007c30085450db21ff43f68e932562175c29c87e912350f667ab84ad03da15f213ec27d1c32090c231402b84ae00aa1dcc01b21e214d21d5c3b9075507de1ec81f687ab0f540fb407180e207da1f6c45703ed0f8622581f687bf11240fb43dd887e07da1edc4d903ed0f4e23081f687a30f4c0fb43cf899e07da1e6c3cd03ed0f1e1e381f687870f0c0fb43bf877e07da1b6c3e103ed0cce1ef81f683e70f6c0fb41ed83e607b2008c36d0021088e8a683328247147411140958b9a0252039c349024500ae039802a85470bcc15143cb8a5e100a13dc27b25590ef68dc8046870b48bc02342b9817e271a112c2b904490d063c38046861f14fc3bf423186b608c2183c53f12650bbe29f898885c3053c187413b827615da146d1ff042102f626f866b225502ee05e80ba84ff0f3c0fb427d84aa092c35342358fca208c9638782846705d44df421982ea26aa101c175137907f60b98a5883f705cc52741f9a1920cdc09982f706161d420f9c6071e8a12fc85141ed9e7a417425b906c827f0c1c09f41cfa2a61bc468d849b0cde0e7c4528734825318e423480c0823f064c774863c81af1a2c1cb400582ea2f42001c047000a000c37083bb02b2156a001c11f000a011c4dc8081046a47fc0f9834101ae17240fb800304c6036c0fe874b119d047e0028047010208d48ff81f30682035c2e481f700ea01ec00180ff01d6007413e868b0ee21e8c00981290d1e047c0ac814f054a4c6c0fc81cf03da13f4361855883db1f6415a816f03f5073e24482ef1279047e04081f700ea19ac204817504fd03ae0c788ef020500de2dd81f6802340243158ff68007004400280d703e6000c0728047137202dc040815903ee0eec01b8bd5179a16fc1c2843f205500de0ba811e8023001406b81f30006039402389b9046a0d0435885570ab6140c37086c3002202040a981f71d2e1bb410c836103ea073a008c08103ee47fc0f682030022008400980ea802308cc17981cf06c21bb2001c1f301ae011c00289b9046a0d0400186d10be223241e58011010207dc8ff83bd05c2080c40a828c8023011c11a83cb03e6001406b83410da217c446480031372) (ReplayFast.packedGroup 6 0xc3a03fc20512be0dcc08582b9159e1ff43f684e100fd05ae049816b137e08141b9895f09c2069c049816b137e042e10284e1245e042a0b5c10b02a60dcc4af922112a60ae4112899882170dcc33f895f06aa26f429980c10c0648a43ff9125021626fc0a6847109a21304387851f06f9042e060820506e626f44af816b0996137c19183df021505ae4de80c10c060dcc33f815309fe13cc27e816b04da1c3c373844107bd05ae102895f06aa0dcc91487fd0fda054c27f84f309fa1e3c03f82b90882156a0a9c20512be0d541b989bd0a6626ec1fb816b02a6030430184430cfe48a418391e9100626fc19184df0e1e12bc291875a82d708144de89bb07ee257c1aa83730a6619fc291816b0182180c2219229060e1ff440089bf0dea1bf421b84af0646137c387416b93760dcc4de83f712be0d540b58307137d05ae102837312be13840b581a785722b3c881807e82d7081427083730cfe26f44dc86dd12ea027c154878f064639bc3968e8282a708140b589bf09c2054a0b5c9bd13760fdc4af8355060e0dca0a9c093137608141b9895f09fa02cc29189b905722b3c19a87fd0aaa1c6c329816d023624a20a6c9bf040a132c1b9847112be26f4299867f09ca0c8c38b407f840a13f486f90f10ca62664099892880db05640a6806f00da054c17b80bd010201fc408816b0182069c0b483a70ab60d8c1b2866b0cea0fac4948501072a1924930831f0b42023404491a8834f020440882f702b22094060878305d217fc1bb84d122f905ae037806d017a16f40b5808105ee05641e085bd0ab61b842ff818504ca0bec85d418587ae05cc4d0416b817a0204036806f029a05640a983c1030a05a61f287d6817b2264036815900de0f048ff80bd05ee054c0a682f503da069c0b4855b0dc205ac0108a8b174e477c618416b82d60f0c1ef872920d9069e8ff818583da1f942ad416ba112093c12c881b01fe20720b4d0a31e1e1db40b58f8501fa39fa065c037018102f6036806f02b2213a04dc09b149d01fe0b481670b4101b605e806d00de05640a9814b0a4601fc04980b3030a05cc0bf81a70a4e06e41fb844510461f5c1c181c70cd61ddc3bd877d094e433437d87f30ca60dc40658fb121be28541798a5b0cfe20ac51486d303f9069e049882303f605fc0b9852305ba06e41fb81a714520bcc51d8683052226e40fe860305dd069e1fb85231f36247c38c4185817a01b403f80b300de0b740c28823035a07ec0d389b912da19fc0f441ad817a208c0c2895f00da01fc15a81bd00de05640a982dd0a4e06b4253865306e2002433f92a30ffe076c56841ad89fa19d20c2c17500fe024c05e814d02b206140fd882309a2254c4cc82f304321a2c4984185817a01b4037815902a60b7441185270fa2149c0ba814b0a4619ac16082b7094e266419a866d035901fe03680bd0296148c0de807f00de05340ac815305ba06143358823056205cc0ba82c113320bcc16182b707960cd40d642c382e6086441181fb074613446588930858305d40b9814b0a460cb415b80e503f613440928618856f156c3358527094e194c2aa867f159e06b43ff86dd0df6490c06042b1817a05640a6806f00da052c0de818507ca208c15b895f064e156c0a982b102d60b0c160896285873c2476e84b51e010b064af844301821b744b692a32206349a158c66b10460adc4af855b0562258c1fb844301821b744b68349060e4a8c0fd87fd0a4e4a7a15bc17f01360ac42228a50856339b473984b51ca1061605e806f02b2054c0c287d703f5069e160895e830b06140b980bd029a05640d382f30432208c34584d1126108ce2a3835502ea44140d641a7830a05d405e81731332049423f815902a6197c41184d10cfe0c54788418584660ac40d380bd12b6257c0c28822834f0adc05e82b100da01bc0ac815305e625740d3809912be11fc161887b0fd643348598962858726e4160c26301810ade05e82b102b204940b5848712b60bcc15b895c856301b405e814b02b205fc04d82b1024a121c51482f314760ade15b86830d163a0a15bc0bd10450ac605e815302b201b40a5809b034f069c726423382a6056414c80bd034d06f605e81bd00be020c01a815902a6208c44c878f0b3907ee053823312c9029e0b980a68297052c0bf81fa85333dbc73441bd80da01bc0ac81530cd606f4149c03b03920e720dec159017a06f2148c1e914b5097e0b981751ea106f6411878f032b22640de40bd80da01bc0a6815902a6020403d80bd043e065433591ff03920e1c2cf85ff04be0a448188c3920fd0a461e18c772075097e831902504fe415a0e4c5270561070e2fb83bf206106561c28003113219348ff80c303da06d4869839f031606540cb82b6832b2b0c55d8603064641a20c5cf911f0230e47be40c397b6096455f40bd8102056403791ff03160bcc03d806d02a619ac05e859f0185047608e858d07860b92061c1750d161e8c061418b80de056433582f300f60204036806f029a05640a980bd012247fc345889903da1db485140bd8a4e4cba048c78f07b62a02036c06f029a05640a9852900da020403d807524de13f42ad91ff038602f410f82f326360654345890d0702024416081af194218dc3338308817b49bc27e8a5114aa0c8c0c583810179070e037815924de140c28084fd00ea))))) (q (q (q (ReplayFast.packedGroup 6 0x302077d0010bee3fc2076c06d05ce01d40d982c523c5031e4d083d70cb2220a04bc0510182081477282f705ba204404b86e3040a0dcc17d868b0f1e42bc27c922a812f0144060898b040901460228023066a32243f590cd12c62b3c1b94023866a32243f987d50efa1fac3b490cd0ba2148c1fb90d50886180c2a182b321fa008c68780ed24e61dd431a8437012e0efc25c8051018e479c1d5404592c2151c19789d9071626b485387fd0fda437c8f6865313a609144ce80ef1376081417b813309c20114254438b848a26740778e8b13750cbe122899d01de26ec10286e1065e0da44d6432f848a267407789bb040a1b843d589d312c21a0461e87ff224a373c1b9424592c209140ba89ba848b2584102824513a613841b987c5074e2762122c205071626b496889d9065e47bc3f88795048a0dca1c5c38b06e50956712905b066641ba0d6c3730eca25d41f7897104aa25f40d6836907fa25cc1ac896f12f2255a0d6c2050dc2260c0d6835512ad0ff61f78ac712e109563b2897507de25c44ab8acf0ffa1fb410282f709c204cc0af8165074e016c4c190df0ca61e2412a43ef87de260c3e2895687df081496889730ed6255a1ecc4d3013e157a1ccc39908c50f260fa8873046d0eb61aa83490a950e660ba869a86fb0d4c94b8d0f0dae19fc2d542e780560812150c32320b90976018854b05ce16420e0c6590061039622d8f72812b02542fd8428808b081402284e509c21bc2022c1c1054203943b0804507463a2c12e40e5854e03940b242a182660704745833705420594139883302bd07061028ee50e22482474580c101b61c1c34582fb03810dde32c896c86e303f421185ca829b0dc40a6827f0786408a1b8d07b207231dc82f436b8eba012a1aec35d06d6419c63b908286d717e41df905286bb40fc81185f720590d361e983ed016d0d064b6817505710c9e0b9813e8413082456c432181be087c15c431b84d640d218ac63d01c6064a184c305060234ec11e8f8b08790c1e0ba8be5017d0bbe78f815c85d721fc2ff8586830f1e3c6f4400782de001c397818685cb420c1e88e3a85b717e40fb8e2a858719fc91491cd0d490b0655f8abd156227fc4bc8a9480932f6c52c8bcd170e2c240248020856f02dc61085d915b10a4e2cf838f05250ac61ef837917750a8e67382f085373a542cf8106846708cc0fd4291a206348a023c0470a762f948f692b10b9a175c29c81410731069e02382048033069c00c42879fee3f9c1df8fee84db0c8c82842618602479207dc0df01f507c61438f0c81f705cc13040f7849a416202cc05901ee3b041e18ebc81ef07cc3f18eb880b33afc75d85f71d8d002e07b80e701f6002c6ea80590017002c1078d0101be462c8d08df300da05140af400b81be083c00581f1234203ec6f9806d01b2482489b8791005d07c607d80e701ee375402cc0fb01ce083c0368ea51d7e1a8c760400b81ce00ac1078017001601640f8813505ee0dbc3708eaf1dbe3a9a0f8c0fb01ce03dc0f8805f1ba907c6107802b0a4e03ec07880e701ee1a2c13681f100b6375c6e984b31bb509b601580df0f0608d43f2923f06de0d64036875f1b8e17cc41a4059841e019402c813084cb05cc02b425d99620e5a12dd313072d09569a08928848f44341d0420f841e139406f89c3041e139400d82550baa091c1754255841e1394271835921920954078865d12a6179212ac20f09ca006c365420f84aa096c00d820e84b703ec07880e704aa096c06f815906de1f94370814f09c209741328ec123fe3ae40f883bf036a45ec7594265806a33da12ed1a91cc239d4728805904ba39b41df84bf1cce39ec0da917a84bb453c989869f1cf1096e07d80f7113238a212ac25504b507f60bf81fc84b703ec07380f71baa037c41181b90ec60c8c70d4257a416064a12ac0df21e6226407d80e71d8106e60b981b884333e3410c424d849a1f8c61c9044849b428c1df903c844f09941268257153d0316062822684a71a1430242258886080e10189628433470416b4217864610e20f4c00b0741073e13b81ce83b705640a7836a838f47fc3b18104837b0b6c12941ad953648a20d5ce3d210e0f1c83541a784e20cf488b81f505b61f641ad8127042d05ae38889cb102e1d32018c00103f600044b285e900622a14371816b1e2a093450e416b940e000412b896480630004132896480030004542816b14a600c45438341049e2872018c16b14a600c45038001150a092450e81b314861a4453b416b80022a14018825d140d00c600085e90062287407f81a714a500c6000824f150900062f4816b140e000452980ff0dc6203450e8357148606ac34080310d163f8a018cca1006105ae2f4816b04aa294c11f8243143905ae2f486e304aa294a000c35f03f6000c0d381ad06c205ac00081bd049628720dec5e914861a0453b90b30ffe1bec0de84cb09ca226435641bd94ee0b6c0ce83a314da17a454083110d160a3419183dd20b106b60d3835f0cfa07ea0d3c263150905ae1af801303f500061af81fb067a092c50e81f507920b6c18d88f9000224441a38217003a02b412d870d0545054e1ef8323006e41420a6d053187240b2085d2290af901fe0a9820512be0d541b989bd0cfe05ac03f89bf029a11c4268851f24420ae414d80c10c0648a438787ff224a) (ReplayFast.packedGroup 6 0x6bc01e80788023004401781d7242106461c781c880c701d4040811709fa0a4c0c8810301ba01b403d8063226e1a3c4a58217038b000c19f911080c701b4040821f00c6044c10b80030c9a00ba031c07501020ec403683bb01fe06542fd864d038a018c234419180ea040c06e8081076201b403d8191077600f495e81b30d161c8417485ff035e0a6c12690728323020403d8075032206bc03cc38f00f2085a0c8c1030172045c27e808100f601d414982990026252c0e480b7089e10cc1358190853302dc1d88a59179a2f6c089835507ee0c8c14c904f1b3a0e3c155c3cf128d0a660e48bd505a206461e78298822f020408b81910302074403682ab04b716cc12d42fd876a096c8a742d581a20aaa150cabb157e079415042d185a22f5208bc11704d202040e8829b03290b4613580b6822f09a4040811707861f8c61c81d1053640aa130d19d03663b9c130418b83ae07940c540199316006215fd13100310a4e149801882d305a400c416b82d6006215dc811003107260e4801885672fa400c41cf839e0062158c311003101e603c80188553272c00c41af835e006207fc0ff003100f601e801884ef09dc00c423f847e0062147c50b00310a2e18e8018850b1c2400c4283871a0062140c66b003103ce079801884fb1cec00c41d183a20062139c2a9003100b6016801884d349bc00c426784ce006212ec70b0031094e91f80188487311400c422f9716006210ec9b90031085e8da801884273b9400c420b8cea0062102c74d003107e62a8801883ef138400c41d38a4e00620e0c4e5003106fe36e8018837b1b8c00c41a98dc200620d3c55b0031066e2ac80188323155c00c41838aa600620c0c52b003105b62948018822f0064937808103a2045c13f83d520a1045e14d901d03e64082089c2b1016e0f745e6410b84fe3f92076c15f00da0572068c3a900060b1a062c2bf24f9027e1ac915d060a05641b34095877e4152037c107020a04c41088065083639242344063819a0f9a025c0190a4e21d201fc03f009638c42fc8e3e809707dc1e89088807f411470b8333206500ae2fb83cd1c61008e17d8094803f3cd479c83bf1e81006e1a681d30089006601f802b034e006496480190056081400d81a7003e06cc01184d509a6135c29a83b90fd61d3c40c85b0804700fc12c804a803f00ac0d380c5007e093c0254019833601bc04f802b040a06f401f804b003e0874011837b015a006200fc02b040a06f401f801f00c6006204fc02b034e081410f854b0afa14541aa82d080c700fc025802b040a024c056806280df00fc1b54063856614e2023c35721960eca01fc04700de0d540cd80630c3e00fc19a802b040a060c147801b257a027c6fa87eb23da12f42e785e3045e124204fd0c906160bdc19b813303f20a9415d8653026e053c86f81050fd602e4940406f808e066c03183370c3e00fc03790df0ca603440e0406f808e153c03787ea80c7187c023803f066a066c031854f02261532031c61f008e00fc0cd80630036135c8ef853480c7187c023803f013e046c03190f10fd6433493b837480c7187c023803f00c600ac0d385310c121a0493b87fd0ffe1fb489290df0ca61b1c64d80ed0a2e04e410b826881db1e3c28b409f8c3e00fc29287430c1249dc3fe871b0fda0bc41058be480c7011c0cd801b00c61fd437f87eb219a187c023803f0a4a0cd40cd809f05e2046c076810b0a9e06a42a6410b8c3e011c01f852500c61fd437f87eb219a027c178811b01da1fc43a4833506aa49dc30484d70cb60a0c17e818109cd027e1ff83d9013e49dc26b40ed808e066c19b82f721920c2c515406387fe011c0cd861f007e43c486f91ed2562194c0318483097a0cdc068c2f724a101be86690b30899018e023801b0335011e0238e8b0056069c0238205036603141a9819100de018c068871d0cc6027c291802b034e10941968353040a0bd42b18acf12a61ff42e3871b25c205b408d8285050227943c7892a81a3189c068885f0f8a1622068c7c50b61018e037802b034e011c10281b300c6109408b90f080c700ac0d38047040a06cc062835706fa200c17a872b06ce018c08181051236160c076843c80c70c0c01582050172085406a813701f20b5403185b502421e7a037c02b034e011c10281b3018a06441218534808f06440378e19037e011c015854b06aa08140688104808f152c1aa802b040a01d402340d181a2011e0239103021506fe13e819180de00ac0d393610a961ba41aa81910a2a0b442be4191805608149b0801f0a96069c15c84970a72064423182130af90646179819109e1045e881811680df0d7c01581a70dd208140ce835f0056069c374820500de020444c8361201d067631f863d020a041c0718315026232b42718418833706fc0cd802b040a094c0de83f30a4a067410f42538336098c02541bf82ea066e302801f0a9615f4286846304a60eb40158205034e1ba4085868b100642743959307017210bc451819b037e41da125ceef114506f601581a7051506760158205066a069c3748175043a153c12590b307321ff40ce81bd0fda09cc35f8d230d1609742e6865308ee20f21bcc03b0e3d0cbe5fc863e85cf157466c85b6848b00a427841d386f20d3406041c59bce07cc13f8f7c81cb03940e981c48253038409441fd83fa)) (q (ReplayFast.packedGroup 6 0x1ae1ee831a807b07dc0d3400d801a05340fb814f262a064c903803f0ec60414377400d829a07e40c180cb037a06fc07881f70116023c035815502b207dc0069271007a47046fc80c8807b051c01e81dd054e05e201ed1a9007901ae2e6806b0b2619c4323800d09b9023e065814d011607dc07881bf037a064c07c815b011e2a842ff803f05e6035a07cd1c102ae3622058c8350761023e3f281f7037e06f4265815b011e02c4179868b01ae00fa058c2dd0fca06fc0de81790cfe14fc3e3408f82b607dc05882f310fe023a058c68b0315023e0c9876306960ae44cc87c512bd022e0e3814d03ee032c0788637037e06f40c9815902aa01ec0458147011e21fc15387bf102a0a9434582750349023e03a815502b2173403581bf03f2060c058868b036a03e434382e10af2335448688d7011e04ea07cc5b501f2205410f40b182aa05640fb8637037e07e40c180b1043e069603d8075054e4ca43df857519ca20542dc830b0856259c97140b180ea3354328890d11ae087c04780b12645022e0fb85cd00d606fc0fc81830b2619c40458646828f051c0d285f918ee41aa0d2d0250bee410a0c8c1c70325052e0a58f0a831317dc79b40f181e2053204ac1890c5202520a3d0870386415a065c191029a032c0c980f183ee4c52065c1a5056a222c0c88147029a055400d934501e20efc0658e6c81e3399c065c0f1019506be82c9089077e40ca0d2c14d032207dc98a8193028e1f9400d8191032a06a42fd814d0322051c00d87e5032a06a47b482c71eca1a1c0ac82e726d2226416b8f4120a23f14760843521090656061817704d9051e0a68191028e064c0aa81948117022c1e284dc832b06440a68147032606542fd81a90d8601ec0ac92bf054e087c089802e832b000c3738191028e064c06880ff02420ce40018f65029a051c0c981f702b243ec1858ce5243203220c8c2d50e5a1f9441c91ff031719fc01f41898c5240ba0a6c14d051a00520a6c88b029905de01b81fc829b03dc098414b9e020efc77d414786f246f208ec5df0bba37ba08bc10b0fca0c8c3c7904e82170f841ee8044802b00540ca40f790720a3206bc2df05f5033e061860303f9030e0dc8202815f0c9c0c440a382e629f2048c8bb03e101e601d805f07ca020a00ac01503e601e200ac015078609fc8104015812240aa006c00d002a020a048cc3920a101e60ca87e307aa407202bca5108a22962025c3df07c20302021c043018208940224043829611140dc403d84be0ddc0fd401180ea02041d8806d007a010c300801100ae18e420c8817032a062c03c401180960204036803d0e2601d41d880590086180404880090146004431c8419015e0652008c601002200bc2188bcc8147190c8ce409180861804036803d0e2608ec048807b034a19342b3913f06b61252048c04b010201b401e871300ea045c1d880590086180427984fd0122065403c82290316205c31c8469115a0a7c051913705562f6a051c57f079e2caa048c06d0e26020403d80750832073c116863908d202b405283810d1e252c98d913908ca160c1808337047a0fe2025c0430c0201b401e871300ea020408b83b109e613f403d821f012208b402581cf015a02941c0868f12964c6c89c84650b0608e451e4091832a0d8403c404b80861804036803d0e2608ec08b835f00ea02041d884fd00f6030c04880a30095030e021860100da00f4389823b06be02b402540af83ae01e603c83c3021501e67f38c391fdd012e0ba930c808701d404083b101ae01b401e8713034e01d404083b100f6010c0df80030776036c88690d31e36012c1ad843d12360e7c03c8899228a1bcc10f867f0185012e77380c8808701b401e8713034e01d402180db04c21b9a021c081008601ec03a83b1034e06f403c83a1036a01b430d83968087069c0de806d007a024c08b85030a0213cc27e808100f601d402580a5014602240e48043023604cc10f8325068602fc29282f10e4603243fb8ee705960e2435e404b810201d408b83b1034e18dc0de806d007a13fc27e807b121a02440a082a91dce08b4064403d834e01d40408117076201ec081803d011a033c05780f7070a012c08e80d6809706f4281850109fa01b48e380cd0c6e3e2c67e81c9028e04cc16b804b02ee086c1a1411d81ee180431c85cd023a040c01e80cf034e03dc0de8355070a05d40f58306823b069c081803d019e03dc0de811d111a294208ec081022e069c07b81bd015e040c01e80cf09fa01ec00981330392125c74c40f7820600f4067807501020ec403680db01ae015e2bf80570f1e226480081cb06aa0b0c7e582c50711035e06b80f720fa1f8c82a40f783e617dc83040d7a13e41a41e19084815f040c01e80cf015e036c040807b035e0a6c00e8075076201b40ca80630776047406b85fb0c9a3c6c234814d1d1632c405b8721056e0f7407b40d780da020403d81af034e1dcc9b0841501ad047608e8339068d04760ca85fb08d2053408e890b079e2b8a057c08100f606bc14d81a700ea0ec40de8078807b00f40d381bd022e01d408180dd121a02041d884ff09fa01b403d8091035e02bc0a0816b03221a2c76880ef06c20a843d18f99040e3a0a0c8c68b1da207cc1e1824081230a4c0c88079832a018e048878f07b6001201ec07502060374040807b00c6) (ReplayFast.packedGroup 6 0xa1a00ec05f03e100260b78c770bf23fca003c007005a07dc0e0804f00ea0024727917b0ace477406440098382071c01680090426001c00e81c1024a1a2c3d1815720890026027814f005a00740e08009019a03f421180d106ba18c405b84051cd617dc73240d18382071a066c1c1003a00b4003804f029e00240e380df06ba18c434587211d6e411407a902680130334081881705a60022066c0fd019a0034068836f05b2049408940cd838e08140b7850507f6243498d921911320672027c1c1032207040fb802d000e04140d1856719823622003c02d000e00740fb81c1033e068c0ee8155029e01ec10c816f009e13d427d818102da060c3ed863f0c7a11f42fe80cd0aea17842d682d6809f07040fb81a303ba053c03d8155009e13f428181f90fb618fc31e80cd0bc23e2c16b40cd84f2471c1ad88ef024e1882027c07b00ea068c014819b0202003431c804f019a09ec0c68cc323f224320c6c5090c9e192c8e3818d046103362b78f8b23260b5a027c103009e0dc4066850f19f20b5a080c1011e3606e4102850507f61f6c48641b981fa18820d1c3790741067e003802d03ee07040cf8107020a06d40c8829b0b2a160c9488638833f15a42b38007005a00740e081f702aa053c16c819f0536165431c861d036a0a520cfc12502de067c2fb8699036a409a0cfc19f0b360b4c7be419f8ad6084c821819d0b2e18e431f8f8b037e063440a887e833b075c7be416f9fd617dc7f241258b860d842fb8fea800f00b400e800707660d5c0d983030212067403a814f034504261d981f703820a6c1bc83a1036a06340a78583020d001e01681f70382001c727829b06f2186c93e806b020e04140e78093014a160c084815b269a357c4a5406b83ee07041bc927d0c36393c0aa84e9054e087c0e68021179a0d445ed812506462312003c2ad005a00740e080df033a05540a7800701fa01aa003c8991fd63cdc75a836102de1ea4003419d8382064c8e081e2805b07dc0e0802d053605640c84197853604140c9819d1dd2003431c40eb83ee070414d8105032601948a780d10b660734390803e805b0564083810503ee070405680ab005a0bdc17a819f01d6106c41d83a1045e07342b38cc1023e04b61748586823f06f413740eb805a056408380ab015a0bdc0cf83c105ea041400e81c101d604660de811e81d7064c01f91c10e4200dc075402d83ee070408c8e4f0059046608c81c102b2041c20c802c823305640838093020a07dc0e0802d039e00cc10f8109033a18e40df80cd05d5042610f81f701160d42019c1c102b2041c05581f707420bcc65881b9006601263d18175025900ce0158e3f03b23e8a00ec383003a00b60ac81dc803b0e0c00e803305520fd421180ab014a22b444787150382071c01681f700ea05540a780fd121a046498d87db06060c2c18981cd033e087c1b38f43001201241608197077a0cc45a28b47169a0af4514403383d207040fb801d038e17e463b838300520d740c98d7502b201d40aa814f00f618c47f981791e7a02dc1b081090c7e084c01981bf03ae072c17681471f023f0c5a093130b363a6a0f4c1c1003a071c2fc8c770802419a00ec1c1038e0074016c383032500760f583ff038217e463b838303ee05640aa814f038e07cc0bc8f3d1fe604240198147003a0dbc1dd91c50bfe02b495e832b005900760f485f918ee3fcc1b0838302f2007483682cd0d2a41aa00ec5f918ee0e0c86990690c56251c00e848d1542051a0f9c1eb0382071c03d81590bf231dc2f692bf1fe6075c7c041f19f1e18f20f5c1c1001a071c0f4c5f918ee41ba0eec1c10321073e31881a4839b07040e68469020a3ba40c981c108d2187c1bc8246839b073c0e681c106ba439423441cf88d2070401d83a10c3e44320e6c631039e17fc234862f039a05640a78f4107ae05bc45f80cd1d81073e00181590c9a18c401741cd8c62421a0e4c1c102b906960d281c91c4238ac2fb8e3a8393072419983c720cd072684183cd20a506960d282db05c906960d281c9238207347e841c99c7606960d28e15039238dc0f98e2a839306e424e81c91c8506960d2833306da41ec19981b9093a423c0e4c72d273106e61d881b9075d070e0fb8243076206e62b381e8834b0ccc816418b87d2167a0bcc1790bee17e477c41799e0a31dc77f41578bee409a015c02b1c460ccc82c401d82ae071c01e8379053649f41d0801d0515055e07881c7007a064c0ab8155029e03f40bc825d123613f43ed88990d161c84379417986a202dc1358899208d055e01e828300f6055c145839c82af0d440788155040a02dc135806b9132169a00ec13b050603c400e82a90b32159c2b586871089007609d8035007a3a5405b806b003a0afc09a802106a22264092826b1dfd01ae09d80fd007a3a5405b910d02ae01ac01e80f102b2159c2b586870242053c2ff89071a6d055e09d80fd007a3a5405b910d0ace15ac078814700d634dc9b48687029e0284174406b807a08ec1008b2b00d62c9209dc03d02ae443401e8193053602b412a813b1c660f3484541579c9e064a0a6d06f0666389209dc41d0bee04ec85a82091f4904ee2fb842d217103be0778ff481e3004407840f9837a069a078c1c70261032e0e9816d1d29023e8e083c8803b003c00e80030169022e5ed89530041))) (q (q (ReplayFast.packedGroup 6 0xec3ff912500a2000402a847109a2105c33f8a7f2102147c1874055817e1e8c912405180260aec0e0838504ee007401c82f3114602e401d88030e56004412580d5026e07244a5806507e10116866803b959e00044ef85611f6100e600988a3056200b60e08011049601f406e8215026a340200ec1d300260704008824b11461fe43c58281041a082c299809301720e14108934907060e948ea806501c612ac1c780dd05fe04dc25391130b9a194c1a2867f24521ff43ff88030ef21fb4892872b0992035427784eb0d72103c53a401580260aec00a8341007205d401c802d002a004c15d81c105020d2429f8329008a148417d8f970ffa1fb435e8653003a074c25392030266256a01cc0130576257c03f922103a226fa016c01303820aec016807f04d100b60168329002600540e082bb0a7e14940ba92a30cfe1ff4349801c805b004c00a82bb0681005600981bf04e5004e00a8013005a02f4098402da3fe004c07880f9005a03dc13482670ec60ec41d785ed036e038401c807e802b084c009803b051a005401dc051002603c4411805500b2454c08581310076167c1cf80830a0e166402d805d1a3603940ef8289133e0fb45ad405980aa004c016805901e2208c078803b0106017402d80c90f4a1d9c19e85ed03de22640f64059802604c402ac01301e2470403c81d51c9e1e940998f1f02c10146009802d034e0a0407981bf00a20814108805502be0acc02d82fd002b004c00a4055834e03c4969805f022e030a028c013006a39148d5403581e2059401d8cf2805b004c078802d00a200540658419046a00d48758059034e07440de80c30f1e0c8c82780e900da01fc1b080ee806b00b400a8051006a0e842b3856b0d0e03c40658419046a069c0de8055064619fc031906480ab03c40614051805a04c201cc17504a100b601680f1262e0ec2016c02d241611aa016c0f1016100764af936b10f500660ba82a3017d004e00e8013005a025c00c402d803a004c0e081f7005a208c01c80f5032500e641180338cfe00fa016c01d038206f401682570c7900b600e8013038207dc3ef801912490076009801d005a00740ac821302aa004c0e081f700723e340da917b226a00ca01cc01302b2084c411867f1ffa01448dd803880a307040ac8213104619fc90081ae807322d4844403381a200240a381fb0d3e1234815402d82b2084c41181c103ee19fc06183e1016d007600981c103ee06040df819b084200740858050803b06fc0c0819b02b2084c0098809041e01fa009c007005a05640aa807b0066004c02a821d038a0afc13892bf1bce084c0eb868b1ffa20243d14013838200b4019801d03ee004c14d81590426001c033803900124bf40a34067806600b40ac807b000e01561978de703ae3ffa019c1c103ee004c14d802d02b206fc0198213038e17fc004814706c221fa019c02d0026070400681bf03ee0a6c0ac821300f601d40aa800700720a9c04281c7001218e40a380330d3e06bc45f81b50b5a1ec2019c033001100e60a78159000e07040fb931305b2474400481af06c21e8c050812105ad00ce34a8146802700b40ac821300f601d40aa814f000e07040fb84cb02da1ce401981bf00721d9c6f380550bfe004c1928387012202fc5a28b471686147c09e91ee80ab01ec0aa814f02b207040fb82a70c36081428283fb2636243201cc15500f601d40a7815903ee03f4052838100721a3c98d81db0a0a11ec180816b0612162c064403981fa056400381f70bfe0e1c01c86211ff500ce00381c103ee097414584fd08420e043ed931b0d1617fc00983870f464262016c1c103ee00cc01681bf08420ef2016c1c1038e041c01980ab038207dc0c983a1036a00b40154033838207dc0cb402d8382071c0038067005a415c71783cd035500b60fb81c1038e041408380ab00aa1a541c381931c9e00cc0164055823e046200cc7830cfe019c3c181c103ee00fc06680550d16006406181fb0a7e0c8c1f0807320ae097c32c8a5a807f07040e1803e819b1e0c0e081f7016e0064345802a816f030c0fd853f064601cc119895e80cf07040fb80970bfe4c4c1d791d100ce0bdc179802b032620ec08380d680cf07dc04b931303820ebc03381071076064a033c1c1012e084c0fb931323a20ebc0338822812f07040fb816d037e10840cd40518036014404b8963016e2eec13983ec816f29ac15d83ec812f01440bf896280a305cc00d80c300a20604444833b035a0a1490b4051812e278a021c1a9034d006e00d81c1034e010c0d48051008a02dc228817314d50146066805101460302028c45d00a2278a066c443088a0302030c1070346071c080401f803e03340308f32812302449b740cd8bf231dc79e40618312007a016c02d00c23fbc1998ff280c30f341e38ff6809f0104027806102a207dc0668f1f029e393c3f281d5059e019a07ac39b036a019e33f802a809f3c7c0a7804e805700ac8448e3f078e41b2030c0cd02a2053c0fb8e4f03aa019c8ee8567053a0e82020c0cd029e07dc0838041074215ac08a8e9501ea041401480610b46104c0fc810188320104137813a81eb43a42b381a2819b053c06640d182f2052a01fc72d007d033678f8192809f03340a6804f078e3902066d08b20b60f34719404f8bee0532016ce071c0a17dc70440098012) (ReplayFast.packedGroup 6 0x7040008007001e0bdc17a80bd01d6041493a81a1259e2242007c00f0016001c0e08001008200548f1868b002e1c8401b88be802f3ff40e58fc8802b056c00692e31a7e0dfa007c00d001605540838105010e2fb46c4400d86b2094c007800d000b000400581c1009600141e980a2801f003c00581c103ee013c00a80250bfd0056007800b038200a400681f7002a0cdc2498788802b22640c29086801f002c0fb800f257a17fa007c68b001a1e0c95e800f0cfe4262007c00b03ee003410789a0801b003400581c103ee000400381b3047e4af453080ff005207e40b3800f123200540e680c50632451c0c9809f012a055407e9344802b17fc3458016801b002c0e081f70002005400381b3047e4af400685ff0d16073400bc72105d2426200ac359001607040fb8015067248240fa8053011e02f40c940158002002c0e081f70bf602bc0d2920103160d72002c015000a0dca00ac01d06e5002e00a80110002002c060801707660ce412c81ac802f0054008800b00da0dbc17d868b002e000406087e503521c1c06d90a9202a036476a801d017643f435091f6802f0054008800b00da48240d6800100220964060400b8016005c0008226802f0d6400a806d06ce44dc1b780110352000400b81b121a644348878673072d005e00b801500da482489b836f035200041338cb5106e0c643438396802f0054008806d06de06a40008017003646a406c920902e617ec04c813f1ced005e00a80110166002e19c83b30015005600a8269002e0054108802303a203c4125878b020a0de401680ff0169008e011803b0422005c3d2800b0d160bec08e4023a3aa04c200bc2f700450056098803b007a12b410882f70f4a1a2c00081a700860d9401c815d055e00d400b8065020a1f9409a818707260e5400a8835112d00d61088039055e057401e81a706ca0d8c021803b095a0bdc281850100020edc1d88e490ae6159c3f0810f063e00d40138317049602340448319025100d60218211007a0bdc3d2803b0d16000409580348073010c01d803d095a084417b87a50d1613cc27e800102920a740348f1f26aa05141db85670fc2129c01ac3a3006a1e2c037841b007100d68c5823b006900f601d816502c604340a28069026100ee17a8163026245848ea804680731c84088812c802b00540598df2806b17d42c380c70175008e89b82f7003200040178e8b00160bdc00c802300020bdc00c80c121920d1418580d906de06a474580db066e004c01a8edf0c8a046c01c8eab1da61a84764403986de06a405d86d50ffa063c292824900ee06b201ac2f70002036c85490150d4642da017c2650e0d008e17b80218dde0dba009c02103ee008c17b812f0e6a0cdc09980ed002623cc9a188328027008401182f703ee04cc0d380ed24124d843458012804707dc00081a7005e1b9a010c021026607dc01c802300da00d201cc1f7005f0a041e54023826607dc0b282f700460004373402383ee03c409980010f561e0c01782f700da0bbc011402f83ee03c43d5878300021cd48ff836f004703c40bb80c306461e3c82e402183ee04cc14082b2803b06a44f183350a4a00744cf82f7066e3a2c86489af0616048c1158b5913b500763e28962800b0004002867f003a267c1b48ac70d160d6406d87072189007600e867f00421d5c4b187c513c500864d7868b05c6406a00ec2dd05ee0bd44cf89af0c82258a002c005007a069c1b7827302b2071c0308192800b19fc0028e8b066e0bdc864868b04ee0c2c07881c703ee001c0f381ae800b06a4000800500422db42928335145e155456792210ca61ff45b387ed03ee49245f280f116b617344e84005800a040c08280930022254c0fb80310f8a305a002c0b9003a008c17a827701e2071c0fb81090bfe00140a34023973e1f14520401d869e05f49018a7e803309dc0784015835206f40114013838206a40098069028a04340b283e502d2096c652401384ee034c0de80db00160bec38390711daa42dc0269094800b197c32d8c168003000400982bb000a006433f801d149e005404d8a51088a00e452d809d087628540178c851cf61a2c0da84f1145246bc32d8e78805f007400982bb0002005400280190cfe293c528844501be20c401780e71d8900be00e80130576000400a80df106220d400280190136293c52884450072027421d8a15105e07d40e0868b06b644fc1118237061a0fac164817b005d00e6000801501be06fc10e80b31cf9007600280130576000400a81c1034e06fc00c8a5b003a17b407d401d8a4a0704079816d051e107c053838308e247b432c84d122fd0066000817300290016000817f0029000600982bb10461e2c049827703820a041c28011049600041798039043e0c840e987f9041a29545a385250286196c0e4811b0031000600982bb10460704140838500222644000801d000a208c0ba80bf0f4615ec8f6401d80260aec41181c1070a0a0400888a31322000413b82f90f1602e412581d304161fe410681330a02140c29980a901da129c09b8eeb07220a5c64190e30b9a0d140b887270fda0c1a000c82304ee0be434582dd03820044546876d14aa149400e800103a6082c0998533094e3e5c3298290803b105c32c87f1231a2b4200ac01303820aec00a838504ee0b7400e803905e61a2c02287dd0fd6)) (q (ReplayFast.packedGroup 4 0x8840048a4f088209ca004c52307ee0024257875a801b000c000826303f9002e0b9800302ea01fa004c3f71015000e00380050002085c0038011020a04c4108806500320014001871123aa44ec00482f300920472004c007002203c43c583e300120004002824b000602d403783510126087c0454009800e03c43c583e30022092c082813100ca009c00c80050026050417c4007838222640e08009000e002a004c1c100121cb484481c7000a07fa004c1c103ee00240c98e4f0d92379a004c14f0011002e00288230002002c90080051046030c00081fd0066054a004c009000a070441191ff00190026000800500220564040806b02aa07dc00381c70012007c1b0800f002a22645e8902b04b209ac55f9345015a2efa00ac007038e00241b0800f000a054c5288139049e09641768b8116022aec1228b42801f00140008bcd17b60794136400d800a0004005c1950096030a002c005003600540078020800b005c00a800f001a002c0fb80010f8206d489a8005005e42147fc869f2125006e007800d0002001406d802f2129005e0d4836f002b002c00081c1017a0bd417b800f001a0f0400a801705f61c840dd926707a600bc0f04017801600040e080bd05ea003c00a82fb0e4201c41e98892802b002c0e080bd007e00aa007c00d0016) (q (ReplayFast.packedGroup 1 0x413e8005000600040058007104614cc27f84f309fa07f406180cf0cfe06643fe880110061fb437e800d00fe015c387878f09a200c40098a2921e2) (ReplayFast.packedGroup 0 0x7000a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok31638 : (runProg 6 (evenMask 217) (s31638,get4 s31638 0) p31638).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1_H2_R1_H3_R1_H1_R1_H4_R1_H3_R1.H1 := by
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
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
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
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z325 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z361 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z362 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z367 := (m.upC 7 0 [5, 15, 23] (by decide))
  have Z368 := (m.upC 7 0 [5, 15, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z373 := (m.upC 7 0 [15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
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
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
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
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z802 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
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
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1050 := (m.upC 20 0 [21, 28, 4] (by decide))
  have Z1051 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1120 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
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
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1174 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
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
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1261 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1346 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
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
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1567 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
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
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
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
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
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
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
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
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2155 := (m.upC 41 0 [45, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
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
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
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
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
  have Z2523 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2527 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2530 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2531 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2553 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2554 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2555 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2556 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2557 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2558 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2574 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2575 := (m.sepC 50 (by decide))
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2587 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2589 := (m.upC 50 0 [48, 58, 34] (by decide))
  have Z2591 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2612 := (m.upC 50 1 [48, 54, 58] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2615 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2744 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2753 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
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
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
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
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2916 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2961 := (m.upC 57 0 [59, 49, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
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
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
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
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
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
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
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
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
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
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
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
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4031 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4033 := (m.poolC true [7, 55] [16] 0 0 (by decide))
  have Z4034 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4043 := (m.poolC true [7, 61] [32] 0 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4199 := (m.poolC true [14, 22] [32] 0 0 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4203 := (m.poolC true [14, 25] [32] 0 0 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4207 := (m.poolC true [14, 26] [32] 0 0 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4215 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4220 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4223 := (m.poolC true [14, 38] [32] 0 0 (by decide))
  have Z4224 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4226 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4228 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4230 := (m.poolC true [14, 42] [16] 1 0 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4232 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4235 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4237 := (m.poolC true [14, 55] [16] 0 0 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4239 := (m.poolC true [14, 55] [32] 0 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4245 := (m.poolC true [14, 61] [16] 0 0 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4330 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4331 := (m.poolC true [21, 35] [32] 0 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4340 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4346 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4347 := (m.poolC true [21, 42] [32] 0 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4388 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4394 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4399 := (m.poolC true [22, 42] [32] 0 0 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4430 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4438 := (m.poolC true [25, 38] [16] 1 0 (by decide))
  have Z4446 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4455 := (m.poolC true [25, 55] [32] 0 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4482 := (m.poolC true [26, 38] [16] 1 0 (by decide))
  have Z4486 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4490 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4492 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4495 := (m.poolC true [26, 47] [32] 0 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4499 := (m.poolC true [26, 55] [32] 0 0 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4523 := (m.poolC true [31, 38] [32] 0 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4539 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4540 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4553 := (m.poolC true [35, 37] [16] 0 0 (by decide))
  have Z4554 := (m.poolC true [35, 37] [16] 1 0 (by decide))
  have Z4555 := (m.poolC true [35, 37] [32] 0 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4557 := (m.poolC true [35, 38] [16] 0 0 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4567 := (m.poolC true [35, 42] [32] 0 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4571 := (m.poolC true [35, 47] [32] 0 0 (by decide))
  have Z4572 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4583 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4590 := (m.poolC true [37, 38] [16] 1 0 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4626 := (m.poolC true [38, 42] [16] 1 0 (by decide))
  have Z4627 := (m.poolC true [38, 42] [32] 0 0 (by decide))
  have Z4632 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4633 := (m.poolC true [38, 55] [16] 0 0 (by decide))
  have Z4634 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4643 := (m.poolC true [38, 61] [32] 0 0 (by decide))
  have Z4644 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4659 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4675 := (m.poolC true [42, 47] [32] 0 0 (by decide))
  have Z4676 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4679 := (m.poolC true [42, 55] [32] 0 0 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4693 := (m.poolC true [47, 55] [16] 0 0 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4701 := (m.poolC true [47, 61] [16] 0 0 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4715 := (m.poolC true [55, 61] [32] 0 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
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
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 26, 38] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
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
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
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
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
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
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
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
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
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
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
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
  have Z5625 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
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
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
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
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [12] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [12] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 39] [12] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 43] [12] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 53] [12] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 54] [12] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 63] [12] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 43] [60] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 58] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [6, 27] [12] 1 0 (by decide))
  have Z6128 := (m.poolC false [6, 27] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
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
  have Z6160 := (m.poolC false [6, 57] [60] 0 1 (by decide))
  have Z6164 := (m.poolC false [6, 58] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [9, 39] [12] 1 0 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [9, 53] [12] 1 0 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6220 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6250 := (m.poolC false [10, 27] [12] 1 0 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6262 := (m.poolC false [10, 39] [12] 1 0 (by decide))
  have Z6266 := (m.poolC false [10, 43] [12] 1 0 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6274 := (m.poolC false [10, 53] [12] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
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
  have Z6396 := (m.poolC false [17, 58] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 27] [12] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 39] [12] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 39] [60] 0 1 (by decide))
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
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [27, 34] [12] 1 0 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [27, 39] [12] 1 0 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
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
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6542 := (m.poolC false [33, 43] [12] 1 0 (by decide))
  have Z6544 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 53] [12] 1 0 (by decide))
  have Z6554 := (m.poolC false [33, 54] [12] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 39] [12] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 43] [12] 1 0 (by decide))
  have Z6576 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 53] [12] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6604 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [39, 53] [12] 1 0 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [39, 54] [12] 1 0 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6618 := (m.poolC false [39, 57] [12] 1 0 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6622 := (m.poolC false [39, 58] [12] 1 0 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [43, 53] [12] 1 0 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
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
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [58, 63] [12] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 57] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 58] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 58] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 58] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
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
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 57, 58] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 39, 58] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 43, 58] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [6, 9, 43] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 27, 43] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 27, 54] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 27, 57] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 27, 58] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 58] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 39, 58] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 43, 54] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 43, 57] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 43, 58] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 51, 57] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 51, 58] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 54, 57] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 54, 58] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 58, 63] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 10, 57] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 58] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [9, 43, 58] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 54, 58] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 54, 63] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [10, 17, 57] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [10, 18, 58] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 39, 58] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [10, 43, 58] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [10, 51, 58] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [10, 54, 63] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [10, 57, 58] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [10, 58, 63] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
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
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 58] [] 0 0 (by decide))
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
  have Z7565 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 58, 63] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 58] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 39, 58] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 43, 58] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 51, 58] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 54, 58] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 63] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 57, 58] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 58, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [27, 39, 58] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [27, 43, 58] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [27, 51, 58] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [27, 53, 54] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [27, 54, 58] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 57, 58] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 58, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 58] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 43, 58] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 54, 58] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 58, 63] [] 0 0 (by decide))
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
  have Z7779 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 43, 58] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 54, 58] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 57, 58] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 58] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 51, 58] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [39, 54, 57] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [39, 54, 58] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [39, 57, 58] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 58, 63] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [43, 51, 58] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 53, 58] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [43, 54, 58] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [43, 54, 63] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [43, 57, 58] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [43, 58, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [51, 54, 58] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [51, 57, 58] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [51, 58, 63] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [54, 58, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [57, 58, 63] [] 0 0 (by decide))
  intro h14 h16 h20 h24 h60 h63 h64 h76 h78 h79 h80 h84 h88 h103 h104 h107 h116 h124 h127
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u29 := Z1466
  have u93 := Z1467
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u61 := (R u63 (R u45 (R u29 Z3121 29) 45) 63)
  have u13 := (R u45 (R u29 (R u14 Z628 14) 29) 45)
  have good : Claims4 f s31638 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3884,(R Z7712 u116 116),(R u1 Z3 1)⟩,⟨(R u24 Z1096 24),(R Z5212 u79 79),(R u24 Z1096 24),(R u24 Z1096 24)⟩,⟨Z1936,(R Z5792 u103 103),Z1936,Z1936⟩,⟨Z2787,(R Z6817 u64 64),Z2787,Z2787⟩⟩,⟨⟨(R u76 Z185 76),(R Z4340 u103 103),(R Z7801 u104 104),(R u76 Z185 76)⟩,⟨Z1310,(R (R Z5292 u79 79) u107 107),Z1310,Z1310⟩,⟨Z2144,Z6066,Z2144,Z2144⟩,⟨(R u63 (R u60 Z3006 60) 63),Z7017,(R u63 (R u60 Z3006 60) 63),(R u63 (R u60 Z3006 60) 63)⟩⟩,⟨⟨(R (R Z402 u88 88) u104 104),Z4554,(R (R Z402 u88 88) u104 104),(R (R Z402 u88 88) u104 104)⟩,⟨(R u93 Z1484 93),(R Z5534 u103 103),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u109 Z2320 109),Z6382,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3339,(R Z7257 u104 104),Z3339,Z3339⟩⟩,⟨⟨(R u16 (R u14 Z792 14) 16),Z4809,(R u16 (R u14 Z792 14) 16),(R u16 (R u14 Z792 14) 16)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z5655 u103 103),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2519 113),Z6596,(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3680,(R Z7533 u116 116),Z3680,Z3680⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z4033,(R Z7735 u116 116),(R u65 Z30 65)⟩,⟨(R Z1147 u88 88),(R Z5230 u79 79),(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨(R Z1972 u104 104),(R Z5833 u103 103),(R Z1972 u104 104),(R Z1972 u104 104)⟩,⟨Z2841,Z6851,Z2841,Z2841⟩⟩,⟨⟨Z270,Z4402,(R Z7820 u116 116),Z270⟩,⟨Z1354,Z5432,Z1354,Z1354⟩,⟨Z2182,Z6126,Z2182,Z2182⟩,⟨(R u60 Z3068 60),(R Z7099 u104 104),(R u60 Z3068 60),(R u60 Z3068 60)⟩⟩,⟨⟨(R u14 Z476 14),Z4616,(R u14 Z476 14),(R u14 Z476 14)⟩,⟨Z1500,(R (R Z5560 u103 103) u107 107),Z1500,Z1500⟩,⟨(R u45 Z2337 45),Z6424,(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨Z3456,Z7313,Z3456,Z3456⟩⟩,⟨⟨(R Z931 u84 84),Z4831,(R Z931 u84 84),(R Z931 u84 84)⟩,⟨Z1762,Z5688,Z1762,Z1762⟩,⟨Z2575,Z6640,Z2575,Z2575⟩,⟨Z3722,(R Z7554 u116 116),Z3722,Z3722⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4215 u79 79),(R Z7755 u116 116),(R u65 Z68 65)⟩,⟨Z1200,(R (R Z5250 u79 79) u103 103),Z1200,Z1200⟩,⟨Z2032,Z5974,Z2032,Z2032⟩,⟨(R u49 Z2895 49),(R (R Z6873 u64 64) u116 116),(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨Z314,(R Z4482 u103 103),(R Z7845 u64 64),Z314⟩,⟨Z1388,Z5459,Z1388,Z1388⟩,⟨Z2210,Z6178,Z2210,Z2210⟩,⟨(R Z3183 u61 61),(R (R Z7146 u104 104) u116 116),(R Z3183 u61 61),(R Z3183 u61 61)⟩⟩,⟨⟨(R u76 Z541 76),(R Z4687 u107 107),(R u76 Z541 76),(R u76 Z541 76)⟩,⟨(R u93 Z1535 93),Z5599,(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u45 Z2395 45),(R Z6504 u104 104),(R u45 Z2395 45),(R u45 Z2395 45)⟩,⟨Z3546,(R (R Z7371 u104 104) u116 116),Z3546,Z3546⟩⟩,⟨⟨Z988,(R Z4853 u107 107),Z988,Z988⟩,⟨Z1822,Z5720,Z1822,Z1822⟩,⟨Z2681,Z6704,Z2681,Z2681⟩,⟨Z3769,Z7598,Z3769,Z3769⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),(R Z4239 u79 79),Z7778,(R u65 Z125 65)⟩,⟨(R u24 (R u20 Z1218 20) 24),(R Z5270 u79 79),(R u24 (R u20 Z1218 20) 24),(R u24 (R u20 Z1218 20) 24)⟩,⟨Z2049,Z6012,Z2049,Z2049⟩,⟨Z2965,(R Z6984 u104 104),Z2965,Z2965⟩⟩,⟨⟨(R u24 Z356 24),(R Z4523 u103 103),(R u24 Z356 24),(R u24 Z356 24)⟩,⟨(R u20 Z1415 20),(R Z5494 u107 107),(R u20 Z1415 20),(R u20 Z1415 20)⟩,⟨(R u76 Z2281 76),Z6258,(R u76 Z2281 76),(R u76 Z2281 76)⟩,⟨Z3306,Z7204,Z3306,Z3306⟩⟩,⟨⟨(R u76 Z615 76),(R Z4775 u79 79),(R u76 Z615 76),(R u76 Z615 76)⟩,⟨(R u24 (R u16 Z1623 16) 24),Z5620,(R u24 (R u16 Z1623 16) 24),(R u24 (R u16 Z1623 16) 24)⟩,⟨(R u49 Z2495 49),(R Z6548 u116 116),(R u49 Z2495 49),(R u49 Z2495 49)⟩,⟨Z3620,Z7499,Z3620,Z3620⟩⟩,⟨⟨(R u20 Z1005 20),(R Z4879 u103 103),(R u20 Z1005 20),(R u20 Z1005 20)⟩,⟨Z1838,Z5745,Z1838,Z1838⟩,⟨Z2764,Z6793,Z2764,Z2764⟩,⟨Z3860,(R Z7631 u64 64),Z3860,Z3860⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z3984 u79 79),(R Z7719 u116 116),(R u1 Z18 1)⟩,⟨(R u24 Z1108 24),(R (R Z5216 u79 79) u107 107),(R u24 Z1108 24),(R u24 Z1108 24)⟩,⟨Z1945,(R Z5802 u107 107),Z1945,Z1945⟩,⟨(R u63 Z2804 63),(R Z6833 u116 116),(R u63 Z2804 63),(R u63 Z2804 63)⟩⟩,⟨⟨(R u65 Z226 65),Z4352,(R (R Z7806 u104 104) u116 116),(R u65 Z226 65)⟩,⟨Z1322,(R (R Z5298 u79 79) u107 107),Z1322,Z1322⟩,⟨Z2152,(R Z6078 u116 116),Z2152,Z2152⟩,⟨(R (R Z3047 u124 124) u127 127),Z7046,(R (R Z3047 u124 124) u127 127),(R (R Z3047 u124 124) u127 127)⟩⟩,⟨⟨(R u1 Z408 1),(R Z4560 u103 103),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R u93 Z1488 93),Z5538,(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u109 Z2324 109),Z6392,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3373,(R Z7265 u104 104),Z3373,Z3373⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z4816,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1730,Z5661,Z1730,Z1730⟩,⟨(R u49 Z2525 49),(R Z6610 u104 104),(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨Z3689,Z7537,Z3689,Z3689⟩⟩⟩,⟨⟨⟨Z35,(R Z4194 u79 79),(R Z7741 u104 104),Z35⟩,⟨(R u24 Z1158 24),(R Z5236 u79 79),(R u24 Z1158 24),(R u24 Z1158 24)⟩,⟨(R Z1976 u104 104),Z5845,(R Z1976 u104 104),(R Z1976 u104 104)⟩,⟨(R u24 Z2847 24),(R (R Z6857 u104 104) u116 116),(R u24 Z2847 24),(R u24 Z2847 24)⟩⟩,⟨⟨Z285,Z4416,Z7828,Z285⟩,⟨Z1358,Z5436,Z1358,Z1358⟩,⟨Z2186,(R Z6138 u104 104),Z2186,Z2186⟩,⟨(R (R u60 Z3075 60) u64 64),(R Z7122 u116 116),(R (R u60 Z3075 60) u64 64),(R (R u60 Z3075 60) u64 64)⟩⟩,⟨⟨(R u76 Z488 76),(R Z4632 u103 103),(R u76 Z488 76),(R u76 Z488 76)⟩,⟨(R u29 Z1504 29),Z5567,(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u109 Z2357 109),Z6432,(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨Z3463,Z7321,Z3463,Z3463⟩⟩,⟨⟨Z936,Z4836,Z936,Z936⟩,⟨Z1788,Z5698,Z1788,Z1788⟩,⟨(R u49 Z2589 49),(R Z6656 u116 116),(R u49 Z2589 49),(R u49 Z2589 49)⟩,⟨Z3735,Z7562,Z3735,Z3735⟩⟩⟩,⟨⟨⟨Z87,(R (R Z4224 u79 79) u103 103),Z7764,Z87⟩,⟨(R u24 Z1205 24),(R Z5254 u79 79),(R u24 Z1205 24),(R u24 Z1205 24)⟩,⟨Z2036,Z5988,Z2036,Z2036⟩,⟨(R u113 Z2928 113),Z6887,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨Z322,Z4494,Z322,Z322⟩,⟨Z1395,Z5466,Z1395,Z1395⟩,⟨Z2215,Z6196,Z2215,Z2215⟩,⟨Z3205,Z7154,Z3205,Z3205⟩⟩,⟨⟨(R u76 Z594 76),Z4701,(R u76 Z594 76),(R u76 Z594 76)⟩,⟨(R u63 (R u29 Z1557 29) 63),Z5603,(R u63 (R u29 Z1557 29) 63),(R u63 (R u29 Z1557 29) 63)⟩,⟨(R (R (R (R Z2433 u79 79) u103 103) u107 107) u127 127),Z6516,(R (R (R (R Z2433 u79 79) u103 103) u107 107) u127 127),(R (R (R (R Z2433 u79 79) u103 103) u107 107) u127 127)⟩,⟨Z3566,(R Z7386 u116 116),Z3566,Z3566⟩⟩,⟨⟨(R u20 Z993 20),Z4859,(R u20 Z993 20),(R u20 Z993 20)⟩,⟨Z1826,(R (R Z5726 u103 103) u107 107),Z1826,Z1826⟩,⟨(R u113 Z2713 113),Z6718,(R u113 Z2713 113),(R u113 Z2713 113)⟩,⟨Z3813,(R Z7610 u104 104),Z3813,Z3813⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z4247 u79 79),(R Z7783 u116 116),(R u65 Z129 65)⟩,⟨(R u24 Z1225 24),(R Z5275 u79 79),(R u24 Z1225 24),(R u24 Z1225 24)⟩,⟨Z2053,Z6024,Z2053,Z2053⟩,⟨Z2989,Z6994,Z2989,Z2989⟩⟩,⟨⟨(R u16 Z362 16),(R Z4530 u107 107),(R u16 Z362 16),(R u16 Z362 16)⟩,⟨(R u60 (R u20 Z1422 20) 60),Z5501,(R u60 (R u20 Z1422 20) 60),(R u60 (R u20 Z1422 20) 60)⟩,⟨(R u45 Z2297 45),(R Z6270 u116 116),(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨(R (R Z3313 u124 124) u127 127),(R Z7209 u116 116),(R (R Z3313 u124 124) u127 127),(R (R Z3313 u124 124) u127 127)⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(R Z4779 u79 79),(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R Z1654 u88 88),(R Z5627 u103 103),(R Z1654 u88 88),(R Z1654 u88 88)⟩,⟨(R u113 Z2507 113),Z6560,(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3637,(R Z7514 u104 104),Z3637,Z3637⟩⟩,⟨⟨(R u20 Z1009 20),Z4885,(R u20 Z1009 20),(R u20 Z1009 20)⟩,⟨Z1859,(R (R Z5762 u103 103) u107 107),Z1859,Z1859⟩,⟨Z2774,Z6799,Z2774,Z2774⟩,⟨Z3868,Z7690,Z3868,Z3868⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4002,Z7723,(R u65 Z22 65)⟩,⟨Z1131,(R Z5222 u79 79),Z1131,Z1131⟩,⟨Z1956,Z5812,Z1956,Z1956⟩,⟨Z2817,Z6841,Z2817,Z2817⟩⟩,⟨⟨Z244,Z4364,(R (R Z7811 u64 64) u104 104),Z244⟩,⟨Z1329,(R Z5305 u79 79),Z1329,Z1329⟩,⟨Z2158,Z6086,Z2158,Z2158⟩,⟨(R u60 Z3054 60),Z7084,(R u60 Z3054 60),(R u60 Z3054 60)⟩⟩,⟨⟨(R u65 Z441 65),Z4572,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u93 Z1492 93),Z5544,(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨Z2329,Z6408,Z2329,Z2329⟩,⟨Z3386,Z7275,Z3386,Z3386⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R Z4820 u107 107),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1737,Z5668,Z1737,Z1737⟩,⟨(R u49 Z2531 49),(R Z6618 u104 104),(R u49 Z2531 49),(R u49 Z2531 49)⟩,⟨Z3707,(R Z7546 u116 116),Z3707,Z3707⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z4202 u79 79),(R Z7745 u104 104),(R u1 Z43 1)⟩,⟨Z1187,(R Z5240 u79 79),Z1187,Z1187⟩,⟨Z1987,(R Z5858 u107 107),Z1987,Z1987⟩,⟨(R u24 Z2856 24),(R Z6861 u104 104),(R u24 Z2856 24),(R u24 Z2856 24)⟩⟩,⟨⟨(R Z295 u78 78),(R Z4438 u103 103),(R Z7833 u116 116),(R Z295 u78 78)⟩,⟨Z1370,Z5443,Z1370,Z1370⟩,⟨Z2193,Z6150,Z2193,Z2193⟩,⟨(R u109 (R u93 Z3141 93) 109),Z7128,(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩,⟨⟨(R u76 Z500 76),(R Z4643 u103 103),(R u76 Z500 76),(R u76 Z500 76)⟩,⟨(R u29 (R u14 Z1508 14) 29),(R Z5575 u107 107),(R u29 (R u14 Z1508 14) 29),(R u29 (R u14 Z1508 14) 29)⟩,⟨(R u109 Z2363 109),Z6440,(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨Z3472,(R Z7347 u116 116),Z3472,Z3472⟩⟩,⟨⟨Z962,(R Z4843 u107 107),Z962,Z962⟩,⟨(R (R Z1813 u103 103) u107 107),Z5710,(R (R Z1813 u103 103) u107 107),(R (R Z1813 u103 103) u107 107)⟩,⟨(R u113 Z2614 113),(R Z6666 u116 116),(R u113 Z2614 113),(R u113 Z2614 113)⟩,⟨Z3756,Z7578,Z3756,Z3756⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),(R (R Z4230 u79 79) u107 107),(R (R Z7770 u104 104) u116 116),(R u1 Z101 1)⟩,⟨(R u24 Z1209 24),(R (R Z5260 u79 79) u103 103),(R u24 Z1209 24),(R u24 Z1209 24)⟩,⟨Z2040,Z5996,Z2040,Z2040⟩,⟨Z2942,(R Z6924 u104 104),Z2942,Z2942⟩⟩,⟨⟨Z332,Z4499,Z332,Z332⟩,⟨Z1407,Z5471,Z1407,Z1407⟩,⟨(R u60 Z2245 60),(R Z6210 u116 116),(R u60 Z2245 60),(R u60 Z2245 60)⟩,⟨Z3209,(R Z7161 u116 116),Z3209,Z3209⟩⟩,⟨⟨(R u76 Z601 76),Z4714,(R u76 Z601 76),(R u76 Z601 76)⟩,⟨(R u29 Z1567 29),(R Z5609 u103 103),(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨Z2467,(R Z6532 u64 64),Z2467,Z2467⟩,⟨Z3574,Z7490,Z3574,Z3574⟩⟩,⟨⟨(R u20 Z997 20),(R Z4868 u103 103),(R u20 Z997 20),(R u20 Z997 20)⟩,⟨Z1830,(R Z5732 u107 107),Z1830,Z1830⟩,⟨Z2748,Z6735,Z2748,Z2748⟩,⟨Z3823,(R Z7618 u116 116),Z3823,Z3823⟩⟩⟩,⟨⟨⟨(R u20 Z160 20),Z4318,Z7792,(R u20 Z160 20)⟩,⟨(R u93 Z1281 93),(R Z5280 u79 79),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R u45 Z2084 45),Z6036,(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨(R Z2993 u124 124),Z7004,(R Z2993 u124 124),(R Z2993 u124 124)⟩⟩,⟨⟨(R u24 (R u16 Z367 16) 24),Z4535,(R u24 (R u16 Z367 16) 24),(R u24 (R u16 Z367 16) 24)⟩,⟨Z1440,Z5517,Z1440,Z1440⟩,⟨(R (R u45 (R Z2312 u13 13) 45) u61 61),Z6352,(R (R u45 (R Z2312 u13 13) 45) u61 61),(R (R u45 (R Z2312 u13 13) 45) u61 61)⟩,⟨Z3320,(R Z7221 u116 116),Z3320,Z3320⟩⟩,⟨⟨(R Z750 u13 13),Z4800,(R Z750 u13 13),(R Z750 u13 13)⟩,⟨(R (R Z1658 u80 80) u88 88),Z5634,(R (R Z1658 u80 80) u88 88),(R (R Z1658 u80 80) u88 88)⟩,⟨(R u113 Z2511 113),Z6574,(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3645,Z7518,Z3645,Z3645⟩⟩,⟨⟨(R u29 Z1050 29),(R Z4892 u107 107),(R u29 Z1050 29),(R u29 Z1050 29)⟩,⟨(R (R Z1869 u104 104) u116 116),Z5772,(R (R Z1869 u104 104) u116 116),(R (R Z1869 u104 104) u116 116)⟩,⟨Z2778,(R Z6805 u64 64),Z2778,Z2778⟩,⟨Z3876,Z7698,Z3876,Z3876⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z4020 u103 103),(R Z7731 u64 64),(R u65 Z26 65)⟩,⟨(R Z1143 u88 88),(R Z5226 u79 79),(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨Z1968,(R (R Z5823 u103 103) u107 107),Z1968,Z1968⟩,⟨(R (R Z2837 u103 103) u127 127),(R Z6847 u64 64),(R (R Z2837 u103 103) u127 127),(R (R Z2837 u103 103) u127 127)⟩⟩,⟨⟨(R u14 Z261 14),Z4388,(R Z7815 u104 104),(R u14 Z261 14)⟩,⟨Z1346,Z5422,Z1346,Z1346⟩,⟨Z2164,(R Z6100 u64 64),Z2164,Z2164⟩,⟨(R u60 Z3061 60),(R Z7089 u116 116),(R u60 Z3061 60),(R u60 Z3061 60)⟩⟩,⟨⟨Z455,(R Z4592 u103 103),Z455,Z455⟩,⟨(R u93 Z1496 93),Z5549,(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u45 (R u14 Z2333 14) 45),Z6416,(R u45 (R u14 Z2333 14) 45),(R u45 (R u14 Z2333 14) 45)⟩,⟨Z3451,Z7307,Z3451,Z3451⟩⟩,⟨⟨Z908,Z4827,Z908,Z908⟩,⟨Z1756,(R (R Z5681 u103 103) u107 107),Z1756,Z1756⟩,⟨(R u113 Z2556 113),(R Z6630 u116 116),(R u113 Z2556 113),(R u113 Z2556 113)⟩,⟨Z3715,Z7550,Z3715,Z3715⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4208 u79 79),Z7749,(R u65 Z64 65)⟩,⟨(R Z1196 u88 88),(R Z5245 u79 79),(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨Z1999,Z5958,Z1999,Z1999⟩,⟨(R (R (R Z2889 u88 88) u104 104) u116 116),(R Z6868 u64 64),(R (R (R Z2889 u88 88) u104 104) u116 116),(R (R (R Z2889 u88 88) u104 104) u116 116)⟩⟩,⟨⟨Z300,Z4454,(R (R Z7839 u64 64) u116 116),Z300⟩,⟨Z1382,Z5454,Z1382,Z1382⟩,⟨Z2203,Z6158,Z2203,Z2203⟩,⟨(R (R Z3179 u61 61) u64 64),(R Z7137 u104 104),(R (R Z3179 u61 61) u64 64),(R (R Z3179 u61 61) u64 64)⟩⟩,⟨⟨Z531,Z4659,Z531,Z531⟩,⟨(R u93 Z1528 93),Z5589,(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u63 (R u45 Z2385 45) 63),Z6496,(R u63 (R u45 Z2385 45) 63),(R u63 (R u45 Z2385 45) 63)⟩,⟨Z3527,(R Z7362 u104 104),Z3527,Z3527⟩⟩,⟨⟨(R Z983 u84 84),Z4849,(R Z983 u84 84),(R Z983 u84 84)⟩,⟨Z1818,Z5715,Z1818,Z1818⟩,⟨(R Z2626 u116 116),Z6676,(R Z2626 u116 116),(R Z2626 u116 116)⟩,⟨Z3762,Z7585,Z3762,Z3762⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),(R Z4235 u79 79),(R Z7774 u104 104),(R u65 Z115 65)⟩,⟨(R u24 (R u20 Z1214 20) 24),(R Z5264 u79 79),(R u24 (R u20 Z1214 20) 24),(R u24 (R u20 Z1214 20) 24)⟩,⟨Z2044,Z6004,Z2044,Z2044⟩,⟨(R u60 Z2958 60),(R Z6953 u116 116),(R u60 Z2958 60),(R u60 Z2958 60)⟩⟩,⟨⟨(R (R Z350 u79 79) u103 103),Z4516,(R (R Z350 u79 79) u103 103),(R (R Z350 u79 79) u103 103)⟩,⟨Z1411,(R Z5484 u103 103),Z1411,Z1411⟩,⟨(R u60 Z2256 60),Z6218,(R u60 Z2256 60),(R u60 Z2256 60)⟩,⟨(R (R u63 (R Z3235 u61 61) 63) u64 64),(R Z7172 u64 64),(R (R u63 (R Z3235 u61 61) 63) u64 64),(R (R u63 (R Z3235 u61 61) 63) u64 64)⟩⟩,⟨⟨(R u76 Z611 76),(R Z4770 u79 79),(R u76 Z611 76),(R u76 Z611 76)⟩,⟨(R u93 Z1581 93),Z5615,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R (R Z2485 u80 80) u104 104),(R Z6540 u104 104),(R (R Z2485 u80 80) u104 104),(R (R Z2485 u80 80) u104 104)⟩,⟨Z3589,Z7494,Z3589,Z3589⟩⟩,⟨⟨(R u24 (R u20 Z1001 20) 24),Z4874,(R u24 (R u20 Z1001 20) 24),(R u24 (R u20 Z1001 20) 24)⟩,⟨Z1834,(R Z5738 u107 107),Z1834,Z1834⟩,⟨Z2754,Z6745,Z2754,Z2754⟩,⟨Z3840,(R (R Z7622 u64 64) u116 116),Z3840,Z3840⟩⟩⟩,⟨⟨⟨(R u76 Z176 76),Z4331,(R (R Z7797 u104 104) u116 116),(R u76 Z176 76)⟩,⟨(R u93 Z1293 93),(R (R (R Z5286 u79 79) u103 103) u107 107),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R u109 Z2116 109),Z6052,(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨(R Z2998 u124 124),(R Z7013 u104 104),(R Z2998 u124 124),(R Z2998 u124 124)⟩⟩,⟨⟨(R u24 Z372 24),Z4540,(R u24 Z372 24),(R u24 Z372 24)⟩,⟨(R (R Z1461 u84 84) u124 124),(R Z5526 u107 107),(R (R Z1461 u84 84) u124 124),(R (R Z1461 u84 84) u124 124)⟩,⟨(R u109 Z2316 109),Z6368,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z3327,Z7248,Z3327,Z3327⟩⟩,⟨⟨(R u16 Z785 16),Z4804,(R u16 Z785 16),(R u16 Z785 16)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5643,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2515 113),Z6582,(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3672,Z7522,Z3672,Z3672⟩⟩,⟨⟨(R u93 Z1077 93),(R Z5208 u79 79),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1894,Z5779,Z1894,Z1894⟩,⟨Z2783,Z6811,Z2783,Z2783⟩,⟨Z3880,(R Z7708 u104 104),Z3880,Z3880⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3885,Z7715,(R u1 Z4 1)⟩,⟨(R u24 Z1099 24),(R Z5213 u79 79),(R u24 Z1099 24),(R u24 Z1099 24)⟩,⟨Z1937,(R Z5794 u103 103),Z1937,Z1937⟩,⟨(R u63 Z2795 63),Z6829,(R u63 Z2795 63),(R u63 Z2795 63)⟩⟩,⟨⟨(R Z190 u84 84),(R Z4346 u107 107),(R (R Z7803 u104 104) u116 116),(R Z190 u84 84)⟩,⟨Z1315,(R Z5293 u79 79),Z1315,Z1315⟩,⟨Z2145,(R Z6070 u104 104),Z2145,Z2145⟩,⟨(R u60 Z3009 60),Z7020,(R u60 Z3009 60),(R u60 Z3009 60)⟩⟩,⟨⟨(R (R (R Z403 u80 80) u88 88) u104 104),Z4555,(R (R (R Z403 u80 80) u88 88) u104 104),(R (R (R Z403 u80 80) u88 88) u104 104)⟩,⟨(R u93 Z1485 93),Z5535,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u109 Z2321 109),Z6384,(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3351,Z7258,Z3351,Z3351⟩⟩,⟨⟨(R u16 (R u14 Z793 14) 16),Z4811,(R u16 (R u14 Z793 14) 16),(R u16 (R u14 Z793 14) 16)⟩,⟨Z1712,(R Z5657 u107 107),Z1712,Z1712⟩,⟨(R u113 Z2521 113),(R Z6604 u104 104),(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨Z3682,Z7534,Z3682,Z3682⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4034,Z7736,(R u65 Z31 65)⟩,⟨Z1148,(R Z5231 u79 79),Z1148,Z1148⟩,⟨(R Z1973 u104 104),(R Z5838 u107 107),(R Z1973 u104 104),(R Z1973 u104 104)⟩,⟨Z2843,Z6854,Z2843,Z2843⟩⟩,⟨⟨Z276,Z4404,(R Z7821 u116 116),Z276⟩,⟨Z1355,Z5433,Z1355,Z1355⟩,⟨Z2183,Z6128,Z2183,Z2183⟩,⟨(R u60 Z3072 60),(R Z7106 u64 64),(R u60 Z3072 60),(R u60 Z3072 60)⟩⟩,⟨⟨(R u14 Z477 14),(R Z4624 u103 103),(R u14 Z477 14),(R u14 Z477 14)⟩,⟨(R u29 Z1501 29),(R Z5561 u103 103),(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u45 (R u14 Z2338 14) 45),(R Z6426 u116 116),(R u45 (R u14 Z2338 14) 45),(R u45 (R u14 Z2338 14) 45)⟩,⟨Z3458,(R Z7314 u116 116),Z3458,Z3458⟩⟩,⟨⟨(R Z932 u84 84),(R Z4832 u107 107),(R Z932 u84 84),(R Z932 u84 84)⟩,⟨Z1763,Z5689,Z1763,Z1763⟩,⟨(R u49 Z2578 49),Z6644,(R u49 Z2578 49),(R u49 Z2578 49)⟩,⟨Z3724,(R Z7555 u116 116),Z3724,Z3724⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4219 u79 79),(R Z7756 u116 116),(R u65 Z69 65)⟩,⟨(R u24 (R u20 Z1202 20) 24),(R Z5251 u79 79),(R u24 (R u20 Z1202 20) 24),(R u24 (R u20 Z1202 20) 24)⟩,⟨Z2033,Z5976,Z2033,Z2033⟩,⟨(R Z2916 u61 61),Z6875,(R Z2916 u61 61),(R Z2916 u61 61)⟩⟩,⟨⟨Z317,Z4486,Z7846,Z317⟩,⟨Z1389,Z5460,Z1389,Z1389⟩,⟨Z2212,Z6182,Z2212,Z2212⟩,⟨Z3195,(R Z7148 u104 104),Z3195,Z3195⟩⟩,⟨⟨(R u76 Z546 76),Z4693,(R u76 Z546 76),(R u76 Z546 76)⟩,⟨(R Z1552 u78 78),(R Z5600 u103 103),(R Z1552 u78 78),(R Z1552 u78 78)⟩,⟨(R u63 (R u45 Z2396 45) 63),Z6508,(R u63 (R u45 Z2396 45) 63),(R u63 (R u45 Z2396 45) 63)⟩,⟨Z3551,(R Z7375 u104 104),Z3551,Z3551⟩⟩,⟨⟨(R u24 (R u20 Z990 20) 24),Z4854,(R u24 (R u20 Z990 20) 24),(R u24 (R u20 Z990 20) 24)⟩,⟨Z1823,Z5721,Z1823,Z1823⟩,⟨(R u49 Z2682 49),(R Z6708 u64 64),(R u49 Z2682 49),(R u49 Z2682 49)⟩,⟨Z3773,(R Z7599 u116 116),Z3773,Z3773⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z4240 u79 79),Z7779,(R u65 Z126 65)⟩,⟨(R u24 (R u20 Z1219 20) 24),(R (R Z5271 u79 79) u107 107),(R u24 (R u20 Z1219 20) 24),(R u24 (R u20 Z1219 20) 24)⟩,⟨Z2050,Z6014,Z2050,Z2050⟩,⟨Z2978,Z6988,Z2978,Z2978⟩⟩,⟨⟨Z357,(R Z4524 u103 103),Z357,Z357⟩,⟨(R u60 Z1417 60),(R Z5495 u107 107),(R u60 Z1417 60),(R u60 Z1417 60)⟩,⟨(R u76 Z2283 76),Z6260,(R u76 Z2283 76),(R u76 Z2283 76)⟩,⟨Z3310,Z7205,Z3310,Z3310⟩⟩,⟨⟨(R (R u76 Z616 76) u80 80),(R (R Z4776 u79 79) u103 103),(R (R u76 Z616 76) u80 80),(R (R u76 Z616 76) u80 80)⟩,⟨Z1639,Z5621,Z1639,Z1639⟩,⟨(R u49 Z2498 49),Z6550,(R u49 Z2498 49),(R u49 Z2498 49)⟩,⟨Z3632,(R Z7500 u64 64),Z3632,Z3632⟩⟩,⟨⟨(R u24 (R u20 Z1006 20) 24),(R Z4881 u103 103),(R u24 (R u20 Z1006 20) 24),(R u24 (R u20 Z1006 20) 24)⟩,⟨Z1846,(R Z5753 u103 103),Z1846,Z1846⟩,⟨Z2769,Z6795,Z2769,Z2769⟩,⟨Z3861,(R Z7632 u64 64),Z3861,Z3861⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3990,(R Z7720 u116 116),(R u65 Z19 65)⟩,⟨(R u24 Z1111 24),(R Z5217 u79 79),(R u24 Z1111 24),(R u24 Z1111 24)⟩,⟨Z1946,(R Z5803 u107 107),Z1946,Z1946⟩,⟨(R u63 Z2805 63),(R Z6838 u64 64),(R u63 Z2805 63),(R u63 Z2805 63)⟩⟩,⟨⟨(R u65 Z227 65),Z4354,(R (R (R Z7807 u64 64) u104 104) u116 116),(R u65 Z227 65)⟩,⟨Z1323,(R (R Z5299 u79 79) u107 107),Z1323,Z1323⟩,⟨Z2155,(R Z6080 u116 116),Z2155,Z2155⟩,⟨(R (R (R Z3048 u107 107) u124 124) u127 127),Z7054,(R (R (R Z3048 u107 107) u124 124) u127 127),(R (R (R Z3048 u107 107) u124 124) u127 127)⟩⟩,⟨⟨(R u1 Z421 1),(R Z4567 u107 107),(R u1 Z421 1),(R u1 Z421 1)⟩,⟨(R u93 Z1489 93),Z5540,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u109 Z2325 109),Z6396,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3382,(R (R Z7266 u104 104) u116 116),Z3382,Z3382⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z4817,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1734,(R Z5664 u103 103),Z1734,Z1734⟩,⟨(R u49 Z2527 49),(R Z6612 u104 104),(R u49 Z2527 49),(R u49 Z2527 49)⟩,⟨Z3690,(R Z7539 u104 104),Z3690,Z3690⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4198 u79 79),(R (R Z7742 u104 104) u116 116),(R u1 Z36 1)⟩,⟨Z1161,(R Z5237 u79 79),Z1161,Z1161⟩,⟨Z1978,Z5848,Z1978,Z1978⟩,⟨(R u24 Z2850 24),(R Z6858 u104 104),(R u24 Z2850 24),(R u24 Z2850 24)⟩⟩,⟨⟨Z286,Z4422,(R Z7829 u64 64),Z286⟩,⟨Z1359,Z5438,Z1359,Z1359⟩,⟨Z2187,(R Z6140 u104 104),Z2187,Z2187⟩,⟨(R u60 Z3076 60),Z7124,(R u60 Z3076 60),(R u60 Z3076 60)⟩⟩,⟨⟨(R u76 Z489 76),(R Z4633 u103 103),(R u76 Z489 76),(R u76 Z489 76)⟩,⟨(R u29 Z1505 29),Z5568,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u109 Z2358 109),Z6434,(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨Z3465,Z7325,Z3465,Z3465⟩⟩,⟨⟨(R u20 Z941 20),Z4838,(R u20 Z941 20),(R u20 Z941 20)⟩,⟨Z1789,Z5700,Z1789,Z1789⟩,⟨(R u49 Z2591 49),(R Z6658 u116 116),(R u49 Z2591 49),(R u49 Z2591 49)⟩,⟨Z3737,Z7564,Z3737,Z3737⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),(R Z4226 u79 79),(R Z7767 u64 64),(R u1 Z92 1)⟩,⟨(R u24 (R u20 Z1206 20) 24),(R Z5256 u79 79),(R u24 (R u20 Z1206 20) 24),(R u24 (R u20 Z1206 20) 24)⟩,⟨Z2037,Z5990,Z2037,Z2037⟩,⟨(R u113 Z2933 113),(R Z6893 u104 104),(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨Z323,Z4495,Z323,Z323⟩,⟨Z1401,(R Z5467 u107 107),Z1401,Z1401⟩,⟨Z2242,Z6198,Z2242,Z2242⟩,⟨Z3206,Z7155,Z3206,Z3206⟩⟩,⟨⟨(R u76 Z595 76),Z4702,(R u76 Z595 76),(R u76 Z595 76)⟩,⟨(R u29 Z1564 29),Z5604,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨Z2435,Z6520,Z2435,Z2435⟩,⟨Z3569,(R Z7394 u64 64),Z3569,Z3569⟩⟩,⟨⟨(R u24 (R u20 Z994 20) 24),(R Z4860 u103 103),(R u24 (R u20 Z994 20) 24),(R u24 (R u20 Z994 20) 24)⟩,⟨Z1827,(R Z5727 u103 103),Z1827,Z1827⟩,⟨(R u113 Z2719 113),(R Z6723 u104 104),(R u113 Z2719 113),(R u113 Z2719 113)⟩,⟨Z3816,(R Z7612 u116 116),Z3816,Z3816⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z4248 u79 79),(R Z7784 u116 116),(R u65 Z130 65)⟩,⟨(R u29 Z1255 29),(R (R Z5277 u79 79) u103 103),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z2055,(R Z6026 u64 64),Z2055,Z2055⟩,⟨Z2990,(R Z6995 u116 116),Z2990,Z2990⟩⟩,⟨⟨(R u24 Z363 24),(R Z4531 u107 107),(R u24 Z363 24),(R u24 Z363 24)⟩,⟨(R u60 Z1426 60),Z5504,(R u60 Z1426 60),(R u60 Z1426 60)⟩,⟨(R u45 Z2298 45),(R Z6272 u116 116),(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨(R (R Z3315 u124 124) u127 127),Z7211,(R (R Z3315 u124 124) u127 127),(R (R Z3315 u124 124) u127 127)⟩⟩,⟨⟨(R u16 (R u14 Z682 14) 16),(R Z4780 u79 79),(R u16 (R u14 Z682 14) 16),(R u16 (R u14 Z682 14) 16)⟩,⟨(R Z1655 u80 80),(R Z5628 u103 103),(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨(R u113 Z2508 113),Z6564,(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3639,Z7515,Z3639,Z3639⟩⟩,⟨⟨(R u20 Z1013 20),Z4887,(R u20 Z1013 20),(R u20 Z1013 20)⟩,⟨(R (R Z1865 u104 104) u116 116),(R Z5764 u103 103),(R (R Z1865 u104 104) u116 116),(R (R Z1865 u104 104) u116 116)⟩,⟨Z2775,(R Z6800 u116 116),Z2775,Z2775⟩,⟨Z3873,(R Z7691 u116 116),Z3873,Z3873⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4006,Z7725,(R u65 Z23 65)⟩,⟨Z1139,(R Z5223 u79 79),Z1139,Z1139⟩,⟨Z1957,(R Z5818 u103 103),Z1957,Z1957⟩,⟨Z2820,(R Z6842 u116 116),Z2820,Z2820⟩⟩,⟨⟨Z247,Z4370,(R Z7812 u104 104),Z247⟩,⟨Z1330,(R Z5308 u79 79),Z1330,Z1330⟩,⟨Z2159,Z6088,Z2159,Z2159⟩,⟨(R u60 Z3055 60),Z7085,(R u60 Z3055 60),(R u60 Z3055 60)⟩⟩,⟨⟨(R u65 Z446 65),Z4576,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u93 Z1493 93),(R Z5545 u107 107),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u45 Z2330 45),Z6410,(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨Z3417,Z7276,Z3417,Z3417⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z4821,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1749,Z5670,Z1749,Z1749⟩,⟨(R u113 Z2553 113),(R Z6620 u104 104),(R u113 Z2553 113),(R u113 Z2553 113)⟩,⟨Z3708,Z7547,Z3708,Z3708⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4203 u79 79),(R Z7746 u104 104),(R u1 Z44 1)⟩,⟨Z1192,(R (R Z5241 u79 79) u107 107),Z1192,Z1192⟩,⟨Z1989,Z5864,Z1989,Z1989⟩,⟨(R u24 Z2859 24),(R (R Z6862 u64 64) u104 104),(R u24 Z2859 24),(R u24 Z2859 24)⟩⟩,⟨⟨(R Z297 u78 78),(R Z4446 u107 107),(R Z7835 u116 116),(R Z297 u78 78)⟩,⟨Z1374,Z5444,Z1374,Z1374⟩,⟨Z2197,Z6152,Z2197,Z2197⟩,⟨(R u109 (R u93 Z3150 93) 109),(R Z7129 u104 104),(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨(R u76 Z501 76),(R Z4644 u103 103),(R u76 Z501 76),(R u76 Z501 76)⟩,⟨(R u29 Z1509 29),Z5577,(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨Z2382,Z6444,Z2382,Z2382⟩,⟨Z3489,Z7353,Z3489,Z3489⟩⟩,⟨⟨Z979,Z4844,Z979,Z979⟩,⟨(R Z1814 u103 103),(R Z5711 u107 107),(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨(R u113 Z2615 113),(R Z6668 u116 116),(R u113 Z2615 113),(R u113 Z2615 113)⟩,⟨Z3758,Z7579,Z3758,Z3758⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),(R (R Z4231 u79 79) u107 107),(R Z7771 u104 104),(R u1 Z102 1)⟩,⟨(R u24 Z1210 24),(R Z5261 u79 79),(R u24 Z1210 24),(R u24 Z1210 24)⟩,⟨Z2041,(R Z5998 u104 104),Z2041,Z2041⟩,⟨Z2946,Z6949,Z2946,Z2946⟩⟩,⟨⟨(R Z347 u79 79),Z4506,(R Z347 u79 79),(R Z347 u79 79)⟩,⟨Z1408,(R Z5473 u103 103),Z1408,Z1408⟩,⟨(R u60 Z2248 60),(R Z6212 u116 116),(R u60 Z2248 60),(R u60 Z2248 60)⟩,⟨(R (R u63 (R Z3232 u61 61) 63) u64 64),Z7167,(R (R u63 (R Z3232 u61 61) 63) u64 64),(R (R u63 (R Z3232 u61 61) 63) u64 64)⟩⟩,⟨⟨(R u76 Z605 76),Z4715,(R u76 Z605 76),(R u76 Z605 76)⟩,⟨(R u63 (R u29 Z1568 29) 63),Z5610,(R u63 (R u29 Z1568 29) 63),(R u63 (R u29 Z1568 29) 63)⟩,⟨Z2473,Z6534,Z2473,Z2473⟩,⟨Z3575,Z7491,Z3575,Z3575⟩⟩,⟨⟨(R u20 Z998 20),Z4869,(R u20 Z998 20),(R u20 Z998 20)⟩,⟨Z1831,Z5733,Z1831,Z1831⟩,⟨Z2749,Z6739,Z2749,Z2749⟩,⟨Z3827,(R Z7619 u116 116),Z3827,Z3827⟩⟩⟩,⟨⟨⟨(R Z163 u12 12),Z4322,Z7794,(R Z163 u12 12)⟩,⟨(R u93 Z1286 93),(R Z5281 u79 79),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R u45 Z2089 45),Z6046,(R u45 Z2089 45),(R u45 Z2089 45)⟩,⟨(R Z2994 u124 124),(R Z7009 u104 104),(R Z2994 u124 124),(R Z2994 u124 124)⟩⟩,⟨⟨(R u16 Z368 16),Z4536,(R u16 Z368 16),(R u16 Z368 16)⟩,⟨(R u76 Z1442 76),Z5521,(R u76 Z1442 76),(R u76 Z1442 76)⟩,⟨(R u109 Z2313 109),Z6362,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z3321,Z7224,Z3321,Z3321⟩⟩,⟨⟨(R u16 (R u14 Z779 14) 16),Z4801,(R u16 (R u14 Z779 14) 16),(R u16 (R u14 Z779 14) 16)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5636,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2512 113),Z6576,(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3647,Z7519,Z3647,Z3647⟩⟩,⟨⟨(R u29 Z1051 29),Z4894,(R u29 Z1051 29),(R u29 Z1051 29)⟩,⟨(R (R Z1870 u104 104) u116 116),(R Z5774 u107 107),(R (R Z1870 u104 104) u116 116),(R (R Z1870 u104 104) u116 116)⟩,⟨Z2780,Z6807,Z2780,Z2780⟩,⟨Z3877,(R Z7699 u116 116),Z3877,Z3877⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4030,(R Z7732 u64 64),(R u65 Z27 65)⟩,⟨(R Z1144 u88 88),(R (R Z5227 u79 79) u103 103),(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨Z1969,(R (R Z5824 u103 103) u107 107),Z1969,Z1969⟩,⟨(R (R Z2838 u103 103) u127 127),(R Z6848 u104 104),(R (R Z2838 u103 103) u127 127),(R (R Z2838 u103 103) u127 127)⟩⟩,⟨⟨(R u14 Z262 14),(R Z4392 u103 103),(R (R Z7816 u64 64) u104 104),(R u14 Z262 14)⟩,⟨Z1347,(R Z5425 u107 107),Z1347,Z1347⟩,⟨Z2170,Z6114,Z2170,Z2170⟩,⟨(R u60 Z3062 60),Z7091,(R u60 Z3062 60),(R u60 Z3062 60)⟩⟩,⟨⟨Z459,(R Z4599 u107 107),Z459,Z459⟩,⟨(R u93 Z1497 93),Z5554,(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u45 Z2334 45),(R Z6418 u104 104),(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨Z3452,Z7309,Z3452,Z3452⟩⟩,⟨⟨Z926,Z4828,Z926,Z926⟩,⟨Z1759,(R Z5682 u103 103),Z1759,Z1759⟩,⟨(R u113 Z2557 113),(R Z6632 u116 116),(R u113 Z2557 113),(R u113 Z2557 113)⟩,⟨Z3716,(R Z7551 u64 64),Z3716,Z3716⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4210 u79 79),Z7751,(R u65 Z65 65)⟩,⟨(R Z1197 u88 88),(R Z5247 u79 79),(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨Z2001,Z5960,Z2001,Z2001⟩,⟨(R (R Z2890 u88 88) u104 104),(R Z6869 u116 116),(R (R Z2890 u88 88) u104 104),(R (R Z2890 u88 88) u104 104)⟩⟩,⟨⟨Z308,Z4455,(R Z7840 u116 116),Z308⟩,⟨Z1383,(R Z5456 u103 103),Z1383,Z1383⟩,⟨Z2204,Z6160,Z2204,Z2204⟩,⟨(R (R Z3180 u61 61) u64 64),Z7138,(R (R Z3180 u61 61) u64 64),(R (R Z3180 u61 61) u64 64)⟩⟩,⟨⟨(R Z533 u12 12),(R Z4675 u107 107),(R Z533 u12 12),(R Z533 u12 12)⟩,⟨(R u93 Z1530 93),Z5593,(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R u45 Z2386 45),Z6498,(R u45 Z2386 45),(R u45 Z2386 45)⟩,⟨Z3531,Z7363,Z3531,Z3531⟩⟩,⟨⟨(R Z984 u84 84),Z4850,(R Z984 u84 84),(R Z984 u84 84)⟩,⟨Z1819,(R Z5717 u103 103),Z1819,Z1819⟩,⟨(R u60 Z2645 60),Z6680,(R u60 Z2645 60),(R u60 Z2645 60)⟩,⟨Z3763,Z7586,Z3763,Z3763⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z4236 u79 79),(R (R Z7775 u64 64) u104 104),(R u65 Z116 65)⟩,⟨(R u24 Z1215 24),(R Z5266 u79 79),(R u24 Z1215 24),(R u24 Z1215 24)⟩,⟨Z2045,(R Z6006 u116 116),Z2045,Z2045⟩,⟨(R u60 Z2959 60),Z6956,(R u60 Z2959 60),(R u60 Z2959 60)⟩⟩,⟨⟨(R (R Z351 u79 79) u103 103),Z4518,(R (R Z351 u79 79) u103 103),(R (R Z351 u79 79) u103 103)⟩,⟨Z1412,(R Z5486 u103 103),Z1412,Z1412⟩,⟨(R u60 Z2259 60),Z6220,(R u60 Z2259 60),(R u60 Z2259 60)⟩,⟨(R u63 (R Z3237 u61 61) 63),Z7174,(R u63 (R Z3237 u61 61) 63),(R u63 (R Z3237 u61 61) 63)⟩⟩,⟨⟨(R (R u76 Z612 76) u80 80),(R Z4771 u79 79),(R (R u76 Z612 76) u80 80),(R (R u76 Z612 76) u80 80)⟩,⟨(R u93 Z1590 93),(R Z5617 u103 103),(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R (R Z2486 u80 80) u104 104),Z6542,(R (R Z2486 u80 80) u104 104),(R (R Z2486 u80 80) u104 104)⟩,⟨Z3591,(R Z7495 u116 116),Z3591,Z3591⟩⟩,⟨⟨(R u24 (R u20 Z1002 20) 24),(R Z4876 u103 103),(R u24 (R u20 Z1002 20) 24),(R u24 (R u20 Z1002 20) 24)⟩,⟨Z1835,(R Z5739 u107 107),Z1835,Z1835⟩,⟨Z2756,Z6746,Z2756,Z2756⟩,⟨Z3854,Z7628,Z3854,Z3854⟩⟩⟩,⟨⟨⟨(R u76 Z178 76),Z4334,(R Z7798 u104 104),(R u76 Z178 76)⟩,⟨(R u93 Z1299 93),(R (R Z5287 u79 79) u103 103),(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨(R u109 Z2128 109),Z6060,(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨Z2999,(R Z7014 u104 104),Z2999,Z2999⟩⟩,⟨⟨(R u24 (R u16 Z373 16) 24),Z4546,(R u24 (R u16 Z373 16) 24),(R u24 (R u16 Z373 16) 24)⟩,⟨(R u29 Z1473 29),Z5527,(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u109 Z2317 109),Z6376,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z3333,(R Z7249 u104 104),Z3333,Z3333⟩⟩,⟨⟨(R u16 Z786 16),(R Z4805 u103 103),(R u16 Z786 16),(R u16 Z786 16)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5645,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2516 113),Z6584,(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3674,Z7524,Z3674,Z3674⟩⟩,⟨⟨(R u93 Z1082 93),(R Z5209 u79 79),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨(R u109 Z1906 109),Z5781,(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨Z2784,(R Z6812 u116 116),Z2784,Z2784⟩,⟨Z3881,(R Z7709 u104 104),Z3881,Z3881⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3886,Z7716,(R u1 Z8 1)⟩,⟨Z1105,(R (R Z5214 u79 79) u103 103),Z1105,Z1105⟩,⟨Z1940,Z5797,Z1940,Z1940⟩,⟨(R u63 Z2796 63),Z6830,(R u63 Z2796 63),(R u63 Z2796 63)⟩⟩,⟨⟨(R u1 Z195 1),(R Z4347 u107 107),(R (R Z7804 u104 104) u116 116),(R u1 Z195 1)⟩,⟨Z1317,(R Z5294 u79 79),Z1317,Z1317⟩,⟨Z2150,(R Z6072 u104 104),Z2150,Z2150⟩,⟨(R u63 Z3018 63),(R Z7033 u64 64),(R u63 Z3018 63),(R u63 Z3018 63)⟩⟩,⟨⟨(R (R (R Z404 u80 80) u88 88) u104 104),Z4556,(R (R (R Z404 u80 80) u88 88) u104 104),(R (R (R Z404 u80 80) u88 88) u104 104)⟩,⟨(R u93 Z1486 93),(R Z5536 u107 107),(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u109 Z2322 109),Z6386,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3352,(R Z7259 u116 116),Z3352,Z3352⟩⟩,⟨⟨(R u16 Z797 16),Z4814,(R u16 Z797 16),(R u16 Z797 16)⟩,⟨Z1723,Z5658,Z1723,Z1723⟩,⟨Z2522,(R (R Z6606 u104 104) u116 116),Z2522,Z2522⟩,⟨Z3684,Z7535,Z3684,Z3684⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4042,Z7738,(R u65 Z32 65)⟩,⟨(R u24 Z1154 24),(R Z5233 u79 79),(R u24 Z1154 24),(R u24 Z1154 24)⟩,⟨(R Z1974 u104 104),(R Z5839 u107 107),(R Z1974 u104 104),(R Z1974 u104 104)⟩,⟨(R u24 Z2844 24),(R Z6855 u64 64),(R u24 Z2844 24),(R u24 Z2844 24)⟩⟩,⟨⟨Z277,Z4406,(R (R Z7822 u64 64) u116 116),Z277⟩,⟨Z1356,Z5434,Z1356,Z1356⟩,⟨Z2184,Z6130,Z2184,Z2184⟩,⟨(R (R u60 Z3073 60) u64 64),(R Z7120 u104 104),(R (R u60 Z3073 60) u64 64),(R (R u60 Z3073 60) u64 64)⟩⟩,⟨⟨(R u14 Z478 14),(R (R Z4626 u103 103) u107 107),(R u14 Z478 14),(R u14 Z478 14)⟩,⟨(R u29 Z1502 29),(R Z5562 u103 103),(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u45 (R u14 Z2339 14) 45),(R Z6428 u116 116),(R u45 (R u14 Z2339 14) 45),(R u45 (R u14 Z2339 14) 45)⟩,⟨Z3460,Z7317,Z3460,Z3460⟩⟩,⟨⟨(R Z933 u84 84),Z4833,(R Z933 u84 84),(R Z933 u84 84)⟩,⟨Z1765,(R Z5693 u107 107),Z1765,Z1765⟩,⟨(R u49 Z2579 49),Z6648,(R u49 Z2579 49),(R u49 Z2579 49)⟩,⟨Z3729,(R (R Z7556 u64 64) u116 116),Z3729,Z3729⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4220 u79 79),(R Z7757 u116 116),(R u65 Z70 65)⟩,⟨(R u24 Z1203 24),(R (R Z5252 u79 79) u107 107),(R u24 Z1203 24),(R u24 Z1203 24)⟩,⟨Z2034,Z5978,Z2034,Z2034⟩,⟨(R u113 Z2921 113),Z6876,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z320,(R Z4490 u107 107),(R Z7851 u64 64),Z320⟩,⟨Z1391,Z5464,Z1391,Z1391⟩,⟨Z2213,Z6184,Z2213,Z2213⟩,⟨Z3197,(R Z7150 u104 104),Z3197,Z3197⟩⟩,⟨⟨(R (R Z564 u79 79) u107 107),Z4694,(R (R Z564 u79 79) u107 107),(R (R Z564 u79 79) u107 107)⟩,⟨Z1553,Z5601,Z1553,Z1553⟩,⟨(R u45 Z2397 45),(R Z6510 u116 116),(R u45 Z2397 45),(R u45 Z2397 45)⟩,⟨Z3563,(R Z7377 u116 116),Z3563,Z3563⟩⟩,⟨⟨(R u20 Z991 20),Z4855,(R u20 Z991 20),(R u20 Z991 20)⟩,⟨Z1824,Z5723,Z1824,Z1824⟩,⟨(R u49 Z2688 49),(R Z6710 u64 64),(R u49 Z2688 49),(R u49 Z2688 49)⟩,⟨Z3774,(R (R Z7606 u104 104) u116 116),Z3774,Z3774⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z4245 u79 79),Z7780,(R u65 Z127 65)⟩,⟨(R u24 (R u20 Z1220 20) 24),(R Z5272 u79 79),(R u24 (R u20 Z1220 20) 24),(R u24 (R u20 Z1220 20) 24)⟩,⟨Z2051,Z6016,Z2051,Z2051⟩,⟨Z2979,Z6992,Z2979,Z2979⟩⟩,⟨⟨(R u24 Z359 24),Z4526,(R u24 Z359 24),(R u24 Z359 24)⟩,⟨(R u20 Z1418 20),(R Z5497 u107 107),(R u20 Z1418 20),(R u20 Z1418 20)⟩,⟨(R u76 Z2286 76),(R Z6262 u104 104),(R u76 Z2286 76),(R u76 Z2286 76)⟩,⟨(R (R Z3311 u124 124) u127 127),Z7206,(R (R Z3311 u124 124) u127 127),(R (R Z3311 u124 124) u127 127)⟩⟩,⟨⟨(R (R u76 Z617 76) u80 80),(R Z4777 u79 79),(R (R u76 Z617 76) u80 80),(R (R u76 Z617 76) u80 80)⟩,⟨Z1645,Z5623,Z1645,Z1645⟩,⟨(R u49 Z2505 49),Z6554,(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3633,Z7512,Z3633,Z3633⟩⟩,⟨⟨(R u24 (R u20 Z1007 20) 24),(R Z4883 u107 107),(R u24 (R u20 Z1007 20) 24),(R u24 (R u20 Z1007 20) 24)⟩,⟨Z1848,Z5754,Z1848,Z1848⟩,⟨Z2772,Z6797,Z2772,Z2772⟩,⟨Z3864,Z7688,Z3864,Z3864⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3994,(R Z7721 u116 116),(R u65 Z20 65)⟩,⟨Z1120,(R Z5218 u79 79),Z1120,Z1120⟩,⟨Z1948,Z5807,Z1948,Z1948⟩,⟨(R u63 Z2807 63),Z6839,(R u63 Z2807 63),(R u63 Z2807 63)⟩⟩,⟨⟨(R u65 Z232 65),Z4356,(R Z7808 u104 104),(R u65 Z232 65)⟩,⟨Z1327,(R (R Z5301 u79 79) u107 107),Z1327,Z1327⟩,⟨Z2156,Z6082,Z2156,Z2156⟩,⟨(R (R Z3049 u107 107) u124 124),(R Z7060 u104 104),(R (R Z3049 u107 107) u124 124),(R (R Z3049 u107 107) u124 124)⟩⟩,⟨⟨(R u65 Z434 65),(R Z4568 u107 107),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u93 Z1490 93),Z5542,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u109 Z2326 109),(R Z6400 u64 64),(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3384,(R Z7269 u104 104),Z3384,Z3384⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R Z4818 u103 103),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1735,(R Z5666 u107 107),Z1735,Z1735⟩,⟨(R u49 Z2528 49),(R Z6614 u104 104),(R u49 Z2528 49),(R u49 Z2528 49)⟩,⟨Z3691,(R (R Z7540 u104 104) u116 116),Z3691,Z3691⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4199 u79 79),(R Z7743 u104 104),(R u1 Z40 1)⟩,⟨Z1167,(R Z5238 u79 79),Z1167,Z1167⟩,⟨Z1983,(R Z5853 u107 107),Z1983,Z1983⟩,⟨Z2852,(R Z6859 u104 104),Z2852,Z2852⟩⟩,⟨⟨Z289,Z4426,Z7830,Z289⟩,⟨Z1360,Z5439,Z1360,Z1360⟩,⟨Z2188,(R Z6146 u116 116),Z2188,Z2188⟩,⟨(R (R u60 Z3077 60) u64 64),Z7125,(R (R u60 Z3077 60) u64 64),(R (R u60 Z3077 60) u64 64)⟩⟩,⟨⟨Z495,(R Z4634 u103 103),Z495,Z495⟩,⟨(R u29 (R u14 Z1506 14) 29),(R Z5572 u107 107),(R u29 (R u14 Z1506 14) 29),(R u29 (R u14 Z1506 14) 29)⟩,⟨(R u109 Z2360 109),Z6436,(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨Z3467,(R Z7326 u116 116),Z3467,Z3467⟩⟩,⟨⟨(R u20 Z944 20),Z4840,(R u20 Z944 20),(R u20 Z944 20)⟩,⟨Z1791,Z5708,Z1791,Z1791⟩,⟨(R u113 Z2612 113),(R Z6660 u116 116),(R u113 Z2612 113),(R u113 Z2612 113)⟩,⟨Z3738,(R Z7565 u64 64),Z3738,Z3738⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),(R Z4227 u79 79),(R Z7768 u64 64),(R u1 Z99 1)⟩,⟨(R u24 (R u20 Z1207 20) 24),(R Z5258 u79 79),(R u24 (R u20 Z1207 20) 24),(R u24 (R u20 Z1207 20) 24)⟩,⟨Z2038,Z5992,Z2038,Z2038⟩,⟨(R u113 Z2934 113),Z6910,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨Z325,Z4496,Z325,Z325⟩,⟨Z1404,Z5468,Z1404,Z1404⟩,⟨Z2243,Z6200,Z2243,Z2243⟩,⟨Z3207,Z7156,Z3207,Z3207⟩⟩,⟨⟨(R u76 Z599 76),Z4703,(R u76 Z599 76),(R u76 Z599 76)⟩,⟨(R u29 Z1565 29),Z5606,(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u16 Z2453 16),Z6524,(R u16 Z2453 16),(R u16 Z2453 16)⟩,⟨Z3570,Z7395,Z3570,Z3570⟩⟩,⟨⟨(R u24 (R u20 Z995 20) 24),Z4864,(R u24 (R u20 Z995 20) 24),(R u24 (R u20 Z995 20) 24)⟩,⟨Z1828,(R Z5728 u103 103),Z1828,Z1828⟩,⟨Z2734,(R Z6725 u116 116),Z2734,Z2734⟩,⟨Z3817,Z7616,Z3817,Z3817⟩⟩⟩,⟨⟨⟨Z139,Z4314,(R Z7785 u116 116),Z139⟩,⟨(R u29 Z1261 29),(R Z5278 u79 79),(R u29 Z1261 29),(R u29 Z1261 29)⟩,⟨Z2056,Z6030,Z2056,Z2056⟩,⟨Z2991,(R Z7001 u104 104),Z2991,Z2991⟩⟩,⟨⟨(R u24 Z365 24),(R Z4532 u107 107),(R u24 Z365 24),(R u24 Z365 24)⟩,⟨(R u60 (R u20 Z1428 20) 60),Z5511,(R u60 (R u20 Z1428 20) 60),(R u60 (R u20 Z1428 20) 60)⟩,⟨(R u45 Z2302 45),Z6274,(R u45 Z2302 45),(R u45 Z2302 45)⟩,⟨Z3317,Z7212,Z3317,Z3317⟩⟩,⟨⟨(R u14 (R Z696 u13 13) 14),(R Z4782 u79 79),(R u14 (R Z696 u13 13) 14),(R u14 (R Z696 u13 13) 14)⟩,⟨(R (R Z1656 u80 80) u88 88),(R Z5630 u103 103),(R (R Z1656 u80 80) u88 88),(R (R Z1656 u80 80) u88 88)⟩,⟨(R u113 Z2509 113),(R Z6570 u104 104),(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3642,(R Z7516 u116 116),Z3642,Z3642⟩⟩,⟨⟨Z1042,(R Z4889 u107 107),Z1042,Z1042⟩,⟨(R Z1866 u104 104),Z5769,(R Z1866 u104 104),(R Z1866 u104 104)⟩,⟨Z2776,Z6803,Z2776,Z2776⟩,⟨Z3874,Z7693,Z3874,Z3874⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4008,Z7728,(R u65 Z24 65)⟩,⟨Z1140,(R Z5224 u79 79),Z1140,Z1140⟩,⟨Z1960,(R Z5819 u103 103),Z1960,Z1960⟩,⟨(R (R Z2834 u103 103) u127 127),Z6843,(R (R Z2834 u103 103) u127 127),(R (R Z2834 u103 103) u127 127)⟩⟩,⟨⟨(R u14 Z255 14),Z4374,(R Z7813 u104 104),(R u14 Z255 14)⟩,⟨Z1333,Z5420,Z1333,Z1333⟩,⟨Z2160,Z6092,Z2160,Z2160⟩,⟨(R u60 Z3056 60),Z7086,(R u60 Z3056 60),(R u60 Z3056 60)⟩⟩,⟨⟨(R u65 Z447 65),Z4583,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u93 Z1494 93),Z5546,(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u45 Z2331 45),Z6412,(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z3422,Z7288,Z3422,Z3422⟩⟩,⟨⟨Z883,Z4822,Z883,Z883⟩,⟨Z1752,Z5675,Z1752,Z1752⟩,⟨(R u113 Z2554 113),(R Z6622 u104 104),(R u113 Z2554 113),(R u113 Z2554 113)⟩,⟨Z3710,Z7548,Z3710,Z3710⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4204 u79 79),(R (R Z7747 u64 64) u104 104),(R u65 Z62 65)⟩,⟨Z1193,(R Z5242 u79 79),Z1193,Z1193⟩,⟨Z1996,Z5954,Z1996,Z1996⟩,⟨(R Z2861 u64 64),(R Z6863 u116 116),(R Z2861 u64 64),(R Z2861 u64 64)⟩⟩,⟨⟨(R Z298 u78 78),Z4450,(R (R Z7836 u64 64) u116 116),(R Z298 u78 78)⟩,⟨Z1380,(R Z5448 u107 107),Z1380,Z1380⟩,⟨Z2198,Z6154,Z2198,Z2198⟩,⟨(R u109 (R u93 Z3151 93) 109),(R Z7131 u116 116),(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨(R Z510 u78 78),(R Z4651 u107 107),(R Z510 u78 78),(R Z510 u78 78)⟩,⟨(R u29 (R u14 Z1510 14) 29),Z5579,(R u29 (R u14 Z1510 14) 29),(R u29 (R u14 Z1510 14) 29)⟩,⟨(R u45 Z2383 45),(R Z6448 u64 64),(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨Z3498,(R Z7354 u104 104),Z3498,Z3498⟩⟩,⟨⟨Z980,Z4845,Z980,Z980⟩,⟨(R Z1815 u107 107),Z5712,(R Z1815 u107 107),(R Z1815 u107 107)⟩,⟨(R u113 Z2616 113),(R (R Z6672 u64 64) u116 116),(R u113 Z2616 113),(R u113 Z2616 113)⟩,⟨Z3759,Z7581,Z3759,Z3759⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),(R (R Z4232 u79 79) u107 107),(R Z7772 u104 104),(R u1 Z103 1)⟩,⟨(R u24 (R u20 Z1212 20) 24),(R (R Z5262 u79 79) u107 107),(R u24 (R u20 Z1212 20) 24),(R u24 (R u20 Z1212 20) 24)⟩,⟨Z2042,(R Z6000 u104 104),Z2042,Z2042⟩,⟨(R u60 Z2949 60),Z6950,(R u60 Z2949 60),(R u60 Z2949 60)⟩⟩,⟨⟨(R (R Z348 u79 79) u103 103),Z4514,(R (R Z348 u79 79) u103 103),(R (R Z348 u79 79) u103 103)⟩,⟨Z1409,Z5477,Z1409,Z1409⟩,⟨(R u60 Z2250 60),Z6214,(R u60 Z2250 60),(R u60 Z2250 60)⟩,⟨(R (R u63 (R Z3233 u61 61) 63) u64 64),Z7168,(R (R u63 (R Z3233 u61 61) 63) u64 64),(R (R u63 (R Z3233 u61 61) 63) u64 64)⟩⟩,⟨⟨(R u76 Z606 76),Z4716,(R u76 Z606 76),(R u76 Z606 76)⟩,⟨(R u63 (R u29 Z1569 29) 63),Z5612,(R u63 (R u29 Z1569 29) 63),(R u63 (R u29 Z1569 29) 63)⟩,⟨(R Z2482 u104 104),Z6536,(R Z2482 u104 104),(R Z2482 u104 104)⟩,⟨Z3578,Z7492,Z3578,Z3578⟩⟩,⟨⟨(R u20 Z999 20),Z4871,(R u20 Z999 20),(R u20 Z999 20)⟩,⟨Z1832,Z5734,Z1832,Z1832⟩,⟨Z2750,(R Z6740 u104 104),Z2750,Z2750⟩,⟨Z3829,(R Z7620 u116 116),Z3829,Z3829⟩⟩⟩,⟨⟨⟨(R u76 Z172 76),Z4326,(R Z7795 u64 64),(R u76 Z172 76)⟩,⟨(R u93 Z1287 93),(R Z5283 u79 79),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z2107,Z6048,Z2107,Z2107⟩,⟨(R Z2995 u124 124),(R (R Z7010 u104 104) u116 116),(R Z2995 u124 124),(R Z2995 u124 124)⟩⟩,⟨⟨(R u24 Z369 24),Z4538,(R u24 Z369 24),(R u24 Z369 24)⟩,⟨(R u76 Z1445 76),Z5522,(R u76 Z1445 76),(R u76 Z1445 76)⟩,⟨(R u109 Z2314 109),Z6364,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3323,Z7239,Z3323,Z3323⟩⟩,⟨⟨(R u16 (R u14 Z780 14) 16),Z4802,(R u16 (R u14 Z780 14) 16),(R u16 (R u14 Z780 14) 16)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z5638 u107 107),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2513 113),(R Z6578 u116 116),(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3665,Z7520,Z3665,Z3665⟩⟩,⟨⟨(R u93 Z1070 93),Z4896,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1871,(R Z5775 u107 107),Z1871,Z1871⟩,⟨Z2781,Z6808,Z2781,Z2781⟩,⟨Z3878,(R Z7705 u104 104),Z3878,Z3878⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4031,(R Z7733 u104 104),(R u65 Z28 65)⟩,⟨(R Z1145 u88 88),(R Z5228 u79 79),(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨Z1970,(R Z5828 u103 103),Z1970,Z1970⟩,⟨(R (R Z2839 u103 103) u127 127),Z6849,(R (R Z2839 u103 103) u127 127),(R (R Z2839 u103 103) u127 127)⟩⟩,⟨⟨Z263,Z4394,(R (R Z7817 u64 64) u104 104),Z263⟩,⟨Z1348,Z5426,Z1348,Z1348⟩,⟨Z2176,Z6118,Z2176,Z2176⟩,⟨(R u60 Z3066 60),Z7092,(R u60 Z3066 60),(R u60 Z3066 60)⟩⟩,⟨⟨(R u14 Z465 14),Z4604,(R u14 Z465 14),(R u14 Z465 14)⟩,⟨(R u93 Z1498 93),Z5555,(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u45 Z2335 45),(R Z6420 u104 104),(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨Z3454,Z7310,Z3454,Z3454⟩⟩,⟨⟨Z927,Z4829,Z927,Z927⟩,⟨Z1760,(R Z5683 u103 103),Z1760,Z1760⟩,⟨(R u113 Z2558 113),Z6634,(R u113 Z2558 113),(R u113 Z2558 113)⟩,⟨Z3718,(R Z7552 u116 116),Z3718,Z3718⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4211 u79 79),Z7752,(R u65 Z66 65)⟩,⟨(R Z1198 u88 88),(R Z5248 u79 79),(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨Z2003,Z5962,Z2003,Z2003⟩,⟨(R (R (R Z2891 u88 88) u104 104) u116 116),(R Z6871 u116 116),(R (R (R Z2891 u88 88) u104 104) u116 116),(R (R (R Z2891 u88 88) u104 104) u116 116)⟩⟩,⟨⟨Z309,Z4462,(R (R Z7841 u64 64) u116 116),Z309⟩,⟨Z1384,Z5457,Z1384,Z1384⟩,⟨Z2205,Z6164,Z2205,Z2205⟩,⟨(R (R Z3181 u61 61) u64 64),(R Z7139 u116 116),(R (R Z3181 u61 61) u64 64),(R (R Z3181 u61 61) u64 64)⟩⟩,⟨⟨(R Z534 u12 12),(R Z4676 u107 107),(R Z534 u12 12),(R Z534 u12 12)⟩,⟨(R u93 Z1531 93),Z5594,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u45 Z2393 45),Z6500,(R u45 Z2393 45),(R u45 Z2393 45)⟩,⟨Z3540,(R Z7364 u116 116),Z3540,Z3540⟩⟩,⟨⟨(R Z985 u84 84),(R Z4851 u103 103),(R Z985 u84 84),(R Z985 u84 84)⟩,⟨Z1820,Z5718,Z1820,Z1820⟩,⟨(R u60 (R u20 Z2646 20) 60),Z6692,(R u60 (R u20 Z2646 20) 60),(R u60 (R u20 Z2646 20) 60)⟩,⟨Z3764,(R Z7587 u64 64),Z3764,Z3764⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z4237 u79 79),(R Z7776 u116 116),(R u65 Z117 65)⟩,⟨(R u24 Z1216 24),(R Z5268 u79 79),(R u24 Z1216 24),(R u24 Z1216 24)⟩,⟨Z2046,(R Z6008 u116 116),Z2046,Z2046⟩,⟨(R u60 Z2961 60),(R Z6958 u64 64),(R u60 Z2961 60),(R u60 Z2961 60)⟩⟩,⟨⟨(R (R Z352 u79 79) u103 103),Z4520,(R (R Z352 u79 79) u103 103),(R (R Z352 u79 79) u103 103)⟩,⟨Z1413,Z5489,Z1413,Z1413⟩,⟨(R Z2264 u12 12),Z6242,(R Z2264 u12 12),(R Z2264 u12 12)⟩,⟨Z3304,(R Z7180 u104 104),Z3304,Z3304⟩⟩,⟨⟨(R (R u76 Z613 76) u80 80),(R Z4772 u79 79),(R (R u76 Z613 76) u80 80),(R (R u76 Z613 76) u80 80)⟩,⟨(R (R Z1604 u79 79) u127 127),Z5618,(R (R Z1604 u79 79) u127 127),(R (R Z1604 u79 79) u127 127)⟩,⟨(R (R Z2487 u80 80) u104 104),Z6544,(R (R Z2487 u80 80) u104 104),(R (R Z2487 u80 80) u104 104)⟩,⟨Z3596,Z7497,Z3596,Z3596⟩⟩,⟨⟨(R u20 Z1003 20),(R (R Z4877 u103 103) u107 107),(R u20 Z1003 20),(R u20 Z1003 20)⟩,⟨Z1836,(R Z5741 u107 107),Z1836,Z1836⟩,⟨Z2757,(R Z6758 u116 116),Z2757,Z2757⟩,⟨Z3858,(R Z7629 u64 64),Z3858,Z3858⟩⟩⟩,⟨⟨⟨Z180,Z4336,(R Z7799 u104 104),Z180⟩,⟨Z1304,(R (R Z5288 u79 79) u103 103),Z1304,Z1304⟩,⟨(R Z2133 u107 107),Z6062,(R Z2133 u107 107),(R Z2133 u107 107)⟩,⟨(R u60 Z3003 60),(R (R Z7015 u64 64) u104 104),(R u60 Z3003 60),(R u60 Z3003 60)⟩⟩,⟨⟨Z380,Z4547,Z380,Z380⟩,⟨(R u29 Z1477 29),Z5528,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u109 Z2318 109),(R Z6378 u116 116),(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨Z3335,Z7250,Z3335,Z3335⟩⟩,⟨⟨(R u16 Z787 16),Z4806,(R u16 Z787 16),(R u16 Z787 16)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5648,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2517 113),Z6588,(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3675,(R Z7525 u116 116),Z3675,Z3675⟩⟩,⟨⟨(R u93 Z1083 93),(R Z5210 u79 79),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨(R Z1920 u103 103),Z5784,(R Z1920 u103 103),(R Z1920 u103 103)⟩,⟨Z2785,Z6815,Z2785,Z2785⟩,⟨Z3882,(R Z7710 u104 104),Z3882,Z3882⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),(R Z3982 u79 79),(R Z7717 u64 64),(R u1 Z12 1)⟩,⟨(R u24 Z1107 24),(R Z5215 u79 79),(R u24 Z1107 24),(R u24 Z1107 24)⟩,⟨Z1943,Z5798,Z1943,Z1943⟩,⟨(R u63 Z2802 63),(R Z6831 u104 104),(R u63 Z2802 63),(R u63 Z2802 63)⟩⟩,⟨⟨(R u65 Z221 65),Z4350,(R (R Z7805 u104 104) u116 116),(R u65 Z221 65)⟩,⟨Z1321,(R Z5296 u79 79),Z1321,Z1321⟩,⟨Z2151,Z6076,Z2151,Z2151⟩,⟨(R (R (R Z3046 u107 107) u124 124) u127 127),Z7039,(R (R (R Z3046 u107 107) u124 124) u127 127),(R (R (R Z3046 u107 107) u124 124) u127 127)⟩⟩,⟨⟨(R (R (R Z405 u80 80) u88 88) u104 104),(R Z4557 u103 103),(R (R (R Z405 u80 80) u88 88) u104 104),(R (R (R Z405 u80 80) u88 88) u104 104)⟩,⟨(R u93 Z1487 93),Z5537,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u109 Z2323 109),Z6388,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3353,Z7262,Z3353,Z3353⟩⟩,⟨⟨(R u16 (R Z802 u12 12) 16),Z4815,(R u16 (R Z802 u12 12) 16),(R u16 (R Z802 u12 12) 16)⟩,⟨Z1729,Z5659,Z1729,Z1729⟩,⟨(R u49 Z2523 49),(R (R Z6608 u104 104) u116 116),(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨Z3688,Z7536,Z3688,Z3688⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4043,Z7739,(R u65 Z34 65)⟩,⟨(R u24 Z1155 24),(R Z5235 u79 79),(R u24 Z1155 24),(R u24 Z1155 24)⟩,⟨Z1975,Z5843,Z1975,Z1975⟩,⟨Z2846,(R Z6856 u104 104),Z2846,Z2846⟩⟩,⟨⟨Z283,Z4414,Z7825,Z283⟩,⟨Z1357,(R Z5435 u103 103),Z1357,Z1357⟩,⟨Z2185,Z6136,Z2185,Z2185⟩,⟨(R (R u60 Z3074 60) u64 64),Z7121,(R (R u60 Z3074 60) u64 64),(R (R u60 Z3074 60) u64 64)⟩⟩,⟨⟨(R Z483 u12 12),(R (R Z4627 u103 103) u107 107),(R Z483 u12 12),(R Z483 u12 12)⟩,⟨(R u29 (R u14 Z1503 14) 29),(R Z5564 u103 103),(R u29 (R u14 Z1503 14) 29),(R u29 (R u14 Z1503 14) 29)⟩,⟨(R u109 Z2356 109),Z6430,(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨Z3462,Z7318,Z3462,Z3462⟩⟩,⟨⟨Z934,Z4834,Z934,Z934⟩,⟨Z1770,(R Z5694 u107 107),Z1770,Z1770⟩,⟨(R u49 Z2587 49),(R Z6654 u116 116),(R u49 Z2587 49),(R u49 Z2587 49)⟩,⟨Z3733,Z7559,Z3733,Z3733⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z4223 u79 79) u103 103),(R (R Z7758 u64 64) u116 116),(R u65 Z71 65)⟩,⟨(R u24 Z1204 24),(R Z5253 u79 79),(R u24 Z1204 24),(R u24 Z1204 24)⟩,⟨Z2035,Z5980,Z2035,Z2035⟩,⟨(R u113 Z2927 113),Z6881,(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨Z321,(R Z4492 u107 107),(R Z7852 u64 64),Z321⟩,⟨Z1394,(R Z5465 u103 103),Z1394,Z1394⟩,⟨Z2214,Z6194,Z2214,Z2214⟩,⟨Z3198,(R Z7152 u116 116),Z3198,Z3198⟩⟩,⟨⟨(R u76 Z593 76),Z4696,(R u76 Z593 76),(R u76 Z593 76)⟩,⟨(R u29 Z1554 29),(R Z5602 u107 107),(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u63 (R u45 Z2398 45) 63),(R Z6512 u116 116),(R u63 (R u45 Z2398 45) 63),(R u63 (R u45 Z2398 45) 63)⟩,⟨Z3564,Z7381,Z3564,Z3564⟩⟩,⟨⟨(R u20 Z992 20),Z4857,(R u20 Z992 20),(R u20 Z992 20)⟩,⟨Z1825,(R Z5725 u103 103),Z1825,Z1825⟩,⟨(R u113 Z2708 113),Z6713,(R u113 Z2708 113),(R u113 Z2708 113)⟩,⟨Z3811,(R Z7608 u104 104),Z3811,Z3811⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z4246 u79 79),(R Z7782 u116 116),(R u65 Z128 65)⟩,⟨(R u24 Z1221 24),(R Z5273 u79 79),(R u24 Z1221 24),(R u24 Z1221 24)⟩,⟨Z2052,Z6020,Z2052,Z2052⟩,⟨Z2982,(R Z6993 u104 104),Z2982,Z2982⟩⟩,⟨⟨(R u24 (R u16 Z361 16) 24),Z4528,(R u24 (R u16 Z361 16) 24),(R u24 (R u16 Z361 16) 24)⟩,⟨(R u60 Z1420 60),Z5499,(R u60 Z1420 60),(R u60 Z1420 60)⟩,⟨(R (R Z2289 u107 107) u124 124),Z6266,(R (R Z2289 u107 107) u124 124),(R (R Z2289 u107 107) u124 124)⟩,⟨(R (R Z3312 u124 124) u127 127),Z7208,(R (R Z3312 u124 124) u127 127),(R (R Z3312 u124 124) u127 127)⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),(R (R Z4778 u79 79) u107 107),(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R (R Z1653 u80 80) u88 88),(R Z5625 u103 103),(R (R Z1653 u80 80) u88 88),(R (R Z1653 u80 80) u88 88)⟩,⟨(R u113 Z2506 113),Z6556,(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3635,Z7513,Z3635,Z3635⟩⟩,⟨⟨(R u24 (R u20 Z1008 20) 24),Z4884,(R u24 (R u20 Z1008 20) 24),(R u24 (R u20 Z1008 20) 24)⟩,⟨Z1853,Z5757,Z1853,Z1853⟩,⟨Z2773,(R Z6798 u104 104),Z2773,Z2773⟩,⟨Z3866,(R Z7689 u104 104),Z3866,Z3866⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3998,(R (R Z7722 u64 64) u116 116),(R u65 Z21 65)⟩,⟨Z1128,(R Z5220 u79 79),Z1128,Z1128⟩,⟨Z1949,Z5809,Z1949,Z1949⟩,⟨Z2810,(R Z6840 u104 104),Z2810,Z2810⟩⟩,⟨⟨(R u65 Z233 65),Z4362,(R Z7809 u104 104),(R u65 Z233 65)⟩,⟨Z1328,(R Z5303 u79 79),Z1328,Z1328⟩,⟨Z2157,Z6084,Z2157,Z2157⟩,⟨(R (R (R Z3050 u107 107) u124 124) u127 127),Z7082,(R (R (R Z3050 u107 107) u124 124) u127 127),(R (R (R Z3050 u107 107) u124 124) u127 127)⟩⟩,⟨⟨(R u65 Z440 65),Z4571,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u93 Z1491 93),(R Z5543 u103 103),(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u109 Z2328 109),Z6406,(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z3385,(R Z7272 u116 116),Z3385,Z3385⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z4819,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1736,Z5667,Z1736,Z1736⟩,⟨(R u49 Z2530 49),(R Z6616 u104 104),(R u49 Z2530 49),(R u49 Z2530 49)⟩,⟨Z3704,(R Z7544 u104 104),Z3704,Z3704⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4200 u79 79),(R Z7744 u104 104),(R u1 Z42 1)⟩,⟨Z1174,(R (R Z5239 u79 79) u103 103),Z1174,Z1174⟩,⟨Z1984,(R Z5855 u107 107),Z1984,Z1984⟩,⟨(R u24 Z2853 24),(R Z6860 u104 104),(R u24 Z2853 24),(R u24 Z2853 24)⟩⟩,⟨⟨(R Z294 u78 78),Z4430,(R Z7832 u64 64),(R Z294 u78 78)⟩,⟨Z1368,Z5441,Z1368,Z1368⟩,⟨Z2191,(R Z6148 u116 116),Z2191,Z2191⟩,⟨(R (R u60 Z3078 60) u64 64),Z7126,(R (R u60 Z3078 60) u64 64),(R (R u60 Z3078 60) u64 64)⟩⟩,⟨⟨(R u76 Z499 76),(R Z4636 u103 103),(R u76 Z499 76),(R u76 Z499 76)⟩,⟨(R u29 Z1507 29),(R Z5573 u107 107),(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u109 Z2361 109),Z6438,(R u109 Z2361 109),(R u109 Z2361 109)⟩,⟨Z3469,Z7330,Z3469,Z3469⟩⟩,⟨⟨(R u20 Z945 20),(R Z4841 u103 103),(R u20 Z945 20),(R u20 Z945 20)⟩,⟨(R (R Z1812 u103 103) u107 107),(R Z5709 u103 103),(R (R Z1812 u103 103) u107 107),(R (R Z1812 u103 103) u107 107)⟩,⟨(R u113 Z2613 113),(R Z6664 u116 116),(R u113 Z2613 113),(R u113 Z2613 113)⟩,⟨Z3739,(R Z7566 u64 64),Z3739,Z3739⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),(R Z4228 u79 79),(R Z7769 u104 104),(R u1 Z100 1)⟩,⟨(R u24 (R u20 Z1208 20) 24),(R Z5259 u79 79),(R u24 (R u20 Z1208 20) 24),(R u24 (R u20 Z1208 20) 24)⟩,⟨Z2039,Z5994,Z2039,Z2039⟩,⟨(R u113 Z2939 113),Z6918,(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨Z329,Z4498,Z329,Z329⟩,⟨Z1406,Z5469,Z1406,Z1406⟩,⟨Z2244,(R Z6202 u104 104),Z2244,Z2244⟩,⟨Z3208,(R Z7160 u116 116),Z3208,Z3208⟩⟩,⟨⟨(R u76 Z600 76),Z4704,(R u76 Z600 76),(R u76 Z600 76)⟩,⟨(R u63 (R u29 Z1566 29) 63),Z5608,(R u63 (R u29 Z1566 29) 63),(R u63 (R u29 Z1566 29) 63)⟩,⟨(R Z2456 u64 64),Z6528,(R Z2456 u64 64),(R Z2456 u64 64)⟩,⟨Z3572,(R Z7397 u64 64),Z3572,Z3572⟩⟩,⟨⟨(R u24 (R u20 Z996 20) 24),Z4866,(R u24 (R u20 Z996 20) 24),(R u24 (R u20 Z996 20) 24)⟩,⟨Z1829,(R Z5730 u103 103),Z1829,Z1829⟩,⟨Z2744,Z6734,Z2744,Z2744⟩,⟨Z3821,(R Z7617 u64 64),Z3821,Z3821⟩⟩⟩,⟨⟨⟨Z141,Z4316,(R (R Z7786 u64 64) u116 116),Z141⟩,⟨(R u29 Z1267 29),(R (R Z5279 u79 79) u107 107),(R u29 Z1267 29),(R u29 Z1267 29)⟩,⟨Z2083,Z6032,Z2083,Z2083⟩,⟨Z2992,Z7002,Z2992,Z2992⟩⟩,⟨⟨Z366,Z4534,Z366,Z366⟩,⟨(R u60 (R u20 Z1431 20) 60),Z5516,(R u60 (R u20 Z1431 20) 60),(R u60 (R u20 Z1431 20) 60)⟩,⟨(R u45 Z2306 45),Z6350,(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨Z3319,Z7213,Z3319,Z3319⟩⟩,⟨⟨(R u16 Z729 16),Z4799,(R u16 Z729 16),(R u16 Z729 16)⟩,⟨(R (R Z1657 u80 80) u88 88),Z5633,(R (R Z1657 u80 80) u88 88),(R (R Z1657 u80 80) u88 88)⟩,⟨(R u113 Z2510 113),(R Z6572 u104 104),(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3644,Z7517,Z3644,Z3644⟩⟩,⟨⟨(R u29 Z1044 29),(R Z4890 u107 107),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨(R (R Z1867 u104 104) u116 116),Z5770,(R (R Z1867 u104 104) u116 116),(R (R Z1867 u104 104) u116 116)⟩,⟨Z2777,Z6804,Z2777,Z2777⟩,⟨Z3875,(R Z7697 u104 104),Z3875,Z3875⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4016,Z7730,(R u65 Z25 65)⟩,⟨(R Z1142 u88 88),(R Z5225 u79 79),(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨Z1967,(R Z5821 u103 103),Z1967,Z1967⟩,⟨(R Z2835 u127 127),Z6846,(R Z2835 u127 127),(R Z2835 u127 127)⟩⟩,⟨⟨(R u14 Z256 14),Z4378,(R (R Z7814 u64 64) u104 104),(R u14 Z256 14)⟩,⟨Z1337,Z5421,Z1337,Z1337⟩,⟨Z2162,Z6096,Z2162,Z2162⟩,⟨(R u60 Z3060 60),Z7088,(R u60 Z3060 60),(R u60 Z3060 60)⟩⟩,⟨⟨(R u65 Z452 65),(R Z4590 u103 103),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨(R u93 Z1495 93),Z5547,(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u45 Z2332 45),Z6414,(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨Z3427,(R Z7289 u64 64),Z3427,Z3427⟩⟩,⟨⟨(R u20 Z894 20),Z4824,(R u20 Z894 20),(R u20 Z894 20)⟩,⟨Z1753,Z5676,Z1753,Z1753⟩,⟨(R u113 Z2555 113),(R Z6624 u104 104),(R u113 Z2555 113),(R u113 Z2555 113)⟩,⟨Z3713,Z7549,Z3713,Z3713⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4207 u79 79),(R Z7748 u116 116),(R u65 Z63 65)⟩,⟨(R Z1195 u88 88),(R Z5243 u79 79),(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨Z1998,Z5956,Z1998,Z1998⟩,⟨Z2868,Z6864,Z2868,Z2868⟩⟩,⟨⟨(R Z299 u78 78),Z4452,(R Z7838 u116 116),(R Z299 u78 78)⟩,⟨Z1381,Z5449,Z1381,Z1381⟩,⟨Z2199,Z6156,Z2199,Z2199⟩,⟨Z3158,Z7135,Z3158,Z3158⟩⟩,⟨⟨Z512,Z4656,Z512,Z512⟩,⟨(R u93 Z1527 93),Z5588,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u45 Z2384 45),Z6494,(R u45 Z2384 45),(R u45 Z2384 45)⟩,⟨Z3508,(R Z7356 u116 116),Z3508,Z3508⟩⟩,⟨⟨Z981,Z4847,Z981,Z981⟩,⟨(R (R Z1817 u103 103) u107 107),Z5713,(R (R Z1817 u103 103) u107 107),(R (R Z1817 u103 103) u107 107)⟩,⟨(R u113 Z2617 113),Z6674,(R u113 Z2617 113),(R u113 Z2617 113)⟩,⟨Z3760,(R Z7582 u116 116),Z3760,Z3760⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),(R Z4234 u79 79),(R Z7773 u104 104),(R u1 Z104 1)⟩,⟨(R u24 (R u20 Z1213 20) 24),(R Z5263 u79 79),(R u24 (R u20 Z1213 20) 24),(R u24 (R u20 Z1213 20) 24)⟩,⟨Z2043,Z6002,Z2043,Z2043⟩,⟨(R u60 Z2950 60),Z6952,(R u60 Z2950 60),(R u60 Z2950 60)⟩⟩,⟨⟨(R Z349 u103 103),Z4515,(R Z349 u103 103),(R Z349 u103 103)⟩,⟨Z1410,(R Z5483 u103 103),Z1410,Z1410⟩,⟨(R u60 Z2254 60),Z6216,(R u60 Z2254 60),(R u60 Z2254 60)⟩,⟨(R (R u63 (R Z3234 u61 61) 63) u64 64),(R Z7169 u64 64),(R (R u63 (R Z3234 u61 61) 63) u64 64),(R (R u63 (R Z3234 u61 61) 63) u64 64)⟩⟩,⟨⟨(R u76 Z607 76),(R Z4769 u79 79),(R u76 Z607 76),(R u76 Z607 76)⟩,⟨(R u93 Z1580 93),Z5613,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R (R Z2483 u80 80) u104 104),(R Z6538 u104 104),(R (R Z2483 u80 80) u104 104),(R (R Z2483 u80 80) u104 104)⟩,⟨Z3579,(R Z7493 u104 104),Z3579,Z3579⟩⟩,⟨⟨(R u24 (R u20 Z1000 20) 24),Z4872,(R u24 (R u20 Z1000 20) 24),(R u24 (R u20 Z1000 20) 24)⟩,⟨Z1833,Z5736,Z1833,Z1833⟩,⟨Z2753,Z6741,Z2753,Z2753⟩,⟨Z3830,(R Z7621 u116 116),Z3830,Z3830⟩⟩⟩,⟨⟨⟨Z174,Z4330,(R Z7796 u64 64),Z174⟩,⟨(R u93 Z1292 93),(R (R Z5285 u79 79) u103 103),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R u109 Z2115 109),Z6050,(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨(R Z2996 u124 124),(R Z7011 u104 104),(R Z2996 u124 124),(R Z2996 u124 124)⟩⟩,⟨⟨(R u24 (R u16 Z370 16) 24),Z4539,(R u24 (R u16 Z370 16) 24),(R u24 (R u16 Z370 16) 24)⟩,⟨(R u76 Z1451 76),(R Z5524 u103 103),(R u76 Z1451 76),(R u76 Z1451 76)⟩,⟨(R u109 Z2315 109),Z6366,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3325,(R Z7240 u104 104),Z3325,Z3325⟩⟩,⟨⟨(R u16 (R u14 Z781 14) 16),Z4803,(R u16 (R u14 Z781 14) 16),(R u16 (R u14 Z781 14) 16)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z5639 u107 107),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2514 113),(R Z6580 u116 116),(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨Z3671,(R Z7521 u64 64),Z3671,Z3671⟩⟩,⟨⟨(R u93 Z1076 93),Z4899,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨(R u45 Z1873 45),(R Z5777 u107 107),(R u45 Z1873 45),(R u45 Z1873 45)⟩,⟨Z2782,(R Z6810 u104 104),Z2782,Z2782⟩,⟨Z3879,(R (R Z7706 u104 104) u116 116),Z3879,Z3879⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z4032,Z7734,(R u65 Z29 65)⟩,⟨Z1146,(R (R Z5229 u79 79) u107 107),Z1146,Z1146⟩,⟨(R Z1971 u104 104),(R Z5830 u103 103),(R Z1971 u104 104),(R Z1971 u104 104)⟩,⟨Z2840,(R Z6850 u116 116),Z2840,Z2840⟩⟩,⟨⟨(R u14 Z267 14),(R Z4399 u107 107),(R Z7819 u116 116),(R u14 Z267 14)⟩,⟨Z1353,Z5427,Z1353,Z1353⟩,⟨Z2177,Z6120,Z2177,Z2177⟩,⟨(R u60 Z3067 60),Z7093,(R u60 Z3067 60),(R u60 Z3067 60)⟩⟩,⟨⟨(R u14 Z466 14),Z4608,(R u14 Z466 14),(R u14 Z466 14)⟩,⟨(R u93 Z1499 93),(R Z5559 u103 103),(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u45 (R u14 Z2336 14) 45),Z6422,(R u45 (R u14 Z2336 14) 45),(R u45 (R u14 Z2336 14) 45)⟩,⟨Z3455,Z7311,Z3455,Z3455⟩⟩,⟨⟨(R Z930 u84 84),(R Z4830 u103 103),(R Z930 u84 84),(R Z930 u84 84)⟩,⟨Z1761,(R Z5685 u103 103),Z1761,Z1761⟩,⟨(R Z2574 u116 116),Z6636,(R Z2574 u116 116),(R Z2574 u116 116)⟩,⟨Z3719,(R Z7553 u116 116),Z3719,Z3719⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4212 u79 79),(R Z7754 u116 116),(R u65 Z67 65)⟩,⟨(R Z1199 u88 88),(R Z5249 u79 79),(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨Z2031,Z5966,Z2031,Z2031⟩,⟨(R (R (R Z2892 u88 88) u104 104) u116 116),(R Z6872 u116 116),(R (R (R Z2892 u88 88) u104 104) u116 116),(R (R (R Z2892 u88 88) u104 104) u116 116)⟩⟩,⟨⟨Z310,Z4470,(R (R Z7842 u64 64) u116 116),Z310⟩,⟨Z1385,(R Z5458 u107 107),Z1385,Z1385⟩,⟨Z2209,(R Z6168 u64 64),Z2209,Z2209⟩,⟨(R (R Z3182 u61 61) u64 64),(R Z7145 u104 104),(R (R Z3182 u61 61) u64 64),(R (R Z3182 u61 61) u64 64)⟩⟩,⟨⟨(R Z536 u12 12),(R Z4679 u107 107),(R Z536 u12 12),(R Z536 u12 12)⟩,⟨(R u93 Z1533 93),Z5598,(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u63 (R u45 Z2394 45) 63),(R Z6502 u104 104),(R u63 (R u45 Z2394 45) 63),(R u63 (R u45 Z2394 45) 63)⟩,⟨Z3545,(R Z7370 u104 104),Z3545,Z3545⟩⟩,⟨⟨(R Z986 u84 84),Z4852,(R Z986 u84 84),(R Z986 u84 84)⟩,⟨Z1821,(R Z5719 u107 107),Z1821,Z1821⟩,⟨(R u60 (R u20 Z2648 20) 60),Z6696,(R u60 (R u20 Z2648 20) 60),(R u60 (R u20 Z2648 20) 60)⟩,⟨Z3767,(R Z7591 u116 116),Z3767,Z3767⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z4238 u79 79),Z7777,(R u65 Z118 65)⟩,⟨(R u24 Z1217 24),(R (R Z5269 u79 79) u103 103),(R u24 Z1217 24),(R u24 Z1217 24)⟩,⟨Z2047,Z6010,Z2047,Z2047⟩,⟨(R u60 Z2962 60),(R Z6965 u116 116),(R u60 Z2962 60),(R u60 Z2962 60)⟩⟩,⟨⟨Z353,(R Z4522 u103 103),Z353,Z353⟩,⟨Z1414,Z5490,Z1414,Z1414⟩,⟨Z2279,Z6250,Z2279,Z2279⟩,⟨Z3305,Z7185,Z3305,Z3305⟩⟩,⟨⟨(R (R u76 Z614 76) u80 80),(R Z4773 u79 79),(R (R u76 Z614 76) u80 80),(R (R u76 Z614 76) u80 80)⟩,⟨Z1606,(R Z5619 u107 107),Z1606,Z1606⟩,⟨(R u49 Z2490 49),(R Z6546 u116 116),(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3613,Z7498,Z3613,Z3613⟩⟩,⟨⟨(R u20 Z1004 20),(R Z4878 u103 103),(R u20 Z1004 20),(R u20 Z1004 20)⟩,⟨Z1837,Z5743,Z1837,Z1837⟩,⟨Z2763,Z6765,Z2763,Z2763⟩,⟨Z3859,Z7630,Z3859,Z3859⟩⟩⟩,⟨⟨⟨(R u76 Z182 76),(R Z4338 u103 103),(R Z7800 u104 104),(R u76 Z182 76)⟩,⟨Z1307,(R (R Z5290 u79 79) u103 103),Z1307,Z1307⟩,⟨Z2136,Z6064,Z2136,Z2136⟩,⟨(R u63 (R u60 Z3005 60) 63),(R Z7016 u116 116),(R u63 (R u60 Z3005 60) 63),(R u63 (R u60 Z3005 60) 63)⟩⟩,⟨⟨(R (R Z400 u80 80) u88 88),Z4553,(R (R Z400 u80 80) u88 88),(R (R Z400 u80 80) u88 88)⟩,⟨(R (R u29 (R Z1483 u13 13) 29) u61 61),Z5533,(R (R u29 (R Z1483 u13 13) 29) u61 61),(R (R u29 (R Z1483 u13 13) 29) u61 61)⟩,⟨(R u109 Z2319 109),(R Z6380 u116 116),(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3337,(R Z7251 u116 116),Z3337,Z3337⟩⟩,⟨⟨(R u16 (R u14 Z791 14) 16),Z4808,(R u16 (R u14 Z791 14) 16),(R u16 (R u14 Z791 14) 16)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5653,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2518 113),Z6592,(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3677,Z7532,Z3677,Z3677⟩⟩,⟨⟨Z1095,(R Z5211 u79 79),Z1095,Z1095⟩,⟨Z1924,(R Z5791 u103 103),Z1924,Z1924⟩,⟨Z2786,Z6816,Z2786,Z2786⟩,⟨Z3883,(R (R Z7711 u64 64) u104 104),Z3883,Z3883⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p31638 ok31638)
